import DistinctPower.Maya
import Mathlib.Data.Finset.Max

/-! A new direct decomposition of a neutral Maya diagram by its largest
positive occupied position. No Young-diagram or cubic-project import. -/
noncomputable section
namespace DistinctPower
namespace Maya

def HeadFits (x : ℤ) (D : Maya) : Prop := ∀ y ∈ D.val.P, y ≤ x

def HeadAt (x : ℤ) (D : Maya) : Prop := x ∈ D.val.P ∧ HeadFits x D

theorem fits_of_mass_le (D : Maya) {x : ℤ} (h : D.mass ≤ x) : HeadFits x D :=
  fun _ hy => (D.particle_le_mass hy).trans h

theorem headAt_pos {x : ℤ} {D : Maya} (h : HeadAt x D) : 0 < x := D.val.positive x h.1

theorem headAt_unique {x y : ℤ} {D : Maya} (hx : HeadAt x D) (hy : HeadAt y D) : x=y :=
  le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)

theorem exists_head_of_mass_pos (D : Maya) (hm : 0 < D.mass) : ∃ x : ℤ, HeadAt x D := by
  have hP : D.val.P.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have h0 := D.property
    rw [MayaDiagram.charge_eq,he] at h0
    have hh : D.val.H=∅ := Finset.card_eq_zero.mp (by simpa using h0)
    rw [D.mass_eq,he,hh] at hm
    simp at hm
  exact ⟨D.val.P.max' hP,D.val.P.max'_mem hP,fun y hy => D.val.P.le_max' y hy⟩

private def addParticle (x : ℤ) (E : MayaDiagram) (hx : 0 < x) : MayaDiagram where
  P := insert x E.P
  H := E.H
  positive := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|h
    · exact hx
    · exact E.positive _ h
  nonpos := E.nonpos

private def dropParticle (x : ℤ) (E : MayaDiagram) : MayaDiagram where
  P := E.P.erase x
  H := E.H
  positive := fun y hy => E.positive y (Finset.mem_of_mem_erase hy)
  nonpos := E.nonpos

private theorem drop_add (x : ℤ) (E : MayaDiagram) (hx : 0 < x) (hn : x ∉ E.P) :
    dropParticle x (addParticle x E hx)=E := by
  apply MayaDiagram.ext
  · exact Finset.erase_insert hn
  · rfl

private theorem add_drop (x : ℤ) (E : MayaDiagram) (hx : 0 < x) (hin : x ∈ E.P) :
    addParticle x (dropParticle x E) hx=E := by
  apply MayaDiagram.ext
  · exact Finset.insert_erase hin
  · rfl

private theorem moment_add (x : ℤ) (E : MayaDiagram) (hx : 0 < x) (hn : x ∉ E.P) (n : ℕ) :
    (addParticle x E hx).moment n=x^n+E.moment n := by
  change (∑ y ∈ insert x E.P, y^n)-powerMoment E.H n =
    x^n+((∑ y ∈ E.P, y^n)-powerMoment E.H n)
  rw [Finset.sum_insert hn]
  ring

private theorem fresh_unshift {x : ℤ} {D : Maya} (hf : HeadFits x D) :
    x ∉ (D.val.unshift 1).P := by
  intro h
  have hh := (MayaDiagram.mem_unshift_P _ _ _).mp h
  have hle := hf _ hh.1
  norm_num at hle

private theorem charge_left (D : Maya) : (D.val.unshift 1).charge = -1 := by
  have h := (D.val.unshift 1).charge_shift 1
  rw [MayaDiagram.shift_unshift,D.property] at h
  omega

/-- Unshift the tail and insert x strictly above every translated particle. -/
def prepend (x : ℤ) (D : Maya) (hx : 0 < x) (hf : HeadFits x D) : Maya :=
  ⟨addParticle x (D.val.unshift 1) hx,by
    change (addParticle x (D.val.unshift 1) hx).moment 0=0
    rw [moment_add _ _ _ (fresh_unshift hf),pow_zero]
    have h := charge_left D
    change (D.val.unshift 1).moment 0 = -1 at h
    omega⟩

theorem headAt_prepend (x : ℤ) (D : Maya) (hx : 0 < x) (hf : HeadFits x D) :
    HeadAt x (prepend x D hx hf) := by
  refine ⟨Finset.mem_insert_self _ _,?_⟩
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl|h
  · exact le_rfl
  · have hh := (MayaDiagram.mem_unshift_P _ _ _).mp h
    have hle := hf _ hh.1
    omega

/-- Remove the greatest particle and shift the charged remainder one step right. -/
def peel (x : ℤ) (D : Maya) (hh : HeadAt x D) : Maya :=
  ⟨(dropParticle x D.val).shift 1,by
    rw [MayaDiagram.charge_shift,MayaDiagram.charge_eq]
    change (1:ℤ)+((D.val.P.erase x).card-(D.val.H.card:ℤ))=0
    have h := D.property
    rw [MayaDiagram.charge_eq] at h
    rw [Finset.card_erase_of_mem hh.1]
    have hp := Finset.card_pos.mpr (show D.val.P.Nonempty from ⟨x,hh.1⟩)
    omega⟩

theorem fits_peel (x : ℤ) (D : Maya) (hh : HeadAt x D) : HeadFits x (peel x D hh) := by
  intro y hy
  obtain h | h := (MayaDiagram.mem_shift_P _ 1 y).mp hy
  · have e : y-(1:ℤ) ∈ D.val.P.erase x := h
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp e
    have hle := hh.2 _ hmem
    omega
  · have hx := headAt_pos hh
    have hy' := h.1.2
    omega

@[simp] theorem peel_prepend (x : ℤ) (D : Maya) (hx : 0 < x) (hf : HeadFits x D) :
    peel x (prepend x D hx hf) (headAt_prepend x D hx hf)=D := by
  apply Subtype.ext
  change (dropParticle x (addParticle x (D.val.unshift 1) hx)).shift 1=D.val
  rw [drop_add _ _ _ (fresh_unshift hf),MayaDiagram.shift_unshift]

@[simp] theorem prepend_peel (x : ℤ) (D : Maya) (hh : HeadAt x D) :
    prepend x (peel x D hh) (headAt_pos hh) (fits_peel x D hh)=D := by
  apply Subtype.ext
  change addParticle x (((dropParticle x D.val).shift 1).unshift 1) (headAt_pos hh)=D.val
  rw [MayaDiagram.unshift_shift,add_drop _ _ _ hh.1]

theorem prepend_injective (x : ℤ) (hx : 0 < x) {D E : Maya}
    (hD : HeadFits x D) (hE : HeadFits x E)
    (h : prepend x D hx hD=prepend x E hx hE) : D=E := by
  let g (v : {K : Maya // HeadAt x K}) := peel x v.val v.property
  have hv : (⟨prepend x D hx hD,headAt_prepend x D hx hD⟩ : {K : Maya // HeadAt x K})=
    ⟨prepend x E hx hE,headAt_prepend x E hx hE⟩ := Subtype.ext h
  exact (peel_prepend x D hx hD).symm.trans ((congrArg g hv).trans (peel_prepend x E hx hE))

def headLayerEquiv (x : ℤ) (hx : 0 < x) :
    {D : Maya // HeadFits x D} ≃ {D : Maya // HeadAt x D} where
  toFun D := ⟨prepend x D.val hx D.property,headAt_prepend x D.val hx D.property⟩
  invFun D := ⟨peel x D.val D.property,fits_peel x D.val D.property⟩
  left_inv D := Subtype.ext (peel_prepend x D.val hx D.property)
  right_inv D := Subtype.ext (prepend_peel x D.val D.property)

private theorem sea_one_moment (n : ℕ) : powerMoment (sea 1) n=1 := by
  have hs : sea 1=({1}:Finset ℤ) := by
    ext y
    simp only [mem_sea,Finset.mem_singleton,Nat.cast_one]
    omega
  simp [hs,powerMoment]

/-- The left shift of a neutral object has charge -1. In the successive
shift identities the three triangular lower-order terms can thus be solved
without summing over an infinite sea. -/
private theorem left_moments (D : Maya) :
    (D.val.unshift 1).moment 1=D.mass ∧
    (D.val.unshift 1).moment 2=D.val.moment 2-2*D.mass ∧
    (D.val.unshift 1).moment 3=D.val.moment 3-3*D.val.moment 2+3*D.mass := by
  let E := D.val.unshift 1
  have hz : E.moment 0 = -1 := charge_left D
  have e1 := E.moment_shift 1 1
  have e2 := E.moment_shift 1 2
  have e3 := E.moment_shift 1 3
  have back : E.shift 1=D.val := MayaDiagram.shift_unshift _ _
  rw [back] at e1 e2 e3
  norm_num [translatedVector,Finset.sum_range_succ,sea_one_moment,hz] at e1 e2 e3
  change E.moment 1=D.val.moment 1 ∧ E.moment 2=D.val.moment 2-2*D.val.moment 1 ∧
    E.moment 3=D.val.moment 3-3*D.val.moment 2+3*D.val.moment 1
  constructor
  · linarith only [e1]
  constructor <;> linarith only [e1,e2,e3]

theorem mass_prepend (x : ℤ) (D : Maya) (hx : 0 < x) (hf : HeadFits x D) :
    (prepend x D hx hf).mass=x+D.mass := by
  change (addParticle x (D.val.unshift 1) hx).moment 1=_
  rw [moment_add _ _ _ (fresh_unshift hf),pow_one,(left_moments D).1]

theorem two_prepend (x : ℤ) (D : Maya) (hx : 0 < x) (hf : HeadFits x D) :
    (prepend x D hx hf).val.moment 2=x^2+D.val.moment 2-2*D.mass := by
  change (addParticle x (D.val.unshift 1) hx).moment 2=_
  rw [moment_add _ _ _ (fresh_unshift hf),(left_moments D).2.1]
  ring

theorem three_prepend (x : ℤ) (D : Maya) (hx : 0 < x) (hf : HeadFits x D) :
    (prepend x D hx hf).val.moment 3=x^3+D.val.moment 3-3*D.val.moment 2+3*D.mass := by
  change (addParticle x (D.val.unshift 1) hx).moment 3=_
  rw [moment_add _ _ _ (fresh_unshift hf),(left_moments D).2.2]
  ring

/-- The same identities in the decoding direction give the complete head
classification, not merely their forward validity for constructed witnesses. -/
theorem moments_of_head (x : ℤ) (D : Maya) (hh : HeadAt x D) :
    D.mass=x+(peel x D hh).mass ∧
    D.val.moment 2=x^2+(peel x D hh).val.moment 2-2*(peel x D hh).mass ∧
    D.val.moment 3=x^3+(peel x D hh).val.moment 3-3*(peel x D hh).val.moment 2+
      3*(peel x D hh).mass := by
  have h1 := mass_prepend x (peel x D hh) (headAt_pos hh) (fits_peel x D hh)
  have h2 := two_prepend x (peel x D hh) (headAt_pos hh) (fits_peel x D hh)
  have h3 := three_prepend x (peel x D hh) (headAt_pos hh) (fits_peel x D hh)
  rw [prepend_peel] at h1 h2 h3
  exact ⟨h1,h2,h3⟩

end Maya
end DistinctPower

#print axioms DistinctPower.Maya.headLayerEquiv
#print axioms DistinctPower.Maya.moments_of_head
