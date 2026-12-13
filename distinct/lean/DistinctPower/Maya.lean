import DistinctPower.Moments
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite charged particle–hole diagrams.  Nothing in the construction uses
an infinite beta sequence, a limiting sum, or an identification of partitions.
All underlying root collections are genuine finite sets of integers. -/
noncomputable section
namespace DistinctPower

/-- The standard filled strip, including j but excluding 0. -/
def sea (j : ℕ) : Finset ℤ := Finset.Icc 1 (j:ℤ)

@[simp] theorem mem_sea {j : ℕ} {x : ℤ} : x ∈ sea j ↔ 0 < x ∧ x ≤ (j:ℤ) := by
  rw [sea,Finset.mem_Icc]; omega

@[simp] theorem card_sea (j : ℕ) : (sea j).card = j := by
  simp [sea,Int.card_Icc]

/-- Finite disturbances of the filled nonpositive integers. Zero, if absent
from the sea, is an actual hole and cannot be discarded. -/
@[ext] structure MayaDiagram where
  P : Finset ℤ
  H : Finset ℤ
  positive : ∀ x ∈ P, 0 < x
  nonpos : ∀ x ∈ H, x ≤ 0

namespace MayaDiagram

def moment (D : MayaDiagram) (n : ℕ) : ℤ := signedMoment D.P D.H n
def charge (D : MayaDiagram) : ℤ := D.moment 0

theorem charge_eq (D : MayaDiagram) : D.charge = (D.P.card:ℤ) - (D.H.card:ℤ) := by
  simp [charge,moment,signedMoment]

/-- Move the sea and the diagram up by j, viewing them again against the
fixed background of nonpositive integers. -/
def shift (D : MayaDiagram) (j : ℕ) : MayaDiagram where
  P := translate (j:ℤ) D.P ∪ (sea j \ translate (j:ℤ) D.H)
  H := translate (j:ℤ) D.H \ sea j
  positive := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · have hh := D.positive _ (mem_translate.mp h)
      omega
    · exact (mem_sea.mp (Finset.mem_sdiff.mp h).1).1
  nonpos := by
    intro x hx
    obtain ⟨h,hs⟩ := Finset.mem_sdiff.mp hx
    have hh := D.nonpos _ (mem_translate.mp h)
    rw [mem_sea] at hs
    omega

/-- The inverse cut. A missing entry between 1 and j becomes a hole, not
a vanished particle. -/
def unshift (D : MayaDiagram) (j : ℕ) : MayaDiagram where
  P := translate (-(j:ℤ)) (D.P \ sea j)
  H := translate (-(j:ℤ)) (D.H ∪ (sea j \ D.P))
  positive := by
    intro x hx
    obtain ⟨h,hs⟩ := Finset.mem_sdiff.mp (mem_translate.mp hx)
    have hh := D.positive _ h
    rw [mem_sea] at hs
    omega
  nonpos := by
    intro x hx
    rcases Finset.mem_union.mp (mem_translate.mp hx) with h|h
    · have hh := D.nonpos _ h
      omega
    · have hh := (mem_sea.mp (Finset.mem_sdiff.mp h).1).2
      omega

theorem mem_shift_P (D : MayaDiagram) (j : ℕ) (x : ℤ) :
    x ∈ (D.shift j).P ↔ x-(j:ℤ) ∈ D.P ∨
      ((0 < x ∧ x ≤ (j:ℤ)) ∧ x-(j:ℤ) ∉ D.H) := by
  simp [shift]

theorem mem_shift_H (D : MayaDiagram) (j : ℕ) (x : ℤ) :
    x ∈ (D.shift j).H ↔ x-(j:ℤ) ∈ D.H ∧ ¬ (0 < x ∧ x ≤ (j:ℤ)) := by
  simp [shift]

theorem mem_unshift_P (D : MayaDiagram) (j : ℕ) (x : ℤ) :
    x ∈ (D.unshift j).P ↔ x+(j:ℤ) ∈ D.P ∧ ¬ (0 < x+(j:ℤ) ∧ x+(j:ℤ) ≤ (j:ℤ)) := by
  simp [unshift]

theorem mem_unshift_H (D : MayaDiagram) (j : ℕ) (x : ℤ) :
    x ∈ (D.unshift j).H ↔ x+(j:ℤ) ∈ D.H ∨
       ((0 < x+(j:ℤ) ∧ x+(j:ℤ) ≤ (j:ℤ)) ∧ x+(j:ℤ) ∉ D.P) := by
  simp [unshift]

@[simp] theorem unshift_shift (D : MayaDiagram) (j : ℕ) : (D.shift j).unshift j = D := by
  apply MayaDiagram.ext <;> ext x <;>
    simp only [mem_shift_P,mem_shift_H,mem_unshift_P,mem_unshift_H,add_sub_cancel_right] <;>
    have hp := D.positive x <;> have hh := D.nonpos x <;>
    by_cases hp' : x ∈ D.P <;> by_cases hh' : x ∈ D.H <;> simp_all <;> omega

@[simp] theorem shift_unshift (D : MayaDiagram) (j : ℕ) : (D.unshift j).shift j = D := by
  apply MayaDiagram.ext <;> ext x <;>
    simp only [mem_shift_P,mem_shift_H,mem_unshift_P,mem_unshift_H,sub_add_cancel] <;>
    have hp := D.positive x <;> have hh := D.nonpos x <;>
    by_cases hp' : x ∈ D.P <;> by_cases hh' : x ∈ D.H <;> simp_all <;> omega

private lemma moment_union {A B : Finset ℤ} (h : Disjoint A B) (n : ℕ) :
    powerMoment (A ∪ B) n = powerMoment A n + powerMoment B n := by
  exact Finset.sum_union h

private lemma moment_cut (S B : Finset ℤ) (n : ℕ) :
    powerMoment (S \ B) n - powerMoment (B \ S) n = powerMoment S n - powerMoment B n := by
  have h1 := moment_union (A:=S \ B) (B:=B) Finset.sdiff_disjoint n
  have h2 := moment_union (A:=B \ S) (B:=S) Finset.sdiff_disjoint n
  rw [Finset.sdiff_union_self_eq_union] at h1 h2
  rw [Finset.union_comm] at h2
  linarith only [h1,h2]

/-- The finite, all-degree sea identity includes degree zero. -/
theorem moment_shift (D : MayaDiagram) (j n : ℕ) :
    (D.shift j).moment n = translatedVector (j:ℤ) (powerMoment (sea j)) D.moment n := by
  let A := translate (j:ℤ) D.P
  let B := translate (j:ℤ) D.H
  let S := sea j
  have hd : Disjoint A (S \ B) := Finset.disjoint_left.mpr (by
    intro x hx hs
    have hp := D.positive _ (mem_translate.mp hx)
    have hl := (mem_sea.mp (Finset.mem_sdiff.mp hs).1).2
    omega)
  change powerMoment (A ∪ (S \ B)) n - powerMoment (B \ S) n = _
  rw [moment_union hd]
  have hc := moment_cut S B n
  calc
    _ = powerMoment S n + (powerMoment A n - powerMoment B n) := by omega
    _ = _ := by
      dsimp only [A,B,S]
      rw [powerMoment_translate,powerMoment_translate,← Finset.sum_sub_distrib]
      unfold translatedVector
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      unfold moment signedMoment
      ring

@[simp] theorem charge_shift (D : MayaDiagram) (j : ℕ) :
    (D.shift j).charge = (j:ℤ) + D.charge := by
  simp [charge,moment_shift,translatedVector]

theorem moment_one_shift (D : MayaDiagram) (j : ℕ) :
    (D.shift j).moment 1 = powerMoment (sea j) 1 + (j:ℤ)*D.charge + D.moment 1 := by
  rw [moment_shift]
  simp [translatedVector,Finset.sum_range_succ,charge]
  ring

/-- Plain positive root sets, with no holes, considered as charged diagrams. -/
def filled (R : Finset ℤ) (hp : ∀ x ∈ R, 0 < x) : MayaDiagram where
  P := R
  H := ∅
  positive := hp
  nonpos := by simp

@[simp] theorem moment_filled (R : Finset ℤ) (hp : ∀ x ∈ R, 0 < x) (i : ℕ) :
    (filled R hp).moment i = powerMoment R i := by simp [moment,filled,signedMoment,powerMoment]

end MayaDiagram

/-- Neutral finite Maya diagrams. The cardinality condition is not inferred
from nonzero moments: in particular the hole at zero is counted in it. -/
abbrev Maya := {D : MayaDiagram // D.charge = 0}

/-- Shift gives an equivalence of the *whole* corresponding spaces, even
without a mass bound (so the shifted object can have holes). -/
def mayaChargeEquiv (j : ℕ) : Maya ≃ {D : MayaDiagram // D.charge = (j:ℤ)} where
  toFun D := ⟨D.val.shift j,by simp [D.property]⟩
  invFun E := ⟨E.val.unshift j,by
    have h := (E.val.unshift j).charge_shift j
    rw [MayaDiagram.shift_unshift,E.property] at h
    omega⟩
  left_inv D := Subtype.ext (MayaDiagram.unshift_shift _ _)
  right_inv E := Subtype.ext (MayaDiagram.shift_unshift _ _)

namespace Maya

def mass (D : Maya) : ℤ := D.val.moment 1
def rootsAt (D : Maya) (j : ℕ) : Finset ℤ := (D.val.shift j).P

theorem mass_eq (D : Maya) : D.mass = (∑ x ∈ D.val.P, x) + ∑ x ∈ D.val.H, -x := by
  simp [mass,MayaDiagram.moment,signedMoment,powerMoment,sub_eq_add_neg]
  exact (Finset.sum_neg_distrib (s:=D.val.H) (fun x : ℤ => x)).symm

theorem mass_nonneg (D : Maya) : 0 ≤ D.mass := by
  rw [mass_eq]
  exact add_nonneg (Finset.sum_nonneg (fun x hx => (D.val.positive x hx).le))
    (Finset.sum_nonneg (fun x hx => neg_nonneg.mpr (D.val.nonpos x hx)))

/-- No positive particle exceeds the total mass. -/
theorem particle_le_mass (D : Maya) {x : ℤ} (hx : x ∈ D.val.P) : x ≤ D.mass := by
  have h1 : x ≤ ∑ z ∈ D.val.P, z :=
    Finset.single_le_sum (fun z hz => (D.val.positive z hz).le) hx
  have h2 : 0 ≤ ∑ z ∈ D.val.H, -z :=
    Finset.sum_nonneg (fun z hz => neg_nonneg.mpr (D.val.nonpos z hz))
  rw [mass_eq]
  omega

/-- Every hole costs at least its depth plus one: a neutral nonempty diagram
must contain at least one positive particle, including for a hole at zero. -/
theorem hole_depth_lt (D : Maya) {x : ℤ} (hx : x ∈ D.val.H) : -x < D.mass := by
  have h0 := D.property
  rw [MayaDiagram.charge_eq] at h0
  have hc : 0 < D.val.H.card := Finset.card_pos.mpr ⟨x,hx⟩
  have hp : 0 < D.val.P.card := by omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hp
  have h1 : y ≤ ∑ z ∈ D.val.P, z :=
    Finset.single_le_sum (fun z hz => (D.val.positive z hz).le) hy
  have h2 : -x ≤ ∑ z ∈ D.val.H, -z :=
    Finset.single_le_sum (fun z hz => neg_nonneg.mpr (D.val.nonpos z hz)) hx
  have hypos := D.val.positive y hy
  rw [mass_eq]
  omega

theorem no_holes_at (D : Maya) (j : ℕ) (h : D.mass ≤ (j:ℤ)) :
    (D.val.shift j).H = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx' := MayaDiagram.mem_shift_H _ _ _ |>.mp hx
  have hu := D.val.nonpos _ hx'.1
  have hl := D.hole_depth_lt hx'.1
  obtain ⟨_,hs⟩ := hx'
  omega

theorem rootsAt_pos (D : Maya) (j : ℕ) : ∀ x ∈ D.rootsAt j, 0 < x :=
  (D.val.shift j).positive

theorem powerMoment_rootsAt (D : Maya) (j : ℕ) (h : D.mass ≤ (j:ℤ)) (n : ℕ) :
    powerMoment (D.rootsAt j) n =
      translatedVector (j:ℤ) (powerMoment (sea j)) D.val.moment n := by
  rw [← MayaDiagram.moment_shift]
  change _ = powerMoment (D.rootsAt j) n - powerMoment (D.val.shift j).H n
  rw [D.no_holes_at j h]
  simp [powerMoment]

theorem card_rootsAt (D : Maya) (j : ℕ) (h : D.mass ≤ (j:ℤ)) :
    (D.rootsAt j).card = j := by
  have hh := (D.val.shift j).charge_eq
  rw [MayaDiagram.charge_shift,D.property,D.no_holes_at j h] at hh
  change (D.val.shift j).P.card = j
  simp at hh
  omega

theorem one_rootsAt (D : Maya) (j : ℕ) (h : D.mass ≤ (j:ℤ)) :
    powerMoment (D.rootsAt j) 1 = powerMoment (sea j) 1 + D.mass := by
  have hh := D.val.moment_one_shift j
  rw [D.property,mul_zero,add_zero] at hh
  change powerMoment (D.rootsAt j) 1 - powerMoment (D.val.shift j).H 1 = _ at hh
  rw [D.no_holes_at j h] at hh
  simpa [powerMoment,mass] using hh

/-- Cut an arbitrary honest positive j-set back to the neutral sea. -/
def ofRoots (j : ℕ) (R : Finset ℤ) (hc : R.card = j) (hp : ∀ x ∈ R, 0 < x) : Maya :=
  (mayaChargeEquiv j).symm ⟨MayaDiagram.filled R hp,by
    simp [MayaDiagram.charge,MayaDiagram.moment_filled,hc]⟩

@[simp] theorem shift_ofRoots (j : ℕ) (R : Finset ℤ) (hc : R.card = j)
    (hp : ∀ x ∈ R, 0 < x) :
    ((ofRoots j R hc hp).val.shift j) = MayaDiagram.filled R hp :=
  MayaDiagram.shift_unshift _ _

@[simp] theorem rootsAt_ofRoots (j : ℕ) (R : Finset ℤ) (hc : R.card = j)
    (hp : ∀ x ∈ R, 0 < x) : (ofRoots j R hc hp).rootsAt j = R :=
  congrArg MayaDiagram.P (shift_ofRoots j R hc hp)

theorem mass_ofRoots (j : ℕ) (R : Finset ℤ) (hc : R.card = j)
    (hp : ∀ x ∈ R, 0 < x) :
    (ofRoots j R hc hp).mass = powerMoment R 1 - powerMoment (sea j) 1 := by
  have hh := (ofRoots j R hc hp).val.moment_one_shift j
  rw [shift_ofRoots, MayaDiagram.moment_filled,(ofRoots j R hc hp).property] at hh
  change (ofRoots j R hc hp).val.moment 1 = _
  omega

theorem ofRoots_rootsAt (D : Maya) (j : ℕ) (h : D.mass ≤ (j:ℤ)) :
    ofRoots j (D.rootsAt j) (D.card_rootsAt j h) (D.rootsAt_pos j) = D := by
  apply Subtype.ext
  change (MayaDiagram.filled (D.rootsAt j) (D.rootsAt_pos j)).unshift j = D.val
  have he : MayaDiagram.filled (D.rootsAt j) (D.rootsAt_pos j) = D.val.shift j := by
    apply MayaDiagram.ext
    · rfl
    · exact (D.no_holes_at j h).symm
  rw [he,MayaDiagram.unshift_shift]

end Maya

/-- The promised bijection with the complete, unordered raw positive-root
fiber. At j=T=0 it correctly maps the empty diagram to the empty root set. -/
def mayaMassEquivRoots (j T : ℕ) (h : T ≤ j) :
    {D : Maya // D.mass = (T:ℤ)} ≃
      {R : Finset ℤ // R.card = j ∧ (∀ x ∈ R, 0 < x) ∧
        powerMoment R 1 = powerMoment (sea j) 1 + (T:ℤ)} where
  toFun v := by
    have hh : v.val.mass ≤ (j:ℤ) := by rw [v.property]; exact_mod_cast h
    exact ⟨v.val.rootsAt j,v.val.card_rootsAt j hh,v.val.rootsAt_pos j,
      (v.val.one_rootsAt j hh).trans (by rw [v.property])⟩
  invFun R := ⟨Maya.ofRoots j R.val R.property.1 R.property.2.1,by
    rw [Maya.mass_ofRoots,R.property.2.2]; ring⟩
  left_inv v := by
    apply Subtype.ext
    exact Maya.ofRoots_rootsAt v.val j (by rw [v.property]; exact_mod_cast h)
  right_inv R := by
    apply Subtype.ext
    exact Maya.rootsAt_ofRoots j R.val R.property.1 R.property.2.1

end DistinctPower

#print axioms DistinctPower.mayaChargeEquiv
#print axioms DistinctPower.MayaDiagram.moment_shift
#print axioms DistinctPower.Maya.powerMoment_rootsAt
#print axioms DistinctPower.mayaMassEquivRoots
