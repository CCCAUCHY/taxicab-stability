import DistinctPower.Maya
import DistinctPower.Cells

/-! Reflection of neutral integer particle-hole diagrams. This is a direct
finite-set proof of degree-two cell normalization, independent of any
partition-transposition theorem. -/
noncomputable section
namespace DistinctPower
open Classical

private def reflectOne (S : Finset ℤ) : Finset ℤ := S.image (fun x => 1-x)

private theorem mem_reflectOne {S : Finset ℤ} {x : ℤ} :
    x ∈ reflectOne S ↔ 1-x ∈ S := by
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
    rwa [show 1-x=z by omega]
  · intro h
    exact Finset.mem_image.mpr ⟨1-x,h,by omega⟩

private theorem reflectOne_twice (S : Finset ℤ) : reflectOne (reflectOne S)=S := by
  ext x
  simp only [mem_reflectOne,show (1:ℤ)-(1-x)=x by ring]

private theorem card_reflectOne (S : Finset ℤ) : (reflectOne S).card=S.card :=
  Finset.card_image_of_injective _ (fun _ _ h => by omega)

private theorem moment_reflectOne (S : Finset ℤ) (n : ℕ) :
    powerMoment (reflectOne S) n = ∑ x∈S, (1-x)^n := by
  unfold reflectOne powerMoment
  exact Finset.sum_image (fun _ _ _ _ h => by omega)

private theorem refl_first (S : Finset ℤ) :
    powerMoment (reflectOne S) 1 = (S.card:ℤ)-powerMoment S 1 := by
  rw [moment_reflectOne]
  simp only [powerMoment,pow_one]
  rw [Finset.sum_sub_distrib (s:=S) (fun _ : ℤ => 1) (fun x : ℤ => x)]
  simp

private theorem refl_second (S : Finset ℤ) :
    powerMoment (reflectOne S) 2 = (S.card:ℤ)-2*powerMoment S 1+powerMoment S 2 := by
  rw [moment_reflectOne]
  have hp (x : ℤ) : (1-x)^2=1-2*x+x^2 := by ring
  simp only [hp,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,powerMoment,pow_one]
  simp
  exact (Finset.mul_sum S (fun x : ℤ => x) 2).symm

private theorem refl_third (S : Finset ℤ) :
    powerMoment (reflectOne S) 3 = (S.card:ℤ)-3*powerMoment S 1+
      3*powerMoment S 2-powerMoment S 3 := by
  rw [moment_reflectOne]
  have hp (x : ℤ) : (1-x)^3=1-3*x+3*x^2-x^3 := by ring
  simp only [hp,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,powerMoment,pow_one]
  simp
  exact (Finset.mul_sum S (fun x : ℤ => x) 3).symm

namespace Maya

/-- A neutral diagram transposes by exchanging its positive particles and
nonpositive holes, reflected about 1/2. -/
def transpose (D : Maya) : Maya := by
  let V : MayaDiagram := {
    P := reflectOne D.val.H
    H := reflectOne D.val.P
    positive := by
      intro x hx
      have hh := D.val.nonpos (1-x) (mem_reflectOne.mp hx)
      omega
    nonpos := by
      intro x hx
      have hp := D.val.positive (1-x) (mem_reflectOne.mp hx)
      omega }
  refine ⟨V,?_⟩
  have hc := D.property
  rw [MayaDiagram.charge_eq] at hc ⊢
  change ((reflectOne D.val.H).card:ℤ)-((reflectOne D.val.P).card:ℤ)=0
  rw [card_reflectOne,card_reflectOne]
  omega

@[simp] theorem transpose_transpose (D : Maya) : D.transpose.transpose=D := by
  apply Subtype.ext
  apply MayaDiagram.ext <;> apply reflectOne_twice

def transposeEquiv : Maya ≃ Maya where
  toFun := transpose
  invFun := transpose
  left_inv := transpose_transpose
  right_inv := transpose_transpose

theorem transpose_one (D : Maya) : D.transpose.val.moment 1=D.val.moment 1 := by
  have hc := D.property
  rw [MayaDiagram.charge_eq] at hc
  change powerMoment (reflectOne D.val.H) 1-powerMoment (reflectOne D.val.P) 1=
    powerMoment D.val.P 1-powerMoment D.val.H 1
  rw [refl_first,refl_first]
  omega

theorem transpose_two (D : Maya) :
    D.transpose.val.moment 2=2*D.val.moment 1-D.val.moment 2 := by
  have hc := D.property
  rw [MayaDiagram.charge_eq] at hc
  change powerMoment (reflectOne D.val.H) 2-powerMoment (reflectOne D.val.P) 2=
    2*(powerMoment D.val.P 1-powerMoment D.val.H 1)-(powerMoment D.val.P 2-powerMoment D.val.H 2)
  rw [refl_second,refl_second]
  omega

theorem transpose_three (D : Maya) :
    D.transpose.val.moment 3=D.val.moment 3-3*D.val.moment 2+3*D.val.moment 1 := by
  have hc := D.property
  rw [MayaDiagram.charge_eq] at hc
  change powerMoment (reflectOne D.val.H) 3-powerMoment (reflectOne D.val.P) 3=
    (powerMoment D.val.P 3-powerMoment D.val.H 3)-3*(powerMoment D.val.P 2-powerMoment D.val.H 2)
      +3*(powerMoment D.val.P 1-powerMoment D.val.H 1)
  rw [refl_third,refl_third]
  omega

private theorem agree_transpose {D E : Maya}
    (h : ∀ i≤2, D.val.moment i=E.val.moment i) :
    ∀ i≤2, D.transpose.val.moment i=E.transpose.val.moment i := by
  intro i hi
  interval_cases i
  · exact D.transpose.property.trans E.transpose.property.symm
  · rw [transpose_one,transpose_one,h 1 (by decide)]
  · rw [transpose_two,transpose_two,h 1 (by decide),h 2 (by decide)]

end Maya

/-- A full cell is reflected to a full cell of the very same cardinality;
the third moment is distinguished on *every* reflected solution. -/
def mayaTransposeCell {m : ℕ}
    (C : SeparatedCell Maya (fun D i => D.val.moment i) 2 m) :
    SeparatedCell Maya (fun D i => D.val.moment i) 2 m := by
  apply C.transport (f:=Maya.transpose)
  · intro D _ E _ he
    exact Maya.transposeEquiv.injective he
  · intro D
    constructor
    · rintro ⟨E,hE,rfl⟩
      exact Maya.agree_transpose ((C.full E).mp hE)
    · intro h
      refine ⟨D.transpose,(C.full _).mpr ?_,D.transpose_transpose⟩
      simpa only [Maya.transpose_transpose] using (Maya.agree_transpose h)
  · intro D hD E hE he
    change D.transpose.val.moment 3=E.transpose.val.moment 3 at he
    rw [Maya.transpose_three,Maya.transpose_three] at he
    have h1 : D.val.moment 1=E.val.moment 1 :=
      (C.agrees hD (i:=1) (by decide)).trans (C.agrees hE (i:=1) (by decide)).symm
    have h2 : D.val.moment 2=E.val.moment 2 :=
      (C.agrees hD (i:=2) (by decide)).trans (C.agrees hE (i:=2) (by decide)).symm
    apply C.separates hD hE
    change D.val.moment 3=E.val.moment 3
    omega

@[simp] theorem mayaTransposeCell_rep {m : ℕ}
    (C : SeparatedCell Maya (fun D i => D.val.moment i) 2 m) :
    (mayaTransposeCell C).rep=C.rep.transpose := rfl

/-- Choose one of the two conjugate cells so that its second moment is at
most its mass; the dimension, mass, cardinality and separation are preserved. -/
theorem exists_normalized_maya_square_cell {m : ℕ}
    (C : SeparatedCell Maya (fun D i => D.val.moment i) 2 m) :
    ∃ C' : SeparatedCell Maya (fun D i => D.val.moment i) 2 m,
      C'.rep.mass=C.rep.mass ∧ C'.rep.val.moment 2≤C.rep.mass := by
  by_cases h : C.rep.val.moment 2≤C.rep.mass
  · exact ⟨C,rfl,h⟩
  · refine ⟨mayaTransposeCell C,C.rep.transpose_one,?_⟩
    rw [mayaTransposeCell_rep,Maya.transpose_two]
    change ¬ C.rep.val.moment 2≤C.rep.val.moment 1 at h
    change 2*C.rep.val.moment 1-C.rep.val.moment 2 ≤ C.rep.val.moment 1
    omega
end DistinctPower

#print axioms DistinctPower.Maya.transposeEquiv
#print axioms DistinctPower.Maya.transpose_three
#print axioms DistinctPower.mayaTransposeCell
#print axioms DistinctPower.exists_normalized_maya_square_cell
