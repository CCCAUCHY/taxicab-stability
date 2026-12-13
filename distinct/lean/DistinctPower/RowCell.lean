import DistinctPower.Cells
import DistinctPower.Maya
import DistinctPower.Positivity

/-! Transport a *full* neutral cell to a full cell among arbitrary integer
sets in a sufficiently long positive row. Positivity is a conclusion of
two moment equalities for the competing set, never a restriction of the
target quantifier. -/
noncomputable section
namespace DistinctPower
open Classical

theorem powerMoment_sea_eq_staircasePower (j n : ℕ) :
    powerMoment (sea j) n = staircasePower j n := by
  induction j with
  | zero =>
    simp [powerMoment,sea,staircasePower,Finset.Icc_eq_empty_of_lt (show (0:ℤ)<1 by decide)]
  | succ j ih =>
    have hs : sea (j+1) = insert ((j:ℤ)+1) (sea j) := by
      ext x
      simp only [mem_sea,Finset.mem_insert,Nat.cast_add,Nat.cast_one]
      omega
    have hn : (j:ℤ)+1 ∉ sea j := by rw [mem_sea]; omega
    change powerMoment (sea (j+1)) n = _
    rw [hs,powerMoment,Finset.sum_insert hn]
    change ((j:ℤ)+1)^n + powerMoment (sea j) n = _
    rw [ih]
    simp only [staircasePower,Finset.sum_range_succ]
    ring

namespace Maya

/-- H contributes with a minus at degree two; no absolute value bound on
the signed square moment is needed here. -/
theorem moment_two_le_mass_sq (D : Maya) : D.val.moment 2 ≤ D.mass^2 := by
  have hH : 0 ≤ ∑ x ∈ D.val.H, -x :=
    Finset.sum_nonneg (fun x hx => neg_nonneg.mpr (D.val.nonpos x hx))
  have hP : (∑ x ∈ D.val.P, x) ≤ D.mass := by rw [D.mass_eq]; omega
  have hW : powerMoment D.val.P 2 ≤ ∑ x ∈ D.val.P, D.mass*x :=
    Finset.sum_le_sum (fun x hx => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (D.particle_le_mass hx) (D.val.positive _ hx).le)
  rw [← Finset.mul_sum] at hW
  have hm := mul_le_mul_of_nonneg_left hP D.mass_nonneg
  have hS : 0 ≤ powerMoment D.val.H 2 :=
    Finset.sum_nonneg (fun x _ => sq_nonneg x)
  change powerMoment D.val.P 2 - powerMoment D.val.H 2 ≤ D.mass^2
  rw [pow_two]
  omega

theorem two_rootsAt (D : Maya) (J : ℕ) (h : D.mass ≤ (J:ℤ)) :
    powerMoment (D.rootsAt J) 2 =
      powerMoment (sea J) 2 + 2*(J:ℤ)*D.mass+D.val.moment 2 := by
  rw [D.powerMoment_rootsAt J h]
  have hz : D.val.moment 0=0 := D.property
  norm_num [translatedVector,Finset.sum_range_succ,hz,Maya.mass] <;> ring

theorem rootsAt_sub_of_agree {D E : Maya} {J n : ℕ}
    (hD : D.mass ≤ (J:ℤ)) (hE : E.mass ≤ (J:ℤ))
    (h : ∀ i<n, D.val.moment i=E.val.moment i) :
    powerMoment (D.rootsAt J) n-powerMoment (E.rootsAt J) n =
      D.val.moment n-E.val.moment n := by
  rw [D.powerMoment_rootsAt J hD,E.powerMoment_rootsAt J hE]
  exact translatedVector_sub h _ _

/-- Truncating the translated vector loses no equation in either direction. -/
theorem rootsAt_agree_iff {D E : Maya} {J d : ℕ}
    (hD : D.mass ≤ (J:ℤ)) (hE : E.mass ≤ (J:ℤ)) :
    (∀ i≤d, powerMoment (D.rootsAt J) i=powerMoment (E.rootsAt J) i) ↔
    (∀ i≤d, D.val.moment i=E.val.moment i) := by
  constructor
  · intro h i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have hd := rootsAt_sub_of_agree (n:=i) hD hE
        (fun l hl => ih l hl (hl.le.trans hi))
      rw [h i hi,sub_self] at hd
      omega
  · intro h i hi
    have hd := rootsAt_sub_of_agree (n:=i) hD hE
      (fun l hl => h l (hl.le.trans hi))
    rw [h i hi,sub_self] at hd
    omega

theorem rootsAt_injective_of_mass_le {D E : Maya} {J : ℕ}
    (hD : D.mass ≤ (J:ℤ)) (hE : E.mass ≤ (J:ℤ))
    (he : D.rootsAt J=E.rootsAt J) : D=E := by
  have h : D.val.shift J=E.val.shift J := by
    apply MayaDiagram.ext
    · exact he
    · rw [D.no_holes_at J hD,E.no_holes_at J hE]
  apply Subtype.ext
  simpa only [MayaDiagram.unshift_shift] using congrArg (fun X : MayaDiagram => X.unshift J) h

end Maya

/-- Fixed sufficiently large row, with the lexicographically ordered
neutral data held fixed. The result is an exact fiber in the full space of
integer sets because zero and negative competitors have been excluded. -/
def rowCellAt {d m T J : ℕ} (hd : 2≤d)
    (C : SeparatedCell Maya (fun D i => D.val.moment i) d m)
    (hT : C.rep.mass=(T:ℤ)) (hJ : T+2≤J) (hgap : T^2<J) : RootCell d m := by
  have hTJ : (T:ℤ)≤(J:ℤ) := by omega
  have hrep : C.rep.mass≤(J:ℤ) := hT.le.trans hTJ
  have hmass (D : Maya) (hD : D∈C.members) : D.mass≤(J:ℤ) := by
    have he : D.mass=C.rep.mass := C.agrees hD (i:=1) (by omega)
    exact he.le.trans hrep
  apply C.transport (f:=fun D => D.rootsAt J)
  · intro D hD E hE he
    exact Maya.rootsAt_injective_of_mass_le (hmass D hD) (hmass E hE) he
  · intro R
    constructor
    · rintro ⟨D,hD,rfl⟩
      exact (Maya.rootsAt_agree_iff (hmass D hD) hrep).mpr ((C.full D).mp hD)
    · intro hR
      have hz : powerMoment R 0=powerMoment (C.rep.rootsAt J) 0 := hR 0 (by omega)
      simp only [powerMoment_zero,C.rep.card_rootsAt J hrep] at hz
      have hc : R.card=J := by omega
      have h1 : powerMoment R 1=powerMoment (sea J) 1+(T:ℤ) :=
        (hR 1 (by omega)).trans ((C.rep.one_rootsAt J hrep).trans (by rw [hT]))
      have h2 : powerMoment R 2=powerMoment (sea J) 2+2*(J:ℤ)*(T:ℤ)+C.rep.val.moment 2 :=
        (hR 2 hd).trans ((C.rep.two_rootsAt J hrep).trans (by rw [hT]))
      have hsq := C.rep.moment_two_le_mass_sq
      rw [hT] at hsq
      have hp : ∀ x∈R, 0<x := integer_root_set_positive_of_sq_lt hc hJ hgap hsq
        (by simpa only [powerMoment_sea_eq_staircasePower] using h1)
        (by simpa only [powerMoment_sea_eq_staircasePower] using h2)
      let D := Maya.ofRoots J R hc hp
      have hm : D.mass=(T:ℤ) := by
        rw [show D.mass=powerMoment R 1-powerMoment (sea J) 1 from Maya.mass_ofRoots J R hc hp,h1]
        ring
      have he : D.rootsAt J=R := Maya.rootsAt_ofRoots J R hc hp
      refine ⟨D,(C.full D).mpr ?_,he⟩
      apply (Maya.rootsAt_agree_iff (D:=D) (E:=C.rep) (d:=d) (hm.le.trans hTJ) hrep).mp
      simpa only [he] using hR
  · intro D hD E hE he
    have hdif := Maya.rootsAt_sub_of_agree (n:=d+1) (hmass D hD) (hmass E hE)
      (fun l hl => (C.agrees hD (i:=l) (by omega)).trans (C.agrees hE (i:=l) (by omega)).symm)
    change powerMoment (D.rootsAt J) (d+1)=powerMoment (E.rootsAt J) (d+1) at he
    rw [he,sub_self] at hdif
    apply C.separates hD hE
    change D.val.moment (d+1)=E.val.moment (d+1)
    omega

/-- Deterministic row J=T²+T+2; no proof of positivity is demanded of a
competing integer set. Every member is positive, not only the chosen rep. -/
theorem mayaCell_to_rootCell {d m : ℕ} (hd : 2≤d)
    (C : SeparatedCell Maya (fun D i => D.val.moment i) d m) :
    ∃ J : ℕ, ∃ B : RootCell d m, B.rep.card=J ∧
      (∀ R∈B.members, ∀ x∈R, 0<x) ∧
      powerMoment B.rep 1≤powerMoment (sea J) 1+(J:ℤ) := by
  let T := C.rep.mass.toNat
  have hT : C.rep.mass=(T:ℤ) := (Int.toNat_of_nonneg C.rep.mass_nonneg).symm
  let J := T^2+T+2
  have hJ : T+2≤J := by dsimp [J]; omega
  have hgap : T^2<J := by dsimp [J]; omega
  have hrep : C.rep.mass≤(J:ℤ) := by rw [hT]; omega
  let B := rowCellAt hd C hT hJ hgap
  refine ⟨J,B,C.rep.card_rootsAt J hrep,?_,?_⟩
  · intro R hR
    change R∈C.members.image (fun D => D.rootsAt J) at hR
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hR
    exact D.rootsAt_pos J
  · change powerMoment (C.rep.rootsAt J) 1 ≤ _
    rw [C.rep.one_rootsAt J hrep]
    omega

end DistinctPower

#print axioms DistinctPower.Maya.moment_two_le_mass_sq
#print axioms DistinctPower.Maya.rootsAt_agree_iff
#print axioms DistinctPower.rowCellAt
#print axioms DistinctPower.mayaCell_to_rootCell
