import DistinctPower.RowWindow
import DistinctPower.Cells

/-! The least target of an *attained* positive intrinsic frequency is eventually
one fixed binomial polynomial above the staircase.  The row fiber consists of
actual sets of distinct positive integer roots, not lists or labeled tuples. -/
noncomputable section
namespace DistinctPower
open Classical

def PositiveRootFiber (k j : ℕ) (n : ℤ) :=
  {R : Finset ℤ // R.card=j ∧ (∀ x ∈ R, 0 < x) ∧ powerMoment R k=n}

def FirstPositiveRowMultiplicity (k j m : ℕ) (n : ℤ) : Prop :=
  0 < n ∧ Nat.card (PositiveRootFiber k j n)=m ∧
    ∀ z : ℤ, z < n → Nat.card (PositiveRootFiber k j z)≠m

private def RowTarget {k : ℕ} (j : ℕ) (v : PowerProfile k) : ℤ :=
  powerMoment (sea j) k+profileEnergy v j

private def WindowSort (k T j : ℕ) : Prop :=
  ∀ v ∈ profileWindow k T, ∀ w ∈ profileWindow k T,
    profileLexLT v w → profileEnergy v j < profileEnergy w j

private def WindowCut (k T j : ℕ) : Prop :=
  ∀ R : Finset ℤ, ∀ hc : R.card=j, ∀ hp : ∀ x∈R, 0 < x, ∀ v∈profileWindow k T,
    powerMoment R k ≤ RowTarget j v → (Maya.ofRoots j R hc hp).mass ≤ (T:ℤ)

private theorem window_profile_eq {k T j : ℕ} (hs : WindowSort k T j)
    {v w : PowerProfile k} (hv : v∈profileWindow k T) (hw : w∈profileWindow k T)
    (he : profileEnergy v j=profileEnergy w j) : v=w := by
  rcases lt_trichotomy (toLex v) (toLex w) with h|h|h
  · exact False.elim ((hs v hv w hw h).ne he)
  · exact toLex.injective h
  · exact False.elim ((hs w hw v hv h).ne he.symm)

private theorem window_profile_lt {k T j : ℕ} (hs : WindowSort k T j)
    {v w : PowerProfile k} (hv : v∈profileWindow k T) (hw : w∈profileWindow k T)
    (he : profileEnergy v j < profileEnergy w j) : profileLexLT v w := by
  rcases lt_trichotomy (toLex v) (toLex w) with h|h|h
  · exact h
  · exact False.elim (he.ne (congrArg (fun a : PowerProfile k => profileEnergy a j)
      (toLex.injective h)))
  · exact False.elim (he.not_gt (hs w hw v hv h))

private theorem window_mem_of_mass_le {k T : ℕ} (D : Maya) (hd : D.mass ≤ (T:ℤ)) :
    intrinsicProfile k D ∈ profileWindow k T := by
  have hM := D.mass_nonneg
  apply mem_profileWindow.mpr
  refine ⟨D.mass.toNat,by omega,intrinsicMultiplicity_pos_iff.mpr ⟨D,?_,rfl⟩⟩
  exact (Int.toNat_of_nonneg hM).symm

private def rowEncode {k j T t : ℕ} {v : PowerProfile k} (hk : 0 < k)
    (hs : WindowSort k T j) (hcut : WindowCut k T j) (hw : v∈profileWindow k T)
    (hcoord : v ⟨0,hk⟩=(t:ℤ)) (R : PositiveRootFiber k j (RowTarget j v)) :
    IntrinsicFiber k t v := by
  let D := Maya.ofRoots j R.val R.2.1 R.2.2.1
  refine ⟨D,?_⟩
  have hm : D.mass ≤ (T:ℤ) := hcut R.val R.2.1 R.2.2.1 v hw R.2.2.2.le
  have he : profileEnergy (intrinsicProfile k D) j=profileEnergy v j :=
    add_left_cancel ((row_powerMoment_profile hk R.val R.2.1 R.2.2.1).symm.trans R.2.2.2)
  have hp := window_profile_eq hs (window_mem_of_mass_le D hm) hw he
  exact ⟨(congrFun hp ⟨0,hk⟩).trans hcoord,hp⟩

private def rowDecode {k t j : ℕ} {v : PowerProfile k} (hk : 0 < k) (ht : t ≤ j)
    (D : IntrinsicFiber k t v) : PositiveRootFiber k j (RowTarget j v) := by
  have hm : D.val.mass ≤ (j:ℤ) := by rw [D.2.1]; exact_mod_cast ht
  refine ⟨D.val.rootsAt j,D.val.card_rootsAt j hm,D.val.rootsAt_pos j,?_⟩
  change powerMoment (D.val.rootsAt j) k = powerMoment (sea j) k + profileEnergy v j
  rw [row_powerMoment_profile hk _ (D.val.card_rootsAt j hm) (D.val.rootsAt_pos j),
    Maya.ofRoots_rootsAt D.val j hm,D.2.2]

private def rowFiberEquiv {k T j t : ℕ} {v : PowerProfile k} (hk : 0 < k)
    (hs : WindowSort k T j) (hcut : WindowCut k T j) (ht : t ≤ j)
    (hw : v∈profileWindow k T) (hv : v ⟨0,hk⟩=(t:ℤ)) :
    PositiveRootFiber k j (RowTarget j v) ≃ IntrinsicFiber k t v where
  toFun := rowEncode hk hs hcut hw hv
  invFun := rowDecode hk ht
  left_inv r := Subtype.ext (Maya.rootsAt_ofRoots j r.val r.2.1 r.2.2.1)
  right_inv d := by
    apply Subtype.ext
    exact Maya.ofRoots_rootsAt d.val j (by rw [d.2.1]; exact_mod_cast ht)

/-- The whole fiber of positive unordered root sets, including exclusion of
all higher masses, not only a list of representations with the right sum. -/
theorem eventual_positiveRootFiber_equiv {k t : ℕ} (hk : 0 < k) (v : PowerProfile k)
    (hv : 0 < intrinsicMultiplicity k t v) :
    ∃ N : ℕ, ∀ j ≥ N, Nonempty (PositiveRootFiber k j
      (powerMoment (sea j) k+profileEnergy v j) ≃ IntrinsicFiber k t v) := by
  obtain ⟨N,hN,hwin⟩ := row_window_eventually hk t
  refine ⟨N,fun j hj => ?_⟩
  obtain ⟨hs,hcut⟩ := hwin j hj
  exact ⟨rowFiberEquiv hk hs hcut (hN.trans hj) (mem_profileWindow.mpr ⟨t,le_rfl,hv⟩)
    (first_coordinate_of_pos hk hv)⟩

private theorem fiberCard_window {k T j t : ℕ} {v : PowerProfile k} (hk : 0 < k)
    (hs : WindowSort k T j) (hcut : WindowCut k T j) (ht : t ≤ j)
    (hw : v∈profileWindow k T) (hv : v ⟨0,hk⟩=(t:ℤ)) :
    Nat.card (PositiveRootFiber k j (RowTarget j v))=intrinsicMultiplicity k t v :=
  (Nat.card_congr (rowFiberEquiv hk hs hcut ht hw hv)).trans (intrinsicFiber_card k t v)

/-- Finite first-profile choice plus eventual lexicographic separation yields
the least positive integer with exactly the given number of representations.
The binomial polynomial is independent of j apart from its argument. -/
theorem eventual_first_positive_roots_at_chosen {k m t : ℕ} (hk : 0 < k) (hm : 0 < m)
    (v : PowerProfile k) (hv : intrinsicMultiplicity k t v=m)
    (hmass : ∀ s : ℕ, s < t → ∀ w : PowerProfile k, intrinsicMultiplicity k s w≠m)
    (hlex : ∀ w : PowerProfile k, profileLexLT w v → intrinsicMultiplicity k t w≠m) :
    ∃ N : ℕ, ∀ j ≥ N, FirstPositiveRowMultiplicity k j m
      (powerMoment (sea j) k+profileEnergy v j) := by
  have hvpos : 0 < intrinsicMultiplicity k t v := hv.symm ▸ hm
  have hvw : v∈profileWindow k t := mem_profileWindow.mpr ⟨t,le_rfl,hvpos⟩
  have hv0 := first_coordinate_of_pos hk hvpos
  obtain ⟨N,hN,hwin⟩ := row_window_eventually hk t
  refine ⟨max N 1,fun j hj => ?_⟩
  have hjN := (le_max_left N 1).trans hj
  have hj1 := (le_max_right N 1).trans hj
  obtain ⟨hs,hcut⟩ := hwin j hjN
  have hc := (fiberCard_window hk hs hcut (hN.trans hjN) hvw hv0).trans hv
  have pos : 0 < RowTarget j v := by
    have hn : 0 < Nat.card (PositiveRootFiber k j (RowTarget j v)) := hc.symm ▸ hm
    obtain ⟨R⟩ := (Nat.card_pos_iff.mp hn).1
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < R.val.card by rw [R.2.1]; omega)
    have HH : 0 < powerMoment R.val k := Finset.sum_pos'
      (fun x hx => pow_nonneg (R.2.2.1 x hx).le k) ⟨z,hz,pow_pos (R.2.2.1 z hz) k⟩
    exact R.2.2.2 ▸ HH
  refine ⟨pos,hc,?_⟩
  intro y hy hycount
  have hpos : 0 < Nat.card (PositiveRootFiber k j y) := hycount.symm ▸ hm
  obtain ⟨R⟩ := (Nat.card_pos_iff.mp hpos).1
  let D := Maya.ofRoots j R.val R.2.1 R.2.2.1
  let w := intrinsicProfile k D
  have hcost : powerMoment R.val k ≤ RowTarget j v := R.2.2.2.le.trans hy.le
  have hdm : D.mass ≤ (t:ℤ) := hcut R.val R.2.1 R.2.2.1 v hvw hcost
  have hd0 := D.mass_nonneg
  let s := D.mass.toNat
  have hds : D.mass=(s:ℤ) := (Int.toNat_of_nonneg hd0).symm
  have hst : s ≤ t := by omega
  have hww : w∈profileWindow k t := window_mem_of_mass_le D hdm
  have hyt : y=RowTarget j w := R.2.2.2.symm.trans (row_powerMoment_profile hk R.val R.2.1 R.2.2.1)
  have hlt : profileEnergy w j < profileEnergy v j := by
    change y < RowTarget j v at hy
    rw [hyt] at hy
    exact (add_lt_add_iff_left _).mp hy
  have hearly := window_profile_lt hs hww hvw hlt
  have hcard := fiberCard_window (t:=s) (v:=w) hk hs hcut (hst.trans (hN.trans hjN)) hww hds
  rw [← hyt] at hcard
  have hwcount := hcard.symm.trans hycount
  rcases lt_or_eq_of_le hst with hsmall | heq
  · exact hmass s hsmall w hwcount
  · subst t
    exact hlex w hearly hwcount

/-- The very same polynomial witness carries the two minimality certificates:
no smaller mass, then no earlier moment vector at the chosen mass. -/
theorem eventual_first_positive_roots_first_certificate {k m : ℕ} (hk : 0 < k)
    (hm : 0 < m) (hit : ∃ t : ℕ, ∃ v : PowerProfile k, intrinsicMultiplicity k t v=m) :
    ∃ (t : ℕ) (v : PowerProfile k) (N : ℕ), intrinsicMultiplicity k t v=m ∧
      (∀ s : ℕ, s < t → ∀ w : PowerProfile k, intrinsicMultiplicity k s w≠m) ∧
      (∀ w : PowerProfile k, profileLexLT w v → intrinsicMultiplicity k t w≠m) ∧
      ∀ j ≥ N, FirstPositiveRowMultiplicity k j m (powerMoment (sea j) k+profileEnergy v j) := by
  obtain ⟨t,v,hv,hmass,hlex⟩ := exists_first_profile hm hit
  obtain ⟨N,hN⟩ := eventual_first_positive_roots_at_chosen hk hm v hv hmass hlex
  exact ⟨t,v,N,hv,hmass,hlex,hN⟩

/-- Original simple endpoint, retaining precisely its original signature. -/
theorem eventual_first_positive_roots_of_attained {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hit : ∃ t : ℕ, ∃ v : PowerProfile k, intrinsicMultiplicity k t v=m) :
    ∃ (t : ℕ) (v : PowerProfile k) (N : ℕ), intrinsicMultiplicity k t v=m ∧
      ∀ j ≥ N, FirstPositiveRowMultiplicity k j m (powerMoment (sea j) k+profileEnergy v j) := by
  obtain ⟨t,v,N,hv,_,_,hN⟩ := eventual_first_positive_roots_first_certificate hk hm hit
  exact ⟨t,v,N,hv,hN⟩

/-- Turn a complete separated Maya cell into the simple attainment premise.
Separation by the next moment is not necessary for this last step. -/
theorem intrinsic_attained_of_separated_cell {k m : ℕ} (hk : 0 < k)
    (C : SeparatedCell Maya (fun D i => D.val.moment i) k m) :
    ∃ t : ℕ, ∃ v : PowerProfile k, intrinsicMultiplicity k t v=m := by
  let t := C.rep.mass.toNat
  let v := intrinsicProfile k C.rep
  have ht : C.rep.mass=(t:ℤ) := (Int.toNat_of_nonneg C.rep.mass_nonneg).symm
  have same : intrinsicCatalogue k t v=C.members := by
    ext D
    rw [mem_intrinsicCatalogue,C.full]
    constructor
    · rintro ⟨_,he⟩ i hi
      by_cases hzero : i=0
      · subst i
        exact D.property.trans C.rep.property.symm
      · exact (intrinsicProfile_eq_iff (f:=C.rep.val.moment)).mp he i (by omega) hi
    · intro hh
      exact ⟨(hh 1 hk).trans ht,(intrinsicProfile_eq_iff (f:=C.rep.val.moment)).mpr
        (fun i _ hi => hh i hi)⟩
  exact ⟨t,v,by rw [intrinsicMultiplicity,same,C.card]⟩

theorem eventual_first_positive_roots_of_cell {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (C : SeparatedCell Maya (fun D i => D.val.moment i) k m) :
    ∃ (t : ℕ) (v : PowerProfile k) (N : ℕ), intrinsicMultiplicity k t v=m ∧
      ∀ j ≥ N, FirstPositiveRowMultiplicity k j m (powerMoment (sea j) k+profileEnergy v j) :=
  eventual_first_positive_roots_of_attained (by omega) hm
    (intrinsic_attained_of_separated_cell (by omega) C)

end DistinctPower

#print axioms DistinctPower.eventual_positiveRootFiber_equiv
#print axioms DistinctPower.eventual_first_positive_roots_first_certificate
#print axioms DistinctPower.eventual_first_positive_roots_of_attained
#print axioms DistinctPower.eventual_first_positive_roots_of_cell
