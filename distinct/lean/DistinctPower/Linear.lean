import DistinctPower.RowMinimum

/-! Distinct positive first powers.  This exceptional exponent has a finite
*decision criterion*, not universal existence for every exact multiplicity.
The finite coefficient sequence here is counted by neutral Maya diagrams
of mass t, equivalently by the ordinary (unrestricted) partitions of t. -/
noncomputable section
namespace DistinctPower

/-- Ordinary mass-t partition count in the finite particle/hole model. -/
def linearMassCount (t : ℕ) : ℕ := (massCatalogue t).card

def linearAdmissible (m : ℕ) : Finset ℕ :=
  (Finset.range (2*m)).filter (fun t => linearMassCount t=m)

theorem mem_linearAdmissible {t m : ℕ} :
    t ∈ linearAdmissible m ↔ t < 2*m ∧ linearMassCount t=m := by
  simp [linearAdmissible]

/-- At j≥t the row is already the entire finite mass-t catalogue. -/
def linearRowEquiv (j t : ℕ) (ht : t ≤ j) :
    PositiveRootFiber 1 j (powerMoment (sea j) 1+(t:ℤ)) ≃ ↥(massCatalogue t) :=
  (mayaMassEquivRoots j t ht).symm.trans (massCatalogueEquiv t)

theorem linear_card_stable (j t : ℕ) (ht : t ≤ j) :
    Nat.card (PositiveRootFiber 1 j (powerMoment (sea j) 1+(t:ℤ))) = linearMassCount t :=
  (Nat.card_congr (linearRowEquiv j t ht)).trans (Nat.card_eq_finsetCard _)

private instance finiteLinearRoots (j : ℕ) (n : ℤ) : Finite (PositiveRootFiber 1 j n) := by
  let embed (R : PositiveRootFiber 1 j n) : ↥(Finset.Icc (1:ℤ) n).powerset := by
    refine ⟨R.val,Finset.mem_powerset.mpr ?_⟩
    intro x hx
    have hs : (∑ y ∈ R.val, y)=n := by
      simpa only [powerMoment,pow_one] using R.2.2.2
    have he : x ≤ ∑ y ∈ R.val, y :=
      Finset.single_le_sum (fun y hy => (R.2.2.1 y hy).le) hx
    exact Finset.mem_Icc.mpr ⟨R.2.2.1 x hx,hs ▸ he⟩
  apply Finite.of_injective embed
  intro a b he
  exact Subtype.ext (congrArg (fun q : ↥(Finset.Icc (1:ℤ) n).powerset => q.val) he)

private theorem linear_sea_succ (j : ℕ) : sea (j+1) = insert ((j:ℤ)+1) (sea j) := by
  ext x
  simp only [mem_sea,Finset.mem_insert,Nat.cast_add,Nat.cast_one]
  omega

private theorem linear_base_succ (j : ℕ) :
    powerMoment (sea (j+1)) 1 = (j:ℤ)+1 + powerMoment (sea j) 1 := by
  have hn : (j:ℤ)+1 ∉ sea j := by simp
  rw [linear_sea_succ,powerMoment,Finset.sum_insert hn,pow_one]
  rfl

private def lowerTop (n b : ℕ) : ℤ := (n:ℤ)+1+(b:ℤ)
private def upperTop (n t b : ℕ) : ℤ := (n:ℤ)+2+(t:ℤ)-(b:ℤ)

private def twoTops (n t b : ℕ) : Finset ℤ :=
  insert (upperTop n t b) (insert (lowerTop n b) (sea n))

private theorem twoTop_bounds {n t b : ℕ} (h : b<t/2+1) :
    (n:ℤ) < lowerTop n b ∧ lowerTop n b < upperTop n t b := by
  have h2 : (2:ℤ)*(b:ℤ) ≤ (t:ℤ) := by exact_mod_cast (show 2*b≤t by omega)
  unfold lowerTop upperTop
  omega

/-- Keep 1,…,n fixed and distribute t between the next two distinct roots.
The amount attached to the smaller new root is recoverable from the set. -/
private def twoTopRep (n t : ℕ) (b : Fin (t/2+1)) :
    PositiveRootFiber 1 (n+2) (powerMoment (sea (n+2)) 1+(t:ℤ)) := by
  refine ⟨twoTops n t b,?_⟩
  obtain ⟨h1,h2⟩ := twoTop_bounds (n:=n) b.isLt
  have hlow : lowerTop n b ∉ sea n := fun h => h1.not_ge (mem_sea.mp h).2
  have hhi : upperTop n t b ∉ insert (lowerTop n b) (sea n) := by
    intro h
    rcases Finset.mem_insert.mp h with he|he
    · omega
    · have hq := (mem_sea.mp he).2; omega
  refine ⟨?_,?_,?_⟩
  · simp only [twoTops,Finset.card_insert_of_notMem hhi,Finset.card_insert_of_notMem hlow,
      card_sea]
  · intro x hx
    rcases Finset.mem_insert.mp hx with he|he
    · omega
    rcases Finset.mem_insert.mp he with he|he
    · omega
    exact (mem_sea.mp he).1
  · change powerMoment (insert (upperTop n t b) (insert (lowerTop n b) (sea n))) 1 =
      powerMoment (sea ((n+1)+1)) 1+(t:ℤ)
    rw [linear_base_succ,linear_base_succ]
    unfold powerMoment
    rw [Finset.sum_insert hhi,Finset.sum_insert hlow]
    simp only [pow_one,upperTop,lowerTop,Nat.cast_add,Nat.cast_one]
    ring

private theorem twoTop_injective (n t : ℕ) : Function.Injective (twoTopRep n t) := by
  intro b c he
  have hs : twoTops n t b = twoTops n t c := congrArg Subtype.val he
  have hb : lowerTop n b ∈ twoTops n t c := hs ▸
    (show lowerTop n b ∈ twoTops n t b by simp [twoTops])
  have hc : lowerTop n c ∈ twoTops n t b := hs.symm ▸
    (show lowerTop n c ∈ twoTops n t c by simp [twoTops])
  obtain ⟨hlb,hub⟩ := twoTop_bounds (n:=n) b.isLt
  obtain ⟨hlc,huc⟩ := twoTop_bounds (n:=n) c.isLt
  simp only [twoTops,Finset.mem_insert,mem_sea] at hb hc
  have hl : lowerTop n b = lowerTop n c := by omega
  apply Fin.ext
  unfold lowerTop at hl
  omega

theorem linear_row_lower {j : ℕ} (hj : 2 ≤ j) (t : ℕ) :
    t/2+1 ≤ Nat.card (PositiveRootFiber 1 j (powerMoment (sea j) 1+(t:ℤ))) := by
  obtain ⟨n,rfl⟩ : ∃ n, j=n+2 := ⟨j-2,by omega⟩
  have h := Nat.card_le_card_of_injective (twoTopRep n t) (twoTop_injective n t)
  simpa only [Nat.card_fin] using h

/-- Exact decision, not only existence: all values realizing multiplicity m
in *each* sufficiently large row lie in the same finite translated set. -/
theorem linear_row_exact_iff {m j : ℕ} (hm : 0 < m) (hj : 2 ≤ j) (hb : 2*m ≤ j) (n : ℤ) :
    Nat.card (PositiveRootFiber 1 j n)=m ↔
      ∃ t ∈ linearAdmissible m, n=powerMoment (sea j) 1+(t:ℤ) := by
  constructor
  · intro h
    have hpos : 0 < Nat.card (PositiveRootFiber 1 j n) := h.symm ▸ hm
    obtain ⟨R⟩ := (Nat.card_pos_iff.mp hpos).1
    let D := Maya.ofRoots j R.val R.2.1 R.2.2.1
    let t := D.mass.toNat
    have hD : D.mass=n-powerMoment (sea j) 1 :=
      (Maya.mass_ofRoots j R.val R.2.1 R.2.2.1).trans (by rw [R.2.2.2])
    have ht : D.mass=(t:ℤ) := (Int.toNat_of_nonneg D.mass_nonneg).symm
    have hn : n=powerMoment (sea j) 1+(t:ℤ) := by omega
    have hrow := linear_row_lower hj t
    rw [←hn,h] at hrow
    have hsmall : t<2*m := by omega
    have hct := linear_card_stable j t (by omega)
    rw [←hn,h] at hct
    exact ⟨t,mem_linearAdmissible.mpr ⟨hsmall,hct.symm⟩,hn⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨hs,he⟩ := mem_linearAdmissible.mp ht
    exact (linear_card_stable j t (by omega)).trans he

theorem linear_first_of_nonempty {j m : ℕ} (hm : 0 < m) (hj : 2 ≤ j) (hb : 2*m ≤ j)
    (hit : (linearAdmissible m).Nonempty) :
    FirstPositiveRowMultiplicity 1 j m
      (powerMoment (sea j) 1+((linearAdmissible m).min' hit:ℕ)) := by
  let s := (linearAdmissible m).min' hit
  have hs : s∈linearAdmissible m := (linearAdmissible m).min'_mem hit
  have hz : (1:ℤ) ∈ sea j := mem_sea.mpr ⟨by decide, by exact_mod_cast (show 1 ≤ j by omega)⟩
  have hp : 0 < powerMoment (sea j) 1 := Finset.sum_pos'
    (fun x hx => pow_nonneg (mem_sea.mp hx).1.le 1) ⟨1,hz,by norm_num⟩
  refine ⟨by positivity,(linear_row_exact_iff hm hj hb _).mpr ⟨s,hs,rfl⟩,?_⟩
  intro n hn he
  obtain ⟨t,ht,hnt⟩ := (linear_row_exact_iff hm hj hb n).mp he
  have hle : s≤t := (linearAdmissible m).min'_le t ht
  change n < powerMoment (sea j) 1+(s:ℤ) at hn
  omega

theorem linear_no_value_of_empty {j m : ℕ} (hm : 0 < m) (hj : 2 ≤ j) (hb : 2*m ≤ j)
    (miss : linearAdmissible m=∅) :
    ∀ n : ℤ, Nat.card (PositiveRootFiber 1 j n)≠m := by
  intro n he
  obtain ⟨t,ht,_⟩ := (linear_row_exact_iff hm hj hb n).mp he
  simp [miss] at ht

theorem linear_massCount_zero : linearMassCount 0=1 := by decide +kernel
theorem linear_massCount_one : linearMassCount 1=1 := by decide +kernel

/-- Multiplicity one starts at the unshifted staircase, despite the fact
that the next mass also has partition count one. -/
theorem linear_first_single {j : ℕ} (hj : 2 ≤ j) :
    FirstPositiveRowMultiplicity 1 j 1 (powerMoment (sea j) 1) := by
  have h0 : 0∈linearAdmissible 1 := mem_linearAdmissible.mpr ⟨by decide,linear_massCount_zero⟩
  let hit : (linearAdmissible 1).Nonempty := ⟨0,h0⟩
  have hmin : (linearAdmissible 1).min' hit=0 := Nat.eq_zero_of_le_zero
    ((linearAdmissible 1).min'_le 0 h0)
  simpa only [hmin,Nat.cast_zero,add_zero] using
    linear_first_of_nonempty (by decide : 0 < 1) hj (by omega) hit

end DistinctPower
#print axioms DistinctPower.linear_row_exact_iff
#print axioms DistinctPower.linear_first_of_nonempty
#print axioms DistinctPower.linear_no_value_of_empty
