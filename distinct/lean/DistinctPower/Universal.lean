import DistinctPower.AllCells
import DistinctPower.RowMinimum
import DistinctPower.Linear

/-! End behavior for the *distinct positive summand* Taxicab branch of
Benfield–Lippard–Roy, Question 8.2. Not prime, coprime, signed, or Goldbach.
The counts are of unordered sets of distinct positive integers. -/
namespace DistinctPower

/-- Finiteness of every fiber, including for negative or zero integer targets.
The conventions for Nat.card of infinite types are therefore immaterial. -/
theorem positiveRootFiber_finite {k j : ℕ} (hk : 0 < k) (n : ℤ) :
    Finite (PositiveRootFiber k j n) := by
  classical
  let A := (Finset.Icc (1:ℤ) n).powerset
  have inside (R : PositiveRootFiber k j n) : R.val∈A := by
    apply Finset.mem_powerset.mpr
    intro x hx
    have hp := R.property.2.1 x hx
    have hx1 : (1:ℤ) ≤ x := by omega
    have hxk : x ≤ x^k := by simpa using pow_le_pow_right₀ hx1 hk
    have hsum : x^k ≤ powerMoment R.val k :=
      Finset.single_le_sum (f:=fun y : ℤ => y^k)
        (fun y hy => pow_nonneg (R.property.2.1 y hy).le k) hx
    exact Finset.mem_Icc.mpr ⟨hx1,(hxk.trans hsum).trans_eq R.property.2.2⟩
  let f : PositiveRootFiber k j n → ↥A := fun R => ⟨R.val,inside R⟩
  exact Finite.of_injective f (fun X Y h => Subtype.ext (congrArg (fun u : ↥A => u.val) h))

/-- The least value represented in exactly m ways is eventually one fixed
binomial polynomial above the j-term staircase. -/
theorem distinct_power_taxicab_end_behavior {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) :
    ∃ (t : ℕ) (v : PowerProfile k) (N : ℕ), intrinsicMultiplicity k t v=m ∧
      ∀ j ≥ N, FirstPositiveRowMultiplicity k j m (powerMoment (sea j) k+profileEnergy v j) := by
  exact eventual_first_positive_roots_of_attained (by omega) hm (all_intrinsic_multiplicities hk hm)

/-- The actual polynomial coefficients are selected by the first mass t
having the requested frequency, and then by the first intrinsic vector at t. -/
theorem distinct_power_taxicab_lex_first {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) :
    ∃ (t : ℕ) (v : PowerProfile k) (N : ℕ), intrinsicMultiplicity k t v=m ∧
      (∀ s : ℕ, s < t → ∀ w : PowerProfile k, intrinsicMultiplicity k s w≠m) ∧
      (∀ w : PowerProfile k, profileLexLT w v → intrinsicMultiplicity k t w≠m) ∧
      ∀ j ≥ N, FirstPositiveRowMultiplicity k j m (powerMoment (sea j) k+profileEnergy v j) :=
  eventual_first_positive_roots_first_certificate (by omega) hm (all_intrinsic_multiplicities hk hm)

end DistinctPower

#print axioms DistinctPower.positiveRootFiber_finite
#print axioms DistinctPower.distinct_power_taxicab_end_behavior
