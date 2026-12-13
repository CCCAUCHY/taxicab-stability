import Taxicab.CubeCover
import Taxicab.Padding
import Taxicab.FiniteCounts

/-! Two exact exclusions for unordered positive-cube representations.
The exclusion of 90 holds from 97 summands, with a witness at 96 proving
that this uniform starting value is best possible. -/
namespace Taxicab

private theorem tail47 {n : ℕ} (hn : 699 ≤ n) : 41 < r 47 n := by
  apply r_tail_19 cubeCover (a := 28) (S := 699) (m := 41) (by decide) _ hn
  intro t hlo hhi
  have hz : 699-t ≤ 19 := by omega
  have hb := block28 (699-t) hz
  rw [show 699-(699-t) = t by omega] at hb
  omega

private theorem tail97 {n : ℕ} (hn : 786 ≤ n) : 90 < r 97 n := by
  apply r_tail_19 cubeCover (a := 78) (S := 786) (m := 90) (by decide) _ hn
  intro t hlo hhi
  have hz : 786-t ≤ 19 := by omega
  have hb := block78 (786-t) hz
  rw [show 786-(786-t) = t by omega] at hb
  omega

private theorem tail98 {n : ℕ} (hn : 787 ≤ n) : 90 < r 98 n := by
  apply r_tail_19 cubeCover (a := 79) (S := 787) (m := 90) (by decide) _ hn
  intro t hlo hhi
  have hz : 787-t ≤ 19 := by omega
  have hb := block79 (787-t) hz
  rw [show 787-(787-t) = t by omega] at hb
  omega

private theorem noNinety97 (n : ℕ) : r 97 n ≠ 90 := by
  by_cases hn : n < 786
  · exact small97 n hn
  · exact ne_of_gt (tail97 (by omega))

private theorem noNinety98 (n : ℕ) : r 98 n ≠ 90 := by
  by_cases hn : n < 787
  · exact small98 n hn
  · exact ne_of_gt (tail98 (by omega))

/-- The 98-summand auxiliary argument uses the stable excess range through 688. -/
private theorem noNinety_ge98 (j n : ℕ) (hj : 98 ≤ j) : r j n ≠ 90 := by
  by_cases hn : n < j
  · rw [r_zero_of_lt hn]
    decide
  · let e := n-j
    have hnj : n = j+e := by dsimp [e]; omega
    by_cases hs : e ≤ 688
    · rw [hnj, r_stable_98 hj hs]
      exact noNinety98 _
    · have ht := tail98 (n := 98+e) (by omega)
      have hp := r_pad_ones 98 (98+e) (j-98)
      rw [show 98+(j-98) = j by omega, show 98+e+(j-98) = n by omega] at hp
      exact ne_of_gt (lt_of_lt_of_le ht hp)

/-- Conjecture 1.8 of Benfield, Lippard, and Roy. -/
theorem benfieldLippardRoy_1_8 (n : ℕ) : r 47 n ≠ 41 := by
  by_cases hn : n < 699
  · exact small47 n hn
  · exact ne_of_gt (tail47 (by omega))

/-- The sharp uniform exclusion: no length at least 97 admits exactly 90. -/
theorem noNinety_of_ge97 (j n : ℕ) (hj : 97 ≤ j) : r j n ≠ 90 := by
  by_cases h : j = 97
  · subst j
    exact noNinety97 n
  · exact noNinety_ge98 j n (by omega)

/-- A sharpness witness: exactly 90 unordered representations by 96 positive cubes. -/
theorem ninety_at_96 : r 96 775 = 90 := count96At775

/-- The exclusion and the counterexample immediately below its starting value. -/
theorem cutoff97_sharp :
    (∀ j n : ℕ, 97 ≤ j → r j n ≠ 90) ∧ r 96 775 = 90 :=
  ⟨noNinety_of_ge97, ninety_at_96⟩

/-- A uniform exclusion begins at J exactly when J is at least 97. -/
theorem cutoff97_minimal (J : ℕ) :
    (∀ j n : ℕ, J ≤ j → r j n ≠ 90) ↔ 97 ≤ J := by
  constructor
  · intro h
    by_contra! hJ
    have h96 : J ≤ 96 := by omega
    exact h 96 775 h96 ninety_at_96
  · intro hJ j n hj
    exact noNinety_of_ge97 j n (by omega)

/-- The original Conjecture 1.9 is a corollary of the sharp uniform exclusion. -/
theorem benfieldLippardRoy_1_9 (j n : ℕ) (hj : 98 ≤ j) : r j n ≠ 90 :=
  noNinety_of_ge97 j n (by omega)

end Taxicab

#print axioms Taxicab.benfieldLippardRoy_1_8
#print axioms Taxicab.noNinety_of_ge97
#print axioms Taxicab.ninety_at_96
#print axioms Taxicab.cutoff97_sharp
#print axioms Taxicab.cutoff97_minimal
#print axioms Taxicab.benfieldLippardRoy_1_9
