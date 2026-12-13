import Taxicab.Isolated
import Taxicab.Witness
import Taxicab.Joint

/- Domain of these three complete existence tests is j >= 35. -/
namespace Taxicab.Review
open Taxicab.Isolated

theorem spectrum41 (j : ℕ) (hj : 35 ≤ j) :
    (∃ n, r j n = 41) ↔ j ≠ 47 := by
  constructor
  · rintro ⟨n,hn⟩ rfl
    exact benfieldLippardRoy_1_8 n hn
  · intro h
    by_cases hi : 72 ≤ j
    · exact ⟨_, fixed41 j hi⟩
    exact witness41 j hj (by omega) h

theorem spectrum90 (j : ℕ) (hj : 35 ≤ j) :
    (∃ n, r j n = 90) ↔ j ≠ 55 ∧ j ≠ 66 ∧ j ≤ 96 := by
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      exact missing55 n hn
    · rintro rfl
      exact missing66 n hn
    · by_contra! hc
      exact noNinety_of_ge97 j n (by omega) hn
  · rintro ⟨a,b,c⟩
    by_cases hi : 92 ≤ j
    · exact ⟨j+679,(classify j (j+679) hi).1.mpr ⟨c,rfl⟩⟩
    exact witness90 j hj (by omega) a b

theorem spectrum94 (j : ℕ) (hj : 35 ≤ j) :
    (∃ n, r j n = 94) ↔ j ≠ 35 ∧ j ≠ 61 ∧ j ≤ 97 := by
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      exact missing35 n hn
    · rintro rfl
      exact missing61 n hn
    · by_contra! hc
      exact (cutoff98 98).mpr le_rfl j n (by omega) hn
  · rintro ⟨a,b,c⟩
    by_cases hi : 92 ≤ j
    · exact ⟨j+686,(classify j (j+686) hi).2.mpr (.inl ⟨c,rfl⟩)⟩
    exact witness94 j hj (by omega) a b

end Taxicab.Review

#print axioms Taxicab.Review.spectrum41
#print axioms Taxicab.Review.spectrum90
#print axioms Taxicab.Review.spectrum94
