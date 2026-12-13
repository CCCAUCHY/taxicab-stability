import Taxicab.Spectrum
import Taxicab.FortyOne

/- Each statement here pins an explicit type independently of its original name. -/
open Taxicab Taxicab.Review

example (j n : ℕ) : r j n = Nat.card {m : Multiset ℕ //
    m.card = j ∧ (m.map (fun v : ℕ => v^3)).sum = n ∧ 0 ∉ m} := rfl
example : ∀ n : ℕ, r 47 n ≠ 41 := benfieldLippardRoy_1_8
example : ∀ j n : ℕ, 98 ≤ j → r j n ≠ 90 := benfieldLippardRoy_1_9
example (J : ℕ) : (∀ j n : ℕ, J ≤ j → r j n ≠ 90) ↔ 97 ≤ J := cutoff97_minimal J
example : r 96 775 = 90 := ninety_at_96
example (n : ℕ) : r 96 n = 90 ↔ n = 775 := unique96 n
example (n : ℕ) : r 97 n = 94 ↔ n = 783 := unique97 n
example (j n : ℕ) (hj : 92 ≤ j) :
    (r j n = 90 ↔ j ≤ 96 ∧ n = j+679) ∧
    (r j n = 94 ↔ (j ≤ 97 ∧ n = j+686) ∨ (j ≤ 93 ∧ n = j+677)) := classify j n hj
example (J : ℕ) : (∀ j n : ℕ, J ≤ j → r j n ≠ 94) ↔ 98 ≤ J := cutoff98 J
example (J : ℕ) :
    (∀ j n : ℕ, J ≤ j → (r j n = 90 ↔ j ≤ 96 ∧ n = j+679)) ↔ 92 ≤ J := ninetyBoundary J
example (J : ℕ) :
    (∀ j n : ℕ, J ≤ j → (r j n = 94 ↔ j ≤ 97 ∧ n = j+686)) ↔ 94 ≤ J := ninetyFourBoundary J
example (j : ℕ) (h : 35 ≤ j) : (∃ n, r j n = 41) ↔ j ≠ 47 := spectrum41 j h
example (j : ℕ) (h : 35 ≤ j) : (∃ n, r j n = 90) ↔ j ≠ 55 ∧ j ≠ 66 ∧ j ≤ 96 := spectrum90 j h
example (j : ℕ) (h : 35 ≤ j) : (∃ n, r j n = 94) ↔ j ≠ 35 ∧ j ≠ 61 ∧ j ≤ 97 := spectrum94 j h
example (J : ℕ) :
    (∀ j : ℕ, J ≤ j → (r j (j+505) = 41 ∧ ∀ n, r j n = 41 → j+505 ≤ n))
      ↔ 64 ≤ J := cutoffFirst41 J
example (J : ℕ) : (∀ j e : ℕ, J ≤ j →
    (r j (j+e) = 41 ↔ e=505 ∨ e=516 ∨ e=529 ∨ e=546 ∨ e=555)) ↔ 78 ≤ J := cutoffAll41 J
example : r 148 1191 = 486 ∧ r 149 1192 = 487 := crossing
example (J : ℕ) :
    (∀ j e : ℕ, J ≤ j →
      min (r j (j+e)) 501 = min (r (j+1) (j+1+e)) 501) ↔ 149 ≤ J := cutoff149 J

#print axioms Taxicab.benfieldLippardRoy_1_8
#print axioms Taxicab.benfieldLippardRoy_1_9
#print axioms Taxicab.cutoff97_minimal
#print axioms Taxicab.ninety_at_96
#print axioms Taxicab.Review.unique96
#print axioms Taxicab.Review.unique97
#print axioms Taxicab.Review.classify
#print axioms Taxicab.Review.cutoff98
#print axioms Taxicab.Review.ninetyBoundary
#print axioms Taxicab.Review.ninetyFourBoundary
#print axioms Taxicab.Review.spectrum41
#print axioms Taxicab.Review.spectrum90
#print axioms Taxicab.Review.spectrum94
#print axioms Taxicab.Review.cutoffFirst41
#print axioms Taxicab.Review.cutoffAll41
#print axioms Taxicab.Review.crossing
#print axioms Taxicab.Review.cutoff149
