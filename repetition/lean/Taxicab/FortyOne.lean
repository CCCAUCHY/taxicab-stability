import Taxicab.Boundary
import Taxicab.FortyOneData

/- Distinguish stability of the least solution from stability of the full fiber. -/
namespace Taxicab.Review
open Taxicab.FortyOneData

private theorem monotoneQ {i j e : ℕ} (h : i ≤ j) : r i (i+e) ≤ r j (j+e) := by
  have p := r_pad_ones i (i+e) (j-i)
  rw [show i+(j-i)=j by omega, show i+e+(j-i)=j+e by omega] at p
  exact p

private theorem upperQ {j e : ℕ} (h : e < 652) : r j (j+e) ≤ r 93 (93+e) := by
  by_cases hj : j ≤ 93
  · exact monotoneQ hj
  rw [stable (i:=93) (by omega) (by omega)]

private theorem before41 {j e : ℕ} (hj : 64 ≤ j) (he : e < 505) : r j (j+e) ≠ 41 := by
  have h : quick 7 93 (93+e) < 41 ∨ 41 < quick 7 64 (64+e) :=
    of_decide_eq_true (belowAll e (Nat.zero_le e) he)
  have ub := upperQ (j:=j) (e:=e) (by omega)
  have lb := monotoneQ (e:=e) hj
  rw [r_eq_quick (k:=7) (j:=93) (by norm_num; omega)] at ub
  rw [r_eq_quick (k:=7) (j:=64) (by norm_num; omega)] at lb
  omega

theorem first41 (j : ℕ) (hj : 64 ≤ j) :
    r j (j+505) = 41 ∧ ∀ n, r j n = 41 → j+505 ≤ n := by
  constructor
  · have ub := upperQ (j:=j) (e:=505) (by decide)
    have lb := monotoneQ (e:=505) hj
    rw [r_eq_quick (k:=7) (j:=93) (by decide)] at ub
    rw [r_eq_quick (k:=7) (j:=64) (by decide)] at lb
    change r j (j+505) ≤ quick 7 93 598 at ub
    change quick 7 64 569 ≤ r j (j+505) at lb
    rw [firstPair.2.2] at ub
    rw [firstPair.2.1] at lb
    exact Nat.le_antisymm ub lb
  · intro n hn
    by_cases hs : n < j
    · rw [r_zero_of_lt hs] at hn
      omega
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ n by omega)
    by_contra! hm
    exact before41 hj (e:=e) (by omega) hn

theorem cutoffFirst41 (J : ℕ) :
    (∀ j : ℕ, J ≤ j → (r j (j+505) = 41 ∧ ∀ n, r j n = 41 → j+505 ≤ n))
    ↔ 64 ≤ J := by
  constructor
  · intro h
    by_contra! lo
    have p : r 63 568 = 41 := (h 63 (by omega)).1
    rw [r_eq_quick (k:=7) (by decide), firstPair.1] at p
    omega
  · exact fun h j hj => first41 j (by omega)

private theorem tail41 {j e : ℕ} (hj : 78 ≤ j) (he : 652 ≤ e) : 41 < r j (j+e) := by
  apply lt_of_lt_of_le _ (monotoneQ (i:=47) (by omega))
  apply r_tail_19 cubeCover (a:=28) (S:=699) (m:=41) (by decide) _ (by omega)
  intro t lo hi
  have hb := block28 (699-t) (by omega)
  rw [show 699-(699-t)=t by omega] at hb
  omega

theorem all41 (j e : ℕ) (hj : 78 ≤ j) :
    r j (j+e) = 41 ↔ e=505 ∨ e=516 ∨ e=529 ∨ e=546 ∨ e=555 := by
  by_cases lo : e < 505
  · have p := before41 (j:=j) (by omega) lo
    omega
  by_cases hi : 652 ≤ e
  · have p := tail41 hj hi
    omega
  have ub := upperQ (j:=j) (e:=e) (by omega)
  have lb := monotoneQ (e:=e) hj
  rw [r_eq_quick (k:=7) (j:=93) (by norm_num; omega)] at ub
  rw [r_eq_quick (k:=7) (j:=78) (by norm_num; omega)] at lb
  have h := aboveAll e (by omega) (by omega)
  unfold above at h
  split at h <;> have p := of_decide_eq_true h <;> omega

theorem cutoffAll41 (J : ℕ) :
    (∀ j e : ℕ, J ≤ j →
      (r j (j+e) = 41 ↔ e=505 ∨ e=516 ∨ e=529 ∨ e=546 ∨ e=555)) ↔ 78 ≤ J := by
  constructor
  · intro h
    by_contra! lo
    have p : r 77 623 = 41 := (h 77 546 (by omega)).mpr (by decide)
    rw [r_eq_quick (k:=7) (by decide), lastChange] at p
    omega
  · exact fun h j e hj => all41 j e (by omega)

end Taxicab.Review

#print axioms Taxicab.Review.first41
#print axioms Taxicab.Review.cutoffFirst41
#print axioms Taxicab.Review.all41
#print axioms Taxicab.Review.cutoffAll41
