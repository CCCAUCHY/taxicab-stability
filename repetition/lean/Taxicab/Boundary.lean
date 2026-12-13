import Taxicab.Main
import Taxicab.BoundaryData

/- A joint classification that includes both sharp thresholds and uniqueness.
   Only the verified enumeration, cube cover, and padding lemmas are needed. -/
namespace Taxicab.Review

theorem stable {i j e : ℕ} (le : i ≤ j) (he : e < 7*(i+1)) :
    r j (j+e) = r i (i+e) := by
  induction j, le using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [show j+1+e = j+e+1 by omega]
    exact (r_step_of_small (j := j) (n := j+e) (by omega)).trans ih

theorem tail {j e : ℕ} (hj : 92 ≤ j) (he : 696 ≤ e) : 94 < r j (j+e) := by
  have hs : 94 < r 92 (92+e) := by
    apply r_tail_19 cubeCover (a := 73) (S := 788) (m := 94) (by decide) _ (by omega)
    intro t lo hi
    have h := lowerBlock ⟨788-t, by omega⟩
    change 94 < quick 7 73 (788-(788-t)) at h
    rw [show 788-(788-t)=t by omega] at h
    rw [r_eq_quick (k := 7) (by norm_num; omega)]
    exact h
  have p := r_pad_ones 92 (92+e) (j-92)
  rw [show 92+(j-92)=j by omega, show 92+e+(j-92)=j+e by omega] at p
  exact lt_of_lt_of_le hs p

private theorem readFlags {j e : ℕ} (h : flags j e (r j (j+e)) = true) :
    (r j (j+e) = 90 ↔ j ≤ 96 ∧ e = 679) ∧
    (r j (j+e) = 94 ↔ (j ≤ 97 ∧ e = 686) ∨ (j ≤ 93 ∧ e = 677)) := by
  have same (a b : Bool) : ((a == b) = true) ↔ (a = true ↔ b = true) := by
    cases a <;> cases b <;> decide
  have nat (a b : Nat) : ((a == b) = true) ↔ a = b := by simp
  simpa only [flags, Bool.and_eq_true, Bool.or_eq_true, same, nat, decide_eq_true_eq] using h

private theorem window {j e : ℕ} (hj : 92 ≤ j) (hb : j ≤ 99)
    (lo : 651 ≤ e) (hi : e < 696) :
    (r j (j+e) = 90 ↔ j ≤ 96 ∧ e = 679) ∧
    (r j (j+e) = 94 ↔ (j ≤ 97 ∧ e = 686) ∨ (j ≤ 93 ∧ e = 677)) := by
  apply readFlags
  rw [r_eq_quick (k := 7) (by norm_num; omega)]
  exact finite j e hj hb lo hi

theorem classify (j n : ℕ) (hj : 92 ≤ j) :
    (r j n = 90 ↔ j ≤ 96 ∧ n = j+679) ∧
    (r j n = 94 ↔ (j ≤ 97 ∧ n = j+686) ∨ (j ≤ 93 ∧ n = j+677)) := by
  by_cases hn : n < j
  · rw [r_zero_of_lt hn]
    omega
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ n by omega)
  by_cases hh : e < 651
  · rw [stable hj (by omega)]
    have h : flags 92 e (r 92 (92+e)) = true := by
      rw [r_eq_quick (k := 7) (by norm_num; omega)]
      exact early e hh
    have := readFlags h
    omega
  by_cases ht : 696 ≤ e
  · have := tail hj ht
    omega
  by_cases h : j ≤ 99
  · have := window hj h (e:=e) (by omega) (by omega)
    omega
  · rw [stable (i:=99) (by omega) (by omega)]
    have := window (j:=99) (e:=e) (by decide) le_rfl (by omega) (by omega)
    omega

theorem unique96 (n : ℕ) : r 96 n = 90 ↔ n = 775 := by
  have := classify 96 n (by decide)
  omega

theorem unique97 (n : ℕ) : r 97 n = 94 ↔ n = 783 := by
  have := classify 97 n (by decide)
  omega

theorem ninetyBoundary (J : ℕ) :
    (∀ j n : ℕ, J ≤ j → (r j n = 90 ↔ j ≤ 96 ∧ n = j+679)) ↔ 92 ≤ J := by
  constructor
  · intro h
    by_contra! hJ
    have h0 : r 91 754 = 90 := by
      rw [r_eq_quick (k:=7) (by decide)]
      exact data91
    have := (h 91 754 (by omega)).mp h0
    omega
  · exact fun h j n hj => (classify j n (by omega)).1

theorem ninetyFourBoundary (J : ℕ) :
    (∀ j n : ℕ, J ≤ j → (r j n = 94 ↔ j ≤ 97 ∧ n = j+686)) ↔ 94 ≤ J := by
  constructor
  · intro h
    by_contra! hJ
    have h0 := (classify 93 770 (by decide)).2.mpr (by decide)
    have := (h 93 770 (by omega)).mp h0
    omega
  · intro h j n hj
    have := classify j n (by omega)
    omega

theorem cutoff98 (J : ℕ) :
    (∀ j n : ℕ, J ≤ j → r j n ≠ 94) ↔ 98 ≤ J := by
  constructor
  · intro h
    by_contra! hJ
    exact h 97 783 (by omega) ((unique97 783).mpr rfl)
  · intro h j n hj
    have := classify j n (by omega)
    omega

end Taxicab.Review

#print axioms Taxicab.Review.classify
#print axioms Taxicab.Review.unique96
#print axioms Taxicab.Review.unique97
#print axioms Taxicab.Review.ninetyBoundary
#print axioms Taxicab.Review.ninetyFourBoundary
#print axioms Taxicab.Review.cutoff98
