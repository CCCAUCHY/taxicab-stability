import Taxicab.Defs
import Taxicab.Padding
import Taxicab.KernelData

/-! Certified tabulation for exact, unordered, positive-cube counts.
The numerical decisions concern the verified recurrence, not `Nat.card`
of an unbounded type. The 97-summand head reuses the 98-summand head by
deleting a forced unit summand, with three remaining entries checked directly.
No circle-method input is used here. -/
open Multiset
namespace Taxicab

/-- In-root / out-of-root count corresponding to the disjoint set union. -/
def countTable : ℕ → ℕ → ℕ → ℕ
  | 0 => fun j n => if j = 0 ∧ n = 0 then 1 else 0
  | b+1 => extendCounts (b+1) (countTable b)

private theorem table_step (b j n : ℕ) :
    countTable (b+1) (j+1) n = countTable b (j+1) n +
        if (b+1)^3 ≤ n then countTable (b+1) j (n-(b+1)^3) else 0 := rfl

theorem card_parts (b j n : ℕ) :
    (parts b j n).card = countTable b j n := by
  induction b generalizing j n with
  | zero =>
    by_cases h : j = 0 ∧ n = 0 <;> simp [parts,countTable,h]
  | succ b ib =>
    induction j generalizing n with
    | zero =>
      by_cases h : n = 0 <;> simp [parts,extendParts,countTable,extendCounts,h]
    | succ j ij =>
      rw [table_step]
      change (parts b (j+1) n ∪ (if (b+1)^3 ≤ n then
          (parts (b+1) j (n-(b+1)^3)).image (fun s => (b+1) ::ₘ s)
        else ∅)).card = _
      by_cases hle : (b+1)^3 ≤ n
      · rw [if_pos hle,if_pos hle]
        have hd : Disjoint (parts b (j+1) n)
            ((parts (b+1) j (n-(b+1)^3)).image (fun s => (b+1) ::ₘ s)) := by
          apply Finset.disjoint_left.mpr
          intro s hs hs'
          obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hs'
          have hb := ((mem_parts _ _ _ _).mp hs).2.2.2 (b+1) (by simp)
          omega
        have hi : Function.Injective (fun s : Multiset ℕ => (b+1) ::ₘ s) := by
          intro s t h
          simpa using h
        rw [Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ hi,
          ib,ij]
      · simp [hle,ib]

theorem r_eq_table {b j n : ℕ} (hn : n < (b+1)^3) :
    r j n = countTable b j n := by
  calc
    r j n = Nat.card ↥(parts b j n) := Nat.card_congr (repEquivParts hn)
    _ = (parts b j n).card := by simp
    _ = _ := card_parts _ _ _

/-- One root gives a forced multiplicity. Two roots give n=j+7k,
where 0≤k≤j is the forced number of twos. -/
def oneCount (j n : ℕ) := if j = n then 1 else 0

private theorem one_ok (j n : ℕ) : countTable 1 j n = oneCount j n := by
  induction j generalizing n with
  | zero => simp [countTable,extendCounts,oneCount,eq_comm]
  | succ j ih =>
    rw [show 1 = 0+1 by rfl,table_step]
    simp only [countTable, Nat.succ_ne_zero, false_and, if_false, zero_add, one_pow]
    change (if 1 ≤ n then countTable 1 j (n-1) else 0) = oneCount (j+1) n
    split_ifs <;> simp [ih,oneCount] <;> (try split_ifs) <;> omega

private theorem two_ok (j n : ℕ) : countTable 2 j n = twoCount j n := by
  induction j generalizing n with
  | zero => by_cases h : n = 0 <;> simp [countTable,extendCounts,twoCount,h]
  | succ j ih =>
    rw [show 2 = 1+1 by rfl,table_step,one_ok]
    change oneCount (j+1) n + (if 8 ≤ n then countTable 2 j (n-8) else 0) = _
    by_cases h : 8 ≤ n
    · rw [if_pos h,ih]
      unfold twoCount oneCount
      split_ifs <;> omega
    · rw [if_neg h]
      unfold twoCount oneCount
      split_ifs <;> omega

/-- Certified shortcut: instead of branching on the numbers of 1s and 2s,
recover these by one linear congruence. k counts possible roots above 2. -/
private theorem quick_ok (k j n : ℕ) : quick k j n = countTable (k+2) j n := by
  induction k generalizing j n with
  | zero => exact (two_ok j n).symm
  | succ k ih =>
    induction j generalizing n with
    | zero => rfl
    | succ j ij =>
      change quick k (j+1) n +
        (if (k+3)^3 ≤ n then quick (k+1) j (n-(k+3)^3) else 0) =
        countTable ((k+2)+1) (j+1) n
      rw [table_step,ih]
      by_cases h : (k+3)^3 ≤ n <;> simp [h,ij]

theorem r_eq_quick {k j n : ℕ} (hn : n < ((k+2)+1)^3) :
    r j n = quick k j n :=
  (r_eq_table (b:=k+2) hn).trans (quick_ok k j n).symm

theorem small47 (n : ℕ) (hn : n < 699) : r 47 n ≠ 41 := by
  have hb : n < (9+1)^3 := by norm_num; omega
  rw [r_eq_quick (k:=7) hb]
  exact check47 ⟨n,hn⟩

theorem small98 (n : ℕ) (hn : n < 787) : r 98 n ≠ 90 := by
  have hb : n < (9+1)^3 := by norm_num; omega
  rw [r_eq_quick (k:=7) hb]
  exact check98 ⟨n,hn⟩

theorem block28 (z : ℕ) (hz : z ≤ 19) : 42 ≤ r 28 (699-z) := by
  have hb : 699-z < (9+1)^3 := by norm_num; omega
  rw [r_eq_quick (k:=7) hb]
  exact check28 ⟨z,by omega⟩

theorem block79 (z : ℕ) (hz : z ≤ 19) : 91 ≤ r 79 (787-z) := by
  have hb : 787-z < (9+1)^3 := by norm_num; omega
  rw [r_eq_quick (k:=7) hb]
  exact check79 ⟨z,by omega⟩

/-- Head exclusion for 97 summands, up to the nineteen-cube cutoff 786. -/
theorem small97 (n : ℕ) (hn : n < 786) : r 97 n ≠ 90 := by
  by_cases hsmall : n < 783
  · have he : r 98 (n+1) = r 97 n :=
      r_step_of_small (j := 97) (n := n) (by omega)
    rw [← he]
    exact small98 (n+1) (by omega)
  · have hi : n-783 < 3 := by omega
    have h := check97Middle ⟨n-783, hi⟩
    have hb : n < (9+1)^3 := by norm_num; omega
    rw [r_eq_quick (k := 7) hb]
    change quick 7 97 (783+(n-783)) ≠ 90 at h
    simpa only [show 783+(n-783) = n by omega] using h

/-- Lower bound for every entry of the 78-summand block 767 through 786. -/
theorem block78 (z : ℕ) (hz : z ≤ 19) : 94 ≤ r 78 (786-z) := by
  have hb : 786-z < (9+1)^3 := by norm_num; omega
  rw [r_eq_quick (k := 7) hb]
  exact check78 ⟨z, by omega⟩

/-- The numerical sharpness certificate refers to the actual representation type. -/
theorem count96At775 : r 96 775 = 90 := by
  rw [r_eq_quick (k := 7) (by decide)]
  exact check96At775

end Taxicab
