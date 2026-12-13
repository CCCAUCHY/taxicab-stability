import PowerTaxicab.Markers
import Mathlib.Data.Nat.ModEq

/-! Paying an exact weight with a recoverable tag. The last lemma extracts
a large amount from an arbitrary sufficiently heavy remainder using one bit. -/
namespace PowerTaxicab.Mark
open Multiset

def cost (k t : ℕ) := (t+1)*d k*s k
theorem cost_mono {i j : ℕ} (k : ℕ) (h : i ≤ j) : cost k i ≤ cost k j :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ h))

theorem pair_mono {i j u v : ℕ} (x : i ≤ j) (y : u ≤ v) : Nat.pair i u ≤ Nat.pair j v := by
  have h : Nat.pair i u ≤ Nat.pair j u := by
    rcases x.eq_or_lt with rfl|h
    · exact le_rfl
    · exact (Nat.pair_lt_pair_left _ h).le
  apply h.trans
  rcases y.eq_or_lt with rfl|h'
  · exact le_rfl
  · exact (Nat.pair_lt_pair_right _ h').le

def pay (k t W : ℕ) := d k*t+(W*s k^(k-1))%d k
def changeDue (k t W : ℕ) := (W-pay k t W*s k)/d k

theorem paid {k t W : ℕ} (hk : 2 ≤ k) (hw : cost k t ≤ W) :
    pay k t W / d k=t ∧ changeDue k t W*d k + pay k t W*s k=W := by
  have hd : 0 < d k := (order hk).2.2.2.1
  let r₀ := (W*s k^(k-1))%d k
  have hr : r₀ < d k := Nat.mod_lt _ hd
  have lo : t*d k ≤ pay k t W := by
    rw [pay,Nat.mul_comm t]; exact Nat.le_add_right _ _
  have hi : pay k t W < (t+1)*d k := by
    rw [pay,Nat.add_mul,one_mul,Nat.mul_comm t]
    exact Nat.add_lt_add_left hr _
  have room := (Nat.mul_le_mul_right (s k) hi.le).trans hw
  have mod : pay k t W*s k ≡ W [MOD d k] := by
    have h : pay k t W ≡ W*s k^(k-1) [MOD d k] :=
      Nat.ModEq.modulus_mul_add.trans (Nat.mod_modEq _ _)
    apply (h.mul_right (s k)).trans
    rw [Nat.mul_assoc,←pow_succ,Nat.sub_add_cancel (show 1 ≤ k by omega)]
    have e : s k^k=d k+1 := by unfold d at *; omega
    rw [e,Nat.mul_add,Nat.mul_one]
    exact Nat.mul_modulus_add_modEq_iff.mpr (Nat.ModEq.refl _)
  have dv := (Nat.modEq_iff_dvd' room).mp mod
  constructor
  · have := (Nat.le_div_iff_mul_le hd).mpr lo
    have := (Nat.div_lt_iff_lt_mul hd).mpr hi
    omega
  · rw [changeDue,Nat.div_mul_cancel dv,Nat.sub_add_cancel room]

def copies (F bit : ℕ) := if bit=0 then 1 else F
def limit (k F : ℕ) := wt k (F • (Finset.range (F+2)).val)

theorem extract {k F : ℕ} (hk : 2 ≤ k) {z : Bag} (hz : Clean k z)
    (hw : limit k F < wt k z) :
    ∃ bit y z', bit ≤ 1 ∧ 2 ≤ y ∧ Clean k z' ∧ z=z'+replicate (copies F bit) y ∧
      F ≤ copies F bit*(y^k-1) := by
  obtain ⟨y,hy,big⟩ : ∃ y ∈ z, F ≤ y^k-1 ∨ F ≤ z.count y := by
    by_contra! h
    have sub : z ≤ F • (Finset.range (F+2)).val := by
      rw [le_iff_count]
      intro u
      rw [count_nsmul]
      by_cases mem : u ∈ z
      · obtain ⟨hw',hn⟩ := h u mem
        have := Nat.le_self_pow (n:=k) (by omega) u
        have hu : u ∈ (Finset.range (F+2)).val := Finset.mem_range.mpr (by omega)
        have := Nat.mul_le_mul_left F (show 1 ≤ count u (Finset.range (F+2)).val from
          count_pos.mpr hu)
        rw [Nat.mul_one] at this
        omega
      · rw [count_eq_zero.mpr mem]; exact Nat.zero_le _
    obtain ⟨y,eq⟩ := exists_add_of_le sub
    rw [limit,eq,wt_add] at hw
    omega
  have hy2 := ge_two hz.1 hy
  obtain ⟨bit,b1,bl,bw⟩ : ∃ bit, bit ≤ 1 ∧ copies F bit ≤ z.count y ∧
      F ≤ copies F bit*(y^k-1) := by
    rcases big with big|big
    · exact ⟨0,by decide,count_pos.mpr hy,by simpa [copies] using big⟩
    · have := Nat.le_self_pow (n:=k) (by omega) y
      refine ⟨1,le_rfl,big,?_⟩
      simpa [copies] using Nat.mul_le_mul_left F (show 1 ≤ y^k-1 by omega)
  have sub : replicate (copies F bit) y ≤ z := by
    rw [le_iff_count]
    intro t
    by_cases h : y=t
    · subst t; simpa using bl
    · simp [count_replicate,h]
  obtain ⟨z',eq⟩ := exists_add_of_le sub
  rw [add_comm] at eq
  exact ⟨bit,y,z',b1,hy2,clean_part (eq ▸ hz),eq,bw⟩

end PowerTaxicab.Mark
