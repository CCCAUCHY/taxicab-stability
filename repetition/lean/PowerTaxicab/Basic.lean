import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Root multisets and excess partitions. An allowed part is indexed by its root
u ≥ 2 and has weight u^k - 1. Strict monotonicity makes this indexing faithful.
-/
namespace PowerTaxicab
open Multiset

abbrev Bag := Multiset ℕ
def pows (k : ℕ) (x : Bag) := (x.map (fun u => u^k)).sum
def wt (k : ℕ) (x : Bag) := (x.map (fun u => u^k-1)).sum
def Rep (k j n : ℕ) := {x : Bag // x.card=j ∧ pows k x=n ∧ 0 ∉ x}
noncomputable def R (k j n : ℕ) := Nat.card (Rep k j n)
def a (k : ℕ) := 2^k-1
def b (k : ℕ) := (a k)^k-1
def c (k : ℕ) := (a k-1)*(b k-1)

abbrev Valid (x : Bag) := 0 ∉ x ∧ 1 ∉ x
def strip (u : ℕ) (x : Bag) := x.filter (· ≠ u)

theorem faithful {k u v : ℕ} (hk : 2 ≤ k) (hu : 2 ≤ u) (hv : 2 ≤ v)
    (h : u^k-1=v^k-1) : u=v := by
  have := Nat.le_self_pow (n:=k) (by omega) u
  have := Nat.le_self_pow (n:=k) (by omega) v
  rcases lt_trichotomy u v with h'|h'|h'
  · have := Nat.pow_lt_pow_left h' (show k ≠ 0 by omega)
    omega
  · exact h'
  · have := Nat.pow_lt_pow_left h' (show k ≠ 0 by omega)
    omega

theorem a_ge {k : ℕ} (hk : 2 ≤ k) : 3 ≤ a k := by
  have h : 2^2 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk
  unfold a
  omega

theorem b_ge {k : ℕ} (hk : 2 ≤ k) : 2 ≤ b k := by
  have := a_ge hk
  have := Nat.le_self_pow (n:=k) (by omega) (a k)
  unfold b
  omega

theorem ge_two {x : Bag} (v : Valid x) {u : ℕ} (h : u ∈ x) : 2 ≤ u := by
  rcases v with ⟨v0,v1⟩
  by_contra! hl
  have : u=0 ∨ u=1 := by omega
  rcases this with rfl|rfl <;> contradiction

theorem valid_add {x y : Bag} (u : Valid x) (v : Valid y) : Valid (x+y) := by
  simp [Valid,mem_add] at *
  tauto

theorem valid_rep {u : ℕ} (hu : 2 ≤ u) (n : ℕ) : Valid (replicate n u) := by
  simp [Valid,mem_replicate]
  omega

@[simp] theorem wt_add (k : ℕ) (x y : Bag) : wt k (x+y) = wt k x + wt k y := by
  simp [wt]

@[simp] theorem wt_rep (k n u : ℕ) : wt k (replicate n u) = n*(u^k-1) := by
  simp [wt]

@[simp] theorem wt_zero (k : ℕ) : wt k 0 = 0 := by simp [wt]

theorem wt_lower {k l : ℕ} {x : Bag} (h : ∀ u ∈ x, l ≤ u^k-1) :
    l*x.card ≤ wt k x := by
  have p := Multiset.sum_map_le_sum_map (s:=x) (fun _ => l) (fun u => u^k-1) h
  simpa [wt,Nat.mul_comm] using p

theorem weight_lower {k : ℕ} {x : Bag} (v : Valid x) : a k*x.card ≤ wt k x := by
  apply wt_lower
  intro u hu
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_left (ge_two v hu) k) 1

theorem weight_length {k : ℕ} (hk : 2 ≤ k) {x : Bag} (v : Valid x) :
    x.card ≤ wt k x := by
  have z := Nat.mul_le_mul_right x.card (show 1 ≤ a k from le_trans (by decide) (a_ge hk))
  simpa using z.trans (weight_lower v)

theorem strip_split (u : ℕ) (x : Bag) : strip u x + replicate (x.count u) u = x := by
  rw [← Multiset.filter_eq',add_comm]
  exact Multiset.filter_add_not (· = u) x

theorem strip_len (u : ℕ) (x : Bag) : (strip u x).card + x.count u = x.card := by
  simpa using congrArg Multiset.card (strip_split u x)

theorem strip_weight (k u : ℕ) (x : Bag) :
    wt k (strip u x) + x.count u * (u^k-1) = wt k x := by
  simpa using congrArg (wt k) (strip_split u x)

theorem strip_valid {x : Bag} (h : 0 ∉ x) : Valid (strip 1 x) := by
  simp [Valid,strip,h]

theorem strip_cancel {x : Bag} (v : Valid x) (n : ℕ) :
    strip 1 (x + replicate n 1) = x := by
  unfold strip
  rw [filter_add,filter_eq_self.mpr (by
    intro u hu; exact fun he => v.2 (he ▸ hu)),filter_eq_nil.mpr (by
    intro u hu; simp [mem_replicate] at hu; simp [hu.2]),add_zero]

theorem pows_eq {x : Bag} (k : ℕ) (h : 0 ∉ x) :
    pows k x=x.card+wt k x := by
  induction x using Multiset.induction_on with
  | empty => simp [pows]
  | @cons u x ih =>
    simp only [mem_cons, not_or] at h
    have pos : 0 < u^k := Nat.pow_pos (by omega)
    have old := ih h.2
    simp only [pows,wt,map_cons,sum_cons,card_cons] at *
    omega

/-- A deliberately simple finite envelope. Its purpose is executability and a
    cardinal bound, not fast numerical evaluation. -/
def env (e : ℕ) : Finset Bag :=
  ((e • (Finset.range (e+2)).val).powerset).toFinset

theorem mem_env {k e : ℕ} (hk : 2 ≤ k) {x : Bag} (v : Valid x) (w : wt k x ≤ e) :
    x ∈ env e := by
  unfold env
  rw [Multiset.mem_toFinset,mem_powerset,le_iff_count]
  intro u
  rw [count_nsmul]
  by_cases h : u ∈ x
  · have z : u^k-1 ≤ wt k x := by
      apply Multiset.single_le_sum (fun _ _ => Nat.zero_le _)
      exact mem_map.mpr ⟨u,h,rfl⟩
    have := Nat.le_self_pow (n:=k) (by omega) u
    have hv : u ∈ (Finset.range (e+2)).val := Finset.mem_range.mpr (by omega)
    have hv' : 1 ≤ count u (Finset.range (e+2)).val := count_pos.mpr hv
    exact (count_le_card _ _).trans ((weight_length hk v).trans
      (w.trans (by simpa using Nat.mul_le_mul_left e hv')))
  · rw [count_eq_zero.mpr h]
    exact Nat.zero_le _

def parts (k e : ℕ) : Finset Bag := (env e).filter (fun x => Valid x ∧ wt k x=e)
def short (k j e : ℕ) : Finset Bag := (parts k e).filter (fun x => x.card ≤ j)
def Q (k e : ℕ) := (parts k e).card
def q (k j e : ℕ) := (short k j e).card

theorem mem_parts {k e : ℕ} (hk : 2 ≤ k) {x : Bag} :
    x ∈ parts k e ↔ Valid x ∧ wt k x=e := by
  simp only [parts,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨mem_env hk h.1 h.2.le,h⟩⟩

theorem mem_short {k j e : ℕ} (hk : 2 ≤ k) {x : Bag} :
    x ∈ short k j e ↔ (Valid x ∧ wt k x=e) ∧ x.card ≤ j := by
  rw [short,Finset.mem_filter,mem_parts hk]

theorem wt_strip_one (k : ℕ) (x : Bag) : wt k (strip 1 x) = wt k x := by
  simpa using strip_weight k 1 x

def excessEquiv {k : ℕ} (hk : 2 ≤ k) (j e : ℕ) : Rep k j (j+e) ≃ ↥(short k j e) where
  toFun x := ⟨strip 1 x.val, by
    obtain ⟨len,sm,pos⟩ := x.property
    apply (mem_short hk).mpr
    have := pows_eq k pos
    have := strip_len 1 x.val
    rw [wt_strip_one]
    exact ⟨⟨strip_valid pos, by omega⟩,by omega⟩⟩
  invFun x := ⟨x.val + replicate (j-x.val.card) 1, by
    obtain ⟨⟨v,w⟩,l⟩ := (mem_short hk).mp x.property
    have z : 0 ∉ x.val + replicate (j-x.val.card) 1 := by simp [v.1,mem_replicate]
    refine ⟨by rw [card_add,card_replicate]; omega,?_,z⟩
    rw [pows_eq k z,card_add,card_replicate,wt_add,wt_rep,w]
    simp only [one_pow,Nat.sub_self,Nat.mul_zero]
    omega⟩
  left_inv x := by
    apply Subtype.ext
    change strip 1 x.val + replicate (j-(strip 1 x.val).card) 1=x.val
    have := strip_len 1 x.val
    have := x.property.1
    rw [show j-(strip 1 x.val).card=x.val.count 1 by omega,strip_split]
  right_inv x := by
    apply Subtype.ext
    exact strip_cancel ((mem_short hk).mp x.property).1.1 _

theorem R_eq_q {k : ℕ} (hk : 2 ≤ k) (j e : ℕ) : R k j (j+e)=q k j e := by
  rw [R,Nat.card_congr (excessEquiv hk j e),Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

theorem R_zero {k j n : ℕ} (hn : n < j) : R k j n=0 := by
  haveI : IsEmpty (Rep k j n) := ⟨fun x => by
    obtain ⟨l,s,h⟩ := x.property
    have := pows_eq k h
    omega⟩
  exact Nat.card_of_isEmpty

end PowerTaxicab
