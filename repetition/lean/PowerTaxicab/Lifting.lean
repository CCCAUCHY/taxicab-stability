import PowerTaxicab.Count
import Mathlib.Data.Nat.Lattice

/-! A two-generator bound and uniform lifts. No covering theorem is postulated
as an axiom. Every use takes a proof of Cover as an argument. -/
namespace PowerTaxicab
open Multiset

def Cover (k h : ℕ) : Prop :=
  ∀ d : ℕ, ∃ x : Bag, 0 ∉ x ∧ x.card ≤ h ∧ pows k x=d
def D (k h : ℕ) := h+(c k+h)/a k
def U (k h M : ℕ) := B k M+1+D k h
def E (k M : ℕ) := a k*(B k M+1)+c k

theorem coins {k d : ℕ} (hk : 2 ≤ k) (hd : c k ≤ d) :
    ∃ u v : ℕ, a k*u+b k*v=d ∧ v<a k := by
  have ha := a_ge hk
  have hb := b_ge hk
  have pos : 0 < a k := by omega
  obtain ⟨v,hv,div⟩ : ∃ v : ℕ, v < a k ∧ a k ∣ d+v := by
    have small := Nat.mod_lt d pos
    have mod := Nat.mod_add_div d (a k)
    by_cases eq : d%a k=0
    · exact ⟨0,by omega,d/a k,by omega⟩
    · exact ⟨a k-d%a k,by omega,d/a k+1,by rw [Nat.mul_add,Nat.mul_one]; omega⟩
  have div2 : a k ∣ (b k+1)*v := by
    have z : b k+1=a k^k := by unfold b at *; omega
    rw [z]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have room : b k*v ≤ d := by
    by_contra! hyp
    have gap : d+v+a k ≤ (b k+1)*v := by
      obtain ⟨i,hi⟩ := div
      obtain ⟨j,hj⟩ := div2
      have less : a k*i < a k*j := by rw [←hi,←hj,add_mul,one_mul]; omega
      have lt : i < j := lt_of_mul_lt_mul_left less (Nat.zero_le _)
      rw [hi,hj,←Nat.mul_succ]
      exact Nat.mul_le_mul_left _ lt
    have mx := Nat.mul_le_mul_left (b k) (show v ≤ a k-1 by omega)
    have ident : b k*(a k-1)=c k+(a k-1) := by
      unfold c
      rw [← Nat.mul_succ, show (b k-1).succ=b k by omega, Nat.mul_comm]
    rw [ident] at mx
    rw [add_mul,one_mul] at gap
    omega
  have dv := Nat.dvd_sub div div2
  rw [show d+v-(b k+1)*v=d-b k*v by rw [add_mul,one_mul]; omega] at dv
  obtain ⟨u,hu⟩ := dv
  exact ⟨u,v,by omega,hv⟩

theorem conductor {k d : ℕ} (hk : 2 ≤ k) (hd : c k ≤ d) :
    ∃ x : Bag, Valid x ∧ wt k x=d ∧ x.card ≤ d/a k := by
  obtain ⟨u,v,eq,_⟩ := coins hk hd
  let x := replicate u 2 + replicate v (a k)
  have good : Valid x := valid_add (valid_rep (by decide) u)
    (valid_rep (by have := a_ge hk; omega) v)
  have w : wt k x=d := by
    unfold x
    rw [wt_add,wt_rep,wt_rep]
    change u*a k+v*b k=d
    rwa [Nat.mul_comm u,Nat.mul_comm v]
  refine ⟨x,good,w,?_⟩
  rw [Nat.le_div_iff_mul_le (by have := a_ge hk; omega),Nat.mul_comm,←w]
  exact weight_lower good

theorem lift_weight {k h e : ℕ} (hk : 2 ≤ k) (hc : Cover k h) (he : c k ≤ e) :
    ∃ x : Bag, Valid x ∧ wt k x=e ∧ x.card ≤ D k h := by
  obtain ⟨roots,pos,len,eq⟩ := hc (e-c k)
  obtain ⟨y,vy,wy,ly⟩ := conductor hk (show c k ≤ c k+roots.card by omega)
  refine ⟨strip 1 roots + y,valid_add (strip_valid pos) vy,?_,?_⟩
  · rw [wt_add,wt_strip_one,wy]
    have := pows_eq k pos
    omega
  · rw [card_add]
    have := strip_len 1 roots
    have := Nat.div_le_div_right (c:=a k) (Nat.add_le_add_left len (c k))
    unfold D
    omega

theorem lift_count {k h j e u t : ℕ} (hk : 2 ≤ k) (hc : Cover k h)
    (hs : u+c k ≤ e) (hl : t+D k h ≤ j) : q k t u ≤ q k j e := by
  obtain ⟨x,v,w,l⟩ := lift_weight hk hc (show c k ≤ e-u by omega)
  have p := q_append (i:=t) (j:=j) (e:=u) hk v w (by omega)
  rwa [Nat.add_sub_of_le (show u ≤ e by omega)] at p

theorem grid_full {k : ℕ} (hk : 2 ≤ k) (t : ℕ) : q k t (a k*t)=Q k (a k*t) := by
  apply stable_of_lt hk
  rw [Nat.mul_succ]
  have := a_ge hk
  omega

theorem tail {k h j M e : ℕ} (hk : 2 ≤ k) (hc : Cover k h)
    (hj : U k h M ≤ j) (he : E k M ≤ e) : M+1 < q k j e := by
  have p := lift_count (u:=a k*(B k M+1)) (t:=B k M+1) hk hc he hj
  rw [grid_full hk] at p
  exact (B_next hk M).trans_le p

def Saturates (k M j : ℕ) : Prop :=
  ∀ e, min (q k j e) (M+1) = min (Q k e) (M+1)
def AllReady (k M J : ℕ) : Prop := ∀ j ≥ J, Saturates k M j
def First (f : ℕ → ℕ) (m e : ℕ) : Prop := f e=m ∧ ∀ d < e, f d ≠ m
def MinReady (k M J : ℕ) : Prop :=
  ∀ j ≥ J, ∀ m, 1 ≤ m → m ≤ M → ∀ e, First (q k j) m e ↔ First (Q k) m e
noncomputable def H (k M : ℕ) := sInf {J : ℕ | 0 < J ∧ MinReady k M J}
noncomputable def K (k M : ℕ) := sInf {J : ℕ | 0 < J ∧ AllReady k M J}

theorem clipped_mono {k M i j : ℕ} (h : Saturates k M i) (ij : i ≤ j) :
    Saturates k M j := by
  intro e
  have eq := h e
  have := q_mono k e ij
  have := q_le k j e
  omega

theorem saturation {k h : ℕ} (hk : 2 ≤ k) (hc : Cover k h) (M : ℕ) :
    AllReady k M (U k h M) := by
  intro j hj e
  by_cases he : E k M ≤ e
  · have p := tail hk hc hj he
    have := q_le k j e
    omega
  · have ha : 0 < a k := by have := a_ge hk; omega
    have bnd : c k < a k*((c k+h)/a k+1) := by
      have := Nat.mod_add_div (c k+h) (a k)
      have := Nat.mod_lt (c k+h) ha
      rw [Nat.mul_succ]
      omega
    have big : e < a k*(j+1) := by
      have lim : B k M+1+((c k+h)/a k+1) ≤ j+1 := by
        unfold U D at hj; omega
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left (a k) lim)
      rw [Nat.mul_add]
      unfold E at he
      omega
    rw [stable_of_lt hk big]

theorem exact_level {k M j m : ℕ} (h : Saturates k M j) (hm : m ≤ M) (e : ℕ) :
    q k j e=m ↔ Q k e=m := by
  have := h e
  omega

theorem all_min {k M J : ℕ} (h : AllReady k M J) : MinReady k M J := by
  intro j hj m _ hm e
  simp only [First,ne_eq,exact_level (h j hj) hm]

end PowerTaxicab
