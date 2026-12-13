import PowerTaxicab.Results

/-! Delete all parts of smallest size. This controls precisely the loss at the
first boundary and uniformly bounds it in every fixed-width strip. -/
namespace PowerTaxicab
open Multiset

def missed (k j e : ℕ) := (parts k e).filter (fun x => ¬ x.card ≤ j)
def lossCap (k C : ℕ) := (env ((a k+1)*C)).card

theorem split_counts (k j e : ℕ) : q k j e + (missed k j e).card = Q k e :=
  Finset.card_filter_add_card_filter_not (s:=parts k e) (fun x => x.card ≤ j)

theorem strip_two_valid {x : Bag} (v : Valid x) : Valid (strip 2 x) := by
  rcases v with ⟨v,w⟩
  simp [Valid,strip,v,w]

theorem strip_two_bound {k : ℕ} (hk : 2 ≤ k) {x : Bag} (v : Valid x) :
    (a k+1)*(strip 2 x).card ≤ wt k (strip 2 x) := by
  apply wt_lower
  intro u hu
  have hx := mem_filter.mp hu
  have := ge_two v hx.1
  have ne : u ≠ 2 := hx.2
  have p : 2^k < u^k := Nat.pow_lt_pow_left (by omega) (by omega)
  have := a_ge hk
  unfold a at *
  omega

theorem excess_room {k j C : ℕ} (hk : 2 ≤ k) {x : Bag} (v : Valid x)
    (l : j ≤ x.card) (w : wt k x ≤ a k*j+C) :
    (strip 2 x).card ≤ C ∧ wt k (strip 2 x) ≤ (a k+1)*C := by
  have len := strip_len 2 x
  have eq : wt k (strip 2 x) + x.count 2*a k=wt k x := strip_weight k 2 x
  have h := strip_two_bound hk v
  have old := Nat.mul_le_mul_left (a k) l
  rw [←len,Nat.mul_add] at old
  rw [Nat.add_mul,one_mul] at h
  rw [Nat.mul_comm (x.count 2)] at eq
  have size : (strip 2 x).card ≤ C := by omega
  have more := Nat.mul_le_mul_left (a k) size
  rw [Nat.add_mul,one_mul]
  exact ⟨size,by omega⟩

theorem strip_two_inj {k : ℕ} (hk : 2 ≤ k) {x y : Bag}
    (h : wt k x=wt k y) (eq : strip 2 x=strip 2 y) : x=y := by
  have e₁ : wt k (strip 2 x) + x.count 2*a k=wt k x := strip_weight k 2 x
  have e₂ : wt k (strip 2 y) + y.count 2*a k=wt k y := strip_weight k 2 y
  rw [eq,h] at e₁
  have same : x.count 2 = y.count 2 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < a k by have := a_ge hk; omega)
    exact Nat.add_left_cancel (e₁.trans e₂.symm)
  calc
    x = strip 2 x+replicate (x.count 2) 2 := (strip_split 2 x).symm
    _ = y := by rw [eq,same,strip_split]

theorem bounded_loss {k j e C : ℕ} (hk : 2 ≤ k) (h : e ≤ a k*j+C) :
    Q k e ≤ q k j e + lossCap k C := by
  rw [← split_counts k j e]
  apply Nat.add_le_add_left
  apply Finset.card_le_card_of_injOn (strip 2)
  · intro x hx
    obtain ⟨hx,hl⟩ := Finset.mem_filter.mp hx
    obtain ⟨v,w⟩ := (mem_parts hk).mp hx
    exact mem_env hk (strip_two_valid v) (excess_room hk v (j:=j)
      (by omega) (w.le.trans h)).2
  · intro x hx y hy eq
    obtain ⟨_,wx⟩ := (mem_parts hk).mp (Finset.mem_filter.mp hx).1
    obtain ⟨_,wy⟩ := (mem_parts hk).mp (Finset.mem_filter.mp hy).1
    exact strip_two_inj hk (wx.trans wy.symm) eq

theorem first_loss {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    q k j (a k*(j+1))+1 = Q k (a k*(j+1)) := by
  have unique : missed k j (a k*(j+1)) = {replicate (j+1) 2} := by
    ext x
    rw [missed,Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨hx,hl⟩
      obtain ⟨v,w⟩ := (mem_parts hk).mp hx
      have size := (excess_room (j:=j+1) (C:=0) hk v (by omega) w.le).1
      have p : strip 2 x=0 := Multiset.card_eq_zero.mp (by omega)
      have m := twos_mem hk (j+1)
      apply strip_two_inj hk (w.trans ((mem_parts hk).mp m).2.symm)
      rw [p]
      symm
      apply filter_eq_nil.mpr
      intro u hu
      exact fun neq => neq (mem_replicate.mp hu).2
    · rintro rfl
      exact ⟨twos_mem hk _,by simp⟩
  have eq := split_counts k j (a k*(j+1))
  rwa [unique,Finset.card_singleton] at eq

theorem B_le_K {k h : ℕ} (hk : 2 ≤ k) (hc : Cover k h) (M : ℕ) :
    B k M ≤ K k M := by
  by_contra! lt
  have pos := (K_ready hk hc M).1
  have kn : K k M ≤ B k M-1 := by omega
  have eq := (K_ready hk hc M).2 (B k M-1) kn (a k*B k M)
  have loss := first_loss hk (B k M-1)
  rw [Nat.sub_add_cancel (show 1 ≤ B k M by omega)] at loss
  have := B_spec hk M
  omega

end PowerTaxicab
