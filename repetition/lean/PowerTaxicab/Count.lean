import PowerTaxicab.Basic

/-! Elementary counting and a computable inverse of Q on the multiples of a. -/
namespace PowerTaxicab
open Multiset

theorem q_le (k j e : ℕ) : q k j e ≤ Q k e :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem q_mono {i j : ℕ} (k e : ℕ) (h : i ≤ j) : q k i e ≤ q k j e := by
  apply Finset.card_le_card
  intro x hx
  rw [short,Finset.mem_filter] at hx ⊢
  exact ⟨hx.1,hx.2.trans h⟩

theorem stable_of_lt {k j e : ℕ} (hk : 2 ≤ k) (h : e < a k*(j+1)) :
    q k j e=Q k e := by
  have eq : short k j e = parts k e := by
    apply Finset.filter_true_of_mem
    intro x hx
    obtain ⟨v,w⟩ := (mem_parts hk).mp hx
    by_contra! lt
    have z := (Nat.mul_le_mul_left (a k) lt).trans (weight_lower v)
    exact (not_le_of_gt h) (z.trans w.le)
  rw [q,Q,eq]

theorem q_append {k i j e u : ℕ} (hk : 2 ≤ k) {y : Bag} (v : Valid y)
    (w : wt k y=u) (l : i+y.card ≤ j) : q k i e ≤ q k j (e+u) := by
  apply Finset.card_le_card_of_injOn (fun x => x+y)
  · intro x hx
    obtain ⟨⟨s,t⟩,len⟩ := (mem_short hk).mp hx
    exact (mem_short hk).mpr ⟨⟨valid_add s v,by rw [wt_add,t,w]⟩,by rw [card_add]; omega⟩
  · intro x _ z _ eq
    exact add_right_cancel eq

theorem Q_append {k e u : ℕ} (hk : 2 ≤ k) {y : Bag} (v : Valid y)
    (w : wt k y=u) : Q k e ≤ Q k (e+u) := by
  apply Finset.card_le_card_of_injOn (fun x => x+y)
  · intro x hx
    obtain ⟨s,t⟩ := (mem_parts hk).mp hx
    exact (mem_parts hk).mpr ⟨valid_add s v,by rw [wt_add,t,w]⟩
  · intro x _ z _ eq
    exact add_right_cancel eq

theorem twos_mem {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    replicate t 2 ∈ parts k (a k*t) :=
  (mem_parts hk).mpr ⟨valid_rep (by decide) _,by rw [wt_rep,Nat.mul_comm]; rfl⟩

theorem grid_mono {k i j : ℕ} (hk : 2 ≤ k) (h : i ≤ j) :
    Q k (a k*i) ≤ Q k (a k*j) := by
  have z := Q_append (e:=a k*i) hk (valid_rep (u:=2) (by decide) (j-i))
    ((mem_parts hk).mp (twos_mem hk (j-i))).2
  rwa [← Nat.left_distrib,Nat.add_sub_of_le h] at z

theorem grid_strict {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    Q k (a k*t) < Q k (a k*(t+b k)) := by
  let y := replicate (a k) (a k)
  let f := fun x : Bag => x+y
  have h3 := a_ge hk
  have v : Valid y := valid_rep (by omega) _
  have w : wt k y = a k * b k := wt_rep _ _ _
  have sub : (parts k (a k*t)).image f ⊂ parts k (a k*(t+b k)) := by
    constructor
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨s,r⟩ := (mem_parts hk).mp hz
      exact (mem_parts hk).mpr ⟨valid_add s v,by unfold f; rw [wt_add,w,r,Nat.left_distrib]⟩
    · intro h
      obtain ⟨z,_,hz⟩ := Finset.mem_image.mp (h (twos_mem hk (t+b k)))
      have p : a k ∈ f z := mem_add.mpr (.inr (mem_replicate.mpr ⟨by omega,rfl⟩))
      rw [hz] at p
      have he := (mem_replicate.mp p).2
      omega
  have h := Finset.card_lt_card sub
  rwa [Finset.card_image_of_injective _ (show Function.Injective f from
    fun _ _ eq => add_right_cancel eq)] at h

theorem grid_growth {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    t+1 ≤ Q k (a k*(b k*t)) := by
  induction t with
  | zero =>
    have h := twos_mem hk (b k*0)
    exact Finset.card_pos.mpr ⟨_,h⟩
  | succ t ih =>
    rw [Nat.mul_succ (b k) t]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (grid_strict hk _))

theorem Qzero {k : ℕ} (hk : 2 ≤ k) : Q k 0 = 1 := by
  have eq : parts k 0 = {0} := by
    ext x
    rw [mem_parts hk,Finset.mem_singleton]
    constructor
    · rintro ⟨v,w⟩
      have := weight_length hk v
      exact Multiset.card_eq_zero.mp (by omega)
    · rintro rfl
      simp [Valid]
  simp [Q,eq]

/-- Search only the provably sufficient range. -/
def grid (k M : ℕ) : Finset ℕ :=
  (Finset.range (b k * (M+1))).filter (fun t => Q k (a k*t) ≤ M+1)
def B (k M : ℕ) := (grid k M).sup id

theorem grid_mem {k M t : ℕ} (hk : 2 ≤ k) :
    t ∈ grid k M ↔ Q k (a k*t) ≤ M+1 := by
  rw [grid,Finset.mem_filter,Finset.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  by_contra! big
  have z := (grid_growth hk (M+1)).trans (grid_mono hk big)
  omega

theorem B_mem {k : ℕ} (hk : 2 ≤ k) (M : ℕ) : B k M ∈ grid k M := by
  have h : (grid k M).Nonempty := ⟨0,(grid_mem hk).mpr (by simp [Qzero hk])⟩
  obtain ⟨t,ht,he⟩ := Finset.exists_mem_eq_sup (grid k M) h id
  unfold B
  rw [he]
  exact ht

theorem B_spec {k : ℕ} (hk : 2 ≤ k) (M : ℕ) :
    Q k (a k*B k M) ≤ M+1 := (grid_mem hk).mp (B_mem hk M)

theorem le_B {k M t : ℕ} (hk : 2 ≤ k) (h : Q k (a k*t) ≤ M+1) :
    t ≤ B k M :=
  Finset.le_sup (f:=id) ((grid_mem hk).mpr h)

theorem B_next {k : ℕ} (hk : 2 ≤ k) (M : ℕ) :
    M+1 < Q k (a k*(B k M+1)) := by
  by_contra! h
  exact Nat.not_succ_le_self _ (le_B hk h)

theorem B_unbounded {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    ∃ M₀, ∀ M ≥ M₀, t ≤ B k M :=
  ⟨Q k (a k*t),fun _ h => le_B hk (Nat.le_succ_of_le h)⟩

end PowerTaxicab
