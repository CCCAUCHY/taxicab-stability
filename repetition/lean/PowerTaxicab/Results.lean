import PowerTaxicab.Lifting

/-! Full eventual fibers and their minima, including the case of no solution. -/
namespace PowerTaxicab

def fiber (k M m : ℕ) := (Finset.range (E k M)).filter (fun e => Q k e=m)

theorem mem_fiber {k h M m e : ℕ} (hk : 2 ≤ k) (hc : Cover k h) (hm : m ≤ M) :
    e ∈ fiber k M m ↔ Q k e=m := by
  rw [fiber,Finset.mem_filter,Finset.mem_range]
  refine ⟨And.right, fun eq => ⟨?_,eq⟩⟩
  by_contra! big
  have := tail hk hc (le_refl (U k h M)) big
  have := q_le k (U k h M) e
  omega

theorem full_fiber {k h M m j : ℕ} (hk : 2 ≤ k) (hc : Cover k h)
    (hm : 1 ≤ m) (hM : m ≤ M) (hj : U k h M ≤ j) (n : ℕ) :
    R k j n=m ↔ ∃ e ∈ fiber k M m, n=j+e := by
  constructor
  · intro eq
    have hn : j ≤ n := by
      by_contra! small
      rw [R_zero small] at eq
      omega
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [R_eq_q hk,exact_level (saturation hk hc M j hj) hM] at eq
    exact ⟨e,(mem_fiber hk hc hM).mpr eq,rfl⟩
  · rintro ⟨e,he,rfl⟩
    rw [R_eq_q hk,exact_level (saturation hk hc M j hj) hM]
    exact (mem_fiber hk hc hM).mp he

theorem U_pos (k h M : ℕ) : 0 < U k h M := by unfold U; omega

def LeastTaxicab (k j m n : ℕ) : Prop :=
  0 < n ∧ R k j n=m ∧ ∀ t : ℕ, R k j t=m → n ≤ t

theorem dichotomy {k h m : ℕ} (hk : 2 ≤ k) (hc : Cover k h) (hm : 1 ≤ m) :
    (∀ j ≥ U k h m, ∀ n, R k j n ≠ m) ∨
      ∃ s < E k m, ∀ j ≥ U k h m, LeastTaxicab k j m (j+s) := by
  by_cases hF : (fiber k m m).Nonempty
  · right
    let s := (fiber k m m).min' hF
    have hs : s ∈ fiber k m m := Finset.min'_mem _ hF
    refine ⟨s, Finset.mem_range.mp (Finset.mem_filter.mp hs).1,?_⟩
    intro j hj
    have start := U_pos k h m
    refine ⟨by omega,(full_fiber hk hc hm le_rfl hj _).mpr ⟨s,hs,rfl⟩,?_⟩
    intro t ht
    obtain ⟨e,he,rfl⟩ := (full_fiber hk hc hm le_rfl hj t).mp ht
    exact Nat.add_le_add_left (Finset.min'_le _ _ he) _
  · left
    intro j hj n hn
    obtain ⟨e,he,_⟩ := (full_fiber hk hc hm le_rfl hj n).mp hn
    exact hF ⟨e,he⟩

theorem K_ready {k h : ℕ} (hk : 2 ≤ k) (hc : Cover k h) (M : ℕ) :
    0 < K k M ∧ AllReady k M (K k M) :=
  Nat.sInf_mem (s:={J : ℕ | 0 < J ∧ AllReady k M J})
    ⟨_,U_pos _ _ _,saturation hk hc M⟩

theorem H_ready {k h : ℕ} (hk : 2 ≤ k) (hc : Cover k h) (M : ℕ) :
    0 < H k M ∧ MinReady k M (H k M) :=
  Nat.sInf_mem (s:={J : ℕ | 0 < J ∧ MinReady k M J})
    ⟨_,U_pos _ _ _,all_min (saturation hk hc M)⟩

theorem H_le_K {k h : ℕ} (hk : 2 ≤ k) (hc : Cover k h) (M : ℕ) : H k M ≤ K k M :=
  Nat.sInf_le (s:={J : ℕ | 0 < J ∧ MinReady k M J})
    ⟨(K_ready hk hc M).1,all_min (K_ready hk hc M).2⟩

theorem K_le_U {k h : ℕ} (hk : 2 ≤ k) (hc : Cover k h) (M : ℕ) : K k M ≤ U k h M :=
  Nat.sInf_le (s:={J : ℕ | 0 < J ∧ AllReady k M J})
    ⟨U_pos _ _ _,saturation hk hc M⟩

theorem first_iff {k j m : ℕ} (hk : 2 ≤ k) (hj : 0 < j) (hm : 0 < m) (e : ℕ) :
    First (q k j) m e ↔ LeastTaxicab k j m (j+e) := by
  constructor
  · rintro ⟨eq,early⟩
    refine ⟨by omega, by rwa [R_eq_q hk], ?_⟩
    intro n h
    by_cases lt : n < j
    · rw [R_zero lt] at h
      omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ n by omega)
    rw [R_eq_q hk] at h
    by_contra! hh
    exact early d (by omega) h
  · rintro ⟨_,eq,low⟩
    rw [R_eq_q hk] at eq
    refine ⟨eq,?_⟩
    intro d hd e'
    have h := low (j+d) (by rwa [R_eq_q hk])
    omega

end PowerTaxicab
