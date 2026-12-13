import PowerTaxicab.Exact
import MathlibExt.NumberTheory.HilbertWaring

/-! Hilbert–Waring gives nonnegative roots. Delete only zeros, keeping all
positive roots with their multiplicities. -/
namespace PowerTaxicab
open Multiset

theorem vanish_zeros {k : ℕ} (hk : 0 < k) (x : Bag) :
    pows k (strip 0 x)=pows k x := by
  have h := congrArg (pows k) (strip_split 0 x)
  simpa [pows,Nat.zero_pow hk] using h

theorem cover_from_array {k g : ℕ} (hk : 0 < k)
    (h : ∀ n : ℕ, ∃ x : Fin g → ℕ, n = ∑ i, x i ^ k) : Cover k g := by
  intro n
  obtain ⟨x,eq⟩ := h n
  let m : Bag := (Finset.univ : Finset (Fin g)).val.map x
  refine ⟨strip 0 m, by simp [strip],?_,?_⟩
  · have len := strip_len 0 m
    have : m.card=g := by simp [m]
    omega
  · rw [vanish_zeros hk,eq]
    unfold pows m
    rw [Multiset.map_map]
    rfl

theorem waring {k : ℕ} (hk : 0 < k) : ∃ h, Cover k h := by
  obtain ⟨g,hg⟩ :=
    MathlibExt.NumberTheory.HilbertWaringWanted.hilbert_waring k hk
  exact ⟨g,cover_from_array hk hg⟩

/-- A common effective cutoff for any specified finite set of levels.
The existential h comes from a theorem, not from an external hypothesis. -/
theorem all_powers {k : ℕ} (hk : 2 ≤ k) :
    ∃ h : ℕ, Cover k h ∧ ∀ M : ℕ,
      (B k M ≤ K k M ∧ H k M ≤ K k M ∧ K k M ≤ U k h M) ∧
      AllReady k M (U k h M) ∧
      ∀ m, 1 ≤ m → m ≤ M → ∀ j ≥ U k h M, ∀ n,
       (R k j n=m ↔ ∃ e ∈ fiber k M m, n=j+e) := by
  obtain ⟨h,hc⟩ := waring (show 0 < k by omega)
  exact ⟨h,hc,fun M =>
    ⟨⟨B_le_K hk hc M,H_le_K hk hc M,K_le_U hk hc M⟩,saturation hk hc M,
      fun _ hm hM _ hj n => full_fiber hk hc hm hM hj n⟩⟩

/-- The full dichotomy also covers multiplicity one. -/
theorem conjecture_1_7 {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    ∃ J > 0, (∀ j ≥ J, ∀ n, R k j n ≠ m) ∨
      ∃ s, ∀ j ≥ J, LeastTaxicab k j m (j+s) := by
  obtain ⟨h,hc⟩ := waring (show 0 < k by omega)
  refine ⟨U k h m,U_pos _ _ _,?_⟩
  rcases dichotomy hk hc hm with hn|⟨s,_,hp⟩
  · exact .inl hn
  · exact .inr ⟨s,hp⟩

theorem threshold_of_gaps {k : ℕ} (hk : 2 ≤ k) (g : GrowingGap k) :
    ∃ M₀, ∀ M ≥ M₀, H k M = B k M ∧ K k M = B k M := by
  obtain ⟨h,hc⟩ := waring (show 0 < k by omega)
  exact exact_eventually hk hc g

end PowerTaxicab

#print axioms MathlibExt.NumberTheory.HilbertWaringWanted.hilbert_waring
#print axioms PowerTaxicab.excessEquiv
#print axioms PowerTaxicab.R_eq_q
#print axioms PowerTaxicab.all_powers
#print axioms PowerTaxicab.conjecture_1_7
#print axioms PowerTaxicab.threshold_of_gaps
