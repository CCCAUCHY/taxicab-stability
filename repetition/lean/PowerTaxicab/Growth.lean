import PowerTaxicab.Saddle
import PowerTaxicab.Gap

/-! Leading coefficient asymptotics, proved by a finite exponential tilt.
The increasing tail is supplied by the combinatorial injection. -/
noncomputable section
namespace PowerTaxicab.Analysis
open Real Filter Finset
open scoped Topology

theorem negligible (k : ℕ) {w z : ℝ} (hw : w < z) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+3)*exp (w*root k n) ≤ exp (z*root k n) := by
  have h : Tendsto (fun n : ℕ => log n / root k n) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (show 0 < ((k+1:ℕ):ℝ)⁻¹ by positivity)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have g := (tendsto_const_nhds (x:=log 4)).div_atTop (root_grows k)
  have s := g.add h
  rw [zero_add] at s
  filter_upwards [eventually_gt_atTop (0:ℕ),s.eventually (gt_mem_nhds (sub_pos.mpr hw))]
    with n hn hsmall
  change log 4 / root k n + log n / root k n < z-w at hsmall
  rw [←add_div,div_lt_iff₀ (root_pos k hn)] at hsmall
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have s₁ : (n:ℝ)+3 ≤ exp ((z-w)*root k n) := by
    apply le_trans (b:=4*(n:ℝ)) (by linarith)
    rw [←Real.log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity)]
    exact hsmall.le
  apply (mul_le_mul_of_nonneg_right s₁ (exp_pos _).le).trans
  rw [←exp_add,sub_mul,sub_add_cancel]

theorem peak_row {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ n in atTop, 0 < Q k n ∧ ∀ i ≤ n, Q k i ≤ Q k n := by
  obtain ⟨N,h⟩ := beats_prefix (growing_gap hk) 1
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn0
  constructor
  · have := h n hn 0 hn0
    omega
  · intro i hi
    rcases hi.eq_or_lt with rfl|hlt
    · exact le_rfl
    · have := h n hn i hlt
      omega

theorem coeff_lower {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : c < C k) :
    ∀ᶠ n in atTop, c < coeff k n := by
  obtain ⟨u,v,β,h₁,h₂,hr,hl,hc'⟩ := parameters hk hc
  have hp := peak_pos hk
  have hu := hp.trans h₁
  let w := max (max (rightRate k (peak k) u) (leftRate k u v β)) (c-u^k*β)
  have lt : w < A k/u := max_lt (max_lt hr hl) (by linarith)
  obtain ⟨z,hw,hz⟩ := exists_between lt
  have hZ := (root_grows k).eventually (Z_lower hk hu hz)
  filter_upwards [hZ,negligible k hw,eventually_gt_atTop 0,peak_row hk] with n hN small hn hpq
  obtain ⟨N,hN⟩ := hN
  obtain ⟨hQ,hrow⟩ := hpq
  have r := root_pos k hn
  have cap (x : ℝ) (hx : x ≤ w) : exp (x*root k n) ≤ exp (w*root k n) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx r.le)
  have R := cap _ ((le_max_left _ _).trans (le_max_left _ _) :
    rightRate k (peak k) u ≤ w)
  have L := cap _ ((le_max_right _ _).trans (le_max_left _ _) : leftRate k u v β ≤ w)
  by_contra! bad
  rw [coeff,div_le_iff₀ r,log_le_iff_le_exp (by positivity)] at bad
  have mid : (Q k n:ℝ)*exp (-(u^k*β)*root k n) ≤ exp (w*root k n) := by
    apply (mul_le_mul_of_nonneg_right bad (exp_pos _).le).trans
    rw [←exp_add,←add_mul,←sub_eq_add_neg]
    exact cap _ (le_max_right _ _)
  have mid' := mul_le_mul_of_nonneg_left mid (show 0 ≤ (n:ℝ)+1 by positivity)
  have win := window hk hn hrow hp h₁.le h₂.le β N
  change exp (z*root k n) < Z k (temperature k u (root k n)) N at hN
  have contradiction := lt_of_lt_of_le hN (win.trans (add_le_add (add_le_add R L) mid'))
  linarith

theorem coeff_limit {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => log (Q k n) / (n:ℝ)^(((k+1:ℕ):ℝ)⁻¹)) atTop (𝓝 (C k)) := by
  change Tendsto (coeff k) atTop (𝓝 (C k))
  apply tendsto_order.mpr
  refine ⟨fun _ hc => coeff_lower hk hc,?_⟩
  intro b hb
  filter_upwards [peak_row hk,eventually_gt_atTop 0] with n h hn
  exact lt_of_le_of_lt (upper_atom hk hn (peak_pos hk) h.1) ((optimum hk).trans_lt hb)

end PowerTaxicab.Analysis

#print axioms PowerTaxicab.Analysis.coeff_limit
