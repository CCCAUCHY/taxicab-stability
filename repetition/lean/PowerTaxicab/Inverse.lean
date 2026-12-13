import PowerTaxicab.Growth

/-! Invert coefficient growth on the exact grid. Using the previous grid
point on the left keeps M+1 out of the logarithm in the limit statement. -/
noncomputable section
namespace PowerTaxicab.Analysis
open Real Filter Finset
open scoped Topology

def logPow (k n : ℕ) := (log n)^(k+1)
def leading (k : ℕ) := 1/((a k:ℝ)*C k^(k+1))

theorem logPow_mono {i j : ℕ} (k : ℕ) (hi : 0 < i) (hij : i ≤ j) :
    logPow k i ≤ logPow k j :=
  pow_le_pow_left₀ (log_nonneg (by exact_mod_cast hi))
    (log_le_log (by positivity) (by exact_mod_cast hij)) _

theorem log_limit {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => logPow k (Q k n) / n) atTop (𝓝 (C k^(k+1))) := by
  have t : Tendsto (coeff k) atTop (𝓝 (C k)) := coeff_limit hk
  apply (t.pow (k+1)).congr'
  filter_upwards with n
  rw [coeff,div_pow,root_pow,logPow]

theorem B_grows {k : ℕ} (hk : 2 ≤ k) : Tendsto (B k) atTop atTop :=
  tendsto_atTop.2 (fun n => eventually_atTop.2 (B_unbounded hk n))

theorem a_grows {k : ℕ} (hk : 2 ≤ k) : Tendsto (fun n => a k*n) atTop atTop := by
  apply tendsto_atTop_mono (f:=id) _ tendsto_id
  intro n
  have := Nat.mul_le_mul_right n (show 1 ≤ a k by have := a_ge hk; omega)
  simpa using this

theorem offset_limit {f : ℕ → ℕ} {z : ℝ} (hf : Tendsto f atTop atTop)
    {g : ℕ → ℕ} (diff : ∀ᶠ n in atTop, (g n:ℝ)=f n+z) :
    Tendsto (fun n => (g n:ℝ)/f n) atTop (𝓝 1) := by
  have tp : Tendsto (fun n => (f n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hf
  have h := (tendsto_const_nhds (x:=z)).div_atTop tp
  have h' := (tendsto_const_nhds (x:=(1:ℝ))).add h
  rw [add_zero] at h'
  apply h'.congr'
  filter_upwards [diff,hf.eventually (eventually_gt_atTop 0)] with n he hp
  rw [he,add_div,div_self (by positivity)]

theorem scaled_grid {k : ℕ} (hk : 2 ≤ k) {g : ℕ → ℕ} (hg : Tendsto g atTop atTop)
    (h : Tendsto (fun M => (g M:ℝ)/B k M) atTop (𝓝 1)) :
    Tendsto (fun M => logPow k (Q k (a k*g M))/B k M) atTop (𝓝 ((a k:ℝ)*C k^(k+1))) := by
  have t := (log_limit hk).comp ((a_grows hk).comp hg)
  have t' := ((tendsto_const_nhds (x:=(a k:ℝ))).mul t).mul h
  rw [mul_one] at t'
  apply t'.congr'
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with M hM
  have ha : 0 < a k := by have := a_ge hk; omega
  simp only [Function.comp_apply,Nat.cast_mul]
  have hb : (B k M:ℝ) = 0 ∨ (B k M:ℝ) ≠ 0 := eq_or_ne _ _
  rcases hb with hb|hb
  · simp [hb]
  · field_simp

theorem previous {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ M : ℕ in atTop, 0 < Q k (a k*(B k M-1)) ∧ Q k (a k*(B k M-1)) ≤ M := by
  obtain ⟨N,gap⟩ := beats_prefix (growing_gap hk) 1
  have t := (a_grows hk).comp (B_grows hk)
  have t' : Tendsto (fun M => B k M-1) atTop atTop := by
    apply tendsto_atTop.2
    intro i
    filter_upwards [(B_grows hk).eventually (eventually_ge_atTop (i+1))] with M hm
    omega
  filter_upwards [t.eventually (eventually_ge_atTop N),
    ((a_grows hk).comp t').eventually (peak_row hk),
    (B_grows hk).eventually (eventually_gt_atTop 0)] with M hM hp hm
  have ha : 0 < a k := by have := a_ge hk; omega
  have small := gap (a k*B k M) hM (a k*(B k M-1)) (Nat.mul_lt_mul_of_pos_left (by omega) ha)
  exact ⟨hp.1,by have := B_spec hk M; omega⟩

theorem B_limit {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun M => (B k M:ℝ)/(log M)^(k+1)) atTop (𝓝 (leading k)) := by
  have t := B_grows hk
  have tg : Tendsto (fun M => B k M-1) atTop atTop := by
    apply tendsto_atTop.2
    intro i
    filter_upwards [t.eventually (eventually_ge_atTop (i+1))] with M hm
    omega
  have tf : Tendsto (fun M => B k M+1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp t
  have l := scaled_grid hk tg (offset_limit (z:=-1) t (by
    filter_upwards [t.eventually (eventually_ge_atTop 1)] with M hm
    rw [Nat.cast_sub hm,Nat.cast_one,sub_eq_add_neg]))
  have u := scaled_grid hk tf (offset_limit (z:=1) t (by simp))
  have s : Tendsto (fun M => logPow k M/B k M) atTop (𝓝 ((a k:ℝ)*C k^(k+1))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
    · filter_upwards [previous hk] with M hM
      exact div_le_div_of_nonneg_right (logPow_mono k hM.1 hM.2) (by positivity)
    · filter_upwards [eventually_gt_atTop 0] with M hM
      have e := B_next hk M
      exact div_le_div_of_nonneg_right (logPow_mono k hM (by omega)) (by positivity)
  have ha : 0 < a k := by have := a_ge hk; omega
  have hc := C_pos hk
  simpa only [inv_div,leading,one_div,logPow] using s.inv₀ (by positivity)

theorem main_limits {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun M => (H k M:ℝ)/(log M)^(k+1)) atTop (𝓝 (leading k)) ∧
    Tendsto (fun M => (K k M:ℝ)/(log M)^(k+1)) atTop (𝓝 (leading k)) := by
  obtain ⟨N,h⟩ := sharp_eventually hk
  constructor
  · apply (B_limit hk).congr'
    filter_upwards [eventually_ge_atTop N] with M hM
    rw [(h M hM).1]
  · apply (B_limit hk).congr'
    filter_upwards [eventually_ge_atTop N] with M hM
    rw [(h M hM).2]

end PowerTaxicab.Analysis

#print axioms PowerTaxicab.Analysis.C_formula
#print axioms PowerTaxicab.Analysis.B_limit
#print axioms PowerTaxicab.Analysis.main_limits
