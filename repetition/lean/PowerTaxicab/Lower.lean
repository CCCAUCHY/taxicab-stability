import PowerTaxicab.Fees

/-! The lower logarithmic-product estimate needs only a fixed finite number
of terms from the logarithm series. The two missing roots cost O(1) per term. -/
noncomputable section
namespace PowerTaxicab.Analysis
open Real Filter Finset
open scoped Topology

def errorSum (D : ℕ) := ∑ j ∈ range D, (2:ℝ)/(j+1)

theorem finite_lower {k : ℕ} {t : ℝ} (hk : 2 ≤ k) (ht : 0 < t) (D m : ℕ) :
    ∑ j ∈ range D, segment k ((j+1)*t) m/(j+1) ≤ errorSum D+fee k t m := by
  have h := fee_sum hk ht m
  have hf : ∑ j ∈ range D, heat k ((j+1)*t) m/(j+1) ≤ fee k t m := by
    rw [←h.tsum_eq]
    exact h.summable.sum_le_tsum _ (fun j _ =>
      div_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) (by positivity))
  apply le_trans _ (add_le_add (le_refl _) hf)
  rw [errorSum,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [←add_div]
  exact div_le_div_of_nonneg_right (heat_lower hk (by positivity) _) (by positivity)

theorem segments_sum {k : ℕ} {u r : ℝ} (hk : 2 ≤ k) (hu : 0 < u) (hr : 0 < r) (D : ℕ) :
    Tendsto (fun m => ∑ j ∈ range D, segment k ((j+1)*temperature k u r) m/(j+1))
      atTop (𝓝 ((∑ j ∈ range D, Gamma ((k:ℝ)⁻¹+1)/u*zTerm k j)*r)) := by
  rw [Finset.sum_mul]
  apply tendsto_finset_sum
  intro j _
  rw [show Gamma ((k:ℝ)⁻¹+1)/u*zTerm k j*r =
    Gamma ((k:ℝ)⁻¹+1)/u*r*zTerm k j by ring,←scale_eq hk hu hr]
  exact (segments hk (mul_pos (by positivity) (tpos k hu hr))).div_const _

theorem fee_lower {k : ℕ} {u z : ℝ} (hk : 2 ≤ k) (hu : 0 < u) (hz : z < A k/u) :
    ∀ᶠ r : ℝ in atTop, ∃ m, z*r < fee k (temperature k u r) m := by
  have g : Tendsto (fun D => ∑ j ∈ range D, Gamma ((k:ℝ)⁻¹+1)/u*zTerm k j) atTop
      (𝓝 (A k/u)) := by
    rw [A,mul_div_right_comm]
    exact ((zsum hk).mul_left _).tendsto_sum_nat
  obtain ⟨D,hD⟩ := (g.eventually (lt_mem_nhds hz)).exists
  let L := ∑ j ∈ range D, Gamma ((k:ℝ)⁻¹+1)/u*zTerm k j
  change z < L at hD
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (errorSum D/(L-z))]
    with r hr hr'
  have lt : errorSum D+z*r < L*r := by
    have := (div_lt_iff₀ (sub_pos.mpr hD)).mp hr'
    linarith
  obtain ⟨m,hm⟩ := ((segments_sum hk hu hr D).eventually (lt_mem_nhds lt)).exists
  exact ⟨m,lt_of_add_lt_add_left (lt_of_lt_of_le hm (finite_lower hk (tpos k hu hr) D m))⟩

end PowerTaxicab.Analysis
