import PowerTaxicab.Count
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Integral estimates for the heat sums. All comparisons are on finite
ranges. The only infinite integral evaluated here is the Gamma integral. -/
noncomputable section
namespace PowerTaxicab.Analysis
open Real Filter Finset
open scoped Topology
open MeasureTheory

def w (k i : ℕ) : ℝ := ((i+2)^k-1 : ℕ)
def kernel (k : ℕ) (b x : ℝ) := exp (-b*x^k)
def heat (k : ℕ) (b : ℝ) (m : ℕ) := ∑ i ∈ range m, exp (-b*w k i)
def scale (k : ℕ) (b : ℝ) := b ^ (-(k:ℝ)⁻¹) * Gamma ((k:ℝ)⁻¹ + 1)
def segment (k : ℕ) (b : ℝ) (m : ℕ) := ∫ x in (0:ℝ)..((m+2:ℕ):ℝ), kernel k b x

theorem w_bounds {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    ((i+1:ℕ):ℝ)^k ≤ w k i ∧ w k i ≤ ((i+2:ℕ):ℝ)^k := by
  have h : (i+1)^k < (i+2)^k := Nat.pow_lt_pow_left (by omega) (by omega)
  unfold w
  constructor
  · exact_mod_cast (show (i+1)^k ≤ (i+2)^k-1 by omega)
  · exact_mod_cast Nat.sub_le ((i+2)^k) 1

theorem w_pos {k : ℕ} (hk : 2 ≤ k) (i : ℕ) : 0 < w k i :=
  lt_of_lt_of_le (by positivity) (w_bounds hk i).1

theorem kernel_anti {k : ℕ} {b : ℝ} (hb : 0 < b) (m : ℕ) :
    AntitoneOn (kernel k b) (Set.Icc 0 (0+(m:ℝ))) := by
  intro x hx y _ h
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx.1 h k)
    (neg_nonpos.mpr hb.le))

theorem kernel_int {k : ℕ} {b : ℝ} (hk : 2 ≤ k) (hb : 0 < b) :
    IntegrableOn (kernel k b) (Set.Ioi 0) := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  unfold kernel
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow neg_one_lt_zero h hb

theorem kernel_mass {k : ℕ} {b : ℝ} (hk : 2 ≤ k) (hb : 0 < b) :
    (∫ x in Set.Ioi 0, kernel k b x) = scale k b := by
  have h : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  simpa [kernel,scale,neg_div,one_div] using integral_exp_neg_mul_rpow h hb

theorem segments {k : ℕ} {b : ℝ} (hk : 2 ≤ k) (hb : 0 < b) :
    Tendsto (segment k b) atTop (𝓝 (scale k b)) := by
  have h : Tendsto (fun m : ℕ => ((m+2:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  rw [←kernel_mass hk hb]
  exact intervalIntegral_tendsto_integral_Ioi 0 (kernel_int hk hb) h

theorem heat_upper {k : ℕ} {b : ℝ} (hk : 2 ≤ k) (hb : 0 < b) (m : ℕ) :
    heat k b m ≤ scale k b := by
  have u := (kernel_anti (k:=k) hb m).sum_le_integral
  simp only [zero_add] at u
  rw [←kernel_mass hk hb]
  refine le_trans (b:=∑ i ∈ range m, kernel k b ((i+1:ℕ):ℝ)) ?_ (u.trans ?_)
  · apply sum_le_sum
    intro i _
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (w_bounds hk i).1 (neg_nonpos.mpr hb.le))
  · rw [intervalIntegral.integral_of_le (by positivity)]
    exact setIntegral_mono_set (kernel_int hk hb)
      (Eventually.of_forall fun _ => (exp_pos _).le)
      (Eventually.of_forall fun _ hx => hx.1)

theorem heat_lower {k : ℕ} {b : ℝ} (hk : 2 ≤ k) (hb : 0 < b) (m : ℕ) :
    segment k b m ≤ 2 + heat k b m := by
  have l := (kernel_anti (k:=k) hb (m+2)).integral_le_sum
  simp only [zero_add] at l
  apply l.trans
  rw [Nat.add_comm m 2, sum_range_add]
  apply add_le_add
  · simp only [sum_range_succ,sum_range_zero,zero_add]
    have aux (i : ℕ) : kernel k b i ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    linarith [aux 0,aux 1]
  · apply sum_le_sum
    intro i _
    rw [Nat.add_comm 2 i]
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (w_bounds hk i).2 (neg_nonpos.mpr hb.le))

end PowerTaxicab.Analysis
