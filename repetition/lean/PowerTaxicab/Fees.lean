import PowerTaxicab.Heat

/-! Finite logarithmic products. Define zeta on the real half-line of
absolute convergence by its positive Dirichlet series, starting at 1. -/
noncomputable section
namespace PowerTaxicab.Analysis
open Real Filter Finset
open scoped Topology

def zTerm (k i : ℕ) := 1 / ((i:ℝ)+1)^((k:ℝ)⁻¹+1)
def zetaReal (s : ℝ) := ∑' i : ℕ, 1/((i:ℝ)+1)^s
def A (k : ℕ) := Gamma ((k:ℝ)⁻¹+1) * zetaReal ((k:ℝ)⁻¹+1)
def fee (k : ℕ) (t : ℝ) (m : ℕ) := ∑ i ∈ range m, -log (1-exp (-t*w k i))
def temperature (k : ℕ) (u r : ℝ) := (u/r)^k

theorem zsum {k : ℕ} (hk : 2 ≤ k) :
    HasSum (zTerm k) (zetaReal ((k:ℝ)⁻¹+1)) := by
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h := Real.summable_one_div_nat_rpow.mpr
    (show 1 < (k:ℝ)⁻¹+1 by simpa using inv_pos.mpr kp)
  have hs : Summable (zTerm k) := by
    unfold zTerm
    simpa using (summable_nat_add_iff 1).mpr h
  exact hs.hasSum

theorem A_pos {k : ℕ} (hk : 2 ≤ k) : 0 < A k := by
  apply mul_pos (Gamma_pos_of_pos (by positivity))
  exact (zsum hk).summable.tsum_pos (fun i => by unfold zTerm; positivity) 0
    (by unfold zTerm; positivity)

theorem tpos {u r : ℝ} (k : ℕ) (hu : 0 < u) (hr : 0 < r) :
    0 < temperature k u r := by unfold temperature; positivity

theorem smallExp {k : ℕ} {t : ℝ} (hk : 2 ≤ k) (ht : 0 < t) (i : ℕ) :
    exp (-t*w k i) < 1 := exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (by linarith) (w_pos hk i))

theorem fee_sum {k : ℕ} {t : ℝ} (hk : 2 ≤ k) (ht : 0 < t) (m : ℕ) :
    HasSum (fun j : ℕ => heat k ((j+1)*t) m/(j+1)) (fee k t m) := by
  have h : HasSum (fun j : ℕ => ∑ i ∈ range m, exp (-t*w k i)^(j+1)/(j+1))
      (fee k t m) :=
    hasSum_sum (f:=fun i (j : ℕ) => exp (-t*w k i)^(j+1)/(j+1 : ℝ))
      (s:=range m) (a:=fun i => -log (1-exp (-t*w k i)))
      fun i _ => Real.hasSum_pow_div_log_of_abs_lt_one (x:=exp (-t*w k i))
        (by rw [abs_of_pos (exp_pos _)]; exact smallExp hk ht i)
  refine h.congr_fun (fun j => ?_)
  rw [heat,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [←exp_nat_mul,Nat.cast_add,Nat.cast_one]
  congr 2
  ring

theorem scale_eq {k : ℕ} {u r : ℝ} (hk : 2 ≤ k) (hu : 0 < u) (hr : 0 < r) (j : ℕ) :
    scale k ((j+1)*temperature k u r)/(j+1) =
      Gamma ((k:ℝ)⁻¹+1) / u * r * zTerm k j := by
  have h := tpos k hu hr
  rw [scale,zTerm,Real.mul_rpow (by positivity) h.le,Real.rpow_neg (by positivity),
    Real.rpow_neg h.le, temperature,
    Real.pow_rpow_inv_natCast (by positivity) (by omega),Real.rpow_add (by positivity),
    Real.rpow_one]
  field_simp

theorem fee_upper {k : ℕ} {u r : ℝ} (hk : 2 ≤ k) (hu : 0 < u) (hr : 0 < r) (m : ℕ) :
    fee k (temperature k u r) m ≤ A k/u*r := by
  have h := fee_sum hk (tpos k hu hr) m
  have g := (zsum hk).mul_left (Gamma ((k:ℝ)⁻¹+1)/u*r)
  rw [A,show Gamma ((k:ℝ)⁻¹+1)*zetaReal ((k:ℝ)⁻¹+1)/u*r =
    Gamma ((k:ℝ)⁻¹+1)/u*r*zetaReal ((k:ℝ)⁻¹+1) by ring,←h.tsum_eq,←g.tsum_eq]
  apply h.summable.tsum_le_tsum _ g.summable
  intro j
  rw [←scale_eq hk hu hr]
  exact div_le_div_of_nonneg_right (heat_upper hk (mul_pos (by positivity)
    (tpos k hu hr)) _) (by positivity)

end PowerTaxicab.Analysis
