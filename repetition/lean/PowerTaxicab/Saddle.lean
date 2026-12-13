import PowerTaxicab.Window

/-! The optimum and two strict slope inequalities. The elementary power
bounds avoid differentiation of real powers. -/
noncomputable section
namespace PowerTaxicab.Analysis
open Real Filter Finset
open scoped Topology

def peak (k : ℕ) := (A k/k)^(((k+1:ℕ):ℝ)⁻¹)
def C (k : ℕ) := (k+1:ℝ)*peak k^k
def fraction (k : ℕ) (v : ℝ) := A k / ((k:ℝ)*v^(k+1))

theorem peak_pos {k : ℕ} (hk : 2 ≤ k) : 0 < peak k := by
  have := A_pos hk
  have : 0 < k := by omega
  unfold peak; positivity

theorem peak_eq {k : ℕ} (hk : 2 ≤ k) : (k:ℝ)*peak k^(k+1)=A k := by
  have h := A_pos hk
  have : 0 < k := by omega
  rw [peak,Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  field_simp

theorem C_pos {k : ℕ} (hk : 2 ≤ k) : 0 < C k := by
  have := peak_pos hk
  unfold C; positivity

theorem C_formula {k : ℕ} (hk : 2 ≤ k) :
    C k = (k+1 : ℝ)*(A k/k)^((k:ℝ)/(k+1)) := by
  have h := A_pos hk
  have : 0 < k := by omega
  rw [C,peak,←Real.rpow_mul_natCast (by positivity)]
  push_cast
  rw [div_eq_inv_mul (k:ℝ) (k+1)]

theorem optimum {k : ℕ} (hk : 2 ≤ k) : A k/peak k+peak k^k=C k := by
  have h := peak_pos hk
  rw [←peak_eq hk,pow_succ,C]
  field_simp

theorem power_bounds {x y : ℝ} (hx : 0 < x) (hxy : x < y) (k : ℕ) :
    (k:ℝ)*x^k*(y-x) ≤ x*(y^k-x^k) ∧ y*(y^k-x^k) ≤ (k:ℝ)*y^k*(y-x) := by
  have hy := hx.trans hxy
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨lo,hi⟩ := ih
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hxy.le k)
      (sub_nonneg.mpr hxy.le)
    push_cast
    rw [pow_succ,pow_succ]
    constructor
    · linarith [mul_le_mul_of_nonneg_left lo hx.le,mul_le_mul_of_nonneg_left a hx.le]
    · linarith [mul_le_mul_of_nonneg_left hi hy.le,mul_le_mul_of_nonneg_left a hy.le]

theorem right_strict {k : ℕ} (hk : 2 ≤ k) {u : ℝ} (hu : peak k < u) :
    rightRate k (peak k) u < A k/u := by
  have hp := peak_pos hk
  have h := hp.trans hu
  have dif := sub_pos.mpr (pow_lt_pow_left₀ hu hp.le (show k ≠ 0 by omega))
  have lo := (power_bounds hp hu k).1
  have strict := lo.trans_lt (mul_lt_mul_of_pos_right hu dif)
  rw [rightRate,←peak_eq hk,pow_succ]
  field_simp
  linarith

theorem left_strict {k : ℕ} (hk : 2 ≤ k) {u v : ℝ} (hu : 0 < u) (hv : u < v) :
    leftRate k u v (fraction k v) < A k/u := by
  have ha := A_pos hk
  have kp : 0 < k := by omega
  have h := hu.trans hv
  have dif := sub_pos.mpr (pow_lt_pow_left₀ hv hu.le (show k ≠ 0 by omega))
  have hi := (power_bounds hu hv k).2
  have strict := (mul_lt_mul_of_pos_right hv dif).trans_le hi
  rw [leftRate,fraction,pow_succ]
  field_simp
  linarith

theorem parameters {k : ℕ} {c : ℝ} (hk : 2 ≤ k) (hc : c < C k) :
    ∃ u v β : ℝ, peak k < u ∧ u < v ∧ rightRate k (peak k) u < A k/u ∧
      leftRate k u v β < A k/u ∧ c < A k/u + u^k*β := by
  have hp := peak_pos hk
  have kp : 0 < k := by omega
  let f : ℝ → ℝ := fun y => A k/y + y^k*fraction k (y+y-peak k)
  have hm : ContinuousAt f (peak k) := by
    have ne : peak k+peak k-peak k ≠ 0 := by linarith
    unfold f fraction
    fun_prop (disch:=first | positivity | exact ne)
  have val : f (peak k)=C k := by
    unfold f fraction
    rw [add_sub_cancel_right,peak_eq hk,div_self (A_pos hk).ne',mul_one,optimum hk]
  have he : ∀ᶠ y in 𝓝[>] (peak k), c < f y :=
    (hm.continuousWithinAt).eventually (lt_mem_nhds (val.symm ▸ hc))
  have localGt : ∀ᶠ y in 𝓝[>] (peak k), peak k < y := self_mem_nhdsWithin
  obtain ⟨u,hu,hu'⟩ := (localGt.and he).exists
  change peak k < u at hu
  let v := u+u-peak k
  have h : u < v := by unfold v; linarith
  exact ⟨u,v,fraction k v,hu,h,right_strict hk hu,left_strict hk (hp.trans hu) h,hu'⟩

end PowerTaxicab.Analysis
