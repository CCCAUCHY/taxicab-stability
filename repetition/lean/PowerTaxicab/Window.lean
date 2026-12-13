import PowerTaxicab.Boxes

/-! A finite exponential-tilting inequality. No probability space or infinite
Euler product is needed. The weight variable n has scale r = n^(1/(k+1)). -/
noncomputable section
namespace PowerTaxicab.Analysis
open Real Filter Finset
open scoped Topology

def root (k n : ℕ) : ℝ := (n:ℝ)^(((k+1:ℕ):ℝ)⁻¹)
def coeff (k n : ℕ) : ℝ := log (Q k n)/root k n
def atom (k : ℕ) (t : ℝ) (i : ℕ) : ℝ := Q k i * exp (-t*i)
def leftRate (k : ℕ) (u v β : ℝ) := A k/v + (v^k-u^k)*β
def rightRate (k : ℕ) (l u : ℝ) := A k/l + (l^k-u^k)

theorem root_pos {n : ℕ} (k : ℕ) (hn : 0 < n) : 0 < root k n := by
  unfold root; positivity

theorem root_pow (k n : ℕ) : (root k n)^(k+1)=(n:ℝ) :=
  Real.rpow_inv_natCast_pow (by positivity) (by omega)

theorem root_grows (k : ℕ) : Tendsto (root k) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : 0 < ((k+1:ℕ):ℝ)⁻¹)).comp tendsto_natCast_atTop_atTop

theorem temp_n {k n : ℕ} (hn : 0 < n) (u : ℝ) :
    temperature k u (root k n)*n=u^k*root k n := by
  have hr := root_pos k hn
  rw [temperature,div_pow,←root_pow k n,pow_succ]
  field_simp

theorem temp_mono {k n : ℕ} {l u : ℝ} (hn : 0 < n) (hl : 0 < l) (h : l ≤ u) :
    temperature k l (root k n) ≤ temperature k u (root k n) := by
  have hr := root_pos k hn
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h hr.le) _

theorem atom_nn (k : ℕ) (t : ℝ) (i : ℕ) : 0 ≤ atom k t i := by unfold atom; positivity

theorem atom_le {k i : ℕ} {x y z : ℝ} (h : -x*i ≤ z + -y*i) :
    atom k x i ≤ exp z * atom k y i := by
  unfold atom
  rw [mul_left_comm,←exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (Nat.cast_nonneg _)

theorem upper_atom {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) {u : ℝ} (hu : 0 < u)
    (hQ : 0 < Q k n) : coeff k n ≤ A k/u+u^k := by
  let r := root k n
  have hr : 0 < r := root_pos k hn
  let t := temperature k u r
  have e : (Q k n:ℝ)*exp (-t*n) ≤ exp (A k/u*r) :=
    (single_le_sum (f:=atom k t) (fun i _ => atom_nn k t i)
      (mem_range.mpr (Nat.lt_succ_self n))).trans (Z_upper hk hu hr _)
  have h := log_le_log (by positivity) e
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp,log_exp,neg_mul] at h
  have id : t*n=u^k*r := temp_n hn _
  rw [coeff,div_le_iff₀ hr]
  change log (Q k n) ≤ (A k/u+u^k)*r
  linarith

theorem window {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hQ : ∀ i ≤ n, Q k i ≤ Q k n)
    {l u v : ℝ} (hl : 0 < l) (hlu : l ≤ u) (huv : u ≤ v) (β : ℝ) (N : ℕ) :
    Z k (temperature k u (root k n)) N ≤
      exp (rightRate k l u*root k n) + exp (leftRate k u v β*root k n) +
        (n+1 : ℝ)*((Q k n:ℝ)*exp (-(u^k*β)*root k n)) := by
  let r := root k n
  let t := fun y => temperature k y r
  have hr : 0 < r := root_pos k hn
  have hu := hl.trans_le hlu
  have hv := hu.trans_le huv
  have hx : t l ≤ t u := temp_mono hn hl hlu
  have hy : t u ≤ t v := temp_mono hn hu huv
  have h0 : 0 < t u := tpos _ hu hr
  have id (x : ℝ) : t x*n=x^k*r := temp_n hn _
  let X := exp ((l^k-u^k)*r)
  let Y := exp ((v^k-u^k)*β*r)
  let C := (Q k n:ℝ)*exp (-(u^k*β)*r)
  have cn : 0 ≤ C := by unfold C; positivity
  have xn (i) : 0 ≤ X*atom k (t l) i := mul_nonneg (exp_pos _).le (atom_nn _ _ _)
  have yn (i) : 0 ≤ Y*atom k (t v) i := mul_nonneg (exp_pos _).le (atom_nn _ _ _)
  have term (i : ℕ) : atom k (t u) i ≤
      X*atom k (t l) i + Y*atom k (t v) i + if i ≤ n then C else 0 := by
    by_cases hi : i ≤ n
    · rw [if_pos hi]
      by_cases h : (i:ℝ) ≤ β*n
      · have le : atom k (t u) i ≤ Y*atom k (t v) i := by
          apply atom_le
          have step := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hy)
          have rel : (t v-t u)*(β*n)=(v^k-u^k)*β*r := by
            rw [mul_left_comm,sub_mul,id,id]
            ring
          rw [rel] at step
          linarith
        exact le.trans ((le_add_of_nonneg_left (xn i)).trans (le_add_of_nonneg_right cn))
      · have le : atom k (t u) i ≤ C := by
          apply mul_le_mul (by exact_mod_cast hQ i hi) _ (exp_pos _).le (by positivity)
          apply exp_le_exp.mpr
          have z := mul_le_mul_of_nonneg_left (le_of_not_ge h) h0.le
          rw [mul_left_comm,id] at z
          linarith
        exact le.trans (le_add_of_nonneg_left (add_nonneg (xn i) (yn i)))
    · rw [if_neg hi,add_zero]
      apply le_trans _ (le_add_of_nonneg_right (yn i))
      apply atom_le
      have s := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ i by exact_mod_cast (by omega : n ≤ i))
        (sub_nonneg.mpr hx)
      rw [sub_mul,id,id] at s
      linarith
  have total := sum_le_sum (s:=range N) (fun i _ => term i)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←sum_filter] at total
  apply total.trans
  apply add_le_add
  · apply add_le_add
    · have bound := mul_le_mul_of_nonneg_left (Z_upper hk hl hr N) (show 0 ≤ X from (exp_pos _).le)
      apply bound.trans
      change exp ((l^k-u^k)*r)*exp (A k/l*r) ≤ exp (rightRate k l u*r)
      rw [←exp_add,rightRate,add_mul,add_comm]
    · have bound := mul_le_mul_of_nonneg_left (Z_upper hk hv hr N) (show 0 ≤ Y from (exp_pos _).le)
      apply bound.trans
      change exp ((v^k-u^k)*β*r)*exp (A k/v*r) ≤ exp (leftRate k u v β*r)
      rw [←exp_add,leftRate,add_mul,add_comm]
  · have sub : (range N).filter (· ≤ n) ⊆ range (n+1) :=
      fun i h => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
    have c := card_le_card sub
    rw [card_range] at c
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) cn

end PowerTaxicab.Analysis
