import DistinctPower.RigidBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Reconstructed after an interrupted source snapshot, not asserted to be a
byte-identical copy of the earlier proof.  The three terms are nonnegative on
the designated clusters. No asymptotic, real, or analytical result is used. -/
noncomputable section
namespace DistinctPower
open Classical

def clusterBudget (B : ℤ) (X N Y : Finset ℤ) : ℤ :=
  (∑ x ∈ X, x*(x+B)^2) + (∑ h ∈ N, (-h)*(h+B)^2) + ∑ y ∈ Y, (B-y)*y^2

private theorem low_one_eq (X N : Finset ℤ) :
    signedMoment X N 1 = (∑ x ∈ X, x) + (∑ h ∈ N, -h) := by
  simp [signedMoment,powerMoment,sub_eq_add_neg]
  exact (Finset.sum_neg_distrib (s := N) (fun z : ℤ => z)).symm

private theorem low_charge_cost {b w z : ℤ} (hw : 0 ≤ w)
    (hz : b^2 ≤ 2*(z+b^2)) : w*b^4 ≤ 4*(w*(z+b^2)^2) := by
  have h1 : 0 ≤ 2*(z+b^2)-b^2 := by linarith
  have h2 : 0 ≤ 2*(z+b^2)+b^2 := by nlinarith [sq_nonneg b]
  have hs : b^4 ≤ 4*(z+b^2)^2 := by nlinarith [mul_nonneg h1 h2]
  nlinarith only [mul_le_mul_of_nonneg_left hs hw]

/-- All low absolute first moments together cost at least a quarter of b^4
per unit.  A single remote displacement y costs at least b² y² / 2. -/
theorem bound_three_clusters {b K : ℤ} {X N Y : Finset ℤ}
    (hb : 0 < b) (hK : 1 ≤ K)
    (hX : ∀ x∈X, 0<x) (hN : ∀ h∈N, h≤0 ∧ 0≤2*h+b^2)
    (hY : ∀ y∈Y, 2*y≤b^2) (hcnt : Y.card ≤ X.card)
    (hBudget : 4*clusterBudget (b^2) X N Y ≤ K*b^4) :
    |signedMoment X N 1| ≤ K ∧ (Y.card:ℤ) ≤ K ∧ ∀ y∈Y, |y| ≤ K*b := by
  let px := ∑ x ∈ X, x*(x+b^2)^2
  let pn := ∑ h ∈ N, (-h)*(h+b^2)^2
  let py := ∑ y ∈ Y, (b^2-y)*y^2
  change 4*(px+pn+py) ≤ K*b^4 at hBudget
  have hB : 0 < b^2 := by positivity
  have hB4 : 0 < b^4 := by positivity
  have hx0 : 0 ≤ px := Finset.sum_nonneg fun x hx => mul_nonneg (hX x hx).le (sq_nonneg _)
  have hn0 : 0 ≤ pn := Finset.sum_nonneg fun h hh => mul_nonneg (by have := (hN h hh).1; omega) (sq_nonneg _)
  have hyt (y) (hy : y∈Y) : 0 ≤ (b^2-y)*y^2 :=
    mul_nonneg (by have := hY y hy; omega) (sq_nonneg _)
  have hy0 : 0 ≤ py := Finset.sum_nonneg hyt
  have hxCost : (∑ x ∈ X, x)*b^4 ≤ 4*px := by
    dsimp only [px]
    rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_le_sum (fun x hx => low_charge_cost (hX x hx).le (by have := hX x hx; omega))
  have hnCost : (∑ h ∈ N, -h)*b^4 ≤ 4*pn := by
    dsimp only [pn]
    rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_le_sum (fun h hh => low_charge_cost (by have := (hN h hh).1; omega)
      (by have := (hN h hh).2; linarith))
  have hnSum : 0 ≤ ∑ h ∈ N, -h :=
    Finset.sum_nonneg fun h hh => neg_nonneg.mpr (hN h hh).1
  have hxSum : 0 ≤ ∑ x ∈ X, x := Finset.sum_nonneg fun x hx => (hX x hx).le
  have hU : (∑ x ∈ X,x)+(∑ h ∈ N,-h) ≤ K := by
    apply le_of_mul_le_mul_right _ hB4
    rw [add_mul]
    linarith only [hxCost,hnCost,hy0,hBudget]
  have hxcard : (X.card:ℤ) ≤ ∑ x ∈ X, x := by
    simpa only [Finset.sum_const, nsmul_eq_mul,mul_one] using
      (Finset.sum_le_sum (s:=X) (f:=fun _ : ℤ => (1:ℤ)) (g:=fun x => x)
        (fun x hx => by change (1:ℤ) ≤ x; have := hX x hx; omega))
  refine ⟨?_,?_,?_⟩
  · rw [low_one_eq,abs_of_nonneg (add_nonneg hxSum hnSum)]
    exact hU
  · have hc : (Y.card:ℤ) ≤ (X.card:ℤ) := by exact_mod_cast hcnt
    omega
  · intro y hy
    have hterm : (b^2-y)*y^2 ≤ py := Finset.single_le_sum hyt hy
    have hfac : b^2 ≤ 2*(b^2-y) := by have := hY y hy; linarith
    have hy2 : y^2*b^2 ≤ (K*b^2)*b^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hfac (sq_nonneg y),hBudget,hterm,hx0,hn0,hy0]
    have hy2' : y^2 ≤ K*b^2 := le_of_mul_le_mul_right hy2 hB
    have ht : K*b^2 ≤ (K*b)^2 := by
      nlinarith only [mul_nonneg (by nlinarith [mul_nonneg (show 0 ≤ K by omega) (show 0 ≤ K-1 by omega)] : 0 ≤ K^2-K)
        (sq_nonneg b)]
    have hu : 0 ≤ K*b := mul_nonneg (by omega) hb.le
    exact abs_le_of_sq_le_sq (hy2'.trans ht) hu

private theorem moment_bound_from_coords {S : Finset ℤ} {K : ℤ}
    (h : ∀ x∈S, |x| ≤ K) (d : ℕ) :
    |powerMoment S (d+1)| ≤ (∑ x∈S, |x|)*K^d := by
  rw [Finset.sum_mul]
  have ha (x : ℤ) (hx : x∈S) : |x^(d+1)| ≤ |x| * K^d := by
    rw [abs_pow,pow_succ,mul_comm (|x| ^d)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (h x hx) d) (abs_nonneg x)
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun x hx => (abs_le.mp (ha x hx)).1)
  · exact Finset.sum_le_sum (fun x hx => (abs_le.mp (ha x hx)).2)

/-- Higher unsigned moments of the low signed cloud require no information on
its cardinality; its complete absolute first moment is enough. -/
theorem low_signed_moment_bound {X N : Finset ℤ} {K : ℤ}
    (hX : ∀ x∈X, 0<x) (hN : ∀ y∈N, y≤0)
    (hK : 0≤K) (hU : signedMoment X N 1 ≤ K) (d : ℕ) :
    |signedMoment X N (d+1)| ≤ K^(d+1) := by
  have hLow : (∑ x∈X, |x|)+(∑ y∈N, |y|) ≤ K := by
    rw [low_one_eq] at hU
    have h1 : (∑ x∈X, |x|) = ∑ x∈X, x :=
      Finset.sum_congr rfl (fun x hx => abs_of_pos (hX x hx))
    have h2 : (∑ y∈N, |y|) = ∑ y∈N, -y :=
      Finset.sum_congr rfl (fun y hy => abs_of_nonpos (hN y hy))
    rwa [h1,h2]
  have h0X : 0 ≤ ∑ x∈X, |x| := Finset.sum_nonneg fun x _ => abs_nonneg x
  have h0N : 0 ≤ ∑ y∈N, |y| := Finset.sum_nonneg fun y _ => abs_nonneg y
  have hXc (x) (hx : x∈X) : |x| ≤ K := by
    have hs : |x| ≤ ∑ x∈X, |x| := Finset.single_le_sum (fun z _ => abs_nonneg z) hx
    omega
  have hNc (y) (hy : y∈N) : |y| ≤ K := by
    have hs : |y| ≤ ∑ y∈N, |y| := Finset.single_le_sum (fun z _ => abs_nonneg z) hy
    omega
  have hs := mul_le_mul_of_nonneg_right hLow (pow_nonneg hK d)
  rw [add_mul] at hs
  obtain ⟨hxl,hxu⟩ := abs_le.mp (moment_bound_from_coords hXc d)
  obtain ⟨hnl,hnu⟩ := abs_le.mp (moment_bound_from_coords hNc d)
  rw [signedMoment,pow_succ,mul_comm (K^d)]
  apply abs_le.mpr
  constructor <;> omega

end DistinctPower
