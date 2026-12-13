import DistinctPower.Moments

/-! Quantitative integer rigidity at the first three moments of the neutral
cluster lift. No claim in this module presupposes a classification of diagrams:
the far cluster Y is an arbitrary finite set of signed integers. -/
namespace DistinctPower

/-- Uniform bound for the actual power moment, also at degree zero. -/
theorem rigid_moment_abs_le {Y : Finset ℤ} {L : ℤ}
    (h : ∀ y∈Y, |y|≤L) (d : ℕ) : |powerMoment Y d| ≤ (Y.card:ℤ)*L^d := by
  calc
    _ ≤ ∑ y ∈ Y, |y^d| := Finset.abs_sum_le_sum_abs (fun y : ℤ => y^d) Y
    _ ≤ ∑ _y ∈ Y, L^d := Finset.sum_le_sum (fun y hy => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h y hy) d)
    _ = _ := by simp

/-- A bound on an actual square moment bounds each individual absolute root. -/
theorem rigid_root_abs_of_second {Y : Finset ℤ} {K : ℤ} (hK : 0≤K)
    (hQ : powerMoment Y 2 ≤ K^2) {y : ℤ} (hy : y∈Y) : |y|≤K := by
  apply abs_le_of_sq_le_sq ?_ hK
  exact (Finset.single_le_sum (f:=fun x : ℤ => x^2) (fun x _ => sq_nonneg x) hy).trans hQ

private theorem abs_sub_pair (x y : ℤ) : |x-y|≤|x|+|y| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)

/-- Exact integer two-stage recovery. Coarse errors are only required to be
small relative to 3B². The refined error is required only *after* the far
square moment has become equal to the bounded low value. -/
theorem rigid_cubic_scalar {B s q u v w Q C : ℤ} (hB : 0 < B)
    (h2 : Q=v+2*B*(u-s)) (h3 : 3*B^2*(u-s)=3*B*(Q-q)+w-C)
    (hcoarse : |3*B*(v-q)+w-C| < 3*B^2)
    (hfine : Q=v → |w-C| < 3*B) : u=s ∧ Q=v ∧ v=q ∧ C=w := by
  have he : (3*B*(v-q)+w-C)+(3*B^2)*(u-s)=0 := by
    rw [h2] at h3
    nlinarith only [h3]
  have hs := (split_integer_scale (by positivity) hcoarse he).2
  have hus : u=s := sub_eq_zero.mp hs
  have hQ : Q=v := by simpa only [hus,sub_self,mul_zero,add_zero] using h2
  have he' : (w-C)+(3*B)*(Q-q)=0 := by
    rw [hus,sub_self,mul_zero] at h3
    linarith only [h3]
  obtain ⟨hw,hv⟩ := split_integer_scale (by positivity) (hfine hQ) he'
  exact ⟨hus,hQ,hQ.symm.trans (sub_eq_zero.mp hv),(sub_eq_zero.mp hw).symm⟩

/-- A signed first moment pins the integral number of far holes at J, although
the original solution need not be assumed to have J such holes in advance. -/
theorem rigid_far_count {Y : Finset ℤ} {K b J u : ℤ}
    (hK : 1≤K) (hscale : 4*K^2≤b) (hu : |u|≤K) (hcard : (Y.card:ℤ)≤K)
    (hY : ∀ y∈Y, |y|≤K*b) (he : J*b^2=(Y.card:ℤ)*b^2+u-powerMoment Y 1) :
    (Y.card:ℤ)=J ∧ powerMoment Y 1=u := by
  have hK1 : K≤K^2 := by simpa using pow_le_pow_right₀ hK (show 1≤2 by decide)
  have hb : 1≤b := by omega
  have hp : |powerMoment Y 1| ≤ K^2*b := calc
    _ ≤ (Y.card:ℤ)*(K*b)^1 := rigid_moment_abs_le hY 1
    _ ≤ K*(K*b)^1 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring
  have hprod := mul_nonneg (show 0≤b-2*K^2 by omega) (show 0≤b by omega)
  have hg : K+K^2*b < b^2 := by
    have hpos := mul_nonneg (show 0≤K^2-1 by nlinarith only [hK1,hK])
      (show 0≤b-1 by omega)
    nlinarith only [hprod,hpos,hK1,hscale,hb,hK]
  have hdiff := (abs_sub_pair u (powerMoment Y 1)).trans (add_le_add hu hp)
  have hzero : (u-powerMoment Y 1)+b^2*((Y.card:ℤ)-J)=0 := by nlinarith only [he]
  obtain ⟨h0,h1⟩ := split_integer_scale (by positivity) (hdiff.trans_lt hg) hzero
  exact ⟨sub_eq_zero.mp h1,(sub_eq_zero.mp h0).symm⟩

/-- Fully quantitative first-three-moment rigidity at B=b². A possibly
negative far root is allowed; after u=s a small square moment provides the
refined bound automatically. The hypotheses contain no limit notation and no
assumption that the final two cubics already differ by less than 3B. -/
theorem rigid_first_three {Y : Finset ℤ} {K b s q u v w : ℤ}
    (hK : 1≤K) (hscale : 4*K^4≤b) (hcard : (Y.card:ℤ)≤K)
    (hY : ∀ y∈Y, |y|≤K*b) (hq : |q|≤K) (hv : |v|≤K^2) (hw : |w|≤K^3)
    (h2 : powerMoment Y 2=v+2*b^2*(u-s))
    (h3 : 3*(b^2)^2*(u-s)=3*b^2*(powerMoment Y 2-q)+w-powerMoment Y 3) :
    u=s ∧ powerMoment Y 2=v ∧ v=q ∧ powerMoment Y 3=w := by
  have hK14 : K≤K^4 := by simpa using pow_le_pow_right₀ hK (show 1≤4 by decide)
  have hK24 : K^2≤K^4 := pow_le_pow_right₀ hK (by decide)
  have hK34 : K^3≤K^4 := pow_le_pow_right₀ hK (by decide)
  have hb : 4≤b := by omega
  have hQv := (abs_sub_pair v q).trans (add_le_add hv hq)
  have hfar : |powerMoment Y 3| ≤ b^4 := calc
    _ ≤ (Y.card:ℤ)*(K*b)^3 := rigid_moment_abs_le hY 3
    _ ≤ K*(K*b)^3 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = K^4*b^3 := by ring
    _ ≤ b*b^3 := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    _ = _ := by ring
  apply rigid_cubic_scalar (B:=b^2) (by positivity) h2 h3
  · have hA : |3*b^2*(v-q)|≤3*b^3 := by
      rw [abs_mul,abs_of_nonneg (show 0≤3*b^2 by positivity)]
      calc
        _ ≤ 3*b^2*b := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        _ = _ := by ring
    have hab := (abs_sub_pair (3*b^2*(v-q)+w) (powerMoment Y 3)).trans
      (add_le_add (abs_add_le (3*b^2*(v-q)) w) le_rfl)
    have hC : |3*b^2*(v-q)+w-powerMoment Y 3| ≤ (3*b^3+K^3)+b^4 :=
      hab.trans (add_le_add (add_le_add hA hw) hfar)
    have h14 : b≤b^4 := by simpa using pow_le_pow_right₀ (show 1≤b by omega) (show 1≤4 by decide)
    have hp := mul_nonneg (show 0≤b-4 by omega) (show 0≤b^3 by positivity)
    have hp' : 0 < b^3 := by positivity
    nlinarith only [hC,hK34,hscale,h14,hp,hp']
  · intro hQ
    have hQ' : powerMoment Y 2≤K^2 := hQ.le.trans ((le_abs_self v).trans hv)
    have hy := fun y (hm : y∈Y) => rigid_root_abs_of_second (show 0≤K by omega) hQ' hm
    have hC : |powerMoment Y 3|≤K^4 := calc
      _ ≤ (Y.card:ℤ)*K^3 := rigid_moment_abs_le hy 3
      _ ≤ K*K^3 := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
    have hA := (abs_sub_pair w (powerMoment Y 3)).trans (add_le_add hw hC)
    have hbb : b≤b^2 := by simpa using pow_le_pow_right₀ (show 1≤b by omega) (show 1≤2 by decide)
    omega

/-- Positive particle: the cubic test dominates B² times its coordinate. -/
theorem rigid_particle_cost {B x : ℤ} (hB : 0≤B) (hx : 0≤x) :
    B^2*x ≤ x*(x+B)^2 := by
  have h := mul_nonneg hx (show 0≤x*(x+2*B) by positivity)
  nlinarith only [h]

/-- Near hole h in [−B/2,0]: four times its nonnegative budget dominates
B² times its absolute displacement, including the hole at zero. -/
theorem rigid_near_hole_cost {B h : ℤ} (hB : 0≤B) (hh : h≤0) (hnear : 0≤2*h+B) :
    B^2*(-h) ≤ 4*((-h)*(h+B)^2) := by
  have hp := mul_nonneg (mul_nonneg (show 0≤-h by omega) hnear)
    (show 0≤2*h+3*B by omega)
  nlinarith only [hp]

/-- Each far hole is y−B. Its coordinate y may have either sign, but its
individual budget bounds its displacement by Kb when B=b². -/
theorem rigid_far_root_bound {b K y W : ℤ} (hb : 0 < b) (hK : 0≤K)
    (hfar : 2*y≤b^2) (hcost : (b^2-y)*y^2≤W) (hW : 2*W≤K^2*b^4) : |y|≤K*b := by
  have hp := mul_nonneg (show 0≤b^2-2*y by omega) (sq_nonneg y)
  have h : b^2*y^2 ≤ b^2*(K*b)^2 := by nlinarith only [hp,hcost,hW]
  exact abs_le_of_sq_le_sq ((mul_le_mul_iff_right₀ (sq_pos_of_pos hb)).mp h) (by positivity)

end DistinctPower

#print axioms DistinctPower.rigid_first_three
#print axioms DistinctPower.rigid_far_count
#print axioms DistinctPower.rigid_far_root_bound
