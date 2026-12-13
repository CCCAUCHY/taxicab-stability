import DistinctPower.ClusterBudget
import DistinctPower.Maya

/-! Geometric rigidity of a genuine neutral particle/hole diagram at the
first three signed moments. Even a near hole at zero is ruled out. -/
namespace DistinctPower

def nearHoles (B : ℤ) (H : Finset ℤ) : Finset ℤ := H.filter (fun h => 0≤2*h+B)
def farHoles (B : ℤ) (H : Finset ℤ) : Finset ℤ := H.filter (fun h => ¬ 0≤2*h+B)
def farCenters (B : ℤ) (H : Finset ℤ) : Finset ℤ := translate B (farHoles B H)

private theorem far_shift_back (B : ℤ) (H : Finset ℤ) :
    translate (-B) (farCenters B H) = farHoles B H := translate_neg_translate _ _

private theorem splitHoles (B : ℤ) (H : Finset ℤ) (i : ℕ) :
    powerMoment (nearHoles B H) i + powerMoment (translate (-B) (farCenters B H)) i = powerMoment H i := by
  rw [far_shift_back]
  exact Finset.sum_filter_add_sum_filter_not H (fun h => 0≤2*h+B) (fun h => h^i)

private theorem signed_cut (B : ℤ) (P H : Finset ℤ) (i : ℕ) :
    signedMoment P H i = signedMoment P (nearHoles B H) i - powerMoment (translate (-B) (farCenters B H)) i := by
  unfold signedMoment
  rw [←splitHoles B H i]; ring

private theorem expansion (B : ℤ) (Y : Finset ℤ) :
    (powerMoment (translate (-B) Y) 1 = powerMoment Y 1-B*(Y.card:ℤ)) ∧
    (powerMoment (translate (-B) Y) 2 = powerMoment Y 2-2*B*powerMoment Y 1+B^2*(Y.card:ℤ)) ∧
    (powerMoment (translate (-B) Y) 3 = powerMoment Y 3-3*B*powerMoment Y 2+
      3*B^2*powerMoment Y 1-B^3*(Y.card:ℤ)) := by
  constructor
  · norm_num [powerMoment_translate,Finset.sum_range_succ] <;> ring
  constructor <;> norm_num [powerMoment_translate,Finset.sum_range_succ] <;> ring

private theorem budget_expand (B : ℤ) (P N Y : Finset ℤ) :
    clusterBudget B P N Y = signedMoment P N 3 + 2*B*signedMoment P N 2+
      B^2*signedMoment P N 1+B*powerMoment Y 2-powerMoment Y 3 := by
  have poly (X : Finset ℤ) : (∑ x∈X, x*(x+B)^2) =
      powerMoment X 3+2*B*powerMoment X 2+B^2*powerMoment X 1 := by
    simp only [powerMoment,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have polyN : (∑ h∈N, (-h)*(h+B)^2) = -(∑ h∈N, h*(h+B)^2) := by simp
  have polyY : (∑ y∈Y, (B-y)*y^2) = B*powerMoment Y 2-powerMoment Y 3 := by
    simp only [powerMoment,Finset.mul_sum,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [clusterBudget,polyN,poly P,poly N,polyY]
  unfold signedMoment; ring

/-- An arbitrary charged low diagram, not assumed to come from a root set,
has no holes if its first moment is within J of the sea at charge J. -/
theorem near_empty_of_small_excess (D : MayaDiagram) (J : ℕ) (hJ : D.charge=(J:ℤ))
    (hsmall : D.moment 1 ≤ powerMoment (sea J) 1+(J:ℤ)) : D.H=∅ := by
  let E : Maya := (mayaChargeEquiv J).symm ⟨D,hJ⟩
  have he : E.val.shift J=D := MayaDiagram.shift_unshift _ _
  have hm := E.val.moment_one_shift J
  rw [he,E.property,mul_zero,add_zero] at hm
  have hmass : E.mass≤(J:ℤ) := by change E.val.moment 1≤_; omega
  simpa only [he] using E.no_holes_at J hmass

/-- Genuine three-moment rigidity: the arbitrary diagram is made up of all
its positive particles and exactly one translated far set, with no other
holes. Both sets have the old first and second powers, and equal third powers.
The cardinal (degree zero) is included in each `AgreeBelow 3` conclusion. -/
theorem cluster_geometry (D : Maya) (R : Finset ℤ) {K b : ℤ}
    (hR : ∀ x∈R, 0 < x) (hK : 1≤K) (hb : 4*K^4≤b)
    (hsize : 4*powerMoment R 1+12*powerMoment R 2≤K)
    (hsmall : powerMoment R 1 ≤ powerMoment (sea R.card) 1+(R.card:ℤ))
    (target : ∀ i : ℕ, i≤3 → D.val.moment i=liftMoment (b^2) R i) :
    ∃ Y : Finset ℤ, D.val.H=translate (-(b^2)) Y ∧
      AgreeBelow 3 D.val.P R ∧ AgreeBelow 3 Y R ∧ powerMoment D.val.P 3=powerMoment Y 3 := by
  let B : ℤ := b^2
  let X := D.val.P
  let H := D.val.H
  let N := nearHoles B H
  let Y := farCenters B H
  let u := signedMoment X N 1
  let v := signedMoment X N 2
  let w := signedMoment X N 3
  let s := powerMoment R 1
  let q := powerMoment R 2
  have hs0 : 0≤s := Finset.sum_nonneg (fun x hx => pow_nonneg (hR x hx).le 1)
  have hq0 : 0≤q := Finset.sum_nonneg (fun x _ => sq_nonneg x)
  have K2 : K^2≤K^4 := pow_le_pow_right₀ hK (by decide)
  have K1 : K≤K^4 := by simpa using pow_le_pow_right₀ hK (show 1≤4 by decide)
  have hbpos : 0 < b := by omega
  have hX : ∀ x∈X, 0 < x := D.val.positive
  have hN : ∀ h∈N, h≤0 ∧ 0≤2*h+b^2 := by
    intro h hh
    have Hh := Finset.mem_filter.mp hh
    exact ⟨D.val.nonpos h Hh.1,Hh.2⟩
  have hY : ∀ y∈Y, 2*y≤b^2 := by
    intro y hy
    have hh : y-B ∈ farHoles B H := mem_translate.mp hy
    have hw := (Finset.mem_filter.mp hh).2
    change 2*y≤B; omega
  have hsplit := splitHoles B H 0
  simp only [powerMoment_zero,card_translate] at hsplit
  change (N.card:ℤ)+(Y.card:ℤ)=(H.card:ℤ) at hsplit
  have hcharge : (X.card:ℤ)-(H.card:ℤ)=0 := D.val.charge_eq.symm.trans D.property
  have hcnt : Y.card≤X.card := by omega
  have hr := expansion B R
  have hy := expansion B Y
  have cmp (i : ℕ) (hi : i≤3) : signedMoment X N i-powerMoment (translate (-B) Y) i =
      powerMoment R i-powerMoment (translate (-B) R) i :=
    (signed_cut B X H i).symm.trans (target i hi)
  have h1 := cmp 1 (by decide)
  have h2 := cmp 2 (by decide)
  have h3 := cmp 3 (by decide)
  rw [hr.1,hy.1] at h1
  rw [hr.2.1,hy.2.1] at h2
  rw [hr.2.2,hy.2.2] at h3
  change u-(powerMoment Y 1-B*(Y.card:ℤ))=s-(s-B*(R.card:ℤ)) at h1
  change v-(powerMoment Y 2-2*B*powerMoment Y 1+B^2*(Y.card:ℤ))=
    q-(q-2*B*s+B^2*(R.card:ℤ)) at h2
  change w-(powerMoment Y 3-3*B*powerMoment Y 2+3*B^2*powerMoment Y 1-B^3*(Y.card:ℤ))=
    powerMoment R 3-(powerMoment R 3-3*B*q+3*B^2*s-B^3*(R.card:ℤ)) at h3
  have eq1 : (R.card:ℤ)*B=(Y.card:ℤ)*B+u-powerMoment Y 1 := by nlinarith only [h1]
  have hcost : clusterBudget B X N Y=B^2*s+3*B*q := by
    rw [budget_expand]
    change w+2*B*v+B^2*u+B*powerMoment Y 2-powerMoment Y 3=_
    linear_combination h3 + 2*B*h2 + B^2*h1
  have hKnum : 4*s+12*q≤K := hsize
  have hB1 : 1≤B := by
    have ht : 0 < B := sq_pos_of_pos hbpos
    omega
  have hBS : B≤B^2 := by simpa using pow_le_pow_right₀ hB1 (show 1≤2 by decide)
  have hBudget : 4*clusterBudget (b^2) X N Y≤K*b^4 := by
    change 4*clusterBudget B X N Y≤K*(b^4)
    rw [hcost,show b^4=B^2 by dsimp [B]; ring]
    have HH := mul_le_mul_of_nonneg_right hKnum (sq_nonneg B)
    have HH' := mul_le_mul_of_nonneg_right hBS hq0
    nlinarith only [HH,HH']
  obtain ⟨hU,hYcard,hYcoord⟩ := bound_three_clusters hbpos hK hX hN hY hcnt hBudget
  have hU' : u≤K := (le_abs_self _).trans hU
  obtain ⟨hcard,hm1⟩ := rigid_far_count (J:=(R.card:ℤ)) hK (by omega) hU hYcard hYcoord eq1
  change powerMoment Y 1=u at hm1
  have hv : |v|≤K^2 := low_signed_moment_bound hX (fun h hh => (hN h hh).1) (by omega) hU' 1
  have hw : |w|≤K^3 := low_signed_moment_bound hX (fun h hh => (hN h hh).1) (by omega) hU' 2
  rw [hm1,hcard] at h2 h3
  have q2 : powerMoment Y 2=v+2*b^2*(u-s) := by change _=v+2*B*(u-s); nlinarith only [h2]
  have q3 : 3*(b^2)^2*(u-s)=3*b^2*(powerMoment Y 2-q)+w-powerMoment Y 3 := by
    change 3*B^2*(u-s)=3*B*(powerMoment Y 2-q)+w-powerMoment Y 3
    nlinarith only [h3]
  obtain ⟨hus,hyv,hvq,hye⟩ := rigid_first_three hK hb hYcard hYcoord
    (show |q|≤K by rw [abs_of_nonneg hq0]; omega) hv hw q2 q3
  let L : MayaDiagram := ⟨X,N,hX,fun h hh => (hN h hh).1⟩
  have hL : L.charge=(R.card:ℤ) := by
    rw [MayaDiagram.charge_eq]; change (X.card:ℤ)-(N.card:ℤ)=_; omega
  have hnear : N=∅ := near_empty_of_small_excess L R.card hL
    (show u≤powerMoment (sea R.card) 1+(R.card:ℤ) from hus.le.trans hsmall)
  have hHole : H=translate (-B) Y := by
    rw [show translate (-B) Y=farHoles B H from far_shift_back B H]
    apply Finset.Subset.antisymm _ (Finset.filter_subset _ _)
    intro h hh
    apply Finset.mem_filter.mpr
    refine ⟨hh,fun hz => ?_⟩
    have hin : h∈N := Finset.mem_filter.mpr ⟨hh,hz⟩
    rw [hnear] at hin
    exact Finset.notMem_empty _ hin
  have hXcard : (X.card:ℤ)=(R.card:ℤ) := by rw [hnear] at hsplit; simp at hsplit; omega
  have hlow (i : ℕ) : signedMoment X N i=powerMoment X i := by simp [hnear,signedMoment,powerMoment]
  have htX1 : powerMoment X 1=s := (hlow 1).symm.trans hus
  have htX2 : powerMoment X 2=q := (hlow 2).symm.trans hvq
  refine ⟨Y,hHole,?_,?_,(hlow 3).symm.trans hye.symm⟩
  · intro i hi
    interval_cases i
    · simpa only [powerMoment_zero] using hXcard
    · exact htX1
    · exact htX2
  · intro i hi
    interval_cases i
    · simpa only [powerMoment_zero] using hcard
    · exact hm1.trans hus
    · exact hyv.trans hvq

end DistinctPower
#print axioms DistinctPower.cluster_geometry
