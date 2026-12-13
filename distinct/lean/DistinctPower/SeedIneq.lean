import DistinctPower.Maya
import Mathlib

/-! An independent direct derivation of the sharp maximum used to grow a
two-moment Maya cell. No order or shape-library lemma is assumed here. -/
namespace DistinctPower

private theorem square_mod_two (x : ℤ) : x^2 % 2 = x % 2 := by
  rw [pow_two,Int.mul_emod]
  rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> rw [h] <;> decide

private theorem power_mod_two (R : Finset ℤ) : powerMoment R 2 % 2=powerMoment R 1 % 2 := by
  classical
  induction R using Finset.induction_on with
  | empty => simp [powerMoment]
  | @insert x R hx ih =>
    change (∑ y ∈ R, y^2)%2=(∑ y ∈ R, y^1)%2 at ih
    unfold powerMoment
    simp only [Finset.sum_insert hx]
    calc
      _ = (x^2%2+(∑ y ∈ R, y^2)%2)%2 := Int.add_emod _ _ _
      _ = (x^1%2+(∑ y ∈ R, y^1)%2)%2 := by rw [square_mod_two,ih,pow_one]
      _ = _ := (Int.add_emod _ _ _).symm

theorem seed_parameters (D : Maya) {r c : ℤ} (hr : D.mass=r)
    (hc : D.val.moment 2=c) (hr3 : 3 ≤ r) (hn : c ≤ r) :
    ∃ a : ℤ, 2*a=r^2+2*r-c ∧ 2*r ≤ a ∧ r+2<a ∧ r^3 ≤ a*(a-1) := by
  have hp := power_mod_two D.val.P
  have hh := power_mod_two D.val.H
  change powerMoment D.val.P 2-powerMoment D.val.H 2 = c at hc
  change powerMoment D.val.P 1-powerMoment D.val.H 1 = r at hr
  have hs := square_mod_two r
  let a := (r^2+2*r-c)/2
  have he : 2*a=r^2+2*r-c := by dsimp [a]; omega
  have hprod := mul_nonneg (show 0 ≤ r-3 by omega) (show 0 ≤ r by omega)
  have h2r : 2*r ≤ a := by nlinarith only [hn,he,hprod]
  have hsqa : r^2 ≤ 2*(a-1) := by nlinarith only [hn,he,hr3]
  have hmul := mul_le_mul h2r hsqa (sq_nonneg r) (show 0 ≤ a by omega)
  refine ⟨a,he,h2r,by omega,?_⟩
  nlinarith only [hmul]

/-- All kinematic exclusions in the head classifier. A small head is
controlled by W₂ ≤ x times total mass, rather than by a diagram deformation. -/
theorem seed_head_split {a r c x s v d : ℤ} (hr3 : 3 ≤ r) (hn : c ≤ r)
    (ha : r+2<a) (he : 2*a=r^2+2*r-c) (hd : d=a^2+c-2*r)
    (hx : 0 < x) (hsize : x+s=a+r) (hcost : x^2+v-2*s=d)
    (hlo : 2*s-s^2 ≤ v) (hhi : v ≤ s^2) (hwidth : d ≤ x*(a+r)) :
    (x=a ∧ s=r ∧ v=c) ∨ (x=a-1 ∧ s=r+1 ∧ v=(r+1)^2) := by
  have hd' : d=a^2-2*a+r^2 := by linarith
  have hpos : 0<a+r := by omega
  have hsmall : r < x := by
    by_contra! h
    have hw := mul_le_mul_of_nonneg_right h hpos.le
    have hp := mul_pos (show 0<a by omega) (show 0<a-r-2 by omega)
    nlinarith only [hwidth,hw,hp,hd']
  have hxle : x ≤ a := by
    by_contra! h
    have hh := mul_nonneg (show 0 ≤ x-(a+1) by omega) hpos.le
    have hs : s=a+r-x := by omega
    rw [hs] at hlo hcost
    nlinarith only [hlo,hcost,hh,hd,he,hr3,hn]
  by_cases H : x=a
  · subst x
    have hs : s=r := by omega
    subst s
    exact Or.inl ⟨rfl,rfl,by linarith⟩
  · have hEq : x=a-1 := by
      by_contra h
      have hprod := mul_pos (show 0<a-1-x by omega) (show 0<x-r by omega)
      have hs : s=a+r-x := by omega
      rw [hs] at hhi hcost
      nlinarith only [hhi,hcost,hprod,hd']
    have hs : s=r+1 := by omega
    subst s
    rw [hEq] at hcost
    exact Or.inr ⟨hEq,rfl,by nlinarith only [hcost,hd']⟩

theorem seed_cubic_gap {a r c e : ℤ} (hr : 3 ≤ r) (hc : c ≤ r)
    (hbig : r^3 ≤ a*(a-1)) (he : -(r^3) ≤ e) :
    (a-1)^3+r^3+1 < a^3+e-3*c+3*r := by
  have hp : 0<r^3 := pow_pos (by omega) _
  nlinarith only [hbig,he,hc,hp]

end DistinctPower
