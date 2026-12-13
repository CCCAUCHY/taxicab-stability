import DistinctPower.Moments
import Mathlib

/-! A finite leading gap dominates all lower powers. The explicit threshold
is the sum of absolute coefficient differences; no analytic limit theorem. -/
namespace DistinctPower

def profileEnergy {k : ℕ} (v : Fin k → ℤ) (x : ℤ) : ℤ :=
  ∑ i : Fin k, (k.choose (i.val+1):ℤ)*v i*x^(k-1-i.val)

private theorem polyGap {k : ℕ} (a : Fin k → ℤ) (p : Fin k)
    (hz : ∀ i, i<p → a i=0) (hp : 0 < a p)
    (X : ℤ) (hX : (∑ i : Fin k, |a i|) < X) :
    0 < ∑ i : Fin k, a i * X^(k-1-i.val) := by
  have hnn : (0:ℤ) ≤ ∑ i : Fin k, |a i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hx : 1≤X := by omega
  let d := k-1-p.val
  have hpow : 0 < X^d := pow_pos (by omega) _
  have per (i : Fin k) (hi : i ∈ Finset.univ.erase p) :
      -|a i| * X^d ≤ a i * X^(k-1-i.val) * X := by
    have hne := (Finset.mem_erase.mp hi).1
    rcases lt_or_gt_of_ne hne with he|he
    · rw [hz i he]; simp
    · have hdeg : k-1-i.val+1 ≤ d := by
        dsimp [d]
        have hlt : p.val < i.val := he
        have hi' := i.isLt
        omega
      have hle := pow_le_pow_right₀ hx hdeg
      have h1 : -|a i| * X^d ≤ -|a i| *X^(k-1-i.val+1) :=
        mul_le_mul_of_nonpos_left hle (by simp)
      have h2 : -|a i| *X^(k-1-i.val+1) ≤ a i*X^(k-1-i.val+1) :=
        mul_le_mul_of_nonneg_right (neg_abs_le _) (pow_nonneg (by omega) _)
      simpa only [pow_succ,mul_assoc] using h1.trans h2
  have hit := Finset.sum_le_sum per
  have hs : (∑ i ∈ Finset.univ.erase p, |a i|) < X := by
    have hr : (∑ i ∈ Finset.univ.erase p, |a i|) + |a p| = ∑ i : Fin k, |a i| :=
      Finset.sum_erase_add Finset.univ (fun i => |a i|) (Finset.mem_univ p)
    have hp0 := abs_nonneg (a p)
    omega
  have hlead : X^d * X ≤ a p * X^d * X := by
    have h := mul_le_mul_of_nonneg_right (show (1:ℤ)≤a p by omega)
      (show 0≤X^d*X by positivity)
    simpa only [one_mul,mul_assoc] using h
  have hpos := mul_pos (show 0<X-(∑ i ∈ Finset.univ.erase p, |a i|) by omega) hpow
  have hsum := Finset.sum_erase_add Finset.univ (fun i : Fin k => a i*X^(k-1-i.val))
    (Finset.mem_univ p)
  rw [←Finset.sum_mul,←Finset.sum_mul,Finset.sum_neg_distrib] at hit
  change (-∑ i ∈ Finset.univ.erase p, |a i|)*X^d ≤
    (∑ i ∈ Finset.univ.erase p, a i*X^(k-1-i.val))*X at hit
  change _ + a p*X^d = _ at hsum
  by_contra! hbad
  have hb := mul_nonpos_of_nonpos_of_nonneg hbad (by omega : 0≤X)
  nlinarith only [hit,hlead,hpos,hb,congrArg (· * X) hsum]

/-- For each pair, lexical order of intrinsic moments is the eventual strict
order of the actual excess, with no assertion about small rows. -/
theorem eventual_profileEnergy_lt {k : ℕ} {v w : Fin k → ℤ}
    (h : ∃ p : Fin k, (∀ i, i<p → v i=w i) ∧ v p<w p) :
    ∃ N : ℕ, ∀ j : ℕ, N≤j → profileEnergy v j < profileEnergy w j := by
  obtain ⟨p,hpre,hp⟩ := h
  let a : Fin k → ℤ := fun i => (k.choose (i.val+1):ℤ)*(w i-v i)
  let C := ∑ i : Fin k, |a i|
  refine ⟨C.toNat+1,fun j hj => ?_⟩
  have hC : 0≤C := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hj' : C<(j:ℤ) := by omega
  have hp' : 0<a p := mul_pos (by exact_mod_cast (Nat.choose_pos (show p.val+1≤k by omega)))
    (by omega)
  have hg := polyGap a p (fun i hi => by simp [a,hpre i hi]) hp' j hj'
  have hh : (∑ i : Fin k, a i*(j:ℤ)^(k-1-i.val)) = profileEnergy w j - profileEnergy v j := by
    unfold profileEnergy
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [a]
    ring
  omega

end DistinctPower

#print axioms DistinctPower.eventual_profileEnergy_lt
