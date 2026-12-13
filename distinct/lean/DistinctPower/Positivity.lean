import DistinctPower.Moments
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Fin.Basic

/-! A positivity barrier for *arbitrary* sets of distinct integers with the
first two moments of a positive staircase plus a fixed partition.  A root at
zero or below has the exact price 2J-r² in the second-moment correction. -/
namespace DistinctPower
open scoped BigOperators

def staircasePower (J p : ℕ) : ℤ := ∑ i ∈ Finset.range J, ((i:ℤ)+1)^p

/-- Entries 0,2,…,k,k+2,…,J+1; k+1 is the missing interior entry. -/
private def fence (k i : ℕ) : ℤ :=
  if i=0 then 0 else if i<k then (i:ℤ)+1 else (i:ℤ)+2

private theorem fence_monotone (k : ℕ) : Monotone (fence k) := by
  intro i s his
  unfold fence
  split_ifs <;> omega

private theorem sum_skip {k J : ℕ} (h : k ≤ J) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range J, f (if i<k then i else i+1)) =
      (∑ i ∈ Finset.range J, f i) + f J-f k := by
  induction J,h using Nat.le_induction with
  | base =>
    rw [add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (Finset.mem_range.mp hi)]
  | succ j hj ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,if_neg (by omega : ¬ j<k)]
    ring

private theorem fence_general_sum {k J : ℕ} (hk : 0<k) (hJ : k ≤ J) (f : ℤ → ℤ) :
    (∑ i ∈ Finset.range J, f (fence k i)) =
      (∑ i ∈ Finset.range J, f ((i:ℤ)+1)) + f ((J:ℤ)+1)-f ((k:ℤ)+1)+f 0-f 1 := by
  have hp (i : ℕ) : f (fence k i) =
      (fun n : ℕ => f ((n:ℤ)+1)) (if i<k then i else i+1) +
      (if i=0 then f 0-f 1 else 0) := by
    by_cases h0 : i=0
    · subst i
      simp [fence,hk]
    · by_cases hi : i<k
      · simp [fence,h0,hi]
      · simp [fence,h0,hi,add_assoc]
  simp_rw [hp]
  rw [Finset.sum_add_distrib,sum_skip hJ (fun n : ℕ => f ((n:ℤ)+1))]
  simp [Finset.mem_range,show 0<J by omega]
  ring

private theorem displacement_mono {J : ℕ} (x : Fin J → ℤ) (hx : StrictMono x) :
    Monotone (fun i : Fin J => x i-(i.val:ℤ)) := by
  cases J with
  | zero => intro a; exact Fin.elim0 a
  | succ J =>
    apply Fin.monotone_iff_le_succ.2
    intro i
    have hh := Fin.strictMono_iff_lt_succ.1 hx i
    change x i.castSucc-(i.val:ℤ) ≤ x i.succ-((i.val+1:ℕ):ℤ)
    omega

/-- With equal sum, comparing two increasing vectors whose coordinate
differences change sign only from minus to plus increases the second moment. -/
private theorem square_compare {J k : ℕ} (x : Fin J → ℤ) (hx : StrictMono x)
    (hz : ∀ i : Fin J, i.val=0 → x i ≤ 0)
    (hs : (∑ i, x i) = ∑ i : Fin J, fence k i.val) :
    (∑ i : Fin J, (fence k i.val)^2) ≤ ∑ i, (x i)^2 := by
  classical
  let w : Fin J → ℤ := fun i => fence k i.val
  have hw : Monotone w := fun i l hil => fence_monotone k (show i.val ≤ l.val from hil)
  change (∑ i, x i) = ∑ i, w i at hs
  change (∑ i, (w i)^2) ≤ ∑ i, (x i)^2
  by_cases hex : ∃ i, w i < x i
  · let A := Finset.univ.filter (fun i : Fin J => w i < x i)
    have hA : A.Nonempty := by
      obtain ⟨i,hi⟩ := hex
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    let p := A.min' hA
    have hp : w p < x p := (Finset.mem_filter.mp (A.min'_mem hA)).2
    have hp0 : p.val ≠ 0 := by
      intro h
      have h' := hz p h
      have hw0 : w p=0 := by simp [w,fence,h]
      omega
    have hple : (p.val:ℤ)+1 ≤ w p := by
      change _ ≤ fence k p.val
      unfold fence
      split_ifs <;> omega
    have beyond {i : Fin J} (hi : p ≤ i) : w i ≤ x i := by
      have hd : x p-(p.val:ℤ) ≤ x i-(i.val:ℤ) := displacement_mono x hx hi
      have hwi : w i ≤ (i.val:ℤ)+2 := by
        change fence k i.val ≤ _
        unfold fence
        split_ifs <;> omega
      omega
    let M : ℤ := x p + w p
    have nonneg (i : Fin J) : 0 ≤ (x i+w i-M)*(x i-w i) := by
      rcases lt_or_ge i p with hi|hi
      · have hwi : x i ≤ w i := by
          by_contra! hbad
          have hm : p ≤ i := A.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbad⟩)
          exact hi.not_ge hm
        exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (add_le_add (hx.monotone hi.le) (hw hi.le))) (sub_nonpos.mpr hwi)
      · exact mul_nonneg (sub_nonneg.mpr (add_le_add (hx.monotone hi) (hw hi)))
          (sub_nonneg.mpr (beyond hi))
    have hsum := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => nonneg i)
    have hident (i : Fin J) : (x i+w i-M)*(x i-w i) =
        (x i)^2-(w i)^2 - M*(x i-w i) := by ring
    simp only [hident, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, sub_self, mul_zero,
      sub_zero] at hsum
    exact sub_nonneg.mp hsum
  · push Not at hex
    have hall := (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun i _ => hex i)).mp hs
    exact Finset.sum_le_sum (fun i hi => by rw [hall i hi])

private theorem fin_fence_moment {J k : ℕ} (hk : 0<k) (hJ : k ≤ J) (p : ℕ) (hp : 0<p) :
    (∑ i : Fin J, (fence k i.val)^p) = staircasePower J p + ((J:ℤ)+1)^p -
      ((k:ℤ)+1)^p - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (fence k i)^p)]
  simpa only [staircasePower, zero_pow (Nat.ne_of_gt hp),one_pow,add_zero] using
    (fence_general_sum hk hJ (fun m : ℤ => m^p))

/-- Sharp two-moment positivity threshold for a sorted vector of arbitrary
distinct signed integers.  No lower bound on the entries is assumed. -/
theorem integer_roots_positive {J r : ℕ} {c : ℤ} (hJ : r+2 ≤ J)
    (hgap : (r:ℤ)^2+c < 2*(J:ℤ)) (x : Fin J → ℤ) (hx : StrictMono x)
    (hp1 : (∑ i, x i)=staircasePower J 1+(r:ℤ))
    (hp2 : (∑ i, (x i)^2)=staircasePower J 2+2*(J:ℤ)*(r:ℤ)+c) :
    ∀ i, 0<x i := by
  intro i
  by_contra! hbad
  let k := J-r-1
  have hk : 0<k := by dsimp [k]; omega
  have hkJ : k ≤ J := by dsimp [k]; omega
  have heq : (k:ℤ)+1=(J:ℤ)-(r:ℤ) := by dsimp [k]; omega
  have hz (a : Fin J) (ha : a.val=0) : x a ≤ 0 :=
    (hx.monotone (show a ≤ i by change a.val ≤ i.val; omega)).trans hbad
  have h1 := fin_fence_moment hk hkJ 1 (by decide)
  simp only [pow_one,heq] at h1
  have hsum : (∑ a, x a) = ∑ a : Fin J, fence k a.val := by linarith only [h1,hp1]
  have hcomp := square_compare x hx hz hsum
  have h2 := fin_fence_moment hk hkJ 2 (by decide)
  rw [heq] at h2
  rw [h2,hp2] at hcomp
  nlinarith only [hcomp,hgap]

/-- The actual integer set: no ordering is part of the statement, and the
first two moments alone exclude all nonpositive roots at this sharp cutoff. -/
theorem integer_root_set_positive {J r : ℕ} {c : ℤ} {R : Finset ℤ}
    (hcard : R.card=J) (hJ : r+2 ≤ J) (hgap : (r:ℤ)^2+c < 2*(J:ℤ))
    (hp1 : powerMoment R 1=staircasePower J 1+(r:ℤ))
    (hp2 : powerMoment R 2=staircasePower J 2+2*(J:ℤ)*(r:ℤ)+c) :
    ∀ a∈R, 0<a := by
  let x := R.orderEmbOfFin hcard
  have hpow (p : ℕ) : (∑ i : Fin J, (x i)^p)=powerMoment R p := by
    unfold powerMoment
    conv_rhs => rw [← R.map_orderEmbOfFin_univ hcard]
    rw [Finset.sum_map]
    rfl
  have he := integer_roots_positive hJ hgap x x.strictMono
    (by simpa only [pow_one] using (hpow 1).trans hp1) ((hpow 2).trans hp2)
  intro a ha
  obtain ⟨i,hi⟩ := (R.orderIsoOfFin hcard).surjective ⟨a,ha⟩
  have hai : x i=a := congrArg Subtype.val hi
  exact hai ▸ he i

/-- Useful uniform version of the sharp cutoff. -/
theorem integer_root_set_positive_of_sq_lt {J r : ℕ} {c : ℤ} {R : Finset ℤ}
    (hcard : R.card=J) (hJ : r+2 ≤ J) (hsq : r^2<J) (hc : c ≤ (r:ℤ)^2)
    (hp1 : powerMoment R 1=staircasePower J 1+(r:ℤ))
    (hp2 : powerMoment R 2=staircasePower J 2+2*(J:ℤ)*(r:ℤ)+c) :
    ∀ a∈R, 0<a := by
  have hs : (r:ℤ)^2<(J:ℤ) := by exact_mod_cast hsq
  exact integer_root_set_positive hcard hJ (by linarith only [hs,hc]) hp1 hp2

end DistinctPower

#print axioms DistinctPower.integer_root_set_positive
#print axioms DistinctPower.integer_root_set_positive_of_sq_lt
