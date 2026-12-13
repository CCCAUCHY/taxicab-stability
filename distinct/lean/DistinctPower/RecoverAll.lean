import DistinctPower.RigidBounds

/-! Integral higher-moment recovery, after the geometric classification has
removed all near holes. The two remaining sets X,Y are never assumed equal.
Index 0 is cardinality; the first three ordinary moments are the base case. -/
namespace DistinctPower

/-- The actual signed moments when the two clusters need not have identical shapes. -/
def mixedMoment (B : ℤ) (X Y : Finset ℤ) (n : ℕ) : ℤ :=
  signedMoment X (translate (-B) Y) n

/-- After degree n, both sets are aligned with the target in degrees < n.
The top moment agrees *between the two*, not necessarily with the target. -/
structure RecoveredThrough (n : ℕ) (X Y R : Finset ℤ) : Prop where
  left_low  : AgreeBelow n X R
  right_low : AgreeBelow n Y R
  top       : powerMoment X n = powerMoment Y n

/-- Propagate the asymmetric invariant by one degree using only an actual
signed target equality and a strict integer error bound. -/
theorem RecoveredThrough.step {i : ℕ} {X Y R : Finset ℤ} {B : ℤ}
    (h : RecoveredThrough i X Y R) (hB : 0 < B)
    (ht : mixedMoment B X Y (i+1) = liftMoment B R (i+1))
    (he : |powerMoment X (i+1) - powerMoment Y (i+1)| < ((i:ℤ)+1)*B) :
    RecoveredThrough (i+1) X Y R := by
  obtain ⟨hnew,hold⟩ := recover_mixed_succ h.right_low hB ht he
  constructor
  · intro j hj
    by_cases heq : j = i
    · subst j; exact h.top.trans hold
    · exact h.left_low j (by omega)
  · intro j hj
    by_cases heq : j = i
    · subst j; exact hold
    · exact h.right_low j (by omega)
  · exact hnew

/-- Start at any already recovered degree s. Only mixed targets above s and
at most d, and only error bounds for those same degrees, are required. -/
theorem recover_mixed_all {s d : ℕ} {X Y R : Finset ℤ} {B : ℤ}
    (hsd : s ≤ d) (hB : 0 < B) (hbase : RecoveredThrough s X Y R)
    (ht : ∀ n, s < n → n ≤ d → mixedMoment B X Y n = liftMoment B R n)
    (he : ∀ i, s ≤ i → i < d →
      |powerMoment X (i+1) - powerMoment Y (i+1)| < ((i:ℤ)+1)*B) :
    RecoveredThrough d X Y R := by
  have loop : ∀ e : ℕ, s+e ≤ d → RecoveredThrough (s+e) X Y R := by
    intro e
    induction e with
    | zero => intro _; simpa using hbase
    | succ e ih =>
      intro h
      exact (ih (by omega)).step hB (ht (s+e+1) (by omega) (by omega))
        (he (s+e) (by omega) (by omega))
  have hk : s+(d-s) = d := by omega
  simpa only [hk] using loop (d-s) (by omega)

/-- The geometric base can supply ordinary cardinalities and moments directly.
No equality to R at degree 3 is assumed. -/
theorem recoveredThrough_three {X Y R : Finset ℤ}
    (hX0 : X.card = R.card) (hY0 : Y.card = R.card)
    (hX1 : powerMoment X 1 = powerMoment R 1) (hY1 : powerMoment Y 1 = powerMoment R 1)
    (hX2 : powerMoment X 2 = powerMoment R 2) (hY2 : powerMoment Y 2 = powerMoment R 2)
    (hXY3 : powerMoment X 3 = powerMoment Y 3) : RecoveredThrough 3 X Y R := by
  constructor
  · intro i hi
    interval_cases i
    · simp [hX0]
    · exact hX1
    · exact hX2
  · intro i hi
    interval_cases i
    · simp [hY0]
    · exact hY1
    · exact hY2
  · exact hXY3

/-- A single finite, degree-independent bound valid for every n ≤ d. -/
theorem moment_pair_error_le {X Y : Finset ℤ} {K : ℤ} {n d : ℕ}
    (hn : n ≤ d) (hK : 1 ≤ K) (hXc : (X.card:ℤ) ≤ K) (hYc : (Y.card:ℤ) ≤ K)
    (hX : ∀ x ∈ X, |x| ≤ K) (hY : ∀ y ∈ Y, |y| ≤ K) :
    |powerMoment X n - powerMoment Y n| ≤ 2*K^(d+1) := by
  have bound (T : Finset ℤ) (hc : (T.card:ℤ) ≤ K) (hr : ∀ x ∈ T, |x| ≤ K) :
      |powerMoment T n| ≤ K^(d+1) := calc
    _ ≤ (T.card:ℤ)*K^n := rigid_moment_abs_le hr n
    _ ≤ K*K^n := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = K^(n+1) := by ring
    _ ≤ K^(d+1) := pow_le_pow_right₀ hK (by omega)
  have htri : |powerMoment X n - powerMoment Y n| ≤
      |powerMoment X n| + |powerMoment Y n| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (powerMoment X n) (-powerMoment Y n)
  have hx := bound X hXc hX
  have hy := bound Y hYc hY
  omega

/-- The integer choice made in signed cluster induction suffices. It has no
dependency on unknown higher moments, nor on the geometry of the competitors. -/
theorem high_moment_scale {K b : ℤ} {d : ℕ}
    (hK : 1 ≤ K) (hb : 4*K^(d+2) ≤ b) : 2*K^(d+1) < b^2 := by
  have h1 : 1 ≤ K^(d+1) := by
    simpa using pow_le_pow_right₀ hK (show 0 ≤ d+1 by omega)
  have h2 : K^(d+1) ≤ K^(d+2) := pow_le_pow_right₀ hK (by omega)
  have h3 : 1 ≤ b := by omega
  have h4 : b ≤ b^2 := by simpa using pow_le_pow_right₀ h3 (show 1 ≤ 2 by decide)
  omega

/-- Complete recovery with explicit cardinality, coordinate, and scale caps.
The low-order geometric argument need only pass its degree-3 invariant. -/
theorem recover_mixed_bounded {d : ℕ} {K B : ℤ} {X Y R : Finset ℤ}
    (hd : 3 ≤ d) (hK : 1 ≤ K) (hB : 0 < B) (hscale : 2*K^(d+1) < B)
    (hXc : (X.card:ℤ) ≤ K) (hYc : (Y.card:ℤ) ≤ K)
    (hX : ∀ x ∈ X, |x| ≤ K) (hY : ∀ y ∈ Y, |y| ≤ K)
    (hbase : RecoveredThrough 3 X Y R)
    (ht : ∀ n, 3 < n → n ≤ d → mixedMoment B X Y n = liftMoment B R n) :
    RecoveredThrough d X Y R := by
  apply recover_mixed_all hd hB hbase ht
  intro i hi hid
  have hlt := (moment_pair_error_le (n:=i+1) (d:=d) (by omega) hK hXc hYc hX hY).trans_lt hscale
  have hn : (1:ℤ) ≤ (i:ℤ)+1 := by omega
  exact hlt.trans_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hn hB.le)

/-- Direct geometric adapter: only cardinality caps and a common *second*
moment bound are needed. Higher-root caps are proved, not hypothesized. -/
theorem recover_mixed_bounded_square {d : ℕ} {K b : ℤ} {X Y R : Finset ℤ}
    (hd : 3 ≤ d) (hK : 1 ≤ K) (hb : 4*K^(d+2) ≤ b)
    (hXc : (X.card:ℤ) ≤ K) (hYc : (Y.card:ℤ) ≤ K)
    (hR2 : powerMoment R 2 ≤ K^2) (hbase : RecoveredThrough 3 X Y R)
    (ht : ∀ n, 3 < n → n ≤ d → mixedMoment (b^2) X Y n = liftMoment (b^2) R n) :
    RecoveredThrough d X Y R := by
  have hs := high_moment_scale hK hb
  have hK0 : 0 ≤ K := by omega
  have hB : 0 < b^2 := (show 0 ≤ 2*K^(d+1) by positivity).trans_lt hs
  have hx : powerMoment X 2 ≤ K^2 := (hbase.left_low 2 (by decide)).le.trans hR2
  have hy : powerMoment Y 2 ≤ K^2 := (hbase.right_low 2 (by decide)).le.trans hR2
  exact recover_mixed_bounded hd hK hB hs hXc hYc
    (fun _ hx' => rigid_root_abs_of_second hK0 hx hx')
    (fun _ hy' => rigid_root_abs_of_second hK0 hy hy') hbase ht

/-- Final uniqueness step is valid on the *full integer* old fiber, not just
a favored subfamily of positive candidates. The next-moment injectivity is a
distinct hypothesis; recovery itself yields the three fields without it. -/
theorem RecoveredThrough.eq_of_injOn {d : ℕ} {X Y R : Finset ℤ}
    (h : RecoveredThrough d X Y R)
    (hinj : Set.InjOn (fun T : Finset ℤ => powerMoment T d)
      {T : Finset ℤ | AgreeBelow d T R}) : X = Y :=
  hinj h.left_low h.right_low h.top

end DistinctPower

#print axioms DistinctPower.recover_mixed_all
#print axioms DistinctPower.recover_mixed_bounded_square
#print axioms DistinctPower.RecoveredThrough.eq_of_injOn
