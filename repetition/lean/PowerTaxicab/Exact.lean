import PowerTaxicab.Deficit

/-! A growing gap in the unrestricted coefficients suffices for exact thresholds.
Only the last corollary uses second differences. -/
namespace PowerTaxicab

def GrowingGap (k : ℕ) : Prop :=
  ∀ C : ℕ, ∃ e₀, ∀ e ≥ e₀, Q k e+C ≤ Q k (e+1)

def ConvexTail (k : ℕ) : Prop :=
  ∃ e₀, ∀ e ≥ e₀, 2*Q k (e+1) < Q k e + Q k (e+2)

theorem gap_of_convex {k : ℕ} (h : ConvexTail k) : GrowingGap k := by
  obtain ⟨n,hn⟩ := h
  have inc : ∀ e ≥ n, Q k e+e ≤ Q k (e+1)+(Q k n+n) := by
    intro e he
    induction e, he using Nat.le_induction with
    | base => omega
    | succ e he ih =>
      have := hn e he
      change Q k (e+1)+(e+1) ≤ Q k (e+2)+(Q k n+n)
      omega
  intro C
  refine ⟨C+Q k n+n,fun e he => ?_⟩
  have := inc e (by omega)
  omega

theorem beats_prefix {k : ℕ} (g : GrowingGap k) (C : ℕ) :
    ∃ N : ℕ, ∀ y ≥ N, ∀ x < y, Q k x+C ≤ Q k y := by
  obtain ⟨n,h⟩ := g (C+1)
  have rise (x y : ℕ) (lo : n ≤ x) (xy : x ≤ y) :
      Q k x+(y-x) ≤ Q k y := by
    induction y,xy using Nat.le_induction with
    | base => omega
    | succ y hy ih =>
      have := h y (by omega)
      omega
  let Z := (Finset.range n).sup (Q k)
  refine ⟨n+Z+C,fun y hy x xy => ?_⟩
  by_cases l : x < n
  · have hx : Q k x ≤ Z := Finset.le_sup (f:=Q k) (Finset.mem_range.mpr l)
    have := rise n y le_rfl (by omega)
    omega
  · have := h x (by omega)
    have := rise (x+1) y (by omega) (by omega)
    omega

def width (k h : ℕ) := a k*D k h + 2*a k + c k

theorem upper_at {k h M N : ℕ} (hk : 2 ≤ k) (hc : Cover k h)
    (gap : ∀ y ≥ N, ∀ x < y, Q k x+lossCap k (width k h) ≤ Q k y)
    (big : N+D k h + 1 ≤ B k M) : K k M ≤ B k M := by
  let t := B k M
  let X := a k*(t+1)
  let Y := X+a k
  have ha := a_ge hk
  have hb : N+D k h+1 ≤ t := big
  have tX : t ≤ X := by
    have := Nat.mul_le_mul_right (t+1) (show 1 ≤ a k by omega)
    rw [one_mul] at this
    unfold X
    omega
  have gt : M+1 < Q k X := B_next hk M
  have anchor : M+1 ≤ q k (t-D k h) Y := by
    have lt : X < Y := by unfold Y; omega
    have large := gap Y (by omega) X lt
    have room : Y ≤ a k*(t-D k h)+width k h := by
      unfold Y X width
      have rem : a k*(t-D k h)+a k*D k h=a k*t := by
        rw [←Nat.mul_add,Nat.sub_add_cancel (by omega)]
      rw [Nat.mul_succ]
      omega
    have loss := bounded_loss hk room
    omega
  have row : Saturates k M t := by
    intro e
    by_cases le : e < X
    · rw [stable_of_lt hk le]
    have low : M+1 ≤ q k t e := by
      by_cases eq : e=X
      · subst e
        have l : q k t X+1=Q k X := first_loss hk t
        omega
      by_cases far : Y+c k ≤ e
      · exact anchor.trans (lift_count hk hc far (by omega))
      have bp := gap e (by omega) X (by omega)
      have room : e ≤ a k*t + width k h := by
        unfold Y X at far
        unfold width
        rw [Nat.mul_succ] at far
        omega
      have loss := bounded_loss hk room
      omega
    have := q_le k t e
    omega
  exact Nat.sInf_le (s:={J : ℕ | 0 < J ∧ AllReady k M J})
    ⟨by omega,fun _ h => clipped_mono row h⟩

theorem lower_at {k h M N : ℕ} (hk : 2 ≤ k) (hc : Cover k h)
    (gap : ∀ y ≥ N, ∀ x < y, Q k x+2 ≤ Q k y) (big : N+2 ≤ B k M) :
    B k M ≤ H k M := by
  let j := B k M-1
  let e := a k*B k M
  let m := q k j e
  have ha := a_ge hk
  have idx : j+1=B k M := by unfold j; omega
  have low : B k M ≤ e := by
    have := Nat.mul_le_mul_right (B k M) (show 1 ≤ a k by omega)
    rwa [one_mul] at this
  have lost : m+1 = Q k e := by
    have z := first_loss hk j
    rw [idx] at z
    exact z
  have max : Q k e ≤ M+1 := B_spec hk M
  have first := gap e (by omega) 0 (by omega)
  have witness : First (q k j) m e := by
    refine ⟨rfl,?_⟩
    intro x hx
    have := gap e (by omega) x hx
    have := q_le k j x
    omega
  by_contra! small
  have claim := ((H_ready hk hc M).2 j (by omega) m (by omega) (by omega) e).mp witness
  have := claim.1
  omega

theorem exact_eventually {k h : ℕ} (hk : 2 ≤ k) (hc : Cover k h) (g : GrowingGap k) :
    ∃ M₀, ∀ M ≥ M₀, H k M = B k M ∧ K k M = B k M := by
  obtain ⟨n,p⟩ := beats_prefix g (lossCap k (width k h))
  obtain ⟨r,q⟩ := beats_prefix g 2
  obtain ⟨M₀,big⟩ := B_unbounded hk (n+D k h+r+2)
  refine ⟨M₀,?_⟩
  intro M hM
  have := big M hM
  have hi := upper_at (M:=M) hk hc p (by omega)
  have lo := lower_at (M:=M) hk hc q (by omega)
  have := H_le_K hk hc M
  omega

theorem exact_of_convex {k h : ℕ} (hk : 2 ≤ k) (hc : Cover k h) (g : ConvexTail k) :
    ∃ M₀, ∀ M ≥ M₀, H k M = B k M ∧ K k M = B k M :=
  exact_eventually hk hc (gap_of_convex g)

end PowerTaxicab
