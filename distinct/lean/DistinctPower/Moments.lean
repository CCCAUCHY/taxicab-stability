import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! Exact integer translation identities for sets of roots, not multisets.
This layer neither needs nor claims a classification of other diagrams
realizing a given moment vector. In particular it has no positivity,
separation-of-clusters, asymptotic, or empty-fiber hypotheses. -/
namespace DistinctPower

/-- P₀ is deliberately included, since every root contributes 1 at degree 0. -/
def powerMoment (R : Finset ℤ) (i : ℕ) : ℤ := ∑ x ∈ R, x^i

@[simp] theorem powerMoment_zero (R : Finset ℤ) : powerMoment R 0 = (R.card : ℤ) := by
  simp [powerMoment]

/-- Shift *all* finite integer roots by a; the operation does not introduce repetitions. -/
def translate (a : ℤ) (R : Finset ℤ) : Finset ℤ := R.image (fun x => x+a)

@[simp] theorem mem_translate {a x : ℤ} {R : Finset ℤ} :
    x ∈ translate a R ↔ x-a ∈ R := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
    rwa [show x-a=y by omega]
  · intro h
    exact Finset.mem_image.mpr ⟨x-a,h,by omega⟩

@[simp] theorem translate_zero (R : Finset ℤ) : translate 0 R = R := by
  ext x; simp

theorem translate_translate (a b : ℤ) (R : Finset ℤ) :
    translate b (translate a R) = translate (a+b) R := by
  ext x
  simp only [mem_translate]
  rw [show x-b-a = x-(a+b) by ring]

@[simp] theorem translate_neg_translate (a : ℤ) (R : Finset ℤ) :
    translate (-a) (translate a R) = R := by
  rw [translate_translate,add_neg_cancel,translate_zero]

@[simp] theorem card_translate (a : ℤ) (R : Finset ℤ) : (translate a R).card = R.card :=
  Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)

/-- Complete binomial expansion with the summation indexed by the old degree. -/
theorem powerMoment_translate (a : ℤ) (R : Finset ℤ) (n : ℕ) :
    powerMoment (translate a R) n =
    ∑ i ∈ Finset.range (n+1), powerMoment R i * a^(n-i) * (n.choose i : ℤ) := by
  calc
    _ = ∑ x ∈ R, (x+a)^n := by
      unfold powerMoment translate
      exact Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)
    _ = ∑ x ∈ R, ∑ i ∈ Finset.range (n+1), x^i*a^(n-i)*(n.choose i : ℤ) := by
      simp only [add_pow]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [powerMoment,Finset.sum_mul]

/-- The translation is unit triangular (coefficient of degree n is one). -/
theorem powerMoment_translate_top (a : ℤ) (R : Finset ℤ) (n : ℕ) :
    powerMoment (translate a R) n =
    (∑ i ∈ Finset.range n, powerMoment R i * a^(n-i) * (n.choose i : ℤ)) +
      powerMoment R n := by
  rw [powerMoment_translate,Finset.sum_range_succ]
  simp

/-- Agreement at *every* degree below d, including cardinality at degree zero. -/
def AgreeBelow (d : ℕ) (R S : Finset ℤ) : Prop :=
  ∀ i : ℕ, i < d → powerMoment R i = powerMoment S i

private theorem lower_sum_eq {d n : ℕ} {R S : Finset ℤ} (h : AgreeBelow d R S) (a : ℤ) :
    (∑ i ∈ Finset.range d, powerMoment R i * a^(n-i) * (n.choose i : ℤ)) =
     ∑ i ∈ Finset.range d, powerMoment S i * a^(n-i) * (n.choose i : ℤ) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

/-- Moving the entire fiber by the same shift preserves the first possible
moment difference exactly, not just non-equality. -/
theorem powerMoment_translate_sub {d : ℕ} {R S : Finset ℤ} (h : AgreeBelow d R S) (a : ℤ) :
    powerMoment (translate a R) d - powerMoment (translate a S) d =
      powerMoment R d - powerMoment S d := by
  rw [powerMoment_translate_top a R, powerMoment_translate_top a S,
    lower_sum_eq (n:=d) h a]
  ring

theorem agreeBelow_translate {d : ℕ} {R S : Finset ℤ} (h : AgreeBelow d R S) (a : ℤ) :
    AgreeBelow d (translate a R) (translate a S) := by
  intro i hi
  apply sub_eq_zero.mp
  have hlo : AgreeBelow i R S := fun j hj => h j (hj.trans hi)
  rw [powerMoment_translate_sub hlo, h i hi, sub_self]

theorem agreeBelow_translate_iff {d : ℕ} {R S : Finset ℤ} (a : ℤ) :
    AgreeBelow d (translate a R) (translate a S) ↔ AgreeBelow d R S := by
  constructor
  · intro h
    simpa only [translate_neg_translate] using agreeBelow_translate h (-a)
  · exact fun h => agreeBelow_translate h a

/-- A signed diagram is specified by its two finite sets. Their disjointness
and the admissible signs of their elements are geometric conditions for other
layers; this integer function remains correct without any such conditions. -/
def signedMoment (P H : Finset ℤ) (i : ℕ) : ℤ := powerMoment P i - powerMoment H i

/-- Positive cluster R, negative cluster R-B. The sign of the shift matters. -/
def liftMoment (B : ℤ) (R : Finset ℤ) (i : ℕ) : ℤ :=
  signedMoment R (translate (-B) R) i

@[simp] theorem liftMoment_zero (B : ℤ) (R : Finset ℤ) : liftMoment B R 0 = 0 := by
  simp [liftMoment,signedMoment]

/-- Finite difference of a translated power: the highest old moment cancels. -/
theorem liftMoment_lower_sum (B : ℤ) (R : Finset ℤ) (n : ℕ) :
    liftMoment B R n =
      -(∑ i ∈ Finset.range n, powerMoment R i * (-B)^(n-i) * (n.choose i : ℤ)) := by
  rw [liftMoment,signedMoment,powerMoment_translate_top]
  ring

/-- Shared old moments P₀,…,P_{d−1} force shared signed moments M₀,…,M_d. -/
theorem liftMoment_agree {d : ℕ} {R S : Finset ℤ} (h : AgreeBelow d R S) (B : ℤ)
    (i : ℕ) (hi : i ≤ d) : liftMoment B R i = liftMoment B S i := by
  have hlo : AgreeBelow i R S := fun j hj => h j (hj.trans_le hi)
  rw [liftMoment_lower_sum B R, liftMoment_lower_sum B S,lower_sum_eq (n:=i) hlo (-B)]

/-- Exact first unforced moment. No choice of a large B and no error bound:
the factor is **+(d+1) B** for the signed diagram (R, R−B). -/
theorem liftMoment_succ_sub {d : ℕ} {R S : Finset ℤ} (h : AgreeBelow d R S) (B : ℤ) :
    liftMoment B R (d+1) - liftMoment B S (d+1) =
      ((d:ℤ)+1)*B*(powerMoment R d - powerMoment S d) := by
  have hR : liftMoment B R (d+1) =
      -( (∑ i ∈ Finset.range d, powerMoment R i * (-B)^(d+1-i) * ((d+1).choose i : ℤ)) +
          powerMoment R d * (-B) * ((d:ℤ)+1)) := by
    rw [liftMoment_lower_sum,Finset.sum_range_succ]
    simp [Nat.choose_succ_self_right]
  have hS : liftMoment B S (d+1) =
      -( (∑ i ∈ Finset.range d, powerMoment S i * (-B)^(d+1-i) * ((d+1).choose i : ℤ)) +
          powerMoment S d * (-B) * ((d:ℤ)+1)) := by
    rw [liftMoment_lower_sum,Finset.sum_range_succ]
    simp [Nat.choose_succ_self_right]
  rw [hR,hS,lower_sum_eq (n:=d+1) h (-B)]
  ring

theorem liftMoment_succ_eq_iff {d : ℕ} {R S : Finset ℤ} (h : AgreeBelow d R S)
    {B : ℤ} (hB : B ≠ 0) :
    liftMoment B R (d+1) = liftMoment B S (d+1) ↔ powerMoment R d = powerMoment S d := by
  have hf : ((d:ℤ)+1)*B ≠ 0 := mul_ne_zero (by positivity) hB
  constructor
  · intro he
    have hz : ((d:ℤ)+1)*B*(powerMoment R d - powerMoment S d) = 0 := by
      rw [← liftMoment_succ_sub h B,he,sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hf)
  · intro he
    apply sub_eq_zero.mp
    rw [liftMoment_succ_sub h B,he,sub_self,mul_zero]

/-- Family-facing adapter. This proves discrimination *on the given old
family*; it makes no assertion that every new diagram is in the image. -/
theorem liftMoment_injOn {d : ℕ} {F : Set (Finset ℤ)} {B : ℤ} (hB : B ≠ 0)
    (hLow : ∀ R ∈ F, ∀ S ∈ F, AgreeBelow d R S)
    (hSep : F.InjOn (fun R => powerMoment R d)) :
    F.InjOn (fun R => liftMoment B R (d+1)) := by
  intro R hR S hS he
  exact hSep hR hS ((liftMoment_succ_eq_iff (hLow R hR S hS) hB).mp he)

/-- Exact algebra in the paper's induction step, before proving that the
clusters agree. Only the degrees below d of Y and the reference R are used;
the degree-(d+1) moments of X and Y remain separate. -/
theorem mixedMoment_succ_sub {d : ℕ} {Y R : Finset ℤ} (h : AgreeBelow d Y R)
    (X : Finset ℤ) (B : ℤ) :
    signedMoment X (translate (-B) Y) (d+1) - liftMoment B R (d+1) =
      (powerMoment X (d+1) - powerMoment Y (d+1)) +
        ((d:ℤ)+1)*B*(powerMoment Y d - powerMoment R d) := by
  rw [← liftMoment_succ_sub h B]
  unfold liftMoment signedMoment
  ring

/-- A small error and an integral multiple of a larger positive scale
cannot cancel unless both vanish. -/
theorem split_integer_scale {u v C : ℤ} (hC : 0 < C) (hb : |u| < C)
    (h : u + C*v = 0) : u = 0 ∧ v = 0 := by
  obtain ⟨hneg,hpos⟩ := abs_lt.mp hb
  rcases lt_trichotomy v 0 with hn|hz|hp
  · have hv : v ≤ -1 := by omega
    have hx := mul_le_mul_of_nonneg_left hv hC.le
    simp only [mul_neg_one] at hx
    omega
  · subst v; simpa using h
  · have hv : 1 ≤ v := by omega
    have hx := mul_le_mul_of_nonneg_left hv hC.le
    simp only [mul_one] at hx
    omega

/-- Given the external magnitude estimate, signed-target equality recovers
the next two ordinary moment equations. This uses integrality, not a limit. -/
theorem recover_mixed_succ {d : ℕ} {X Y R : Finset ℤ} (h : AgreeBelow d Y R)
    {B : ℤ} (hB : 0 < B)
    (he : signedMoment X (translate (-B) Y) (d+1) = liftMoment B R (d+1))
    (hb : |powerMoment X (d+1)-powerMoment Y (d+1)| < ((d:ℤ)+1)*B) :
    powerMoment X (d+1) = powerMoment Y (d+1) ∧ powerMoment Y d = powerMoment R d := by
  have heq := mixedMoment_succ_sub h X B
  rw [he,sub_self] at heq
  have hz := split_integer_scale (mul_pos (by positivity) hB) hb heq.symm
  exact ⟨sub_eq_zero.mp hz.1,sub_eq_zero.mp hz.2⟩

/-- Algebraic part of changing a Maya charge. The common strip need not be
specified: in the geometric application it is the sum over sea positions 1..q.
The diagram-to-diagram bijection is a separate theorem, not assumed here. -/
def translatedVector (a : ℤ) (strip M : ℕ → ℤ) (n : ℕ) : ℤ :=
  strip n + ∑ i ∈ Finset.range (n+1), M i * a^(n-i) * (n.choose i : ℤ)

theorem translatedVector_sub {n : ℕ} {M N : ℕ → ℤ} (h : ∀ i < n, M i = N i)
    (a : ℤ) (strip : ℕ → ℤ) :
    translatedVector a strip M n - translatedVector a strip N n = M n - N n := by
  have head (F : ℕ → ℤ) : translatedVector a strip F n =
      strip n + (∑ i ∈ Finset.range n, F i * a^(n-i) * (n.choose i : ℤ)) + F n := by
    rw [translatedVector,Finset.sum_range_succ]
    simp [add_assoc]
  have hlo : (∑ i ∈ Finset.range n, M i * a^(n-i) * (n.choose i : ℤ)) =
      ∑ i ∈ Finset.range n, N i * a^(n-i) * (n.choose i : ℤ) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [h i (Finset.mem_range.mp hi)]
  rw [head M,head N,hlo]
  ring

end DistinctPower

#print axioms DistinctPower.powerMoment_translate
#print axioms DistinctPower.liftMoment_succ_sub
#print axioms DistinctPower.liftMoment_injOn

#print axioms DistinctPower.mixedMoment_succ_sub
#print axioms DistinctPower.recover_mixed_succ
#print axioms DistinctPower.translatedVector_sub
