import Taxicab.Defs
import Mathlib.Tactic

/-! Padding and stabilization of positive, unordered representations by cubes.
The only infinite arithmetic input to the tail theorem is the supplied cover
by at most nineteen nonnegative cubes. -/

namespace Taxicab

private def addRep {a b x y : ℕ} (u : Rep a x) (v : Rep b y) :
    Rep (a + b) (x + y) :=
  ⟨u.1 + v.1, by simp [u.2.1, v.2.1],
    by simp [u.2.2.1, v.2.2.1], by simp [u.2.2.2, v.2.2.2]⟩

theorem r_add_fixed {a b x y : ℕ} (v : Rep b y) :
    r a x ≤ r (a + b) (x + y) := by
  apply Nat.card_le_card_of_injective (fun u : Rep a x => addRep u v)
  intro u w h
  apply Subtype.ext
  have h' : u.1 + v.1 = w.1 + v.1 :=
    congrArg (fun z : Rep (a + b) (x + y) => z.1) h
  exact add_right_cancel h'

/-- Replacing every zero by one costs one per replacement and preserves length. -/
private theorem repair (l : List ℕ) :
    ∃ (p : Multiset ℕ) (d : ℕ), p.card = l.length ∧
      (p.map (fun a : ℕ => a ^ 3)).sum = (l.map (fun a : ℕ => a ^ 3)).sum + d ∧
      0 ∉ p ∧ d ≤ l.length := by
  induction l with
  | nil => exact ⟨0, 0, by simp, by simp, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨p, d, hc, hs, hz, hd⟩ := ih
    by_cases h : a = 0
    · subst a
      exact ⟨1 ::ₘ p, d+1, by simp [hc],
        by simp [hs]; omega, by simp [hz], by simp; omega⟩
    · exact ⟨a ::ₘ p, d, by simp [hc],
        by simp [hs, Nat.add_assoc], by simp [Ne.symm h, hz], by simp; omega⟩

/-- Short covers can be extended by zeros, then repaired to *exactly* 19
positive terms while raising the target by some d in [0,19]. -/
theorem repaired_cover_19
    (cover : ∀ t : ℕ, ∃ l : List ℕ, l.length ≤ 19 ∧
      (l.map (fun a : ℕ => a ^ 3)).sum = t) (t : ℕ) :
    ∃ d ≤ 19, Nonempty (Rep 19 (t+d)) := by
  obtain ⟨l, hl, ht⟩ := cover t
  let l' := l ++ List.replicate (19 - l.length) (0 : ℕ)
  have hc : l'.length = 19 := by simp [l']; omega
  have hs : (l'.map (fun a : ℕ => a ^ 3)).sum = t := by simp [l', ht]
  obtain ⟨p, d, hp, hq, hz, hd⟩ := repair l'
  exact ⟨d, by omega, ⟨⟨p, hp.trans hc, by simpa [hs] using hq, hz⟩⟩⟩

/-- A verified length-20 block of lower bounds supplies the entire upper tail.
For the two applications take (a,S,m)=(28,699,41) or (79,787,90). -/
theorem r_tail_19
    (cover : ∀ t : ℕ, ∃ l : List ℕ, l.length ≤ 19 ∧
      (l.map (fun a : ℕ => a ^ 3)).sum = t)
    {a S m : ℕ} (hS : 19 ≤ S)
    (block : ∀ t, S - 19 ≤ t → t ≤ S → m < r a t)
    {n : ℕ} (hn : S ≤ n) : m < r (a+19) n := by
  obtain ⟨d, hd, ⟨v⟩⟩ := repaired_cover_19 cover (n-S)
  have hbase := block (S-d) (by omega) (by omega)
  have hpad := r_add_fixed (a := a) (x := S-d) v
  rw [show S-d + (n-S+d) = n by omega] at hpad
  exact lt_of_lt_of_le hbase hpad

private theorem cube_sum_lower (m : Multiset ℕ) (k : ℕ) :
    (∀ a ∈ m, k ≤ a) → k^3 * m.card ≤ (m.map (fun a : ℕ => a^3)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    intro h
    have ha : k ≤ a := h a (by simp)
    have hp : k^3 ≤ a^3 := by gcongr
    have hs := ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))
    simp only [Multiset.card_cons, Nat.mul_succ, Multiset.map_cons, Multiset.sum_cons]
    omega

theorem r_zero_of_lt {j n : ℕ} (hn : n < j) : r j n = 0 := by
  letI : IsEmpty (Rep j n) := ⟨by
    intro u
    have h := cube_sum_lower u.1 1 (by
      intro a ha
      by_contra! h
      have h0 : a = 0 := by omega
      exact u.2.2.2 (h0 ▸ ha))
    simp [u.2.1, u.2.2.1] at h
    omega⟩
  simp [r]

private def padOne {j n : ℕ} (u : Rep j n) : Rep (j+1) (n+1) :=
  ⟨1 ::ₘ u.1, by simp [u.2.1],
    by simp [u.2.2.1, Nat.add_comm], by simp [u.2.2.2]⟩

private theorem padOne_injective {j n : ℕ} :
    Function.Injective (@padOne j n) := by
  intro u v h
  apply Subtype.ext
  have h' : (1 : ℕ) ::ₘ u.1 = 1 ::ₘ v.1 :=
    congrArg (fun w : Rep (j+1) (n+1) => w.1) h
  simpa using h'

theorem r_pad_ones (j n k : ℕ) : r j n ≤ r (j+k) (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    exact le_trans ih
      (Nat.card_le_card_of_injective (@padOne (j+k) (n+k)) padOne_injective)

/-- If a (j+1)-term representation cannot consist entirely of bases ≥2,
padding with a unit cube is a bijection. -/
theorem r_step_of_small {j n : ℕ} (hsmall : n+1 < 8*(j+1)) :
    r (j+1) (n+1) = r j n := by
  symm
  apply Nat.card_eq_of_bijective (@padOne j n)
  refine ⟨padOne_injective, ?_⟩
  intro u
  have h1 : (1 : ℕ) ∈ u.1 := by
    by_contra hn
    have hl := cube_sum_lower u.1 2 (by
      intro a ha
      have h0 : a ≠ 0 := fun h => u.2.2.2 (h ▸ ha)
      have ho : a ≠ 1 := fun h => hn (h ▸ ha)
      omega)
    norm_num [u.2.1, u.2.2.1] at hl
    omega
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h1
  have hc := u.2.1
  have hv := u.2.2.1
  have hz := u.2.2.2
  rw [hs] at hc hv hz
  simp at hc hv hz
  refine ⟨⟨s, by omega, by omega, hz⟩, ?_⟩
  exact Subtype.ext hs.symm

theorem r_stable_98 {j e : ℕ} (hj : 98 ≤ j) (he : e ≤ 688) :
    r j (j+e) = r 98 (98+e) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 98 + (k+1) + e = (98+k+e)+1 by omega]
    exact (r_step_of_small (j := 98+k) (n := 98+k+e) (by omega)).trans (ih (by omega))

end Taxicab

#print axioms Taxicab.r_tail_19
#print axioms Taxicab.r_stable_98
#print axioms Taxicab.r_zero_of_lt
#print axioms Taxicab.r_pad_ones
