import DistinctPower.Moments
import Mathlib.Data.Int.Interval
import Mathlib

/-! Root-set truncation independent of the degree. A positive root set of
cardinality j other than {1,...,j} has a hole immediately to the left of a
root x>1. Moving that root down one lowers p₁ by one and lowers every p_k
for k>0. No generalized Young diagram truncation theorem is needed. -/
namespace DistinctPower

private lemma all_below_mem {R : Finset ℤ} (closed : ∀ x ∈ R, 1 < x → x-1 ∈ R)
    {x : ℤ} (hx : x ∈ R) {y : ℤ} (hy : 1≤y) (hyx : y≤x) : y ∈ R := by
  have H (d : ℕ) : 1≤x-(d:ℤ) → x-(d:ℤ) ∈ R := by
    induction d with
    | zero => simpa using (fun _ : 1≤x => hx)
    | succ d ih =>
      intro h
      have hprev : 1 < x-(d:ℤ) := by push_cast at h; omega
      have hnew := closed _ (ih hprev.le) hprev
      simpa only [Nat.cast_succ,sub_add_eq_sub_sub] using hnew
  have he : x-((x-y).toNat:ℤ)=y := by rw [Int.toNat_of_nonneg (by omega)]; ring
  simpa only [he] using H (x-y).toNat (by omega)

theorem exists_lowerable_root {R : Finset ℤ} (hpos : ∀ x ∈ R, 0 < x)
    (hne : R ≠ Finset.Icc (1:ℤ) R.card) :
    ∃ x ∈ R, 1 < x ∧ x-1 ∉ R := by
  by_contra! hc
  apply hne
  have hsub : R ⊆ Finset.Icc (1:ℤ) R.card := by
    intro x hx
    have hp := hpos x hx
    have hIc : Finset.Icc (1:ℤ) x ⊆ R :=
      fun y hy => all_below_mem hc hx (Finset.mem_Icc.mp hy).1 (Finset.mem_Icc.mp hy).2
    have hle := Finset.card_le_card hIc
    rw [Int.card_Icc] at hle
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Int.card_Icc]
  simp

theorem lower_one_root {R : Finset ℤ} {j k : ℕ} (hk : 0<k)
    (hc : R.card=j) (hp : ∀ x ∈ R, 0 < x)
    (hbig : powerMoment (Finset.Icc 1 (j:ℤ)) 1 < powerMoment R 1) :
    ∃ Q : Finset ℤ, Q.card=j ∧ (∀ x ∈ Q, 0<x) ∧
      powerMoment Q 1=powerMoment R 1-1 ∧ powerMoment Q k < powerMoment R k := by
  have hne : R≠Finset.Icc (1:ℤ) R.card := by
    intro he
    rw [hc] at he
    rw [he] at hbig
    exact (lt_irrefl _ hbig)
  obtain ⟨x,hx,hx1,hmiss⟩ := exists_lowerable_root hp hne
  let Q := insert (x-1) (R.erase x)
  have hq : x-1 ∉ R.erase x := fun h => hmiss (Finset.mem_of_mem_erase h)
  refine ⟨Q,?_,?_,?_,?_⟩
  · dsimp only [Q]
    rw [Finset.card_insert_of_notMem hq,Finset.card_erase_of_mem hx]
    have := Finset.card_pos.mpr ⟨x,hx⟩
    omega
  · intro z hz
    obtain he | he := Finset.mem_insert.mp hz
    · omega
    · exact hp _ (Finset.mem_of_mem_erase he)
  · have HH := Finset.sum_erase_add _ (fun z:ℤ => z^1) hx
    unfold powerMoment
    dsimp only [Q]
    rw [Finset.sum_insert hq]
    simp only [pow_one] at HH ⊢
    omega
  · have HH : (∑ z ∈ R.erase x, z^k) + x^k = ∑ z ∈ R, z^k := Finset.sum_erase_add _ _ hx
    have hpow : (x-1)^k < x^k := by
      exact pow_lt_pow_left₀ (by omega) (by omega) (by omega)
    unfold powerMoment
    dsimp only [Q]
    rw [Finset.sum_insert hq]
    omega

/-- Descend from mass T+D to exactly T without increasing the kth moment. -/
theorem lower_to_mass {j k T : ℕ} (hk : 0<k) (D : ℕ) (R : Finset ℤ)
    (hc : R.card=j) (hp : ∀ x ∈ R, 0 < x)
    (hm : powerMoment R 1=powerMoment (Finset.Icc 1 (j:ℤ)) 1+(T:ℤ)+(D:ℤ)) :
    ∃ Q : Finset ℤ, Q.card=j ∧ (∀ x ∈ Q, 0<x) ∧
      powerMoment Q 1=powerMoment (Finset.Icc 1 (j:ℤ)) 1+(T:ℤ) ∧
      powerMoment Q k ≤ powerMoment R k := by
  induction D generalizing R with
  | zero => exact ⟨R,hc,hp,by simpa using hm,le_rfl⟩
  | succ d ih =>
    obtain ⟨Q,hQ,hpos,h1,hP⟩ := lower_one_root hk hc hp (by push_cast at hm; omega)
    obtain ⟨W,hw,hwpos,hw1,hwk⟩ := ih Q hQ hpos (by push_cast at hm; omega)
    exact ⟨W,hw,hwpos,hw1,hwk.trans hP.le⟩

end DistinctPower

#print axioms DistinctPower.lower_to_mass
