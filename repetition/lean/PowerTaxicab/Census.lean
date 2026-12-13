import PowerTaxicab.Effective
import PowerTaxicab.Single

/-! Eventual multiplicities are counted once each, irrespective of the
number of excesses attaining them. -/
namespace PowerTaxicab
open Finset

def levels (k M : ℕ) : Finset ℕ :=
  ((range (E k M)).image (Q k)).filter (fun m => 1 ≤ m ∧ m ≤ M)
def census (k M : ℕ) := (levels k M).card

theorem mem_levels {k M m : ℕ} (hk : 2 ≤ k) :
    m ∈ levels k M ↔ 1 ≤ m ∧ m ≤ M ∧ ∃ e, Q k e=m := by
  rw [levels,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨e,_,he⟩,h,h'⟩; exact ⟨h,h',e,he⟩
  · rintro ⟨h,h',e,he⟩
    have := (mem_fiber hk (fixed_cover hk) h').mpr he
    exact ⟨⟨e,(mem_filter.mp this).1,he⟩,h,h'⟩

theorem level_row {k M j m : ℕ} (hk : 2 ≤ k) (hj : uniform k M ≤ j)
    (hm : 1 ≤ m) (hM : m ≤ M) : m ∈ levels k M ↔ ∃ n, R k j n=m := by
  rw [mem_levels hk]
  constructor
  · rintro ⟨_,_,e,he⟩
    exact ⟨j+e,((effective hk M).2.2 m hm hM j hj _).mpr
      ⟨e,(mem_fiber hk (fixed_cover hk) hM).mpr he,rfl⟩⟩
  · rintro ⟨n,hn⟩
    obtain ⟨e,he,_⟩ := ((effective hk M).2.2 m hm hM j hj n).mp hn
    exact ⟨hm,hM,e,(mem_fiber hk (fixed_cover hk) hM).mp he⟩

theorem census_bounds {k : ℕ} (hk : 2 ≤ k) (M : ℕ) :
    a k*B k M ≤ census k M + (recordStart k 1+1) ∧
    census k M ≤ a k*B k M + (a k+c k) := by
  let N := recordStart k 1 + 1
  let T := a k * B k M
  let I := Ico N T
  have gap := explicit_records hk 1
  have sub : I.image (Q k) ⊆ levels k M := by
    intro m hm
    obtain ⟨e,he,rfl⟩ := mem_image.mp hm
    obtain ⟨lo,hi⟩ := mem_Ico.mp he
    unfold N at lo
    have := gap e (by omega) 0 (by omega)
    have := gap T (by omega) e hi
    have bound : Q k T ≤ M+1 := B_spec hk M
    exact (mem_levels hk).mpr ⟨by omega,by omega,e,rfl⟩
  have inj : Set.InjOn (Q k) ↑I := by
    intro i hi j hj he
    have li : recordStart k 1+1 ≤ i := (mem_Ico.mp hi).1
    have lj : recordStart k 1+1 ≤ j := (mem_Ico.mp hj).1
    rcases lt_trichotomy i j with h|h|h
    · have := gap j (by omega) i h; omega
    · exact h
    · have := gap i (by omega) j h; omega
  have lower := card_le_card sub
  rw [card_image_of_injOn inj,Nat.card_Ico] at lower
  constructor
  · change T ≤ (levels k M).card+N
    omega
  · have ub : census k M ≤ E k M :=
      (card_filter_le _ _).trans (card_image_le.trans (card_range _).le)
    rw [E,Nat.mul_succ] at ub
    omega

theorem large_levels {k : ℕ} (hk : 2 ≤ k) :
    ∃ m₀, ∀ m ≥ m₀, ∀ s, Q k s=m →
      (∀ e, Q k e=m ↔ e=s) ∧ J k m=longest k s ∧
      ∀ j ≥ uniform k m, ∀ n, R k j n=m ↔ n=j+s := by
  obtain ⟨N,h⟩ := eventual_single hk
  refine ⟨(range N).sup (Q k)+1,?_⟩
  intro m hm s hs
  have high : N ≤ s := by
    by_contra! lt
    have := le_sup (f:=Q k) (mem_range.mpr lt)
    omega
  obtain ⟨_,uni,L,-⟩ := h s high
  rw [hs] at uni L
  refine ⟨uni,L,fun j hj n => ?_⟩
  rw [(effective hk m).2.2 m (by omega) le_rfl j hj]
  simp only [mem_fiber hk (fixed_cover hk) (le_refl m),uni]
  simp

end PowerTaxicab

#print axioms PowerTaxicab.large_levels
#print axioms PowerTaxicab.census_bounds
