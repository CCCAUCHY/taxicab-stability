import Mathlib

/-! Unordered representations are multisets of positive roots, not lists of
ordered summands. The bounded enumerator is proved equivalent to this meaning. -/
open Multiset
namespace Taxicab

def Rep (j n : ℕ) :=
  {m : Multiset ℕ // m.card = j ∧ (m.map (fun v : ℕ => v^3)).sum = n ∧ 0 ∉ m}

noncomputable def r (j n : ℕ) : ℕ := Nat.card (Rep j n)

def Good (b j n : ℕ) (m : Multiset ℕ) : Prop :=
  m.card = j ∧ (m.map (fun v : ℕ => v^3)).sum = n ∧
    0 ∉ m ∧ ∀ x ∈ m, x ≤ b

/-- Extend the previous row, enumerating partitions by whether the new root
occurs. Within this row only the number of summands recurses. -/
def extendParts (a : ℕ) (prev : ℕ → ℕ → Finset (Multiset ℕ)) :
    ℕ → ℕ → Finset (Multiset ℕ)
  | 0, n => if n = 0 then {0} else ∅
  | j+1, n => prev (j+1) n ∪
      (if a^3 ≤ n then (extendParts a prev j (n-a^3)).image (fun s => a ::ₘ s)
       else ∅)

def parts : ℕ → ℕ → ℕ → Finset (Multiset ℕ)
  | 0 => fun j n => if j = 0 ∧ n = 0 then {0} else ∅
  | b+1 => extendParts (b+1) (parts b)

private theorem good_empty_bound (j n : ℕ) (m : Multiset ℕ) :
    Good 0 j n m ↔ m = 0 ∧ j = 0 ∧ n = 0 := by
  constructor
  · rintro ⟨hc, hs, hz, hb⟩
    have hm : m = 0 := by
      by_contra hn
      obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero hn
      have he : x = 0 := by have := hb x hx; omega
      exact hz (he ▸ hx)
    subst m
    simpa using And.intro hc.symm hs.symm
  · rintro ⟨rfl,rfl,rfl⟩
    simp [Good]

private theorem good_empty_len (b n : ℕ) (m : Multiset ℕ) :
    Good b 0 n m ↔ m = 0 ∧ n = 0 := by
  constructor
  · rintro ⟨hc, hs, _, _⟩
    have hm : m = 0 := by simpa using hc
    subst m
    simpa using hs.symm
  · rintro ⟨rfl,rfl⟩
    simp [Good]

private theorem good_cons (b j n : ℕ) (s : Multiset ℕ) :
    Good (b+1) (j+1) n ((b+1) ::ₘ s) ↔
      (b+1)^3 ≤ n ∧ Good (b+1) j (n-(b+1)^3) s := by
  constructor
  · rintro ⟨hc,hs,hz,hb⟩
    have he : (b+1)^3 + (s.map (fun v : ℕ => v^3)).sum = n := by simpa using hs
    refine ⟨by omega, ?_, by omega, ?_, ?_⟩
    · simpa using hc
    · intro h; exact hz (by simp [h])
    · intro x hx; exact hb x (by simp [hx])
  · rintro ⟨hle,hc,hs,hz,hb⟩
    refine ⟨by simp [hc], ?_, by simp [hz], ?_⟩
    · simp only [Multiset.map_cons, Multiset.sum_cons]
      omega
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · exact hb x hx

theorem mem_parts (b j n : ℕ) (m : Multiset ℕ) :
    m ∈ parts b j n ↔ Good b j n m := by
  induction b generalizing j n m with
  | zero =>
    rw [good_empty_bound]
    by_cases h : j = 0 ∧ n = 0 <;> simp [parts,h, and_assoc]
  | succ b ib =>
    induction j generalizing n m with
    | zero =>
      rw [good_empty_len]
      by_cases h : n = 0 <;> simp [parts,extendParts,h]
    | succ j ij =>
      change m ∈ parts b (j+1) n ∪
        (if (b+1)^3 ≤ n then
          (parts (b+1) j (n-(b+1)^3)).image (fun s => (b+1) ::ₘ s)
         else ∅) ↔ _
      rw [Finset.mem_union]
      constructor
      · rintro (hm | hm)
        · obtain ⟨hc,hs,hz,hb⟩ := (ib _ _ _).mp hm
          exact ⟨hc,hs,hz,fun x hx => (hb x hx).trans (Nat.le_succ _)⟩
        · split_ifs at hm with hle
          · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hm
            exact (good_cons b j n s).mpr ⟨hle,(ij _ _).mp hs⟩
          · simp at hm
      · intro hm
        by_cases h : b+1 ∈ m
        · right
          let s := m.erase (b+1)
          have he : (b+1) ::ₘ s = m := Multiset.cons_erase h
          have hg := (good_cons b j n s).mp (he.symm ▸ hm)
          rw [if_pos hg.1]
          exact Finset.mem_image.mpr ⟨s,(ij _ _).mpr hg.2,he⟩
        · left
          obtain ⟨hc,hs,hz,hb⟩ := hm
          apply (ib _ _ _).mpr
          refine ⟨hc,hs,hz,?_⟩
          intro x hx
          have hle := hb x hx
          have hne : x ≠ b+1 := by intro he; exact h (he ▸ hx)
          omega

theorem cube_le_sum {x : ℕ} {m : Multiset ℕ} (h : x ∈ m) :
    x^3 ≤ (m.map (fun y : ℕ => y^3)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp at h
  | cons y s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    rcases Multiset.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

def repEquivParts {b j n : ℕ} (hn : n < (b+1)^3) :
    Rep j n ≃ ↥(parts b j n) where
  toFun s := ⟨s.1,(mem_parts _ _ _ _).mpr
    ⟨s.2.1,s.2.2.1,s.2.2.2,fun x hx => by
       have hl := cube_le_sum hx
       rw [s.2.2.1] at hl
       by_contra! h
       have hh : b+1 ≤ x := by omega
       have hp := Nat.pow_le_pow_left hh 3
       omega⟩⟩
  invFun s := ⟨s.1,by
    obtain ⟨hc,hs,hz,_⟩ := (mem_parts _ _ _ _).mp s.2
    exact ⟨hc,hs,hz⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (j n : ℕ) : Finite (Rep j n) := by
  have h : n < (n+1)^3 := by ring_nf; omega
  exact Finite.of_injective (repEquivParts (j:=j) h) (repEquivParts (j:=j) h).injective

end Taxicab
