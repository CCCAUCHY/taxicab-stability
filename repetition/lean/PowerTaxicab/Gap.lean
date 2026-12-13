import PowerTaxicab.Encoding
import PowerTaxicab.Waring

/-! A quantitative lower bound on consecutive differences, and exact thresholds.
No asymptotic or external difference theorem is required. -/
namespace PowerTaxicab
open Mark

theorem gap_bound {k n C : ℕ} (hk : 2 ≤ k) (h₁ : bound k ≤ n) (h₂ : cost k C ≤ n+1) :
    Q k n+C ≤ Q k (n+1) := by
  let f : (↥(parts k n) ⊕ Fin C) → Bag ⊕ ℕ := Sum.map Subtype.val Fin.val
  have inj : Function.Injective f := by
    intro x y e
    cases x <;> cases y <;> simp [f,Sum.map] at e ⊢
    · exact e
    · exact Fin.ext e
  have all (x : ↥(parts k n) ⊕ Fin C) : Encodes k n (f x) := by
    cases x with
    | inl x => exact encode hk h₁ x.property
    | inr t => exact extra hk ((cost_mono k t.isLt.le).trans h₂)
  unfold Encodes at all
  choose o h using all
  let toNext (x : ↥(parts k n) ⊕ Fin C) : ↥(parts k (n+1)) :=
    ⟨pack k (o x),(mem_parts hk).mpr ⟨good hk (h x).1,(h x).2.1⟩⟩
  have back : Function.Injective toNext := by
    intro x y e
    have key := readBack hk (o:=o x) (p:=o y) (h x).1 (h y).1 (congrArg Subtype.val e)
    apply inj
    apply Mark.unique hk (h x).2.2
    rw [key]
    exact (h y).2.2
  simpa only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,Q] using
    Fintype.card_le_of_injective toNext back

theorem growing_gap {k : ℕ} (hk : 2 ≤ k) : GrowingGap k := by
  intro C
  exact ⟨max (bound k) (cost k C),fun _ h => gap_bound hk (le_of_max_le_left h)
    ((le_of_max_le_right h).trans (Nat.le_succ _))⟩

theorem sharp_eventually {k : ℕ} (hk : 2 ≤ k) :
    ∃ M₀, ∀ M ≥ M₀, H k M = B k M ∧ K k M = B k M :=
  threshold_of_gaps hk (growing_gap hk)

end PowerTaxicab

#print axioms PowerTaxicab.gap_bound
#print axioms PowerTaxicab.growing_gap
#print axioms PowerTaxicab.sharp_eventually
