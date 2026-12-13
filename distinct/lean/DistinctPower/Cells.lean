import DistinctPower.Moments

/-! A cell is a complete finite fiber of the indicated moments, together
with separation by its next moment. Merely putting m points into a level
set does not provide its required reverse membership implication. -/
namespace DistinctPower
open Function

structure SeparatedCell (α : Type*) [DecidableEq α] (φ : α → ℕ → ℤ) (d m : ℕ) where
  rep : α
  members : Finset α
  full : ∀ x, x∈members ↔ ∀ i≤d, φ x i=φ rep i
  card : members.card=m
  separates : Set.InjOn (fun x => φ x (d+1)) (↑members : Set α)

namespace SeparatedCell
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {φ : α → ℕ → ℤ} {ψ : β → ℕ → ℤ} {d e m : ℕ}

theorem rep_mem (C : SeparatedCell α φ d m) : C.rep ∈ C.members :=
  (C.full C.rep).mpr (fun _ _ => rfl)

theorem agrees (C : SeparatedCell α φ d m) {x : α} (hx : x∈C.members)
    {i : ℕ} (hi : i≤d) : φ x i=φ C.rep i :=
  (C.full x).mp hx i hi

/-- Transport/raise a complete cell. Both exclusion of extraneous target
points and separation at the next degree are explicit proof obligations. -/
def transport (C : SeparatedCell α φ d m) (f : α → β)
    (hxy : Set.InjOn f (↑C.members : Set α))
    (hfull : ∀ y, (∃ x∈C.members, f x=y) ↔ ∀ i≤e, ψ y i=ψ (f C.rep) i)
    (hnext : ∀ x∈C.members, ∀ z∈C.members, ψ (f x) (e+1)=ψ (f z) (e+1) → x=z) :
    SeparatedCell β ψ e m where
  rep := f C.rep
  members := C.members.image f
  full y := (Finset.mem_image).trans (hfull y)
  card := (Finset.card_image_iff.mpr hxy).trans C.card
  separates := by
    intro y hy w hw he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    exact congrArg f (hnext x hx z hz he)

end SeparatedCell

/-- The zero-th moment is cardinality, so a root cell is complete over
all finite sets of *integers* of that same cardinality, not just positive sets. -/
abbrev RootCell (d m : ℕ) := SeparatedCell (Finset ℤ) powerMoment d m

end DistinctPower
