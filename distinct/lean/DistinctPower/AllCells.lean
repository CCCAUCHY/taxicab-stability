import DistinctPower.LiftCell
import DistinctPower.DirectBase
import DistinctPower.RowCell
import DistinctPower.FiniteProfiles

/-! Complete separated fibers really exist for all positive multiplicities
and all degrees at least two. The induction never assumes that the source
cell is complete merely among its displayed members: there is a separate
reverse-inclusion theorem for every step. -/
noncomputable section
namespace DistinctPower
open Classical

theorem all_separated_cells {m : ℕ} (hm : 0 < m) : ∀ k : ℕ, 2 ≤ k →
    Nonempty (SeparatedCell Maya (fun D i => D.val.moment i) k m) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact exists_initial_maya_cell hm
  | succ d hd ih =>
    obtain ⟨C⟩ := ih
    obtain ⟨J,B,hJ,hp,hsmall⟩ := mayaCell_to_rootCell hd C
    rw [←hJ] at hsmall
    exact ⟨liftRootCell hd B hp hsmall⟩

/-- Counts are those of the entire intrinsic fiber, not just of a selected
construction with the advertised number of distinct representatives. -/
theorem intrinsicMultiplicity_of_separatedCell {k m : ℕ} (hk : 0 < k)
    (C : SeparatedCell Maya (fun D i => D.val.moment i) k m) :
    intrinsicMultiplicity k C.rep.mass.toNat (intrinsicProfile k C.rep)=m := by
  have hcast : ((C.rep.mass.toNat:ℕ):ℤ)=C.rep.mass := Int.toNat_of_nonneg C.rep.mass_nonneg
  have he : intrinsicCatalogue k C.rep.mass.toNat (intrinsicProfile k C.rep)=C.members := by
    ext D
    rw [mem_intrinsicCatalogue,C.full]
    constructor
    · intro hh i hi
      by_cases h : i=0
      · subst i; exact D.property.trans C.rep.property.symm
      · exact (intrinsicProfile_eq_iff (f:=C.rep.val.moment)).mp hh.2 i (by omega) hi
    · intro hh
      refine ⟨(hh 1 (by omega)).trans hcast.symm,?_⟩
      exact (intrinsicProfile_eq_iff (f:=C.rep.val.moment)).mpr (fun i _ hi => hh i hi)
  exact (congrArg Finset.card he).trans C.card

theorem all_intrinsic_multiplicities {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) :
    ∃ t : ℕ, ∃ v : PowerProfile k, intrinsicMultiplicity k t v=m := by
  obtain ⟨C⟩ := all_separated_cells hm k hk
  exact ⟨_,_,intrinsicMultiplicity_of_separatedCell (by omega) C⟩

end DistinctPower

#print axioms DistinctPower.all_separated_cells
#print axioms DistinctPower.all_intrinsic_multiplicities
