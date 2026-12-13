import DistinctPower.MayaIncrement
import DistinctPower.MayaTranspose

/-! A self-contained degree-two base for all positive multiplicities.
This rebuilds the existence/separation layer directly on neutral Maya
coordinates; the prior diagram- and cube-library source is not trusted
as a black box. -/
noncomputable section
namespace DistinctPower
open Classical

private def seed_one : SeparatedCell Maya (fun D i => D.val.moment i) 2 1 := by
  let R := Maya.oneRow (3:ℤ) (by decide)
  refine ⟨R,{R},?_,by simp,?_⟩
  · intro D
    constructor
    · intro h
      obtain rfl := Finset.mem_singleton.mp h
      exact fun _ _ => rfl
    · intro h
      apply Finset.mem_singleton.mpr
      apply Maya.eq_oneRow_of_top (r:=(3:ℤ)) (by decide)
      · exact (h 1 (by decide)).trans (Maya.oneRow_mass _ _)
      · exact (h 2 (by decide)).trans (Maya.oneRow_second _ _)
  · intro X hx Y hy _
    exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm

private theorem exists_normal_seed (n : ℕ) : ∃ C : SeparatedCell Maya (fun D i => D.val.moment i) 2 (n+1),
    3≤C.rep.mass ∧ C.rep.val.moment 2≤C.rep.mass := by
  induction n with
  | zero =>
    obtain ⟨C,hC,hn⟩ := exists_normalized_maya_square_cell seed_one
    have he : seed_one.rep.mass=3 := Maya.oneRow_mass (3:ℤ) (by decide)
    exact ⟨C,by omega,by omega⟩
  | succ n ih =>
    obtain ⟨C,hr,hn⟩ := ih
    obtain ⟨B,hB⟩ := maya_increment_cell C hr hn
    obtain ⟨D,hD,hnD⟩ := exists_normalized_maya_square_cell B
    exact ⟨D,by omega,by omega⟩

theorem exists_initial_maya_cell {m : ℕ} (hm : 0 < m) :
    Nonempty (SeparatedCell Maya (fun D i => D.val.moment i) 2 m) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨C,_,_⟩ := exists_normal_seed n
  exact ⟨C⟩

end DistinctPower

#print axioms DistinctPower.exists_initial_maya_cell
