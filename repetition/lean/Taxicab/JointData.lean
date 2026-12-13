import Taxicab.KernelData

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Taxicab.JointData

private theorem seed0 : ∀ i : Fin 4, 500 < quick 8 130 (1202-(0+i.val)) := by
  decide +kernel

private theorem seed4 : ∀ i : Fin 4, 500 < quick 8 130 (1202-(4+i.val)) := by
  decide +kernel

private theorem seed8 : ∀ i : Fin 4, 500 < quick 8 130 (1202-(8+i.val)) := by
  decide +kernel

private theorem seed12 : ∀ i : Fin 4, 500 < quick 8 130 (1202-(12+i.val)) := by
  decide +kernel

private theorem seed16 : ∀ i : Fin 4, 500 < quick 8 130 (1202-(16+i.val)) := by
  decide +kernel

theorem seed (i : Fin 20) : 500 < quick 8 130 (1202-i.val) := by
  have top := i.isLt
  by_cases h0 : i.val < 4
  · have h := seed0 ⟨i.val-0, by omega⟩
    change 500 < quick 8 130 (1202-(0+(i.val-0))) at h
    rw [show 0+(i.val-0) = i.val by omega] at h
    exact h
  by_cases h4 : i.val < 8
  · have h := seed4 ⟨i.val-4, by omega⟩
    change 500 < quick 8 130 (1202-(4+(i.val-4))) at h
    rw [show 4+(i.val-4) = i.val by omega] at h
    exact h
  by_cases h8 : i.val < 12
  · have h := seed8 ⟨i.val-8, by omega⟩
    change 500 < quick 8 130 (1202-(8+(i.val-8))) at h
    rw [show 8+(i.val-8) = i.val by omega] at h
    exact h
  by_cases h12 : i.val < 16
  · have h := seed12 ⟨i.val-12, by omega⟩
    change 500 < quick 8 130 (1202-(12+(i.val-12))) at h
    rw [show 12+(i.val-12) = i.val by omega] at h
    exact h
  by_cases h16 : i.val < 20
  · have h := seed16 ⟨i.val-16, by omega⟩
    change 500 < quick 8 130 (1202-(16+(i.val-16))) at h
    rw [show 16+(i.val-16) = i.val by omega] at h
    exact h
  omega

theorem lastThree : ∀ i : Fin 3,
    min (quick 8 149 (1199+i.val)) 501 = min (quick 8 150 (1200+i.val)) 501 := by
  decide +kernel

theorem crossing : quick 8 148 1191 = 486 ∧ quick 8 149 1192 = 487 := by
  decide +kernel
end Taxicab.JointData
