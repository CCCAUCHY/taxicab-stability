import Taxicab.Boundary

/- Short certificates of existence. Every proposed witness is rechecked. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Taxicab.Review

private def n41 : Array Nat := #[580,581,601,585,577,578,576,561,562,575,566,567,0,572,563,550,544,545,546,547,548,549,574,575,576,577,578,579,586,569,570,571,572,573,574,575,576,577]

private theorem check41 : ∀ i : Fin 38,
    (35+i.val = 47) ∨
    (n41[i.val]! < 1000 ∧ quick 7 (35+i.val) (n41[i.val]!) = 41) := by
  decide +kernel

theorem witness41 (j : Nat) (lo : 35 ≤ j) (hi : j ≤ 72)
    (h47 : j ≠ 47) : ∃ n, r j n = 41 := by
  have hh := check41 ⟨j-35, by omega⟩
  change (35+(j-35) = 47) ∨
    (n41[j-35]! < 1000 ∧ quick 7 (35+(j-35)) (n41[j-35]!) = 41) at hh
  rw [show 35+(j-35) = j by omega] at hh
  replace hh := hh.resolve_left h47
  refine ⟨n41[j-35]!, ?_⟩
  rw [r_eq_quick (k:=7) hh.1]
  exact hh.2

private def n90 : Array Nat := #[788,782,778,781,771,760,759,746,751,750,773,762,732,726,736,753,765,723,736,761,0,758,757,733,735,724,725,721,715,716,717,0,728,729,726,727,728,729,730,731,763,721,722,723,724,725,726,727,728,738,739,740,741,751,752,753,754]

private theorem check90 : ∀ i : Fin 57,
    (35+i.val = 55) ∨ (35+i.val = 66) ∨
    (n90[i.val]! < 1000 ∧ quick 7 (35+i.val) (n90[i.val]!) = 90) := by
  decide +kernel

theorem witness90 (j : Nat) (lo : 35 ≤ j) (hi : j ≤ 91)
    (h55 : j ≠ 55) (h66 : j ≠ 66) : ∃ n, r j n = 90 := by
  have hh := check90 ⟨j-35, by omega⟩
  change (35+(j-35) = 55) ∨ (35+(j-35) = 66) ∨
    (n90[j-35]! < 1000 ∧ quick 7 (35+(j-35)) (n90[j-35]!) = 90) at hh
  rw [show 35+(j-35) = j by omega] at hh
  replace hh := hh.resolve_left h55
  replace hh := hh.resolve_left h66
  refine ⟨n90[j-35]!, ?_⟩
  rw [r_eq_quick (k:=7) hh.1]
  exact hh.2

private def n94 : Array Nat := #[0,807,790,793,778,791,768,778,761,755,749,754,753,745,750,766,729,730,743,741,744,745,739,740,739,740,0,764,765,755,756,739,740,741,745,734,735,731,732,733,734,735,729,730,731,732,733,734,735,736,746,747,748,749,766,767,768]

private theorem check94 : ∀ i : Fin 57,
    (35+i.val = 35) ∨ (35+i.val = 61) ∨
    (n94[i.val]! < 1000 ∧ quick 7 (35+i.val) (n94[i.val]!) = 94) := by
  decide +kernel

theorem witness94 (j : Nat) (lo : 35 ≤ j) (hi : j ≤ 91)
    (h35 : j ≠ 35) (h61 : j ≠ 61) : ∃ n, r j n = 94 := by
  have hh := check94 ⟨j-35, by omega⟩
  change (35+(j-35) = 35) ∨ (35+(j-35) = 61) ∨
    (n94[j-35]! < 1000 ∧ quick 7 (35+(j-35)) (n94[j-35]!) = 94) at hh
  rw [show 35+(j-35) = j by omega] at hh
  replace hh := hh.resolve_left h35
  replace hh := hh.resolve_left h61
  refine ⟨n94[j-35]!, ?_⟩
  rw [r_eq_quick (k:=7) hh.1]
  exact hh.2

theorem fixed41 (j : ℕ) (h : 72 ≤ j) : r j (j+505) = 41 := by
  rw [stable h (by omega), r_eq_quick (k:=7) (by decide)]
  decide +kernel

end Taxicab.Review
