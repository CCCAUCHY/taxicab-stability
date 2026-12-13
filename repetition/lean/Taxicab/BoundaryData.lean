import Taxicab.KernelData

/- Arithmetic certificates for two simultaneous multiplicity classifications.
   The tests are made in the kernel. Each interval is half open. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Taxicab.Review

private def On (f : Nat → Bool) (a b : Nat) : Prop := ∀ e, a ≤ e → e < b → f e = true

private theorem splitAt {f : Nat → Bool} {a b : Nat} (c : Nat)
    (l : On f a c) (r : On f c b) : On f a b := by
  intro e h k
  by_cases w : e < c
  · exact l e h w
  · exact r e (by omega) k

private theorem leaf {f : Nat → Bool} {a b : Nat}
    (h : ∀ i : Fin (b-a), f (a+i.val) = true) : On f a b := by
  intro e he hk
  have hh := h ⟨e-a, by omega⟩
  change f (a+(e-a)) = true at hh
  simpa only [show a+(e-a)=e by omega] using hh

def flags (j e q : Nat) : Bool :=
  ((q == 90) == (decide (j ≤ 96) && e == 679)) &&
  ((q == 94) == ((decide (j ≤ 97) && e == 686) || (decide (j ≤ 93) && e == 677)))

private def test (j e : Nat) : Bool := flags j e (quick 7 j (j+e))

private theorem head_0_10 : On (test 92) 0 10 := by
  apply leaf
  decide +kernel
private theorem head_10_20 : On (test 92) 10 20 := by
  apply leaf
  decide +kernel
private theorem head_0_20 : On (test 92) 0 20 := splitAt 10 head_0_10 head_10_20
private theorem head_20_30 : On (test 92) 20 30 := by
  apply leaf
  decide +kernel
private theorem head_30_40 : On (test 92) 30 40 := by
  apply leaf
  decide +kernel
private theorem head_20_40 : On (test 92) 20 40 := splitAt 30 head_20_30 head_30_40
private theorem head_0_40 : On (test 92) 0 40 := splitAt 20 head_0_20 head_20_40
private theorem head_40_50 : On (test 92) 40 50 := by
  apply leaf
  decide +kernel
private theorem head_50_60 : On (test 92) 50 60 := by
  apply leaf
  decide +kernel
private theorem head_40_60 : On (test 92) 40 60 := splitAt 50 head_40_50 head_50_60
private theorem head_60_70 : On (test 92) 60 70 := by
  apply leaf
  decide +kernel
private theorem head_70_81 : On (test 92) 70 81 := by
  apply leaf
  decide +kernel
private theorem head_60_81 : On (test 92) 60 81 := splitAt 70 head_60_70 head_70_81
private theorem head_40_81 : On (test 92) 40 81 := splitAt 60 head_40_60 head_60_81
private theorem head_0_81 : On (test 92) 0 81 := splitAt 40 head_0_40 head_40_81
private theorem head_81_91 : On (test 92) 81 91 := by
  apply leaf
  decide +kernel
private theorem head_91_101 : On (test 92) 91 101 := by
  apply leaf
  decide +kernel
private theorem head_81_101 : On (test 92) 81 101 := splitAt 91 head_81_91 head_91_101
private theorem head_101_111 : On (test 92) 101 111 := by
  apply leaf
  decide +kernel
private theorem head_111_121 : On (test 92) 111 121 := by
  apply leaf
  decide +kernel
private theorem head_101_121 : On (test 92) 101 121 := splitAt 111 head_101_111 head_111_121
private theorem head_81_121 : On (test 92) 81 121 := splitAt 101 head_81_101 head_101_121
private theorem head_121_131 : On (test 92) 121 131 := by
  apply leaf
  decide +kernel
private theorem head_131_141 : On (test 92) 131 141 := by
  apply leaf
  decide +kernel
private theorem head_121_141 : On (test 92) 121 141 := splitAt 131 head_121_131 head_131_141
private theorem head_141_151 : On (test 92) 141 151 := by
  apply leaf
  decide +kernel
private theorem head_151_162 : On (test 92) 151 162 := by
  apply leaf
  decide +kernel
private theorem head_141_162 : On (test 92) 141 162 := splitAt 151 head_141_151 head_151_162
private theorem head_121_162 : On (test 92) 121 162 := splitAt 141 head_121_141 head_141_162
private theorem head_81_162 : On (test 92) 81 162 := splitAt 121 head_81_121 head_121_162
private theorem head_0_162 : On (test 92) 0 162 := splitAt 81 head_0_81 head_81_162
private theorem head_162_172 : On (test 92) 162 172 := by
  apply leaf
  decide +kernel
private theorem head_172_182 : On (test 92) 172 182 := by
  apply leaf
  decide +kernel
private theorem head_162_182 : On (test 92) 162 182 := splitAt 172 head_162_172 head_172_182
private theorem head_182_192 : On (test 92) 182 192 := by
  apply leaf
  decide +kernel
private theorem head_192_202 : On (test 92) 192 202 := by
  apply leaf
  decide +kernel
private theorem head_182_202 : On (test 92) 182 202 := splitAt 192 head_182_192 head_192_202
private theorem head_162_202 : On (test 92) 162 202 := splitAt 182 head_162_182 head_182_202
private theorem head_202_212 : On (test 92) 202 212 := by
  apply leaf
  decide +kernel
private theorem head_212_222 : On (test 92) 212 222 := by
  apply leaf
  decide +kernel
private theorem head_202_222 : On (test 92) 202 222 := splitAt 212 head_202_212 head_212_222
private theorem head_222_232 : On (test 92) 222 232 := by
  apply leaf
  decide +kernel
private theorem head_232_243 : On (test 92) 232 243 := by
  apply leaf
  decide +kernel
private theorem head_222_243 : On (test 92) 222 243 := splitAt 232 head_222_232 head_232_243
private theorem head_202_243 : On (test 92) 202 243 := splitAt 222 head_202_222 head_222_243
private theorem head_162_243 : On (test 92) 162 243 := splitAt 202 head_162_202 head_202_243
private theorem head_243_253 : On (test 92) 243 253 := by
  apply leaf
  decide +kernel
private theorem head_253_263 : On (test 92) 253 263 := by
  apply leaf
  decide +kernel
private theorem head_243_263 : On (test 92) 243 263 := splitAt 253 head_243_253 head_253_263
private theorem head_263_273 : On (test 92) 263 273 := by
  apply leaf
  decide +kernel
private theorem head_273_284 : On (test 92) 273 284 := by
  apply leaf
  decide +kernel
private theorem head_263_284 : On (test 92) 263 284 := splitAt 273 head_263_273 head_273_284
private theorem head_243_284 : On (test 92) 243 284 := splitAt 263 head_243_263 head_263_284
private theorem head_284_294 : On (test 92) 284 294 := by
  apply leaf
  decide +kernel
private theorem head_294_304 : On (test 92) 294 304 := by
  apply leaf
  decide +kernel
private theorem head_284_304 : On (test 92) 284 304 := splitAt 294 head_284_294 head_294_304
private theorem head_304_314 : On (test 92) 304 314 := by
  apply leaf
  decide +kernel
private theorem head_314_325 : On (test 92) 314 325 := by
  apply leaf
  decide +kernel
private theorem head_304_325 : On (test 92) 304 325 := splitAt 314 head_304_314 head_314_325
private theorem head_284_325 : On (test 92) 284 325 := splitAt 304 head_284_304 head_304_325
private theorem head_243_325 : On (test 92) 243 325 := splitAt 284 head_243_284 head_284_325
private theorem head_162_325 : On (test 92) 162 325 := splitAt 243 head_162_243 head_243_325
private theorem head_0_325 : On (test 92) 0 325 := splitAt 162 head_0_162 head_162_325
private theorem head_325_335 : On (test 92) 325 335 := by
  apply leaf
  decide +kernel
private theorem head_335_345 : On (test 92) 335 345 := by
  apply leaf
  decide +kernel
private theorem head_325_345 : On (test 92) 325 345 := splitAt 335 head_325_335 head_335_345
private theorem head_345_355 : On (test 92) 345 355 := by
  apply leaf
  decide +kernel
private theorem head_355_365 : On (test 92) 355 365 := by
  apply leaf
  decide +kernel
private theorem head_345_365 : On (test 92) 345 365 := splitAt 355 head_345_355 head_355_365
private theorem head_325_365 : On (test 92) 325 365 := splitAt 345 head_325_345 head_345_365
private theorem head_365_375 : On (test 92) 365 375 := by
  apply leaf
  decide +kernel
private theorem head_375_385 : On (test 92) 375 385 := by
  apply leaf
  decide +kernel
private theorem head_365_385 : On (test 92) 365 385 := splitAt 375 head_365_375 head_375_385
private theorem head_385_395 : On (test 92) 385 395 := by
  apply leaf
  decide +kernel
private theorem head_395_406 : On (test 92) 395 406 := by
  apply leaf
  decide +kernel
private theorem head_385_406 : On (test 92) 385 406 := splitAt 395 head_385_395 head_395_406
private theorem head_365_406 : On (test 92) 365 406 := splitAt 385 head_365_385 head_385_406
private theorem head_325_406 : On (test 92) 325 406 := splitAt 365 head_325_365 head_365_406
private theorem head_406_416 : On (test 92) 406 416 := by
  apply leaf
  decide +kernel
private theorem head_416_426 : On (test 92) 416 426 := by
  apply leaf
  decide +kernel
private theorem head_406_426 : On (test 92) 406 426 := splitAt 416 head_406_416 head_416_426
private theorem head_426_436 : On (test 92) 426 436 := by
  apply leaf
  decide +kernel
private theorem head_436_447 : On (test 92) 436 447 := by
  apply leaf
  decide +kernel
private theorem head_426_447 : On (test 92) 426 447 := splitAt 436 head_426_436 head_436_447
private theorem head_406_447 : On (test 92) 406 447 := splitAt 426 head_406_426 head_426_447
private theorem head_447_457 : On (test 92) 447 457 := by
  apply leaf
  decide +kernel
private theorem head_457_467 : On (test 92) 457 467 := by
  apply leaf
  decide +kernel
private theorem head_447_467 : On (test 92) 447 467 := splitAt 457 head_447_457 head_457_467
private theorem head_467_477 : On (test 92) 467 477 := by
  apply leaf
  decide +kernel
private theorem head_477_488 : On (test 92) 477 488 := by
  apply leaf
  decide +kernel
private theorem head_467_488 : On (test 92) 467 488 := splitAt 477 head_467_477 head_477_488
private theorem head_447_488 : On (test 92) 447 488 := splitAt 467 head_447_467 head_467_488
private theorem head_406_488 : On (test 92) 406 488 := splitAt 447 head_406_447 head_447_488
private theorem head_325_488 : On (test 92) 325 488 := splitAt 406 head_325_406 head_406_488
private theorem head_488_498 : On (test 92) 488 498 := by
  apply leaf
  decide +kernel
private theorem head_498_508 : On (test 92) 498 508 := by
  apply leaf
  decide +kernel
private theorem head_488_508 : On (test 92) 488 508 := splitAt 498 head_488_498 head_498_508
private theorem head_508_518 : On (test 92) 508 518 := by
  apply leaf
  decide +kernel
private theorem head_518_528 : On (test 92) 518 528 := by
  apply leaf
  decide +kernel
private theorem head_508_528 : On (test 92) 508 528 := splitAt 518 head_508_518 head_518_528
private theorem head_488_528 : On (test 92) 488 528 := splitAt 508 head_488_508 head_508_528
private theorem head_528_538 : On (test 92) 528 538 := by
  apply leaf
  decide +kernel
private theorem head_538_548 : On (test 92) 538 548 := by
  apply leaf
  decide +kernel
private theorem head_528_548 : On (test 92) 528 548 := splitAt 538 head_528_538 head_538_548
private theorem head_548_558 : On (test 92) 548 558 := by
  apply leaf
  decide +kernel
private theorem head_558_569 : On (test 92) 558 569 := by
  apply leaf
  decide +kernel
private theorem head_548_569 : On (test 92) 548 569 := splitAt 558 head_548_558 head_558_569
private theorem head_528_569 : On (test 92) 528 569 := splitAt 548 head_528_548 head_548_569
private theorem head_488_569 : On (test 92) 488 569 := splitAt 528 head_488_528 head_528_569
private theorem head_569_579 : On (test 92) 569 579 := by
  apply leaf
  decide +kernel
private theorem head_579_589 : On (test 92) 579 589 := by
  apply leaf
  decide +kernel
private theorem head_569_589 : On (test 92) 569 589 := splitAt 579 head_569_579 head_579_589
private theorem head_589_599 : On (test 92) 589 599 := by
  apply leaf
  decide +kernel
private theorem head_599_610 : On (test 92) 599 610 := by
  apply leaf
  decide +kernel
private theorem head_589_610 : On (test 92) 589 610 := splitAt 599 head_589_599 head_599_610
private theorem head_569_610 : On (test 92) 569 610 := splitAt 589 head_569_589 head_589_610
private theorem head_610_620 : On (test 92) 610 620 := by
  apply leaf
  decide +kernel
private theorem head_620_630 : On (test 92) 620 630 := by
  apply leaf
  decide +kernel
private theorem head_610_630 : On (test 92) 610 630 := splitAt 620 head_610_620 head_620_630
private theorem head_630_640 : On (test 92) 630 640 := by
  apply leaf
  decide +kernel
private theorem head_640_651 : On (test 92) 640 651 := by
  apply leaf
  decide +kernel
private theorem head_630_651 : On (test 92) 630 651 := splitAt 640 head_630_640 head_640_651
private theorem head_610_651 : On (test 92) 610 651 := splitAt 630 head_610_630 head_630_651
private theorem head_569_651 : On (test 92) 569 651 := splitAt 610 head_569_610 head_610_651
private theorem head_488_651 : On (test 92) 488 651 := splitAt 569 head_488_569 head_569_651
private theorem head_325_651 : On (test 92) 325 651 := splitAt 488 head_325_488 head_488_651
private theorem head_0_651 : On (test 92) 0 651 := splitAt 325 head_0_325 head_325_651

theorem head (e : Nat) (a : 0 ≤ e) (b : e < 651) : (test 92) e = true :=
  head_0_651 e a b

private theorem mid92_651_662 : On (test 92) 651 662 := by
  apply leaf
  decide +kernel
private theorem mid92_662_673 : On (test 92) 662 673 := by
  apply leaf
  decide +kernel
private theorem mid92_651_673 : On (test 92) 651 673 := splitAt 662 mid92_651_662 mid92_662_673
private theorem mid92_673_684 : On (test 92) 673 684 := by
  apply leaf
  decide +kernel
private theorem mid92_684_696 : On (test 92) 684 696 := by
  apply leaf
  decide +kernel
private theorem mid92_673_696 : On (test 92) 673 696 := splitAt 684 mid92_673_684 mid92_684_696
private theorem mid92_651_696 : On (test 92) 651 696 := splitAt 673 mid92_651_673 mid92_673_696

theorem mid92 (e : Nat) (a : 651 ≤ e) (b : e < 696) : (test 92) e = true :=
  mid92_651_696 e a b

private theorem mid93_651_662 : On (test 93) 651 662 := by
  apply leaf
  decide +kernel
private theorem mid93_662_673 : On (test 93) 662 673 := by
  apply leaf
  decide +kernel
private theorem mid93_651_673 : On (test 93) 651 673 := splitAt 662 mid93_651_662 mid93_662_673
private theorem mid93_673_684 : On (test 93) 673 684 := by
  apply leaf
  decide +kernel
private theorem mid93_684_696 : On (test 93) 684 696 := by
  apply leaf
  decide +kernel
private theorem mid93_673_696 : On (test 93) 673 696 := splitAt 684 mid93_673_684 mid93_684_696
private theorem mid93_651_696 : On (test 93) 651 696 := splitAt 673 mid93_651_673 mid93_673_696

theorem mid93 (e : Nat) (a : 651 ≤ e) (b : e < 696) : (test 93) e = true :=
  mid93_651_696 e a b

private theorem mid94_651_662 : On (test 94) 651 662 := by
  apply leaf
  decide +kernel
private theorem mid94_662_673 : On (test 94) 662 673 := by
  apply leaf
  decide +kernel
private theorem mid94_651_673 : On (test 94) 651 673 := splitAt 662 mid94_651_662 mid94_662_673
private theorem mid94_673_684 : On (test 94) 673 684 := by
  apply leaf
  decide +kernel
private theorem mid94_684_696 : On (test 94) 684 696 := by
  apply leaf
  decide +kernel
private theorem mid94_673_696 : On (test 94) 673 696 := splitAt 684 mid94_673_684 mid94_684_696
private theorem mid94_651_696 : On (test 94) 651 696 := splitAt 673 mid94_651_673 mid94_673_696

theorem mid94 (e : Nat) (a : 651 ≤ e) (b : e < 696) : (test 94) e = true :=
  mid94_651_696 e a b

private theorem mid95_651_662 : On (test 95) 651 662 := by
  apply leaf
  decide +kernel
private theorem mid95_662_673 : On (test 95) 662 673 := by
  apply leaf
  decide +kernel
private theorem mid95_651_673 : On (test 95) 651 673 := splitAt 662 mid95_651_662 mid95_662_673
private theorem mid95_673_684 : On (test 95) 673 684 := by
  apply leaf
  decide +kernel
private theorem mid95_684_696 : On (test 95) 684 696 := by
  apply leaf
  decide +kernel
private theorem mid95_673_696 : On (test 95) 673 696 := splitAt 684 mid95_673_684 mid95_684_696
private theorem mid95_651_696 : On (test 95) 651 696 := splitAt 673 mid95_651_673 mid95_673_696

theorem mid95 (e : Nat) (a : 651 ≤ e) (b : e < 696) : (test 95) e = true :=
  mid95_651_696 e a b

private theorem mid96_651_662 : On (test 96) 651 662 := by
  apply leaf
  decide +kernel
private theorem mid96_662_673 : On (test 96) 662 673 := by
  apply leaf
  decide +kernel
private theorem mid96_651_673 : On (test 96) 651 673 := splitAt 662 mid96_651_662 mid96_662_673
private theorem mid96_673_684 : On (test 96) 673 684 := by
  apply leaf
  decide +kernel
private theorem mid96_684_696 : On (test 96) 684 696 := by
  apply leaf
  decide +kernel
private theorem mid96_673_696 : On (test 96) 673 696 := splitAt 684 mid96_673_684 mid96_684_696
private theorem mid96_651_696 : On (test 96) 651 696 := splitAt 673 mid96_651_673 mid96_673_696

theorem mid96 (e : Nat) (a : 651 ≤ e) (b : e < 696) : (test 96) e = true :=
  mid96_651_696 e a b

private theorem mid97_651_662 : On (test 97) 651 662 := by
  apply leaf
  decide +kernel
private theorem mid97_662_673 : On (test 97) 662 673 := by
  apply leaf
  decide +kernel
private theorem mid97_651_673 : On (test 97) 651 673 := splitAt 662 mid97_651_662 mid97_662_673
private theorem mid97_673_684 : On (test 97) 673 684 := by
  apply leaf
  decide +kernel
private theorem mid97_684_696 : On (test 97) 684 696 := by
  apply leaf
  decide +kernel
private theorem mid97_673_696 : On (test 97) 673 696 := splitAt 684 mid97_673_684 mid97_684_696
private theorem mid97_651_696 : On (test 97) 651 696 := splitAt 673 mid97_651_673 mid97_673_696

theorem mid97 (e : Nat) (a : 651 ≤ e) (b : e < 696) : (test 97) e = true :=
  mid97_651_696 e a b

private theorem mid98_651_662 : On (test 98) 651 662 := by
  apply leaf
  decide +kernel
private theorem mid98_662_673 : On (test 98) 662 673 := by
  apply leaf
  decide +kernel
private theorem mid98_651_673 : On (test 98) 651 673 := splitAt 662 mid98_651_662 mid98_662_673
private theorem mid98_673_684 : On (test 98) 673 684 := by
  apply leaf
  decide +kernel
private theorem mid98_684_696 : On (test 98) 684 696 := by
  apply leaf
  decide +kernel
private theorem mid98_673_696 : On (test 98) 673 696 := splitAt 684 mid98_673_684 mid98_684_696
private theorem mid98_651_696 : On (test 98) 651 696 := splitAt 673 mid98_651_673 mid98_673_696

theorem mid98 (e : Nat) (a : 651 ≤ e) (b : e < 696) : (test 98) e = true :=
  mid98_651_696 e a b

private theorem mid99_651_662 : On (test 99) 651 662 := by
  apply leaf
  decide +kernel
private theorem mid99_662_673 : On (test 99) 662 673 := by
  apply leaf
  decide +kernel
private theorem mid99_651_673 : On (test 99) 651 673 := splitAt 662 mid99_651_662 mid99_662_673
private theorem mid99_673_684 : On (test 99) 673 684 := by
  apply leaf
  decide +kernel
private theorem mid99_684_696 : On (test 99) 684 696 := by
  apply leaf
  decide +kernel
private theorem mid99_673_696 : On (test 99) 673 696 := splitAt 684 mid99_673_684 mid99_684_696
private theorem mid99_651_696 : On (test 99) 651 696 := splitAt 673 mid99_651_673 mid99_673_696

theorem mid99 (e : Nat) (a : 651 ≤ e) (b : e < 696) : (test 99) e = true :=
  mid99_651_696 e a b

theorem finite (j e : Nat) (a : 92 ≤ j) (b : j ≤ 99)
    (c : 651 ≤ e) (d : e < 696) : flags j e (quick 7 j (j+e)) = true := by
  have hh : j = 92 ∨ j = 93 ∨ j = 94 ∨ j = 95 ∨ j = 96 ∨ j = 97 ∨ j = 98 ∨ j = 99 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mid92 e c d
  · exact mid93 e c d
  · exact mid94 e c d
  · exact mid95 e c d
  · exact mid96 e c d
  · exact mid97 e c d
  · exact mid98 e c d
  · exact mid99 e c d

theorem early (e : Nat) (h : e < 651) :
    flags 92 e (quick 7 92 (92+e)) = true := head e (by omega) h

theorem lowerBlock : ∀ i : Fin 20, 94 < quick 7 73 (788 - i.val) := by decide +kernel

theorem data91 : quick 7 91 754 = 90 := by decide +kernel

end Taxicab.Review
