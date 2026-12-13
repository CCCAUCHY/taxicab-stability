import Taxicab.KernelData

/- Two-endpoint tests for the first and all solutions of multiplicity 41. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Taxicab.FortyOneData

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

def below (e : Nat) : Bool :=
  decide (quick 7 93 (93+e) < 41 ∨ 41 < quick 7 64 (64+e))

def above (e : Nat) : Bool :=
  if e=505 ∨ e=516 ∨ e=529 ∨ e=546 ∨ e=555 then
    decide (quick 7 78 (78+e) = 41 ∧ quick 7 93 (93+e) = 41)
  else
    decide (quick 7 93 (93+e) < 41 ∨ 41 < quick 7 78 (78+e))

theorem firstPair : quick 7 63 568 = 40 ∧ quick 7 64 569 = 41 ∧ quick 7 93 598 = 41 := by
  decide +kernel

theorem lastChange : quick 7 77 623 = 40 := by
  decide +kernel

private theorem below_0_7 : On below 0 7 := by
  apply leaf
  decide +kernel
private theorem below_7_15 : On below 7 15 := by
  apply leaf
  decide +kernel
private theorem below_15_23 : On below 15 23 := by
  apply leaf
  decide +kernel
private theorem below_23_31 : On below 23 31 := by
  apply leaf
  decide +kernel
private theorem below_31_39 : On below 31 39 := by
  apply leaf
  decide +kernel
private theorem below_39_47 : On below 39 47 := by
  apply leaf
  decide +kernel
private theorem below_47_55 : On below 47 55 := by
  apply leaf
  decide +kernel
private theorem below_55_63 : On below 55 63 := by
  apply leaf
  decide +kernel
private theorem below_63_70 : On below 63 70 := by
  apply leaf
  decide +kernel
private theorem below_70_78 : On below 70 78 := by
  apply leaf
  decide +kernel
private theorem below_78_86 : On below 78 86 := by
  apply leaf
  decide +kernel
private theorem below_86_94 : On below 86 94 := by
  apply leaf
  decide +kernel
private theorem below_94_102 : On below 94 102 := by
  apply leaf
  decide +kernel
private theorem below_102_110 : On below 102 110 := by
  apply leaf
  decide +kernel
private theorem below_110_118 : On below 110 118 := by
  apply leaf
  decide +kernel
private theorem below_118_126 : On below 118 126 := by
  apply leaf
  decide +kernel
private theorem below_126_133 : On below 126 133 := by
  apply leaf
  decide +kernel
private theorem below_133_141 : On below 133 141 := by
  apply leaf
  decide +kernel
private theorem below_141_149 : On below 141 149 := by
  apply leaf
  decide +kernel
private theorem below_149_157 : On below 149 157 := by
  apply leaf
  decide +kernel
private theorem below_157_165 : On below 157 165 := by
  apply leaf
  decide +kernel
private theorem below_165_173 : On below 165 173 := by
  apply leaf
  decide +kernel
private theorem below_173_181 : On below 173 181 := by
  apply leaf
  decide +kernel
private theorem below_181_189 : On below 181 189 := by
  apply leaf
  decide +kernel
private theorem below_189_196 : On below 189 196 := by
  apply leaf
  decide +kernel
private theorem below_196_204 : On below 196 204 := by
  apply leaf
  decide +kernel
private theorem below_204_212 : On below 204 212 := by
  apply leaf
  decide +kernel
private theorem below_212_220 : On below 212 220 := by
  apply leaf
  decide +kernel
private theorem below_220_228 : On below 220 228 := by
  apply leaf
  decide +kernel
private theorem below_228_236 : On below 228 236 := by
  apply leaf
  decide +kernel
private theorem below_236_244 : On below 236 244 := by
  apply leaf
  decide +kernel
private theorem below_244_252 : On below 244 252 := by
  apply leaf
  decide +kernel
private theorem below_252_259 : On below 252 259 := by
  apply leaf
  decide +kernel
private theorem below_259_267 : On below 259 267 := by
  apply leaf
  decide +kernel
private theorem below_267_275 : On below 267 275 := by
  apply leaf
  decide +kernel
private theorem below_275_283 : On below 275 283 := by
  apply leaf
  decide +kernel
private theorem below_283_291 : On below 283 291 := by
  apply leaf
  decide +kernel
private theorem below_291_299 : On below 291 299 := by
  apply leaf
  decide +kernel
private theorem below_299_307 : On below 299 307 := by
  apply leaf
  decide +kernel
private theorem below_307_315 : On below 307 315 := by
  apply leaf
  decide +kernel
private theorem below_315_322 : On below 315 322 := by
  apply leaf
  decide +kernel
private theorem below_322_330 : On below 322 330 := by
  apply leaf
  decide +kernel
private theorem below_330_338 : On below 330 338 := by
  apply leaf
  decide +kernel
private theorem below_338_346 : On below 338 346 := by
  apply leaf
  decide +kernel
private theorem below_346_354 : On below 346 354 := by
  apply leaf
  decide +kernel
private theorem below_354_362 : On below 354 362 := by
  apply leaf
  decide +kernel
private theorem below_362_370 : On below 362 370 := by
  apply leaf
  decide +kernel
private theorem below_370_378 : On below 370 378 := by
  apply leaf
  decide +kernel
private theorem below_378_385 : On below 378 385 := by
  apply leaf
  decide +kernel
private theorem below_385_393 : On below 385 393 := by
  apply leaf
  decide +kernel
private theorem below_393_401 : On below 393 401 := by
  apply leaf
  decide +kernel
private theorem below_401_409 : On below 401 409 := by
  apply leaf
  decide +kernel
private theorem below_409_417 : On below 409 417 := by
  apply leaf
  decide +kernel
private theorem below_417_425 : On below 417 425 := by
  apply leaf
  decide +kernel
private theorem below_425_433 : On below 425 433 := by
  apply leaf
  decide +kernel
private theorem below_433_441 : On below 433 441 := by
  apply leaf
  decide +kernel
private theorem below_441_449 : On below 441 449 := by
  apply leaf
  decide +kernel
private theorem below_449_457 : On below 449 457 := by
  apply leaf
  decide +kernel
private theorem below_457_465 : On below 457 465 := by
  apply leaf
  decide +kernel
private theorem below_465_473 : On below 465 473 := by
  apply leaf
  decide +kernel
private theorem below_473_481 : On below 473 481 := by
  apply leaf
  decide +kernel
private theorem below_481_489 : On below 481 489 := by
  apply leaf
  decide +kernel
private theorem below_489_497 : On below 489 497 := by
  apply leaf
  decide +kernel
private theorem below_497_505 : On below 497 505 := by
  apply leaf
  decide +kernel

theorem belowAll : ∀ e, 0 ≤ e → e < 505 → below e = true :=
  (splitAt 252 (splitAt 126 (splitAt 63 (splitAt 31 (splitAt 15 (splitAt 7 below_0_7 below_7_15) (splitAt 23 below_15_23 below_23_31)) (splitAt 47 (splitAt 39 below_31_39 below_39_47) (splitAt 55 below_47_55 below_55_63))) (splitAt 94 (splitAt 78 (splitAt 70 below_63_70 below_70_78) (splitAt 86 below_78_86 below_86_94)) (splitAt 110 (splitAt 102 below_94_102 below_102_110) (splitAt 118 below_110_118 below_118_126)))) (splitAt 189 (splitAt 157 (splitAt 141 (splitAt 133 below_126_133 below_133_141) (splitAt 149 below_141_149 below_149_157)) (splitAt 173 (splitAt 165 below_157_165 below_165_173) (splitAt 181 below_173_181 below_181_189))) (splitAt 220 (splitAt 204 (splitAt 196 below_189_196 below_196_204) (splitAt 212 below_204_212 below_212_220)) (splitAt 236 (splitAt 228 below_220_228 below_228_236) (splitAt 244 below_236_244 below_244_252))))) (splitAt 378 (splitAt 315 (splitAt 283 (splitAt 267 (splitAt 259 below_252_259 below_259_267) (splitAt 275 below_267_275 below_275_283)) (splitAt 299 (splitAt 291 below_283_291 below_291_299) (splitAt 307 below_299_307 below_307_315))) (splitAt 346 (splitAt 330 (splitAt 322 below_315_322 below_322_330) (splitAt 338 below_330_338 below_338_346)) (splitAt 362 (splitAt 354 below_346_354 below_354_362) (splitAt 370 below_362_370 below_370_378)))) (splitAt 441 (splitAt 409 (splitAt 393 (splitAt 385 below_378_385 below_385_393) (splitAt 401 below_393_401 below_401_409)) (splitAt 425 (splitAt 417 below_409_417 below_417_425) (splitAt 433 below_425_433 below_433_441))) (splitAt 473 (splitAt 457 (splitAt 449 below_441_449 below_449_457) (splitAt 465 below_457_465 below_465_473)) (splitAt 489 (splitAt 481 below_473_481 below_481_489) (splitAt 497 below_489_497 below_497_505))))))

private theorem above_505_514 : On above 505 514 := by
  apply leaf
  decide +kernel
private theorem above_514_523 : On above 514 523 := by
  apply leaf
  decide +kernel
private theorem above_523_532 : On above 523 532 := by
  apply leaf
  decide +kernel
private theorem above_532_541 : On above 532 541 := by
  apply leaf
  decide +kernel
private theorem above_541_550 : On above 541 550 := by
  apply leaf
  decide +kernel
private theorem above_550_559 : On above 550 559 := by
  apply leaf
  decide +kernel
private theorem above_559_568 : On above 559 568 := by
  apply leaf
  decide +kernel
private theorem above_568_578 : On above 568 578 := by
  apply leaf
  decide +kernel
private theorem above_578_587 : On above 578 587 := by
  apply leaf
  decide +kernel
private theorem above_587_596 : On above 587 596 := by
  apply leaf
  decide +kernel
private theorem above_596_605 : On above 596 605 := by
  apply leaf
  decide +kernel
private theorem above_605_615 : On above 605 615 := by
  apply leaf
  decide +kernel
private theorem above_615_624 : On above 615 624 := by
  apply leaf
  decide +kernel
private theorem above_624_633 : On above 624 633 := by
  apply leaf
  decide +kernel
private theorem above_633_642 : On above 633 642 := by
  apply leaf
  decide +kernel
private theorem above_642_652 : On above 642 652 := by
  apply leaf
  decide +kernel

theorem aboveAll : ∀ e, 505 ≤ e → e < 652 → above e = true :=
  (splitAt 578 (splitAt 541 (splitAt 523 (splitAt 514 above_505_514 above_514_523) (splitAt 532 above_523_532 above_532_541)) (splitAt 559 (splitAt 550 above_541_550 above_550_559) (splitAt 568 above_559_568 above_568_578))) (splitAt 615 (splitAt 596 (splitAt 587 above_578_587 above_587_596) (splitAt 605 above_596_605 above_605_615)) (splitAt 633 (splitAt 624 above_615_624 above_624_633) (splitAt 642 above_633_642 above_642_652))))

end Taxicab.FortyOneData
