import Taxicab.KernelData

/- Arithmetic certificates for isolated absent lengths.
   The tests are made in the kernel. Each interval is half open. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Taxicab.Isolated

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

private theorem no55_392_403 : On (fun e => quick 7 55 (55+e) != 90) 392 403 := by
  apply leaf
  decide +kernel
private theorem no55_403_415 : On (fun e => quick 7 55 (55+e) != 90) 403 415 := by
  apply leaf
  decide +kernel
private theorem no55_392_415 : On (fun e => quick 7 55 (55+e) != 90) 392 415 := splitAt 403 no55_392_403 no55_403_415
private theorem no55_415_426 : On (fun e => quick 7 55 (55+e) != 90) 415 426 := by
  apply leaf
  decide +kernel
private theorem no55_426_438 : On (fun e => quick 7 55 (55+e) != 90) 426 438 := by
  apply leaf
  decide +kernel
private theorem no55_415_438 : On (fun e => quick 7 55 (55+e) != 90) 415 438 := splitAt 426 no55_415_426 no55_426_438
private theorem no55_392_438 : On (fun e => quick 7 55 (55+e) != 90) 392 438 := splitAt 415 no55_392_415 no55_415_438
private theorem no55_438_449 : On (fun e => quick 7 55 (55+e) != 90) 438 449 := by
  apply leaf
  decide +kernel
private theorem no55_449_461 : On (fun e => quick 7 55 (55+e) != 90) 449 461 := by
  apply leaf
  decide +kernel
private theorem no55_438_461 : On (fun e => quick 7 55 (55+e) != 90) 438 461 := splitAt 449 no55_438_449 no55_449_461
private theorem no55_461_473 : On (fun e => quick 7 55 (55+e) != 90) 461 473 := by
  apply leaf
  decide +kernel
private theorem no55_473_485 : On (fun e => quick 7 55 (55+e) != 90) 473 485 := by
  apply leaf
  decide +kernel
private theorem no55_461_485 : On (fun e => quick 7 55 (55+e) != 90) 461 485 := splitAt 473 no55_461_473 no55_473_485
private theorem no55_438_485 : On (fun e => quick 7 55 (55+e) != 90) 438 485 := splitAt 461 no55_438_461 no55_461_485
private theorem no55_392_485 : On (fun e => quick 7 55 (55+e) != 90) 392 485 := splitAt 438 no55_392_438 no55_438_485
private theorem no55_485_496 : On (fun e => quick 7 55 (55+e) != 90) 485 496 := by
  apply leaf
  decide +kernel
private theorem no55_496_508 : On (fun e => quick 7 55 (55+e) != 90) 496 508 := by
  apply leaf
  decide +kernel
private theorem no55_485_508 : On (fun e => quick 7 55 (55+e) != 90) 485 508 := splitAt 496 no55_485_496 no55_496_508
private theorem no55_508_520 : On (fun e => quick 7 55 (55+e) != 90) 508 520 := by
  apply leaf
  decide +kernel
private theorem no55_520_532 : On (fun e => quick 7 55 (55+e) != 90) 520 532 := by
  apply leaf
  decide +kernel
private theorem no55_508_532 : On (fun e => quick 7 55 (55+e) != 90) 508 532 := splitAt 520 no55_508_520 no55_520_532
private theorem no55_485_532 : On (fun e => quick 7 55 (55+e) != 90) 485 532 := splitAt 508 no55_485_508 no55_508_532
private theorem no55_532_543 : On (fun e => quick 7 55 (55+e) != 90) 532 543 := by
  apply leaf
  decide +kernel
private theorem no55_543_555 : On (fun e => quick 7 55 (55+e) != 90) 543 555 := by
  apply leaf
  decide +kernel
private theorem no55_532_555 : On (fun e => quick 7 55 (55+e) != 90) 532 555 := splitAt 543 no55_532_543 no55_543_555
private theorem no55_555_567 : On (fun e => quick 7 55 (55+e) != 90) 555 567 := by
  apply leaf
  decide +kernel
private theorem no55_567_579 : On (fun e => quick 7 55 (55+e) != 90) 567 579 := by
  apply leaf
  decide +kernel
private theorem no55_555_579 : On (fun e => quick 7 55 (55+e) != 90) 555 579 := splitAt 567 no55_555_567 no55_567_579
private theorem no55_532_579 : On (fun e => quick 7 55 (55+e) != 90) 532 579 := splitAt 555 no55_532_555 no55_555_579
private theorem no55_485_579 : On (fun e => quick 7 55 (55+e) != 90) 485 579 := splitAt 532 no55_485_532 no55_532_579
private theorem no55_392_579 : On (fun e => quick 7 55 (55+e) != 90) 392 579 := splitAt 485 no55_392_485 no55_485_579
private theorem no55_579_590 : On (fun e => quick 7 55 (55+e) != 90) 579 590 := by
  apply leaf
  decide +kernel
private theorem no55_590_602 : On (fun e => quick 7 55 (55+e) != 90) 590 602 := by
  apply leaf
  decide +kernel
private theorem no55_579_602 : On (fun e => quick 7 55 (55+e) != 90) 579 602 := splitAt 590 no55_579_590 no55_590_602
private theorem no55_602_614 : On (fun e => quick 7 55 (55+e) != 90) 602 614 := by
  apply leaf
  decide +kernel
private theorem no55_614_626 : On (fun e => quick 7 55 (55+e) != 90) 614 626 := by
  apply leaf
  decide +kernel
private theorem no55_602_626 : On (fun e => quick 7 55 (55+e) != 90) 602 626 := splitAt 614 no55_602_614 no55_614_626
private theorem no55_579_626 : On (fun e => quick 7 55 (55+e) != 90) 579 626 := splitAt 602 no55_579_602 no55_602_626
private theorem no55_626_637 : On (fun e => quick 7 55 (55+e) != 90) 626 637 := by
  apply leaf
  decide +kernel
private theorem no55_637_649 : On (fun e => quick 7 55 (55+e) != 90) 637 649 := by
  apply leaf
  decide +kernel
private theorem no55_626_649 : On (fun e => quick 7 55 (55+e) != 90) 626 649 := splitAt 637 no55_626_637 no55_637_649
private theorem no55_649_661 : On (fun e => quick 7 55 (55+e) != 90) 649 661 := by
  apply leaf
  decide +kernel
private theorem no55_661_673 : On (fun e => quick 7 55 (55+e) != 90) 661 673 := by
  apply leaf
  decide +kernel
private theorem no55_649_673 : On (fun e => quick 7 55 (55+e) != 90) 649 673 := splitAt 661 no55_649_661 no55_661_673
private theorem no55_626_673 : On (fun e => quick 7 55 (55+e) != 90) 626 673 := splitAt 649 no55_626_649 no55_649_673
private theorem no55_579_673 : On (fun e => quick 7 55 (55+e) != 90) 579 673 := splitAt 626 no55_579_626 no55_626_673
private theorem no55_673_684 : On (fun e => quick 7 55 (55+e) != 90) 673 684 := by
  apply leaf
  decide +kernel
private theorem no55_684_696 : On (fun e => quick 7 55 (55+e) != 90) 684 696 := by
  apply leaf
  decide +kernel
private theorem no55_673_696 : On (fun e => quick 7 55 (55+e) != 90) 673 696 := splitAt 684 no55_673_684 no55_684_696
private theorem no55_696_708 : On (fun e => quick 7 55 (55+e) != 90) 696 708 := by
  apply leaf
  decide +kernel
private theorem no55_708_720 : On (fun e => quick 7 55 (55+e) != 90) 708 720 := by
  apply leaf
  decide +kernel
private theorem no55_696_720 : On (fun e => quick 7 55 (55+e) != 90) 696 720 := splitAt 708 no55_696_708 no55_708_720
private theorem no55_673_720 : On (fun e => quick 7 55 (55+e) != 90) 673 720 := splitAt 696 no55_673_696 no55_696_720
private theorem no55_720_731 : On (fun e => quick 7 55 (55+e) != 90) 720 731 := by
  apply leaf
  decide +kernel
private theorem no55_731_743 : On (fun e => quick 7 55 (55+e) != 90) 731 743 := by
  apply leaf
  decide +kernel
private theorem no55_720_743 : On (fun e => quick 7 55 (55+e) != 90) 720 743 := splitAt 731 no55_720_731 no55_731_743
private theorem no55_743_755 : On (fun e => quick 7 55 (55+e) != 90) 743 755 := by
  apply leaf
  decide +kernel
private theorem no55_755_767 : On (fun e => quick 7 55 (55+e) != 90) 755 767 := by
  apply leaf
  decide +kernel
private theorem no55_743_767 : On (fun e => quick 7 55 (55+e) != 90) 743 767 := splitAt 755 no55_743_755 no55_755_767
private theorem no55_720_767 : On (fun e => quick 7 55 (55+e) != 90) 720 767 := splitAt 743 no55_720_743 no55_743_767
private theorem no55_673_767 : On (fun e => quick 7 55 (55+e) != 90) 673 767 := splitAt 720 no55_673_720 no55_720_767
private theorem no55_579_767 : On (fun e => quick 7 55 (55+e) != 90) 579 767 := splitAt 673 no55_579_673 no55_673_767
private theorem no55_392_767 : On (fun e => quick 7 55 (55+e) != 90) 392 767 := splitAt 579 no55_392_579 no55_579_767

theorem no55 (e : Nat) (a : 392 ≤ e) (b : e < 767) : (fun e => quick 7 55 (55+e) != 90) e = true :=
  no55_392_767 e a b


theorem block55 : ∀ i : Fin 20, 90 < quick 7 36 (822-i.val) := by decide +kernel

private theorem no66_469_476 : On (fun e => quick 7 66 (66+e) != 90) 469 476 := by
  apply leaf
  decide +kernel
private theorem no66_476_484 : On (fun e => quick 7 66 (66+e) != 90) 476 484 := by
  apply leaf
  decide +kernel
private theorem no66_469_484 : On (fun e => quick 7 66 (66+e) != 90) 469 484 := splitAt 476 no66_469_476 no66_476_484
private theorem no66_484_492 : On (fun e => quick 7 66 (66+e) != 90) 484 492 := by
  apply leaf
  decide +kernel
private theorem no66_492_500 : On (fun e => quick 7 66 (66+e) != 90) 492 500 := by
  apply leaf
  decide +kernel
private theorem no66_484_500 : On (fun e => quick 7 66 (66+e) != 90) 484 500 := splitAt 492 no66_484_492 no66_492_500
private theorem no66_469_500 : On (fun e => quick 7 66 (66+e) != 90) 469 500 := splitAt 484 no66_469_484 no66_484_500
private theorem no66_500_508 : On (fun e => quick 7 66 (66+e) != 90) 500 508 := by
  apply leaf
  decide +kernel
private theorem no66_508_516 : On (fun e => quick 7 66 (66+e) != 90) 508 516 := by
  apply leaf
  decide +kernel
private theorem no66_500_516 : On (fun e => quick 7 66 (66+e) != 90) 500 516 := splitAt 508 no66_500_508 no66_508_516
private theorem no66_516_524 : On (fun e => quick 7 66 (66+e) != 90) 516 524 := by
  apply leaf
  decide +kernel
private theorem no66_524_532 : On (fun e => quick 7 66 (66+e) != 90) 524 532 := by
  apply leaf
  decide +kernel
private theorem no66_516_532 : On (fun e => quick 7 66 (66+e) != 90) 516 532 := splitAt 524 no66_516_524 no66_524_532
private theorem no66_500_532 : On (fun e => quick 7 66 (66+e) != 90) 500 532 := splitAt 516 no66_500_516 no66_516_532
private theorem no66_469_532 : On (fun e => quick 7 66 (66+e) != 90) 469 532 := splitAt 500 no66_469_500 no66_500_532
private theorem no66_532_539 : On (fun e => quick 7 66 (66+e) != 90) 532 539 := by
  apply leaf
  decide +kernel
private theorem no66_539_547 : On (fun e => quick 7 66 (66+e) != 90) 539 547 := by
  apply leaf
  decide +kernel
private theorem no66_532_547 : On (fun e => quick 7 66 (66+e) != 90) 532 547 := splitAt 539 no66_532_539 no66_539_547
private theorem no66_547_555 : On (fun e => quick 7 66 (66+e) != 90) 547 555 := by
  apply leaf
  decide +kernel
private theorem no66_555_563 : On (fun e => quick 7 66 (66+e) != 90) 555 563 := by
  apply leaf
  decide +kernel
private theorem no66_547_563 : On (fun e => quick 7 66 (66+e) != 90) 547 563 := splitAt 555 no66_547_555 no66_555_563
private theorem no66_532_563 : On (fun e => quick 7 66 (66+e) != 90) 532 563 := splitAt 547 no66_532_547 no66_547_563
private theorem no66_563_571 : On (fun e => quick 7 66 (66+e) != 90) 563 571 := by
  apply leaf
  decide +kernel
private theorem no66_571_579 : On (fun e => quick 7 66 (66+e) != 90) 571 579 := by
  apply leaf
  decide +kernel
private theorem no66_563_579 : On (fun e => quick 7 66 (66+e) != 90) 563 579 := splitAt 571 no66_563_571 no66_571_579
private theorem no66_579_587 : On (fun e => quick 7 66 (66+e) != 90) 579 587 := by
  apply leaf
  decide +kernel
private theorem no66_587_595 : On (fun e => quick 7 66 (66+e) != 90) 587 595 := by
  apply leaf
  decide +kernel
private theorem no66_579_595 : On (fun e => quick 7 66 (66+e) != 90) 579 595 := splitAt 587 no66_579_587 no66_587_595
private theorem no66_563_595 : On (fun e => quick 7 66 (66+e) != 90) 563 595 := splitAt 579 no66_563_579 no66_579_595
private theorem no66_532_595 : On (fun e => quick 7 66 (66+e) != 90) 532 595 := splitAt 563 no66_532_563 no66_563_595
private theorem no66_469_595 : On (fun e => quick 7 66 (66+e) != 90) 469 595 := splitAt 532 no66_469_532 no66_532_595
private theorem no66_595_602 : On (fun e => quick 7 66 (66+e) != 90) 595 602 := by
  apply leaf
  decide +kernel
private theorem no66_602_610 : On (fun e => quick 7 66 (66+e) != 90) 602 610 := by
  apply leaf
  decide +kernel
private theorem no66_595_610 : On (fun e => quick 7 66 (66+e) != 90) 595 610 := splitAt 602 no66_595_602 no66_602_610
private theorem no66_610_618 : On (fun e => quick 7 66 (66+e) != 90) 610 618 := by
  apply leaf
  decide +kernel
private theorem no66_618_626 : On (fun e => quick 7 66 (66+e) != 90) 618 626 := by
  apply leaf
  decide +kernel
private theorem no66_610_626 : On (fun e => quick 7 66 (66+e) != 90) 610 626 := splitAt 618 no66_610_618 no66_618_626
private theorem no66_595_626 : On (fun e => quick 7 66 (66+e) != 90) 595 626 := splitAt 610 no66_595_610 no66_610_626
private theorem no66_626_634 : On (fun e => quick 7 66 (66+e) != 90) 626 634 := by
  apply leaf
  decide +kernel
private theorem no66_634_642 : On (fun e => quick 7 66 (66+e) != 90) 634 642 := by
  apply leaf
  decide +kernel
private theorem no66_626_642 : On (fun e => quick 7 66 (66+e) != 90) 626 642 := splitAt 634 no66_626_634 no66_634_642
private theorem no66_642_650 : On (fun e => quick 7 66 (66+e) != 90) 642 650 := by
  apply leaf
  decide +kernel
private theorem no66_650_658 : On (fun e => quick 7 66 (66+e) != 90) 650 658 := by
  apply leaf
  decide +kernel
private theorem no66_642_658 : On (fun e => quick 7 66 (66+e) != 90) 642 658 := splitAt 650 no66_642_650 no66_650_658
private theorem no66_626_658 : On (fun e => quick 7 66 (66+e) != 90) 626 658 := splitAt 642 no66_626_642 no66_642_658
private theorem no66_595_658 : On (fun e => quick 7 66 (66+e) != 90) 595 658 := splitAt 626 no66_595_626 no66_626_658
private theorem no66_658_666 : On (fun e => quick 7 66 (66+e) != 90) 658 666 := by
  apply leaf
  decide +kernel
private theorem no66_666_674 : On (fun e => quick 7 66 (66+e) != 90) 666 674 := by
  apply leaf
  decide +kernel
private theorem no66_658_674 : On (fun e => quick 7 66 (66+e) != 90) 658 674 := splitAt 666 no66_658_666 no66_666_674
private theorem no66_674_682 : On (fun e => quick 7 66 (66+e) != 90) 674 682 := by
  apply leaf
  decide +kernel
private theorem no66_682_690 : On (fun e => quick 7 66 (66+e) != 90) 682 690 := by
  apply leaf
  decide +kernel
private theorem no66_674_690 : On (fun e => quick 7 66 (66+e) != 90) 674 690 := splitAt 682 no66_674_682 no66_682_690
private theorem no66_658_690 : On (fun e => quick 7 66 (66+e) != 90) 658 690 := splitAt 674 no66_658_674 no66_674_690
private theorem no66_690_698 : On (fun e => quick 7 66 (66+e) != 90) 690 698 := by
  apply leaf
  decide +kernel
private theorem no66_698_706 : On (fun e => quick 7 66 (66+e) != 90) 698 706 := by
  apply leaf
  decide +kernel
private theorem no66_690_706 : On (fun e => quick 7 66 (66+e) != 90) 690 706 := splitAt 698 no66_690_698 no66_698_706
private theorem no66_706_714 : On (fun e => quick 7 66 (66+e) != 90) 706 714 := by
  apply leaf
  decide +kernel
private theorem no66_714_722 : On (fun e => quick 7 66 (66+e) != 90) 714 722 := by
  apply leaf
  decide +kernel
private theorem no66_706_722 : On (fun e => quick 7 66 (66+e) != 90) 706 722 := splitAt 714 no66_706_714 no66_714_722
private theorem no66_690_722 : On (fun e => quick 7 66 (66+e) != 90) 690 722 := splitAt 706 no66_690_706 no66_706_722
private theorem no66_658_722 : On (fun e => quick 7 66 (66+e) != 90) 658 722 := splitAt 690 no66_658_690 no66_690_722
private theorem no66_595_722 : On (fun e => quick 7 66 (66+e) != 90) 595 722 := splitAt 658 no66_595_658 no66_658_722
private theorem no66_469_722 : On (fun e => quick 7 66 (66+e) != 90) 469 722 := splitAt 595 no66_469_595 no66_595_722

theorem no66 (e : Nat) (a : 469 ≤ e) (b : e < 722) : (fun e => quick 7 66 (66+e) != 90) e = true :=
  no66_469_722 e a b


theorem block66 : ∀ i : Fin 20, 90 < quick 7 47 (788-i.val) := by decide +kernel

private theorem no61_434_443 : On (fun e => quick 7 61 (61+e) != 94) 434 443 := by
  apply leaf
  decide +kernel
private theorem no61_443_453 : On (fun e => quick 7 61 (61+e) != 94) 443 453 := by
  apply leaf
  decide +kernel
private theorem no61_434_453 : On (fun e => quick 7 61 (61+e) != 94) 434 453 := splitAt 443 no61_434_443 no61_443_453
private theorem no61_453_463 : On (fun e => quick 7 61 (61+e) != 94) 453 463 := by
  apply leaf
  decide +kernel
private theorem no61_463_473 : On (fun e => quick 7 61 (61+e) != 94) 463 473 := by
  apply leaf
  decide +kernel
private theorem no61_453_473 : On (fun e => quick 7 61 (61+e) != 94) 453 473 := splitAt 463 no61_453_463 no61_463_473
private theorem no61_434_473 : On (fun e => quick 7 61 (61+e) != 94) 434 473 := splitAt 453 no61_434_453 no61_453_473
private theorem no61_473_482 : On (fun e => quick 7 61 (61+e) != 94) 473 482 := by
  apply leaf
  decide +kernel
private theorem no61_482_492 : On (fun e => quick 7 61 (61+e) != 94) 482 492 := by
  apply leaf
  decide +kernel
private theorem no61_473_492 : On (fun e => quick 7 61 (61+e) != 94) 473 492 := splitAt 482 no61_473_482 no61_482_492
private theorem no61_492_502 : On (fun e => quick 7 61 (61+e) != 94) 492 502 := by
  apply leaf
  decide +kernel
private theorem no61_502_512 : On (fun e => quick 7 61 (61+e) != 94) 502 512 := by
  apply leaf
  decide +kernel
private theorem no61_492_512 : On (fun e => quick 7 61 (61+e) != 94) 492 512 := splitAt 502 no61_492_502 no61_502_512
private theorem no61_473_512 : On (fun e => quick 7 61 (61+e) != 94) 473 512 := splitAt 492 no61_473_492 no61_492_512
private theorem no61_434_512 : On (fun e => quick 7 61 (61+e) != 94) 434 512 := splitAt 473 no61_434_473 no61_473_512
private theorem no61_512_521 : On (fun e => quick 7 61 (61+e) != 94) 512 521 := by
  apply leaf
  decide +kernel
private theorem no61_521_531 : On (fun e => quick 7 61 (61+e) != 94) 521 531 := by
  apply leaf
  decide +kernel
private theorem no61_512_531 : On (fun e => quick 7 61 (61+e) != 94) 512 531 := splitAt 521 no61_512_521 no61_521_531
private theorem no61_531_541 : On (fun e => quick 7 61 (61+e) != 94) 531 541 := by
  apply leaf
  decide +kernel
private theorem no61_541_551 : On (fun e => quick 7 61 (61+e) != 94) 541 551 := by
  apply leaf
  decide +kernel
private theorem no61_531_551 : On (fun e => quick 7 61 (61+e) != 94) 531 551 := splitAt 541 no61_531_541 no61_541_551
private theorem no61_512_551 : On (fun e => quick 7 61 (61+e) != 94) 512 551 := splitAt 531 no61_512_531 no61_531_551
private theorem no61_551_561 : On (fun e => quick 7 61 (61+e) != 94) 551 561 := by
  apply leaf
  decide +kernel
private theorem no61_561_571 : On (fun e => quick 7 61 (61+e) != 94) 561 571 := by
  apply leaf
  decide +kernel
private theorem no61_551_571 : On (fun e => quick 7 61 (61+e) != 94) 551 571 := splitAt 561 no61_551_561 no61_561_571
private theorem no61_571_581 : On (fun e => quick 7 61 (61+e) != 94) 571 581 := by
  apply leaf
  decide +kernel
private theorem no61_581_591 : On (fun e => quick 7 61 (61+e) != 94) 581 591 := by
  apply leaf
  decide +kernel
private theorem no61_571_591 : On (fun e => quick 7 61 (61+e) != 94) 571 591 := splitAt 581 no61_571_581 no61_581_591
private theorem no61_551_591 : On (fun e => quick 7 61 (61+e) != 94) 551 591 := splitAt 571 no61_551_571 no61_571_591
private theorem no61_512_591 : On (fun e => quick 7 61 (61+e) != 94) 512 591 := splitAt 551 no61_512_551 no61_551_591
private theorem no61_434_591 : On (fun e => quick 7 61 (61+e) != 94) 434 591 := splitAt 512 no61_434_512 no61_512_591
private theorem no61_591_600 : On (fun e => quick 7 61 (61+e) != 94) 591 600 := by
  apply leaf
  decide +kernel
private theorem no61_600_610 : On (fun e => quick 7 61 (61+e) != 94) 600 610 := by
  apply leaf
  decide +kernel
private theorem no61_591_610 : On (fun e => quick 7 61 (61+e) != 94) 591 610 := splitAt 600 no61_591_600 no61_600_610
private theorem no61_610_620 : On (fun e => quick 7 61 (61+e) != 94) 610 620 := by
  apply leaf
  decide +kernel
private theorem no61_620_630 : On (fun e => quick 7 61 (61+e) != 94) 620 630 := by
  apply leaf
  decide +kernel
private theorem no61_610_630 : On (fun e => quick 7 61 (61+e) != 94) 610 630 := splitAt 620 no61_610_620 no61_620_630
private theorem no61_591_630 : On (fun e => quick 7 61 (61+e) != 94) 591 630 := splitAt 610 no61_591_610 no61_610_630
private theorem no61_630_639 : On (fun e => quick 7 61 (61+e) != 94) 630 639 := by
  apply leaf
  decide +kernel
private theorem no61_639_649 : On (fun e => quick 7 61 (61+e) != 94) 639 649 := by
  apply leaf
  decide +kernel
private theorem no61_630_649 : On (fun e => quick 7 61 (61+e) != 94) 630 649 := splitAt 639 no61_630_639 no61_639_649
private theorem no61_649_659 : On (fun e => quick 7 61 (61+e) != 94) 649 659 := by
  apply leaf
  decide +kernel
private theorem no61_659_669 : On (fun e => quick 7 61 (61+e) != 94) 659 669 := by
  apply leaf
  decide +kernel
private theorem no61_649_669 : On (fun e => quick 7 61 (61+e) != 94) 649 669 := splitAt 659 no61_649_659 no61_659_669
private theorem no61_630_669 : On (fun e => quick 7 61 (61+e) != 94) 630 669 := splitAt 649 no61_630_649 no61_649_669
private theorem no61_591_669 : On (fun e => quick 7 61 (61+e) != 94) 591 669 := splitAt 630 no61_591_630 no61_630_669
private theorem no61_669_678 : On (fun e => quick 7 61 (61+e) != 94) 669 678 := by
  apply leaf
  decide +kernel
private theorem no61_678_688 : On (fun e => quick 7 61 (61+e) != 94) 678 688 := by
  apply leaf
  decide +kernel
private theorem no61_669_688 : On (fun e => quick 7 61 (61+e) != 94) 669 688 := splitAt 678 no61_669_678 no61_678_688
private theorem no61_688_698 : On (fun e => quick 7 61 (61+e) != 94) 688 698 := by
  apply leaf
  decide +kernel
private theorem no61_698_708 : On (fun e => quick 7 61 (61+e) != 94) 698 708 := by
  apply leaf
  decide +kernel
private theorem no61_688_708 : On (fun e => quick 7 61 (61+e) != 94) 688 708 := splitAt 698 no61_688_698 no61_698_708
private theorem no61_669_708 : On (fun e => quick 7 61 (61+e) != 94) 669 708 := splitAt 688 no61_669_688 no61_688_708
private theorem no61_708_718 : On (fun e => quick 7 61 (61+e) != 94) 708 718 := by
  apply leaf
  decide +kernel
private theorem no61_718_728 : On (fun e => quick 7 61 (61+e) != 94) 718 728 := by
  apply leaf
  decide +kernel
private theorem no61_708_728 : On (fun e => quick 7 61 (61+e) != 94) 708 728 := splitAt 718 no61_708_718 no61_718_728
private theorem no61_728_738 : On (fun e => quick 7 61 (61+e) != 94) 728 738 := by
  apply leaf
  decide +kernel
private theorem no61_738_748 : On (fun e => quick 7 61 (61+e) != 94) 738 748 := by
  apply leaf
  decide +kernel
private theorem no61_728_748 : On (fun e => quick 7 61 (61+e) != 94) 728 748 := splitAt 738 no61_728_738 no61_738_748
private theorem no61_708_748 : On (fun e => quick 7 61 (61+e) != 94) 708 748 := splitAt 728 no61_708_728 no61_728_748
private theorem no61_669_748 : On (fun e => quick 7 61 (61+e) != 94) 669 748 := splitAt 708 no61_669_708 no61_708_748
private theorem no61_591_748 : On (fun e => quick 7 61 (61+e) != 94) 591 748 := splitAt 669 no61_591_669 no61_669_748
private theorem no61_434_748 : On (fun e => quick 7 61 (61+e) != 94) 434 748 := splitAt 591 no61_434_591 no61_591_748

theorem no61 (e : Nat) (a : 434 ≤ e) (b : e < 748) : (fun e => quick 7 61 (61+e) != 94) e = true :=
  no61_434_748 e a b


theorem block61 : ∀ i : Fin 20, 94 < quick 7 42 (809-i.val) := by decide +kernel

private theorem no35_252_260 : On (fun e => quick 7 35 (35+e) != 94) 252 260 := by
  apply leaf
  decide +kernel
private theorem no35_260_269 : On (fun e => quick 7 35 (35+e) != 94) 260 269 := by
  apply leaf
  decide +kernel
private theorem no35_252_269 : On (fun e => quick 7 35 (35+e) != 94) 252 269 := splitAt 260 no35_252_260 no35_260_269
private theorem no35_269_277 : On (fun e => quick 7 35 (35+e) != 94) 269 277 := by
  apply leaf
  decide +kernel
private theorem no35_277_286 : On (fun e => quick 7 35 (35+e) != 94) 277 286 := by
  apply leaf
  decide +kernel
private theorem no35_269_286 : On (fun e => quick 7 35 (35+e) != 94) 269 286 := splitAt 277 no35_269_277 no35_277_286
private theorem no35_252_286 : On (fun e => quick 7 35 (35+e) != 94) 252 286 := splitAt 269 no35_252_269 no35_269_286
private theorem no35_286_294 : On (fun e => quick 7 35 (35+e) != 94) 286 294 := by
  apply leaf
  decide +kernel
private theorem no35_294_303 : On (fun e => quick 7 35 (35+e) != 94) 294 303 := by
  apply leaf
  decide +kernel
private theorem no35_286_303 : On (fun e => quick 7 35 (35+e) != 94) 286 303 := splitAt 294 no35_286_294 no35_294_303
private theorem no35_303_312 : On (fun e => quick 7 35 (35+e) != 94) 303 312 := by
  apply leaf
  decide +kernel
private theorem no35_312_321 : On (fun e => quick 7 35 (35+e) != 94) 312 321 := by
  apply leaf
  decide +kernel
private theorem no35_303_321 : On (fun e => quick 7 35 (35+e) != 94) 303 321 := splitAt 312 no35_303_312 no35_312_321
private theorem no35_286_321 : On (fun e => quick 7 35 (35+e) != 94) 286 321 := splitAt 303 no35_286_303 no35_303_321
private theorem no35_252_321 : On (fun e => quick 7 35 (35+e) != 94) 252 321 := splitAt 286 no35_252_286 no35_286_321
private theorem no35_321_329 : On (fun e => quick 7 35 (35+e) != 94) 321 329 := by
  apply leaf
  decide +kernel
private theorem no35_329_338 : On (fun e => quick 7 35 (35+e) != 94) 329 338 := by
  apply leaf
  decide +kernel
private theorem no35_321_338 : On (fun e => quick 7 35 (35+e) != 94) 321 338 := splitAt 329 no35_321_329 no35_329_338
private theorem no35_338_346 : On (fun e => quick 7 35 (35+e) != 94) 338 346 := by
  apply leaf
  decide +kernel
private theorem no35_346_355 : On (fun e => quick 7 35 (35+e) != 94) 346 355 := by
  apply leaf
  decide +kernel
private theorem no35_338_355 : On (fun e => quick 7 35 (35+e) != 94) 338 355 := splitAt 346 no35_338_346 no35_346_355
private theorem no35_321_355 : On (fun e => quick 7 35 (35+e) != 94) 321 355 := splitAt 338 no35_321_338 no35_338_355
private theorem no35_355_363 : On (fun e => quick 7 35 (35+e) != 94) 355 363 := by
  apply leaf
  decide +kernel
private theorem no35_363_372 : On (fun e => quick 7 35 (35+e) != 94) 363 372 := by
  apply leaf
  decide +kernel
private theorem no35_355_372 : On (fun e => quick 7 35 (35+e) != 94) 355 372 := splitAt 363 no35_355_363 no35_363_372
private theorem no35_372_381 : On (fun e => quick 7 35 (35+e) != 94) 372 381 := by
  apply leaf
  decide +kernel
private theorem no35_381_390 : On (fun e => quick 7 35 (35+e) != 94) 381 390 := by
  apply leaf
  decide +kernel
private theorem no35_372_390 : On (fun e => quick 7 35 (35+e) != 94) 372 390 := splitAt 381 no35_372_381 no35_381_390
private theorem no35_355_390 : On (fun e => quick 7 35 (35+e) != 94) 355 390 := splitAt 372 no35_355_372 no35_372_390
private theorem no35_321_390 : On (fun e => quick 7 35 (35+e) != 94) 321 390 := splitAt 355 no35_321_355 no35_355_390
private theorem no35_252_390 : On (fun e => quick 7 35 (35+e) != 94) 252 390 := splitAt 321 no35_252_321 no35_321_390
private theorem no35_390_398 : On (fun e => quick 7 35 (35+e) != 94) 390 398 := by
  apply leaf
  decide +kernel
private theorem no35_398_407 : On (fun e => quick 7 35 (35+e) != 94) 398 407 := by
  apply leaf
  decide +kernel
private theorem no35_390_407 : On (fun e => quick 7 35 (35+e) != 94) 390 407 := splitAt 398 no35_390_398 no35_398_407
private theorem no35_407_415 : On (fun e => quick 7 35 (35+e) != 94) 407 415 := by
  apply leaf
  decide +kernel
private theorem no35_415_424 : On (fun e => quick 7 35 (35+e) != 94) 415 424 := by
  apply leaf
  decide +kernel
private theorem no35_407_424 : On (fun e => quick 7 35 (35+e) != 94) 407 424 := splitAt 415 no35_407_415 no35_415_424
private theorem no35_390_424 : On (fun e => quick 7 35 (35+e) != 94) 390 424 := splitAt 407 no35_390_407 no35_407_424
private theorem no35_424_432 : On (fun e => quick 7 35 (35+e) != 94) 424 432 := by
  apply leaf
  decide +kernel
private theorem no35_432_441 : On (fun e => quick 7 35 (35+e) != 94) 432 441 := by
  apply leaf
  decide +kernel
private theorem no35_424_441 : On (fun e => quick 7 35 (35+e) != 94) 424 441 := splitAt 432 no35_424_432 no35_432_441
private theorem no35_441_450 : On (fun e => quick 7 35 (35+e) != 94) 441 450 := by
  apply leaf
  decide +kernel
private theorem no35_450_459 : On (fun e => quick 7 35 (35+e) != 94) 450 459 := by
  apply leaf
  decide +kernel
private theorem no35_441_459 : On (fun e => quick 7 35 (35+e) != 94) 441 459 := splitAt 450 no35_441_450 no35_450_459
private theorem no35_424_459 : On (fun e => quick 7 35 (35+e) != 94) 424 459 := splitAt 441 no35_424_441 no35_441_459
private theorem no35_390_459 : On (fun e => quick 7 35 (35+e) != 94) 390 459 := splitAt 424 no35_390_424 no35_424_459
private theorem no35_459_467 : On (fun e => quick 7 35 (35+e) != 94) 459 467 := by
  apply leaf
  decide +kernel
private theorem no35_467_476 : On (fun e => quick 7 35 (35+e) != 94) 467 476 := by
  apply leaf
  decide +kernel
private theorem no35_459_476 : On (fun e => quick 7 35 (35+e) != 94) 459 476 := splitAt 467 no35_459_467 no35_467_476
private theorem no35_476_484 : On (fun e => quick 7 35 (35+e) != 94) 476 484 := by
  apply leaf
  decide +kernel
private theorem no35_484_493 : On (fun e => quick 7 35 (35+e) != 94) 484 493 := by
  apply leaf
  decide +kernel
private theorem no35_476_493 : On (fun e => quick 7 35 (35+e) != 94) 476 493 := splitAt 484 no35_476_484 no35_484_493
private theorem no35_459_493 : On (fun e => quick 7 35 (35+e) != 94) 459 493 := splitAt 476 no35_459_476 no35_476_493
private theorem no35_493_501 : On (fun e => quick 7 35 (35+e) != 94) 493 501 := by
  apply leaf
  decide +kernel
private theorem no35_501_510 : On (fun e => quick 7 35 (35+e) != 94) 501 510 := by
  apply leaf
  decide +kernel
private theorem no35_493_510 : On (fun e => quick 7 35 (35+e) != 94) 493 510 := splitAt 501 no35_493_501 no35_501_510
private theorem no35_510_519 : On (fun e => quick 7 35 (35+e) != 94) 510 519 := by
  apply leaf
  decide +kernel
private theorem no35_519_528 : On (fun e => quick 7 35 (35+e) != 94) 519 528 := by
  apply leaf
  decide +kernel
private theorem no35_510_528 : On (fun e => quick 7 35 (35+e) != 94) 510 528 := splitAt 519 no35_510_519 no35_519_528
private theorem no35_493_528 : On (fun e => quick 7 35 (35+e) != 94) 493 528 := splitAt 510 no35_493_510 no35_510_528
private theorem no35_459_528 : On (fun e => quick 7 35 (35+e) != 94) 459 528 := splitAt 493 no35_459_493 no35_493_528
private theorem no35_390_528 : On (fun e => quick 7 35 (35+e) != 94) 390 528 := splitAt 459 no35_390_459 no35_459_528
private theorem no35_252_528 : On (fun e => quick 7 35 (35+e) != 94) 252 528 := splitAt 390 no35_252_390 no35_390_528
private theorem no35_528_536 : On (fun e => quick 7 35 (35+e) != 94) 528 536 := by
  apply leaf
  decide +kernel
private theorem no35_536_545 : On (fun e => quick 7 35 (35+e) != 94) 536 545 := by
  apply leaf
  decide +kernel
private theorem no35_528_545 : On (fun e => quick 7 35 (35+e) != 94) 528 545 := splitAt 536 no35_528_536 no35_536_545
private theorem no35_545_553 : On (fun e => quick 7 35 (35+e) != 94) 545 553 := by
  apply leaf
  decide +kernel
private theorem no35_553_562 : On (fun e => quick 7 35 (35+e) != 94) 553 562 := by
  apply leaf
  decide +kernel
private theorem no35_545_562 : On (fun e => quick 7 35 (35+e) != 94) 545 562 := splitAt 553 no35_545_553 no35_553_562
private theorem no35_528_562 : On (fun e => quick 7 35 (35+e) != 94) 528 562 := splitAt 545 no35_528_545 no35_545_562
private theorem no35_562_570 : On (fun e => quick 7 35 (35+e) != 94) 562 570 := by
  apply leaf
  decide +kernel
private theorem no35_570_579 : On (fun e => quick 7 35 (35+e) != 94) 570 579 := by
  apply leaf
  decide +kernel
private theorem no35_562_579 : On (fun e => quick 7 35 (35+e) != 94) 562 579 := splitAt 570 no35_562_570 no35_570_579
private theorem no35_579_588 : On (fun e => quick 7 35 (35+e) != 94) 579 588 := by
  apply leaf
  decide +kernel
private theorem no35_588_597 : On (fun e => quick 7 35 (35+e) != 94) 588 597 := by
  apply leaf
  decide +kernel
private theorem no35_579_597 : On (fun e => quick 7 35 (35+e) != 94) 579 597 := splitAt 588 no35_579_588 no35_588_597
private theorem no35_562_597 : On (fun e => quick 7 35 (35+e) != 94) 562 597 := splitAt 579 no35_562_579 no35_579_597
private theorem no35_528_597 : On (fun e => quick 7 35 (35+e) != 94) 528 597 := splitAt 562 no35_528_562 no35_562_597
private theorem no35_597_605 : On (fun e => quick 7 35 (35+e) != 94) 597 605 := by
  apply leaf
  decide +kernel
private theorem no35_605_614 : On (fun e => quick 7 35 (35+e) != 94) 605 614 := by
  apply leaf
  decide +kernel
private theorem no35_597_614 : On (fun e => quick 7 35 (35+e) != 94) 597 614 := splitAt 605 no35_597_605 no35_605_614
private theorem no35_614_622 : On (fun e => quick 7 35 (35+e) != 94) 614 622 := by
  apply leaf
  decide +kernel
private theorem no35_622_631 : On (fun e => quick 7 35 (35+e) != 94) 622 631 := by
  apply leaf
  decide +kernel
private theorem no35_614_631 : On (fun e => quick 7 35 (35+e) != 94) 614 631 := splitAt 622 no35_614_622 no35_622_631
private theorem no35_597_631 : On (fun e => quick 7 35 (35+e) != 94) 597 631 := splitAt 614 no35_597_614 no35_614_631
private theorem no35_631_639 : On (fun e => quick 7 35 (35+e) != 94) 631 639 := by
  apply leaf
  decide +kernel
private theorem no35_639_648 : On (fun e => quick 7 35 (35+e) != 94) 639 648 := by
  apply leaf
  decide +kernel
private theorem no35_631_648 : On (fun e => quick 7 35 (35+e) != 94) 631 648 := splitAt 639 no35_631_639 no35_639_648
private theorem no35_648_657 : On (fun e => quick 7 35 (35+e) != 94) 648 657 := by
  apply leaf
  decide +kernel
private theorem no35_657_666 : On (fun e => quick 7 35 (35+e) != 94) 657 666 := by
  apply leaf
  decide +kernel
private theorem no35_648_666 : On (fun e => quick 7 35 (35+e) != 94) 648 666 := splitAt 657 no35_648_657 no35_657_666
private theorem no35_631_666 : On (fun e => quick 7 35 (35+e) != 94) 631 666 := splitAt 648 no35_631_648 no35_648_666
private theorem no35_597_666 : On (fun e => quick 7 35 (35+e) != 94) 597 666 := splitAt 631 no35_597_631 no35_631_666
private theorem no35_528_666 : On (fun e => quick 7 35 (35+e) != 94) 528 666 := splitAt 597 no35_528_597 no35_597_666
private theorem no35_666_674 : On (fun e => quick 7 35 (35+e) != 94) 666 674 := by
  apply leaf
  decide +kernel
private theorem no35_674_683 : On (fun e => quick 7 35 (35+e) != 94) 674 683 := by
  apply leaf
  decide +kernel
private theorem no35_666_683 : On (fun e => quick 7 35 (35+e) != 94) 666 683 := splitAt 674 no35_666_674 no35_674_683
private theorem no35_683_691 : On (fun e => quick 7 35 (35+e) != 94) 683 691 := by
  apply leaf
  decide +kernel
private theorem no35_691_700 : On (fun e => quick 7 35 (35+e) != 94) 691 700 := by
  apply leaf
  decide +kernel
private theorem no35_683_700 : On (fun e => quick 7 35 (35+e) != 94) 683 700 := splitAt 691 no35_683_691 no35_691_700
private theorem no35_666_700 : On (fun e => quick 7 35 (35+e) != 94) 666 700 := splitAt 683 no35_666_683 no35_683_700
private theorem no35_700_708 : On (fun e => quick 7 35 (35+e) != 94) 700 708 := by
  apply leaf
  decide +kernel
private theorem no35_708_717 : On (fun e => quick 7 35 (35+e) != 94) 708 717 := by
  apply leaf
  decide +kernel
private theorem no35_700_717 : On (fun e => quick 7 35 (35+e) != 94) 700 717 := splitAt 708 no35_700_708 no35_708_717
private theorem no35_717_726 : On (fun e => quick 7 35 (35+e) != 94) 717 726 := by
  apply leaf
  decide +kernel
private theorem no35_726_735 : On (fun e => quick 7 35 (35+e) != 94) 726 735 := by
  apply leaf
  decide +kernel
private theorem no35_717_735 : On (fun e => quick 7 35 (35+e) != 94) 717 735 := splitAt 726 no35_717_726 no35_726_735
private theorem no35_700_735 : On (fun e => quick 7 35 (35+e) != 94) 700 735 := splitAt 717 no35_700_717 no35_717_735
private theorem no35_666_735 : On (fun e => quick 7 35 (35+e) != 94) 666 735 := splitAt 700 no35_666_700 no35_700_735
private theorem no35_735_743 : On (fun e => quick 7 35 (35+e) != 94) 735 743 := by
  apply leaf
  decide +kernel
private theorem no35_743_752 : On (fun e => quick 7 35 (35+e) != 94) 743 752 := by
  apply leaf
  decide +kernel
private theorem no35_735_752 : On (fun e => quick 7 35 (35+e) != 94) 735 752 := splitAt 743 no35_735_743 no35_743_752
private theorem no35_752_760 : On (fun e => quick 7 35 (35+e) != 94) 752 760 := by
  apply leaf
  decide +kernel
private theorem no35_760_769 : On (fun e => quick 7 35 (35+e) != 94) 760 769 := by
  apply leaf
  decide +kernel
private theorem no35_752_769 : On (fun e => quick 7 35 (35+e) != 94) 752 769 := splitAt 760 no35_752_760 no35_760_769
private theorem no35_735_769 : On (fun e => quick 7 35 (35+e) != 94) 735 769 := splitAt 752 no35_735_752 no35_752_769
private theorem no35_769_777 : On (fun e => quick 7 35 (35+e) != 94) 769 777 := by
  apply leaf
  decide +kernel
private theorem no35_777_786 : On (fun e => quick 7 35 (35+e) != 94) 777 786 := by
  apply leaf
  decide +kernel
private theorem no35_769_786 : On (fun e => quick 7 35 (35+e) != 94) 769 786 := splitAt 777 no35_769_777 no35_777_786
private theorem no35_786_795 : On (fun e => quick 7 35 (35+e) != 94) 786 795 := by
  apply leaf
  decide +kernel
private theorem no35_795_804 : On (fun e => quick 7 35 (35+e) != 94) 795 804 := by
  apply leaf
  decide +kernel
private theorem no35_786_804 : On (fun e => quick 7 35 (35+e) != 94) 786 804 := splitAt 795 no35_786_795 no35_795_804
private theorem no35_769_804 : On (fun e => quick 7 35 (35+e) != 94) 769 804 := splitAt 786 no35_769_786 no35_786_804
private theorem no35_735_804 : On (fun e => quick 7 35 (35+e) != 94) 735 804 := splitAt 769 no35_735_769 no35_769_804
private theorem no35_666_804 : On (fun e => quick 7 35 (35+e) != 94) 666 804 := splitAt 735 no35_666_735 no35_735_804
private theorem no35_528_804 : On (fun e => quick 7 35 (35+e) != 94) 528 804 := splitAt 666 no35_528_666 no35_666_804
private theorem no35_252_804 : On (fun e => quick 7 35 (35+e) != 94) 252 804 := splitAt 528 no35_252_528 no35_528_804

theorem no35 (e : Nat) (a : 252 ≤ e) (b : e < 804) : (fun e => quick 7 35 (35+e) != 94) e = true :=
  no35_252_804 e a b


theorem block35 : ∀ i : Fin 20, 94 < quick 9 16 (1485-i.val) := by decide +kernel

private theorem bridge_804_813 : On (fun e => decide (94 < quick 7 33 (33+e))) 804 813 := by
  apply leaf
  decide +kernel
private theorem bridge_813_823 : On (fun e => decide (94 < quick 7 33 (33+e))) 813 823 := by
  apply leaf
  decide +kernel
private theorem bridge_804_823 : On (fun e => decide (94 < quick 7 33 (33+e))) 804 823 := splitAt 813 bridge_804_813 bridge_813_823
private theorem bridge_823_832 : On (fun e => decide (94 < quick 7 33 (33+e))) 823 832 := by
  apply leaf
  decide +kernel
private theorem bridge_832_842 : On (fun e => decide (94 < quick 7 33 (33+e))) 832 842 := by
  apply leaf
  decide +kernel
private theorem bridge_823_842 : On (fun e => decide (94 < quick 7 33 (33+e))) 823 842 := splitAt 832 bridge_823_832 bridge_832_842
private theorem bridge_804_842 : On (fun e => decide (94 < quick 7 33 (33+e))) 804 842 := splitAt 823 bridge_804_823 bridge_823_842
private theorem bridge_842_851 : On (fun e => decide (94 < quick 7 33 (33+e))) 842 851 := by
  apply leaf
  decide +kernel
private theorem bridge_851_861 : On (fun e => decide (94 < quick 7 33 (33+e))) 851 861 := by
  apply leaf
  decide +kernel
private theorem bridge_842_861 : On (fun e => decide (94 < quick 7 33 (33+e))) 842 861 := splitAt 851 bridge_842_851 bridge_851_861
private theorem bridge_861_870 : On (fun e => decide (94 < quick 7 33 (33+e))) 861 870 := by
  apply leaf
  decide +kernel
private theorem bridge_870_880 : On (fun e => decide (94 < quick 7 33 (33+e))) 870 880 := by
  apply leaf
  decide +kernel
private theorem bridge_861_880 : On (fun e => decide (94 < quick 7 33 (33+e))) 861 880 := splitAt 870 bridge_861_870 bridge_870_880
private theorem bridge_842_880 : On (fun e => decide (94 < quick 7 33 (33+e))) 842 880 := splitAt 861 bridge_842_861 bridge_861_880
private theorem bridge_804_880 : On (fun e => decide (94 < quick 7 33 (33+e))) 804 880 := splitAt 842 bridge_804_842 bridge_842_880

theorem bridge (e : Nat) (a : 804 ≤ e) (b : e < 880) : (fun e => decide (94 < quick 7 33 (33+e))) e = true :=
  bridge_804_880 e a b


end Taxicab.Isolated
