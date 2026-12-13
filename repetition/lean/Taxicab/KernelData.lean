import Lean
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Taxicab

def extendCounts (a : Nat) (prev : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, n => if n = 0 then 1 else 0
  | j+1, n => prev (j+1) n +
      if a^3 ≤ n then extendCounts a prev j (n-a^3) else 0


def twoCount (j n : Nat) :=
  if j ≤ n ∧ n ≤ 8*j ∧ (n-j)%7 = 0 then 1 else 0


def quick : Nat → Nat → Nat → Nat
  | 0 => twoCount
  | k+1 => extendCounts (k+3) (quick k)


private theorem check47_0 : ∀ i : Fin 12, quick 7 47 (0+i.val) ≠ 41 := by decide +kernel
private theorem check47_12 : ∀ i : Fin 12, quick 7 47 (12+i.val) ≠ 41 := by decide +kernel
private theorem check47_24 : ∀ i : Fin 12, quick 7 47 (24+i.val) ≠ 41 := by decide +kernel
private theorem check47_36 : ∀ i : Fin 12, quick 7 47 (36+i.val) ≠ 41 := by decide +kernel
private theorem check47_48 : ∀ i : Fin 12, quick 7 47 (48+i.val) ≠ 41 := by decide +kernel
private theorem check47_60 : ∀ i : Fin 12, quick 7 47 (60+i.val) ≠ 41 := by decide +kernel
private theorem check47_72 : ∀ i : Fin 12, quick 7 47 (72+i.val) ≠ 41 := by decide +kernel
private theorem check47_84 : ∀ i : Fin 12, quick 7 47 (84+i.val) ≠ 41 := by decide +kernel
private theorem check47_96 : ∀ i : Fin 12, quick 7 47 (96+i.val) ≠ 41 := by decide +kernel
private theorem check47_108 : ∀ i : Fin 12, quick 7 47 (108+i.val) ≠ 41 := by decide +kernel
private theorem check47_120 : ∀ i : Fin 12, quick 7 47 (120+i.val) ≠ 41 := by decide +kernel
private theorem check47_132 : ∀ i : Fin 12, quick 7 47 (132+i.val) ≠ 41 := by decide +kernel
private theorem check47_144 : ∀ i : Fin 12, quick 7 47 (144+i.val) ≠ 41 := by decide +kernel
private theorem check47_156 : ∀ i : Fin 12, quick 7 47 (156+i.val) ≠ 41 := by decide +kernel
private theorem check47_168 : ∀ i : Fin 12, quick 7 47 (168+i.val) ≠ 41 := by decide +kernel
private theorem check47_180 : ∀ i : Fin 12, quick 7 47 (180+i.val) ≠ 41 := by decide +kernel
private theorem check47_192 : ∀ i : Fin 12, quick 7 47 (192+i.val) ≠ 41 := by decide +kernel
private theorem check47_204 : ∀ i : Fin 12, quick 7 47 (204+i.val) ≠ 41 := by decide +kernel
private theorem check47_216 : ∀ i : Fin 12, quick 7 47 (216+i.val) ≠ 41 := by decide +kernel
private theorem check47_228 : ∀ i : Fin 12, quick 7 47 (228+i.val) ≠ 41 := by decide +kernel
private theorem check47_240 : ∀ i : Fin 12, quick 7 47 (240+i.val) ≠ 41 := by decide +kernel
private theorem check47_252 : ∀ i : Fin 12, quick 7 47 (252+i.val) ≠ 41 := by decide +kernel
private theorem check47_264 : ∀ i : Fin 12, quick 7 47 (264+i.val) ≠ 41 := by decide +kernel
private theorem check47_276 : ∀ i : Fin 12, quick 7 47 (276+i.val) ≠ 41 := by decide +kernel
private theorem check47_288 : ∀ i : Fin 12, quick 7 47 (288+i.val) ≠ 41 := by decide +kernel
private theorem check47_300 : ∀ i : Fin 12, quick 7 47 (300+i.val) ≠ 41 := by decide +kernel
private theorem check47_312 : ∀ i : Fin 12, quick 7 47 (312+i.val) ≠ 41 := by decide +kernel
private theorem check47_324 : ∀ i : Fin 12, quick 7 47 (324+i.val) ≠ 41 := by decide +kernel
private theorem check47_336 : ∀ i : Fin 12, quick 7 47 (336+i.val) ≠ 41 := by decide +kernel
private theorem check47_348 : ∀ i : Fin 12, quick 7 47 (348+i.val) ≠ 41 := by decide +kernel
private theorem check47_360 : ∀ i : Fin 12, quick 7 47 (360+i.val) ≠ 41 := by decide +kernel
private theorem check47_372 : ∀ i : Fin 12, quick 7 47 (372+i.val) ≠ 41 := by decide +kernel
private theorem check47_384 : ∀ i : Fin 12, quick 7 47 (384+i.val) ≠ 41 := by decide +kernel
private theorem check47_396 : ∀ i : Fin 12, quick 7 47 (396+i.val) ≠ 41 := by decide +kernel
private theorem check47_408 : ∀ i : Fin 12, quick 7 47 (408+i.val) ≠ 41 := by decide +kernel
private theorem check47_420 : ∀ i : Fin 12, quick 7 47 (420+i.val) ≠ 41 := by decide +kernel
private theorem check47_432 : ∀ i : Fin 12, quick 7 47 (432+i.val) ≠ 41 := by decide +kernel
private theorem check47_444 : ∀ i : Fin 12, quick 7 47 (444+i.val) ≠ 41 := by decide +kernel
private theorem check47_456 : ∀ i : Fin 12, quick 7 47 (456+i.val) ≠ 41 := by decide +kernel
private theorem check47_468 : ∀ i : Fin 12, quick 7 47 (468+i.val) ≠ 41 := by decide +kernel
private theorem check47_480 : ∀ i : Fin 12, quick 7 47 (480+i.val) ≠ 41 := by decide +kernel
private theorem check47_492 : ∀ i : Fin 12, quick 7 47 (492+i.val) ≠ 41 := by decide +kernel
private theorem check47_504 : ∀ i : Fin 12, quick 7 47 (504+i.val) ≠ 41 := by decide +kernel
private theorem check47_516 : ∀ i : Fin 12, quick 7 47 (516+i.val) ≠ 41 := by decide +kernel
private theorem check47_528 : ∀ i : Fin 12, quick 7 47 (528+i.val) ≠ 41 := by decide +kernel
private theorem check47_540 : ∀ i : Fin 12, quick 7 47 (540+i.val) ≠ 41 := by decide +kernel
private theorem check47_552 : ∀ i : Fin 12, quick 7 47 (552+i.val) ≠ 41 := by decide +kernel
private theorem check47_564 : ∀ i : Fin 12, quick 7 47 (564+i.val) ≠ 41 := by decide +kernel
private theorem check47_576 : ∀ i : Fin 12, quick 7 47 (576+i.val) ≠ 41 := by decide +kernel
private theorem check47_588 : ∀ i : Fin 12, quick 7 47 (588+i.val) ≠ 41 := by decide +kernel
private theorem check47_600 : ∀ i : Fin 12, quick 7 47 (600+i.val) ≠ 41 := by decide +kernel
private theorem check47_612 : ∀ i : Fin 12, quick 7 47 (612+i.val) ≠ 41 := by decide +kernel
private theorem check47_624 : ∀ i : Fin 12, quick 7 47 (624+i.val) ≠ 41 := by decide +kernel
private theorem check47_636 : ∀ i : Fin 12, quick 7 47 (636+i.val) ≠ 41 := by decide +kernel
private theorem check47_648 : ∀ i : Fin 12, quick 7 47 (648+i.val) ≠ 41 := by decide +kernel
private theorem check47_660 : ∀ i : Fin 12, quick 7 47 (660+i.val) ≠ 41 := by decide +kernel
private theorem check47_672 : ∀ i : Fin 12, quick 7 47 (672+i.val) ≠ 41 := by decide +kernel
private theorem check47_684 : ∀ i : Fin 12, quick 7 47 (684+i.val) ≠ 41 := by decide +kernel
private theorem check47_696 : ∀ i : Fin 3, quick 7 47 (696+i.val) ≠ 41 := by decide +kernel

theorem check47 (i : Fin 699) : quick 7 47 (i.val) ≠ 41 := by
  have htop := i.isLt
  generalize he : i.val = n at *
  by_cases hb2 : n < 348
  ·
    by_cases hb4 : n < 168
    ·
      by_cases hb6 : n < 84
      ·
        by_cases hb8 : n < 36
        ·
          by_cases hb10 : n < 12
          ·
            have hidx : n-0 < 12 := by omega
            have hrow := check47_0 ⟨n-0, hidx⟩
            change quick 7 47 (0+(n-0)) ≠ 41 at hrow
            have heq : 0 + (n-0) = n := by omega
            simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 24
            ·
              have hidx : n-12 < 12 := by omega
              have hrow := check47_12 ⟨n-12, hidx⟩
              change quick 7 47 (12+(n-12)) ≠ 41 at hrow
              have heq : 12 + (n-12) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-24 < 12 := by omega
              have hrow := check47_24 ⟨n-24, hidx⟩
              change quick 7 47 (24+(n-24)) ≠ 41 at hrow
              have heq : 24 + (n-24) = n := by omega
              simpa only [heq] using hrow
        ·
          by_cases hb10 : n < 60
          ·
            by_cases hb12 : n < 48
            ·
              have hidx : n-36 < 12 := by omega
              have hrow := check47_36 ⟨n-36, hidx⟩
              change quick 7 47 (36+(n-36)) ≠ 41 at hrow
              have heq : 36 + (n-36) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-48 < 12 := by omega
              have hrow := check47_48 ⟨n-48, hidx⟩
              change quick 7 47 (48+(n-48)) ≠ 41 at hrow
              have heq : 48 + (n-48) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 72
            ·
              have hidx : n-60 < 12 := by omega
              have hrow := check47_60 ⟨n-60, hidx⟩
              change quick 7 47 (60+(n-60)) ≠ 41 at hrow
              have heq : 60 + (n-60) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-72 < 12 := by omega
              have hrow := check47_72 ⟨n-72, hidx⟩
              change quick 7 47 (72+(n-72)) ≠ 41 at hrow
              have heq : 72 + (n-72) = n := by omega
              simpa only [heq] using hrow
      ·
        by_cases hb8 : n < 120
        ·
          by_cases hb10 : n < 96
          ·
            have hidx : n-84 < 12 := by omega
            have hrow := check47_84 ⟨n-84, hidx⟩
            change quick 7 47 (84+(n-84)) ≠ 41 at hrow
            have heq : 84 + (n-84) = n := by omega
            simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 108
            ·
              have hidx : n-96 < 12 := by omega
              have hrow := check47_96 ⟨n-96, hidx⟩
              change quick 7 47 (96+(n-96)) ≠ 41 at hrow
              have heq : 96 + (n-96) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-108 < 12 := by omega
              have hrow := check47_108 ⟨n-108, hidx⟩
              change quick 7 47 (108+(n-108)) ≠ 41 at hrow
              have heq : 108 + (n-108) = n := by omega
              simpa only [heq] using hrow
        ·
          by_cases hb10 : n < 144
          ·
            by_cases hb12 : n < 132
            ·
              have hidx : n-120 < 12 := by omega
              have hrow := check47_120 ⟨n-120, hidx⟩
              change quick 7 47 (120+(n-120)) ≠ 41 at hrow
              have heq : 120 + (n-120) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-132 < 12 := by omega
              have hrow := check47_132 ⟨n-132, hidx⟩
              change quick 7 47 (132+(n-132)) ≠ 41 at hrow
              have heq : 132 + (n-132) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 156
            ·
              have hidx : n-144 < 12 := by omega
              have hrow := check47_144 ⟨n-144, hidx⟩
              change quick 7 47 (144+(n-144)) ≠ 41 at hrow
              have heq : 144 + (n-144) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-156 < 12 := by omega
              have hrow := check47_156 ⟨n-156, hidx⟩
              change quick 7 47 (156+(n-156)) ≠ 41 at hrow
              have heq : 156 + (n-156) = n := by omega
              simpa only [heq] using hrow
    ·
      by_cases hb6 : n < 252
      ·
        by_cases hb8 : n < 204
        ·
          by_cases hb10 : n < 180
          ·
            have hidx : n-168 < 12 := by omega
            have hrow := check47_168 ⟨n-168, hidx⟩
            change quick 7 47 (168+(n-168)) ≠ 41 at hrow
            have heq : 168 + (n-168) = n := by omega
            simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 192
            ·
              have hidx : n-180 < 12 := by omega
              have hrow := check47_180 ⟨n-180, hidx⟩
              change quick 7 47 (180+(n-180)) ≠ 41 at hrow
              have heq : 180 + (n-180) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-192 < 12 := by omega
              have hrow := check47_192 ⟨n-192, hidx⟩
              change quick 7 47 (192+(n-192)) ≠ 41 at hrow
              have heq : 192 + (n-192) = n := by omega
              simpa only [heq] using hrow
        ·
          by_cases hb10 : n < 228
          ·
            by_cases hb12 : n < 216
            ·
              have hidx : n-204 < 12 := by omega
              have hrow := check47_204 ⟨n-204, hidx⟩
              change quick 7 47 (204+(n-204)) ≠ 41 at hrow
              have heq : 204 + (n-204) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-216 < 12 := by omega
              have hrow := check47_216 ⟨n-216, hidx⟩
              change quick 7 47 (216+(n-216)) ≠ 41 at hrow
              have heq : 216 + (n-216) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 240
            ·
              have hidx : n-228 < 12 := by omega
              have hrow := check47_228 ⟨n-228, hidx⟩
              change quick 7 47 (228+(n-228)) ≠ 41 at hrow
              have heq : 228 + (n-228) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-240 < 12 := by omega
              have hrow := check47_240 ⟨n-240, hidx⟩
              change quick 7 47 (240+(n-240)) ≠ 41 at hrow
              have heq : 240 + (n-240) = n := by omega
              simpa only [heq] using hrow
      ·
        by_cases hb8 : n < 300
        ·
          by_cases hb10 : n < 276
          ·
            by_cases hb12 : n < 264
            ·
              have hidx : n-252 < 12 := by omega
              have hrow := check47_252 ⟨n-252, hidx⟩
              change quick 7 47 (252+(n-252)) ≠ 41 at hrow
              have heq : 252 + (n-252) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-264 < 12 := by omega
              have hrow := check47_264 ⟨n-264, hidx⟩
              change quick 7 47 (264+(n-264)) ≠ 41 at hrow
              have heq : 264 + (n-264) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 288
            ·
              have hidx : n-276 < 12 := by omega
              have hrow := check47_276 ⟨n-276, hidx⟩
              change quick 7 47 (276+(n-276)) ≠ 41 at hrow
              have heq : 276 + (n-276) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-288 < 12 := by omega
              have hrow := check47_288 ⟨n-288, hidx⟩
              change quick 7 47 (288+(n-288)) ≠ 41 at hrow
              have heq : 288 + (n-288) = n := by omega
              simpa only [heq] using hrow
        ·
          by_cases hb10 : n < 324
          ·
            by_cases hb12 : n < 312
            ·
              have hidx : n-300 < 12 := by omega
              have hrow := check47_300 ⟨n-300, hidx⟩
              change quick 7 47 (300+(n-300)) ≠ 41 at hrow
              have heq : 300 + (n-300) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-312 < 12 := by omega
              have hrow := check47_312 ⟨n-312, hidx⟩
              change quick 7 47 (312+(n-312)) ≠ 41 at hrow
              have heq : 312 + (n-312) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 336
            ·
              have hidx : n-324 < 12 := by omega
              have hrow := check47_324 ⟨n-324, hidx⟩
              change quick 7 47 (324+(n-324)) ≠ 41 at hrow
              have heq : 324 + (n-324) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-336 < 12 := by omega
              have hrow := check47_336 ⟨n-336, hidx⟩
              change quick 7 47 (336+(n-336)) ≠ 41 at hrow
              have heq : 336 + (n-336) = n := by omega
              simpa only [heq] using hrow
  ·
    by_cases hb4 : n < 528
    ·
      by_cases hb6 : n < 432
      ·
        by_cases hb8 : n < 384
        ·
          by_cases hb10 : n < 360
          ·
            have hidx : n-348 < 12 := by omega
            have hrow := check47_348 ⟨n-348, hidx⟩
            change quick 7 47 (348+(n-348)) ≠ 41 at hrow
            have heq : 348 + (n-348) = n := by omega
            simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 372
            ·
              have hidx : n-360 < 12 := by omega
              have hrow := check47_360 ⟨n-360, hidx⟩
              change quick 7 47 (360+(n-360)) ≠ 41 at hrow
              have heq : 360 + (n-360) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-372 < 12 := by omega
              have hrow := check47_372 ⟨n-372, hidx⟩
              change quick 7 47 (372+(n-372)) ≠ 41 at hrow
              have heq : 372 + (n-372) = n := by omega
              simpa only [heq] using hrow
        ·
          by_cases hb10 : n < 408
          ·
            by_cases hb12 : n < 396
            ·
              have hidx : n-384 < 12 := by omega
              have hrow := check47_384 ⟨n-384, hidx⟩
              change quick 7 47 (384+(n-384)) ≠ 41 at hrow
              have heq : 384 + (n-384) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-396 < 12 := by omega
              have hrow := check47_396 ⟨n-396, hidx⟩
              change quick 7 47 (396+(n-396)) ≠ 41 at hrow
              have heq : 396 + (n-396) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 420
            ·
              have hidx : n-408 < 12 := by omega
              have hrow := check47_408 ⟨n-408, hidx⟩
              change quick 7 47 (408+(n-408)) ≠ 41 at hrow
              have heq : 408 + (n-408) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-420 < 12 := by omega
              have hrow := check47_420 ⟨n-420, hidx⟩
              change quick 7 47 (420+(n-420)) ≠ 41 at hrow
              have heq : 420 + (n-420) = n := by omega
              simpa only [heq] using hrow
      ·
        by_cases hb8 : n < 480
        ·
          by_cases hb10 : n < 456
          ·
            by_cases hb12 : n < 444
            ·
              have hidx : n-432 < 12 := by omega
              have hrow := check47_432 ⟨n-432, hidx⟩
              change quick 7 47 (432+(n-432)) ≠ 41 at hrow
              have heq : 432 + (n-432) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-444 < 12 := by omega
              have hrow := check47_444 ⟨n-444, hidx⟩
              change quick 7 47 (444+(n-444)) ≠ 41 at hrow
              have heq : 444 + (n-444) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 468
            ·
              have hidx : n-456 < 12 := by omega
              have hrow := check47_456 ⟨n-456, hidx⟩
              change quick 7 47 (456+(n-456)) ≠ 41 at hrow
              have heq : 456 + (n-456) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-468 < 12 := by omega
              have hrow := check47_468 ⟨n-468, hidx⟩
              change quick 7 47 (468+(n-468)) ≠ 41 at hrow
              have heq : 468 + (n-468) = n := by omega
              simpa only [heq] using hrow
        ·
          by_cases hb10 : n < 504
          ·
            by_cases hb12 : n < 492
            ·
              have hidx : n-480 < 12 := by omega
              have hrow := check47_480 ⟨n-480, hidx⟩
              change quick 7 47 (480+(n-480)) ≠ 41 at hrow
              have heq : 480 + (n-480) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-492 < 12 := by omega
              have hrow := check47_492 ⟨n-492, hidx⟩
              change quick 7 47 (492+(n-492)) ≠ 41 at hrow
              have heq : 492 + (n-492) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 516
            ·
              have hidx : n-504 < 12 := by omega
              have hrow := check47_504 ⟨n-504, hidx⟩
              change quick 7 47 (504+(n-504)) ≠ 41 at hrow
              have heq : 504 + (n-504) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-516 < 12 := by omega
              have hrow := check47_516 ⟨n-516, hidx⟩
              change quick 7 47 (516+(n-516)) ≠ 41 at hrow
              have heq : 516 + (n-516) = n := by omega
              simpa only [heq] using hrow
    ·
      by_cases hb6 : n < 612
      ·
        by_cases hb8 : n < 564
        ·
          by_cases hb10 : n < 540
          ·
            have hidx : n-528 < 12 := by omega
            have hrow := check47_528 ⟨n-528, hidx⟩
            change quick 7 47 (528+(n-528)) ≠ 41 at hrow
            have heq : 528 + (n-528) = n := by omega
            simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 552
            ·
              have hidx : n-540 < 12 := by omega
              have hrow := check47_540 ⟨n-540, hidx⟩
              change quick 7 47 (540+(n-540)) ≠ 41 at hrow
              have heq : 540 + (n-540) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-552 < 12 := by omega
              have hrow := check47_552 ⟨n-552, hidx⟩
              change quick 7 47 (552+(n-552)) ≠ 41 at hrow
              have heq : 552 + (n-552) = n := by omega
              simpa only [heq] using hrow
        ·
          by_cases hb10 : n < 588
          ·
            by_cases hb12 : n < 576
            ·
              have hidx : n-564 < 12 := by omega
              have hrow := check47_564 ⟨n-564, hidx⟩
              change quick 7 47 (564+(n-564)) ≠ 41 at hrow
              have heq : 564 + (n-564) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-576 < 12 := by omega
              have hrow := check47_576 ⟨n-576, hidx⟩
              change quick 7 47 (576+(n-576)) ≠ 41 at hrow
              have heq : 576 + (n-576) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 600
            ·
              have hidx : n-588 < 12 := by omega
              have hrow := check47_588 ⟨n-588, hidx⟩
              change quick 7 47 (588+(n-588)) ≠ 41 at hrow
              have heq : 588 + (n-588) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-600 < 12 := by omega
              have hrow := check47_600 ⟨n-600, hidx⟩
              change quick 7 47 (600+(n-600)) ≠ 41 at hrow
              have heq : 600 + (n-600) = n := by omega
              simpa only [heq] using hrow
      ·
        by_cases hb8 : n < 660
        ·
          by_cases hb10 : n < 636
          ·
            by_cases hb12 : n < 624
            ·
              have hidx : n-612 < 12 := by omega
              have hrow := check47_612 ⟨n-612, hidx⟩
              change quick 7 47 (612+(n-612)) ≠ 41 at hrow
              have heq : 612 + (n-612) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-624 < 12 := by omega
              have hrow := check47_624 ⟨n-624, hidx⟩
              change quick 7 47 (624+(n-624)) ≠ 41 at hrow
              have heq : 624 + (n-624) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 648
            ·
              have hidx : n-636 < 12 := by omega
              have hrow := check47_636 ⟨n-636, hidx⟩
              change quick 7 47 (636+(n-636)) ≠ 41 at hrow
              have heq : 636 + (n-636) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-648 < 12 := by omega
              have hrow := check47_648 ⟨n-648, hidx⟩
              change quick 7 47 (648+(n-648)) ≠ 41 at hrow
              have heq : 648 + (n-648) = n := by omega
              simpa only [heq] using hrow
        ·
          by_cases hb10 : n < 684
          ·
            by_cases hb12 : n < 672
            ·
              have hidx : n-660 < 12 := by omega
              have hrow := check47_660 ⟨n-660, hidx⟩
              change quick 7 47 (660+(n-660)) ≠ 41 at hrow
              have heq : 660 + (n-660) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-672 < 12 := by omega
              have hrow := check47_672 ⟨n-672, hidx⟩
              change quick 7 47 (672+(n-672)) ≠ 41 at hrow
              have heq : 672 + (n-672) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 696
            ·
              have hidx : n-684 < 12 := by omega
              have hrow := check47_684 ⟨n-684, hidx⟩
              change quick 7 47 (684+(n-684)) ≠ 41 at hrow
              have heq : 684 + (n-684) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-696 < 3 := by omega
              have hrow := check47_696 ⟨n-696, hidx⟩
              change quick 7 47 (696+(n-696)) ≠ 41 at hrow
              have heq : 696 + (n-696) = n := by omega
              simpa only [heq] using hrow
private theorem check98_0 : ∀ i : Fin 12, quick 7 98 (0+i.val) ≠ 90 := by decide +kernel
private theorem check98_12 : ∀ i : Fin 12, quick 7 98 (12+i.val) ≠ 90 := by decide +kernel
private theorem check98_24 : ∀ i : Fin 12, quick 7 98 (24+i.val) ≠ 90 := by decide +kernel
private theorem check98_36 : ∀ i : Fin 12, quick 7 98 (36+i.val) ≠ 90 := by decide +kernel
private theorem check98_48 : ∀ i : Fin 12, quick 7 98 (48+i.val) ≠ 90 := by decide +kernel
private theorem check98_60 : ∀ i : Fin 12, quick 7 98 (60+i.val) ≠ 90 := by decide +kernel
private theorem check98_72 : ∀ i : Fin 12, quick 7 98 (72+i.val) ≠ 90 := by decide +kernel
private theorem check98_84 : ∀ i : Fin 12, quick 7 98 (84+i.val) ≠ 90 := by decide +kernel
private theorem check98_96 : ∀ i : Fin 12, quick 7 98 (96+i.val) ≠ 90 := by decide +kernel
private theorem check98_108 : ∀ i : Fin 12, quick 7 98 (108+i.val) ≠ 90 := by decide +kernel
private theorem check98_120 : ∀ i : Fin 12, quick 7 98 (120+i.val) ≠ 90 := by decide +kernel
private theorem check98_132 : ∀ i : Fin 12, quick 7 98 (132+i.val) ≠ 90 := by decide +kernel
private theorem check98_144 : ∀ i : Fin 12, quick 7 98 (144+i.val) ≠ 90 := by decide +kernel
private theorem check98_156 : ∀ i : Fin 12, quick 7 98 (156+i.val) ≠ 90 := by decide +kernel
private theorem check98_168 : ∀ i : Fin 12, quick 7 98 (168+i.val) ≠ 90 := by decide +kernel
private theorem check98_180 : ∀ i : Fin 12, quick 7 98 (180+i.val) ≠ 90 := by decide +kernel
private theorem check98_192 : ∀ i : Fin 12, quick 7 98 (192+i.val) ≠ 90 := by decide +kernel
private theorem check98_204 : ∀ i : Fin 12, quick 7 98 (204+i.val) ≠ 90 := by decide +kernel
private theorem check98_216 : ∀ i : Fin 12, quick 7 98 (216+i.val) ≠ 90 := by decide +kernel
private theorem check98_228 : ∀ i : Fin 12, quick 7 98 (228+i.val) ≠ 90 := by decide +kernel
private theorem check98_240 : ∀ i : Fin 12, quick 7 98 (240+i.val) ≠ 90 := by decide +kernel
private theorem check98_252 : ∀ i : Fin 12, quick 7 98 (252+i.val) ≠ 90 := by decide +kernel
private theorem check98_264 : ∀ i : Fin 12, quick 7 98 (264+i.val) ≠ 90 := by decide +kernel
private theorem check98_276 : ∀ i : Fin 12, quick 7 98 (276+i.val) ≠ 90 := by decide +kernel
private theorem check98_288 : ∀ i : Fin 12, quick 7 98 (288+i.val) ≠ 90 := by decide +kernel
private theorem check98_300 : ∀ i : Fin 12, quick 7 98 (300+i.val) ≠ 90 := by decide +kernel
private theorem check98_312 : ∀ i : Fin 12, quick 7 98 (312+i.val) ≠ 90 := by decide +kernel
private theorem check98_324 : ∀ i : Fin 12, quick 7 98 (324+i.val) ≠ 90 := by decide +kernel
private theorem check98_336 : ∀ i : Fin 12, quick 7 98 (336+i.val) ≠ 90 := by decide +kernel
private theorem check98_348 : ∀ i : Fin 12, quick 7 98 (348+i.val) ≠ 90 := by decide +kernel
private theorem check98_360 : ∀ i : Fin 12, quick 7 98 (360+i.val) ≠ 90 := by decide +kernel
private theorem check98_372 : ∀ i : Fin 12, quick 7 98 (372+i.val) ≠ 90 := by decide +kernel
private theorem check98_384 : ∀ i : Fin 12, quick 7 98 (384+i.val) ≠ 90 := by decide +kernel
private theorem check98_396 : ∀ i : Fin 12, quick 7 98 (396+i.val) ≠ 90 := by decide +kernel
private theorem check98_408 : ∀ i : Fin 12, quick 7 98 (408+i.val) ≠ 90 := by decide +kernel
private theorem check98_420 : ∀ i : Fin 12, quick 7 98 (420+i.val) ≠ 90 := by decide +kernel
private theorem check98_432 : ∀ i : Fin 12, quick 7 98 (432+i.val) ≠ 90 := by decide +kernel
private theorem check98_444 : ∀ i : Fin 12, quick 7 98 (444+i.val) ≠ 90 := by decide +kernel
private theorem check98_456 : ∀ i : Fin 12, quick 7 98 (456+i.val) ≠ 90 := by decide +kernel
private theorem check98_468 : ∀ i : Fin 12, quick 7 98 (468+i.val) ≠ 90 := by decide +kernel
private theorem check98_480 : ∀ i : Fin 12, quick 7 98 (480+i.val) ≠ 90 := by decide +kernel
private theorem check98_492 : ∀ i : Fin 12, quick 7 98 (492+i.val) ≠ 90 := by decide +kernel
private theorem check98_504 : ∀ i : Fin 12, quick 7 98 (504+i.val) ≠ 90 := by decide +kernel
private theorem check98_516 : ∀ i : Fin 12, quick 7 98 (516+i.val) ≠ 90 := by decide +kernel
private theorem check98_528 : ∀ i : Fin 12, quick 7 98 (528+i.val) ≠ 90 := by decide +kernel
private theorem check98_540 : ∀ i : Fin 12, quick 7 98 (540+i.val) ≠ 90 := by decide +kernel
private theorem check98_552 : ∀ i : Fin 12, quick 7 98 (552+i.val) ≠ 90 := by decide +kernel
private theorem check98_564 : ∀ i : Fin 12, quick 7 98 (564+i.val) ≠ 90 := by decide +kernel
private theorem check98_576 : ∀ i : Fin 12, quick 7 98 (576+i.val) ≠ 90 := by decide +kernel
private theorem check98_588 : ∀ i : Fin 12, quick 7 98 (588+i.val) ≠ 90 := by decide +kernel
private theorem check98_600 : ∀ i : Fin 12, quick 7 98 (600+i.val) ≠ 90 := by decide +kernel
private theorem check98_612 : ∀ i : Fin 12, quick 7 98 (612+i.val) ≠ 90 := by decide +kernel
private theorem check98_624 : ∀ i : Fin 12, quick 7 98 (624+i.val) ≠ 90 := by decide +kernel
private theorem check98_636 : ∀ i : Fin 12, quick 7 98 (636+i.val) ≠ 90 := by decide +kernel
private theorem check98_648 : ∀ i : Fin 12, quick 7 98 (648+i.val) ≠ 90 := by decide +kernel
private theorem check98_660 : ∀ i : Fin 12, quick 7 98 (660+i.val) ≠ 90 := by decide +kernel
private theorem check98_672 : ∀ i : Fin 12, quick 7 98 (672+i.val) ≠ 90 := by decide +kernel
private theorem check98_684 : ∀ i : Fin 12, quick 7 98 (684+i.val) ≠ 90 := by decide +kernel
private theorem check98_696 : ∀ i : Fin 12, quick 7 98 (696+i.val) ≠ 90 := by decide +kernel
private theorem check98_708 : ∀ i : Fin 12, quick 7 98 (708+i.val) ≠ 90 := by decide +kernel
private theorem check98_720 : ∀ i : Fin 12, quick 7 98 (720+i.val) ≠ 90 := by decide +kernel
private theorem check98_732 : ∀ i : Fin 12, quick 7 98 (732+i.val) ≠ 90 := by decide +kernel
private theorem check98_744 : ∀ i : Fin 12, quick 7 98 (744+i.val) ≠ 90 := by decide +kernel
private theorem check98_756 : ∀ i : Fin 12, quick 7 98 (756+i.val) ≠ 90 := by decide +kernel
private theorem check98_768 : ∀ i : Fin 12, quick 7 98 (768+i.val) ≠ 90 := by decide +kernel
private theorem check98_780 : ∀ i : Fin 7, quick 7 98 (780+i.val) ≠ 90 := by decide +kernel

theorem check98 (i : Fin 787) : quick 7 98 (i.val) ≠ 90 := by
  have htop := i.isLt
  generalize he : i.val = n at *
  by_cases hb2 : n < 396
  ·
    by_cases hb4 : n < 192
    ·
      by_cases hb6 : n < 96
      ·
        by_cases hb8 : n < 48
        ·
          by_cases hb10 : n < 24
          ·
            by_cases hb12 : n < 12
            ·
              have hidx : n-0 < 12 := by omega
              have hrow := check98_0 ⟨n-0, hidx⟩
              change quick 7 98 (0+(n-0)) ≠ 90 at hrow
              have heq : 0 + (n-0) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-12 < 12 := by omega
              have hrow := check98_12 ⟨n-12, hidx⟩
              change quick 7 98 (12+(n-12)) ≠ 90 at hrow
              have heq : 12 + (n-12) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 36
            ·
              have hidx : n-24 < 12 := by omega
              have hrow := check98_24 ⟨n-24, hidx⟩
              change quick 7 98 (24+(n-24)) ≠ 90 at hrow
              have heq : 24 + (n-24) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-36 < 12 := by omega
              have hrow := check98_36 ⟨n-36, hidx⟩
              change quick 7 98 (36+(n-36)) ≠ 90 at hrow
              have heq : 36 + (n-36) = n := by omega
              simpa only [heq] using hrow
        ·
          by_cases hb10 : n < 72
          ·
            by_cases hb12 : n < 60
            ·
              have hidx : n-48 < 12 := by omega
              have hrow := check98_48 ⟨n-48, hidx⟩
              change quick 7 98 (48+(n-48)) ≠ 90 at hrow
              have heq : 48 + (n-48) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-60 < 12 := by omega
              have hrow := check98_60 ⟨n-60, hidx⟩
              change quick 7 98 (60+(n-60)) ≠ 90 at hrow
              have heq : 60 + (n-60) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 84
            ·
              have hidx : n-72 < 12 := by omega
              have hrow := check98_72 ⟨n-72, hidx⟩
              change quick 7 98 (72+(n-72)) ≠ 90 at hrow
              have heq : 72 + (n-72) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-84 < 12 := by omega
              have hrow := check98_84 ⟨n-84, hidx⟩
              change quick 7 98 (84+(n-84)) ≠ 90 at hrow
              have heq : 84 + (n-84) = n := by omega
              simpa only [heq] using hrow
      ·
        by_cases hb8 : n < 144
        ·
          by_cases hb10 : n < 120
          ·
            by_cases hb12 : n < 108
            ·
              have hidx : n-96 < 12 := by omega
              have hrow := check98_96 ⟨n-96, hidx⟩
              change quick 7 98 (96+(n-96)) ≠ 90 at hrow
              have heq : 96 + (n-96) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-108 < 12 := by omega
              have hrow := check98_108 ⟨n-108, hidx⟩
              change quick 7 98 (108+(n-108)) ≠ 90 at hrow
              have heq : 108 + (n-108) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 132
            ·
              have hidx : n-120 < 12 := by omega
              have hrow := check98_120 ⟨n-120, hidx⟩
              change quick 7 98 (120+(n-120)) ≠ 90 at hrow
              have heq : 120 + (n-120) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-132 < 12 := by omega
              have hrow := check98_132 ⟨n-132, hidx⟩
              change quick 7 98 (132+(n-132)) ≠ 90 at hrow
              have heq : 132 + (n-132) = n := by omega
              simpa only [heq] using hrow
        ·
          by_cases hb10 : n < 168
          ·
            by_cases hb12 : n < 156
            ·
              have hidx : n-144 < 12 := by omega
              have hrow := check98_144 ⟨n-144, hidx⟩
              change quick 7 98 (144+(n-144)) ≠ 90 at hrow
              have heq : 144 + (n-144) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-156 < 12 := by omega
              have hrow := check98_156 ⟨n-156, hidx⟩
              change quick 7 98 (156+(n-156)) ≠ 90 at hrow
              have heq : 156 + (n-156) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 180
            ·
              have hidx : n-168 < 12 := by omega
              have hrow := check98_168 ⟨n-168, hidx⟩
              change quick 7 98 (168+(n-168)) ≠ 90 at hrow
              have heq : 168 + (n-168) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-180 < 12 := by omega
              have hrow := check98_180 ⟨n-180, hidx⟩
              change quick 7 98 (180+(n-180)) ≠ 90 at hrow
              have heq : 180 + (n-180) = n := by omega
              simpa only [heq] using hrow
    ·
      by_cases hb6 : n < 288
      ·
        by_cases hb8 : n < 240
        ·
          by_cases hb10 : n < 216
          ·
            by_cases hb12 : n < 204
            ·
              have hidx : n-192 < 12 := by omega
              have hrow := check98_192 ⟨n-192, hidx⟩
              change quick 7 98 (192+(n-192)) ≠ 90 at hrow
              have heq : 192 + (n-192) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-204 < 12 := by omega
              have hrow := check98_204 ⟨n-204, hidx⟩
              change quick 7 98 (204+(n-204)) ≠ 90 at hrow
              have heq : 204 + (n-204) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 228
            ·
              have hidx : n-216 < 12 := by omega
              have hrow := check98_216 ⟨n-216, hidx⟩
              change quick 7 98 (216+(n-216)) ≠ 90 at hrow
              have heq : 216 + (n-216) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-228 < 12 := by omega
              have hrow := check98_228 ⟨n-228, hidx⟩
              change quick 7 98 (228+(n-228)) ≠ 90 at hrow
              have heq : 228 + (n-228) = n := by omega
              simpa only [heq] using hrow
        ·
          by_cases hb10 : n < 264
          ·
            by_cases hb12 : n < 252
            ·
              have hidx : n-240 < 12 := by omega
              have hrow := check98_240 ⟨n-240, hidx⟩
              change quick 7 98 (240+(n-240)) ≠ 90 at hrow
              have heq : 240 + (n-240) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-252 < 12 := by omega
              have hrow := check98_252 ⟨n-252, hidx⟩
              change quick 7 98 (252+(n-252)) ≠ 90 at hrow
              have heq : 252 + (n-252) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 276
            ·
              have hidx : n-264 < 12 := by omega
              have hrow := check98_264 ⟨n-264, hidx⟩
              change quick 7 98 (264+(n-264)) ≠ 90 at hrow
              have heq : 264 + (n-264) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-276 < 12 := by omega
              have hrow := check98_276 ⟨n-276, hidx⟩
              change quick 7 98 (276+(n-276)) ≠ 90 at hrow
              have heq : 276 + (n-276) = n := by omega
              simpa only [heq] using hrow
      ·
        by_cases hb8 : n < 336
        ·
          by_cases hb10 : n < 312
          ·
            by_cases hb12 : n < 300
            ·
              have hidx : n-288 < 12 := by omega
              have hrow := check98_288 ⟨n-288, hidx⟩
              change quick 7 98 (288+(n-288)) ≠ 90 at hrow
              have heq : 288 + (n-288) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-300 < 12 := by omega
              have hrow := check98_300 ⟨n-300, hidx⟩
              change quick 7 98 (300+(n-300)) ≠ 90 at hrow
              have heq : 300 + (n-300) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 324
            ·
              have hidx : n-312 < 12 := by omega
              have hrow := check98_312 ⟨n-312, hidx⟩
              change quick 7 98 (312+(n-312)) ≠ 90 at hrow
              have heq : 312 + (n-312) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-324 < 12 := by omega
              have hrow := check98_324 ⟨n-324, hidx⟩
              change quick 7 98 (324+(n-324)) ≠ 90 at hrow
              have heq : 324 + (n-324) = n := by omega
              simpa only [heq] using hrow
        ·
          by_cases hb10 : n < 360
          ·
            by_cases hb12 : n < 348
            ·
              have hidx : n-336 < 12 := by omega
              have hrow := check98_336 ⟨n-336, hidx⟩
              change quick 7 98 (336+(n-336)) ≠ 90 at hrow
              have heq : 336 + (n-336) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-348 < 12 := by omega
              have hrow := check98_348 ⟨n-348, hidx⟩
              change quick 7 98 (348+(n-348)) ≠ 90 at hrow
              have heq : 348 + (n-348) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 372
            ·
              have hidx : n-360 < 12 := by omega
              have hrow := check98_360 ⟨n-360, hidx⟩
              change quick 7 98 (360+(n-360)) ≠ 90 at hrow
              have heq : 360 + (n-360) = n := by omega
              simpa only [heq] using hrow
            ·
              by_cases hb14 : n < 384
              ·
                have hidx : n-372 < 12 := by omega
                have hrow := check98_372 ⟨n-372, hidx⟩
                change quick 7 98 (372+(n-372)) ≠ 90 at hrow
                have heq : 372 + (n-372) = n := by omega
                simpa only [heq] using hrow
              ·
                have hidx : n-384 < 12 := by omega
                have hrow := check98_384 ⟨n-384, hidx⟩
                change quick 7 98 (384+(n-384)) ≠ 90 at hrow
                have heq : 384 + (n-384) = n := by omega
                simpa only [heq] using hrow
  ·
    by_cases hb4 : n < 588
    ·
      by_cases hb6 : n < 492
      ·
        by_cases hb8 : n < 444
        ·
          by_cases hb10 : n < 420
          ·
            by_cases hb12 : n < 408
            ·
              have hidx : n-396 < 12 := by omega
              have hrow := check98_396 ⟨n-396, hidx⟩
              change quick 7 98 (396+(n-396)) ≠ 90 at hrow
              have heq : 396 + (n-396) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-408 < 12 := by omega
              have hrow := check98_408 ⟨n-408, hidx⟩
              change quick 7 98 (408+(n-408)) ≠ 90 at hrow
              have heq : 408 + (n-408) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 432
            ·
              have hidx : n-420 < 12 := by omega
              have hrow := check98_420 ⟨n-420, hidx⟩
              change quick 7 98 (420+(n-420)) ≠ 90 at hrow
              have heq : 420 + (n-420) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-432 < 12 := by omega
              have hrow := check98_432 ⟨n-432, hidx⟩
              change quick 7 98 (432+(n-432)) ≠ 90 at hrow
              have heq : 432 + (n-432) = n := by omega
              simpa only [heq] using hrow
        ·
          by_cases hb10 : n < 468
          ·
            by_cases hb12 : n < 456
            ·
              have hidx : n-444 < 12 := by omega
              have hrow := check98_444 ⟨n-444, hidx⟩
              change quick 7 98 (444+(n-444)) ≠ 90 at hrow
              have heq : 444 + (n-444) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-456 < 12 := by omega
              have hrow := check98_456 ⟨n-456, hidx⟩
              change quick 7 98 (456+(n-456)) ≠ 90 at hrow
              have heq : 456 + (n-456) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 480
            ·
              have hidx : n-468 < 12 := by omega
              have hrow := check98_468 ⟨n-468, hidx⟩
              change quick 7 98 (468+(n-468)) ≠ 90 at hrow
              have heq : 468 + (n-468) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-480 < 12 := by omega
              have hrow := check98_480 ⟨n-480, hidx⟩
              change quick 7 98 (480+(n-480)) ≠ 90 at hrow
              have heq : 480 + (n-480) = n := by omega
              simpa only [heq] using hrow
      ·
        by_cases hb8 : n < 540
        ·
          by_cases hb10 : n < 516
          ·
            by_cases hb12 : n < 504
            ·
              have hidx : n-492 < 12 := by omega
              have hrow := check98_492 ⟨n-492, hidx⟩
              change quick 7 98 (492+(n-492)) ≠ 90 at hrow
              have heq : 492 + (n-492) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-504 < 12 := by omega
              have hrow := check98_504 ⟨n-504, hidx⟩
              change quick 7 98 (504+(n-504)) ≠ 90 at hrow
              have heq : 504 + (n-504) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 528
            ·
              have hidx : n-516 < 12 := by omega
              have hrow := check98_516 ⟨n-516, hidx⟩
              change quick 7 98 (516+(n-516)) ≠ 90 at hrow
              have heq : 516 + (n-516) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-528 < 12 := by omega
              have hrow := check98_528 ⟨n-528, hidx⟩
              change quick 7 98 (528+(n-528)) ≠ 90 at hrow
              have heq : 528 + (n-528) = n := by omega
              simpa only [heq] using hrow
        ·
          by_cases hb10 : n < 564
          ·
            by_cases hb12 : n < 552
            ·
              have hidx : n-540 < 12 := by omega
              have hrow := check98_540 ⟨n-540, hidx⟩
              change quick 7 98 (540+(n-540)) ≠ 90 at hrow
              have heq : 540 + (n-540) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-552 < 12 := by omega
              have hrow := check98_552 ⟨n-552, hidx⟩
              change quick 7 98 (552+(n-552)) ≠ 90 at hrow
              have heq : 552 + (n-552) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 576
            ·
              have hidx : n-564 < 12 := by omega
              have hrow := check98_564 ⟨n-564, hidx⟩
              change quick 7 98 (564+(n-564)) ≠ 90 at hrow
              have heq : 564 + (n-564) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-576 < 12 := by omega
              have hrow := check98_576 ⟨n-576, hidx⟩
              change quick 7 98 (576+(n-576)) ≠ 90 at hrow
              have heq : 576 + (n-576) = n := by omega
              simpa only [heq] using hrow
    ·
      by_cases hb6 : n < 684
      ·
        by_cases hb8 : n < 636
        ·
          by_cases hb10 : n < 612
          ·
            by_cases hb12 : n < 600
            ·
              have hidx : n-588 < 12 := by omega
              have hrow := check98_588 ⟨n-588, hidx⟩
              change quick 7 98 (588+(n-588)) ≠ 90 at hrow
              have heq : 588 + (n-588) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-600 < 12 := by omega
              have hrow := check98_600 ⟨n-600, hidx⟩
              change quick 7 98 (600+(n-600)) ≠ 90 at hrow
              have heq : 600 + (n-600) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 624
            ·
              have hidx : n-612 < 12 := by omega
              have hrow := check98_612 ⟨n-612, hidx⟩
              change quick 7 98 (612+(n-612)) ≠ 90 at hrow
              have heq : 612 + (n-612) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-624 < 12 := by omega
              have hrow := check98_624 ⟨n-624, hidx⟩
              change quick 7 98 (624+(n-624)) ≠ 90 at hrow
              have heq : 624 + (n-624) = n := by omega
              simpa only [heq] using hrow
        ·
          by_cases hb10 : n < 660
          ·
            by_cases hb12 : n < 648
            ·
              have hidx : n-636 < 12 := by omega
              have hrow := check98_636 ⟨n-636, hidx⟩
              change quick 7 98 (636+(n-636)) ≠ 90 at hrow
              have heq : 636 + (n-636) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-648 < 12 := by omega
              have hrow := check98_648 ⟨n-648, hidx⟩
              change quick 7 98 (648+(n-648)) ≠ 90 at hrow
              have heq : 648 + (n-648) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 672
            ·
              have hidx : n-660 < 12 := by omega
              have hrow := check98_660 ⟨n-660, hidx⟩
              change quick 7 98 (660+(n-660)) ≠ 90 at hrow
              have heq : 660 + (n-660) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-672 < 12 := by omega
              have hrow := check98_672 ⟨n-672, hidx⟩
              change quick 7 98 (672+(n-672)) ≠ 90 at hrow
              have heq : 672 + (n-672) = n := by omega
              simpa only [heq] using hrow
      ·
        by_cases hb8 : n < 732
        ·
          by_cases hb10 : n < 708
          ·
            by_cases hb12 : n < 696
            ·
              have hidx : n-684 < 12 := by omega
              have hrow := check98_684 ⟨n-684, hidx⟩
              change quick 7 98 (684+(n-684)) ≠ 90 at hrow
              have heq : 684 + (n-684) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-696 < 12 := by omega
              have hrow := check98_696 ⟨n-696, hidx⟩
              change quick 7 98 (696+(n-696)) ≠ 90 at hrow
              have heq : 696 + (n-696) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 720
            ·
              have hidx : n-708 < 12 := by omega
              have hrow := check98_708 ⟨n-708, hidx⟩
              change quick 7 98 (708+(n-708)) ≠ 90 at hrow
              have heq : 708 + (n-708) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-720 < 12 := by omega
              have hrow := check98_720 ⟨n-720, hidx⟩
              change quick 7 98 (720+(n-720)) ≠ 90 at hrow
              have heq : 720 + (n-720) = n := by omega
              simpa only [heq] using hrow
        ·
          by_cases hb10 : n < 756
          ·
            by_cases hb12 : n < 744
            ·
              have hidx : n-732 < 12 := by omega
              have hrow := check98_732 ⟨n-732, hidx⟩
              change quick 7 98 (732+(n-732)) ≠ 90 at hrow
              have heq : 732 + (n-732) = n := by omega
              simpa only [heq] using hrow
            ·
              have hidx : n-744 < 12 := by omega
              have hrow := check98_744 ⟨n-744, hidx⟩
              change quick 7 98 (744+(n-744)) ≠ 90 at hrow
              have heq : 744 + (n-744) = n := by omega
              simpa only [heq] using hrow
          ·
            by_cases hb12 : n < 768
            ·
              have hidx : n-756 < 12 := by omega
              have hrow := check98_756 ⟨n-756, hidx⟩
              change quick 7 98 (756+(n-756)) ≠ 90 at hrow
              have heq : 756 + (n-756) = n := by omega
              simpa only [heq] using hrow
            ·
              by_cases hb14 : n < 780
              ·
                have hidx : n-768 < 12 := by omega
                have hrow := check98_768 ⟨n-768, hidx⟩
                change quick 7 98 (768+(n-768)) ≠ 90 at hrow
                have heq : 768 + (n-768) = n := by omega
                simpa only [heq] using hrow
              ·
                have hidx : n-780 < 7 := by omega
                have hrow := check98_780 ⟨n-780, hidx⟩
                change quick 7 98 (780+(n-780)) ≠ 90 at hrow
                have heq : 780 + (n-780) = n := by omega
                simpa only [heq] using hrow
private theorem check28_0 : ∀ i : Fin 12, 42 ≤ quick 7 28 (699-(0+i.val)) := by decide +kernel
private theorem check28_12 : ∀ i : Fin 8, 42 ≤ quick 7 28 (699-(12+i.val)) := by decide +kernel

theorem check28 (i : Fin 20) : 42 ≤ quick 7 28 (699-(i.val)) := by
  have htop := i.isLt
  generalize he : i.val = n at *
  by_cases hb2 : n < 12
  ·
    have hidx : n-0 < 12 := by omega
    have hrow := check28_0 ⟨n-0, hidx⟩
    change 42 ≤ quick 7 28 (699-(0+(n-0))) at hrow
    have heq : 0 + (n-0) = n := by omega
    simpa only [heq] using hrow
  ·
    have hidx : n-12 < 8 := by omega
    have hrow := check28_12 ⟨n-12, hidx⟩
    change 42 ≤ quick 7 28 (699-(12+(n-12))) at hrow
    have heq : 12 + (n-12) = n := by omega
    simpa only [heq] using hrow
private theorem check79_0 : ∀ i : Fin 12, 91 ≤ quick 7 79 (787-(0+i.val)) := by decide +kernel
private theorem check79_12 : ∀ i : Fin 8, 91 ≤ quick 7 79 (787-(12+i.val)) := by decide +kernel

theorem check79 (i : Fin 20) : 91 ≤ quick 7 79 (787-(i.val)) := by
  have htop := i.isLt
  generalize he : i.val = n at *
  by_cases hb2 : n < 12
  ·
    have hidx : n-0 < 12 := by omega
    have hrow := check79_0 ⟨n-0, hidx⟩
    change 91 ≤ quick 7 79 (787-(0+(n-0))) at hrow
    have heq : 0 + (n-0) = n := by omega
    simpa only [heq] using hrow
  ·
    have hidx : n-12 < 8 := by omega
    have hrow := check79_12 ⟨n-12, hidx⟩
    change 91 ≤ quick 7 79 (787-(12+(n-12))) at hrow
    have heq : 12 + (n-12) = n := by omega
    simpa only [heq] using hrow

/-! Additional finite certificates for the sharp starting value 97.
The new 78-summand block is certified at the sufficient lower bound 94.
The two-root shortcut and every decision are checked by the Lean kernel. -/

private theorem check78_0 :
    ∀ i : Fin 12, 94 ≤ quick 7 78 (786-i.val) := by decide +kernel

private theorem check78_12 :
    ∀ i : Fin 8, 94 ≤ quick 7 78 (786-(12+i.val)) := by decide +kernel

theorem check78 (i : Fin 20) : 94 ≤ quick 7 78 (786-i.val) := by
  by_cases hi : i.val < 12
  · exact check78_0 ⟨i.val, hi⟩
  · have htop := i.isLt
    have hidx : i.val-12 < 8 := by omega
    have h := check78_12 ⟨i.val-12, hidx⟩
    change 94 ≤ quick 7 78 (786-(12+(i.val-12))) at h
    simpa only [show 12+(i.val-12) = i.val by omega] using h

/-- The only three head entries not transferred from the 98-summand head. -/
theorem check97Middle :
    ∀ i : Fin 3, quick 7 97 (783+i.val) ≠ 90 := by decide +kernel

/-- Exact numerical certificate for the sharpness witness. -/
theorem check96At775 : quick 7 96 775 = 90 := by decide +kernel

end Taxicab
