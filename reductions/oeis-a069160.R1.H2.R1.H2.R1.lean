import OMAReductions.R_oeis_a069160_R1_H2_R1
import Mathlib

/-
  Every n with 450 < n ≤ 600 has a prime strictly between n^2 and (n+1)^2.
  The leftover is every n > 600 (with 1 ≤ n).
-/

namespace OMA.R_oeis_a069160_R1_H2_R1_H2_R1

private theorem exists_451 : ∃ p : ℕ, Nat.Prime p ∧ 451 ^ 2 < p ∧ p < (451 + 1) ^ 2 :=
  ⟨203417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 : ∃ p : ℕ, Nat.Prime p ∧ 452 ^ 2 < p ∧ p < (452 + 1) ^ 2 :=
  ⟨204311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 : ∃ p : ℕ, Nat.Prime p ∧ 453 ^ 2 < p ∧ p < (453 + 1) ^ 2 :=
  ⟨205211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 : ∃ p : ℕ, Nat.Prime p ∧ 454 ^ 2 < p ∧ p < (454 + 1) ^ 2 :=
  ⟨206123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 : ∃ p : ℕ, Nat.Prime p ∧ 455 ^ 2 < p ∧ p < (455 + 1) ^ 2 :=
  ⟨207029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 : ∃ p : ℕ, Nat.Prime p ∧ 456 ^ 2 < p ∧ p < (456 + 1) ^ 2 :=
  ⟨207941, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 : ∃ p : ℕ, Nat.Prime p ∧ 457 ^ 2 < p ∧ p < (457 + 1) ^ 2 :=
  ⟨208877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 : ∃ p : ℕ, Nat.Prime p ∧ 458 ^ 2 < p ∧ p < (458 + 1) ^ 2 :=
  ⟨209767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 : ∃ p : ℕ, Nat.Prime p ∧ 459 ^ 2 < p ∧ p < (459 + 1) ^ 2 :=
  ⟨210709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 : ∃ p : ℕ, Nat.Prime p ∧ 460 ^ 2 < p ∧ p < (460 + 1) ^ 2 :=
  ⟨211619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 : ∃ p : ℕ, Nat.Prime p ∧ 461 ^ 2 < p ∧ p < (461 + 1) ^ 2 :=
  ⟨212557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 : ∃ p : ℕ, Nat.Prime p ∧ 462 ^ 2 < p ∧ p < (462 + 1) ^ 2 :=
  ⟨213449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 : ∃ p : ℕ, Nat.Prime p ∧ 463 ^ 2 < p ∧ p < (463 + 1) ^ 2 :=
  ⟨214373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 : ∃ p : ℕ, Nat.Prime p ∧ 464 ^ 2 < p ∧ p < (464 + 1) ^ 2 :=
  ⟨215297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 : ∃ p : ℕ, Nat.Prime p ∧ 465 ^ 2 < p ∧ p < (465 + 1) ^ 2 :=
  ⟨216233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 : ∃ p : ℕ, Nat.Prime p ∧ 466 ^ 2 < p ∧ p < (466 + 1) ^ 2 :=
  ⟨217157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 : ∃ p : ℕ, Nat.Prime p ∧ 467 ^ 2 < p ∧ p < (467 + 1) ^ 2 :=
  ⟨218107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 : ∃ p : ℕ, Nat.Prime p ∧ 468 ^ 2 < p ∧ p < (468 + 1) ^ 2 :=
  ⟨219031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 : ∃ p : ℕ, Nat.Prime p ∧ 469 ^ 2 < p ∧ p < (469 + 1) ^ 2 :=
  ⟨219971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 : ∃ p : ℕ, Nat.Prime p ∧ 470 ^ 2 < p ∧ p < (470 + 1) ^ 2 :=
  ⟨220901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 : ∃ p : ℕ, Nat.Prime p ∧ 471 ^ 2 < p ∧ p < (471 + 1) ^ 2 :=
  ⟨221849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 : ∃ p : ℕ, Nat.Prime p ∧ 472 ^ 2 < p ∧ p < (472 + 1) ^ 2 :=
  ⟨222787, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 : ∃ p : ℕ, Nat.Prime p ∧ 473 ^ 2 < p ∧ p < (473 + 1) ^ 2 :=
  ⟨223747, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 : ∃ p : ℕ, Nat.Prime p ∧ 474 ^ 2 < p ∧ p < (474 + 1) ^ 2 :=
  ⟨224677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 : ∃ p : ℕ, Nat.Prime p ∧ 475 ^ 2 < p ∧ p < (475 + 1) ^ 2 :=
  ⟨225629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 : ∃ p : ℕ, Nat.Prime p ∧ 476 ^ 2 < p ∧ p < (476 + 1) ^ 2 :=
  ⟨226601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 : ∃ p : ℕ, Nat.Prime p ∧ 477 ^ 2 < p ∧ p < (477 + 1) ^ 2 :=
  ⟨227531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 : ∃ p : ℕ, Nat.Prime p ∧ 478 ^ 2 < p ∧ p < (478 + 1) ^ 2 :=
  ⟨228509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 : ∃ p : ℕ, Nat.Prime p ∧ 479 ^ 2 < p ∧ p < (479 + 1) ^ 2 :=
  ⟨229459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 : ∃ p : ℕ, Nat.Prime p ∧ 480 ^ 2 < p ∧ p < (480 + 1) ^ 2 :=
  ⟨230431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 : ∃ p : ℕ, Nat.Prime p ∧ 481 ^ 2 < p ∧ p < (481 + 1) ^ 2 :=
  ⟨231367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 : ∃ p : ℕ, Nat.Prime p ∧ 482 ^ 2 < p ∧ p < (482 + 1) ^ 2 :=
  ⟨232333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 : ∃ p : ℕ, Nat.Prime p ∧ 483 ^ 2 < p ∧ p < (483 + 1) ^ 2 :=
  ⟨233293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 : ∃ p : ℕ, Nat.Prime p ∧ 484 ^ 2 < p ∧ p < (484 + 1) ^ 2 :=
  ⟨234259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 : ∃ p : ℕ, Nat.Prime p ∧ 485 ^ 2 < p ∧ p < (485 + 1) ^ 2 :=
  ⟨235231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 : ∃ p : ℕ, Nat.Prime p ∧ 486 ^ 2 < p ∧ p < (486 + 1) ^ 2 :=
  ⟨236207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 : ∃ p : ℕ, Nat.Prime p ∧ 487 ^ 2 < p ∧ p < (487 + 1) ^ 2 :=
  ⟨237173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 : ∃ p : ℕ, Nat.Prime p ∧ 488 ^ 2 < p ∧ p < (488 + 1) ^ 2 :=
  ⟨238151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 : ∃ p : ℕ, Nat.Prime p ∧ 489 ^ 2 < p ∧ p < (489 + 1) ^ 2 :=
  ⟨239137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 : ∃ p : ℕ, Nat.Prime p ∧ 490 ^ 2 < p ∧ p < (490 + 1) ^ 2 :=
  ⟨240101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 : ∃ p : ℕ, Nat.Prime p ∧ 491 ^ 2 < p ∧ p < (491 + 1) ^ 2 :=
  ⟨241093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 : ∃ p : ℕ, Nat.Prime p ∧ 492 ^ 2 < p ∧ p < (492 + 1) ^ 2 :=
  ⟨242069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 : ∃ p : ℕ, Nat.Prime p ∧ 493 ^ 2 < p ∧ p < (493 + 1) ^ 2 :=
  ⟨243073, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 : ∃ p : ℕ, Nat.Prime p ∧ 494 ^ 2 < p ∧ p < (494 + 1) ^ 2 :=
  ⟨244043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 : ∃ p : ℕ, Nat.Prime p ∧ 495 ^ 2 < p ∧ p < (495 + 1) ^ 2 :=
  ⟨245029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 : ∃ p : ℕ, Nat.Prime p ∧ 496 ^ 2 < p ∧ p < (496 + 1) ^ 2 :=
  ⟨246017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 : ∃ p : ℕ, Nat.Prime p ∧ 497 ^ 2 < p ∧ p < (497 + 1) ^ 2 :=
  ⟨247031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 : ∃ p : ℕ, Nat.Prime p ∧ 498 ^ 2 < p ∧ p < (498 + 1) ^ 2 :=
  ⟨248021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 : ∃ p : ℕ, Nat.Prime p ∧ 499 ^ 2 < p ∧ p < (499 + 1) ^ 2 :=
  ⟨249017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 : ∃ p : ℕ, Nat.Prime p ∧ 500 ^ 2 < p ∧ p < (500 + 1) ^ 2 :=
  ⟨250007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 : ∃ p : ℕ, Nat.Prime p ∧ 501 ^ 2 < p ∧ p < (501 + 1) ^ 2 :=
  ⟨251003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ p : ℕ, Nat.Prime p ∧ 502 ^ 2 < p ∧ p < (502 + 1) ^ 2 :=
  ⟨252013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ p : ℕ, Nat.Prime p ∧ 503 ^ 2 < p ∧ p < (503 + 1) ^ 2 :=
  ⟨253013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ p : ℕ, Nat.Prime p ∧ 504 ^ 2 < p ∧ p < (504 + 1) ^ 2 :=
  ⟨254021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ p : ℕ, Nat.Prime p ∧ 505 ^ 2 < p ∧ p < (505 + 1) ^ 2 :=
  ⟨255043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ p : ℕ, Nat.Prime p ∧ 506 ^ 2 < p ∧ p < (506 + 1) ^ 2 :=
  ⟨256049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ p : ℕ, Nat.Prime p ∧ 507 ^ 2 < p ∧ p < (507 + 1) ^ 2 :=
  ⟨257053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 : ∃ p : ℕ, Nat.Prime p ∧ 508 ^ 2 < p ∧ p < (508 + 1) ^ 2 :=
  ⟨258067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 : ∃ p : ℕ, Nat.Prime p ∧ 509 ^ 2 < p ∧ p < (509 + 1) ^ 2 :=
  ⟨259099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 : ∃ p : ℕ, Nat.Prime p ∧ 510 ^ 2 < p ∧ p < (510 + 1) ^ 2 :=
  ⟨260111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 : ∃ p : ℕ, Nat.Prime p ∧ 511 ^ 2 < p ∧ p < (511 + 1) ^ 2 :=
  ⟨261127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 : ∃ p : ℕ, Nat.Prime p ∧ 512 ^ 2 < p ∧ p < (512 + 1) ^ 2 :=
  ⟨262147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 : ∃ p : ℕ, Nat.Prime p ∧ 513 ^ 2 < p ∧ p < (513 + 1) ^ 2 :=
  ⟨263171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 : ∃ p : ℕ, Nat.Prime p ∧ 514 ^ 2 < p ∧ p < (514 + 1) ^ 2 :=
  ⟨264211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 : ∃ p : ℕ, Nat.Prime p ∧ 515 ^ 2 < p ∧ p < (515 + 1) ^ 2 :=
  ⟨265231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 : ∃ p : ℕ, Nat.Prime p ∧ 516 ^ 2 < p ∧ p < (516 + 1) ^ 2 :=
  ⟨266261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 : ∃ p : ℕ, Nat.Prime p ∧ 517 ^ 2 < p ∧ p < (517 + 1) ^ 2 :=
  ⟨267299, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 : ∃ p : ℕ, Nat.Prime p ∧ 518 ^ 2 < p ∧ p < (518 + 1) ^ 2 :=
  ⟨268343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 : ∃ p : ℕ, Nat.Prime p ∧ 519 ^ 2 < p ∧ p < (519 + 1) ^ 2 :=
  ⟨269377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 : ∃ p : ℕ, Nat.Prime p ∧ 520 ^ 2 < p ∧ p < (520 + 1) ^ 2 :=
  ⟨270407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 : ∃ p : ℕ, Nat.Prime p ∧ 521 ^ 2 < p ∧ p < (521 + 1) ^ 2 :=
  ⟨271451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 : ∃ p : ℕ, Nat.Prime p ∧ 522 ^ 2 < p ∧ p < (522 + 1) ^ 2 :=
  ⟨272507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 : ∃ p : ℕ, Nat.Prime p ∧ 523 ^ 2 < p ∧ p < (523 + 1) ^ 2 :=
  ⟨273551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 : ∃ p : ℕ, Nat.Prime p ∧ 524 ^ 2 < p ∧ p < (524 + 1) ^ 2 :=
  ⟨274579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 : ∃ p : ℕ, Nat.Prime p ∧ 525 ^ 2 < p ∧ p < (525 + 1) ^ 2 :=
  ⟨275641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 : ∃ p : ℕ, Nat.Prime p ∧ 526 ^ 2 < p ∧ p < (526 + 1) ^ 2 :=
  ⟨276707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 : ∃ p : ℕ, Nat.Prime p ∧ 527 ^ 2 < p ∧ p < (527 + 1) ^ 2 :=
  ⟨277741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 : ∃ p : ℕ, Nat.Prime p ∧ 528 ^ 2 < p ∧ p < (528 + 1) ^ 2 :=
  ⟨278801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 : ∃ p : ℕ, Nat.Prime p ∧ 529 ^ 2 < p ∧ p < (529 + 1) ^ 2 :=
  ⟨279847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 : ∃ p : ℕ, Nat.Prime p ∧ 530 ^ 2 < p ∧ p < (530 + 1) ^ 2 :=
  ⟨280909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 : ∃ p : ℕ, Nat.Prime p ∧ 531 ^ 2 < p ∧ p < (531 + 1) ^ 2 :=
  ⟨281971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 : ∃ p : ℕ, Nat.Prime p ∧ 532 ^ 2 < p ∧ p < (532 + 1) ^ 2 :=
  ⟨283027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 : ∃ p : ℕ, Nat.Prime p ∧ 533 ^ 2 < p ∧ p < (533 + 1) ^ 2 :=
  ⟨284093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 : ∃ p : ℕ, Nat.Prime p ∧ 534 ^ 2 < p ∧ p < (534 + 1) ^ 2 :=
  ⟨285161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 : ∃ p : ℕ, Nat.Prime p ∧ 535 ^ 2 < p ∧ p < (535 + 1) ^ 2 :=
  ⟨286243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 : ∃ p : ℕ, Nat.Prime p ∧ 536 ^ 2 < p ∧ p < (536 + 1) ^ 2 :=
  ⟨287297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 : ∃ p : ℕ, Nat.Prime p ∧ 537 ^ 2 < p ∧ p < (537 + 1) ^ 2 :=
  ⟨288383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 : ∃ p : ℕ, Nat.Prime p ∧ 538 ^ 2 < p ∧ p < (538 + 1) ^ 2 :=
  ⟨289453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 : ∃ p : ℕ, Nat.Prime p ∧ 539 ^ 2 < p ∧ p < (539 + 1) ^ 2 :=
  ⟨290527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 : ∃ p : ℕ, Nat.Prime p ∧ 540 ^ 2 < p ∧ p < (540 + 1) ^ 2 :=
  ⟨291619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 : ∃ p : ℕ, Nat.Prime p ∧ 541 ^ 2 < p ∧ p < (541 + 1) ^ 2 :=
  ⟨292693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 : ∃ p : ℕ, Nat.Prime p ∧ 542 ^ 2 < p ∧ p < (542 + 1) ^ 2 :=
  ⟨293767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 : ∃ p : ℕ, Nat.Prime p ∧ 543 ^ 2 < p ∧ p < (543 + 1) ^ 2 :=
  ⟨294859, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 : ∃ p : ℕ, Nat.Prime p ∧ 544 ^ 2 < p ∧ p < (544 + 1) ^ 2 :=
  ⟨295937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 : ∃ p : ℕ, Nat.Prime p ∧ 545 ^ 2 < p ∧ p < (545 + 1) ^ 2 :=
  ⟨297049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 : ∃ p : ℕ, Nat.Prime p ∧ 546 ^ 2 < p ∧ p < (546 + 1) ^ 2 :=
  ⟨298153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 : ∃ p : ℕ, Nat.Prime p ∧ 547 ^ 2 < p ∧ p < (547 + 1) ^ 2 :=
  ⟨299213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 : ∃ p : ℕ, Nat.Prime p ∧ 548 ^ 2 < p ∧ p < (548 + 1) ^ 2 :=
  ⟨300317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 : ∃ p : ℕ, Nat.Prime p ∧ 549 ^ 2 < p ∧ p < (549 + 1) ^ 2 :=
  ⟨301403, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 : ∃ p : ℕ, Nat.Prime p ∧ 550 ^ 2 < p ∧ p < (550 + 1) ^ 2 :=
  ⟨302507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 : ∃ p : ℕ, Nat.Prime p ∧ 551 ^ 2 < p ∧ p < (551 + 1) ^ 2 :=
  ⟨303613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 : ∃ p : ℕ, Nat.Prime p ∧ 552 ^ 2 < p ∧ p < (552 + 1) ^ 2 :=
  ⟨304709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 : ∃ p : ℕ, Nat.Prime p ∧ 553 ^ 2 < p ∧ p < (553 + 1) ^ 2 :=
  ⟨305821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 : ∃ p : ℕ, Nat.Prime p ∧ 554 ^ 2 < p ∧ p < (554 + 1) ^ 2 :=
  ⟨306919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 : ∃ p : ℕ, Nat.Prime p ∧ 555 ^ 2 < p ∧ p < (555 + 1) ^ 2 :=
  ⟨308027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 : ∃ p : ℕ, Nat.Prime p ∧ 556 ^ 2 < p ∧ p < (556 + 1) ^ 2 :=
  ⟨309137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 : ∃ p : ℕ, Nat.Prime p ∧ 557 ^ 2 < p ∧ p < (557 + 1) ^ 2 :=
  ⟨310273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 : ∃ p : ℕ, Nat.Prime p ∧ 558 ^ 2 < p ∧ p < (558 + 1) ^ 2 :=
  ⟨311371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 : ∃ p : ℕ, Nat.Prime p ∧ 559 ^ 2 < p ∧ p < (559 + 1) ^ 2 :=
  ⟨312509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 : ∃ p : ℕ, Nat.Prime p ∧ 560 ^ 2 < p ∧ p < (560 + 1) ^ 2 :=
  ⟨313603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 : ∃ p : ℕ, Nat.Prime p ∧ 561 ^ 2 < p ∧ p < (561 + 1) ^ 2 :=
  ⟨314723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 : ∃ p : ℕ, Nat.Prime p ∧ 562 ^ 2 < p ∧ p < (562 + 1) ^ 2 :=
  ⟨315851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 : ∃ p : ℕ, Nat.Prime p ∧ 563 ^ 2 < p ∧ p < (563 + 1) ^ 2 :=
  ⟨316991, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 : ∃ p : ℕ, Nat.Prime p ∧ 564 ^ 2 < p ∧ p < (564 + 1) ^ 2 :=
  ⟨318103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 : ∃ p : ℕ, Nat.Prime p ∧ 565 ^ 2 < p ∧ p < (565 + 1) ^ 2 :=
  ⟨319237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 : ∃ p : ℕ, Nat.Prime p ∧ 566 ^ 2 < p ∧ p < (566 + 1) ^ 2 :=
  ⟨320377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 : ∃ p : ℕ, Nat.Prime p ∧ 567 ^ 2 < p ∧ p < (567 + 1) ^ 2 :=
  ⟨321509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 : ∃ p : ℕ, Nat.Prime p ∧ 568 ^ 2 < p ∧ p < (568 + 1) ^ 2 :=
  ⟨322627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 : ∃ p : ℕ, Nat.Prime p ∧ 569 ^ 2 < p ∧ p < (569 + 1) ^ 2 :=
  ⟨323767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 : ∃ p : ℕ, Nat.Prime p ∧ 570 ^ 2 < p ∧ p < (570 + 1) ^ 2 :=
  ⟨324901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 : ∃ p : ℕ, Nat.Prime p ∧ 571 ^ 2 < p ∧ p < (571 + 1) ^ 2 :=
  ⟨326057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 : ∃ p : ℕ, Nat.Prime p ∧ 572 ^ 2 < p ∧ p < (572 + 1) ^ 2 :=
  ⟨327193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 : ∃ p : ℕ, Nat.Prime p ∧ 573 ^ 2 < p ∧ p < (573 + 1) ^ 2 :=
  ⟨328331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 : ∃ p : ℕ, Nat.Prime p ∧ 574 ^ 2 < p ∧ p < (574 + 1) ^ 2 :=
  ⟨329489, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 : ∃ p : ℕ, Nat.Prime p ∧ 575 ^ 2 < p ∧ p < (575 + 1) ^ 2 :=
  ⟨330641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 : ∃ p : ℕ, Nat.Prime p ∧ 576 ^ 2 < p ∧ p < (576 + 1) ^ 2 :=
  ⟨331777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 : ∃ p : ℕ, Nat.Prime p ∧ 577 ^ 2 < p ∧ p < (577 + 1) ^ 2 :=
  ⟨332933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 : ∃ p : ℕ, Nat.Prime p ∧ 578 ^ 2 < p ∧ p < (578 + 1) ^ 2 :=
  ⟨334093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 : ∃ p : ℕ, Nat.Prime p ∧ 579 ^ 2 < p ∧ p < (579 + 1) ^ 2 :=
  ⟨335249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 : ∃ p : ℕ, Nat.Prime p ∧ 580 ^ 2 < p ∧ p < (580 + 1) ^ 2 :=
  ⟨336403, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 : ∃ p : ℕ, Nat.Prime p ∧ 581 ^ 2 < p ∧ p < (581 + 1) ^ 2 :=
  ⟨337583, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 : ∃ p : ℕ, Nat.Prime p ∧ 582 ^ 2 < p ∧ p < (582 + 1) ^ 2 :=
  ⟨338731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 : ∃ p : ℕ, Nat.Prime p ∧ 583 ^ 2 < p ∧ p < (583 + 1) ^ 2 :=
  ⟨339907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 : ∃ p : ℕ, Nat.Prime p ∧ 584 ^ 2 < p ∧ p < (584 + 1) ^ 2 :=
  ⟨341057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 : ∃ p : ℕ, Nat.Prime p ∧ 585 ^ 2 < p ∧ p < (585 + 1) ^ 2 :=
  ⟨342233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 : ∃ p : ℕ, Nat.Prime p ∧ 586 ^ 2 < p ∧ p < (586 + 1) ^ 2 :=
  ⟨343411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 : ∃ p : ℕ, Nat.Prime p ∧ 587 ^ 2 < p ∧ p < (587 + 1) ^ 2 :=
  ⟨344587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 : ∃ p : ℕ, Nat.Prime p ∧ 588 ^ 2 < p ∧ p < (588 + 1) ^ 2 :=
  ⟨345749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 : ∃ p : ℕ, Nat.Prime p ∧ 589 ^ 2 < p ∧ p < (589 + 1) ^ 2 :=
  ⟨346933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 : ∃ p : ℕ, Nat.Prime p ∧ 590 ^ 2 < p ∧ p < (590 + 1) ^ 2 :=
  ⟨348149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 : ∃ p : ℕ, Nat.Prime p ∧ 591 ^ 2 < p ∧ p < (591 + 1) ^ 2 :=
  ⟨349291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 : ∃ p : ℕ, Nat.Prime p ∧ 592 ^ 2 < p ∧ p < (592 + 1) ^ 2 :=
  ⟨350503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 : ∃ p : ℕ, Nat.Prime p ∧ 593 ^ 2 < p ∧ p < (593 + 1) ^ 2 :=
  ⟨351653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 : ∃ p : ℕ, Nat.Prime p ∧ 594 ^ 2 < p ∧ p < (594 + 1) ^ 2 :=
  ⟨352837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 : ∃ p : ℕ, Nat.Prime p ∧ 595 ^ 2 < p ∧ p < (595 + 1) ^ 2 :=
  ⟨354031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 : ∃ p : ℕ, Nat.Prime p ∧ 596 ^ 2 < p ∧ p < (596 + 1) ^ 2 :=
  ⟨355261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 : ∃ p : ℕ, Nat.Prime p ∧ 597 ^ 2 < p ∧ p < (597 + 1) ^ 2 :=
  ⟨356441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 : ∃ p : ℕ, Nat.Prime p ∧ 598 ^ 2 < p ∧ p < (598 + 1) ^ 2 :=
  ⟨357611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 : ∃ p : ℕ, Nat.Prime p ∧ 599 ^ 2 < p ∧ p < (599 + 1) ^ 2 :=
  ⟨358811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 : ∃ p : ℕ, Nat.Prime p ∧ 600 ^ 2 < p ∧ p < (600 + 1) ^ 2 :=
  ⟨360007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_451_470 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 470) :
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470
private theorem exists_block_471_490 (n : ℕ) (hlo : 471 ≤ n) (hhi : n ≤ 490) :
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
  · exact exists_475
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
  · exact exists_481
  · exact exists_482
  · exact exists_483
  · exact exists_484
  · exact exists_485
  · exact exists_486
  · exact exists_487
  · exact exists_488
  · exact exists_489
  · exact exists_490
private theorem exists_block_491_510 (n : ℕ) (hlo : 491 ≤ n) (hhi : n ≤ 510) :
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_491
  · exact exists_492
  · exact exists_493
  · exact exists_494
  · exact exists_495
  · exact exists_496
  · exact exists_497
  · exact exists_498
  · exact exists_499
  · exact exists_500
  · exact exists_501
  · exact exists_502
  · exact exists_503
  · exact exists_504
  · exact exists_505
  · exact exists_506
  · exact exists_507
  · exact exists_508
  · exact exists_509
  · exact exists_510
private theorem exists_block_511_530 (n : ℕ) (hlo : 511 ≤ n) (hhi : n ≤ 530) :
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_511
  · exact exists_512
  · exact exists_513
  · exact exists_514
  · exact exists_515
  · exact exists_516
  · exact exists_517
  · exact exists_518
  · exact exists_519
  · exact exists_520
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
  · exact exists_526
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530
private theorem exists_block_531_550 (n : ℕ) (hlo : 531 ≤ n) (hhi : n ≤ 550) :
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_531
  · exact exists_532
  · exact exists_533
  · exact exists_534
  · exact exists_535
  · exact exists_536
  · exact exists_537
  · exact exists_538
  · exact exists_539
  · exact exists_540
  · exact exists_541
  · exact exists_542
  · exact exists_543
  · exact exists_544
  · exact exists_545
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550
private theorem exists_block_551_570 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 570) :
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
  · exact exists_560
  · exact exists_561
  · exact exists_562
  · exact exists_563
  · exact exists_564
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570
private theorem exists_block_571_590 (n : ℕ) (hlo : 571 ≤ n) (hhi : n ≤ 590) :
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
  · exact exists_581
  · exact exists_582
  · exact exists_583
  · exact exists_584
  · exact exists_585
  · exact exists_586
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
private theorem exists_block_591_600 (n : ℕ) (hlo : 591 ≤ n) (hhi : n ≤ 600) :
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600

private theorem exists_of_range (n : ℕ) (hn : 450 < n) (hN : n ≤ 600) :
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  rcases Nat.lt_or_ge n 471 with h471 | h471
  · exact exists_block_451_470 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h471)
  rcases Nat.lt_or_ge n 491 with h491 | h491
  · exact exists_block_471_490 n h471 (Nat.lt_succ_iff.mp h491)
  rcases Nat.lt_or_ge n 511 with h511 | h511
  · exact exists_block_491_510 n h491 (Nat.lt_succ_iff.mp h511)
  rcases Nat.lt_or_ge n 531 with h531 | h531
  · exact exists_block_511_530 n h511 (Nat.lt_succ_iff.mp h531)
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact exists_block_531_550 n h531 (Nat.lt_succ_iff.mp h551)
  rcases Nat.lt_or_ge n 571 with h571 | h571
  · exact exists_block_551_570 n h551 (Nat.lt_succ_iff.mp h571)
  rcases Nat.lt_or_ge n 591 with h591 | h591
  · exact exists_block_571_590 n h571 (Nat.lt_succ_iff.mp h591)
  exact exists_block_591_600 n h591 hN

def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 600 → ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → 1 ≤ n → ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a069160_R1_H2_R1.H2 := by
  intro h1 h2 n hn h1n
  rcases Nat.lt_or_ge 600 n with h | h
  · exact h2 n h h1n
  · exact h1 n hn h

end OMA.R_oeis_a069160_R1_H2_R1_H2_R1
