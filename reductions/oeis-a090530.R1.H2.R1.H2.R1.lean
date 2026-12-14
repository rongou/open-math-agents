import OMAReductions.R_oeis_a090530_R1_H2_R1
import Mathlib

/-
  Every prime p with 450 < p ≤ 600 has a multiple k of p with k - 1 and k + 1 prime.
  The leftover is every prime p > 600.
-/

namespace OMA.R_oeis_a090530_R1_H2_R1_H2_R1

private theorem exists_451 (hp : Nat.Prime 451) : ∃ k : ℕ, 0 < k ∧ 451 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_452 (hp : Nat.Prime 452) : ∃ k : ℕ, 0 < k ∧ 452 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_453 (hp : Nat.Prime 453) : ∃ k : ℕ, 0 < k ∧ 453 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_454 (hp : Nat.Prime 454) : ∃ k : ℕ, 0 < k ∧ 454 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_455 (hp : Nat.Prime 455) : ∃ k : ℕ, 0 < k ∧ 455 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_456 (hp : Nat.Prime 456) : ∃ k : ℕ, 0 < k ∧ 456 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_457 (hp : Nat.Prime 457) : ∃ k : ℕ, 0 < k ∧ 457 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨13710, by norm_num, ⟨30, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_458 (hp : Nat.Prime 458) : ∃ k : ℕ, 0 < k ∧ 458 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_459 (hp : Nat.Prime 459) : ∃ k : ℕ, 0 < k ∧ 459 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_460 (hp : Nat.Prime 460) : ∃ k : ℕ, 0 < k ∧ 460 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_461 (hp : Nat.Prime 461) : ∃ k : ℕ, 0 < k ∧ 461 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨13830, by norm_num, ⟨30, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_462 (hp : Nat.Prime 462) : ∃ k : ℕ, 0 < k ∧ 462 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_463 (hp : Nat.Prime 463) : ∃ k : ℕ, 0 < k ∧ 463 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨30558, by norm_num, ⟨66, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_464 (hp : Nat.Prime 464) : ∃ k : ℕ, 0 < k ∧ 464 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_465 (hp : Nat.Prime 465) : ∃ k : ℕ, 0 < k ∧ 465 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_466 (hp : Nat.Prime 466) : ∃ k : ℕ, 0 < k ∧ 466 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_467 (hp : Nat.Prime 467) : ∃ k : ℕ, 0 < k ∧ 467 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨2802, by norm_num, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_468 (hp : Nat.Prime 468) : ∃ k : ℕ, 0 < k ∧ 468 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_469 (hp : Nat.Prime 469) : ∃ k : ℕ, 0 < k ∧ 469 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_470 (hp : Nat.Prime 470) : ∃ k : ℕ, 0 < k ∧ 470 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_471 (hp : Nat.Prime 471) : ∃ k : ℕ, 0 < k ∧ 471 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_472 (hp : Nat.Prime 472) : ∃ k : ℕ, 0 < k ∧ 472 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_473 (hp : Nat.Prime 473) : ∃ k : ℕ, 0 < k ∧ 473 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_474 (hp : Nat.Prime 474) : ∃ k : ℕ, 0 < k ∧ 474 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_475 (hp : Nat.Prime 475) : ∃ k : ℕ, 0 < k ∧ 475 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_476 (hp : Nat.Prime 476) : ∃ k : ℕ, 0 < k ∧ 476 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_477 (hp : Nat.Prime 477) : ∃ k : ℕ, 0 < k ∧ 477 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_478 (hp : Nat.Prime 478) : ∃ k : ℕ, 0 < k ∧ 478 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_479 (hp : Nat.Prime 479) : ∃ k : ℕ, 0 < k ∧ 479 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨37362, by norm_num, ⟨78, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_480 (hp : Nat.Prime 480) : ∃ k : ℕ, 0 < k ∧ 480 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_481 (hp : Nat.Prime 481) : ∃ k : ℕ, 0 < k ∧ 481 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_482 (hp : Nat.Prime 482) : ∃ k : ℕ, 0 < k ∧ 482 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_483 (hp : Nat.Prime 483) : ∃ k : ℕ, 0 < k ∧ 483 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_484 (hp : Nat.Prime 484) : ∃ k : ℕ, 0 < k ∧ 484 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_485 (hp : Nat.Prime 485) : ∃ k : ℕ, 0 < k ∧ 485 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_486 (hp : Nat.Prime 486) : ∃ k : ℕ, 0 < k ∧ 486 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_487 (hp : Nat.Prime 487) : ∃ k : ℕ, 0 < k ∧ 487 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨32142, by norm_num, ⟨66, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_488 (hp : Nat.Prime 488) : ∃ k : ℕ, 0 < k ∧ 488 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_489 (hp : Nat.Prime 489) : ∃ k : ℕ, 0 < k ∧ 489 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_490 (hp : Nat.Prime 490) : ∃ k : ℕ, 0 < k ∧ 490 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_491 (hp : Nat.Prime 491) : ∃ k : ℕ, 0 < k ∧ 491 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨8838, by norm_num, ⟨18, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_492 (hp : Nat.Prime 492) : ∃ k : ℕ, 0 < k ∧ 492 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_493 (hp : Nat.Prime 493) : ∃ k : ℕ, 0 < k ∧ 493 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_494 (hp : Nat.Prime 494) : ∃ k : ℕ, 0 < k ∧ 494 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_495 (hp : Nat.Prime 495) : ∃ k : ℕ, 0 < k ∧ 495 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_496 (hp : Nat.Prime 496) : ∃ k : ℕ, 0 < k ∧ 496 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_497 (hp : Nat.Prime 497) : ∃ k : ℕ, 0 < k ∧ 497 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_498 (hp : Nat.Prime 498) : ∃ k : ℕ, 0 < k ∧ 498 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_499 (hp : Nat.Prime 499) : ∃ k : ℕ, 0 < k ∧ 499 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨38922, by norm_num, ⟨78, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_500 (hp : Nat.Prime 500) : ∃ k : ℕ, 0 < k ∧ 500 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_501 (hp : Nat.Prime 501) : ∃ k : ℕ, 0 < k ∧ 501 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_502 (hp : Nat.Prime 502) : ∃ k : ℕ, 0 < k ∧ 502 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_503 (hp : Nat.Prime 503) : ∃ k : ℕ, 0 < k ∧ 503 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨12072, by norm_num, ⟨24, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_504 (hp : Nat.Prime 504) : ∃ k : ℕ, 0 < k ∧ 504 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_505 (hp : Nat.Prime 505) : ∃ k : ℕ, 0 < k ∧ 505 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_506 (hp : Nat.Prime 506) : ∃ k : ℕ, 0 < k ∧ 506 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_507 (hp : Nat.Prime 507) : ∃ k : ℕ, 0 < k ∧ 507 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_508 (hp : Nat.Prime 508) : ∃ k : ℕ, 0 < k ∧ 508 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_509 (hp : Nat.Prime 509) : ∃ k : ℕ, 0 < k ∧ 509 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨15270, by norm_num, ⟨30, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_510 (hp : Nat.Prime 510) : ∃ k : ℕ, 0 < k ∧ 510 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_511 (hp : Nat.Prime 511) : ∃ k : ℕ, 0 < k ∧ 511 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_512 (hp : Nat.Prime 512) : ∃ k : ℕ, 0 < k ∧ 512 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_513 (hp : Nat.Prime 513) : ∃ k : ℕ, 0 < k ∧ 513 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_514 (hp : Nat.Prime 514) : ∃ k : ℕ, 0 < k ∧ 514 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_515 (hp : Nat.Prime 515) : ∃ k : ℕ, 0 < k ∧ 515 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_516 (hp : Nat.Prime 516) : ∃ k : ℕ, 0 < k ∧ 516 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_517 (hp : Nat.Prime 517) : ∃ k : ℕ, 0 < k ∧ 517 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_518 (hp : Nat.Prime 518) : ∃ k : ℕ, 0 < k ∧ 518 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_519 (hp : Nat.Prime 519) : ∃ k : ℕ, 0 < k ∧ 519 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_520 (hp : Nat.Prime 520) : ∃ k : ℕ, 0 < k ∧ 520 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_521 (hp : Nat.Prime 521) : ∃ k : ℕ, 0 < k ∧ 521 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨40638, by norm_num, ⟨78, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_522 (hp : Nat.Prime 522) : ∃ k : ℕ, 0 < k ∧ 522 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_523 (hp : Nat.Prime 523) : ∃ k : ℕ, 0 < k ∧ 523 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨109830, by norm_num, ⟨210, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_524 (hp : Nat.Prime 524) : ∃ k : ℕ, 0 < k ∧ 524 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_525 (hp : Nat.Prime 525) : ∃ k : ℕ, 0 < k ∧ 525 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_526 (hp : Nat.Prime 526) : ∃ k : ℕ, 0 < k ∧ 526 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_527 (hp : Nat.Prime 527) : ∃ k : ℕ, 0 < k ∧ 527 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_528 (hp : Nat.Prime 528) : ∃ k : ℕ, 0 < k ∧ 528 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_529 (hp : Nat.Prime 529) : ∃ k : ℕ, 0 < k ∧ 529 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_530 (hp : Nat.Prime 530) : ∃ k : ℕ, 0 < k ∧ 530 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_531 (hp : Nat.Prime 531) : ∃ k : ℕ, 0 < k ∧ 531 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_532 (hp : Nat.Prime 532) : ∃ k : ℕ, 0 < k ∧ 532 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_533 (hp : Nat.Prime 533) : ∃ k : ℕ, 0 < k ∧ 533 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_534 (hp : Nat.Prime 534) : ∃ k : ℕ, 0 < k ∧ 534 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_535 (hp : Nat.Prime 535) : ∃ k : ℕ, 0 < k ∧ 535 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_536 (hp : Nat.Prime 536) : ∃ k : ℕ, 0 < k ∧ 536 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_537 (hp : Nat.Prime 537) : ∃ k : ℕ, 0 < k ∧ 537 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_538 (hp : Nat.Prime 538) : ∃ k : ℕ, 0 < k ∧ 538 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_539 (hp : Nat.Prime 539) : ∃ k : ℕ, 0 < k ∧ 539 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_540 (hp : Nat.Prime 540) : ∃ k : ℕ, 0 < k ∧ 540 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_541 (hp : Nat.Prime 541) : ∃ k : ℕ, 0 < k ∧ 541 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨16230, by norm_num, ⟨30, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_542 (hp : Nat.Prime 542) : ∃ k : ℕ, 0 < k ∧ 542 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_543 (hp : Nat.Prime 543) : ∃ k : ℕ, 0 < k ∧ 543 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_544 (hp : Nat.Prime 544) : ∃ k : ℕ, 0 < k ∧ 544 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_545 (hp : Nat.Prime 545) : ∃ k : ℕ, 0 < k ∧ 545 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_546 (hp : Nat.Prime 546) : ∃ k : ℕ, 0 < k ∧ 546 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_547 (hp : Nat.Prime 547) : ∃ k : ℕ, 0 < k ∧ 547 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨85332, by norm_num, ⟨156, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_548 (hp : Nat.Prime 548) : ∃ k : ℕ, 0 < k ∧ 548 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_549 (hp : Nat.Prime 549) : ∃ k : ℕ, 0 < k ∧ 549 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_550 (hp : Nat.Prime 550) : ∃ k : ℕ, 0 < k ∧ 550 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_551 (hp : Nat.Prime 551) : ∃ k : ℕ, 0 < k ∧ 551 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_552 (hp : Nat.Prime 552) : ∃ k : ℕ, 0 < k ∧ 552 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_553 (hp : Nat.Prime 553) : ∃ k : ℕ, 0 < k ∧ 553 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_554 (hp : Nat.Prime 554) : ∃ k : ℕ, 0 < k ∧ 554 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_555 (hp : Nat.Prime 555) : ∃ k : ℕ, 0 < k ∧ 555 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_556 (hp : Nat.Prime 556) : ∃ k : ℕ, 0 < k ∧ 556 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_557 (hp : Nat.Prime 557) : ∃ k : ℕ, 0 < k ∧ 557 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨50130, by norm_num, ⟨90, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_558 (hp : Nat.Prime 558) : ∃ k : ℕ, 0 < k ∧ 558 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_559 (hp : Nat.Prime 559) : ∃ k : ℕ, 0 < k ∧ 559 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_560 (hp : Nat.Prime 560) : ∃ k : ℕ, 0 < k ∧ 560 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_561 (hp : Nat.Prime 561) : ∃ k : ℕ, 0 < k ∧ 561 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_562 (hp : Nat.Prime 562) : ∃ k : ℕ, 0 < k ∧ 562 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_563 (hp : Nat.Prime 563) : ∃ k : ℕ, 0 < k ∧ 563 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨121608, by norm_num, ⟨216, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_564 (hp : Nat.Prime 564) : ∃ k : ℕ, 0 < k ∧ 564 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_565 (hp : Nat.Prime 565) : ∃ k : ℕ, 0 < k ∧ 565 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_566 (hp : Nat.Prime 566) : ∃ k : ℕ, 0 < k ∧ 566 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_567 (hp : Nat.Prime 567) : ∃ k : ℕ, 0 < k ∧ 567 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_568 (hp : Nat.Prime 568) : ∃ k : ℕ, 0 < k ∧ 568 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_569 (hp : Nat.Prime 569) : ∃ k : ℕ, 0 < k ∧ 569 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨6828, by norm_num, ⟨12, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_570 (hp : Nat.Prime 570) : ∃ k : ℕ, 0 < k ∧ 570 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_571 (hp : Nat.Prime 571) : ∃ k : ℕ, 0 < k ∧ 571 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨27408, by norm_num, ⟨48, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_572 (hp : Nat.Prime 572) : ∃ k : ℕ, 0 < k ∧ 572 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_573 (hp : Nat.Prime 573) : ∃ k : ℕ, 0 < k ∧ 573 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_574 (hp : Nat.Prime 574) : ∃ k : ℕ, 0 < k ∧ 574 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_575 (hp : Nat.Prime 575) : ∃ k : ℕ, 0 < k ∧ 575 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_576 (hp : Nat.Prime 576) : ∃ k : ℕ, 0 < k ∧ 576 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_577 (hp : Nat.Prime 577) : ∃ k : ℕ, 0 < k ∧ 577 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨3462, by norm_num, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_578 (hp : Nat.Prime 578) : ∃ k : ℕ, 0 < k ∧ 578 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_579 (hp : Nat.Prime 579) : ∃ k : ℕ, 0 < k ∧ 579 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_580 (hp : Nat.Prime 580) : ∃ k : ℕ, 0 < k ∧ 580 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_581 (hp : Nat.Prime 581) : ∃ k : ℕ, 0 < k ∧ 581 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_582 (hp : Nat.Prime 582) : ∃ k : ℕ, 0 < k ∧ 582 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_583 (hp : Nat.Prime 583) : ∃ k : ℕ, 0 < k ∧ 583 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_584 (hp : Nat.Prime 584) : ∃ k : ℕ, 0 < k ∧ 584 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_585 (hp : Nat.Prime 585) : ∃ k : ℕ, 0 < k ∧ 585 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_586 (hp : Nat.Prime 586) : ∃ k : ℕ, 0 < k ∧ 586 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_587 (hp : Nat.Prime 587) : ∃ k : ℕ, 0 < k ∧ 587 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨91572, by norm_num, ⟨156, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_588 (hp : Nat.Prime 588) : ∃ k : ℕ, 0 < k ∧ 588 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_589 (hp : Nat.Prime 589) : ∃ k : ℕ, 0 < k ∧ 589 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_590 (hp : Nat.Prime 590) : ∃ k : ℕ, 0 < k ∧ 590 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_591 (hp : Nat.Prime 591) : ∃ k : ℕ, 0 < k ∧ 591 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_592 (hp : Nat.Prime 592) : ∃ k : ℕ, 0 < k ∧ 592 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_593 (hp : Nat.Prime 593) : ∃ k : ℕ, 0 < k ∧ 593 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨3558, by norm_num, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_594 (hp : Nat.Prime 594) : ∃ k : ℕ, 0 < k ∧ 594 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_595 (hp : Nat.Prime 595) : ∃ k : ℕ, 0 < k ∧ 595 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_596 (hp : Nat.Prime 596) : ∃ k : ℕ, 0 < k ∧ 596 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_597 (hp : Nat.Prime 597) : ∃ k : ℕ, 0 < k ∧ 597 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_598 (hp : Nat.Prime 598) : ∃ k : ℕ, 0 < k ∧ 598 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_599 (hp : Nat.Prime 599) : ∃ k : ℕ, 0 < k ∧ 599 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨28752, by norm_num, ⟨48, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_600 (hp : Nat.Prime 600) : ∃ k : ℕ, 0 < k ∧ 600 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_block_451_470 (p : ℕ) (hlo : 451 ≤ p) (hhi : p ≤ 470) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  interval_cases p
  · exact exists_451 hp
  · exact exists_452 hp
  · exact exists_453 hp
  · exact exists_454 hp
  · exact exists_455 hp
  · exact exists_456 hp
  · exact exists_457 hp
  · exact exists_458 hp
  · exact exists_459 hp
  · exact exists_460 hp
  · exact exists_461 hp
  · exact exists_462 hp
  · exact exists_463 hp
  · exact exists_464 hp
  · exact exists_465 hp
  · exact exists_466 hp
  · exact exists_467 hp
  · exact exists_468 hp
  · exact exists_469 hp
  · exact exists_470 hp
private theorem exists_block_471_490 (p : ℕ) (hlo : 471 ≤ p) (hhi : p ≤ 490) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  interval_cases p
  · exact exists_471 hp
  · exact exists_472 hp
  · exact exists_473 hp
  · exact exists_474 hp
  · exact exists_475 hp
  · exact exists_476 hp
  · exact exists_477 hp
  · exact exists_478 hp
  · exact exists_479 hp
  · exact exists_480 hp
  · exact exists_481 hp
  · exact exists_482 hp
  · exact exists_483 hp
  · exact exists_484 hp
  · exact exists_485 hp
  · exact exists_486 hp
  · exact exists_487 hp
  · exact exists_488 hp
  · exact exists_489 hp
  · exact exists_490 hp
private theorem exists_block_491_510 (p : ℕ) (hlo : 491 ≤ p) (hhi : p ≤ 510) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  interval_cases p
  · exact exists_491 hp
  · exact exists_492 hp
  · exact exists_493 hp
  · exact exists_494 hp
  · exact exists_495 hp
  · exact exists_496 hp
  · exact exists_497 hp
  · exact exists_498 hp
  · exact exists_499 hp
  · exact exists_500 hp
  · exact exists_501 hp
  · exact exists_502 hp
  · exact exists_503 hp
  · exact exists_504 hp
  · exact exists_505 hp
  · exact exists_506 hp
  · exact exists_507 hp
  · exact exists_508 hp
  · exact exists_509 hp
  · exact exists_510 hp
private theorem exists_block_511_530 (p : ℕ) (hlo : 511 ≤ p) (hhi : p ≤ 530) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  interval_cases p
  · exact exists_511 hp
  · exact exists_512 hp
  · exact exists_513 hp
  · exact exists_514 hp
  · exact exists_515 hp
  · exact exists_516 hp
  · exact exists_517 hp
  · exact exists_518 hp
  · exact exists_519 hp
  · exact exists_520 hp
  · exact exists_521 hp
  · exact exists_522 hp
  · exact exists_523 hp
  · exact exists_524 hp
  · exact exists_525 hp
  · exact exists_526 hp
  · exact exists_527 hp
  · exact exists_528 hp
  · exact exists_529 hp
  · exact exists_530 hp
private theorem exists_block_531_550 (p : ℕ) (hlo : 531 ≤ p) (hhi : p ≤ 550) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  interval_cases p
  · exact exists_531 hp
  · exact exists_532 hp
  · exact exists_533 hp
  · exact exists_534 hp
  · exact exists_535 hp
  · exact exists_536 hp
  · exact exists_537 hp
  · exact exists_538 hp
  · exact exists_539 hp
  · exact exists_540 hp
  · exact exists_541 hp
  · exact exists_542 hp
  · exact exists_543 hp
  · exact exists_544 hp
  · exact exists_545 hp
  · exact exists_546 hp
  · exact exists_547 hp
  · exact exists_548 hp
  · exact exists_549 hp
  · exact exists_550 hp
private theorem exists_block_551_570 (p : ℕ) (hlo : 551 ≤ p) (hhi : p ≤ 570) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  interval_cases p
  · exact exists_551 hp
  · exact exists_552 hp
  · exact exists_553 hp
  · exact exists_554 hp
  · exact exists_555 hp
  · exact exists_556 hp
  · exact exists_557 hp
  · exact exists_558 hp
  · exact exists_559 hp
  · exact exists_560 hp
  · exact exists_561 hp
  · exact exists_562 hp
  · exact exists_563 hp
  · exact exists_564 hp
  · exact exists_565 hp
  · exact exists_566 hp
  · exact exists_567 hp
  · exact exists_568 hp
  · exact exists_569 hp
  · exact exists_570 hp
private theorem exists_block_571_590 (p : ℕ) (hlo : 571 ≤ p) (hhi : p ≤ 590) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  interval_cases p
  · exact exists_571 hp
  · exact exists_572 hp
  · exact exists_573 hp
  · exact exists_574 hp
  · exact exists_575 hp
  · exact exists_576 hp
  · exact exists_577 hp
  · exact exists_578 hp
  · exact exists_579 hp
  · exact exists_580 hp
  · exact exists_581 hp
  · exact exists_582 hp
  · exact exists_583 hp
  · exact exists_584 hp
  · exact exists_585 hp
  · exact exists_586 hp
  · exact exists_587 hp
  · exact exists_588 hp
  · exact exists_589 hp
  · exact exists_590 hp
private theorem exists_block_591_600 (p : ℕ) (hlo : 591 ≤ p) (hhi : p ≤ 600) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  interval_cases p
  · exact exists_591 hp
  · exact exists_592 hp
  · exact exists_593 hp
  · exact exists_594 hp
  · exact exists_595 hp
  · exact exists_596 hp
  · exact exists_597 hp
  · exact exists_598 hp
  · exact exists_599 hp
  · exact exists_600 hp

private theorem exists_of_range (p : ℕ) (hn : 450 < p) (hN : p ≤ 600) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  rcases Nat.lt_or_ge p 471 with h471 | h471
  · exact exists_block_451_470 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h471) hp
  rcases Nat.lt_or_ge p 491 with h491 | h491
  · exact exists_block_471_490 p h471 (Nat.lt_succ_iff.mp h491) hp
  rcases Nat.lt_or_ge p 511 with h511 | h511
  · exact exists_block_491_510 p h491 (Nat.lt_succ_iff.mp h511) hp
  rcases Nat.lt_or_ge p 531 with h531 | h531
  · exact exists_block_511_530 p h511 (Nat.lt_succ_iff.mp h531) hp
  rcases Nat.lt_or_ge p 551 with h551 | h551
  · exact exists_block_531_550 p h531 (Nat.lt_succ_iff.mp h551) hp
  rcases Nat.lt_or_ge p 571 with h571 | h571
  · exact exists_block_551_570 p h551 (Nat.lt_succ_iff.mp h571) hp
  rcases Nat.lt_or_ge p 591 with h591 | h591
  · exact exists_block_571_590 p h571 (Nat.lt_succ_iff.mp h591) hp
  exact exists_block_591_600 p h591 hN hp

def H1 : Prop :=
  ∀ p : ℕ, 450 < p → p ≤ 600 → Nat.Prime p → ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime → ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime

theorem H1_holds : H1 := by
  intro p hn hN hp
  exact exists_of_range p hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a090530_R1_H2_R1.H2 := by
  intro h1 h2 p hl hp
  rcases Nat.lt_or_ge 600 p with h | h
  · exact h2 p h hp
  · exact h1 p hl h hp

end OMA.R_oeis_a090530_R1_H2_R1_H2_R1
