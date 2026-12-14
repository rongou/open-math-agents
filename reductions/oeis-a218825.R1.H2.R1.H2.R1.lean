import OMAReductions.R_oeis_a218825_R1_H2_R1
import Mathlib

/-
  Every n with 499 < n ≤ 649 has primes p, q with p + 2q + 1 = 2n and p^2 + 60q^2 prime.
  The leftover is every n > 649.
-/

namespace OMA.R_oeis_a218825_R1_H2_R1_H2_R1

private theorem exists_500 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 500 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨977, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 501 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨997, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 502 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨997, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 503 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨967, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 504 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨829, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 505 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨971, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 506 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨953, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 507 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨991, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 508 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1009, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 509 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨971, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 510 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1013, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 511 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨887, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 512 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1019, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 513 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1021, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 514 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1013, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 515 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨991, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 516 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨997, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 517 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨947, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 518 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1031, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 519 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1033, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 520 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨977, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 521 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1019, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 522 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1033, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 523 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1031, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 524 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨953, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 525 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨991, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 526 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨977, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 527 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1049, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 528 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1009, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 529 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1051, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 530 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1049, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 531 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1051, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 532 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1049, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 533 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1039, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 534 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1033, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 535 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1031, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 536 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1061, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 537 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1039, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 538 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1061, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 539 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1063, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 540 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1069, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 541 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨887, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 542 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1049, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 543 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1063, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 544 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1061, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 545 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1031, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 546 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1033, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 547 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1019, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 548 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1061, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 549 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1093, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 550 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1093, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 551 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1091, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 552 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1097, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 553 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨827, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 554 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1103, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 555 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1051, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 556 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨857, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 557 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1051, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 558 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1093, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 559 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1103, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 560 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1109, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 561 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1039, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 562 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1117, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 563 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1087, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 564 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1033, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 565 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨971, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 566 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1117, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 567 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1123, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 568 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1109, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 569 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1103, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 570 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1021, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 571 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1103, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 572 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1117, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 573 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1063, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 574 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1061, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 575 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1103, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 576 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1117, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 577 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1019, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 578 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1069, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 579 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1063, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 580 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1153, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 581 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1151, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 582 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1153, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 583 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1091, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 584 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1033, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 585 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨787, 191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 586 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1109, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 587 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1163, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 588 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1129, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 589 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1091, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 590 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1093, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 591 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1087, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 592 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨821, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 593 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1181, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 594 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1181, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 595 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1163, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 596 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1187, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 597 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1171, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 598 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨977, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 599 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1171, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 600 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1193, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 601 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨947, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 602 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1193, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 603 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1201, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 604 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1201, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 605 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1171, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 606 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1153, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 607 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1091, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 608 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1201, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 609 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1051, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 610 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1213, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 611 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1103, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 612 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1213, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 613 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1031, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 614 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1201, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 615 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1123, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 616 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1193, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 617 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1229, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 618 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨937, 149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 619 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1151, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 620 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1229, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 621 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1237, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 622 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1237, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 623 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1223, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 624 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1237, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 625 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1163, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 626 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1237, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 627 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1249, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 628 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1193, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 629 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1231, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 630 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1153, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 631 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1187, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 632 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1237, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 633 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1231, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 634 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1061, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 635 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1259, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 636 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1249, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 637 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨971, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 638 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1217, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 639 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1231, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 640 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1193, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 641 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1259, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 642 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1249, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 643 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1223, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 644 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1229, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 645 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1283, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 646 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1217, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 647 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1231, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 648 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1153, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 649 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1259, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_500_519 (n : ℕ) (hlo : 500 ≤ n) (hhi : n ≤ 519) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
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
  · exact exists_511
  · exact exists_512
  · exact exists_513
  · exact exists_514
  · exact exists_515
  · exact exists_516
  · exact exists_517
  · exact exists_518
  · exact exists_519
private theorem exists_block_520_539 (n : ℕ) (hlo : 520 ≤ n) (hhi : n ≤ 539) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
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
  · exact exists_531
  · exact exists_532
  · exact exists_533
  · exact exists_534
  · exact exists_535
  · exact exists_536
  · exact exists_537
  · exact exists_538
  · exact exists_539
private theorem exists_block_540_559 (n : ℕ) (hlo : 540 ≤ n) (hhi : n ≤ 559) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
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
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
private theorem exists_block_560_579 (n : ℕ) (hlo : 560 ≤ n) (hhi : n ≤ 579) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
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
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
private theorem exists_block_580_599 (n : ℕ) (hlo : 580 ≤ n) (hhi : n ≤ 599) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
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
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
private theorem exists_block_600_619 (n : ℕ) (hlo : 600 ≤ n) (hhi : n ≤ 619) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
  · exact exists_600
  · exact exists_601
  · exact exists_602
  · exact exists_603
  · exact exists_604
  · exact exists_605
  · exact exists_606
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
  · exact exists_611
  · exact exists_612
  · exact exists_613
  · exact exists_614
  · exact exists_615
  · exact exists_616
  · exact exists_617
  · exact exists_618
  · exact exists_619
private theorem exists_block_620_639 (n : ℕ) (hlo : 620 ≤ n) (hhi : n ≤ 639) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
  · exact exists_620
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
  · exact exists_626
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
  · exact exists_631
  · exact exists_632
  · exact exists_633
  · exact exists_634
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
private theorem exists_block_640_649 (n : ℕ) (hlo : 640 ≤ n) (hhi : n ≤ 649) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
  · exact exists_640
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649

private theorem exists_of_range (n : ℕ) (hn : 499 < n) (hN : n ≤ 649) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  rcases Nat.lt_or_ge n 520 with h520 | h520
  · exact exists_block_500_519 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h520)
  rcases Nat.lt_or_ge n 540 with h540 | h540
  · exact exists_block_520_539 n h520 (Nat.lt_succ_iff.mp h540)
  rcases Nat.lt_or_ge n 560 with h560 | h560
  · exact exists_block_540_559 n h540 (Nat.lt_succ_iff.mp h560)
  rcases Nat.lt_or_ge n 580 with h580 | h580
  · exact exists_block_560_579 n h560 (Nat.lt_succ_iff.mp h580)
  rcases Nat.lt_or_ge n 600 with h600 | h600
  · exact exists_block_580_599 n h580 (Nat.lt_succ_iff.mp h600)
  rcases Nat.lt_or_ge n 620 with h620 | h620
  · exact exists_block_600_619 n h600 (Nat.lt_succ_iff.mp h620)
  rcases Nat.lt_or_ge n 640 with h640 | h640
  · exact exists_block_620_639 n h620 (Nat.lt_succ_iff.mp h640)
  exact exists_block_640_649 n h640 hN

def H1 : Prop :=
  ∀ n : ℕ, 499 < n → n ≤ 649 → ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 649 < n → 8 < n → ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a218825_R1_H2_R1.H2 := by
  intro h1 h2 n h8 hl
  rcases Nat.lt_or_ge 649 n with h | h
  · exact h2 n h h8
  · exact h1 n hl h

end OMA.R_oeis_a218825_R1_H2_R1_H2_R1
