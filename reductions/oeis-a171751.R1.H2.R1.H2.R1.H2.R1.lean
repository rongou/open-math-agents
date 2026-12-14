import OMAReductions.R_oeis_a171751_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 3500 < n ≤ 3650 has 1 ≤ k ≤ n with nk + 1 prime.
  The leftover is every n > 3650.
-/

namespace OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1

private theorem exists_3501 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3501 ∧ (3501 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3502 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3502 ∧ (3502 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3503 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3503 ∧ (3503 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3504 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3504 ∧ (3504 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3505 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3505 ∧ (3505 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3506 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3506 ∧ (3506 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3507 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3507 ∧ (3507 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3508 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3508 ∧ (3508 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3509 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3509 ∧ (3509 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3510 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3510 ∧ (3510 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3511 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3511 ∧ (3511 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3512 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3512 ∧ (3512 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3513 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3513 ∧ (3513 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3514 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3514 ∧ (3514 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3515 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3515 ∧ (3515 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3516 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3516 ∧ (3516 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3517 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3517 ∧ (3517 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3518 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3518 ∧ (3518 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3519 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3519 ∧ (3519 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3520 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3520 ∧ (3520 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3521 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3521 ∧ (3521 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3522 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3522 ∧ (3522 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3523 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3523 ∧ (3523 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3524 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3524 ∧ (3524 * k + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3525 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3525 ∧ (3525 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3526 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3526 ∧ (3526 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3527 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3527 ∧ (3527 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3528 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3528 ∧ (3528 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3529 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3529 ∧ (3529 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3530 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3530 ∧ (3530 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3531 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3531 ∧ (3531 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3532 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3532 ∧ (3532 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3533 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3533 ∧ (3533 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3534 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3534 ∧ (3534 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3535 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3535 ∧ (3535 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3536 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3536 ∧ (3536 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3537 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3537 ∧ (3537 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3538 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3538 ∧ (3538 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3539 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3539 ∧ (3539 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3540 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3540 ∧ (3540 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3541 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3541 ∧ (3541 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3542 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3542 ∧ (3542 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3543 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3543 ∧ (3543 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3544 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3544 ∧ (3544 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3545 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3545 ∧ (3545 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3546 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3546 ∧ (3546 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3547 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3547 ∧ (3547 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3548 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3548 ∧ (3548 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3549 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3549 ∧ (3549 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3550 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3550 ∧ (3550 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3551 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3551 ∧ (3551 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3552 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3552 ∧ (3552 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3553 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3553 ∧ (3553 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3554 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3554 ∧ (3554 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3555 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3555 ∧ (3555 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3556 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3556 ∧ (3556 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3557 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3557 ∧ (3557 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3558 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3558 ∧ (3558 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3559 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3559 ∧ (3559 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3560 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3560 ∧ (3560 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3561 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3561 ∧ (3561 * k + 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3562 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3562 ∧ (3562 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3563 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3563 ∧ (3563 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3564 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3564 ∧ (3564 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3565 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3565 ∧ (3565 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3566 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3566 ∧ (3566 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3567 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3567 ∧ (3567 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3568 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3568 ∧ (3568 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3569 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3569 ∧ (3569 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3570 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3570 ∧ (3570 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3571 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3571 ∧ (3571 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3572 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3572 ∧ (3572 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3573 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3573 ∧ (3573 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3574 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3574 ∧ (3574 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3575 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3575 ∧ (3575 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3576 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3576 ∧ (3576 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3577 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3577 ∧ (3577 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3578 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3578 ∧ (3578 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3579 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3579 ∧ (3579 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3580 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3580 ∧ (3580 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3581 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3581 ∧ (3581 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3582 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3582 ∧ (3582 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3583 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3583 ∧ (3583 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3584 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3584 ∧ (3584 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3585 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3585 ∧ (3585 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3586 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3586 ∧ (3586 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3587 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3587 ∧ (3587 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3588 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3588 ∧ (3588 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3589 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3589 ∧ (3589 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3590 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3590 ∧ (3590 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3591 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3591 ∧ (3591 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3592 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3592 ∧ (3592 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3593 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3593 ∧ (3593 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3594 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3594 ∧ (3594 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3595 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3595 ∧ (3595 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3596 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3596 ∧ (3596 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3597 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3597 ∧ (3597 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3598 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3598 ∧ (3598 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3599 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3599 ∧ (3599 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3600 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3600 ∧ (3600 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3601 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3601 ∧ (3601 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3602 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3602 ∧ (3602 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3603 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3603 ∧ (3603 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3604 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3604 ∧ (3604 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3605 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3605 ∧ (3605 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3606 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3606 ∧ (3606 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3607 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3607 ∧ (3607 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3608 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3608 ∧ (3608 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3609 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3609 ∧ (3609 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3610 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3610 ∧ (3610 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3611 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3611 ∧ (3611 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3612 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3612 ∧ (3612 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3613 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3613 ∧ (3613 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3614 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3614 ∧ (3614 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3615 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3615 ∧ (3615 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3616 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3616 ∧ (3616 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3617 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3617 ∧ (3617 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3618 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3618 ∧ (3618 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3619 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3619 ∧ (3619 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3620 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3620 ∧ (3620 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3621 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3621 ∧ (3621 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3622 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3622 ∧ (3622 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3623 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3623 ∧ (3623 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3624 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3624 ∧ (3624 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3625 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3625 ∧ (3625 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3626 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3626 ∧ (3626 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3627 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3627 ∧ (3627 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3628 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3628 ∧ (3628 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3629 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3629 ∧ (3629 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3630 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3630 ∧ (3630 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3631 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3631 ∧ (3631 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3632 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3632 ∧ (3632 * k + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3633 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3633 ∧ (3633 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3634 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3634 ∧ (3634 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3635 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3635 ∧ (3635 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3636 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3636 ∧ (3636 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3637 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3637 ∧ (3637 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3638 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3638 ∧ (3638 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3639 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3639 ∧ (3639 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3640 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3640 ∧ (3640 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3641 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3641 ∧ (3641 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3642 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3642 ∧ (3642 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3643 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3643 ∧ (3643 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3644 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3644 ∧ (3644 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3645 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3645 ∧ (3645 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3646 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3646 ∧ (3646 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3647 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3647 ∧ (3647 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3648 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3648 ∧ (3648 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3649 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3649 ∧ (3649 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3650 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3650 ∧ (3650 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_3501_3520 (n : ℕ) (hlo : 3501 ≤ n) (hhi : n ≤ 3520) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_3501
  · exact exists_3502
  · exact exists_3503
  · exact exists_3504
  · exact exists_3505
  · exact exists_3506
  · exact exists_3507
  · exact exists_3508
  · exact exists_3509
  · exact exists_3510
  · exact exists_3511
  · exact exists_3512
  · exact exists_3513
  · exact exists_3514
  · exact exists_3515
  · exact exists_3516
  · exact exists_3517
  · exact exists_3518
  · exact exists_3519
  · exact exists_3520
private theorem exists_block_3521_3540 (n : ℕ) (hlo : 3521 ≤ n) (hhi : n ≤ 3540) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_3521
  · exact exists_3522
  · exact exists_3523
  · exact exists_3524
  · exact exists_3525
  · exact exists_3526
  · exact exists_3527
  · exact exists_3528
  · exact exists_3529
  · exact exists_3530
  · exact exists_3531
  · exact exists_3532
  · exact exists_3533
  · exact exists_3534
  · exact exists_3535
  · exact exists_3536
  · exact exists_3537
  · exact exists_3538
  · exact exists_3539
  · exact exists_3540
private theorem exists_block_3541_3560 (n : ℕ) (hlo : 3541 ≤ n) (hhi : n ≤ 3560) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_3541
  · exact exists_3542
  · exact exists_3543
  · exact exists_3544
  · exact exists_3545
  · exact exists_3546
  · exact exists_3547
  · exact exists_3548
  · exact exists_3549
  · exact exists_3550
  · exact exists_3551
  · exact exists_3552
  · exact exists_3553
  · exact exists_3554
  · exact exists_3555
  · exact exists_3556
  · exact exists_3557
  · exact exists_3558
  · exact exists_3559
  · exact exists_3560
private theorem exists_block_3561_3580 (n : ℕ) (hlo : 3561 ≤ n) (hhi : n ≤ 3580) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_3561
  · exact exists_3562
  · exact exists_3563
  · exact exists_3564
  · exact exists_3565
  · exact exists_3566
  · exact exists_3567
  · exact exists_3568
  · exact exists_3569
  · exact exists_3570
  · exact exists_3571
  · exact exists_3572
  · exact exists_3573
  · exact exists_3574
  · exact exists_3575
  · exact exists_3576
  · exact exists_3577
  · exact exists_3578
  · exact exists_3579
  · exact exists_3580
private theorem exists_block_3581_3600 (n : ℕ) (hlo : 3581 ≤ n) (hhi : n ≤ 3600) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_3581
  · exact exists_3582
  · exact exists_3583
  · exact exists_3584
  · exact exists_3585
  · exact exists_3586
  · exact exists_3587
  · exact exists_3588
  · exact exists_3589
  · exact exists_3590
  · exact exists_3591
  · exact exists_3592
  · exact exists_3593
  · exact exists_3594
  · exact exists_3595
  · exact exists_3596
  · exact exists_3597
  · exact exists_3598
  · exact exists_3599
  · exact exists_3600
private theorem exists_block_3601_3620 (n : ℕ) (hlo : 3601 ≤ n) (hhi : n ≤ 3620) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_3601
  · exact exists_3602
  · exact exists_3603
  · exact exists_3604
  · exact exists_3605
  · exact exists_3606
  · exact exists_3607
  · exact exists_3608
  · exact exists_3609
  · exact exists_3610
  · exact exists_3611
  · exact exists_3612
  · exact exists_3613
  · exact exists_3614
  · exact exists_3615
  · exact exists_3616
  · exact exists_3617
  · exact exists_3618
  · exact exists_3619
  · exact exists_3620
private theorem exists_block_3621_3640 (n : ℕ) (hlo : 3621 ≤ n) (hhi : n ≤ 3640) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_3621
  · exact exists_3622
  · exact exists_3623
  · exact exists_3624
  · exact exists_3625
  · exact exists_3626
  · exact exists_3627
  · exact exists_3628
  · exact exists_3629
  · exact exists_3630
  · exact exists_3631
  · exact exists_3632
  · exact exists_3633
  · exact exists_3634
  · exact exists_3635
  · exact exists_3636
  · exact exists_3637
  · exact exists_3638
  · exact exists_3639
  · exact exists_3640
private theorem exists_block_3641_3650 (n : ℕ) (hlo : 3641 ≤ n) (hhi : n ≤ 3650) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_3641
  · exact exists_3642
  · exact exists_3643
  · exact exists_3644
  · exact exists_3645
  · exact exists_3646
  · exact exists_3647
  · exact exists_3648
  · exact exists_3649
  · exact exists_3650

private theorem exists_of_range (n : ℕ) (hn : 3500 < n) (hN : n ≤ 3650) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  rcases Nat.lt_or_ge n 3521 with h3521 | h3521
  · exact exists_block_3501_3520 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h3521)
  rcases Nat.lt_or_ge n 3541 with h3541 | h3541
  · exact exists_block_3521_3540 n h3521 (Nat.lt_succ_iff.mp h3541)
  rcases Nat.lt_or_ge n 3561 with h3561 | h3561
  · exact exists_block_3541_3560 n h3541 (Nat.lt_succ_iff.mp h3561)
  rcases Nat.lt_or_ge n 3581 with h3581 | h3581
  · exact exists_block_3561_3580 n h3561 (Nat.lt_succ_iff.mp h3581)
  rcases Nat.lt_or_ge n 3601 with h3601 | h3601
  · exact exists_block_3581_3600 n h3581 (Nat.lt_succ_iff.mp h3601)
  rcases Nat.lt_or_ge n 3621 with h3621 | h3621
  · exact exists_block_3601_3620 n h3601 (Nat.lt_succ_iff.mp h3621)
  rcases Nat.lt_or_ge n 3641 with h3641 | h3641
  · exact exists_block_3621_3640 n h3621 (Nat.lt_succ_iff.mp h3641)
  exact exists_block_3641_3650 n h3641 hN

def H1 : Prop :=
  ∀ n : ℕ, 3500 < n → n ≤ 3650 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 3650 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 3650 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1
