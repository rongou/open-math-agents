import OMAReductions.R_oeis_a227909_R1_H2_R1
import Mathlib

/-
  Every n with 2500 < n ≤ 2650 has primes p + q = 2n with (p - 1)(q + 1) - 1 prime.
  The leftover is every n > 2650.
-/

namespace OMA.R_oeis_a227909_R1_H2_R1_H2_R1

private theorem exists_2501 : ∃ p q : ℕ, p + q = 2 * 2501 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨59, 4943, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2502 : ∃ p q : ℕ, p + q = 2 * 2502 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 4993, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2503 : ∃ p q : ℕ, p + q = 2 * 2503 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨3, 5003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2504 : ∃ p q : ℕ, p + q = 2 * 2504 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨41, 4967, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2505 : ∃ p q : ℕ, p + q = 2 * 2505 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 4999, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2506 : ∃ p q : ℕ, p + q = 2 * 2506 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨13, 4999, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2507 : ∃ p q : ℕ, p + q = 2 * 2507 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨41, 4973, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2508 : ∃ p q : ℕ, p + q = 2 * 2508 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2509 : ∃ p q : ℕ, p + q = 2 * 2509 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨7, 5011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2510 : ∃ p q : ℕ, p + q = 2 * 2510 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨227, 4793, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2511 : ∃ p q : ℕ, p + q = 2 * 2511 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 5011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2512 : ∃ p q : ℕ, p + q = 2 * 2512 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨193, 4831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2513 : ∃ p q : ℕ, p + q = 2 * 2513 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨83, 4943, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2514 : ∃ p q : ℕ, p + q = 2 * 2514 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨17, 5011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2515 : ∃ p q : ℕ, p + q = 2 * 2515 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨271, 4759, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2516 : ∃ p q : ℕ, p + q = 2 * 2516 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨29, 5003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2517 : ∃ p q : ℕ, p + q = 2 * 2517 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨101, 4933, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2518 : ∃ p q : ℕ, p + q = 2 * 2518 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨37, 4999, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2519 : ∃ p q : ℕ, p + q = 2 * 2519 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨71, 4967, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2520 : ∃ p q : ℕ, p + q = 2 * 2520 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨31, 5009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2521 : ∃ p q : ℕ, p + q = 2 * 2521 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨3, 5039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2522 : ∃ p q : ℕ, p + q = 2 * 2522 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨41, 5003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2523 : ∃ p q : ℕ, p + q = 2 * 2523 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨23, 5023, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2524 : ∃ p q : ℕ, p + q = 2 * 2524 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨79, 4969, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2525 : ∃ p q : ℕ, p + q = 2 * 2525 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨107, 4943, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2526 : ∃ p q : ℕ, p + q = 2 * 2526 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨31, 5021, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2527 : ∃ p q : ℕ, p + q = 2 * 2527 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨3, 5051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2528 : ∃ p q : ℕ, p + q = 2 * 2528 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨53, 5003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2529 : ∃ p q : ℕ, p + q = 2 * 2529 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨47, 5011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2530 : ∃ p q : ℕ, p + q = 2 * 2530 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨67, 4993, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2531 : ∃ p q : ℕ, p + q = 2 * 2531 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨23, 5039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2532 : ∃ p q : ℕ, p + q = 2 * 2532 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨13, 5051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2533 : ∃ p q : ℕ, p + q = 2 * 2533 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨43, 5023, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2534 : ∃ p q : ℕ, p + q = 2 * 2534 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨17, 5051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2535 : ∃ p q : ℕ, p + q = 2 * 2535 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 5059, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2536 : ∃ p q : ℕ, p + q = 2 * 2536 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨13, 5059, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2537 : ∃ p q : ℕ, p + q = 2 * 2537 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨23, 5051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2538 : ∃ p q : ℕ, p + q = 2 * 2538 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨37, 5039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2539 : ∃ p q : ℕ, p + q = 2 * 2539 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨19, 5059, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2540 : ∃ p q : ℕ, p + q = 2 * 2540 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨41, 5039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2541 : ∃ p q : ℕ, p + q = 2 * 2541 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨61, 5021, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2542 : ∃ p q : ℕ, p + q = 2 * 2542 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨3, 5081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2543 : ∃ p q : ℕ, p + q = 2 * 2543 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2544 : ∃ p q : ℕ, p + q = 2 * 2544 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨7, 5081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2545 : ∃ p q : ℕ, p + q = 2 * 2545 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨31, 5059, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2546 : ∃ p q : ℕ, p + q = 2 * 2546 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨53, 5039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2547 : ∃ p q : ℕ, p + q = 2 * 2547 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨43, 5051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2548 : ∃ p q : ℕ, p + q = 2 * 2548 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨37, 5059, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2549 : ∃ p q : ℕ, p + q = 2 * 2549 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨47, 5051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2550 : ∃ p q : ℕ, p + q = 2 * 2550 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨61, 5039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2551 : ∃ p q : ℕ, p + q = 2 * 2551 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨109, 4993, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2552 : ∃ p q : ℕ, p + q = 2 * 2552 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2553 : ∃ p q : ℕ, p + q = 2 * 2553 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2554 : ∃ p q : ℕ, p + q = 2 * 2554 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨139, 4969, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2555 : ∃ p q : ℕ, p + q = 2 * 2555 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨137, 4973, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2556 : ∃ p q : ℕ, p + q = 2 * 2556 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2557 : ∃ p q : ℕ, p + q = 2 * 2557 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨13, 5101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2558 : ∃ p q : ℕ, p + q = 2 * 2558 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨113, 5003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2559 : ∃ p q : ℕ, p + q = 2 * 2559 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨31, 5087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2560 : ∃ p q : ℕ, p + q = 2 * 2560 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨127, 4993, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2561 : ∃ p q : ℕ, p + q = 2 * 2561 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨23, 5099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2562 : ∃ p q : ℕ, p + q = 2 * 2562 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5119, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2563 : ∃ p q : ℕ, p + q = 2 * 2563 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨19, 5107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2564 : ∃ p q : ℕ, p + q = 2 * 2564 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨29, 5099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2565 : ∃ p q : ℕ, p + q = 2 * 2565 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 5119, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2566 : ∃ p q : ℕ, p + q = 2 * 2566 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨19, 5113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2567 : ∃ p q : ℕ, p + q = 2 * 2567 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨53, 5081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2568 : ∃ p q : ℕ, p + q = 2 * 2568 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨17, 5119, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2569 : ∃ p q : ℕ, p + q = 2 * 2569 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨151, 4987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2570 : ∃ p q : ℕ, p + q = 2 * 2570 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨41, 5099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2571 : ∃ p q : ℕ, p + q = 2 * 2571 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨103, 5039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2572 : ∃ p q : ℕ, p + q = 2 * 2572 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨43, 5101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2573 : ∃ p q : ℕ, p + q = 2 * 2573 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨47, 5099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2574 : ∃ p q : ℕ, p + q = 2 * 2574 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨41, 5107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2575 : ∃ p q : ℕ, p + q = 2 * 2575 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨157, 4993, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2576 : ∃ p q : ℕ, p + q = 2 * 2576 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨149, 5003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2577 : ∃ p q : ℕ, p + q = 2 * 2577 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨47, 5107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2578 : ∃ p q : ℕ, p + q = 2 * 2578 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨43, 5113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2579 : ∃ p q : ℕ, p + q = 2 * 2579 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 5147, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2580 : ∃ p q : ℕ, p + q = 2 * 2580 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨47, 5113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2581 : ∃ p q : ℕ, p + q = 2 * 2581 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨151, 5011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2582 : ∃ p q : ℕ, p + q = 2 * 2582 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 5153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2583 : ∃ p q : ℕ, p + q = 2 * 2583 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨47, 5119, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2584 : ∃ p q : ℕ, p + q = 2 * 2584 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨61, 5107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2585 : ∃ p q : ℕ, p + q = 2 * 2585 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨17, 5153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2586 : ∃ p q : ℕ, p + q = 2 * 2586 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨53, 5119, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2587 : ∃ p q : ℕ, p + q = 2 * 2587 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨3, 5171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2588 : ∃ p q : ℕ, p + q = 2 * 2588 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨89, 5087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2589 : ∃ p q : ℕ, p + q = 2 * 2589 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 5167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2590 : ∃ p q : ℕ, p + q = 2 * 2590 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨157, 5023, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2591 : ∃ p q : ℕ, p + q = 2 * 2591 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 5171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2592 : ∃ p q : ℕ, p + q = 2 * 2592 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2593 : ∃ p q : ℕ, p + q = 2 * 2593 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨7, 5179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2594 : ∃ p q : ℕ, p + q = 2 * 2594 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨101, 5087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2595 : ∃ p q : ℕ, p + q = 2 * 2595 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨37, 5153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2596 : ∃ p q : ℕ, p + q = 2 * 2596 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨223, 4969, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2597 : ∃ p q : ℕ, p + q = 2 * 2597 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5189, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2598 : ∃ p q : ℕ, p + q = 2 * 2598 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨7, 5189, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2599 : ∃ p q : ℕ, p + q = 2 * 2599 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨19, 5179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2600 : ∃ p q : ℕ, p + q = 2 * 2600 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 5189, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2601 : ∃ p q : ℕ, p + q = 2 * 2601 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨101, 5101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2602 : ∃ p q : ℕ, p + q = 2 * 2602 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨97, 5107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2603 : ∃ p q : ℕ, p + q = 2 * 2603 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨59, 5147, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2604 : ∃ p q : ℕ, p + q = 2 * 2604 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨19, 5189, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2605 : ∃ p q : ℕ, p + q = 2 * 2605 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨31, 5179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2606 : ∃ p q : ℕ, p + q = 2 * 2606 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨41, 5171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2607 : ∃ p q : ℕ, p + q = 2 * 2607 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨43, 5171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2608 : ∃ p q : ℕ, p + q = 2 * 2608 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨7, 5209, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2609 : ∃ p q : ℕ, p + q = 2 * 2609 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨47, 5171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2610 : ∃ p q : ℕ, p + q = 2 * 2610 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨31, 5189, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2611 : ∃ p q : ℕ, p + q = 2 * 2611 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨43, 5179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2612 : ∃ p q : ℕ, p + q = 2 * 2612 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨71, 5153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2613 : ∃ p q : ℕ, p + q = 2 * 2613 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨29, 5197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2614 : ∃ p q : ℕ, p + q = 2 * 2614 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨499, 4729, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2615 : ∃ p q : ℕ, p + q = 2 * 2615 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨131, 5099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2616 : ∃ p q : ℕ, p + q = 2 * 2616 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨43, 5189, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2617 : ∃ p q : ℕ, p + q = 2 * 2617 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨3, 5231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2618 : ∃ p q : ℕ, p + q = 2 * 2618 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨83, 5153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2619 : ∃ p q : ℕ, p + q = 2 * 2619 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨7, 5231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2620 : ∃ p q : ℕ, p + q = 2 * 2620 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨127, 5113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2621 : ∃ p q : ℕ, p + q = 2 * 2621 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨53, 5189, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2622 : ∃ p q : ℕ, p + q = 2 * 2622 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨163, 5081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2623 : ∃ p q : ℕ, p + q = 2 * 2623 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨37, 5209, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2624 : ∃ p q : ℕ, p + q = 2 * 2624 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 5237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2625 : ∃ p q : ℕ, p + q = 2 * 2625 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨71, 5179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2626 : ∃ p q : ℕ, p + q = 2 * 2626 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨43, 5209, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2627 : ∃ p q : ℕ, p + q = 2 * 2627 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨83, 5171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2628 : ∃ p q : ℕ, p + q = 2 * 2628 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨29, 5227, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2629 : ∃ p q : ℕ, p + q = 2 * 2629 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨619, 4639, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2630 : ∃ p q : ℕ, p + q = 2 * 2630 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨107, 5153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2631 : ∃ p q : ℕ, p + q = 2 * 2631 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨263, 4999, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2632 : ∃ p q : ℕ, p + q = 2 * 2632 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨31, 5233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2633 : ∃ p q : ℕ, p + q = 2 * 2633 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨263, 5003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2634 : ∃ p q : ℕ, p + q = 2 * 2634 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨37, 5231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2635 : ∃ p q : ℕ, p + q = 2 * 2635 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨211, 5059, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2636 : ∃ p q : ℕ, p + q = 2 * 2636 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨173, 5099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2637 : ∃ p q : ℕ, p + q = 2 * 2637 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨41, 5233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2638 : ∃ p q : ℕ, p + q = 2 * 2638 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨97, 5179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2639 : ∃ p q : ℕ, p + q = 2 * 2639 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨17, 5261, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2640 : ∃ p q : ℕ, p + q = 2 * 2640 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨7, 5273, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2641 : ∃ p q : ℕ, p + q = 2 * 2641 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨3, 5279, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2642 : ∃ p q : ℕ, p + q = 2 * 2642 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨23, 5261, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2643 : ∃ p q : ℕ, p + q = 2 * 2643 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨173, 5113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2644 : ∃ p q : ℕ, p + q = 2 * 2644 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨61, 5227, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2645 : ∃ p q : ℕ, p + q = 2 * 2645 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨281, 5009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2646 : ∃ p q : ℕ, p + q = 2 * 2646 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨59, 5233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2647 : ∃ p q : ℕ, p + q = 2 * 2647 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨67, 5227, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2648 : ∃ p q : ℕ, p + q = 2 * 2648 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨23, 5273, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2649 : ∃ p q : ℕ, p + q = 2 * 2649 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨67, 5231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2650 : ∃ p q : ℕ, p + q = 2 * 2650 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨397, 4903, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_2501_2520 (n : ℕ) (hlo : 2501 ≤ n) (hhi : n ≤ 2520) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) := by
  interval_cases n
  · exact exists_2501
  · exact exists_2502
  · exact exists_2503
  · exact exists_2504
  · exact exists_2505
  · exact exists_2506
  · exact exists_2507
  · exact exists_2508
  · exact exists_2509
  · exact exists_2510
  · exact exists_2511
  · exact exists_2512
  · exact exists_2513
  · exact exists_2514
  · exact exists_2515
  · exact exists_2516
  · exact exists_2517
  · exact exists_2518
  · exact exists_2519
  · exact exists_2520
private theorem exists_block_2521_2540 (n : ℕ) (hlo : 2521 ≤ n) (hhi : n ≤ 2540) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) := by
  interval_cases n
  · exact exists_2521
  · exact exists_2522
  · exact exists_2523
  · exact exists_2524
  · exact exists_2525
  · exact exists_2526
  · exact exists_2527
  · exact exists_2528
  · exact exists_2529
  · exact exists_2530
  · exact exists_2531
  · exact exists_2532
  · exact exists_2533
  · exact exists_2534
  · exact exists_2535
  · exact exists_2536
  · exact exists_2537
  · exact exists_2538
  · exact exists_2539
  · exact exists_2540
private theorem exists_block_2541_2560 (n : ℕ) (hlo : 2541 ≤ n) (hhi : n ≤ 2560) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) := by
  interval_cases n
  · exact exists_2541
  · exact exists_2542
  · exact exists_2543
  · exact exists_2544
  · exact exists_2545
  · exact exists_2546
  · exact exists_2547
  · exact exists_2548
  · exact exists_2549
  · exact exists_2550
  · exact exists_2551
  · exact exists_2552
  · exact exists_2553
  · exact exists_2554
  · exact exists_2555
  · exact exists_2556
  · exact exists_2557
  · exact exists_2558
  · exact exists_2559
  · exact exists_2560
private theorem exists_block_2561_2580 (n : ℕ) (hlo : 2561 ≤ n) (hhi : n ≤ 2580) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) := by
  interval_cases n
  · exact exists_2561
  · exact exists_2562
  · exact exists_2563
  · exact exists_2564
  · exact exists_2565
  · exact exists_2566
  · exact exists_2567
  · exact exists_2568
  · exact exists_2569
  · exact exists_2570
  · exact exists_2571
  · exact exists_2572
  · exact exists_2573
  · exact exists_2574
  · exact exists_2575
  · exact exists_2576
  · exact exists_2577
  · exact exists_2578
  · exact exists_2579
  · exact exists_2580
private theorem exists_block_2581_2600 (n : ℕ) (hlo : 2581 ≤ n) (hhi : n ≤ 2600) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) := by
  interval_cases n
  · exact exists_2581
  · exact exists_2582
  · exact exists_2583
  · exact exists_2584
  · exact exists_2585
  · exact exists_2586
  · exact exists_2587
  · exact exists_2588
  · exact exists_2589
  · exact exists_2590
  · exact exists_2591
  · exact exists_2592
  · exact exists_2593
  · exact exists_2594
  · exact exists_2595
  · exact exists_2596
  · exact exists_2597
  · exact exists_2598
  · exact exists_2599
  · exact exists_2600
private theorem exists_block_2601_2620 (n : ℕ) (hlo : 2601 ≤ n) (hhi : n ≤ 2620) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) := by
  interval_cases n
  · exact exists_2601
  · exact exists_2602
  · exact exists_2603
  · exact exists_2604
  · exact exists_2605
  · exact exists_2606
  · exact exists_2607
  · exact exists_2608
  · exact exists_2609
  · exact exists_2610
  · exact exists_2611
  · exact exists_2612
  · exact exists_2613
  · exact exists_2614
  · exact exists_2615
  · exact exists_2616
  · exact exists_2617
  · exact exists_2618
  · exact exists_2619
  · exact exists_2620
private theorem exists_block_2621_2640 (n : ℕ) (hlo : 2621 ≤ n) (hhi : n ≤ 2640) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) := by
  interval_cases n
  · exact exists_2621
  · exact exists_2622
  · exact exists_2623
  · exact exists_2624
  · exact exists_2625
  · exact exists_2626
  · exact exists_2627
  · exact exists_2628
  · exact exists_2629
  · exact exists_2630
  · exact exists_2631
  · exact exists_2632
  · exact exists_2633
  · exact exists_2634
  · exact exists_2635
  · exact exists_2636
  · exact exists_2637
  · exact exists_2638
  · exact exists_2639
  · exact exists_2640
private theorem exists_block_2641_2650 (n : ℕ) (hlo : 2641 ≤ n) (hhi : n ≤ 2650) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) := by
  interval_cases n
  · exact exists_2641
  · exact exists_2642
  · exact exists_2643
  · exact exists_2644
  · exact exists_2645
  · exact exists_2646
  · exact exists_2647
  · exact exists_2648
  · exact exists_2649
  · exact exists_2650

private theorem exists_of_range (n : ℕ) (hn : 2500 < n) (hN : n ≤ 2650) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) := by
  rcases Nat.lt_or_ge n 2521 with h2521 | h2521
  · exact exists_block_2501_2520 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2521)
  rcases Nat.lt_or_ge n 2541 with h2541 | h2541
  · exact exists_block_2521_2540 n h2521 (Nat.lt_succ_iff.mp h2541)
  rcases Nat.lt_or_ge n 2561 with h2561 | h2561
  · exact exists_block_2541_2560 n h2541 (Nat.lt_succ_iff.mp h2561)
  rcases Nat.lt_or_ge n 2581 with h2581 | h2581
  · exact exists_block_2561_2580 n h2561 (Nat.lt_succ_iff.mp h2581)
  rcases Nat.lt_or_ge n 2601 with h2601 | h2601
  · exact exists_block_2581_2600 n h2581 (Nat.lt_succ_iff.mp h2601)
  rcases Nat.lt_or_ge n 2621 with h2621 | h2621
  · exact exists_block_2601_2620 n h2601 (Nat.lt_succ_iff.mp h2621)
  rcases Nat.lt_or_ge n 2641 with h2641 | h2641
  · exact exists_block_2621_2640 n h2621 (Nat.lt_succ_iff.mp h2641)
  exact exists_block_2641_2650 n h2641 hN

def H1 : Prop :=
  ∀ n : ℕ, 2500 < n → n ≤ 2650 → ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 2650 < n → 1 < n → ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a227909_R1_H2_R1.H2 := by
  intro h1 h2 n h1n hl
  rcases Nat.lt_or_ge 2650 n with h | h
  · exact h2 n h h1n
  · exact h1 n hl h

end OMA.R_oeis_a227909_R1_H2_R1_H2_R1
