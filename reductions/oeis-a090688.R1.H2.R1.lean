import OMAReductions.R_oeis_a090688_R1
import Mathlib

/-
  Every non-square k with 400 < k ≤ 550 has x ≥ 1 with kx^2 - 1 prime.
  The leftover is every such k > 550.
-/

namespace OMA.R_oeis_a090688_R1_H2_R1

private theorem exists_401 (hs : ¬ (2 < 401 ∧ IsSquare 401)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (401 * x ^ 2 - 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_402 (hs : ¬ (2 < 402 ∧ IsSquare 402)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (402 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_403 (hs : ¬ (2 < 403 ∧ IsSquare 403)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (403 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_404 (hs : ¬ (2 < 404 ∧ IsSquare 404)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (404 * x ^ 2 - 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_405 (hs : ¬ (2 < 405 ∧ IsSquare 405)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (405 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_406 (hs : ¬ (2 < 406 ∧ IsSquare 406)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (406 * x ^ 2 - 1) :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_407 (hs : ¬ (2 < 407 ∧ IsSquare 407)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (407 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_408 (hs : ¬ (2 < 408 ∧ IsSquare 408)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (408 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_409 (hs : ¬ (2 < 409 ∧ IsSquare 409)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (409 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_410 (hs : ¬ (2 < 410 ∧ IsSquare 410)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (410 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_411 (hs : ¬ (2 < 411 ∧ IsSquare 411)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (411 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_412 (hs : ¬ (2 < 412 ∧ IsSquare 412)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (412 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_413 (hs : ¬ (2 < 413 ∧ IsSquare 413)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (413 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_414 (hs : ¬ (2 < 414 ∧ IsSquare 414)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (414 * x ^ 2 - 1) :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_415 (hs : ¬ (2 < 415 ∧ IsSquare 415)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (415 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_416 (hs : ¬ (2 < 416 ∧ IsSquare 416)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (416 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_417 (hs : ¬ (2 < 417 ∧ IsSquare 417)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (417 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_418 (hs : ¬ (2 < 418 ∧ IsSquare 418)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (418 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_419 (hs : ¬ (2 < 419 ∧ IsSquare 419)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (419 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_420 (hs : ¬ (2 < 420 ∧ IsSquare 420)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (420 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_421 (hs : ¬ (2 < 421 ∧ IsSquare 421)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (421 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_422 (hs : ¬ (2 < 422 ∧ IsSquare 422)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (422 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_423 (hs : ¬ (2 < 423 ∧ IsSquare 423)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (423 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_424 (hs : ¬ (2 < 424 ∧ IsSquare 424)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (424 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_425 (hs : ¬ (2 < 425 ∧ IsSquare 425)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (425 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_426 (hs : ¬ (2 < 426 ∧ IsSquare 426)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (426 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_427 (hs : ¬ (2 < 427 ∧ IsSquare 427)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (427 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_428 (hs : ¬ (2 < 428 ∧ IsSquare 428)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (428 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_429 (hs : ¬ (2 < 429 ∧ IsSquare 429)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (429 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_430 (hs : ¬ (2 < 430 ∧ IsSquare 430)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (430 * x ^ 2 - 1) :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_431 (hs : ¬ (2 < 431 ∧ IsSquare 431)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (431 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_432 (hs : ¬ (2 < 432 ∧ IsSquare 432)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (432 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_433 (hs : ¬ (2 < 433 ∧ IsSquare 433)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (433 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_434 (hs : ¬ (2 < 434 ∧ IsSquare 434)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (434 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_435 (hs : ¬ (2 < 435 ∧ IsSquare 435)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (435 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_436 (hs : ¬ (2 < 436 ∧ IsSquare 436)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (436 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_437 (hs : ¬ (2 < 437 ∧ IsSquare 437)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (437 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_438 (hs : ¬ (2 < 438 ∧ IsSquare 438)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (438 * x ^ 2 - 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_439 (hs : ¬ (2 < 439 ∧ IsSquare 439)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (439 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_440 (hs : ¬ (2 < 440 ∧ IsSquare 440)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (440 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_441 (hs : ¬ (2 < 441 ∧ IsSquare 441)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (441 * x ^ 2 - 1) :=
  (hs ⟨by norm_num, ⟨21, by norm_num⟩⟩).elim
private theorem exists_442 (hs : ¬ (2 < 442 ∧ IsSquare 442)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (442 * x ^ 2 - 1) :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_443 (hs : ¬ (2 < 443 ∧ IsSquare 443)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (443 * x ^ 2 - 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_444 (hs : ¬ (2 < 444 ∧ IsSquare 444)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (444 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_445 (hs : ¬ (2 < 445 ∧ IsSquare 445)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (445 * x ^ 2 - 1) :=
  ⟨48, by norm_num, by norm_num⟩
private theorem exists_446 (hs : ¬ (2 < 446 ∧ IsSquare 446)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (446 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_447 (hs : ¬ (2 < 447 ∧ IsSquare 447)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (447 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_448 (hs : ¬ (2 < 448 ∧ IsSquare 448)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (448 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_449 (hs : ¬ (2 < 449 ∧ IsSquare 449)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (449 * x ^ 2 - 1) :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_450 (hs : ¬ (2 < 450 ∧ IsSquare 450)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (450 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_451 (hs : ¬ (2 < 451 ∧ IsSquare 451)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (451 * x ^ 2 - 1) :=
  ⟨60, by norm_num, by norm_num⟩
private theorem exists_452 (hs : ¬ (2 < 452 ∧ IsSquare 452)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (452 * x ^ 2 - 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_453 (hs : ¬ (2 < 453 ∧ IsSquare 453)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (453 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_454 (hs : ¬ (2 < 454 ∧ IsSquare 454)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (454 * x ^ 2 - 1) :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_455 (hs : ¬ (2 < 455 ∧ IsSquare 455)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (455 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_456 (hs : ¬ (2 < 456 ∧ IsSquare 456)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (456 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_457 (hs : ¬ (2 < 457 ∧ IsSquare 457)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (457 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_458 (hs : ¬ (2 < 458 ∧ IsSquare 458)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (458 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_459 (hs : ¬ (2 < 459 ∧ IsSquare 459)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (459 * x ^ 2 - 1) :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_460 (hs : ¬ (2 < 460 ∧ IsSquare 460)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (460 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_461 (hs : ¬ (2 < 461 ∧ IsSquare 461)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (461 * x ^ 2 - 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_462 (hs : ¬ (2 < 462 ∧ IsSquare 462)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (462 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_463 (hs : ¬ (2 < 463 ∧ IsSquare 463)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (463 * x ^ 2 - 1) :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_464 (hs : ¬ (2 < 464 ∧ IsSquare 464)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (464 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_465 (hs : ¬ (2 < 465 ∧ IsSquare 465)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (465 * x ^ 2 - 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_466 (hs : ¬ (2 < 466 ∧ IsSquare 466)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (466 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_467 (hs : ¬ (2 < 467 ∧ IsSquare 467)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (467 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_468 (hs : ¬ (2 < 468 ∧ IsSquare 468)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (468 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_469 (hs : ¬ (2 < 469 ∧ IsSquare 469)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (469 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_470 (hs : ¬ (2 < 470 ∧ IsSquare 470)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (470 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_471 (hs : ¬ (2 < 471 ∧ IsSquare 471)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (471 * x ^ 2 - 1) :=
  ⟨28, by norm_num, by norm_num⟩
private theorem exists_472 (hs : ¬ (2 < 472 ∧ IsSquare 472)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (472 * x ^ 2 - 1) :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_473 (hs : ¬ (2 < 473 ∧ IsSquare 473)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (473 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_474 (hs : ¬ (2 < 474 ∧ IsSquare 474)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (474 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_475 (hs : ¬ (2 < 475 ∧ IsSquare 475)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (475 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_476 (hs : ¬ (2 < 476 ∧ IsSquare 476)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (476 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_477 (hs : ¬ (2 < 477 ∧ IsSquare 477)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (477 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_478 (hs : ¬ (2 < 478 ∧ IsSquare 478)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (478 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_479 (hs : ¬ (2 < 479 ∧ IsSquare 479)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (479 * x ^ 2 - 1) :=
  ⟨20, by norm_num, by norm_num⟩
private theorem exists_480 (hs : ¬ (2 < 480 ∧ IsSquare 480)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (480 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_481 (hs : ¬ (2 < 481 ∧ IsSquare 481)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (481 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_482 (hs : ¬ (2 < 482 ∧ IsSquare 482)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (482 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_483 (hs : ¬ (2 < 483 ∧ IsSquare 483)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (483 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_484 (hs : ¬ (2 < 484 ∧ IsSquare 484)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (484 * x ^ 2 - 1) :=
  (hs ⟨by norm_num, ⟨22, by norm_num⟩⟩).elim
private theorem exists_485 (hs : ¬ (2 < 485 ∧ IsSquare 485)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (485 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_486 (hs : ¬ (2 < 486 ∧ IsSquare 486)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (486 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_487 (hs : ¬ (2 < 487 ∧ IsSquare 487)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (487 * x ^ 2 - 1) :=
  ⟨36, by norm_num, by norm_num⟩
private theorem exists_488 (hs : ¬ (2 < 488 ∧ IsSquare 488)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (488 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_489 (hs : ¬ (2 < 489 ∧ IsSquare 489)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (489 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_490 (hs : ¬ (2 < 490 ∧ IsSquare 490)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (490 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_491 (hs : ¬ (2 < 491 ∧ IsSquare 491)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (491 * x ^ 2 - 1) :=
  ⟨42, by norm_num, by norm_num⟩
private theorem exists_492 (hs : ¬ (2 < 492 ∧ IsSquare 492)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (492 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_493 (hs : ¬ (2 < 493 ∧ IsSquare 493)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (493 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_494 (hs : ¬ (2 < 494 ∧ IsSquare 494)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (494 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_495 (hs : ¬ (2 < 495 ∧ IsSquare 495)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (495 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_496 (hs : ¬ (2 < 496 ∧ IsSquare 496)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (496 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_497 (hs : ¬ (2 < 497 ∧ IsSquare 497)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (497 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_498 (hs : ¬ (2 < 498 ∧ IsSquare 498)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (498 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_499 (hs : ¬ (2 < 499 ∧ IsSquare 499)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (499 * x ^ 2 - 1) :=
  ⟨66, by norm_num, by norm_num⟩
private theorem exists_500 (hs : ¬ (2 < 500 ∧ IsSquare 500)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (500 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_501 (hs : ¬ (2 < 501 ∧ IsSquare 501)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (501 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_502 (hs : ¬ (2 < 502 ∧ IsSquare 502)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (502 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_503 (hs : ¬ (2 < 503 ∧ IsSquare 503)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (503 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_504 (hs : ¬ (2 < 504 ∧ IsSquare 504)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (504 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_505 (hs : ¬ (2 < 505 ∧ IsSquare 505)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (505 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_506 (hs : ¬ (2 < 506 ∧ IsSquare 506)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (506 * x ^ 2 - 1) :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_507 (hs : ¬ (2 < 507 ∧ IsSquare 507)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (507 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_508 (hs : ¬ (2 < 508 ∧ IsSquare 508)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (508 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_509 (hs : ¬ (2 < 509 ∧ IsSquare 509)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (509 * x ^ 2 - 1) :=
  ⟨16, by norm_num, by norm_num⟩
private theorem exists_510 (hs : ¬ (2 < 510 ∧ IsSquare 510)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (510 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_511 (hs : ¬ (2 < 511 ∧ IsSquare 511)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (511 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_512 (hs : ¬ (2 < 512 ∧ IsSquare 512)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (512 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_513 (hs : ¬ (2 < 513 ∧ IsSquare 513)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (513 * x ^ 2 - 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_514 (hs : ¬ (2 < 514 ∧ IsSquare 514)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (514 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_515 (hs : ¬ (2 < 515 ∧ IsSquare 515)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (515 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_516 (hs : ¬ (2 < 516 ∧ IsSquare 516)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (516 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_517 (hs : ¬ (2 < 517 ∧ IsSquare 517)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (517 * x ^ 2 - 1) :=
  ⟨30, by norm_num, by norm_num⟩
private theorem exists_518 (hs : ¬ (2 < 518 ∧ IsSquare 518)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (518 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_519 (hs : ¬ (2 < 519 ∧ IsSquare 519)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (519 * x ^ 2 - 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_520 (hs : ¬ (2 < 520 ∧ IsSquare 520)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (520 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_521 (hs : ¬ (2 < 521 ∧ IsSquare 521)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (521 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_522 (hs : ¬ (2 < 522 ∧ IsSquare 522)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (522 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_523 (hs : ¬ (2 < 523 ∧ IsSquare 523)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (523 * x ^ 2 - 1) :=
  ⟨24, by norm_num, by norm_num⟩
private theorem exists_524 (hs : ¬ (2 < 524 ∧ IsSquare 524)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (524 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_525 (hs : ¬ (2 < 525 ∧ IsSquare 525)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (525 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_526 (hs : ¬ (2 < 526 ∧ IsSquare 526)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (526 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_527 (hs : ¬ (2 < 527 ∧ IsSquare 527)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (527 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_528 (hs : ¬ (2 < 528 ∧ IsSquare 528)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (528 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_529 (hs : ¬ (2 < 529 ∧ IsSquare 529)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (529 * x ^ 2 - 1) :=
  (hs ⟨by norm_num, ⟨23, by norm_num⟩⟩).elim
private theorem exists_530 (hs : ¬ (2 < 530 ∧ IsSquare 530)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (530 * x ^ 2 - 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_531 (hs : ¬ (2 < 531 ∧ IsSquare 531)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (531 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_532 (hs : ¬ (2 < 532 ∧ IsSquare 532)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (532 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_533 (hs : ¬ (2 < 533 ∧ IsSquare 533)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (533 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_534 (hs : ¬ (2 < 534 ∧ IsSquare 534)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (534 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_535 (hs : ¬ (2 < 535 ∧ IsSquare 535)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (535 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_536 (hs : ¬ (2 < 536 ∧ IsSquare 536)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (536 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_537 (hs : ¬ (2 < 537 ∧ IsSquare 537)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (537 * x ^ 2 - 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_538 (hs : ¬ (2 < 538 ∧ IsSquare 538)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (538 * x ^ 2 - 1) :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_539 (hs : ¬ (2 < 539 ∧ IsSquare 539)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (539 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_540 (hs : ¬ (2 < 540 ∧ IsSquare 540)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (540 * x ^ 2 - 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_541 (hs : ¬ (2 < 541 ∧ IsSquare 541)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (541 * x ^ 2 - 1) :=
  ⟨42, by norm_num, by norm_num⟩
private theorem exists_542 (hs : ¬ (2 < 542 ∧ IsSquare 542)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (542 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_543 (hs : ¬ (2 < 543 ∧ IsSquare 543)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (543 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_544 (hs : ¬ (2 < 544 ∧ IsSquare 544)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (544 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_545 (hs : ¬ (2 < 545 ∧ IsSquare 545)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (545 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_546 (hs : ¬ (2 < 546 ∧ IsSquare 546)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (546 * x ^ 2 - 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_547 (hs : ¬ (2 < 547 ∧ IsSquare 547)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (547 * x ^ 2 - 1) :=
  ⟨30, by norm_num, by norm_num⟩
private theorem exists_548 (hs : ¬ (2 < 548 ∧ IsSquare 548)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (548 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_549 (hs : ¬ (2 < 549 ∧ IsSquare 549)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (549 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_550 (hs : ¬ (2 < 550 ∧ IsSquare 550)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (550 * x ^ 2 - 1) :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_block_401_420 (k : ℕ) (hlo : 401 ≤ k) (hhi : k ≤ 420) (hs : ¬ (2 < k ∧ IsSquare k)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1) := by
  interval_cases k
  · exact exists_401 hs
  · exact exists_402 hs
  · exact exists_403 hs
  · exact exists_404 hs
  · exact exists_405 hs
  · exact exists_406 hs
  · exact exists_407 hs
  · exact exists_408 hs
  · exact exists_409 hs
  · exact exists_410 hs
  · exact exists_411 hs
  · exact exists_412 hs
  · exact exists_413 hs
  · exact exists_414 hs
  · exact exists_415 hs
  · exact exists_416 hs
  · exact exists_417 hs
  · exact exists_418 hs
  · exact exists_419 hs
  · exact exists_420 hs
private theorem exists_block_421_440 (k : ℕ) (hlo : 421 ≤ k) (hhi : k ≤ 440) (hs : ¬ (2 < k ∧ IsSquare k)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1) := by
  interval_cases k
  · exact exists_421 hs
  · exact exists_422 hs
  · exact exists_423 hs
  · exact exists_424 hs
  · exact exists_425 hs
  · exact exists_426 hs
  · exact exists_427 hs
  · exact exists_428 hs
  · exact exists_429 hs
  · exact exists_430 hs
  · exact exists_431 hs
  · exact exists_432 hs
  · exact exists_433 hs
  · exact exists_434 hs
  · exact exists_435 hs
  · exact exists_436 hs
  · exact exists_437 hs
  · exact exists_438 hs
  · exact exists_439 hs
  · exact exists_440 hs
private theorem exists_block_441_460 (k : ℕ) (hlo : 441 ≤ k) (hhi : k ≤ 460) (hs : ¬ (2 < k ∧ IsSquare k)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1) := by
  interval_cases k
  · exact exists_441 hs
  · exact exists_442 hs
  · exact exists_443 hs
  · exact exists_444 hs
  · exact exists_445 hs
  · exact exists_446 hs
  · exact exists_447 hs
  · exact exists_448 hs
  · exact exists_449 hs
  · exact exists_450 hs
  · exact exists_451 hs
  · exact exists_452 hs
  · exact exists_453 hs
  · exact exists_454 hs
  · exact exists_455 hs
  · exact exists_456 hs
  · exact exists_457 hs
  · exact exists_458 hs
  · exact exists_459 hs
  · exact exists_460 hs
private theorem exists_block_461_480 (k : ℕ) (hlo : 461 ≤ k) (hhi : k ≤ 480) (hs : ¬ (2 < k ∧ IsSquare k)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1) := by
  interval_cases k
  · exact exists_461 hs
  · exact exists_462 hs
  · exact exists_463 hs
  · exact exists_464 hs
  · exact exists_465 hs
  · exact exists_466 hs
  · exact exists_467 hs
  · exact exists_468 hs
  · exact exists_469 hs
  · exact exists_470 hs
  · exact exists_471 hs
  · exact exists_472 hs
  · exact exists_473 hs
  · exact exists_474 hs
  · exact exists_475 hs
  · exact exists_476 hs
  · exact exists_477 hs
  · exact exists_478 hs
  · exact exists_479 hs
  · exact exists_480 hs
private theorem exists_block_481_500 (k : ℕ) (hlo : 481 ≤ k) (hhi : k ≤ 500) (hs : ¬ (2 < k ∧ IsSquare k)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1) := by
  interval_cases k
  · exact exists_481 hs
  · exact exists_482 hs
  · exact exists_483 hs
  · exact exists_484 hs
  · exact exists_485 hs
  · exact exists_486 hs
  · exact exists_487 hs
  · exact exists_488 hs
  · exact exists_489 hs
  · exact exists_490 hs
  · exact exists_491 hs
  · exact exists_492 hs
  · exact exists_493 hs
  · exact exists_494 hs
  · exact exists_495 hs
  · exact exists_496 hs
  · exact exists_497 hs
  · exact exists_498 hs
  · exact exists_499 hs
  · exact exists_500 hs
private theorem exists_block_501_520 (k : ℕ) (hlo : 501 ≤ k) (hhi : k ≤ 520) (hs : ¬ (2 < k ∧ IsSquare k)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1) := by
  interval_cases k
  · exact exists_501 hs
  · exact exists_502 hs
  · exact exists_503 hs
  · exact exists_504 hs
  · exact exists_505 hs
  · exact exists_506 hs
  · exact exists_507 hs
  · exact exists_508 hs
  · exact exists_509 hs
  · exact exists_510 hs
  · exact exists_511 hs
  · exact exists_512 hs
  · exact exists_513 hs
  · exact exists_514 hs
  · exact exists_515 hs
  · exact exists_516 hs
  · exact exists_517 hs
  · exact exists_518 hs
  · exact exists_519 hs
  · exact exists_520 hs
private theorem exists_block_521_540 (k : ℕ) (hlo : 521 ≤ k) (hhi : k ≤ 540) (hs : ¬ (2 < k ∧ IsSquare k)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1) := by
  interval_cases k
  · exact exists_521 hs
  · exact exists_522 hs
  · exact exists_523 hs
  · exact exists_524 hs
  · exact exists_525 hs
  · exact exists_526 hs
  · exact exists_527 hs
  · exact exists_528 hs
  · exact exists_529 hs
  · exact exists_530 hs
  · exact exists_531 hs
  · exact exists_532 hs
  · exact exists_533 hs
  · exact exists_534 hs
  · exact exists_535 hs
  · exact exists_536 hs
  · exact exists_537 hs
  · exact exists_538 hs
  · exact exists_539 hs
  · exact exists_540 hs
private theorem exists_block_541_550 (k : ℕ) (hlo : 541 ≤ k) (hhi : k ≤ 550) (hs : ¬ (2 < k ∧ IsSquare k)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1) := by
  interval_cases k
  · exact exists_541 hs
  · exact exists_542 hs
  · exact exists_543 hs
  · exact exists_544 hs
  · exact exists_545 hs
  · exact exists_546 hs
  · exact exists_547 hs
  · exact exists_548 hs
  · exact exists_549 hs
  · exact exists_550 hs

private theorem exists_of_range (k : ℕ) (hn : 400 < k) (hN : k ≤ 550) (hs : ¬ (2 < k ∧ IsSquare k)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1) := by
  rcases Nat.lt_or_ge k 421 with h421 | h421
  · exact exists_block_401_420 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h421) hs
  rcases Nat.lt_or_ge k 441 with h441 | h441
  · exact exists_block_421_440 k h421 (Nat.lt_succ_iff.mp h441) hs
  rcases Nat.lt_or_ge k 461 with h461 | h461
  · exact exists_block_441_460 k h441 (Nat.lt_succ_iff.mp h461) hs
  rcases Nat.lt_or_ge k 481 with h481 | h481
  · exact exists_block_461_480 k h461 (Nat.lt_succ_iff.mp h481) hs
  rcases Nat.lt_or_ge k 501 with h501 | h501
  · exact exists_block_481_500 k h481 (Nat.lt_succ_iff.mp h501) hs
  rcases Nat.lt_or_ge k 521 with h521 | h521
  · exact exists_block_501_520 k h501 (Nat.lt_succ_iff.mp h521) hs
  rcases Nat.lt_or_ge k 541 with h541 | h541
  · exact exists_block_521_540 k h521 (Nat.lt_succ_iff.mp h541) hs
  exact exists_block_541_550 k h541 hN hs

def H1 : Prop :=
  ∀ k : ℕ, 400 < k → k ≤ 550 → ¬ (2 < k ∧ IsSquare k) → ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1)

def H2 : Prop :=
  ∀ k : ℕ, 550 < k → 1 ≤ k → ¬ (2 < k ∧ IsSquare k) → ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1)

theorem H1_holds : H1 := by
  intro k hn hN hs
  exact exists_of_range k hn hN hs

theorem main : H1 → H2 → OMA.R_oeis_a090688_R1.H2 := by
  intro h1 h2 k hl h1k hs
  rcases Nat.lt_or_ge 550 k with h | h
  · exact h2 k h h1k hs
  · exact h1 k hl h hs

end OMA.R_oeis_a090688_R1_H2_R1
