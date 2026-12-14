import OMAReductions.R_oeis_a350021_R1_H2_R1
import Mathlib

/-
  Every n with 400 < n ≤ 550 is w^4 + x^2 + y^2 + z^2 with x - y a power of 2.
  The leftover is every n > 550.
-/

namespace OMA.R_oeis_a350021_R1_H2_R1_H2_R1

private theorem exists_401 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 401 :=
  ⟨0, 1, 0, 20, 0, by norm_num, by norm_num⟩
private theorem exists_402 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 402 :=
  ⟨0, 5, 4, 19, 0, by norm_num, by norm_num⟩
private theorem exists_403 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 403 :=
  ⟨1, 5, 4, 19, 0, by norm_num, by norm_num⟩
private theorem exists_404 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 404 :=
  ⟨0, 2, 0, 20, 1, by norm_num, by norm_num⟩
private theorem exists_405 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 405 :=
  ⟨0, 2, 1, 20, 0, by norm_num, by norm_num⟩
private theorem exists_406 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 406 :=
  ⟨0, 10, 9, 15, 0, by norm_num, by norm_num⟩
private theorem exists_407 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 407 :=
  ⟨1, 10, 9, 15, 0, by norm_num, by norm_num⟩
private theorem exists_408 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 408 :=
  ⟨4, 6, 4, 10, 1, by norm_num, by norm_num⟩
private theorem exists_409 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 409 :=
  ⟨0, 7, 6, 18, 0, by norm_num, by norm_num⟩
private theorem exists_410 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 410 :=
  ⟨1, 7, 6, 18, 0, by norm_num, by norm_num⟩
private theorem exists_411 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 411 :=
  ⟨3, 5, 4, 17, 0, by norm_num, by norm_num⟩
private theorem exists_412 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 412 :=
  ⟨1, 13, 11, 11, 1, by norm_num, by norm_num⟩
private theorem exists_413 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 413 :=
  ⟨0, 3, 2, 20, 0, by norm_num, by norm_num⟩
private theorem exists_414 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 414 :=
  ⟨0, 14, 13, 7, 0, by norm_num, by norm_num⟩
private theorem exists_415 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 415 :=
  ⟨1, 14, 13, 7, 0, by norm_num, by norm_num⟩
private theorem exists_416 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 416 :=
  ⟨0, 4, 0, 20, 2, by norm_num, by norm_num⟩
private theorem exists_417 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 417 :=
  ⟨0, 11, 10, 14, 0, by norm_num, by norm_num⟩
private theorem exists_418 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 418 :=
  ⟨1, 11, 10, 14, 0, by norm_num, by norm_num⟩
private theorem exists_419 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 419 :=
  ⟨3, 8, 7, 15, 0, by norm_num, by norm_num⟩
private theorem exists_420 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 420 :=
  ⟨0, 4, 2, 20, 1, by norm_num, by norm_num⟩
private theorem exists_421 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 421 :=
  ⟨0, 15, 14, 0, 0, by norm_num, by norm_num⟩
private theorem exists_422 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 422 :=
  ⟨0, 6, 5, 19, 0, by norm_num, by norm_num⟩
private theorem exists_423 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 423 :=
  ⟨1, 6, 5, 19, 0, by norm_num, by norm_num⟩
private theorem exists_424 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 424 :=
  ⟨0, 8, 6, 18, 1, by norm_num, by norm_num⟩
private theorem exists_425 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 425 :=
  ⟨0, 4, 3, 20, 0, by norm_num, by norm_num⟩
private theorem exists_426 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 426 :=
  ⟨1, 4, 3, 20, 0, by norm_num, by norm_num⟩
private theorem exists_427 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 427 :=
  ⟨3, 12, 11, 9, 0, by norm_num, by norm_num⟩
private theorem exists_428 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 428 :=
  ⟨1, 11, 9, 15, 1, by norm_num, by norm_num⟩
private theorem exists_429 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 429 :=
  ⟨0, 14, 13, 8, 0, by norm_num, by norm_num⟩
private theorem exists_430 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 430 :=
  ⟨0, 15, 14, 3, 0, by norm_num, by norm_num⟩
private theorem exists_431 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 431 :=
  ⟨1, 15, 14, 3, 0, by norm_num, by norm_num⟩
private theorem exists_432 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 432 :=
  ⟨2, 4, 0, 20, 2, by norm_num, by norm_num⟩
private theorem exists_433 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 433 :=
  ⟨2, 11, 10, 14, 0, by norm_num, by norm_num⟩
private theorem exists_434 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 434 :=
  ⟨0, 9, 8, 17, 0, by norm_num, by norm_num⟩
private theorem exists_435 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 435 :=
  ⟨1, 9, 8, 17, 0, by norm_num, by norm_num⟩
private theorem exists_436 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 436 :=
  ⟨1, 7, 5, 19, 1, by norm_num, by norm_num⟩
private theorem exists_437 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 437 :=
  ⟨0, 8, 7, 18, 0, by norm_num, by norm_num⟩
private theorem exists_438 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 438 :=
  ⟨1, 8, 7, 18, 0, by norm_num, by norm_num⟩
private theorem exists_439 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 439 :=
  ⟨3, 5, 3, 18, 1, by norm_num, by norm_num⟩
private theorem exists_440 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 440 :=
  ⟨0, 12, 10, 14, 1, by norm_num, by norm_num⟩
private theorem exists_441 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 441 :=
  ⟨0, 5, 4, 20, 0, by norm_num, by norm_num⟩
private theorem exists_442 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 442 :=
  ⟨0, 1, 0, 21, 0, by norm_num, by norm_num⟩
private theorem exists_443 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 443 :=
  ⟨1, 1, 0, 21, 0, by norm_num, by norm_num⟩
private theorem exists_444 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 444 :=
  ⟨1, 15, 13, 7, 1, by norm_num, by norm_num⟩
private theorem exists_445 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 445 :=
  ⟨2, 14, 13, 8, 0, by norm_num, by norm_num⟩
private theorem exists_446 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 446 :=
  ⟨0, 2, 1, 21, 0, by norm_num, by norm_num⟩
private theorem exists_447 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 447 :=
  ⟨1, 2, 1, 21, 0, by norm_num, by norm_num⟩
private theorem exists_448 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 448 :=
  ⟨2, 20, 4, 4, 4, by norm_num, by norm_num⟩
private theorem exists_449 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 449 :=
  ⟨0, 16, 12, 7, 2, by norm_num, by norm_num⟩
private theorem exists_450 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 450 :=
  ⟨2, 9, 8, 17, 0, by norm_num, by norm_num⟩
private theorem exists_451 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 451 :=
  ⟨3, 9, 8, 15, 0, by norm_num, by norm_num⟩
private theorem exists_452 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 452 :=
  ⟨0, 6, 4, 20, 1, by norm_num, by norm_num⟩
private theorem exists_453 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 453 :=
  ⟨2, 8, 7, 18, 0, by norm_num, by norm_num⟩
private theorem exists_454 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 454 :=
  ⟨0, 3, 2, 21, 0, by norm_num, by norm_num⟩
private theorem exists_455 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 455 :=
  ⟨1, 3, 2, 21, 0, by norm_num, by norm_num⟩
private theorem exists_456 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 456 :=
  ⟨0, 16, 14, 2, 1, by norm_num, by norm_num⟩
private theorem exists_457 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 457 :=
  ⟨0, 13, 12, 12, 0, by norm_num, by norm_num⟩
private theorem exists_458 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 458 :=
  ⟨1, 13, 12, 12, 0, by norm_num, by norm_num⟩
private theorem exists_459 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 459 :=
  ⟨0, 13, 11, 13, 1, by norm_num, by norm_num⟩
private theorem exists_460 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 460 :=
  ⟨1, 13, 11, 13, 1, by norm_num, by norm_num⟩
private theorem exists_461 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 461 :=
  ⟨0, 6, 5, 20, 0, by norm_num, by norm_num⟩
private theorem exists_462 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 462 :=
  ⟨1, 6, 5, 20, 0, by norm_num, by norm_num⟩
private theorem exists_463 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 463 :=
  ⟨1, 17, 13, 2, 2, by norm_num, by norm_num⟩
private theorem exists_464 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 464 :=
  ⟨0, 12, 8, 16, 2, by norm_num, by norm_num⟩
private theorem exists_465 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 465 :=
  ⟨0, 14, 13, 10, 0, by norm_num, by norm_num⟩
private theorem exists_466 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 466 :=
  ⟨0, 4, 3, 21, 0, by norm_num, by norm_num⟩
private theorem exists_467 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 467 :=
  ⟨1, 4, 3, 21, 0, by norm_num, by norm_num⟩
private theorem exists_468 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 468 :=
  ⟨0, 16, 14, 4, 1, by norm_num, by norm_num⟩
private theorem exists_469 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 469 :=
  ⟨0, 9, 8, 18, 0, by norm_num, by norm_num⟩
private theorem exists_470 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 470 :=
  ⟨0, 10, 9, 17, 0, by norm_num, by norm_num⟩
private theorem exists_471 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 471 :=
  ⟨1, 10, 9, 17, 0, by norm_num, by norm_num⟩
private theorem exists_472 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 472 :=
  ⟨2, 16, 14, 2, 1, by norm_num, by norm_num⟩
private theorem exists_473 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 473 :=
  ⟨2, 13, 12, 12, 0, by norm_num, by norm_num⟩
private theorem exists_474 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 474 :=
  ⟨0, 8, 7, 19, 0, by norm_num, by norm_num⟩
private theorem exists_475 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 475 :=
  ⟨1, 8, 7, 19, 0, by norm_num, by norm_num⟩
private theorem exists_476 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 476 :=
  ⟨1, 5, 3, 21, 1, by norm_num, by norm_num⟩
private theorem exists_477 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 477 :=
  ⟨0, 11, 10, 16, 0, by norm_num, by norm_num⟩
private theorem exists_478 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 478 :=
  ⟨1, 11, 10, 16, 0, by norm_num, by norm_num⟩
private theorem exists_479 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 479 :=
  ⟨3, 7, 5, 18, 1, by norm_num, by norm_num⟩
private theorem exists_480 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 480 :=
  ⟨0, 8, 4, 20, 2, by norm_num, by norm_num⟩
private theorem exists_481 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 481 :=
  ⟨0, 16, 15, 0, 0, by norm_num, by norm_num⟩
private theorem exists_482 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 482 :=
  ⟨0, 5, 4, 21, 0, by norm_num, by norm_num⟩
private theorem exists_483 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 483 :=
  ⟨1, 5, 4, 21, 0, by norm_num, by norm_num⟩
private theorem exists_484 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 484 :=
  ⟨0, 14, 12, 12, 1, by norm_num, by norm_num⟩
private theorem exists_485 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 485 :=
  ⟨0, 1, 0, 22, 0, by norm_num, by norm_num⟩
private theorem exists_486 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 486 :=
  ⟨0, 14, 13, 11, 0, by norm_num, by norm_num⟩
private theorem exists_487 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 487 :=
  ⟨1, 14, 13, 11, 0, by norm_num, by norm_num⟩
private theorem exists_488 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 488 :=
  ⟨0, 2, 0, 22, 1, by norm_num, by norm_num⟩
private theorem exists_489 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 489 :=
  ⟨0, 2, 1, 22, 0, by norm_num, by norm_num⟩
private theorem exists_490 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 490 :=
  ⟨0, 12, 11, 15, 0, by norm_num, by norm_num⟩
private theorem exists_491 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 491 :=
  ⟨1, 12, 11, 15, 0, by norm_num, by norm_num⟩
private theorem exists_492 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 492 :=
  ⟨1, 9, 7, 19, 1, by norm_num, by norm_num⟩
private theorem exists_493 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 493 :=
  ⟨2, 11, 10, 16, 0, by norm_num, by norm_num⟩
private theorem exists_494 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 494 :=
  ⟨3, 3, 2, 20, 0, by norm_num, by norm_num⟩
private theorem exists_495 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 495 :=
  ⟨3, 14, 13, 7, 0, by norm_num, by norm_num⟩
private theorem exists_496 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 496 :=
  ⟨2, 8, 4, 20, 2, by norm_num, by norm_num⟩
private theorem exists_497 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 497 :=
  ⟨0, 3, 2, 22, 0, by norm_num, by norm_num⟩
private theorem exists_498 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 498 :=
  ⟨1, 3, 2, 22, 0, by norm_num, by norm_num⟩
private theorem exists_499 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 499 :=
  ⟨4, 7, 5, 13, 1, by norm_num, by norm_num⟩
private theorem exists_500 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 500 :=
  ⟨0, 8, 6, 20, 1, by norm_num, by norm_num⟩
private theorem exists_501 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 501 :=
  ⟨2, 1, 0, 22, 0, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 502 :=
  ⟨0, 6, 5, 21, 0, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 503 :=
  ⟨1, 6, 5, 21, 0, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 504 :=
  ⟨0, 4, 2, 22, 1, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 505 :=
  ⟨0, 10, 9, 18, 0, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 506 :=
  ⟨0, 9, 8, 19, 0, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 507 :=
  ⟨1, 9, 8, 19, 0, by norm_num, by norm_num⟩
private theorem exists_508 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 508 :=
  ⟨3, 11, 9, 15, 1, by norm_num, by norm_num⟩
private theorem exists_509 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 509 :=
  ⟨0, 4, 3, 22, 0, by norm_num, by norm_num⟩
private theorem exists_510 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 510 :=
  ⟨0, 11, 10, 17, 0, by norm_num, by norm_num⟩
private theorem exists_511 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 511 :=
  ⟨1, 11, 10, 17, 0, by norm_num, by norm_num⟩
private theorem exists_512 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 512 :=
  ⟨0, 16, 0, 16, 4, by norm_num, by norm_num⟩
private theorem exists_513 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 513 :=
  ⟨0, 8, 7, 20, 0, by norm_num, by norm_num⟩
private theorem exists_514 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 514 :=
  ⟨1, 8, 7, 20, 0, by norm_num, by norm_num⟩
private theorem exists_515 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 515 :=
  ⟨3, 9, 8, 17, 0, by norm_num, by norm_num⟩
private theorem exists_516 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 516 :=
  ⟨0, 16, 14, 8, 1, by norm_num, by norm_num⟩
private theorem exists_517 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 517 :=
  ⟨0, 16, 15, 6, 0, by norm_num, by norm_num⟩
private theorem exists_518 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 518 :=
  ⟨1, 16, 15, 6, 0, by norm_num, by norm_num⟩
private theorem exists_519 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 519 :=
  ⟨1, 5, 3, 22, 1, by norm_num, by norm_num⟩
private theorem exists_520 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 520 :=
  ⟨2, 4, 2, 22, 1, by norm_num, by norm_num⟩
private theorem exists_521 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 521 :=
  ⟨0, 12, 11, 16, 0, by norm_num, by norm_num⟩
private theorem exists_522 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 522 :=
  ⟨1, 12, 11, 16, 0, by norm_num, by norm_num⟩
private theorem exists_523 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 523 :=
  ⟨3, 1, 0, 21, 0, by norm_num, by norm_num⟩
private theorem exists_524 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 524 :=
  ⟨1, 17, 15, 3, 1, by norm_num, by norm_num⟩
private theorem exists_525 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 525 :=
  ⟨0, 5, 4, 22, 0, by norm_num, by norm_num⟩
private theorem exists_526 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 526 :=
  ⟨0, 7, 6, 21, 0, by norm_num, by norm_num⟩
private theorem exists_527 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 527 :=
  ⟨1, 7, 6, 21, 0, by norm_num, by norm_num⟩
private theorem exists_528 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 528 :=
  ⟨4, 4, 0, 16, 2, by norm_num, by norm_num⟩
private theorem exists_529 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 529 :=
  ⟨2, 8, 7, 20, 0, by norm_num, by norm_num⟩
private theorem exists_530 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 530 :=
  ⟨0, 1, 0, 23, 0, by norm_num, by norm_num⟩
private theorem exists_531 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 531 :=
  ⟨1, 1, 0, 23, 0, by norm_num, by norm_num⟩
private theorem exists_532 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 532 :=
  ⟨2, 16, 14, 8, 1, by norm_num, by norm_num⟩
private theorem exists_533 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 533 :=
  ⟨2, 16, 15, 6, 0, by norm_num, by norm_num⟩
private theorem exists_534 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 534 :=
  ⟨0, 2, 1, 23, 0, by norm_num, by norm_num⟩
private theorem exists_535 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 535 :=
  ⟨1, 2, 1, 23, 0, by norm_num, by norm_num⟩
private theorem exists_536 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 536 :=
  ⟨0, 6, 4, 22, 1, by norm_num, by norm_num⟩
private theorem exists_537 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 537 :=
  ⟨2, 12, 11, 16, 0, by norm_num, by norm_num⟩
private theorem exists_538 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 538 :=
  ⟨0, 13, 12, 15, 0, by norm_num, by norm_num⟩
private theorem exists_539 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 539 :=
  ⟨1, 13, 12, 15, 0, by norm_num, by norm_num⟩
private theorem exists_540 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 540 :=
  ⟨1, 3, 1, 23, 1, by norm_num, by norm_num⟩
private theorem exists_541 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 541 :=
  ⟨2, 5, 4, 22, 0, by norm_num, by norm_num⟩
private theorem exists_542 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 542 :=
  ⟨0, 3, 2, 23, 0, by norm_num, by norm_num⟩
private theorem exists_543 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 543 :=
  ⟨1, 3, 2, 23, 0, by norm_num, by norm_num⟩
private theorem exists_544 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 544 :=
  ⟨0, 16, 12, 12, 2, by norm_num, by norm_num⟩
private theorem exists_545 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 545 :=
  ⟨0, 6, 5, 22, 0, by norm_num, by norm_num⟩
private theorem exists_546 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 546 :=
  ⟨0, 17, 16, 1, 0, by norm_num, by norm_num⟩
private theorem exists_547 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 547 :=
  ⟨1, 17, 16, 1, 0, by norm_num, by norm_num⟩
private theorem exists_548 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 548 :=
  ⟨1, 9, 5, 21, 2, by norm_num, by norm_num⟩
private theorem exists_549 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 549 :=
  ⟨0, 17, 16, 2, 0, by norm_num, by norm_num⟩
private theorem exists_550 : ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 550 :=
  ⟨1, 17, 16, 2, 0, by norm_num, by norm_num⟩
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n := by
  interval_cases n
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact exists_408
  · exact exists_409
  · exact exists_410
  · exact exists_411
  · exact exists_412
  · exact exists_413
  · exact exists_414
  · exact exists_415
  · exact exists_416
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n := by
  interval_cases n
  · exact exists_421
  · exact exists_422
  · exact exists_423
  · exact exists_424
  · exact exists_425
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
  · exact exists_430
  · exact exists_431
  · exact exists_432
  · exact exists_433
  · exact exists_434
  · exact exists_435
  · exact exists_436
  · exact exists_437
  · exact exists_438
  · exact exists_439
  · exact exists_440
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n := by
  interval_cases n
  · exact exists_441
  · exact exists_442
  · exact exists_443
  · exact exists_444
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact exists_448
  · exact exists_449
  · exact exists_450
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
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n := by
  interval_cases n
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
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n := by
  interval_cases n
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
private theorem exists_block_501_520 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 520) :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n := by
  interval_cases n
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
  · exact exists_520
private theorem exists_block_521_540 (n : ℕ) (hlo : 521 ≤ n) (hhi : n ≤ 540) :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n := by
  interval_cases n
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
  · exact exists_540
private theorem exists_block_541_550 (n : ℕ) (hlo : 541 ≤ n) (hhi : n ≤ 550) :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n := by
  interval_cases n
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

private theorem exists_of_range (n : ℕ) (hn : 400 < n) (hN : n ≤ 550) :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n := by
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h421)
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441)
  rcases Nat.lt_or_ge n 461 with h461 | h461
  · exact exists_block_441_460 n h441 (Nat.lt_succ_iff.mp h461)
  rcases Nat.lt_or_ge n 481 with h481 | h481
  · exact exists_block_461_480 n h461 (Nat.lt_succ_iff.mp h481)
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact exists_block_481_500 n h481 (Nat.lt_succ_iff.mp h501)
  rcases Nat.lt_or_ge n 521 with h521 | h521
  · exact exists_block_501_520 n h501 (Nat.lt_succ_iff.mp h521)
  rcases Nat.lt_or_ge n 541 with h541 | h541
  · exact exists_block_521_540 n h521 (Nat.lt_succ_iff.mp h541)
  exact exists_block_541_550 n h541 hN

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 550 → ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n

def H2 : Prop :=
  ∀ n : ℕ, 550 < n → ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a350021_R1_H2_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 550 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a350021_R1_H2_R1_H2_R1
