import OMAReductions.R_oeis_a171751_R1_H2_R2_H2_R1
import Mathlib

/-
  Every m with 400 < m ≤ 550 has 1 ≤ k ≤ 4m with (4m)k + 1 prime.
  The leftover is every m > 550.
-/

namespace OMA.R_oeis_a171751_R1_H2_R2_H2_R1_H2_R1

private theorem exists_401 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 401 ∧ ((4 * 401) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 402 ∧ ((4 * 402) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 403 ∧ ((4 * 403) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 404 ∧ ((4 * 404) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 405 ∧ ((4 * 405) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 406 ∧ ((4 * 406) * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 407 ∧ ((4 * 407) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 408 ∧ ((4 * 408) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 409 ∧ ((4 * 409) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 410 ∧ ((4 * 410) * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 411 ∧ ((4 * 411) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 412 ∧ ((4 * 412) * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 413 ∧ ((4 * 413) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 414 ∧ ((4 * 414) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 415 ∧ ((4 * 415) * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 416 ∧ ((4 * 416) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 417 ∧ ((4 * 417) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 418 ∧ ((4 * 418) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 419 ∧ ((4 * 419) * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 420 ∧ ((4 * 420) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 421 ∧ ((4 * 421) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 422 ∧ ((4 * 422) * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 423 ∧ ((4 * 423) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 424 ∧ ((4 * 424) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 425 ∧ ((4 * 425) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 426 ∧ ((4 * 426) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 427 ∧ ((4 * 427) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 428 ∧ ((4 * 428) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 429 ∧ ((4 * 429) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 430 ∧ ((4 * 430) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 431 ∧ ((4 * 431) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 432 ∧ ((4 * 432) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 433 ∧ ((4 * 433) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 434 ∧ ((4 * 434) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 435 ∧ ((4 * 435) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 436 ∧ ((4 * 436) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 437 ∧ ((4 * 437) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 438 ∧ ((4 * 438) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 439 ∧ ((4 * 439) * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 440 ∧ ((4 * 440) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 441 ∧ ((4 * 441) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 442 ∧ ((4 * 442) * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 443 ∧ ((4 * 443) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 444 ∧ ((4 * 444) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 445 ∧ ((4 * 445) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 446 ∧ ((4 * 446) * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 447 ∧ ((4 * 447) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 448 ∧ ((4 * 448) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 449 ∧ ((4 * 449) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 450 ∧ ((4 * 450) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 451 ∧ ((4 * 451) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 452 ∧ ((4 * 452) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 453 ∧ ((4 * 453) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 454 ∧ ((4 * 454) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 455 ∧ ((4 * 455) * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 456 ∧ ((4 * 456) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 457 ∧ ((4 * 457) * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 458 ∧ ((4 * 458) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 459 ∧ ((4 * 459) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 460 ∧ ((4 * 460) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 461 ∧ ((4 * 461) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 462 ∧ ((4 * 462) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 463 ∧ ((4 * 463) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 464 ∧ ((4 * 464) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 465 ∧ ((4 * 465) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 466 ∧ ((4 * 466) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 467 ∧ ((4 * 467) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 468 ∧ ((4 * 468) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 469 ∧ ((4 * 469) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 470 ∧ ((4 * 470) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 471 ∧ ((4 * 471) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 472 ∧ ((4 * 472) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 473 ∧ ((4 * 473) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 474 ∧ ((4 * 474) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 475 ∧ ((4 * 475) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 476 ∧ ((4 * 476) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 477 ∧ ((4 * 477) * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 478 ∧ ((4 * 478) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 479 ∧ ((4 * 479) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 480 ∧ ((4 * 480) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 481 ∧ ((4 * 481) * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 482 ∧ ((4 * 482) * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 483 ∧ ((4 * 483) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 484 ∧ ((4 * 484) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 485 ∧ ((4 * 485) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 486 ∧ ((4 * 486) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 487 ∧ ((4 * 487) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 488 ∧ ((4 * 488) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 489 ∧ ((4 * 489) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 490 ∧ ((4 * 490) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 491 ∧ ((4 * 491) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 492 ∧ ((4 * 492) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 493 ∧ ((4 * 493) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 494 ∧ ((4 * 494) * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 495 ∧ ((4 * 495) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 496 ∧ ((4 * 496) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 497 ∧ ((4 * 497) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 498 ∧ ((4 * 498) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 499 ∧ ((4 * 499) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 500 ∧ ((4 * 500) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 501 ∧ ((4 * 501) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 502 ∧ ((4 * 502) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 503 ∧ ((4 * 503) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 504 ∧ ((4 * 504) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 505 ∧ ((4 * 505) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 506 ∧ ((4 * 506) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 507 ∧ ((4 * 507) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 508 ∧ ((4 * 508) * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 509 ∧ ((4 * 509) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 510 ∧ ((4 * 510) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 511 ∧ ((4 * 511) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 512 ∧ ((4 * 512) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 513 ∧ ((4 * 513) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 514 ∧ ((4 * 514) * k + 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 515 ∧ ((4 * 515) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 516 ∧ ((4 * 516) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 517 ∧ ((4 * 517) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 518 ∧ ((4 * 518) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 519 ∧ ((4 * 519) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 520 ∧ ((4 * 520) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 521 ∧ ((4 * 521) * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 522 ∧ ((4 * 522) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 523 ∧ ((4 * 523) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 524 ∧ ((4 * 524) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 525 ∧ ((4 * 525) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 526 ∧ ((4 * 526) * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 527 ∧ ((4 * 527) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 528 ∧ ((4 * 528) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 529 ∧ ((4 * 529) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 530 ∧ ((4 * 530) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 531 ∧ ((4 * 531) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 532 ∧ ((4 * 532) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 533 ∧ ((4 * 533) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 534 ∧ ((4 * 534) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 535 ∧ ((4 * 535) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 536 ∧ ((4 * 536) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 537 ∧ ((4 * 537) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 538 ∧ ((4 * 538) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 539 ∧ ((4 * 539) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 540 ∧ ((4 * 540) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 541 ∧ ((4 * 541) * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 542 ∧ ((4 * 542) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 543 ∧ ((4 * 543) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 544 ∧ ((4 * 544) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 545 ∧ ((4 * 545) * k + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 546 ∧ ((4 * 546) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 547 ∧ ((4 * 547) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 548 ∧ ((4 * 548) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 549 ∧ ((4 * 549) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 550 ∧ ((4 * 550) * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_401_420 (m : ℕ) (hlo : 401 ≤ m) (hhi : m ≤ 420) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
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
private theorem exists_block_421_440 (m : ℕ) (hlo : 421 ≤ m) (hhi : m ≤ 440) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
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
private theorem exists_block_441_460 (m : ℕ) (hlo : 441 ≤ m) (hhi : m ≤ 460) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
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
private theorem exists_block_461_480 (m : ℕ) (hlo : 461 ≤ m) (hhi : m ≤ 480) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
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
private theorem exists_block_481_500 (m : ℕ) (hlo : 481 ≤ m) (hhi : m ≤ 500) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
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
private theorem exists_block_501_520 (m : ℕ) (hlo : 501 ≤ m) (hhi : m ≤ 520) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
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
private theorem exists_block_521_540 (m : ℕ) (hlo : 521 ≤ m) (hhi : m ≤ 540) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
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
private theorem exists_block_541_550 (m : ℕ) (hlo : 541 ≤ m) (hhi : m ≤ 550) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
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

private theorem exists_of_range (m : ℕ) (hn : 400 < m) (hN : m ≤ 550) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  rcases Nat.lt_or_ge m 421 with h421 | h421
  · exact exists_block_401_420 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h421)
  rcases Nat.lt_or_ge m 441 with h441 | h441
  · exact exists_block_421_440 m h421 (Nat.lt_succ_iff.mp h441)
  rcases Nat.lt_or_ge m 461 with h461 | h461
  · exact exists_block_441_460 m h441 (Nat.lt_succ_iff.mp h461)
  rcases Nat.lt_or_ge m 481 with h481 | h481
  · exact exists_block_461_480 m h461 (Nat.lt_succ_iff.mp h481)
  rcases Nat.lt_or_ge m 501 with h501 | h501
  · exact exists_block_481_500 m h481 (Nat.lt_succ_iff.mp h501)
  rcases Nat.lt_or_ge m 521 with h521 | h521
  · exact exists_block_501_520 m h501 (Nat.lt_succ_iff.mp h521)
  rcases Nat.lt_or_ge m 541 with h541 | h541
  · exact exists_block_521_540 m h521 (Nat.lt_succ_iff.mp h541)
  exact exists_block_541_550 m h541 hN

def H1 : Prop :=
  ∀ m : ℕ, 400 < m → m ≤ 550 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 550 < m → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 m hm
  rcases Nat.lt_or_ge 550 m with h | h
  · exact h2 m h
  · exact h1 m hm h

end OMA.R_oeis_a171751_R1_H2_R2_H2_R1_H2_R1
