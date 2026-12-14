import OMAReductions.R_oeis_a398132_R1
import Mathlib

/-
  Every prime n with 400 < n ≤ 550 is the average of primes p < n < q.
  The leftover is every prime n > 550.
-/

namespace OMA.R_oeis_a398132_R1_H2_R1

private theorem exists_401 (hp : Nat.Prime 401) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 401 ∧ 401 < q ∧ p + q = 2 * 401 :=
  ⟨383, 419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (hp : Nat.Prime 402) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 402 ∧ 402 < q ∧ p + q = 2 * 402 :=
  absurd hp (by norm_num)
private theorem exists_403 (hp : Nat.Prime 403) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 403 ∧ 403 < q ∧ p + q = 2 * 403 :=
  absurd hp (by norm_num)
private theorem exists_404 (hp : Nat.Prime 404) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 404 ∧ 404 < q ∧ p + q = 2 * 404 :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : Nat.Prime 405) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 405 ∧ 405 < q ∧ p + q = 2 * 405 :=
  absurd hp (by norm_num)
private theorem exists_406 (hp : Nat.Prime 406) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 406 ∧ 406 < q ∧ p + q = 2 * 406 :=
  absurd hp (by norm_num)
private theorem exists_407 (hp : Nat.Prime 407) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 407 ∧ 407 < q ∧ p + q = 2 * 407 :=
  absurd hp (by norm_num)
private theorem exists_408 (hp : Nat.Prime 408) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 408 ∧ 408 < q ∧ p + q = 2 * 408 :=
  absurd hp (by norm_num)
private theorem exists_409 (hp : Nat.Prime 409) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 409 ∧ 409 < q ∧ p + q = 2 * 409 :=
  ⟨397, 421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (hp : Nat.Prime 410) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 410 ∧ 410 < q ∧ p + q = 2 * 410 :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : Nat.Prime 411) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 411 ∧ 411 < q ∧ p + q = 2 * 411 :=
  absurd hp (by norm_num)
private theorem exists_412 (hp : Nat.Prime 412) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 412 ∧ 412 < q ∧ p + q = 2 * 412 :=
  absurd hp (by norm_num)
private theorem exists_413 (hp : Nat.Prime 413) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 413 ∧ 413 < q ∧ p + q = 2 * 413 :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : Nat.Prime 414) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 414 ∧ 414 < q ∧ p + q = 2 * 414 :=
  absurd hp (by norm_num)
private theorem exists_415 (hp : Nat.Prime 415) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 415 ∧ 415 < q ∧ p + q = 2 * 415 :=
  absurd hp (by norm_num)
private theorem exists_416 (hp : Nat.Prime 416) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 416 ∧ 416 < q ∧ p + q = 2 * 416 :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : Nat.Prime 417) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 417 ∧ 417 < q ∧ p + q = 2 * 417 :=
  absurd hp (by norm_num)
private theorem exists_418 (hp : Nat.Prime 418) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 418 ∧ 418 < q ∧ p + q = 2 * 418 :=
  absurd hp (by norm_num)
private theorem exists_419 (hp : Nat.Prime 419) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 419 ∧ 419 < q ∧ p + q = 2 * 419 :=
  ⟨389, 449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (hp : Nat.Prime 420) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 420 ∧ 420 < q ∧ p + q = 2 * 420 :=
  absurd hp (by norm_num)
private theorem exists_421 (hp : Nat.Prime 421) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 421 ∧ 421 < q ∧ p + q = 2 * 421 :=
  ⟨409, 433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (hp : Nat.Prime 422) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 422 ∧ 422 < q ∧ p + q = 2 * 422 :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : Nat.Prime 423) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 423 ∧ 423 < q ∧ p + q = 2 * 423 :=
  absurd hp (by norm_num)
private theorem exists_424 (hp : Nat.Prime 424) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 424 ∧ 424 < q ∧ p + q = 2 * 424 :=
  absurd hp (by norm_num)
private theorem exists_425 (hp : Nat.Prime 425) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 425 ∧ 425 < q ∧ p + q = 2 * 425 :=
  absurd hp (by norm_num)
private theorem exists_426 (hp : Nat.Prime 426) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 426 ∧ 426 < q ∧ p + q = 2 * 426 :=
  absurd hp (by norm_num)
private theorem exists_427 (hp : Nat.Prime 427) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 427 ∧ 427 < q ∧ p + q = 2 * 427 :=
  absurd hp (by norm_num)
private theorem exists_428 (hp : Nat.Prime 428) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 428 ∧ 428 < q ∧ p + q = 2 * 428 :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : Nat.Prime 429) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 429 ∧ 429 < q ∧ p + q = 2 * 429 :=
  absurd hp (by norm_num)
private theorem exists_430 (hp : Nat.Prime 430) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 430 ∧ 430 < q ∧ p + q = 2 * 430 :=
  absurd hp (by norm_num)
private theorem exists_431 (hp : Nat.Prime 431) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 431 ∧ 431 < q ∧ p + q = 2 * 431 :=
  ⟨419, 443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hp : Nat.Prime 432) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 432 ∧ 432 < q ∧ p + q = 2 * 432 :=
  absurd hp (by norm_num)
private theorem exists_433 (hp : Nat.Prime 433) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 433 ∧ 433 < q ∧ p + q = 2 * 433 :=
  ⟨409, 457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (hp : Nat.Prime 434) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 434 ∧ 434 < q ∧ p + q = 2 * 434 :=
  absurd hp (by norm_num)
private theorem exists_435 (hp : Nat.Prime 435) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 435 ∧ 435 < q ∧ p + q = 2 * 435 :=
  absurd hp (by norm_num)
private theorem exists_436 (hp : Nat.Prime 436) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 436 ∧ 436 < q ∧ p + q = 2 * 436 :=
  absurd hp (by norm_num)
private theorem exists_437 (hp : Nat.Prime 437) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 437 ∧ 437 < q ∧ p + q = 2 * 437 :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : Nat.Prime 438) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 438 ∧ 438 < q ∧ p + q = 2 * 438 :=
  absurd hp (by norm_num)
private theorem exists_439 (hp : Nat.Prime 439) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 439 ∧ 439 < q ∧ p + q = 2 * 439 :=
  ⟨421, 457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (hp : Nat.Prime 440) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 440 ∧ 440 < q ∧ p + q = 2 * 440 :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : Nat.Prime 441) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 441 ∧ 441 < q ∧ p + q = 2 * 441 :=
  absurd hp (by norm_num)
private theorem exists_442 (hp : Nat.Prime 442) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 442 ∧ 442 < q ∧ p + q = 2 * 442 :=
  absurd hp (by norm_num)
private theorem exists_443 (hp : Nat.Prime 443) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 443 ∧ 443 < q ∧ p + q = 2 * 443 :=
  ⟨419, 467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hp : Nat.Prime 444) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 444 ∧ 444 < q ∧ p + q = 2 * 444 :=
  absurd hp (by norm_num)
private theorem exists_445 (hp : Nat.Prime 445) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 445 ∧ 445 < q ∧ p + q = 2 * 445 :=
  absurd hp (by norm_num)
private theorem exists_446 (hp : Nat.Prime 446) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 446 ∧ 446 < q ∧ p + q = 2 * 446 :=
  absurd hp (by norm_num)
private theorem exists_447 (hp : Nat.Prime 447) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 447 ∧ 447 < q ∧ p + q = 2 * 447 :=
  absurd hp (by norm_num)
private theorem exists_448 (hp : Nat.Prime 448) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 448 ∧ 448 < q ∧ p + q = 2 * 448 :=
  absurd hp (by norm_num)
private theorem exists_449 (hp : Nat.Prime 449) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 449 ∧ 449 < q ∧ p + q = 2 * 449 :=
  ⟨431, 467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (hp : Nat.Prime 450) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 450 ∧ 450 < q ∧ p + q = 2 * 450 :=
  absurd hp (by norm_num)
private theorem exists_451 (hp : Nat.Prime 451) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 451 ∧ 451 < q ∧ p + q = 2 * 451 :=
  absurd hp (by norm_num)
private theorem exists_452 (hp : Nat.Prime 452) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 452 ∧ 452 < q ∧ p + q = 2 * 452 :=
  absurd hp (by norm_num)
private theorem exists_453 (hp : Nat.Prime 453) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 453 ∧ 453 < q ∧ p + q = 2 * 453 :=
  absurd hp (by norm_num)
private theorem exists_454 (hp : Nat.Prime 454) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 454 ∧ 454 < q ∧ p + q = 2 * 454 :=
  absurd hp (by norm_num)
private theorem exists_455 (hp : Nat.Prime 455) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 455 ∧ 455 < q ∧ p + q = 2 * 455 :=
  absurd hp (by norm_num)
private theorem exists_456 (hp : Nat.Prime 456) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 456 ∧ 456 < q ∧ p + q = 2 * 456 :=
  absurd hp (by norm_num)
private theorem exists_457 (hp : Nat.Prime 457) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 457 ∧ 457 < q ∧ p + q = 2 * 457 :=
  ⟨373, 541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (hp : Nat.Prime 458) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 458 ∧ 458 < q ∧ p + q = 2 * 458 :=
  absurd hp (by norm_num)
private theorem exists_459 (hp : Nat.Prime 459) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 459 ∧ 459 < q ∧ p + q = 2 * 459 :=
  absurd hp (by norm_num)
private theorem exists_460 (hp : Nat.Prime 460) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 460 ∧ 460 < q ∧ p + q = 2 * 460 :=
  absurd hp (by norm_num)
private theorem exists_461 (hp : Nat.Prime 461) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 461 ∧ 461 < q ∧ p + q = 2 * 461 :=
  ⟨443, 479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (hp : Nat.Prime 462) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 462 ∧ 462 < q ∧ p + q = 2 * 462 :=
  absurd hp (by norm_num)
private theorem exists_463 (hp : Nat.Prime 463) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 463 ∧ 463 < q ∧ p + q = 2 * 463 :=
  ⟨439, 487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (hp : Nat.Prime 464) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 464 ∧ 464 < q ∧ p + q = 2 * 464 :=
  absurd hp (by norm_num)
private theorem exists_465 (hp : Nat.Prime 465) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 465 ∧ 465 < q ∧ p + q = 2 * 465 :=
  absurd hp (by norm_num)
private theorem exists_466 (hp : Nat.Prime 466) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 466 ∧ 466 < q ∧ p + q = 2 * 466 :=
  absurd hp (by norm_num)
private theorem exists_467 (hp : Nat.Prime 467) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 467 ∧ 467 < q ∧ p + q = 2 * 467 :=
  ⟨443, 491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (hp : Nat.Prime 468) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 468 ∧ 468 < q ∧ p + q = 2 * 468 :=
  absurd hp (by norm_num)
private theorem exists_469 (hp : Nat.Prime 469) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 469 ∧ 469 < q ∧ p + q = 2 * 469 :=
  absurd hp (by norm_num)
private theorem exists_470 (hp : Nat.Prime 470) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 470 ∧ 470 < q ∧ p + q = 2 * 470 :=
  absurd hp (by norm_num)
private theorem exists_471 (hp : Nat.Prime 471) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 471 ∧ 471 < q ∧ p + q = 2 * 471 :=
  absurd hp (by norm_num)
private theorem exists_472 (hp : Nat.Prime 472) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 472 ∧ 472 < q ∧ p + q = 2 * 472 :=
  absurd hp (by norm_num)
private theorem exists_473 (hp : Nat.Prime 473) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 473 ∧ 473 < q ∧ p + q = 2 * 473 :=
  absurd hp (by norm_num)
private theorem exists_474 (hp : Nat.Prime 474) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 474 ∧ 474 < q ∧ p + q = 2 * 474 :=
  absurd hp (by norm_num)
private theorem exists_475 (hp : Nat.Prime 475) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 475 ∧ 475 < q ∧ p + q = 2 * 475 :=
  absurd hp (by norm_num)
private theorem exists_476 (hp : Nat.Prime 476) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 476 ∧ 476 < q ∧ p + q = 2 * 476 :=
  absurd hp (by norm_num)
private theorem exists_477 (hp : Nat.Prime 477) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 477 ∧ 477 < q ∧ p + q = 2 * 477 :=
  absurd hp (by norm_num)
private theorem exists_478 (hp : Nat.Prime 478) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 478 ∧ 478 < q ∧ p + q = 2 * 478 :=
  absurd hp (by norm_num)
private theorem exists_479 (hp : Nat.Prime 479) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 479 ∧ 479 < q ∧ p + q = 2 * 479 :=
  ⟨467, 491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hp : Nat.Prime 480) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 480 ∧ 480 < q ∧ p + q = 2 * 480 :=
  absurd hp (by norm_num)
private theorem exists_481 (hp : Nat.Prime 481) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 481 ∧ 481 < q ∧ p + q = 2 * 481 :=
  absurd hp (by norm_num)
private theorem exists_482 (hp : Nat.Prime 482) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 482 ∧ 482 < q ∧ p + q = 2 * 482 :=
  absurd hp (by norm_num)
private theorem exists_483 (hp : Nat.Prime 483) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 483 ∧ 483 < q ∧ p + q = 2 * 483 :=
  absurd hp (by norm_num)
private theorem exists_484 (hp : Nat.Prime 484) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 484 ∧ 484 < q ∧ p + q = 2 * 484 :=
  absurd hp (by norm_num)
private theorem exists_485 (hp : Nat.Prime 485) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 485 ∧ 485 < q ∧ p + q = 2 * 485 :=
  absurd hp (by norm_num)
private theorem exists_486 (hp : Nat.Prime 486) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 486 ∧ 486 < q ∧ p + q = 2 * 486 :=
  absurd hp (by norm_num)
private theorem exists_487 (hp : Nat.Prime 487) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 487 ∧ 487 < q ∧ p + q = 2 * 487 :=
  ⟨433, 541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hp : Nat.Prime 488) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 488 ∧ 488 < q ∧ p + q = 2 * 488 :=
  absurd hp (by norm_num)
private theorem exists_489 (hp : Nat.Prime 489) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 489 ∧ 489 < q ∧ p + q = 2 * 489 :=
  absurd hp (by norm_num)
private theorem exists_490 (hp : Nat.Prime 490) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 490 ∧ 490 < q ∧ p + q = 2 * 490 :=
  absurd hp (by norm_num)
private theorem exists_491 (hp : Nat.Prime 491) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 491 ∧ 491 < q ∧ p + q = 2 * 491 :=
  ⟨479, 503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hp : Nat.Prime 492) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 492 ∧ 492 < q ∧ p + q = 2 * 492 :=
  absurd hp (by norm_num)
private theorem exists_493 (hp : Nat.Prime 493) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 493 ∧ 493 < q ∧ p + q = 2 * 493 :=
  absurd hp (by norm_num)
private theorem exists_494 (hp : Nat.Prime 494) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 494 ∧ 494 < q ∧ p + q = 2 * 494 :=
  absurd hp (by norm_num)
private theorem exists_495 (hp : Nat.Prime 495) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 495 ∧ 495 < q ∧ p + q = 2 * 495 :=
  absurd hp (by norm_num)
private theorem exists_496 (hp : Nat.Prime 496) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 496 ∧ 496 < q ∧ p + q = 2 * 496 :=
  absurd hp (by norm_num)
private theorem exists_497 (hp : Nat.Prime 497) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 497 ∧ 497 < q ∧ p + q = 2 * 497 :=
  absurd hp (by norm_num)
private theorem exists_498 (hp : Nat.Prime 498) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 498 ∧ 498 < q ∧ p + q = 2 * 498 :=
  absurd hp (by norm_num)
private theorem exists_499 (hp : Nat.Prime 499) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 499 ∧ 499 < q ∧ p + q = 2 * 499 :=
  ⟨457, 541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (hp : Nat.Prime 500) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 500 ∧ 500 < q ∧ p + q = 2 * 500 :=
  absurd hp (by norm_num)
private theorem exists_501 (hp : Nat.Prime 501) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 501 ∧ 501 < q ∧ p + q = 2 * 501 :=
  absurd hp (by norm_num)
private theorem exists_502 (hp : Nat.Prime 502) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 502 ∧ 502 < q ∧ p + q = 2 * 502 :=
  absurd hp (by norm_num)
private theorem exists_503 (hp : Nat.Prime 503) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 503 ∧ 503 < q ∧ p + q = 2 * 503 :=
  ⟨449, 557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hp : Nat.Prime 504) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 504 ∧ 504 < q ∧ p + q = 2 * 504 :=
  absurd hp (by norm_num)
private theorem exists_505 (hp : Nat.Prime 505) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 505 ∧ 505 < q ∧ p + q = 2 * 505 :=
  absurd hp (by norm_num)
private theorem exists_506 (hp : Nat.Prime 506) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 506 ∧ 506 < q ∧ p + q = 2 * 506 :=
  absurd hp (by norm_num)
private theorem exists_507 (hp : Nat.Prime 507) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 507 ∧ 507 < q ∧ p + q = 2 * 507 :=
  absurd hp (by norm_num)
private theorem exists_508 (hp : Nat.Prime 508) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 508 ∧ 508 < q ∧ p + q = 2 * 508 :=
  absurd hp (by norm_num)
private theorem exists_509 (hp : Nat.Prime 509) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 509 ∧ 509 < q ∧ p + q = 2 * 509 :=
  ⟨461, 557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (hp : Nat.Prime 510) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 510 ∧ 510 < q ∧ p + q = 2 * 510 :=
  absurd hp (by norm_num)
private theorem exists_511 (hp : Nat.Prime 511) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 511 ∧ 511 < q ∧ p + q = 2 * 511 :=
  absurd hp (by norm_num)
private theorem exists_512 (hp : Nat.Prime 512) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 512 ∧ 512 < q ∧ p + q = 2 * 512 :=
  absurd hp (by norm_num)
private theorem exists_513 (hp : Nat.Prime 513) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 513 ∧ 513 < q ∧ p + q = 2 * 513 :=
  absurd hp (by norm_num)
private theorem exists_514 (hp : Nat.Prime 514) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 514 ∧ 514 < q ∧ p + q = 2 * 514 :=
  absurd hp (by norm_num)
private theorem exists_515 (hp : Nat.Prime 515) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 515 ∧ 515 < q ∧ p + q = 2 * 515 :=
  absurd hp (by norm_num)
private theorem exists_516 (hp : Nat.Prime 516) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 516 ∧ 516 < q ∧ p + q = 2 * 516 :=
  absurd hp (by norm_num)
private theorem exists_517 (hp : Nat.Prime 517) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 517 ∧ 517 < q ∧ p + q = 2 * 517 :=
  absurd hp (by norm_num)
private theorem exists_518 (hp : Nat.Prime 518) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 518 ∧ 518 < q ∧ p + q = 2 * 518 :=
  absurd hp (by norm_num)
private theorem exists_519 (hp : Nat.Prime 519) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 519 ∧ 519 < q ∧ p + q = 2 * 519 :=
  absurd hp (by norm_num)
private theorem exists_520 (hp : Nat.Prime 520) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 520 ∧ 520 < q ∧ p + q = 2 * 520 :=
  absurd hp (by norm_num)
private theorem exists_521 (hp : Nat.Prime 521) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 521 ∧ 521 < q ∧ p + q = 2 * 521 :=
  ⟨479, 563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (hp : Nat.Prime 522) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 522 ∧ 522 < q ∧ p + q = 2 * 522 :=
  absurd hp (by norm_num)
private theorem exists_523 (hp : Nat.Prime 523) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 523 ∧ 523 < q ∧ p + q = 2 * 523 :=
  ⟨499, 547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hp : Nat.Prime 524) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 524 ∧ 524 < q ∧ p + q = 2 * 524 :=
  absurd hp (by norm_num)
private theorem exists_525 (hp : Nat.Prime 525) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 525 ∧ 525 < q ∧ p + q = 2 * 525 :=
  absurd hp (by norm_num)
private theorem exists_526 (hp : Nat.Prime 526) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 526 ∧ 526 < q ∧ p + q = 2 * 526 :=
  absurd hp (by norm_num)
private theorem exists_527 (hp : Nat.Prime 527) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 527 ∧ 527 < q ∧ p + q = 2 * 527 :=
  absurd hp (by norm_num)
private theorem exists_528 (hp : Nat.Prime 528) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 528 ∧ 528 < q ∧ p + q = 2 * 528 :=
  absurd hp (by norm_num)
private theorem exists_529 (hp : Nat.Prime 529) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 529 ∧ 529 < q ∧ p + q = 2 * 529 :=
  absurd hp (by norm_num)
private theorem exists_530 (hp : Nat.Prime 530) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 530 ∧ 530 < q ∧ p + q = 2 * 530 :=
  absurd hp (by norm_num)
private theorem exists_531 (hp : Nat.Prime 531) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 531 ∧ 531 < q ∧ p + q = 2 * 531 :=
  absurd hp (by norm_num)
private theorem exists_532 (hp : Nat.Prime 532) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 532 ∧ 532 < q ∧ p + q = 2 * 532 :=
  absurd hp (by norm_num)
private theorem exists_533 (hp : Nat.Prime 533) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 533 ∧ 533 < q ∧ p + q = 2 * 533 :=
  absurd hp (by norm_num)
private theorem exists_534 (hp : Nat.Prime 534) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 534 ∧ 534 < q ∧ p + q = 2 * 534 :=
  absurd hp (by norm_num)
private theorem exists_535 (hp : Nat.Prime 535) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 535 ∧ 535 < q ∧ p + q = 2 * 535 :=
  absurd hp (by norm_num)
private theorem exists_536 (hp : Nat.Prime 536) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 536 ∧ 536 < q ∧ p + q = 2 * 536 :=
  absurd hp (by norm_num)
private theorem exists_537 (hp : Nat.Prime 537) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 537 ∧ 537 < q ∧ p + q = 2 * 537 :=
  absurd hp (by norm_num)
private theorem exists_538 (hp : Nat.Prime 538) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 538 ∧ 538 < q ∧ p + q = 2 * 538 :=
  absurd hp (by norm_num)
private theorem exists_539 (hp : Nat.Prime 539) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 539 ∧ 539 < q ∧ p + q = 2 * 539 :=
  absurd hp (by norm_num)
private theorem exists_540 (hp : Nat.Prime 540) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 540 ∧ 540 < q ∧ p + q = 2 * 540 :=
  absurd hp (by norm_num)
private theorem exists_541 (hp : Nat.Prime 541) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 541 ∧ 541 < q ∧ p + q = 2 * 541 :=
  ⟨463, 619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (hp : Nat.Prime 542) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 542 ∧ 542 < q ∧ p + q = 2 * 542 :=
  absurd hp (by norm_num)
private theorem exists_543 (hp : Nat.Prime 543) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 543 ∧ 543 < q ∧ p + q = 2 * 543 :=
  absurd hp (by norm_num)
private theorem exists_544 (hp : Nat.Prime 544) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 544 ∧ 544 < q ∧ p + q = 2 * 544 :=
  absurd hp (by norm_num)
private theorem exists_545 (hp : Nat.Prime 545) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 545 ∧ 545 < q ∧ p + q = 2 * 545 :=
  absurd hp (by norm_num)
private theorem exists_546 (hp : Nat.Prime 546) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 546 ∧ 546 < q ∧ p + q = 2 * 546 :=
  absurd hp (by norm_num)
private theorem exists_547 (hp : Nat.Prime 547) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 547 ∧ 547 < q ∧ p + q = 2 * 547 :=
  ⟨523, 571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (hp : Nat.Prime 548) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 548 ∧ 548 < q ∧ p + q = 2 * 548 :=
  absurd hp (by norm_num)
private theorem exists_549 (hp : Nat.Prime 549) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 549 ∧ 549 < q ∧ p + q = 2 * 549 :=
  absurd hp (by norm_num)
private theorem exists_550 (hp : Nat.Prime 550) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 550 ∧ 550 < q ∧ p + q = 2 * 550 :=
  absurd hp (by norm_num)
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (hp : Nat.Prime n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_401 hp
  · exact exists_402 hp
  · exact exists_403 hp
  · exact exists_404 hp
  · exact exists_405 hp
  · exact exists_406 hp
  · exact exists_407 hp
  · exact exists_408 hp
  · exact exists_409 hp
  · exact exists_410 hp
  · exact exists_411 hp
  · exact exists_412 hp
  · exact exists_413 hp
  · exact exists_414 hp
  · exact exists_415 hp
  · exact exists_416 hp
  · exact exists_417 hp
  · exact exists_418 hp
  · exact exists_419 hp
  · exact exists_420 hp
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (hp : Nat.Prime n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_421 hp
  · exact exists_422 hp
  · exact exists_423 hp
  · exact exists_424 hp
  · exact exists_425 hp
  · exact exists_426 hp
  · exact exists_427 hp
  · exact exists_428 hp
  · exact exists_429 hp
  · exact exists_430 hp
  · exact exists_431 hp
  · exact exists_432 hp
  · exact exists_433 hp
  · exact exists_434 hp
  · exact exists_435 hp
  · exact exists_436 hp
  · exact exists_437 hp
  · exact exists_438 hp
  · exact exists_439 hp
  · exact exists_440 hp
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) (hp : Nat.Prime n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_441 hp
  · exact exists_442 hp
  · exact exists_443 hp
  · exact exists_444 hp
  · exact exists_445 hp
  · exact exists_446 hp
  · exact exists_447 hp
  · exact exists_448 hp
  · exact exists_449 hp
  · exact exists_450 hp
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
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) (hp : Nat.Prime n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  interval_cases n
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
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) (hp : Nat.Prime n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  interval_cases n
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
private theorem exists_block_501_520 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 520) (hp : Nat.Prime n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  interval_cases n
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
private theorem exists_block_521_540 (n : ℕ) (hlo : 521 ≤ n) (hhi : n ≤ 540) (hp : Nat.Prime n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  interval_cases n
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
private theorem exists_block_541_550 (n : ℕ) (hlo : 541 ≤ n) (hhi : n ≤ 550) (hp : Nat.Prime n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  interval_cases n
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

private theorem exists_of_range (n : ℕ) (hn : 400 < n) (hN : n ≤ 550) (hp : Nat.Prime n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h421) hp
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) hp
  rcases Nat.lt_or_ge n 461 with h461 | h461
  · exact exists_block_441_460 n h441 (Nat.lt_succ_iff.mp h461) hp
  rcases Nat.lt_or_ge n 481 with h481 | h481
  · exact exists_block_461_480 n h461 (Nat.lt_succ_iff.mp h481) hp
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact exists_block_481_500 n h481 (Nat.lt_succ_iff.mp h501) hp
  rcases Nat.lt_or_ge n 521 with h521 | h521
  · exact exists_block_501_520 n h501 (Nat.lt_succ_iff.mp h521) hp
  rcases Nat.lt_or_ge n 541 with h541 | h541
  · exact exists_block_521_540 n h521 (Nat.lt_succ_iff.mp h541) hp
  exact exists_block_541_550 n h541 hN hp

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 550 → Nat.Prime n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 550 < n → n.Prime → 3 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n

theorem H1_holds : H1 := by
  intro n hn hN hp
  exact exists_of_range n hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a398132_R1.H2 := by
  intro h1 h2 n hl hp h3
  rcases Nat.lt_or_ge 550 n with h | h
  · exact h2 n h hp h3
  · exact h1 n hl h hp

end OMA.R_oeis_a398132_R1_H2_R1
