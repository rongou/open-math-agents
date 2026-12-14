import OMAReductions.R_oeis_a219842_R1
import Mathlib

/-
  Every n with 357 < n ≤ 507 is x + y with 2xy ± 1 twin primes.
  The leftover is every n with 507 < n ≤ 10^8.
-/

namespace OMA.R_oeis_a219842_R1_H3_R1

private theorem exists_358 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 358 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨3, 355, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 359 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨2, 357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 360 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨3, 357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 361 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨6, 355, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 362 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨6, 356, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 363 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨45, 318, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 364 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨49, 315, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 365 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨2, 363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 366 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨15, 351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 367 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨36, 331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 368 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨33, 335, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 369 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨105, 264, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 370 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨13, 357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 371 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨38, 333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 372 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨15, 357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 373 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨9, 364, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 374 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨2, 372, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 375 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨21, 354, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 376 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨3, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 377 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨15, 362, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 378 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨15, 363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 379 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨4, 375, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 380 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨29, 351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 381 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨3, 378, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 382 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨61, 321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 383 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨14, 369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 384 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨15, 369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 385 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨6, 379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 386 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨21, 365, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 387 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨12, 375, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 388 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨3, 385, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 389 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨14, 375, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 390 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨30, 360, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 391 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨33, 358, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 392 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨21, 371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 393 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨3, 390, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 394 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨4, 390, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 395 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨9, 386, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 396 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨63, 333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 397 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨12, 385, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 398 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨5, 393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 399 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨90, 309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 400 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨3, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 401 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨23, 378, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 402 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨51, 351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 403 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨13, 390, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 404 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨2, 402, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 405 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨6, 399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 406 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨1, 405, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 407 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨2, 405, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 408 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨60, 348, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 409 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨22, 387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 410 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨5, 405, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 411 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨30, 381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 412 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨1, 411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 413 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨14, 399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 414 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨15, 399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 415 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨1, 414, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 416 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨71, 345, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 417 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨6, 411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 418 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨13, 405, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 419 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨2, 417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 420 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨6, 414, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 421 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨10, 411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 422 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨11, 411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 423 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨15, 408, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 424 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨4, 420, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 425 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨9, 416, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 426 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨105, 321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 427 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨7, 420, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 428 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨3, 425, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 429 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨9, 420, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 430 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨1, 429, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 431 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨5, 426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 432 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨66, 366, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 433 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨15, 418, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 434 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨74, 360, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 435 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨3, 432, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 436 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨25, 411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 437 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨30, 407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 438 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨33, 405, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 439 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨34, 405, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 440 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨9, 431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 441 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨165, 276, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 442 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨1, 441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 443 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨8, 435, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 444 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨42, 402, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 445 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨4, 441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 446 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨3, 443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 447 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨60, 387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 448 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨84, 364, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 449 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨2, 447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 450 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨39, 411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 451 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨3, 448, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 452 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨32, 420, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 453 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨159, 294, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 454 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨9, 445, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 455 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨3, 452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 456 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨33, 423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 457 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨7, 450, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 458 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨3, 455, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 459 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨189, 270, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 460 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨10, 450, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 461 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨23, 438, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 462 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨21, 441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 463 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨4, 459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 464 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨39, 425, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 465 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨42, 423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 466 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨6, 460, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 467 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨110, 357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 468 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨3, 465, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 469 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨97, 372, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 470 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨2, 468, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 471 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨15, 456, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 472 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨10, 462, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 473 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨20, 453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 474 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨24, 450, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 475 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨4, 471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 476 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨6, 470, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 477 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨6, 471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 478 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨30, 448, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 479 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨24, 455, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 480 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨18, 462, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 481 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨10, 471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 482 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨15, 467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 483 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨48, 435, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 484 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨30, 454, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 485 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨2, 483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 486 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨66, 420, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 487 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨60, 427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 488 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨24, 464, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 489 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨30, 459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 490 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨7, 483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 491 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨18, 473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 492 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨36, 456, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 493 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨58, 435, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 494 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨32, 462, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 495 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨6, 489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 496 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨6, 490, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 497 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨20, 477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 498 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨3, 495, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 499 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨9, 490, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 500 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨9, 491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 501 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨18, 483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 502 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨55, 447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 503 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨3, 500, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 504 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨24, 480, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 505 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨12, 493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 506 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨5, 501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 507 = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime :=
  ⟨30, 477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_358_377 (n : ℕ) (hlo : 358 ≤ n) (hhi : n ≤ 377) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_358
  · exact exists_359
  · exact exists_360
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
  · exact exists_376
  · exact exists_377
private theorem exists_block_378_397 (n : ℕ) (hlo : 378 ≤ n) (hhi : n ≤ 397) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_378
  · exact exists_379
  · exact exists_380
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact exists_384
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
  · exact exists_390
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
  · exact exists_397
private theorem exists_block_398_417 (n : ℕ) (hlo : 398 ≤ n) (hhi : n ≤ 417) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_398
  · exact exists_399
  · exact exists_400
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
private theorem exists_block_418_437 (n : ℕ) (hlo : 418 ≤ n) (hhi : n ≤ 437) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_418
  · exact exists_419
  · exact exists_420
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
private theorem exists_block_438_457 (n : ℕ) (hlo : 438 ≤ n) (hhi : n ≤ 457) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_438
  · exact exists_439
  · exact exists_440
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
private theorem exists_block_458_477 (n : ℕ) (hlo : 458 ≤ n) (hhi : n ≤ 477) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime := by
  interval_cases n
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
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
  · exact exists_475
  · exact exists_476
  · exact exists_477
private theorem exists_block_478_497 (n : ℕ) (hlo : 478 ≤ n) (hhi : n ≤ 497) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime := by
  interval_cases n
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
  · exact exists_491
  · exact exists_492
  · exact exists_493
  · exact exists_494
  · exact exists_495
  · exact exists_496
  · exact exists_497
private theorem exists_block_498_507 (n : ℕ) (hlo : 498 ≤ n) (hhi : n ≤ 507) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime := by
  interval_cases n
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

private theorem exists_of_range (n : ℕ) (hn : 357 < n) (hN : n ≤ 507) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime := by
  rcases Nat.lt_or_ge n 378 with h378 | h378
  · exact exists_block_358_377 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h378)
  rcases Nat.lt_or_ge n 398 with h398 | h398
  · exact exists_block_378_397 n h378 (Nat.lt_succ_iff.mp h398)
  rcases Nat.lt_or_ge n 418 with h418 | h418
  · exact exists_block_398_417 n h398 (Nat.lt_succ_iff.mp h418)
  rcases Nat.lt_or_ge n 438 with h438 | h438
  · exact exists_block_418_437 n h418 (Nat.lt_succ_iff.mp h438)
  rcases Nat.lt_or_ge n 458 with h458 | h458
  · exact exists_block_438_457 n h438 (Nat.lt_succ_iff.mp h458)
  rcases Nat.lt_or_ge n 478 with h478 | h478
  · exact exists_block_458_477 n h458 (Nat.lt_succ_iff.mp h478)
  rcases Nat.lt_or_ge n 498 with h498 | h498
  · exact exists_block_478_497 n h478 (Nat.lt_succ_iff.mp h498)
  exact exists_block_498_507 n h498 hN

def H1 : Prop :=
  ∀ n : ℕ, 357 < n → n ≤ 507 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 507 < n → n ≤ 100000000 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a219842_R1.H3 := by
  intro h1 h2 n hl hN
  rcases Nat.lt_or_ge 507 n with h | h
  · exact h2 n h hN
  · exact h1 n hl h

end OMA.R_oeis_a219842_R1_H3_R1
