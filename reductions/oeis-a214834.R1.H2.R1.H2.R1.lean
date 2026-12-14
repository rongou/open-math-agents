import OMAReductions.R_oeis_a214834_R1_H2_R1
import Mathlib

/-
  Every k with 350 < k ≤ 500 has i + j + 1 = k with 4i + 3 and 4j + 3 prime.
  The leftover is every k > 500.
-/

namespace OMA.R_oeis_a214834_R1_H2_R1_H2_R1

private theorem exists_351 : (0 < 351 → ∃ i j : ℕ, i + j + 1 = 351 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 349, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 : (0 < 352 → ∃ i j : ℕ, i + j + 1 = 352 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 349, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 : (0 < 353 → ∃ i j : ℕ, i + j + 1 = 353 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨11, 341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 : (0 < 354 → ∃ i j : ℕ, i + j + 1 = 354 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 349, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 : (0 < 355 → ∃ i j : ℕ, i + j + 1 = 355 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 349, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 : (0 < 356 → ∃ i j : ℕ, i + j + 1 = 356 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 355, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 : (0 < 357 → ∃ i j : ℕ, i + j + 1 = 357 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 356, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 : (0 < 358 → ∃ i j : ℕ, i + j + 1 = 358 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 356, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 : (0 < 359 → ∃ i j : ℕ, i + j + 1 = 359 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 356, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 : (0 < 360 → ∃ i j : ℕ, i + j + 1 = 360 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 359, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 : (0 < 361 → ∃ i j : ℕ, i + j + 1 = 361 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 359, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 : (0 < 362 → ∃ i j : ℕ, i + j + 1 = 362 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 : (0 < 363 → ∃ i j : ℕ, i + j + 1 = 363 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 362, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 : (0 < 364 → ∃ i j : ℕ, i + j + 1 = 364 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 362, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 : (0 < 365 → ∃ i j : ℕ, i + j + 1 = 365 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 364, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 : (0 < 366 → ∃ i j : ℕ, i + j + 1 = 366 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 364, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 : (0 < 367 → ∃ i j : ℕ, i + j + 1 = 367 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 364, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 : (0 < 368 → ∃ i j : ℕ, i + j + 1 = 368 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 : (0 < 369 → ∃ i j : ℕ, i + j + 1 = 369 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 : (0 < 370 → ∃ i j : ℕ, i + j + 1 = 370 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 : (0 < 371 → ∃ i j : ℕ, i + j + 1 = 371 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 370, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 : (0 < 372 → ∃ i j : ℕ, i + j + 1 = 372 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 : (0 < 373 → ∃ i j : ℕ, i + j + 1 = 373 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 : (0 < 374 → ∃ i j : ℕ, i + j + 1 = 374 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 : (0 < 375 → ∃ i j : ℕ, i + j + 1 = 375 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 374, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 : (0 < 376 → ∃ i j : ℕ, i + j + 1 = 376 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 374, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 : (0 < 377 → ∃ i j : ℕ, i + j + 1 = 377 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 374, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 : (0 < 378 → ∃ i j : ℕ, i + j + 1 = 378 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 : (0 < 379 → ∃ i j : ℕ, i + j + 1 = 379 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 : (0 < 380 → ∃ i j : ℕ, i + j + 1 = 380 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 : (0 < 381 → ∃ i j : ℕ, i + j + 1 = 381 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 380, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 : (0 < 382 → ∃ i j : ℕ, i + j + 1 = 382 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 380, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 : (0 < 383 → ∃ i j : ℕ, i + j + 1 = 383 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 382, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 : (0 < 384 → ∃ i j : ℕ, i + j + 1 = 384 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 382, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 : (0 < 385 → ∃ i j : ℕ, i + j + 1 = 385 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 382, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 : (0 < 386 → ∃ i j : ℕ, i + j + 1 = 386 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 385, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 : (0 < 387 → ∃ i j : ℕ, i + j + 1 = 387 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 385, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 : (0 < 388 → ∃ i j : ℕ, i + j + 1 = 388 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 385, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 : (0 < 389 → ∃ i j : ℕ, i + j + 1 = 389 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨11, 377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 : (0 < 390 → ∃ i j : ℕ, i + j + 1 = 390 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 : (0 < 391 → ∃ i j : ℕ, i + j + 1 = 391 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 : (0 < 392 → ∃ i j : ℕ, i + j + 1 = 392 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 391, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 : (0 < 393 → ∃ i j : ℕ, i + j + 1 = 393 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 392, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 : (0 < 394 → ∃ i j : ℕ, i + j + 1 = 394 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 392, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 : (0 < 395 → ∃ i j : ℕ, i + j + 1 = 395 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 394, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 : (0 < 396 → ∃ i j : ℕ, i + j + 1 = 396 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 395, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 : (0 < 397 → ∃ i j : ℕ, i + j + 1 = 397 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 395, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 : (0 < 398 → ∃ i j : ℕ, i + j + 1 = 398 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 395, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 : (0 < 399 → ∃ i j : ℕ, i + j + 1 = 399 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 394, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 : (0 < 400 → ∃ i j : ℕ, i + j + 1 = 400 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 395, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 : (0 < 401 → ∃ i j : ℕ, i + j + 1 = 401 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 395, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 : (0 < 402 → ∃ i j : ℕ, i + j + 1 = 402 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 : (0 < 403 → ∃ i j : ℕ, i + j + 1 = 403 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 : (0 < 404 → ∃ i j : ℕ, i + j + 1 = 404 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 : (0 < 405 → ∃ i j : ℕ, i + j + 1 = 405 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 404, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 : (0 < 406 → ∃ i j : ℕ, i + j + 1 = 406 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 404, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 : (0 < 407 → ∃ i j : ℕ, i + j + 1 = 407 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 406, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 : (0 < 408 → ∃ i j : ℕ, i + j + 1 = 408 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 406, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 : (0 < 409 → ∃ i j : ℕ, i + j + 1 = 409 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 406, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 : (0 < 410 → ∃ i j : ℕ, i + j + 1 = 410 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 404, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 : (0 < 411 → ∃ i j : ℕ, i + j + 1 = 411 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 406, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 : (0 < 412 → ∃ i j : ℕ, i + j + 1 = 412 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 406, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 : (0 < 413 → ∃ i j : ℕ, i + j + 1 = 413 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨11, 401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 : (0 < 414 → ∃ i j : ℕ, i + j + 1 = 414 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨7, 406, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 : (0 < 415 → ∃ i j : ℕ, i + j + 1 = 415 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨10, 404, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 : (0 < 416 → ∃ i j : ℕ, i + j + 1 = 416 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 415, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 : (0 < 417 → ∃ i j : ℕ, i + j + 1 = 417 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 416, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 : (0 < 418 → ∃ i j : ℕ, i + j + 1 = 418 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 416, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 : (0 < 419 → ∃ i j : ℕ, i + j + 1 = 419 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 416, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 : (0 < 420 → ∃ i j : ℕ, i + j + 1 = 420 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 415, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 : (0 < 421 → ∃ i j : ℕ, i + j + 1 = 421 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 416, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 : (0 < 422 → ∃ i j : ℕ, i + j + 1 = 422 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 416, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 : (0 < 423 → ∃ i j : ℕ, i + j + 1 = 423 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨7, 415, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 : (0 < 424 → ∃ i j : ℕ, i + j + 1 = 424 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨7, 416, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 : (0 < 425 → ∃ i j : ℕ, i + j + 1 = 425 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 424, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 : (0 < 426 → ∃ i j : ℕ, i + j + 1 = 426 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 424, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 : (0 < 427 → ∃ i j : ℕ, i + j + 1 = 427 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 424, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 : (0 < 428 → ∃ i j : ℕ, i + j + 1 = 428 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨11, 416, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 : (0 < 429 → ∃ i j : ℕ, i + j + 1 = 429 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 424, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 : (0 < 430 → ∃ i j : ℕ, i + j + 1 = 430 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 424, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 : (0 < 431 → ∃ i j : ℕ, i + j + 1 = 431 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 430, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 : (0 < 432 → ∃ i j : ℕ, i + j + 1 = 432 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 430, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 : (0 < 433 → ∃ i j : ℕ, i + j + 1 = 433 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 430, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 : (0 < 434 → ∃ i j : ℕ, i + j + 1 = 434 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨17, 416, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 : (0 < 435 → ∃ i j : ℕ, i + j + 1 = 435 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 430, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 : (0 < 436 → ∃ i j : ℕ, i + j + 1 = 436 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 430, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 : (0 < 437 → ∃ i j : ℕ, i + j + 1 = 437 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 436, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 : (0 < 438 → ∃ i j : ℕ, i + j + 1 = 438 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 436, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 : (0 < 439 → ∃ i j : ℕ, i + j + 1 = 439 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 436, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 : (0 < 440 → ∃ i j : ℕ, i + j + 1 = 440 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 439, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 : (0 < 441 → ∃ i j : ℕ, i + j + 1 = 441 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 439, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 : (0 < 442 → ∃ i j : ℕ, i + j + 1 = 442 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 439, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 : (0 < 443 → ∃ i j : ℕ, i + j + 1 = 443 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨26, 416, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 : (0 < 444 → ∃ i j : ℕ, i + j + 1 = 444 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 439, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 : (0 < 445 → ∃ i j : ℕ, i + j + 1 = 445 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 439, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 : (0 < 446 → ∃ i j : ℕ, i + j + 1 = 446 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 445, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 : (0 < 447 → ∃ i j : ℕ, i + j + 1 = 447 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 446, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 : (0 < 448 → ∃ i j : ℕ, i + j + 1 = 448 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 446, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 : (0 < 449 → ∃ i j : ℕ, i + j + 1 = 449 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 446, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 : (0 < 450 → ∃ i j : ℕ, i + j + 1 = 450 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 445, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 : (0 < 451 → ∃ i j : ℕ, i + j + 1 = 451 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 446, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 : (0 < 452 → ∃ i j : ℕ, i + j + 1 = 452 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 446, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 : (0 < 453 → ∃ i j : ℕ, i + j + 1 = 453 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 452, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 : (0 < 454 → ∃ i j : ℕ, i + j + 1 = 454 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 452, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 : (0 < 455 → ∃ i j : ℕ, i + j + 1 = 455 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 452, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 : (0 < 456 → ∃ i j : ℕ, i + j + 1 = 456 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 455, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 : (0 < 457 → ∃ i j : ℕ, i + j + 1 = 457 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 455, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 : (0 < 458 → ∃ i j : ℕ, i + j + 1 = 458 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 : (0 < 459 → ∃ i j : ℕ, i + j + 1 = 459 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 : (0 < 460 → ∃ i j : ℕ, i + j + 1 = 460 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 : (0 < 461 → ∃ i j : ℕ, i + j + 1 = 461 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 455, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 : (0 < 462 → ∃ i j : ℕ, i + j + 1 = 462 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 461, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 : (0 < 463 → ∃ i j : ℕ, i + j + 1 = 463 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 461, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 : (0 < 464 → ∃ i j : ℕ, i + j + 1 = 464 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 461, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 : (0 < 465 → ∃ i j : ℕ, i + j + 1 = 465 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨7, 457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 : (0 < 466 → ∃ i j : ℕ, i + j + 1 = 466 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 461, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 : (0 < 467 → ∃ i j : ℕ, i + j + 1 = 467 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 466, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 : (0 < 468 → ∃ i j : ℕ, i + j + 1 = 468 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 : (0 < 469 → ∃ i j : ℕ, i + j + 1 = 469 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 : (0 < 470 → ∃ i j : ℕ, i + j + 1 = 470 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 : (0 < 471 → ∃ i j : ℕ, i + j + 1 = 471 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 : (0 < 472 → ∃ i j : ℕ, i + j + 1 = 472 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 : (0 < 473 → ∃ i j : ℕ, i + j + 1 = 473 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 : (0 < 474 → ∃ i j : ℕ, i + j + 1 = 474 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 : (0 < 475 → ∃ i j : ℕ, i + j + 1 = 475 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 : (0 < 476 → ∃ i j : ℕ, i + j + 1 = 476 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨14, 461, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 : (0 < 477 → ∃ i j : ℕ, i + j + 1 = 477 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 476, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 : (0 < 478 → ∃ i j : ℕ, i + j + 1 = 478 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 476, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 : (0 < 479 → ∃ i j : ℕ, i + j + 1 = 479 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 476, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 : (0 < 480 → ∃ i j : ℕ, i + j + 1 = 480 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨10, 469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 : (0 < 481 → ∃ i j : ℕ, i + j + 1 = 481 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 476, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 : (0 < 482 → ∃ i j : ℕ, i + j + 1 = 482 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 476, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 : (0 < 483 → ∃ i j : ℕ, i + j + 1 = 483 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 482, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 : (0 < 484 → ∃ i j : ℕ, i + j + 1 = 484 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 482, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 : (0 < 485 → ∃ i j : ℕ, i + j + 1 = 485 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 482, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 : (0 < 486 → ∃ i j : ℕ, i + j + 1 = 486 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨16, 469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 : (0 < 487 → ∃ i j : ℕ, i + j + 1 = 487 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 482, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 : (0 < 488 → ∃ i j : ℕ, i + j + 1 = 488 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 : (0 < 489 → ∃ i j : ℕ, i + j + 1 = 489 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 : (0 < 490 → ∃ i j : ℕ, i + j + 1 = 490 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 : (0 < 491 → ∃ i j : ℕ, i + j + 1 = 491 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨14, 476, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 : (0 < 492 → ∃ i j : ℕ, i + j + 1 = 492 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 : (0 < 493 → ∃ i j : ℕ, i + j + 1 = 493 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 : (0 < 494 → ∃ i j : ℕ, i + j + 1 = 494 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨11, 482, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 : (0 < 495 → ∃ i j : ℕ, i + j + 1 = 495 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 494, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 : (0 < 496 → ∃ i j : ℕ, i + j + 1 = 496 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 494, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 : (0 < 497 → ∃ i j : ℕ, i + j + 1 = 497 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 496, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 : (0 < 498 → ∃ i j : ℕ, i + j + 1 = 498 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 496, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 : (0 < 499 → ∃ i j : ℕ, i + j + 1 = 499 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 496, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 : (0 < 500 → ∃ i j : ℕ, i + j + 1 = 500 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_351_370 (k : ℕ) (hlo : 351 ≤ k) (hhi : k ≤ 370) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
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
private theorem exists_block_371_390 (k : ℕ) (hlo : 371 ≤ k) (hhi : k ≤ 390) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
  · exact exists_376
  · exact exists_377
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
private theorem exists_block_391_410 (k : ℕ) (hlo : 391 ≤ k) (hhi : k ≤ 410) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
  · exact exists_397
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
private theorem exists_block_411_430 (k : ℕ) (hlo : 411 ≤ k) (hhi : k ≤ 430) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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
private theorem exists_block_431_450 (k : ℕ) (hlo : 431 ≤ k) (hhi : k ≤ 450) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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
private theorem exists_block_451_470 (k : ℕ) (hlo : 451 ≤ k) (hhi : k ≤ 470) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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
private theorem exists_block_471_490 (k : ℕ) (hlo : 471 ≤ k) (hhi : k ≤ 490) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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
private theorem exists_block_491_500 (k : ℕ) (hlo : 491 ≤ k) (hhi : k ≤ 500) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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

private theorem exists_of_range (k : ℕ) (hn : 350 < k) (hN : k ≤ 500) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  rcases Nat.lt_or_ge k 371 with h371 | h371
  · exact exists_block_351_370 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h371)
  rcases Nat.lt_or_ge k 391 with h391 | h391
  · exact exists_block_371_390 k h371 (Nat.lt_succ_iff.mp h391)
  rcases Nat.lt_or_ge k 411 with h411 | h411
  · exact exists_block_391_410 k h391 (Nat.lt_succ_iff.mp h411)
  rcases Nat.lt_or_ge k 431 with h431 | h431
  · exact exists_block_411_430 k h411 (Nat.lt_succ_iff.mp h431)
  rcases Nat.lt_or_ge k 451 with h451 | h451
  · exact exists_block_431_450 k h431 (Nat.lt_succ_iff.mp h451)
  rcases Nat.lt_or_ge k 471 with h471 | h471
  · exact exists_block_451_470 k h451 (Nat.lt_succ_iff.mp h471)
  rcases Nat.lt_or_ge k 491 with h491 | h491
  · exact exists_block_471_490 k h471 (Nat.lt_succ_iff.mp h491)
  exact exists_block_491_500 k h491 hN

def H1 : Prop :=
  ∀ k : ℕ, 350 < k → k ≤ 500 → (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime)

def H2 : Prop :=
  ∀ k : ℕ, 500 < k → (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime)

theorem H1_holds : H1 := by
  intro k hn hN
  exact exists_of_range k hn hN

theorem main : H1 → H2 → OMA.R_oeis_a214834_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge 500 k with h | h
  · exact h2 k h
  · exact h1 k hk h

end OMA.R_oeis_a214834_R1_H2_R1_H2_R1
