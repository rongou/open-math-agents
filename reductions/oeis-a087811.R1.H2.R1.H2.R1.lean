import OMAReductions.R_oeis_a087811_R1_H2_R1
import Mathlib

/-
  Every n with 350 < n ≤ 500 has a prime in (n(n-1), n^2) and a prime in (n^2, n(n+1)).
  The leftover is every n > 500.
-/

namespace OMA.R_oeis_a087811_R1_H2_R1_H2_R1

private theorem exists_351 : (1 < 351 → (∃ p : ℕ, p.Prime ∧ 351 * (351 - 1) < p ∧ p < 351 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 351 ^ 2 < p ∧ p < 351 * (351 + 1))) :=
  fun _ => ⟨⟨122861, by norm_num, by norm_num, by norm_num⟩, ⟨123203, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_352 : (1 < 352 → (∃ p : ℕ, p.Prime ∧ 352 * (352 - 1) < p ∧ p < 352 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 352 ^ 2 < p ∧ p < 352 * (352 + 1))) :=
  fun _ => ⟨⟨123553, by norm_num, by norm_num, by norm_num⟩, ⟨123911, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_353 : (1 < 353 → (∃ p : ℕ, p.Prime ∧ 353 * (353 - 1) < p ∧ p < 353 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 353 ^ 2 < p ∧ p < 353 * (353 + 1))) :=
  fun _ => ⟨⟨124277, by norm_num, by norm_num, by norm_num⟩, ⟨124633, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_354 : (1 < 354 → (∃ p : ℕ, p.Prime ∧ 354 * (354 - 1) < p ∧ p < 354 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 354 ^ 2 < p ∧ p < 354 * (354 + 1))) :=
  fun _ => ⟨⟨124979, by norm_num, by norm_num, by norm_num⟩, ⟨125329, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_355 : (1 < 355 → (∃ p : ℕ, p.Prime ∧ 355 * (355 - 1) < p ∧ p < 355 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 355 ^ 2 < p ∧ p < 355 * (355 + 1))) :=
  fun _ => ⟨⟨125683, by norm_num, by norm_num, by norm_num⟩, ⟨126031, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_356 : (1 < 356 → (∃ p : ℕ, p.Prime ∧ 356 * (356 - 1) < p ∧ p < 356 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 356 ^ 2 < p ∧ p < 356 * (356 + 1))) :=
  fun _ => ⟨⟨126397, by norm_num, by norm_num, by norm_num⟩, ⟨126739, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_357 : (1 < 357 → (∃ p : ℕ, p.Prime ∧ 357 * (357 - 1) < p ∧ p < 357 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 357 ^ 2 < p ∧ p < 357 * (357 + 1))) :=
  fun _ => ⟨⟨127103, by norm_num, by norm_num, by norm_num⟩, ⟨127453, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_358 : (1 < 358 → (∃ p : ℕ, p.Prime ∧ 358 * (358 - 1) < p ∧ p < 358 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 358 ^ 2 < p ∧ p < 358 * (358 + 1))) :=
  fun _ => ⟨⟨127807, by norm_num, by norm_num, by norm_num⟩, ⟨128173, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_359 : (1 < 359 → (∃ p : ℕ, p.Prime ∧ 359 * (359 - 1) < p ∧ p < 359 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 359 ^ 2 < p ∧ p < 359 * (359 + 1))) :=
  fun _ => ⟨⟨128549, by norm_num, by norm_num, by norm_num⟩, ⟨128903, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_360 : (1 < 360 → (∃ p : ℕ, p.Prime ∧ 360 * (360 - 1) < p ∧ p < 360 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 360 ^ 2 < p ∧ p < 360 * (360 + 1))) :=
  fun _ => ⟨⟨129263, by norm_num, by norm_num, by norm_num⟩, ⟨129607, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_361 : (1 < 361 → (∃ p : ℕ, p.Prime ∧ 361 * (361 - 1) < p ∧ p < 361 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 361 ^ 2 < p ∧ p < 361 * (361 + 1))) :=
  fun _ => ⟨⟨129967, by norm_num, by norm_num, by norm_num⟩, ⟨130337, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_362 : (1 < 362 → (∃ p : ℕ, p.Prime ∧ 362 * (362 - 1) < p ∧ p < 362 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 362 ^ 2 < p ∧ p < 362 * (362 + 1))) :=
  fun _ => ⟨⟨130687, by norm_num, by norm_num, by norm_num⟩, ⟨131059, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_363 : (1 < 363 → (∃ p : ℕ, p.Prime ∧ 363 * (363 - 1) < p ∧ p < 363 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 363 ^ 2 < p ∧ p < 363 * (363 + 1))) :=
  fun _ => ⟨⟨131413, by norm_num, by norm_num, by norm_num⟩, ⟨131771, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_364 : (1 < 364 → (∃ p : ℕ, p.Prime ∧ 364 * (364 - 1) < p ∧ p < 364 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 364 ^ 2 < p ∧ p < 364 * (364 + 1))) :=
  fun _ => ⟨⟨132137, by norm_num, by norm_num, by norm_num⟩, ⟨132499, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_365 : (1 < 365 → (∃ p : ℕ, p.Prime ∧ 365 * (365 - 1) < p ∧ p < 365 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 365 ^ 2 < p ∧ p < 365 * (365 + 1))) :=
  fun _ => ⟨⟨132863, by norm_num, by norm_num, by norm_num⟩, ⟨133241, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_366 : (1 < 366 → (∃ p : ℕ, p.Prime ∧ 366 * (366 - 1) < p ∧ p < 366 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 366 ^ 2 < p ∧ p < 366 * (366 + 1))) :=
  fun _ => ⟨⟨133597, by norm_num, by norm_num, by norm_num⟩, ⟨133963, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_367 : (1 < 367 → (∃ p : ℕ, p.Prime ∧ 367 * (367 - 1) < p ∧ p < 367 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 367 ^ 2 < p ∧ p < 367 * (367 + 1))) :=
  fun _ => ⟨⟨134327, by norm_num, by norm_num, by norm_num⟩, ⟨134699, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_368 : (1 < 368 → (∃ p : ℕ, p.Prime ∧ 368 * (368 - 1) < p ∧ p < 368 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 368 ^ 2 < p ∧ p < 368 * (368 + 1))) :=
  fun _ => ⟨⟨135059, by norm_num, by norm_num, by norm_num⟩, ⟨135427, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_369 : (1 < 369 → (∃ p : ℕ, p.Prime ∧ 369 * (369 - 1) < p ∧ p < 369 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 369 ^ 2 < p ∧ p < 369 * (369 + 1))) :=
  fun _ => ⟨⟨135799, by norm_num, by norm_num, by norm_num⟩, ⟨136163, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_370 : (1 < 370 → (∃ p : ℕ, p.Prime ∧ 370 * (370 - 1) < p ∧ p < 370 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 370 ^ 2 < p ∧ p < 370 * (370 + 1))) :=
  fun _ => ⟨⟨136531, by norm_num, by norm_num, by norm_num⟩, ⟨136943, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_371 : (1 < 371 → (∃ p : ℕ, p.Prime ∧ 371 * (371 - 1) < p ∧ p < 371 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 371 ^ 2 < p ∧ p < 371 * (371 + 1))) :=
  fun _ => ⟨⟨137273, by norm_num, by norm_num, by norm_num⟩, ⟨137653, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_372 : (1 < 372 → (∃ p : ℕ, p.Prime ∧ 372 * (372 - 1) < p ∧ p < 372 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 372 ^ 2 < p ∧ p < 372 * (372 + 1))) :=
  fun _ => ⟨⟨138041, by norm_num, by norm_num, by norm_num⟩, ⟨138389, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_373 : (1 < 373 → (∃ p : ℕ, p.Prime ∧ 373 * (373 - 1) < p ∧ p < 373 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 373 ^ 2 < p ∧ p < 373 * (373 + 1))) :=
  fun _ => ⟨⟨138763, by norm_num, by norm_num, by norm_num⟩, ⟨139133, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_374 : (1 < 374 → (∃ p : ℕ, p.Prime ∧ 374 * (374 - 1) < p ∧ p < 374 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 374 ^ 2 < p ∧ p < 374 * (374 + 1))) :=
  fun _ => ⟨⟨139511, by norm_num, by norm_num, by norm_num⟩, ⟨139883, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_375 : (1 < 375 → (∃ p : ℕ, p.Prime ∧ 375 * (375 - 1) < p ∧ p < 375 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 375 ^ 2 < p ∧ p < 375 * (375 + 1))) :=
  fun _ => ⟨⟨140263, by norm_num, by norm_num, by norm_num⟩, ⟨140627, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_376 : (1 < 376 → (∃ p : ℕ, p.Prime ∧ 376 * (376 - 1) < p ∧ p < 376 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 376 ^ 2 < p ∧ p < 376 * (376 + 1))) :=
  fun _ => ⟨⟨141023, by norm_num, by norm_num, by norm_num⟩, ⟨141397, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_377 : (1 < 377 → (∃ p : ℕ, p.Prime ∧ 377 * (377 - 1) < p ∧ p < 377 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 377 ^ 2 < p ∧ p < 377 * (377 + 1))) :=
  fun _ => ⟨⟨141761, by norm_num, by norm_num, by norm_num⟩, ⟨142151, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_378 : (1 < 378 → (∃ p : ℕ, p.Prime ∧ 378 * (378 - 1) < p ∧ p < 378 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 378 ^ 2 < p ∧ p < 378 * (378 + 1))) :=
  fun _ => ⟨⟨142529, by norm_num, by norm_num, by norm_num⟩, ⟨142897, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_379 : (1 < 379 → (∃ p : ℕ, p.Prime ∧ 379 * (379 - 1) < p ∧ p < 379 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 379 ^ 2 < p ∧ p < 379 * (379 + 1))) :=
  fun _ => ⟨⟨143263, by norm_num, by norm_num, by norm_num⟩, ⟨143651, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_380 : (1 < 380 → (∃ p : ℕ, p.Prime ∧ 380 * (380 - 1) < p ∧ p < 380 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 380 ^ 2 < p ∧ p < 380 * (380 + 1))) :=
  fun _ => ⟨⟨144031, by norm_num, by norm_num, by norm_num⟩, ⟨144407, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_381 : (1 < 381 → (∃ p : ℕ, p.Prime ∧ 381 * (381 - 1) < p ∧ p < 381 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 381 ^ 2 < p ∧ p < 381 * (381 + 1))) :=
  fun _ => ⟨⟨144791, by norm_num, by norm_num, by norm_num⟩, ⟨145177, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_382 : (1 < 382 → (∃ p : ℕ, p.Prime ∧ 382 * (382 - 1) < p ∧ p < 382 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 382 ^ 2 < p ∧ p < 382 * (382 + 1))) :=
  fun _ => ⟨⟨145543, by norm_num, by norm_num, by norm_num⟩, ⟨145931, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_383 : (1 < 383 → (∃ p : ℕ, p.Prime ∧ 383 * (383 - 1) < p ∧ p < 383 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 383 ^ 2 < p ∧ p < 383 * (383 + 1))) :=
  fun _ => ⟨⟨146309, by norm_num, by norm_num, by norm_num⟩, ⟨146701, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_384 : (1 < 384 → (∃ p : ℕ, p.Prime ∧ 384 * (384 - 1) < p ∧ p < 384 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 384 ^ 2 < p ∧ p < 384 * (384 + 1))) :=
  fun _ => ⟨⟨147073, by norm_num, by norm_num, by norm_num⟩, ⟨147457, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_385 : (1 < 385 → (∃ p : ℕ, p.Prime ∧ 385 * (385 - 1) < p ∧ p < 385 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 385 ^ 2 < p ∧ p < 385 * (385 + 1))) :=
  fun _ => ⟨⟨147853, by norm_num, by norm_num, by norm_num⟩, ⟨148229, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_386 : (1 < 386 → (∃ p : ℕ, p.Prime ∧ 386 * (386 - 1) < p ∧ p < 386 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 386 ^ 2 < p ∧ p < 386 * (386 + 1))) :=
  fun _ => ⟨⟨148627, by norm_num, by norm_num, by norm_num⟩, ⟨148997, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_387 : (1 < 387 → (∃ p : ℕ, p.Prime ∧ 387 * (387 - 1) < p ∧ p < 387 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 387 ^ 2 < p ∧ p < 387 * (387 + 1))) :=
  fun _ => ⟨⟨149393, by norm_num, by norm_num, by norm_num⟩, ⟨149771, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_388 : (1 < 388 → (∃ p : ℕ, p.Prime ∧ 388 * (388 - 1) < p ∧ p < 388 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 388 ^ 2 < p ∧ p < 388 * (388 + 1))) :=
  fun _ => ⟨⟨150169, by norm_num, by norm_num, by norm_num⟩, ⟨150551, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_389 : (1 < 389 → (∃ p : ℕ, p.Prime ∧ 389 * (389 - 1) < p ∧ p < 389 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 389 ^ 2 < p ∧ p < 389 * (389 + 1))) :=
  fun _ => ⟨⟨150959, by norm_num, by norm_num, by norm_num⟩, ⟨151337, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_390 : (1 < 390 → (∃ p : ℕ, p.Prime ∧ 390 * (390 - 1) < p ∧ p < 390 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 390 ^ 2 < p ∧ p < 390 * (390 + 1))) :=
  fun _ => ⟨⟨151717, by norm_num, by norm_num, by norm_num⟩, ⟨152111, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_391 : (1 < 391 → (∃ p : ℕ, p.Prime ∧ 391 * (391 - 1) < p ∧ p < 391 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 391 ^ 2 < p ∧ p < 391 * (391 + 1))) :=
  fun _ => ⟨⟨152501, by norm_num, by norm_num, by norm_num⟩, ⟨152897, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_392 : (1 < 392 → (∃ p : ℕ, p.Prime ∧ 392 * (392 - 1) < p ∧ p < 392 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 392 ^ 2 < p ∧ p < 392 * (392 + 1))) :=
  fun _ => ⟨⟨153277, by norm_num, by norm_num, by norm_num⟩, ⟨153689, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_393 : (1 < 393 → (∃ p : ℕ, p.Prime ∧ 393 * (393 - 1) < p ∧ p < 393 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 393 ^ 2 < p ∧ p < 393 * (393 + 1))) :=
  fun _ => ⟨⟨154057, by norm_num, by norm_num, by norm_num⟩, ⟨154459, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_394 : (1 < 394 → (∃ p : ℕ, p.Prime ∧ 394 * (394 - 1) < p ∧ p < 394 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 394 ^ 2 < p ∧ p < 394 * (394 + 1))) :=
  fun _ => ⟨⟨154849, by norm_num, by norm_num, by norm_num⟩, ⟨155251, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_395 : (1 < 395 → (∃ p : ℕ, p.Prime ∧ 395 * (395 - 1) < p ∧ p < 395 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 395 ^ 2 < p ∧ p < 395 * (395 + 1))) :=
  fun _ => ⟨⟨155653, by norm_num, by norm_num, by norm_num⟩, ⟨156041, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_396 : (1 < 396 → (∃ p : ℕ, p.Prime ∧ 396 * (396 - 1) < p ∧ p < 396 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 396 ^ 2 < p ∧ p < 396 * (396 + 1))) :=
  fun _ => ⟨⟨156421, by norm_num, by norm_num, by norm_num⟩, ⟨156817, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_397 : (1 < 397 → (∃ p : ℕ, p.Prime ∧ 397 * (397 - 1) < p ∧ p < 397 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 397 ^ 2 < p ∧ p < 397 * (397 + 1))) :=
  fun _ => ⟨⟨157217, by norm_num, by norm_num, by norm_num⟩, ⟨157627, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_398 : (1 < 398 → (∃ p : ℕ, p.Prime ∧ 398 * (398 - 1) < p ∧ p < 398 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 398 ^ 2 < p ∧ p < 398 * (398 + 1))) :=
  fun _ => ⟨⟨158009, by norm_num, by norm_num, by norm_num⟩, ⟨158407, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_399 : (1 < 399 → (∃ p : ℕ, p.Prime ∧ 399 * (399 - 1) < p ∧ p < 399 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 399 ^ 2 < p ∧ p < 399 * (399 + 1))) :=
  fun _ => ⟨⟨158803, by norm_num, by norm_num, by norm_num⟩, ⟨159209, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_400 : (1 < 400 → (∃ p : ℕ, p.Prime ∧ 400 * (400 - 1) < p ∧ p < 400 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 400 ^ 2 < p ∧ p < 400 * (400 + 1))) :=
  fun _ => ⟨⟨159617, by norm_num, by norm_num, by norm_num⟩, ⟨160001, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_401 : (1 < 401 → (∃ p : ℕ, p.Prime ∧ 401 * (401 - 1) < p ∧ p < 401 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 401 ^ 2 < p ∧ p < 401 * (401 + 1))) :=
  fun _ => ⟨⟨160403, by norm_num, by norm_num, by norm_num⟩, ⟨160807, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_402 : (1 < 402 → (∃ p : ℕ, p.Prime ∧ 402 * (402 - 1) < p ∧ p < 402 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 402 ^ 2 < p ∧ p < 402 * (402 + 1))) :=
  fun _ => ⟨⟨161221, by norm_num, by norm_num, by norm_num⟩, ⟨161611, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_403 : (1 < 403 → (∃ p : ℕ, p.Prime ∧ 403 * (403 - 1) < p ∧ p < 403 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 403 ^ 2 < p ∧ p < 403 * (403 + 1))) :=
  fun _ => ⟨⟨162007, by norm_num, by norm_num, by norm_num⟩, ⟨162413, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_404 : (1 < 404 → (∃ p : ℕ, p.Prime ∧ 404 * (404 - 1) < p ∧ p < 404 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 404 ^ 2 < p ∧ p < 404 * (404 + 1))) :=
  fun _ => ⟨⟨162821, by norm_num, by norm_num, by norm_num⟩, ⟨163223, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_405 : (1 < 405 → (∃ p : ℕ, p.Prime ∧ 405 * (405 - 1) < p ∧ p < 405 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 405 ^ 2 < p ∧ p < 405 * (405 + 1))) :=
  fun _ => ⟨⟨163621, by norm_num, by norm_num, by norm_num⟩, ⟨164039, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_406 : (1 < 406 → (∃ p : ℕ, p.Prime ∧ 406 * (406 - 1) < p ∧ p < 406 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 406 ^ 2 < p ∧ p < 406 * (406 + 1))) :=
  fun _ => ⟨⟨164431, by norm_num, by norm_num, by norm_num⟩, ⟨164837, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_407 : (1 < 407 → (∃ p : ℕ, p.Prime ∧ 407 * (407 - 1) < p ∧ p < 407 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 407 ^ 2 < p ∧ p < 407 * (407 + 1))) :=
  fun _ => ⟨⟨165247, by norm_num, by norm_num, by norm_num⟩, ⟨165653, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_408 : (1 < 408 → (∃ p : ℕ, p.Prime ∧ 408 * (408 - 1) < p ∧ p < 408 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 408 ^ 2 < p ∧ p < 408 * (408 + 1))) :=
  fun _ => ⟨⟨166063, by norm_num, by norm_num, by norm_num⟩, ⟨166471, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_409 : (1 < 409 → (∃ p : ℕ, p.Prime ∧ 409 * (409 - 1) < p ∧ p < 409 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 409 ^ 2 < p ∧ p < 409 * (409 + 1))) :=
  fun _ => ⟨⟨166909, by norm_num, by norm_num, by norm_num⟩, ⟨167309, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_410 : (1 < 410 → (∃ p : ℕ, p.Prime ∧ 410 * (410 - 1) < p ∧ p < 410 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 410 ^ 2 < p ∧ p < 410 * (410 + 1))) :=
  fun _ => ⟨⟨167711, by norm_num, by norm_num, by norm_num⟩, ⟨168109, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_411 : (1 < 411 → (∃ p : ℕ, p.Prime ∧ 411 * (411 - 1) < p ∧ p < 411 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 411 ^ 2 < p ∧ p < 411 * (411 + 1))) :=
  fun _ => ⟨⟨168523, by norm_num, by norm_num, by norm_num⟩, ⟨168937, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_412 : (1 < 412 → (∃ p : ℕ, p.Prime ∧ 412 * (412 - 1) < p ∧ p < 412 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 412 ^ 2 < p ∧ p < 412 * (412 + 1))) :=
  fun _ => ⟨⟨169339, by norm_num, by norm_num, by norm_num⟩, ⟨169751, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_413 : (1 < 413 → (∃ p : ℕ, p.Prime ∧ 413 * (413 - 1) < p ∧ p < 413 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 413 ^ 2 < p ∧ p < 413 * (413 + 1))) :=
  fun _ => ⟨⟨170167, by norm_num, by norm_num, by norm_num⟩, ⟨170579, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_414 : (1 < 414 → (∃ p : ℕ, p.Prime ∧ 414 * (414 - 1) < p ∧ p < 414 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 414 ^ 2 < p ∧ p < 414 * (414 + 1))) :=
  fun _ => ⟨⟨171007, by norm_num, by norm_num, by norm_num⟩, ⟨171401, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_415 : (1 < 415 → (∃ p : ℕ, p.Prime ∧ 415 * (415 - 1) < p ∧ p < 415 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 415 ^ 2 < p ∧ p < 415 * (415 + 1))) :=
  fun _ => ⟨⟨171811, by norm_num, by norm_num, by norm_num⟩, ⟨172243, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_416 : (1 < 416 → (∃ p : ℕ, p.Prime ∧ 416 * (416 - 1) < p ∧ p < 416 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 416 ^ 2 < p ∧ p < 416 * (416 + 1))) :=
  fun _ => ⟨⟨172643, by norm_num, by norm_num, by norm_num⟩, ⟨173059, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_417 : (1 < 417 → (∃ p : ℕ, p.Prime ∧ 417 * (417 - 1) < p ∧ p < 417 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 417 ^ 2 < p ∧ p < 417 * (417 + 1))) :=
  fun _ => ⟨⟨173473, by norm_num, by norm_num, by norm_num⟩, ⟨173891, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_418 : (1 < 418 → (∃ p : ℕ, p.Prime ∧ 418 * (418 - 1) < p ∧ p < 418 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 418 ^ 2 < p ∧ p < 418 * (418 + 1))) :=
  fun _ => ⟨⟨174311, by norm_num, by norm_num, by norm_num⟩, ⟨174737, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_419 : (1 < 419 → (∃ p : ℕ, p.Prime ∧ 419 * (419 - 1) < p ∧ p < 419 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 419 ^ 2 < p ∧ p < 419 * (419 + 1))) :=
  fun _ => ⟨⟨175211, by norm_num, by norm_num, by norm_num⟩, ⟨175573, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_420 : (1 < 420 → (∃ p : ℕ, p.Prime ∧ 420 * (420 - 1) < p ∧ p < 420 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 420 ^ 2 < p ∧ p < 420 * (420 + 1))) :=
  fun _ => ⟨⟨175991, by norm_num, by norm_num, by norm_num⟩, ⟨176401, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_421 : (1 < 421 → (∃ p : ℕ, p.Prime ∧ 421 * (421 - 1) < p ∧ p < 421 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 421 ^ 2 < p ∧ p < 421 * (421 + 1))) :=
  fun _ => ⟨⟨176849, by norm_num, by norm_num, by norm_num⟩, ⟨177257, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_422 : (1 < 422 → (∃ p : ℕ, p.Prime ∧ 422 * (422 - 1) < p ∧ p < 422 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 422 ^ 2 < p ∧ p < 422 * (422 + 1))) :=
  fun _ => ⟨⟨177677, by norm_num, by norm_num, by norm_num⟩, ⟨178091, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_423 : (1 < 423 → (∃ p : ℕ, p.Prime ∧ 423 * (423 - 1) < p ∧ p < 423 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 423 ^ 2 < p ∧ p < 423 * (423 + 1))) :=
  fun _ => ⟨⟨178513, by norm_num, by norm_num, by norm_num⟩, ⟨178931, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_424 : (1 < 424 → (∃ p : ℕ, p.Prime ∧ 424 * (424 - 1) < p ∧ p < 424 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 424 ^ 2 < p ∧ p < 424 * (424 + 1))) :=
  fun _ => ⟨⟨179357, by norm_num, by norm_num, by norm_num⟩, ⟨179779, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_425 : (1 < 425 → (∃ p : ℕ, p.Prime ∧ 425 * (425 - 1) < p ∧ p < 425 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 425 ^ 2 < p ∧ p < 425 * (425 + 1))) :=
  fun _ => ⟨⟨180211, by norm_num, by norm_num, by norm_num⟩, ⟨180629, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_426 : (1 < 426 → (∃ p : ℕ, p.Prime ∧ 426 * (426 - 1) < p ∧ p < 426 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 426 ^ 2 < p ∧ p < 426 * (426 + 1))) :=
  fun _ => ⟨⟨181061, by norm_num, by norm_num, by norm_num⟩, ⟨181499, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_427 : (1 < 427 → (∃ p : ℕ, p.Prime ∧ 427 * (427 - 1) < p ∧ p < 427 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 427 ^ 2 < p ∧ p < 427 * (427 + 1))) :=
  fun _ => ⟨⟨181903, by norm_num, by norm_num, by norm_num⟩, ⟨182333, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_428 : (1 < 428 → (∃ p : ℕ, p.Prime ∧ 428 * (428 - 1) < p ∧ p < 428 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 428 ^ 2 < p ∧ p < 428 * (428 + 1))) :=
  fun _ => ⟨⟨182773, by norm_num, by norm_num, by norm_num⟩, ⟨183191, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_429 : (1 < 429 → (∃ p : ℕ, p.Prime ∧ 429 * (429 - 1) < p ∧ p < 429 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 429 ^ 2 < p ∧ p < 429 * (429 + 1))) :=
  fun _ => ⟨⟨183637, by norm_num, by norm_num, by norm_num⟩, ⟨184043, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_430 : (1 < 430 → (∃ p : ℕ, p.Prime ∧ 430 * (430 - 1) < p ∧ p < 430 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 430 ^ 2 < p ∧ p < 430 * (430 + 1))) :=
  fun _ => ⟨⟨184477, by norm_num, by norm_num, by norm_num⟩, ⟨184901, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_431 : (1 < 431 → (∃ p : ℕ, p.Prime ∧ 431 * (431 - 1) < p ∧ p < 431 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 431 ^ 2 < p ∧ p < 431 * (431 + 1))) :=
  fun _ => ⟨⟨185359, by norm_num, by norm_num, by norm_num⟩, ⟨185767, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_432 : (1 < 432 → (∃ p : ℕ, p.Prime ∧ 432 * (432 - 1) < p ∧ p < 432 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 432 ^ 2 < p ∧ p < 432 * (432 + 1))) :=
  fun _ => ⟨⟨186211, by norm_num, by norm_num, by norm_num⟩, ⟨186629, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_433 : (1 < 433 → (∃ p : ℕ, p.Prime ∧ 433 * (433 - 1) < p ∧ p < 433 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 433 ^ 2 < p ∧ p < 433 * (433 + 1))) :=
  fun _ => ⟨⟨187067, by norm_num, by norm_num, by norm_num⟩, ⟨187507, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_434 : (1 < 434 → (∃ p : ℕ, p.Prime ∧ 434 * (434 - 1) < p ∧ p < 434 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 434 ^ 2 < p ∧ p < 434 * (434 + 1))) :=
  fun _ => ⟨⟨187927, by norm_num, by norm_num, by norm_num⟩, ⟨188359, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_435 : (1 < 435 → (∃ p : ℕ, p.Prime ∧ 435 * (435 - 1) < p ∧ p < 435 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 435 ^ 2 < p ∧ p < 435 * (435 + 1))) :=
  fun _ => ⟨⟨188791, by norm_num, by norm_num, by norm_num⟩, ⟨189229, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_436 : (1 < 436 → (∃ p : ℕ, p.Prime ∧ 436 * (436 - 1) < p ∧ p < 436 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 436 ^ 2 < p ∧ p < 436 * (436 + 1))) :=
  fun _ => ⟨⟨189661, by norm_num, by norm_num, by norm_num⟩, ⟨190097, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_437 : (1 < 437 → (∃ p : ℕ, p.Prime ∧ 437 * (437 - 1) < p ∧ p < 437 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 437 ^ 2 < p ∧ p < 437 * (437 + 1))) :=
  fun _ => ⟨⟨190537, by norm_num, by norm_num, by norm_num⟩, ⟨190979, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_438 : (1 < 438 → (∃ p : ℕ, p.Prime ∧ 438 * (438 - 1) < p ∧ p < 438 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 438 ^ 2 < p ∧ p < 438 * (438 + 1))) :=
  fun _ => ⟨⟨191413, by norm_num, by norm_num, by norm_num⟩, ⟨191861, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_439 : (1 < 439 → (∃ p : ℕ, p.Prime ∧ 439 * (439 - 1) < p ∧ p < 439 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 439 ^ 2 < p ∧ p < 439 * (439 + 1))) :=
  fun _ => ⟨⟨192307, by norm_num, by norm_num, by norm_num⟩, ⟨192737, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_440 : (1 < 440 → (∃ p : ℕ, p.Prime ∧ 440 * (440 - 1) < p ∧ p < 440 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 440 ^ 2 < p ∧ p < 440 * (440 + 1))) :=
  fun _ => ⟨⟨193163, by norm_num, by norm_num, by norm_num⟩, ⟨193601, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_441 : (1 < 441 → (∃ p : ℕ, p.Prime ∧ 441 * (441 - 1) < p ∧ p < 441 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 441 ^ 2 < p ∧ p < 441 * (441 + 1))) :=
  fun _ => ⟨⟨194057, by norm_num, by norm_num, by norm_num⟩, ⟨194483, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_442 : (1 < 442 → (∃ p : ℕ, p.Prime ∧ 442 * (442 - 1) < p ∧ p < 442 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 442 ^ 2 < p ∧ p < 442 * (442 + 1))) :=
  fun _ => ⟨⟨194933, by norm_num, by norm_num, by norm_num⟩, ⟨195389, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_443 : (1 < 443 → (∃ p : ℕ, p.Prime ∧ 443 * (443 - 1) < p ∧ p < 443 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 443 ^ 2 < p ∧ p < 443 * (443 + 1))) :=
  fun _ => ⟨⟨195809, by norm_num, by norm_num, by norm_num⟩, ⟨196271, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_444 : (1 < 444 → (∃ p : ℕ, p.Prime ∧ 444 * (444 - 1) < p ∧ p < 444 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 444 ^ 2 < p ∧ p < 444 * (444 + 1))) :=
  fun _ => ⟨⟨196699, by norm_num, by norm_num, by norm_num⟩, ⟨197137, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_445 : (1 < 445 → (∃ p : ℕ, p.Prime ∧ 445 * (445 - 1) < p ∧ p < 445 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 445 ^ 2 < p ∧ p < 445 * (445 + 1))) :=
  fun _ => ⟨⟨197597, by norm_num, by norm_num, by norm_num⟩, ⟨198031, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_446 : (1 < 446 → (∃ p : ℕ, p.Prime ∧ 446 * (446 - 1) < p ∧ p < 446 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 446 ^ 2 < p ∧ p < 446 * (446 + 1))) :=
  fun _ => ⟨⟨198479, by norm_num, by norm_num, by norm_num⟩, ⟨198929, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_447 : (1 < 447 → (∃ p : ℕ, p.Prime ∧ 447 * (447 - 1) < p ∧ p < 447 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 447 ^ 2 < p ∧ p < 447 * (447 + 1))) :=
  fun _ => ⟨⟨199373, by norm_num, by norm_num, by norm_num⟩, ⟨199811, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_448 : (1 < 448 → (∃ p : ℕ, p.Prime ∧ 448 * (448 - 1) < p ∧ p < 448 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 448 ^ 2 < p ∧ p < 448 * (448 + 1))) :=
  fun _ => ⟨⟨200257, by norm_num, by norm_num, by norm_num⟩, ⟨200713, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_449 : (1 < 449 → (∃ p : ℕ, p.Prime ∧ 449 * (449 - 1) < p ∧ p < 449 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 449 ^ 2 < p ∧ p < 449 * (449 + 1))) :=
  fun _ => ⟨⟨201163, by norm_num, by norm_num, by norm_num⟩, ⟨201611, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_450 : (1 < 450 → (∃ p : ℕ, p.Prime ∧ 450 * (450 - 1) < p ∧ p < 450 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 450 ^ 2 < p ∧ p < 450 * (450 + 1))) :=
  fun _ => ⟨⟨202061, by norm_num, by norm_num, by norm_num⟩, ⟨202519, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_451 : (1 < 451 → (∃ p : ℕ, p.Prime ∧ 451 * (451 - 1) < p ∧ p < 451 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 451 ^ 2 < p ∧ p < 451 * (451 + 1))) :=
  fun _ => ⟨⟨202967, by norm_num, by norm_num, by norm_num⟩, ⟨203417, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_452 : (1 < 452 → (∃ p : ℕ, p.Prime ∧ 452 * (452 - 1) < p ∧ p < 452 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 452 ^ 2 < p ∧ p < 452 * (452 + 1))) :=
  fun _ => ⟨⟨203857, by norm_num, by norm_num, by norm_num⟩, ⟨204311, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_453 : (1 < 453 → (∃ p : ℕ, p.Prime ∧ 453 * (453 - 1) < p ∧ p < 453 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 453 ^ 2 < p ∧ p < 453 * (453 + 1))) :=
  fun _ => ⟨⟨204781, by norm_num, by norm_num, by norm_num⟩, ⟨205211, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_454 : (1 < 454 → (∃ p : ℕ, p.Prime ∧ 454 * (454 - 1) < p ∧ p < 454 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 454 ^ 2 < p ∧ p < 454 * (454 + 1))) :=
  fun _ => ⟨⟨205663, by norm_num, by norm_num, by norm_num⟩, ⟨206123, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_455 : (1 < 455 → (∃ p : ℕ, p.Prime ∧ 455 * (455 - 1) < p ∧ p < 455 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 455 ^ 2 < p ∧ p < 455 * (455 + 1))) :=
  fun _ => ⟨⟨206593, by norm_num, by norm_num, by norm_num⟩, ⟨207029, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_456 : (1 < 456 → (∃ p : ℕ, p.Prime ∧ 456 * (456 - 1) < p ∧ p < 456 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 456 ^ 2 < p ∧ p < 456 * (456 + 1))) :=
  fun _ => ⟨⟨207481, by norm_num, by norm_num, by norm_num⟩, ⟨207941, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_457 : (1 < 457 → (∃ p : ℕ, p.Prime ∧ 457 * (457 - 1) < p ∧ p < 457 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 457 ^ 2 < p ∧ p < 457 * (457 + 1))) :=
  fun _ => ⟨⟨208393, by norm_num, by norm_num, by norm_num⟩, ⟨208877, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_458 : (1 < 458 → (∃ p : ℕ, p.Prime ∧ 458 * (458 - 1) < p ∧ p < 458 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 458 ^ 2 < p ∧ p < 458 * (458 + 1))) :=
  fun _ => ⟨⟨209311, by norm_num, by norm_num, by norm_num⟩, ⟨209767, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_459 : (1 < 459 → (∃ p : ℕ, p.Prime ∧ 459 * (459 - 1) < p ∧ p < 459 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 459 ^ 2 < p ∧ p < 459 * (459 + 1))) :=
  fun _ => ⟨⟨210229, by norm_num, by norm_num, by norm_num⟩, ⟨210709, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_460 : (1 < 460 → (∃ p : ℕ, p.Prime ∧ 460 * (460 - 1) < p ∧ p < 460 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 460 ^ 2 < p ∧ p < 460 * (460 + 1))) :=
  fun _ => ⟨⟨211151, by norm_num, by norm_num, by norm_num⟩, ⟨211619, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_461 : (1 < 461 → (∃ p : ℕ, p.Prime ∧ 461 * (461 - 1) < p ∧ p < 461 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 461 ^ 2 < p ∧ p < 461 * (461 + 1))) :=
  fun _ => ⟨⟨212081, by norm_num, by norm_num, by norm_num⟩, ⟨212557, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_462 : (1 < 462 → (∃ p : ℕ, p.Prime ∧ 462 * (462 - 1) < p ∧ p < 462 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 462 ^ 2 < p ∧ p < 462 * (462 + 1))) :=
  fun _ => ⟨⟨212987, by norm_num, by norm_num, by norm_num⟩, ⟨213449, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_463 : (1 < 463 → (∃ p : ℕ, p.Prime ∧ 463 * (463 - 1) < p ∧ p < 463 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 463 ^ 2 < p ∧ p < 463 * (463 + 1))) :=
  fun _ => ⟨⟨213919, by norm_num, by norm_num, by norm_num⟩, ⟨214373, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_464 : (1 < 464 → (∃ p : ℕ, p.Prime ∧ 464 * (464 - 1) < p ∧ p < 464 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 464 ^ 2 < p ∧ p < 464 * (464 + 1))) :=
  fun _ => ⟨⟨214849, by norm_num, by norm_num, by norm_num⟩, ⟨215297, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_465 : (1 < 465 → (∃ p : ℕ, p.Prime ∧ 465 * (465 - 1) < p ∧ p < 465 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 465 ^ 2 < p ∧ p < 465 * (465 + 1))) :=
  fun _ => ⟨⟨215767, by norm_num, by norm_num, by norm_num⟩, ⟨216233, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_466 : (1 < 466 → (∃ p : ℕ, p.Prime ∧ 466 * (466 - 1) < p ∧ p < 466 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 466 ^ 2 < p ∧ p < 466 * (466 + 1))) :=
  fun _ => ⟨⟨216703, by norm_num, by norm_num, by norm_num⟩, ⟨217157, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_467 : (1 < 467 → (∃ p : ℕ, p.Prime ∧ 467 * (467 - 1) < p ∧ p < 467 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 467 ^ 2 < p ∧ p < 467 * (467 + 1))) :=
  fun _ => ⟨⟨217643, by norm_num, by norm_num, by norm_num⟩, ⟨218107, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_468 : (1 < 468 → (∃ p : ℕ, p.Prime ∧ 468 * (468 - 1) < p ∧ p < 468 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 468 ^ 2 < p ∧ p < 468 * (468 + 1))) :=
  fun _ => ⟨⟨218579, by norm_num, by norm_num, by norm_num⟩, ⟨219031, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_469 : (1 < 469 → (∃ p : ℕ, p.Prime ∧ 469 * (469 - 1) < p ∧ p < 469 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 469 ^ 2 < p ∧ p < 469 * (469 + 1))) :=
  fun _ => ⟨⟨219503, by norm_num, by norm_num, by norm_num⟩, ⟨219971, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_470 : (1 < 470 → (∃ p : ℕ, p.Prime ∧ 470 * (470 - 1) < p ∧ p < 470 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 470 ^ 2 < p ∧ p < 470 * (470 + 1))) :=
  fun _ => ⟨⟨220447, by norm_num, by norm_num, by norm_num⟩, ⟨220901, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_471 : (1 < 471 → (∃ p : ℕ, p.Prime ∧ 471 * (471 - 1) < p ∧ p < 471 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 471 ^ 2 < p ∧ p < 471 * (471 + 1))) :=
  fun _ => ⟨⟨221393, by norm_num, by norm_num, by norm_num⟩, ⟨221849, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_472 : (1 < 472 → (∃ p : ℕ, p.Prime ∧ 472 * (472 - 1) < p ∧ p < 472 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 472 ^ 2 < p ∧ p < 472 * (472 + 1))) :=
  fun _ => ⟨⟨222317, by norm_num, by norm_num, by norm_num⟩, ⟨222787, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_473 : (1 < 473 → (∃ p : ℕ, p.Prime ∧ 473 * (473 - 1) < p ∧ p < 473 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 473 ^ 2 < p ∧ p < 473 * (473 + 1))) :=
  fun _ => ⟨⟨223259, by norm_num, by norm_num, by norm_num⟩, ⟨223747, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_474 : (1 < 474 → (∃ p : ℕ, p.Prime ∧ 474 * (474 - 1) < p ∧ p < 474 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 474 ^ 2 < p ∧ p < 474 * (474 + 1))) :=
  fun _ => ⟨⟨224209, by norm_num, by norm_num, by norm_num⟩, ⟨224677, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_475 : (1 < 475 → (∃ p : ℕ, p.Prime ∧ 475 * (475 - 1) < p ∧ p < 475 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 475 ^ 2 < p ∧ p < 475 * (475 + 1))) :=
  fun _ => ⟨⟨225157, by norm_num, by norm_num, by norm_num⟩, ⟨225629, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_476 : (1 < 476 → (∃ p : ℕ, p.Prime ∧ 476 * (476 - 1) < p ∧ p < 476 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 476 ^ 2 < p ∧ p < 476 * (476 + 1))) :=
  fun _ => ⟨⟨226103, by norm_num, by norm_num, by norm_num⟩, ⟨226601, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_477 : (1 < 477 → (∃ p : ℕ, p.Prime ∧ 477 * (477 - 1) < p ∧ p < 477 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 477 ^ 2 < p ∧ p < 477 * (477 + 1))) :=
  fun _ => ⟨⟨227053, by norm_num, by norm_num, by norm_num⟩, ⟨227531, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_478 : (1 < 478 → (∃ p : ℕ, p.Prime ∧ 478 * (478 - 1) < p ∧ p < 478 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 478 ^ 2 < p ∧ p < 478 * (478 + 1))) :=
  fun _ => ⟨⟨228013, by norm_num, by norm_num, by norm_num⟩, ⟨228509, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_479 : (1 < 479 → (∃ p : ℕ, p.Prime ∧ 479 * (479 - 1) < p ∧ p < 479 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 479 ^ 2 < p ∧ p < 479 * (479 + 1))) :=
  fun _ => ⟨⟨228983, by norm_num, by norm_num, by norm_num⟩, ⟨229459, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_480 : (1 < 480 → (∃ p : ℕ, p.Prime ∧ 480 * (480 - 1) < p ∧ p < 480 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 480 ^ 2 < p ∧ p < 480 * (480 + 1))) :=
  fun _ => ⟨⟨229937, by norm_num, by norm_num, by norm_num⟩, ⟨230431, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_481 : (1 < 481 → (∃ p : ℕ, p.Prime ∧ 481 * (481 - 1) < p ∧ p < 481 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 481 ^ 2 < p ∧ p < 481 * (481 + 1))) :=
  fun _ => ⟨⟨230891, by norm_num, by norm_num, by norm_num⟩, ⟨231367, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_482 : (1 < 482 → (∃ p : ℕ, p.Prime ∧ 482 * (482 - 1) < p ∧ p < 482 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 482 ^ 2 < p ∧ p < 482 * (482 + 1))) :=
  fun _ => ⟨⟨231859, by norm_num, by norm_num, by norm_num⟩, ⟨232333, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_483 : (1 < 483 → (∃ p : ℕ, p.Prime ∧ 483 * (483 - 1) < p ∧ p < 483 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 483 ^ 2 < p ∧ p < 483 * (483 + 1))) :=
  fun _ => ⟨⟨232811, by norm_num, by norm_num, by norm_num⟩, ⟨233293, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_484 : (1 < 484 → (∃ p : ℕ, p.Prime ∧ 484 * (484 - 1) < p ∧ p < 484 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 484 ^ 2 < p ∧ p < 484 * (484 + 1))) :=
  fun _ => ⟨⟨233777, by norm_num, by norm_num, by norm_num⟩, ⟨234259, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_485 : (1 < 485 → (∃ p : ℕ, p.Prime ∧ 485 * (485 - 1) < p ∧ p < 485 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 485 ^ 2 < p ∧ p < 485 * (485 + 1))) :=
  fun _ => ⟨⟨234743, by norm_num, by norm_num, by norm_num⟩, ⟨235231, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_486 : (1 < 486 → (∃ p : ℕ, p.Prime ∧ 486 * (486 - 1) < p ∧ p < 486 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 486 ^ 2 < p ∧ p < 486 * (486 + 1))) :=
  fun _ => ⟨⟨235723, by norm_num, by norm_num, by norm_num⟩, ⟨236207, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_487 : (1 < 487 → (∃ p : ℕ, p.Prime ∧ 487 * (487 - 1) < p ∧ p < 487 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 487 ^ 2 < p ∧ p < 487 * (487 + 1))) :=
  fun _ => ⟨⟨236699, by norm_num, by norm_num, by norm_num⟩, ⟨237173, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_488 : (1 < 488 → (∃ p : ℕ, p.Prime ∧ 488 * (488 - 1) < p ∧ p < 488 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 488 ^ 2 < p ∧ p < 488 * (488 + 1))) :=
  fun _ => ⟨⟨237673, by norm_num, by norm_num, by norm_num⟩, ⟨238151, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_489 : (1 < 489 → (∃ p : ℕ, p.Prime ∧ 489 * (489 - 1) < p ∧ p < 489 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 489 ^ 2 < p ∧ p < 489 * (489 + 1))) :=
  fun _ => ⟨⟨238639, by norm_num, by norm_num, by norm_num⟩, ⟨239137, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_490 : (1 < 490 → (∃ p : ℕ, p.Prime ∧ 490 * (490 - 1) < p ∧ p < 490 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 490 ^ 2 < p ∧ p < 490 * (490 + 1))) :=
  fun _ => ⟨⟨239611, by norm_num, by norm_num, by norm_num⟩, ⟨240101, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_491 : (1 < 491 → (∃ p : ℕ, p.Prime ∧ 491 * (491 - 1) < p ∧ p < 491 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 491 ^ 2 < p ∧ p < 491 * (491 + 1))) :=
  fun _ => ⟨⟨240599, by norm_num, by norm_num, by norm_num⟩, ⟨241093, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_492 : (1 < 492 → (∃ p : ℕ, p.Prime ∧ 492 * (492 - 1) < p ∧ p < 492 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 492 ^ 2 < p ∧ p < 492 * (492 + 1))) :=
  fun _ => ⟨⟨241589, by norm_num, by norm_num, by norm_num⟩, ⟨242069, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_493 : (1 < 493 → (∃ p : ℕ, p.Prime ∧ 493 * (493 - 1) < p ∧ p < 493 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 493 ^ 2 < p ∧ p < 493 * (493 + 1))) :=
  fun _ => ⟨⟨242591, by norm_num, by norm_num, by norm_num⟩, ⟨243073, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_494 : (1 < 494 → (∃ p : ℕ, p.Prime ∧ 494 * (494 - 1) < p ∧ p < 494 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 494 ^ 2 < p ∧ p < 494 * (494 + 1))) :=
  fun _ => ⟨⟨243553, by norm_num, by norm_num, by norm_num⟩, ⟨244043, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_495 : (1 < 495 → (∃ p : ℕ, p.Prime ∧ 495 * (495 - 1) < p ∧ p < 495 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 495 ^ 2 < p ∧ p < 495 * (495 + 1))) :=
  fun _ => ⟨⟨244547, by norm_num, by norm_num, by norm_num⟩, ⟨245029, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_496 : (1 < 496 → (∃ p : ℕ, p.Prime ∧ 496 * (496 - 1) < p ∧ p < 496 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 496 ^ 2 < p ∧ p < 496 * (496 + 1))) :=
  fun _ => ⟨⟨245521, by norm_num, by norm_num, by norm_num⟩, ⟨246017, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_497 : (1 < 497 → (∃ p : ℕ, p.Prime ∧ 497 * (497 - 1) < p ∧ p < 497 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 497 ^ 2 < p ∧ p < 497 * (497 + 1))) :=
  fun _ => ⟨⟨246523, by norm_num, by norm_num, by norm_num⟩, ⟨247031, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_498 : (1 < 498 → (∃ p : ℕ, p.Prime ∧ 498 * (498 - 1) < p ∧ p < 498 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 498 ^ 2 < p ∧ p < 498 * (498 + 1))) :=
  fun _ => ⟨⟨247519, by norm_num, by norm_num, by norm_num⟩, ⟨248021, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_499 : (1 < 499 → (∃ p : ℕ, p.Prime ∧ 499 * (499 - 1) < p ∧ p < 499 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 499 ^ 2 < p ∧ p < 499 * (499 + 1))) :=
  fun _ => ⟨⟨248509, by norm_num, by norm_num, by norm_num⟩, ⟨249017, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_500 : (1 < 500 → (∃ p : ℕ, p.Prime ∧ 500 * (500 - 1) < p ∧ p < 500 ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ 500 ^ 2 < p ∧ p < 500 * (500 + 1))) :=
  fun _ => ⟨⟨249503, by norm_num, by norm_num, by norm_num⟩, ⟨250007, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_block_351_370 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 370) :
    (1 < n → (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))) := by
  interval_cases n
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
private theorem exists_block_371_390 (n : ℕ) (hlo : 371 ≤ n) (hhi : n ≤ 390) :
    (1 < n → (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))) := by
  interval_cases n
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
private theorem exists_block_391_410 (n : ℕ) (hlo : 391 ≤ n) (hhi : n ≤ 410) :
    (1 < n → (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))) := by
  interval_cases n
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
private theorem exists_block_411_430 (n : ℕ) (hlo : 411 ≤ n) (hhi : n ≤ 430) :
    (1 < n → (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))) := by
  interval_cases n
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
private theorem exists_block_431_450 (n : ℕ) (hlo : 431 ≤ n) (hhi : n ≤ 450) :
    (1 < n → (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))) := by
  interval_cases n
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
private theorem exists_block_451_470 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 470) :
    (1 < n → (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))) := by
  interval_cases n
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
private theorem exists_block_471_490 (n : ℕ) (hlo : 471 ≤ n) (hhi : n ≤ 490) :
    (1 < n → (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))) := by
  interval_cases n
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
private theorem exists_block_491_500 (n : ℕ) (hlo : 491 ≤ n) (hhi : n ≤ 500) :
    (1 < n → (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))) := by
  interval_cases n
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

private theorem exists_of_range (n : ℕ) (hn : 350 < n) (hN : n ≤ 500) :
    (1 < n → (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))) := by
  rcases Nat.lt_or_ge n 371 with h371 | h371
  · exact exists_block_351_370 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h371)
  rcases Nat.lt_or_ge n 391 with h391 | h391
  · exact exists_block_371_390 n h371 (Nat.lt_succ_iff.mp h391)
  rcases Nat.lt_or_ge n 411 with h411 | h411
  · exact exists_block_391_410 n h391 (Nat.lt_succ_iff.mp h411)
  rcases Nat.lt_or_ge n 431 with h431 | h431
  · exact exists_block_411_430 n h411 (Nat.lt_succ_iff.mp h431)
  rcases Nat.lt_or_ge n 451 with h451 | h451
  · exact exists_block_431_450 n h431 (Nat.lt_succ_iff.mp h451)
  rcases Nat.lt_or_ge n 471 with h471 | h471
  · exact exists_block_451_470 n h451 (Nat.lt_succ_iff.mp h471)
  rcases Nat.lt_or_ge n 491 with h491 | h491
  · exact exists_block_471_490 n h471 (Nat.lt_succ_iff.mp h491)
  exact exists_block_491_500 n h491 hN

def H1 : Prop :=
  ∀ n : ℕ, 350 < n → n ≤ 500 → (1 < n → (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)))

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → (1 < n → (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)))

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a087811_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 500 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a087811_R1_H2_R1_H2_R1
