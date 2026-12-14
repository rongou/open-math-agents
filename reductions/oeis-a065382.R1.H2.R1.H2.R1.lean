import OMAReductions.R_oeis_a065382_R1_H2_R1
import Mathlib

/-
  Every n with 400 < n ≤ 550 has a prime p with n(n+1)/2 < p ≤ (n+1)(n+2)/2.
  The leftover is every n > 550.
-/

namespace OMA.R_oeis_a065382_R1_H2_R1_H2_R1

private theorem exists_401 : ∃ p : ℕ, Nat.Prime p ∧ 401 * (401 + 1) / 2 < p ∧ p ≤ (401 + 1) * (401 + 2) / 2 :=
  ⟨80603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 : ∃ p : ℕ, Nat.Prime p ∧ 402 * (402 + 1) / 2 < p ∧ p ≤ (402 + 1) * (402 + 2) / 2 :=
  ⟨81013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 : ∃ p : ℕ, Nat.Prime p ∧ 403 * (403 + 1) / 2 < p ∧ p ≤ (403 + 1) * (403 + 2) / 2 :=
  ⟨81409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 : ∃ p : ℕ, Nat.Prime p ∧ 404 * (404 + 1) / 2 < p ∧ p ≤ (404 + 1) * (404 + 2) / 2 :=
  ⟨81817, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 : ∃ p : ℕ, Nat.Prime p ∧ 405 * (405 + 1) / 2 < p ∧ p ≤ (405 + 1) * (405 + 2) / 2 :=
  ⟨82217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 : ∃ p : ℕ, Nat.Prime p ∧ 406 * (406 + 1) / 2 < p ∧ p ≤ (406 + 1) * (406 + 2) / 2 :=
  ⟨82633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 : ∃ p : ℕ, Nat.Prime p ∧ 407 * (407 + 1) / 2 < p ∧ p ≤ (407 + 1) * (407 + 2) / 2 :=
  ⟨83047, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 : ∃ p : ℕ, Nat.Prime p ∧ 408 * (408 + 1) / 2 < p ∧ p ≤ (408 + 1) * (408 + 2) / 2 :=
  ⟨83437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 : ∃ p : ℕ, Nat.Prime p ∧ 409 * (409 + 1) / 2 < p ∧ p ≤ (409 + 1) * (409 + 2) / 2 :=
  ⟨83857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 : ∃ p : ℕ, Nat.Prime p ∧ 410 * (410 + 1) / 2 < p ∧ p ≤ (410 + 1) * (410 + 2) / 2 :=
  ⟨84263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 : ∃ p : ℕ, Nat.Prime p ∧ 411 * (411 + 1) / 2 < p ∧ p ≤ (411 + 1) * (411 + 2) / 2 :=
  ⟨84673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 : ∃ p : ℕ, Nat.Prime p ∧ 412 * (412 + 1) / 2 < p ∧ p ≤ (412 + 1) * (412 + 2) / 2 :=
  ⟨85081, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 : ∃ p : ℕ, Nat.Prime p ∧ 413 * (413 + 1) / 2 < p ∧ p ≤ (413 + 1) * (413 + 2) / 2 :=
  ⟨85513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 : ∃ p : ℕ, Nat.Prime p ∧ 414 * (414 + 1) / 2 < p ∧ p ≤ (414 + 1) * (414 + 2) / 2 :=
  ⟨85909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 : ∃ p : ℕ, Nat.Prime p ∧ 415 * (415 + 1) / 2 < p ∧ p ≤ (415 + 1) * (415 + 2) / 2 :=
  ⟨86323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 : ∃ p : ℕ, Nat.Prime p ∧ 416 * (416 + 1) / 2 < p ∧ p ≤ (416 + 1) * (416 + 2) / 2 :=
  ⟨86743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 : ∃ p : ℕ, Nat.Prime p ∧ 417 * (417 + 1) / 2 < p ∧ p ≤ (417 + 1) * (417 + 2) / 2 :=
  ⟨87179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 : ∃ p : ℕ, Nat.Prime p ∧ 418 * (418 + 1) / 2 < p ∧ p ≤ (418 + 1) * (418 + 2) / 2 :=
  ⟨87583, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 : ∃ p : ℕ, Nat.Prime p ∧ 419 * (419 + 1) / 2 < p ∧ p ≤ (419 + 1) * (419 + 2) / 2 :=
  ⟨87991, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 : ∃ p : ℕ, Nat.Prime p ∧ 420 * (420 + 1) / 2 < p ∧ p ≤ (420 + 1) * (420 + 2) / 2 :=
  ⟨88411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 : ∃ p : ℕ, Nat.Prime p ∧ 421 * (421 + 1) / 2 < p ∧ p ≤ (421 + 1) * (421 + 2) / 2 :=
  ⟨88843, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 : ∃ p : ℕ, Nat.Prime p ∧ 422 * (422 + 1) / 2 < p ∧ p ≤ (422 + 1) * (422 + 2) / 2 :=
  ⟨89261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 : ∃ p : ℕ, Nat.Prime p ∧ 423 * (423 + 1) / 2 < p ∧ p ≤ (423 + 1) * (423 + 2) / 2 :=
  ⟨89681, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 : ∃ p : ℕ, Nat.Prime p ∧ 424 * (424 + 1) / 2 < p ∧ p ≤ (424 + 1) * (424 + 2) / 2 :=
  ⟨90107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 : ∃ p : ℕ, Nat.Prime p ∧ 425 * (425 + 1) / 2 < p ∧ p ≤ (425 + 1) * (425 + 2) / 2 :=
  ⟨90527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 : ∃ p : ℕ, Nat.Prime p ∧ 426 * (426 + 1) / 2 < p ∧ p ≤ (426 + 1) * (426 + 2) / 2 :=
  ⟨90971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 : ∃ p : ℕ, Nat.Prime p ∧ 427 * (427 + 1) / 2 < p ∧ p ≤ (427 + 1) * (427 + 2) / 2 :=
  ⟨91381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 : ∃ p : ℕ, Nat.Prime p ∧ 428 * (428 + 1) / 2 < p ∧ p ≤ (428 + 1) * (428 + 2) / 2 :=
  ⟨91807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 : ∃ p : ℕ, Nat.Prime p ∧ 429 * (429 + 1) / 2 < p ∧ p ≤ (429 + 1) * (429 + 2) / 2 :=
  ⟨92237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 : ∃ p : ℕ, Nat.Prime p ∧ 430 * (430 + 1) / 2 < p ∧ p ≤ (430 + 1) * (430 + 2) / 2 :=
  ⟨92669, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 : ∃ p : ℕ, Nat.Prime p ∧ 431 * (431 + 1) / 2 < p ∧ p ≤ (431 + 1) * (431 + 2) / 2 :=
  ⟨93097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 : ∃ p : ℕ, Nat.Prime p ∧ 432 * (432 + 1) / 2 < p ∧ p ≤ (432 + 1) * (432 + 2) / 2 :=
  ⟨93529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 : ∃ p : ℕ, Nat.Prime p ∧ 433 * (433 + 1) / 2 < p ∧ p ≤ (433 + 1) * (433 + 2) / 2 :=
  ⟨93967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 : ∃ p : ℕ, Nat.Prime p ∧ 434 * (434 + 1) / 2 < p ∧ p ≤ (434 + 1) * (434 + 2) / 2 :=
  ⟨94397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 : ∃ p : ℕ, Nat.Prime p ∧ 435 * (435 + 1) / 2 < p ∧ p ≤ (435 + 1) * (435 + 2) / 2 :=
  ⟨94837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 : ∃ p : ℕ, Nat.Prime p ∧ 436 * (436 + 1) / 2 < p ∧ p ≤ (436 + 1) * (436 + 2) / 2 :=
  ⟨95267, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 : ∃ p : ℕ, Nat.Prime p ∧ 437 * (437 + 1) / 2 < p ∧ p ≤ (437 + 1) * (437 + 2) / 2 :=
  ⟨95707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 : ∃ p : ℕ, Nat.Prime p ∧ 438 * (438 + 1) / 2 < p ∧ p ≤ (438 + 1) * (438 + 2) / 2 :=
  ⟨96149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 : ∃ p : ℕ, Nat.Prime p ∧ 439 * (439 + 1) / 2 < p ∧ p ≤ (439 + 1) * (439 + 2) / 2 :=
  ⟨96581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 : ∃ p : ℕ, Nat.Prime p ∧ 440 * (440 + 1) / 2 < p ∧ p ≤ (440 + 1) * (440 + 2) / 2 :=
  ⟨97021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 : ∃ p : ℕ, Nat.Prime p ∧ 441 * (441 + 1) / 2 < p ∧ p ≤ (441 + 1) * (441 + 2) / 2 :=
  ⟨97463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 : ∃ p : ℕ, Nat.Prime p ∧ 442 * (442 + 1) / 2 < p ∧ p ≤ (442 + 1) * (442 + 2) / 2 :=
  ⟨97919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 : ∃ p : ℕ, Nat.Prime p ∧ 443 * (443 + 1) / 2 < p ∧ p ≤ (443 + 1) * (443 + 2) / 2 :=
  ⟨98347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 : ∃ p : ℕ, Nat.Prime p ∧ 444 * (444 + 1) / 2 < p ∧ p ≤ (444 + 1) * (444 + 2) / 2 :=
  ⟨98801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 : ∃ p : ℕ, Nat.Prime p ∧ 445 * (445 + 1) / 2 < p ∧ p ≤ (445 + 1) * (445 + 2) / 2 :=
  ⟨99241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 : ∃ p : ℕ, Nat.Prime p ∧ 446 * (446 + 1) / 2 < p ∧ p ≤ (446 + 1) * (446 + 2) / 2 :=
  ⟨99689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 : ∃ p : ℕ, Nat.Prime p ∧ 447 * (447 + 1) / 2 < p ∧ p ≤ (447 + 1) * (447 + 2) / 2 :=
  ⟨100129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 : ∃ p : ℕ, Nat.Prime p ∧ 448 * (448 + 1) / 2 < p ∧ p ≤ (448 + 1) * (448 + 2) / 2 :=
  ⟨100591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 : ∃ p : ℕ, Nat.Prime p ∧ 449 * (449 + 1) / 2 < p ∧ p ≤ (449 + 1) * (449 + 2) / 2 :=
  ⟨101027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 : ∃ p : ℕ, Nat.Prime p ∧ 450 * (450 + 1) / 2 < p ∧ p ≤ (450 + 1) * (450 + 2) / 2 :=
  ⟨101477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 : ∃ p : ℕ, Nat.Prime p ∧ 451 * (451 + 1) / 2 < p ∧ p ≤ (451 + 1) * (451 + 2) / 2 :=
  ⟨101929, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 : ∃ p : ℕ, Nat.Prime p ∧ 452 * (452 + 1) / 2 < p ∧ p ≤ (452 + 1) * (452 + 2) / 2 :=
  ⟨102397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 : ∃ p : ℕ, Nat.Prime p ∧ 453 * (453 + 1) / 2 < p ∧ p ≤ (453 + 1) * (453 + 2) / 2 :=
  ⟨102841, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 : ∃ p : ℕ, Nat.Prime p ∧ 454 * (454 + 1) / 2 < p ∧ p ≤ (454 + 1) * (454 + 2) / 2 :=
  ⟨103289, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 : ∃ p : ℕ, Nat.Prime p ∧ 455 * (455 + 1) / 2 < p ∧ p ≤ (455 + 1) * (455 + 2) / 2 :=
  ⟨103769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 : ∃ p : ℕ, Nat.Prime p ∧ 456 * (456 + 1) / 2 < p ∧ p ≤ (456 + 1) * (456 + 2) / 2 :=
  ⟨104207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 : ∃ p : ℕ, Nat.Prime p ∧ 457 * (457 + 1) / 2 < p ∧ p ≤ (457 + 1) * (457 + 2) / 2 :=
  ⟨104659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 : ∃ p : ℕ, Nat.Prime p ∧ 458 * (458 + 1) / 2 < p ∧ p ≤ (458 + 1) * (458 + 2) / 2 :=
  ⟨105137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 : ∃ p : ℕ, Nat.Prime p ∧ 459 * (459 + 1) / 2 < p ∧ p ≤ (459 + 1) * (459 + 2) / 2 :=
  ⟨105601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 : ∃ p : ℕ, Nat.Prime p ∧ 460 * (460 + 1) / 2 < p ∧ p ≤ (460 + 1) * (460 + 2) / 2 :=
  ⟨106031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 : ∃ p : ℕ, Nat.Prime p ∧ 461 * (461 + 1) / 2 < p ∧ p ≤ (461 + 1) * (461 + 2) / 2 :=
  ⟨106501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 : ∃ p : ℕ, Nat.Prime p ∧ 462 * (462 + 1) / 2 < p ∧ p ≤ (462 + 1) * (462 + 2) / 2 :=
  ⟨106957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 : ∃ p : ℕ, Nat.Prime p ∧ 463 * (463 + 1) / 2 < p ∧ p ≤ (463 + 1) * (463 + 2) / 2 :=
  ⟨107441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 : ∃ p : ℕ, Nat.Prime p ∧ 464 * (464 + 1) / 2 < p ∧ p ≤ (464 + 1) * (464 + 2) / 2 :=
  ⟨107881, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 : ∃ p : ℕ, Nat.Prime p ∧ 465 * (465 + 1) / 2 < p ∧ p ≤ (465 + 1) * (465 + 2) / 2 :=
  ⟨108347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 : ∃ p : ℕ, Nat.Prime p ∧ 466 * (466 + 1) / 2 < p ∧ p ≤ (466 + 1) * (466 + 2) / 2 :=
  ⟨108821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 : ∃ p : ℕ, Nat.Prime p ∧ 467 * (467 + 1) / 2 < p ∧ p ≤ (467 + 1) * (467 + 2) / 2 :=
  ⟨109279, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 : ∃ p : ℕ, Nat.Prime p ∧ 468 * (468 + 1) / 2 < p ∧ p ≤ (468 + 1) * (468 + 2) / 2 :=
  ⟨109751, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 : ∃ p : ℕ, Nat.Prime p ∧ 469 * (469 + 1) / 2 < p ∧ p ≤ (469 + 1) * (469 + 2) / 2 :=
  ⟨110221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 : ∃ p : ℕ, Nat.Prime p ∧ 470 * (470 + 1) / 2 < p ∧ p ≤ (470 + 1) * (470 + 2) / 2 :=
  ⟨110711, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 : ∃ p : ℕ, Nat.Prime p ∧ 471 * (471 + 1) / 2 < p ∧ p ≤ (471 + 1) * (471 + 2) / 2 :=
  ⟨111187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 : ∃ p : ℕ, Nat.Prime p ∧ 472 * (472 + 1) / 2 < p ∧ p ≤ (472 + 1) * (472 + 2) / 2 :=
  ⟨111637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 : ∃ p : ℕ, Nat.Prime p ∧ 473 * (473 + 1) / 2 < p ∧ p ≤ (473 + 1) * (473 + 2) / 2 :=
  ⟨112103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 : ∃ p : ℕ, Nat.Prime p ∧ 474 * (474 + 1) / 2 < p ∧ p ≤ (474 + 1) * (474 + 2) / 2 :=
  ⟨112577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 : ∃ p : ℕ, Nat.Prime p ∧ 475 * (475 + 1) / 2 < p ∧ p ≤ (475 + 1) * (475 + 2) / 2 :=
  ⟨113051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 : ∃ p : ℕ, Nat.Prime p ∧ 476 * (476 + 1) / 2 < p ∧ p ≤ (476 + 1) * (476 + 2) / 2 :=
  ⟨113537, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 : ∃ p : ℕ, Nat.Prime p ∧ 477 * (477 + 1) / 2 < p ∧ p ≤ (477 + 1) * (477 + 2) / 2 :=
  ⟨114013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 : ∃ p : ℕ, Nat.Prime p ∧ 478 * (478 + 1) / 2 < p ∧ p ≤ (478 + 1) * (478 + 2) / 2 :=
  ⟨114487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 : ∃ p : ℕ, Nat.Prime p ∧ 479 * (479 + 1) / 2 < p ∧ p ≤ (479 + 1) * (479 + 2) / 2 :=
  ⟨114967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 : ∃ p : ℕ, Nat.Prime p ∧ 480 * (480 + 1) / 2 < p ∧ p ≤ (480 + 1) * (480 + 2) / 2 :=
  ⟨115459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 : ∃ p : ℕ, Nat.Prime p ∧ 481 * (481 + 1) / 2 < p ∧ p ≤ (481 + 1) * (481 + 2) / 2 :=
  ⟨115931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 : ∃ p : ℕ, Nat.Prime p ∧ 482 * (482 + 1) / 2 < p ∧ p ≤ (482 + 1) * (482 + 2) / 2 :=
  ⟨116411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 : ∃ p : ℕ, Nat.Prime p ∧ 483 * (483 + 1) / 2 < p ∧ p ≤ (483 + 1) * (483 + 2) / 2 :=
  ⟨116903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 : ∃ p : ℕ, Nat.Prime p ∧ 484 * (484 + 1) / 2 < p ∧ p ≤ (484 + 1) * (484 + 2) / 2 :=
  ⟨117371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 : ∃ p : ℕ, Nat.Prime p ∧ 485 * (485 + 1) / 2 < p ∧ p ≤ (485 + 1) * (485 + 2) / 2 :=
  ⟨117877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 : ∃ p : ℕ, Nat.Prime p ∧ 486 * (486 + 1) / 2 < p ∧ p ≤ (486 + 1) * (486 + 2) / 2 :=
  ⟨118343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 : ∃ p : ℕ, Nat.Prime p ∧ 487 * (487 + 1) / 2 < p ∧ p ≤ (487 + 1) * (487 + 2) / 2 :=
  ⟨118831, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 : ∃ p : ℕ, Nat.Prime p ∧ 488 * (488 + 1) / 2 < p ∧ p ≤ (488 + 1) * (488 + 2) / 2 :=
  ⟨119321, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 : ∃ p : ℕ, Nat.Prime p ∧ 489 * (489 + 1) / 2 < p ∧ p ≤ (489 + 1) * (489 + 2) / 2 :=
  ⟨119809, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 : ∃ p : ℕ, Nat.Prime p ∧ 490 * (490 + 1) / 2 < p ∧ p ≤ (490 + 1) * (490 + 2) / 2 :=
  ⟨120299, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 : ∃ p : ℕ, Nat.Prime p ∧ 491 * (491 + 1) / 2 < p ∧ p ≤ (491 + 1) * (491 + 2) / 2 :=
  ⟨120811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 : ∃ p : ℕ, Nat.Prime p ∧ 492 * (492 + 1) / 2 < p ∧ p ≤ (492 + 1) * (492 + 2) / 2 :=
  ⟨121283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 : ∃ p : ℕ, Nat.Prime p ∧ 493 * (493 + 1) / 2 < p ∧ p ≤ (493 + 1) * (493 + 2) / 2 :=
  ⟨121787, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 : ∃ p : ℕ, Nat.Prime p ∧ 494 * (494 + 1) / 2 < p ∧ p ≤ (494 + 1) * (494 + 2) / 2 :=
  ⟨122267, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 : ∃ p : ℕ, Nat.Prime p ∧ 495 * (495 + 1) / 2 < p ∧ p ≤ (495 + 1) * (495 + 2) / 2 :=
  ⟨122761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 : ∃ p : ℕ, Nat.Prime p ∧ 496 * (496 + 1) / 2 < p ∧ p ≤ (496 + 1) * (496 + 2) / 2 :=
  ⟨123259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 : ∃ p : ℕ, Nat.Prime p ∧ 497 * (497 + 1) / 2 < p ∧ p ≤ (497 + 1) * (497 + 2) / 2 :=
  ⟨123757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 : ∃ p : ℕ, Nat.Prime p ∧ 498 * (498 + 1) / 2 < p ∧ p ≤ (498 + 1) * (498 + 2) / 2 :=
  ⟨124277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 : ∃ p : ℕ, Nat.Prime p ∧ 499 * (499 + 1) / 2 < p ∧ p ≤ (499 + 1) * (499 + 2) / 2 :=
  ⟨124753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 : ∃ p : ℕ, Nat.Prime p ∧ 500 * (500 + 1) / 2 < p ∧ p ≤ (500 + 1) * (500 + 2) / 2 :=
  ⟨125261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 : ∃ p : ℕ, Nat.Prime p ∧ 501 * (501 + 1) / 2 < p ∧ p ≤ (501 + 1) * (501 + 2) / 2 :=
  ⟨125753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ p : ℕ, Nat.Prime p ∧ 502 * (502 + 1) / 2 < p ∧ p ≤ (502 + 1) * (502 + 2) / 2 :=
  ⟨126257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ p : ℕ, Nat.Prime p ∧ 503 * (503 + 1) / 2 < p ∧ p ≤ (503 + 1) * (503 + 2) / 2 :=
  ⟨126757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ p : ℕ, Nat.Prime p ∧ 504 * (504 + 1) / 2 < p ∧ p ≤ (504 + 1) * (504 + 2) / 2 :=
  ⟨127261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ p : ℕ, Nat.Prime p ∧ 505 * (505 + 1) / 2 < p ∧ p ≤ (505 + 1) * (505 + 2) / 2 :=
  ⟨127781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ p : ℕ, Nat.Prime p ∧ 506 * (506 + 1) / 2 < p ∧ p ≤ (506 + 1) * (506 + 2) / 2 :=
  ⟨128273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ p : ℕ, Nat.Prime p ∧ 507 * (507 + 1) / 2 < p ∧ p ≤ (507 + 1) * (507 + 2) / 2 :=
  ⟨128813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 : ∃ p : ℕ, Nat.Prime p ∧ 508 * (508 + 1) / 2 < p ∧ p ≤ (508 + 1) * (508 + 2) / 2 :=
  ⟨129287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 : ∃ p : ℕ, Nat.Prime p ∧ 509 * (509 + 1) / 2 < p ∧ p ≤ (509 + 1) * (509 + 2) / 2 :=
  ⟨129803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 : ∃ p : ℕ, Nat.Prime p ∧ 510 * (510 + 1) / 2 < p ∧ p ≤ (510 + 1) * (510 + 2) / 2 :=
  ⟨130307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 : ∃ p : ℕ, Nat.Prime p ∧ 511 * (511 + 1) / 2 < p ∧ p ≤ (511 + 1) * (511 + 2) / 2 :=
  ⟨130817, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 : ∃ p : ℕ, Nat.Prime p ∧ 512 * (512 + 1) / 2 < p ∧ p ≤ (512 + 1) * (512 + 2) / 2 :=
  ⟨131357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 : ∃ p : ℕ, Nat.Prime p ∧ 513 * (513 + 1) / 2 < p ∧ p ≤ (513 + 1) * (513 + 2) / 2 :=
  ⟨131849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 : ∃ p : ℕ, Nat.Prime p ∧ 514 * (514 + 1) / 2 < p ∧ p ≤ (514 + 1) * (514 + 2) / 2 :=
  ⟨132361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 : ∃ p : ℕ, Nat.Prime p ∧ 515 * (515 + 1) / 2 < p ∧ p ≤ (515 + 1) * (515 + 2) / 2 :=
  ⟨132887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 : ∃ p : ℕ, Nat.Prime p ∧ 516 * (516 + 1) / 2 < p ∧ p ≤ (516 + 1) * (516 + 2) / 2 :=
  ⟨133387, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 : ∃ p : ℕ, Nat.Prime p ∧ 517 * (517 + 1) / 2 < p ∧ p ≤ (517 + 1) * (517 + 2) / 2 :=
  ⟨133919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 : ∃ p : ℕ, Nat.Prime p ∧ 518 * (518 + 1) / 2 < p ∧ p ≤ (518 + 1) * (518 + 2) / 2 :=
  ⟨134437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 : ∃ p : ℕ, Nat.Prime p ∧ 519 * (519 + 1) / 2 < p ∧ p ≤ (519 + 1) * (519 + 2) / 2 :=
  ⟨134947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 : ∃ p : ℕ, Nat.Prime p ∧ 520 * (520 + 1) / 2 < p ∧ p ≤ (520 + 1) * (520 + 2) / 2 :=
  ⟨135461, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 : ∃ p : ℕ, Nat.Prime p ∧ 521 * (521 + 1) / 2 < p ∧ p ≤ (521 + 1) * (521 + 2) / 2 :=
  ⟨136013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 : ∃ p : ℕ, Nat.Prime p ∧ 522 * (522 + 1) / 2 < p ∧ p ≤ (522 + 1) * (522 + 2) / 2 :=
  ⟨136511, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 : ∃ p : ℕ, Nat.Prime p ∧ 523 * (523 + 1) / 2 < p ∧ p ≤ (523 + 1) * (523 + 2) / 2 :=
  ⟨137029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 : ∃ p : ℕ, Nat.Prime p ∧ 524 * (524 + 1) / 2 < p ∧ p ≤ (524 + 1) * (524 + 2) / 2 :=
  ⟨137567, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 : ∃ p : ℕ, Nat.Prime p ∧ 525 * (525 + 1) / 2 < p ∧ p ≤ (525 + 1) * (525 + 2) / 2 :=
  ⟨138077, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 : ∃ p : ℕ, Nat.Prime p ∧ 526 * (526 + 1) / 2 < p ∧ p ≤ (526 + 1) * (526 + 2) / 2 :=
  ⟨138617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 : ∃ p : ℕ, Nat.Prime p ∧ 527 * (527 + 1) / 2 < p ∧ p ≤ (527 + 1) * (527 + 2) / 2 :=
  ⟨139133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 : ∃ p : ℕ, Nat.Prime p ∧ 528 * (528 + 1) / 2 < p ∧ p ≤ (528 + 1) * (528 + 2) / 2 :=
  ⟨139661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 : ∃ p : ℕ, Nat.Prime p ∧ 529 * (529 + 1) / 2 < p ∧ p ≤ (529 + 1) * (529 + 2) / 2 :=
  ⟨140191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 : ∃ p : ℕ, Nat.Prime p ∧ 530 * (530 + 1) / 2 < p ∧ p ≤ (530 + 1) * (530 + 2) / 2 :=
  ⟨140717, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 : ∃ p : ℕ, Nat.Prime p ∧ 531 * (531 + 1) / 2 < p ∧ p ≤ (531 + 1) * (531 + 2) / 2 :=
  ⟨141257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 : ∃ p : ℕ, Nat.Prime p ∧ 532 * (532 + 1) / 2 < p ∧ p ≤ (532 + 1) * (532 + 2) / 2 :=
  ⟨141793, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 : ∃ p : ℕ, Nat.Prime p ∧ 533 * (533 + 1) / 2 < p ∧ p ≤ (533 + 1) * (533 + 2) / 2 :=
  ⟨142319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 : ∃ p : ℕ, Nat.Prime p ∧ 534 * (534 + 1) / 2 < p ∧ p ≤ (534 + 1) * (534 + 2) / 2 :=
  ⟨142867, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 : ∃ p : ℕ, Nat.Prime p ∧ 535 * (535 + 1) / 2 < p ∧ p ≤ (535 + 1) * (535 + 2) / 2 :=
  ⟨143387, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 : ∃ p : ℕ, Nat.Prime p ∧ 536 * (536 + 1) / 2 < p ∧ p ≤ (536 + 1) * (536 + 2) / 2 :=
  ⟨143947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 : ∃ p : ℕ, Nat.Prime p ∧ 537 * (537 + 1) / 2 < p ∧ p ≤ (537 + 1) * (537 + 2) / 2 :=
  ⟨144461, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 : ∃ p : ℕ, Nat.Prime p ∧ 538 * (538 + 1) / 2 < p ∧ p ≤ (538 + 1) * (538 + 2) / 2 :=
  ⟨145007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 : ∃ p : ℕ, Nat.Prime p ∧ 539 * (539 + 1) / 2 < p ∧ p ≤ (539 + 1) * (539 + 2) / 2 :=
  ⟨145531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 : ∃ p : ℕ, Nat.Prime p ∧ 540 * (540 + 1) / 2 < p ∧ p ≤ (540 + 1) * (540 + 2) / 2 :=
  ⟨146077, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 : ∃ p : ℕ, Nat.Prime p ∧ 541 * (541 + 1) / 2 < p ∧ p ≤ (541 + 1) * (541 + 2) / 2 :=
  ⟨146617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 : ∃ p : ℕ, Nat.Prime p ∧ 542 * (542 + 1) / 2 < p ∧ p ≤ (542 + 1) * (542 + 2) / 2 :=
  ⟨147163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 : ∃ p : ℕ, Nat.Prime p ∧ 543 * (543 + 1) / 2 < p ∧ p ≤ (543 + 1) * (543 + 2) / 2 :=
  ⟨147703, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 : ∃ p : ℕ, Nat.Prime p ∧ 544 * (544 + 1) / 2 < p ∧ p ≤ (544 + 1) * (544 + 2) / 2 :=
  ⟨148243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 : ∃ p : ℕ, Nat.Prime p ∧ 545 * (545 + 1) / 2 < p ∧ p ≤ (545 + 1) * (545 + 2) / 2 :=
  ⟨148793, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 : ∃ p : ℕ, Nat.Prime p ∧ 546 * (546 + 1) / 2 < p ∧ p ≤ (546 + 1) * (546 + 2) / 2 :=
  ⟨149333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 : ∃ p : ℕ, Nat.Prime p ∧ 547 * (547 + 1) / 2 < p ∧ p ≤ (547 + 1) * (547 + 2) / 2 :=
  ⟨149893, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 : ∃ p : ℕ, Nat.Prime p ∧ 548 * (548 + 1) / 2 < p ∧ p ≤ (548 + 1) * (548 + 2) / 2 :=
  ⟨150427, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 : ∃ p : ℕ, Nat.Prime p ∧ 549 * (549 + 1) / 2 < p ∧ p ≤ (549 + 1) * (549 + 2) / 2 :=
  ⟨150979, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 : ∃ p : ℕ, Nat.Prime p ∧ 550 * (550 + 1) / 2 < p ∧ p ≤ (550 + 1) * (550 + 2) / 2 :=
  ⟨151531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) :
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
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
  ∀ n : ℕ, 400 < n → n ≤ 550 → ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2

def H2 : Prop :=
  ∀ n : ℕ, 550 < n → ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a065382_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 550 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a065382_R1_H2_R1_H2_R1
