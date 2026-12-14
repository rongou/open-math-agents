import OMAReductions.R_oeis_a240232_R1_H2_R1
import Mathlib

/-
  Every prime p ≡ 3 mod 4 with 300 < p ≤ 450 has a > 0 with p + a and p + a^2 prime.
  The leftover is every such p > 450.
-/

namespace OMA.R_oeis_a240232_R1_H2_R1_H2_R1

private theorem exists_301 (hp : Nat.Prime 301) (hm : 301 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (301 + a) ∧ Nat.Prime (301 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_302 (hp : Nat.Prime 302) (hm : 302 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (302 + a) ∧ Nat.Prime (302 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_303 (hp : Nat.Prime 303) (hm : 303 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (303 + a) ∧ Nat.Prime (303 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_304 (hp : Nat.Prime 304) (hm : 304 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (304 + a) ∧ Nat.Prime (304 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_305 (hp : Nat.Prime 305) (hm : 305 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (305 + a) ∧ Nat.Prime (305 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_306 (hp : Nat.Prime 306) (hm : 306 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (306 + a) ∧ Nat.Prime (306 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_307 (hp : Nat.Prime 307) (hm : 307 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (307 + a) ∧ Nat.Prime (307 + a ^ 2) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 (hp : Nat.Prime 308) (hm : 308 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (308 + a) ∧ Nat.Prime (308 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_309 (hp : Nat.Prime 309) (hm : 309 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (309 + a) ∧ Nat.Prime (309 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_310 (hp : Nat.Prime 310) (hm : 310 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (310 + a) ∧ Nat.Prime (310 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_311 (hp : Nat.Prime 311) (hm : 311 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (311 + a) ∧ Nat.Prime (311 + a ^ 2) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 (hp : Nat.Prime 312) (hm : 312 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (312 + a) ∧ Nat.Prime (312 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_313 (hp : Nat.Prime 313) (hm : 313 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (313 + a) ∧ Nat.Prime (313 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_314 (hp : Nat.Prime 314) (hm : 314 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (314 + a) ∧ Nat.Prime (314 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_315 (hp : Nat.Prime 315) (hm : 315 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (315 + a) ∧ Nat.Prime (315 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_316 (hp : Nat.Prime 316) (hm : 316 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (316 + a) ∧ Nat.Prime (316 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_317 (hp : Nat.Prime 317) (hm : 317 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (317 + a) ∧ Nat.Prime (317 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_318 (hp : Nat.Prime 318) (hm : 318 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (318 + a) ∧ Nat.Prime (318 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_319 (hp : Nat.Prime 319) (hm : 319 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (319 + a) ∧ Nat.Prime (319 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_320 (hp : Nat.Prime 320) (hm : 320 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (320 + a) ∧ Nat.Prime (320 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_321 (hp : Nat.Prime 321) (hm : 321 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (321 + a) ∧ Nat.Prime (321 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_322 (hp : Nat.Prime 322) (hm : 322 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (322 + a) ∧ Nat.Prime (322 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_323 (hp : Nat.Prime 323) (hm : 323 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (323 + a) ∧ Nat.Prime (323 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_324 (hp : Nat.Prime 324) (hm : 324 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (324 + a) ∧ Nat.Prime (324 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_325 (hp : Nat.Prime 325) (hm : 325 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (325 + a) ∧ Nat.Prime (325 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_326 (hp : Nat.Prime 326) (hm : 326 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (326 + a) ∧ Nat.Prime (326 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_327 (hp : Nat.Prime 327) (hm : 327 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (327 + a) ∧ Nat.Prime (327 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_328 (hp : Nat.Prime 328) (hm : 328 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (328 + a) ∧ Nat.Prime (328 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_329 (hp : Nat.Prime 329) (hm : 329 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (329 + a) ∧ Nat.Prime (329 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_330 (hp : Nat.Prime 330) (hm : 330 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (330 + a) ∧ Nat.Prime (330 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_331 (hp : Nat.Prime 331) (hm : 331 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (331 + a) ∧ Nat.Prime (331 + a ^ 2) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 (hp : Nat.Prime 332) (hm : 332 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (332 + a) ∧ Nat.Prime (332 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_333 (hp : Nat.Prime 333) (hm : 333 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (333 + a) ∧ Nat.Prime (333 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_334 (hp : Nat.Prime 334) (hm : 334 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (334 + a) ∧ Nat.Prime (334 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_335 (hp : Nat.Prime 335) (hm : 335 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (335 + a) ∧ Nat.Prime (335 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_336 (hp : Nat.Prime 336) (hm : 336 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (336 + a) ∧ Nat.Prime (336 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_337 (hp : Nat.Prime 337) (hm : 337 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (337 + a) ∧ Nat.Prime (337 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_338 (hp : Nat.Prime 338) (hm : 338 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (338 + a) ∧ Nat.Prime (338 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_339 (hp : Nat.Prime 339) (hm : 339 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (339 + a) ∧ Nat.Prime (339 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_340 (hp : Nat.Prime 340) (hm : 340 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (340 + a) ∧ Nat.Prime (340 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_341 (hp : Nat.Prime 341) (hm : 341 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (341 + a) ∧ Nat.Prime (341 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_342 (hp : Nat.Prime 342) (hm : 342 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (342 + a) ∧ Nat.Prime (342 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_343 (hp : Nat.Prime 343) (hm : 343 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (343 + a) ∧ Nat.Prime (343 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_344 (hp : Nat.Prime 344) (hm : 344 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (344 + a) ∧ Nat.Prime (344 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_345 (hp : Nat.Prime 345) (hm : 345 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (345 + a) ∧ Nat.Prime (345 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_346 (hp : Nat.Prime 346) (hm : 346 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (346 + a) ∧ Nat.Prime (346 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_347 (hp : Nat.Prime 347) (hm : 347 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (347 + a) ∧ Nat.Prime (347 + a ^ 2) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (hp : Nat.Prime 348) (hm : 348 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (348 + a) ∧ Nat.Prime (348 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_349 (hp : Nat.Prime 349) (hm : 349 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (349 + a) ∧ Nat.Prime (349 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_350 (hp : Nat.Prime 350) (hm : 350 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (350 + a) ∧ Nat.Prime (350 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_351 (hp : Nat.Prime 351) (hm : 351 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (351 + a) ∧ Nat.Prime (351 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_352 (hp : Nat.Prime 352) (hm : 352 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (352 + a) ∧ Nat.Prime (352 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_353 (hp : Nat.Prime 353) (hm : 353 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (353 + a) ∧ Nat.Prime (353 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_354 (hp : Nat.Prime 354) (hm : 354 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (354 + a) ∧ Nat.Prime (354 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_355 (hp : Nat.Prime 355) (hm : 355 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (355 + a) ∧ Nat.Prime (355 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_356 (hp : Nat.Prime 356) (hm : 356 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (356 + a) ∧ Nat.Prime (356 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_357 (hp : Nat.Prime 357) (hm : 357 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (357 + a) ∧ Nat.Prime (357 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_358 (hp : Nat.Prime 358) (hm : 358 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (358 + a) ∧ Nat.Prime (358 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_359 (hp : Nat.Prime 359) (hm : 359 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (359 + a) ∧ Nat.Prime (359 + a ^ 2) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (hp : Nat.Prime 360) (hm : 360 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (360 + a) ∧ Nat.Prime (360 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_361 (hp : Nat.Prime 361) (hm : 361 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (361 + a) ∧ Nat.Prime (361 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_362 (hp : Nat.Prime 362) (hm : 362 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (362 + a) ∧ Nat.Prime (362 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_363 (hp : Nat.Prime 363) (hm : 363 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (363 + a) ∧ Nat.Prime (363 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_364 (hp : Nat.Prime 364) (hm : 364 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (364 + a) ∧ Nat.Prime (364 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_365 (hp : Nat.Prime 365) (hm : 365 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (365 + a) ∧ Nat.Prime (365 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_366 (hp : Nat.Prime 366) (hm : 366 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (366 + a) ∧ Nat.Prime (366 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_367 (hp : Nat.Prime 367) (hm : 367 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (367 + a) ∧ Nat.Prime (367 + a ^ 2) :=
  ⟨34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (hp : Nat.Prime 368) (hm : 368 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (368 + a) ∧ Nat.Prime (368 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_369 (hp : Nat.Prime 369) (hm : 369 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (369 + a) ∧ Nat.Prime (369 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_370 (hp : Nat.Prime 370) (hm : 370 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (370 + a) ∧ Nat.Prime (370 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_371 (hp : Nat.Prime 371) (hm : 371 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (371 + a) ∧ Nat.Prime (371 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_372 (hp : Nat.Prime 372) (hm : 372 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (372 + a) ∧ Nat.Prime (372 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_373 (hp : Nat.Prime 373) (hm : 373 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (373 + a) ∧ Nat.Prime (373 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_374 (hp : Nat.Prime 374) (hm : 374 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (374 + a) ∧ Nat.Prime (374 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_375 (hp : Nat.Prime 375) (hm : 375 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (375 + a) ∧ Nat.Prime (375 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_376 (hp : Nat.Prime 376) (hm : 376 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (376 + a) ∧ Nat.Prime (376 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_377 (hp : Nat.Prime 377) (hm : 377 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (377 + a) ∧ Nat.Prime (377 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_378 (hp : Nat.Prime 378) (hm : 378 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (378 + a) ∧ Nat.Prime (378 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_379 (hp : Nat.Prime 379) (hm : 379 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (379 + a) ∧ Nat.Prime (379 + a ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (hp : Nat.Prime 380) (hm : 380 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (380 + a) ∧ Nat.Prime (380 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_381 (hp : Nat.Prime 381) (hm : 381 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (381 + a) ∧ Nat.Prime (381 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_382 (hp : Nat.Prime 382) (hm : 382 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (382 + a) ∧ Nat.Prime (382 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_383 (hp : Nat.Prime 383) (hm : 383 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (383 + a) ∧ Nat.Prime (383 + a ^ 2) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (hp : Nat.Prime 384) (hm : 384 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (384 + a) ∧ Nat.Prime (384 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_385 (hp : Nat.Prime 385) (hm : 385 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (385 + a) ∧ Nat.Prime (385 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_386 (hp : Nat.Prime 386) (hm : 386 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (386 + a) ∧ Nat.Prime (386 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_387 (hp : Nat.Prime 387) (hm : 387 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (387 + a) ∧ Nat.Prime (387 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_388 (hp : Nat.Prime 388) (hm : 388 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (388 + a) ∧ Nat.Prime (388 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_389 (hp : Nat.Prime 389) (hm : 389 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (389 + a) ∧ Nat.Prime (389 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_390 (hp : Nat.Prime 390) (hm : 390 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (390 + a) ∧ Nat.Prime (390 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_391 (hp : Nat.Prime 391) (hm : 391 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (391 + a) ∧ Nat.Prime (391 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_392 (hp : Nat.Prime 392) (hm : 392 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (392 + a) ∧ Nat.Prime (392 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_393 (hp : Nat.Prime 393) (hm : 393 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (393 + a) ∧ Nat.Prime (393 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_394 (hp : Nat.Prime 394) (hm : 394 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (394 + a) ∧ Nat.Prime (394 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_395 (hp : Nat.Prime 395) (hm : 395 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (395 + a) ∧ Nat.Prime (395 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_396 (hp : Nat.Prime 396) (hm : 396 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (396 + a) ∧ Nat.Prime (396 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_397 (hp : Nat.Prime 397) (hm : 397 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (397 + a) ∧ Nat.Prime (397 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_398 (hp : Nat.Prime 398) (hm : 398 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (398 + a) ∧ Nat.Prime (398 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_399 (hp : Nat.Prime 399) (hm : 399 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (399 + a) ∧ Nat.Prime (399 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_400 (hp : Nat.Prime 400) (hm : 400 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (400 + a) ∧ Nat.Prime (400 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_401 (hp : Nat.Prime 401) (hm : 401 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (401 + a) ∧ Nat.Prime (401 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_402 (hp : Nat.Prime 402) (hm : 402 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (402 + a) ∧ Nat.Prime (402 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_403 (hp : Nat.Prime 403) (hm : 403 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (403 + a) ∧ Nat.Prime (403 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_404 (hp : Nat.Prime 404) (hm : 404 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (404 + a) ∧ Nat.Prime (404 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : Nat.Prime 405) (hm : 405 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (405 + a) ∧ Nat.Prime (405 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_406 (hp : Nat.Prime 406) (hm : 406 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (406 + a) ∧ Nat.Prime (406 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_407 (hp : Nat.Prime 407) (hm : 407 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (407 + a) ∧ Nat.Prime (407 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_408 (hp : Nat.Prime 408) (hm : 408 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (408 + a) ∧ Nat.Prime (408 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_409 (hp : Nat.Prime 409) (hm : 409 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (409 + a) ∧ Nat.Prime (409 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_410 (hp : Nat.Prime 410) (hm : 410 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (410 + a) ∧ Nat.Prime (410 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : Nat.Prime 411) (hm : 411 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (411 + a) ∧ Nat.Prime (411 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_412 (hp : Nat.Prime 412) (hm : 412 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (412 + a) ∧ Nat.Prime (412 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_413 (hp : Nat.Prime 413) (hm : 413 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (413 + a) ∧ Nat.Prime (413 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : Nat.Prime 414) (hm : 414 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (414 + a) ∧ Nat.Prime (414 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_415 (hp : Nat.Prime 415) (hm : 415 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (415 + a) ∧ Nat.Prime (415 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_416 (hp : Nat.Prime 416) (hm : 416 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (416 + a) ∧ Nat.Prime (416 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : Nat.Prime 417) (hm : 417 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (417 + a) ∧ Nat.Prime (417 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_418 (hp : Nat.Prime 418) (hm : 418 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (418 + a) ∧ Nat.Prime (418 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_419 (hp : Nat.Prime 419) (hm : 419 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (419 + a) ∧ Nat.Prime (419 + a ^ 2) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (hp : Nat.Prime 420) (hm : 420 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (420 + a) ∧ Nat.Prime (420 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_421 (hp : Nat.Prime 421) (hm : 421 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (421 + a) ∧ Nat.Prime (421 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_422 (hp : Nat.Prime 422) (hm : 422 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (422 + a) ∧ Nat.Prime (422 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : Nat.Prime 423) (hm : 423 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (423 + a) ∧ Nat.Prime (423 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_424 (hp : Nat.Prime 424) (hm : 424 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (424 + a) ∧ Nat.Prime (424 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_425 (hp : Nat.Prime 425) (hm : 425 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (425 + a) ∧ Nat.Prime (425 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_426 (hp : Nat.Prime 426) (hm : 426 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (426 + a) ∧ Nat.Prime (426 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_427 (hp : Nat.Prime 427) (hm : 427 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (427 + a) ∧ Nat.Prime (427 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_428 (hp : Nat.Prime 428) (hm : 428 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (428 + a) ∧ Nat.Prime (428 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : Nat.Prime 429) (hm : 429 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (429 + a) ∧ Nat.Prime (429 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_430 (hp : Nat.Prime 430) (hm : 430 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (430 + a) ∧ Nat.Prime (430 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_431 (hp : Nat.Prime 431) (hm : 431 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (431 + a) ∧ Nat.Prime (431 + a ^ 2) :=
  ⟨156, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hp : Nat.Prime 432) (hm : 432 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (432 + a) ∧ Nat.Prime (432 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_433 (hp : Nat.Prime 433) (hm : 433 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (433 + a) ∧ Nat.Prime (433 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_434 (hp : Nat.Prime 434) (hm : 434 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (434 + a) ∧ Nat.Prime (434 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_435 (hp : Nat.Prime 435) (hm : 435 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (435 + a) ∧ Nat.Prime (435 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_436 (hp : Nat.Prime 436) (hm : 436 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (436 + a) ∧ Nat.Prime (436 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_437 (hp : Nat.Prime 437) (hm : 437 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (437 + a) ∧ Nat.Prime (437 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : Nat.Prime 438) (hm : 438 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (438 + a) ∧ Nat.Prime (438 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_439 (hp : Nat.Prime 439) (hm : 439 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (439 + a) ∧ Nat.Prime (439 + a ^ 2) :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (hp : Nat.Prime 440) (hm : 440 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (440 + a) ∧ Nat.Prime (440 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : Nat.Prime 441) (hm : 441 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (441 + a) ∧ Nat.Prime (441 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_442 (hp : Nat.Prime 442) (hm : 442 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (442 + a) ∧ Nat.Prime (442 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_443 (hp : Nat.Prime 443) (hm : 443 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (443 + a) ∧ Nat.Prime (443 + a ^ 2) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hp : Nat.Prime 444) (hm : 444 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (444 + a) ∧ Nat.Prime (444 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_445 (hp : Nat.Prime 445) (hm : 445 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (445 + a) ∧ Nat.Prime (445 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_446 (hp : Nat.Prime 446) (hm : 446 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (446 + a) ∧ Nat.Prime (446 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_447 (hp : Nat.Prime 447) (hm : 447 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (447 + a) ∧ Nat.Prime (447 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_448 (hp : Nat.Prime 448) (hm : 448 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (448 + a) ∧ Nat.Prime (448 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_449 (hp : Nat.Prime 449) (hm : 449 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (449 + a) ∧ Nat.Prime (449 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_450 (hp : Nat.Prime 450) (hm : 450 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (450 + a) ∧ Nat.Prime (450 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_block_301_320 (p : ℕ) (hlo : 301 ≤ p) (hhi : p ≤ 320) (hp : Nat.Prime p) (hm : p % 4 = 3) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_301 hp hm
  · exact exists_302 hp hm
  · exact exists_303 hp hm
  · exact exists_304 hp hm
  · exact exists_305 hp hm
  · exact exists_306 hp hm
  · exact exists_307 hp hm
  · exact exists_308 hp hm
  · exact exists_309 hp hm
  · exact exists_310 hp hm
  · exact exists_311 hp hm
  · exact exists_312 hp hm
  · exact exists_313 hp hm
  · exact exists_314 hp hm
  · exact exists_315 hp hm
  · exact exists_316 hp hm
  · exact exists_317 hp hm
  · exact exists_318 hp hm
  · exact exists_319 hp hm
  · exact exists_320 hp hm
private theorem exists_block_321_340 (p : ℕ) (hlo : 321 ≤ p) (hhi : p ≤ 340) (hp : Nat.Prime p) (hm : p % 4 = 3) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_321 hp hm
  · exact exists_322 hp hm
  · exact exists_323 hp hm
  · exact exists_324 hp hm
  · exact exists_325 hp hm
  · exact exists_326 hp hm
  · exact exists_327 hp hm
  · exact exists_328 hp hm
  · exact exists_329 hp hm
  · exact exists_330 hp hm
  · exact exists_331 hp hm
  · exact exists_332 hp hm
  · exact exists_333 hp hm
  · exact exists_334 hp hm
  · exact exists_335 hp hm
  · exact exists_336 hp hm
  · exact exists_337 hp hm
  · exact exists_338 hp hm
  · exact exists_339 hp hm
  · exact exists_340 hp hm
private theorem exists_block_341_360 (p : ℕ) (hlo : 341 ≤ p) (hhi : p ≤ 360) (hp : Nat.Prime p) (hm : p % 4 = 3) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_341 hp hm
  · exact exists_342 hp hm
  · exact exists_343 hp hm
  · exact exists_344 hp hm
  · exact exists_345 hp hm
  · exact exists_346 hp hm
  · exact exists_347 hp hm
  · exact exists_348 hp hm
  · exact exists_349 hp hm
  · exact exists_350 hp hm
  · exact exists_351 hp hm
  · exact exists_352 hp hm
  · exact exists_353 hp hm
  · exact exists_354 hp hm
  · exact exists_355 hp hm
  · exact exists_356 hp hm
  · exact exists_357 hp hm
  · exact exists_358 hp hm
  · exact exists_359 hp hm
  · exact exists_360 hp hm
private theorem exists_block_361_380 (p : ℕ) (hlo : 361 ≤ p) (hhi : p ≤ 380) (hp : Nat.Prime p) (hm : p % 4 = 3) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_361 hp hm
  · exact exists_362 hp hm
  · exact exists_363 hp hm
  · exact exists_364 hp hm
  · exact exists_365 hp hm
  · exact exists_366 hp hm
  · exact exists_367 hp hm
  · exact exists_368 hp hm
  · exact exists_369 hp hm
  · exact exists_370 hp hm
  · exact exists_371 hp hm
  · exact exists_372 hp hm
  · exact exists_373 hp hm
  · exact exists_374 hp hm
  · exact exists_375 hp hm
  · exact exists_376 hp hm
  · exact exists_377 hp hm
  · exact exists_378 hp hm
  · exact exists_379 hp hm
  · exact exists_380 hp hm
private theorem exists_block_381_400 (p : ℕ) (hlo : 381 ≤ p) (hhi : p ≤ 400) (hp : Nat.Prime p) (hm : p % 4 = 3) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_381 hp hm
  · exact exists_382 hp hm
  · exact exists_383 hp hm
  · exact exists_384 hp hm
  · exact exists_385 hp hm
  · exact exists_386 hp hm
  · exact exists_387 hp hm
  · exact exists_388 hp hm
  · exact exists_389 hp hm
  · exact exists_390 hp hm
  · exact exists_391 hp hm
  · exact exists_392 hp hm
  · exact exists_393 hp hm
  · exact exists_394 hp hm
  · exact exists_395 hp hm
  · exact exists_396 hp hm
  · exact exists_397 hp hm
  · exact exists_398 hp hm
  · exact exists_399 hp hm
  · exact exists_400 hp hm
private theorem exists_block_401_420 (p : ℕ) (hlo : 401 ≤ p) (hhi : p ≤ 420) (hp : Nat.Prime p) (hm : p % 4 = 3) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_401 hp hm
  · exact exists_402 hp hm
  · exact exists_403 hp hm
  · exact exists_404 hp hm
  · exact exists_405 hp hm
  · exact exists_406 hp hm
  · exact exists_407 hp hm
  · exact exists_408 hp hm
  · exact exists_409 hp hm
  · exact exists_410 hp hm
  · exact exists_411 hp hm
  · exact exists_412 hp hm
  · exact exists_413 hp hm
  · exact exists_414 hp hm
  · exact exists_415 hp hm
  · exact exists_416 hp hm
  · exact exists_417 hp hm
  · exact exists_418 hp hm
  · exact exists_419 hp hm
  · exact exists_420 hp hm
private theorem exists_block_421_440 (p : ℕ) (hlo : 421 ≤ p) (hhi : p ≤ 440) (hp : Nat.Prime p) (hm : p % 4 = 3) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_421 hp hm
  · exact exists_422 hp hm
  · exact exists_423 hp hm
  · exact exists_424 hp hm
  · exact exists_425 hp hm
  · exact exists_426 hp hm
  · exact exists_427 hp hm
  · exact exists_428 hp hm
  · exact exists_429 hp hm
  · exact exists_430 hp hm
  · exact exists_431 hp hm
  · exact exists_432 hp hm
  · exact exists_433 hp hm
  · exact exists_434 hp hm
  · exact exists_435 hp hm
  · exact exists_436 hp hm
  · exact exists_437 hp hm
  · exact exists_438 hp hm
  · exact exists_439 hp hm
  · exact exists_440 hp hm
private theorem exists_block_441_450 (p : ℕ) (hlo : 441 ≤ p) (hhi : p ≤ 450) (hp : Nat.Prime p) (hm : p % 4 = 3) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_441 hp hm
  · exact exists_442 hp hm
  · exact exists_443 hp hm
  · exact exists_444 hp hm
  · exact exists_445 hp hm
  · exact exists_446 hp hm
  · exact exists_447 hp hm
  · exact exists_448 hp hm
  · exact exists_449 hp hm
  · exact exists_450 hp hm

private theorem exists_of_range (p : ℕ) (hn : 300 < p) (hN : p ≤ 450) (hp : Nat.Prime p) (hm : p % 4 = 3) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  rcases Nat.lt_or_ge p 321 with h321 | h321
  · exact exists_block_301_320 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) hp hm
  rcases Nat.lt_or_ge p 341 with h341 | h341
  · exact exists_block_321_340 p h321 (Nat.lt_succ_iff.mp h341) hp hm
  rcases Nat.lt_or_ge p 361 with h361 | h361
  · exact exists_block_341_360 p h341 (Nat.lt_succ_iff.mp h361) hp hm
  rcases Nat.lt_or_ge p 381 with h381 | h381
  · exact exists_block_361_380 p h361 (Nat.lt_succ_iff.mp h381) hp hm
  rcases Nat.lt_or_ge p 401 with h401 | h401
  · exact exists_block_381_400 p h381 (Nat.lt_succ_iff.mp h401) hp hm
  rcases Nat.lt_or_ge p 421 with h421 | h421
  · exact exists_block_401_420 p h401 (Nat.lt_succ_iff.mp h421) hp hm
  rcases Nat.lt_or_ge p 441 with h441 | h441
  · exact exists_block_421_440 p h421 (Nat.lt_succ_iff.mp h441) hp hm
  exact exists_block_441_450 p h441 hN hp hm

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 450 → Nat.Prime p → p % 4 = 3 → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

def H2 : Prop :=
  ∀ p : ℕ, 450 < p → Nat.Prime p → p % 4 = 3 → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

theorem H1_holds : H1 := by
  intro p hn hN hp hm
  exact exists_of_range p hn hN hp hm

theorem main : H1 → H2 → OMA.R_oeis_a240232_R1_H2_R1.H2 := by
  intro h1 h2 p hl hp hm
  rcases Nat.lt_or_ge 450 p with h | h
  · exact h2 p h hp hm
  · exact h1 p hl h hp hm

end OMA.R_oeis_a240232_R1_H2_R1_H2_R1
