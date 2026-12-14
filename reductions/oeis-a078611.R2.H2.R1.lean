import OMAReductions.R_oeis_a078611_R2
import Mathlib

/-
  Every prime p ≡ 3 mod 4 with 300 < p ≤ 450 has 0 < k < p with p - k and p + k prime.
  The leftover is every such p > 450.
-/

namespace OMA.R_oeis_a078611_R2_H2_R1

private theorem exists_301 (hm : 301 % 4 = 3) (hp : Nat.Prime 301) : ∃ k : ℕ, 0 < k ∧ k < 301 ∧ (301 - k).Prime ∧ (301 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_302 (hm : 302 % 4 = 3) (hp : Nat.Prime 302) : ∃ k : ℕ, 0 < k ∧ k < 302 ∧ (302 - k).Prime ∧ (302 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_303 (hm : 303 % 4 = 3) (hp : Nat.Prime 303) : ∃ k : ℕ, 0 < k ∧ k < 303 ∧ (303 - k).Prime ∧ (303 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_304 (hm : 304 % 4 = 3) (hp : Nat.Prime 304) : ∃ k : ℕ, 0 < k ∧ k < 304 ∧ (304 - k).Prime ∧ (304 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_305 (hm : 305 % 4 = 3) (hp : Nat.Prime 305) : ∃ k : ℕ, 0 < k ∧ k < 305 ∧ (305 - k).Prime ∧ (305 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_306 (hm : 306 % 4 = 3) (hp : Nat.Prime 306) : ∃ k : ℕ, 0 < k ∧ k < 306 ∧ (306 - k).Prime ∧ (306 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_307 (hm : 307 % 4 = 3) (hp : Nat.Prime 307) : ∃ k : ℕ, 0 < k ∧ k < 307 ∧ (307 - k).Prime ∧ (307 + k).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 (hm : 308 % 4 = 3) (hp : Nat.Prime 308) : ∃ k : ℕ, 0 < k ∧ k < 308 ∧ (308 - k).Prime ∧ (308 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_309 (hm : 309 % 4 = 3) (hp : Nat.Prime 309) : ∃ k : ℕ, 0 < k ∧ k < 309 ∧ (309 - k).Prime ∧ (309 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_310 (hm : 310 % 4 = 3) (hp : Nat.Prime 310) : ∃ k : ℕ, 0 < k ∧ k < 310 ∧ (310 - k).Prime ∧ (310 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_311 (hm : 311 % 4 = 3) (hp : Nat.Prime 311) : ∃ k : ℕ, 0 < k ∧ k < 311 ∧ (311 - k).Prime ∧ (311 + k).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 (hm : 312 % 4 = 3) (hp : Nat.Prime 312) : ∃ k : ℕ, 0 < k ∧ k < 312 ∧ (312 - k).Prime ∧ (312 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_313 (hm : 313 % 4 = 3) (hp : Nat.Prime 313) : ∃ k : ℕ, 0 < k ∧ k < 313 ∧ (313 - k).Prime ∧ (313 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_314 (hm : 314 % 4 = 3) (hp : Nat.Prime 314) : ∃ k : ℕ, 0 < k ∧ k < 314 ∧ (314 - k).Prime ∧ (314 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_315 (hm : 315 % 4 = 3) (hp : Nat.Prime 315) : ∃ k : ℕ, 0 < k ∧ k < 315 ∧ (315 - k).Prime ∧ (315 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_316 (hm : 316 % 4 = 3) (hp : Nat.Prime 316) : ∃ k : ℕ, 0 < k ∧ k < 316 ∧ (316 - k).Prime ∧ (316 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_317 (hm : 317 % 4 = 3) (hp : Nat.Prime 317) : ∃ k : ℕ, 0 < k ∧ k < 317 ∧ (317 - k).Prime ∧ (317 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_318 (hm : 318 % 4 = 3) (hp : Nat.Prime 318) : ∃ k : ℕ, 0 < k ∧ k < 318 ∧ (318 - k).Prime ∧ (318 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_319 (hm : 319 % 4 = 3) (hp : Nat.Prime 319) : ∃ k : ℕ, 0 < k ∧ k < 319 ∧ (319 - k).Prime ∧ (319 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_320 (hm : 320 % 4 = 3) (hp : Nat.Prime 320) : ∃ k : ℕ, 0 < k ∧ k < 320 ∧ (320 - k).Prime ∧ (320 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_321 (hm : 321 % 4 = 3) (hp : Nat.Prime 321) : ∃ k : ℕ, 0 < k ∧ k < 321 ∧ (321 - k).Prime ∧ (321 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_322 (hm : 322 % 4 = 3) (hp : Nat.Prime 322) : ∃ k : ℕ, 0 < k ∧ k < 322 ∧ (322 - k).Prime ∧ (322 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_323 (hm : 323 % 4 = 3) (hp : Nat.Prime 323) : ∃ k : ℕ, 0 < k ∧ k < 323 ∧ (323 - k).Prime ∧ (323 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_324 (hm : 324 % 4 = 3) (hp : Nat.Prime 324) : ∃ k : ℕ, 0 < k ∧ k < 324 ∧ (324 - k).Prime ∧ (324 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_325 (hm : 325 % 4 = 3) (hp : Nat.Prime 325) : ∃ k : ℕ, 0 < k ∧ k < 325 ∧ (325 - k).Prime ∧ (325 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_326 (hm : 326 % 4 = 3) (hp : Nat.Prime 326) : ∃ k : ℕ, 0 < k ∧ k < 326 ∧ (326 - k).Prime ∧ (326 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_327 (hm : 327 % 4 = 3) (hp : Nat.Prime 327) : ∃ k : ℕ, 0 < k ∧ k < 327 ∧ (327 - k).Prime ∧ (327 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_328 (hm : 328 % 4 = 3) (hp : Nat.Prime 328) : ∃ k : ℕ, 0 < k ∧ k < 328 ∧ (328 - k).Prime ∧ (328 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_329 (hm : 329 % 4 = 3) (hp : Nat.Prime 329) : ∃ k : ℕ, 0 < k ∧ k < 329 ∧ (329 - k).Prime ∧ (329 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_330 (hm : 330 % 4 = 3) (hp : Nat.Prime 330) : ∃ k : ℕ, 0 < k ∧ k < 330 ∧ (330 - k).Prime ∧ (330 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_331 (hm : 331 % 4 = 3) (hp : Nat.Prime 331) : ∃ k : ℕ, 0 < k ∧ k < 331 ∧ (331 - k).Prime ∧ (331 + k).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 (hm : 332 % 4 = 3) (hp : Nat.Prime 332) : ∃ k : ℕ, 0 < k ∧ k < 332 ∧ (332 - k).Prime ∧ (332 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_333 (hm : 333 % 4 = 3) (hp : Nat.Prime 333) : ∃ k : ℕ, 0 < k ∧ k < 333 ∧ (333 - k).Prime ∧ (333 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_334 (hm : 334 % 4 = 3) (hp : Nat.Prime 334) : ∃ k : ℕ, 0 < k ∧ k < 334 ∧ (334 - k).Prime ∧ (334 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_335 (hm : 335 % 4 = 3) (hp : Nat.Prime 335) : ∃ k : ℕ, 0 < k ∧ k < 335 ∧ (335 - k).Prime ∧ (335 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_336 (hm : 336 % 4 = 3) (hp : Nat.Prime 336) : ∃ k : ℕ, 0 < k ∧ k < 336 ∧ (336 - k).Prime ∧ (336 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_337 (hm : 337 % 4 = 3) (hp : Nat.Prime 337) : ∃ k : ℕ, 0 < k ∧ k < 337 ∧ (337 - k).Prime ∧ (337 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_338 (hm : 338 % 4 = 3) (hp : Nat.Prime 338) : ∃ k : ℕ, 0 < k ∧ k < 338 ∧ (338 - k).Prime ∧ (338 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_339 (hm : 339 % 4 = 3) (hp : Nat.Prime 339) : ∃ k : ℕ, 0 < k ∧ k < 339 ∧ (339 - k).Prime ∧ (339 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_340 (hm : 340 % 4 = 3) (hp : Nat.Prime 340) : ∃ k : ℕ, 0 < k ∧ k < 340 ∧ (340 - k).Prime ∧ (340 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_341 (hm : 341 % 4 = 3) (hp : Nat.Prime 341) : ∃ k : ℕ, 0 < k ∧ k < 341 ∧ (341 - k).Prime ∧ (341 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_342 (hm : 342 % 4 = 3) (hp : Nat.Prime 342) : ∃ k : ℕ, 0 < k ∧ k < 342 ∧ (342 - k).Prime ∧ (342 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_343 (hm : 343 % 4 = 3) (hp : Nat.Prime 343) : ∃ k : ℕ, 0 < k ∧ k < 343 ∧ (343 - k).Prime ∧ (343 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_344 (hm : 344 % 4 = 3) (hp : Nat.Prime 344) : ∃ k : ℕ, 0 < k ∧ k < 344 ∧ (344 - k).Prime ∧ (344 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_345 (hm : 345 % 4 = 3) (hp : Nat.Prime 345) : ∃ k : ℕ, 0 < k ∧ k < 345 ∧ (345 - k).Prime ∧ (345 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_346 (hm : 346 % 4 = 3) (hp : Nat.Prime 346) : ∃ k : ℕ, 0 < k ∧ k < 346 ∧ (346 - k).Prime ∧ (346 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_347 (hm : 347 % 4 = 3) (hp : Nat.Prime 347) : ∃ k : ℕ, 0 < k ∧ k < 347 ∧ (347 - k).Prime ∧ (347 + k).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (hm : 348 % 4 = 3) (hp : Nat.Prime 348) : ∃ k : ℕ, 0 < k ∧ k < 348 ∧ (348 - k).Prime ∧ (348 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_349 (hm : 349 % 4 = 3) (hp : Nat.Prime 349) : ∃ k : ℕ, 0 < k ∧ k < 349 ∧ (349 - k).Prime ∧ (349 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_350 (hm : 350 % 4 = 3) (hp : Nat.Prime 350) : ∃ k : ℕ, 0 < k ∧ k < 350 ∧ (350 - k).Prime ∧ (350 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_351 (hm : 351 % 4 = 3) (hp : Nat.Prime 351) : ∃ k : ℕ, 0 < k ∧ k < 351 ∧ (351 - k).Prime ∧ (351 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_352 (hm : 352 % 4 = 3) (hp : Nat.Prime 352) : ∃ k : ℕ, 0 < k ∧ k < 352 ∧ (352 - k).Prime ∧ (352 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_353 (hm : 353 % 4 = 3) (hp : Nat.Prime 353) : ∃ k : ℕ, 0 < k ∧ k < 353 ∧ (353 - k).Prime ∧ (353 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_354 (hm : 354 % 4 = 3) (hp : Nat.Prime 354) : ∃ k : ℕ, 0 < k ∧ k < 354 ∧ (354 - k).Prime ∧ (354 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_355 (hm : 355 % 4 = 3) (hp : Nat.Prime 355) : ∃ k : ℕ, 0 < k ∧ k < 355 ∧ (355 - k).Prime ∧ (355 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_356 (hm : 356 % 4 = 3) (hp : Nat.Prime 356) : ∃ k : ℕ, 0 < k ∧ k < 356 ∧ (356 - k).Prime ∧ (356 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_357 (hm : 357 % 4 = 3) (hp : Nat.Prime 357) : ∃ k : ℕ, 0 < k ∧ k < 357 ∧ (357 - k).Prime ∧ (357 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_358 (hm : 358 % 4 = 3) (hp : Nat.Prime 358) : ∃ k : ℕ, 0 < k ∧ k < 358 ∧ (358 - k).Prime ∧ (358 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_359 (hm : 359 % 4 = 3) (hp : Nat.Prime 359) : ∃ k : ℕ, 0 < k ∧ k < 359 ∧ (359 - k).Prime ∧ (359 + k).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (hm : 360 % 4 = 3) (hp : Nat.Prime 360) : ∃ k : ℕ, 0 < k ∧ k < 360 ∧ (360 - k).Prime ∧ (360 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_361 (hm : 361 % 4 = 3) (hp : Nat.Prime 361) : ∃ k : ℕ, 0 < k ∧ k < 361 ∧ (361 - k).Prime ∧ (361 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_362 (hm : 362 % 4 = 3) (hp : Nat.Prime 362) : ∃ k : ℕ, 0 < k ∧ k < 362 ∧ (362 - k).Prime ∧ (362 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_363 (hm : 363 % 4 = 3) (hp : Nat.Prime 363) : ∃ k : ℕ, 0 < k ∧ k < 363 ∧ (363 - k).Prime ∧ (363 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_364 (hm : 364 % 4 = 3) (hp : Nat.Prime 364) : ∃ k : ℕ, 0 < k ∧ k < 364 ∧ (364 - k).Prime ∧ (364 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_365 (hm : 365 % 4 = 3) (hp : Nat.Prime 365) : ∃ k : ℕ, 0 < k ∧ k < 365 ∧ (365 - k).Prime ∧ (365 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_366 (hm : 366 % 4 = 3) (hp : Nat.Prime 366) : ∃ k : ℕ, 0 < k ∧ k < 366 ∧ (366 - k).Prime ∧ (366 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_367 (hm : 367 % 4 = 3) (hp : Nat.Prime 367) : ∃ k : ℕ, 0 < k ∧ k < 367 ∧ (367 - k).Prime ∧ (367 + k).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (hm : 368 % 4 = 3) (hp : Nat.Prime 368) : ∃ k : ℕ, 0 < k ∧ k < 368 ∧ (368 - k).Prime ∧ (368 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_369 (hm : 369 % 4 = 3) (hp : Nat.Prime 369) : ∃ k : ℕ, 0 < k ∧ k < 369 ∧ (369 - k).Prime ∧ (369 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_370 (hm : 370 % 4 = 3) (hp : Nat.Prime 370) : ∃ k : ℕ, 0 < k ∧ k < 370 ∧ (370 - k).Prime ∧ (370 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_371 (hm : 371 % 4 = 3) (hp : Nat.Prime 371) : ∃ k : ℕ, 0 < k ∧ k < 371 ∧ (371 - k).Prime ∧ (371 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_372 (hm : 372 % 4 = 3) (hp : Nat.Prime 372) : ∃ k : ℕ, 0 < k ∧ k < 372 ∧ (372 - k).Prime ∧ (372 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_373 (hm : 373 % 4 = 3) (hp : Nat.Prime 373) : ∃ k : ℕ, 0 < k ∧ k < 373 ∧ (373 - k).Prime ∧ (373 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_374 (hm : 374 % 4 = 3) (hp : Nat.Prime 374) : ∃ k : ℕ, 0 < k ∧ k < 374 ∧ (374 - k).Prime ∧ (374 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_375 (hm : 375 % 4 = 3) (hp : Nat.Prime 375) : ∃ k : ℕ, 0 < k ∧ k < 375 ∧ (375 - k).Prime ∧ (375 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_376 (hm : 376 % 4 = 3) (hp : Nat.Prime 376) : ∃ k : ℕ, 0 < k ∧ k < 376 ∧ (376 - k).Prime ∧ (376 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_377 (hm : 377 % 4 = 3) (hp : Nat.Prime 377) : ∃ k : ℕ, 0 < k ∧ k < 377 ∧ (377 - k).Prime ∧ (377 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_378 (hm : 378 % 4 = 3) (hp : Nat.Prime 378) : ∃ k : ℕ, 0 < k ∧ k < 378 ∧ (378 - k).Prime ∧ (378 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_379 (hm : 379 % 4 = 3) (hp : Nat.Prime 379) : ∃ k : ℕ, 0 < k ∧ k < 379 ∧ (379 - k).Prime ∧ (379 + k).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (hm : 380 % 4 = 3) (hp : Nat.Prime 380) : ∃ k : ℕ, 0 < k ∧ k < 380 ∧ (380 - k).Prime ∧ (380 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_381 (hm : 381 % 4 = 3) (hp : Nat.Prime 381) : ∃ k : ℕ, 0 < k ∧ k < 381 ∧ (381 - k).Prime ∧ (381 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_382 (hm : 382 % 4 = 3) (hp : Nat.Prime 382) : ∃ k : ℕ, 0 < k ∧ k < 382 ∧ (382 - k).Prime ∧ (382 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_383 (hm : 383 % 4 = 3) (hp : Nat.Prime 383) : ∃ k : ℕ, 0 < k ∧ k < 383 ∧ (383 - k).Prime ∧ (383 + k).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (hm : 384 % 4 = 3) (hp : Nat.Prime 384) : ∃ k : ℕ, 0 < k ∧ k < 384 ∧ (384 - k).Prime ∧ (384 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_385 (hm : 385 % 4 = 3) (hp : Nat.Prime 385) : ∃ k : ℕ, 0 < k ∧ k < 385 ∧ (385 - k).Prime ∧ (385 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_386 (hm : 386 % 4 = 3) (hp : Nat.Prime 386) : ∃ k : ℕ, 0 < k ∧ k < 386 ∧ (386 - k).Prime ∧ (386 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_387 (hm : 387 % 4 = 3) (hp : Nat.Prime 387) : ∃ k : ℕ, 0 < k ∧ k < 387 ∧ (387 - k).Prime ∧ (387 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_388 (hm : 388 % 4 = 3) (hp : Nat.Prime 388) : ∃ k : ℕ, 0 < k ∧ k < 388 ∧ (388 - k).Prime ∧ (388 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_389 (hm : 389 % 4 = 3) (hp : Nat.Prime 389) : ∃ k : ℕ, 0 < k ∧ k < 389 ∧ (389 - k).Prime ∧ (389 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_390 (hm : 390 % 4 = 3) (hp : Nat.Prime 390) : ∃ k : ℕ, 0 < k ∧ k < 390 ∧ (390 - k).Prime ∧ (390 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_391 (hm : 391 % 4 = 3) (hp : Nat.Prime 391) : ∃ k : ℕ, 0 < k ∧ k < 391 ∧ (391 - k).Prime ∧ (391 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_392 (hm : 392 % 4 = 3) (hp : Nat.Prime 392) : ∃ k : ℕ, 0 < k ∧ k < 392 ∧ (392 - k).Prime ∧ (392 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_393 (hm : 393 % 4 = 3) (hp : Nat.Prime 393) : ∃ k : ℕ, 0 < k ∧ k < 393 ∧ (393 - k).Prime ∧ (393 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_394 (hm : 394 % 4 = 3) (hp : Nat.Prime 394) : ∃ k : ℕ, 0 < k ∧ k < 394 ∧ (394 - k).Prime ∧ (394 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_395 (hm : 395 % 4 = 3) (hp : Nat.Prime 395) : ∃ k : ℕ, 0 < k ∧ k < 395 ∧ (395 - k).Prime ∧ (395 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_396 (hm : 396 % 4 = 3) (hp : Nat.Prime 396) : ∃ k : ℕ, 0 < k ∧ k < 396 ∧ (396 - k).Prime ∧ (396 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_397 (hm : 397 % 4 = 3) (hp : Nat.Prime 397) : ∃ k : ℕ, 0 < k ∧ k < 397 ∧ (397 - k).Prime ∧ (397 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_398 (hm : 398 % 4 = 3) (hp : Nat.Prime 398) : ∃ k : ℕ, 0 < k ∧ k < 398 ∧ (398 - k).Prime ∧ (398 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_399 (hm : 399 % 4 = 3) (hp : Nat.Prime 399) : ∃ k : ℕ, 0 < k ∧ k < 399 ∧ (399 - k).Prime ∧ (399 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_400 (hm : 400 % 4 = 3) (hp : Nat.Prime 400) : ∃ k : ℕ, 0 < k ∧ k < 400 ∧ (400 - k).Prime ∧ (400 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_401 (hm : 401 % 4 = 3) (hp : Nat.Prime 401) : ∃ k : ℕ, 0 < k ∧ k < 401 ∧ (401 - k).Prime ∧ (401 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_402 (hm : 402 % 4 = 3) (hp : Nat.Prime 402) : ∃ k : ℕ, 0 < k ∧ k < 402 ∧ (402 - k).Prime ∧ (402 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_403 (hm : 403 % 4 = 3) (hp : Nat.Prime 403) : ∃ k : ℕ, 0 < k ∧ k < 403 ∧ (403 - k).Prime ∧ (403 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_404 (hm : 404 % 4 = 3) (hp : Nat.Prime 404) : ∃ k : ℕ, 0 < k ∧ k < 404 ∧ (404 - k).Prime ∧ (404 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_405 (hm : 405 % 4 = 3) (hp : Nat.Prime 405) : ∃ k : ℕ, 0 < k ∧ k < 405 ∧ (405 - k).Prime ∧ (405 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_406 (hm : 406 % 4 = 3) (hp : Nat.Prime 406) : ∃ k : ℕ, 0 < k ∧ k < 406 ∧ (406 - k).Prime ∧ (406 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_407 (hm : 407 % 4 = 3) (hp : Nat.Prime 407) : ∃ k : ℕ, 0 < k ∧ k < 407 ∧ (407 - k).Prime ∧ (407 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_408 (hm : 408 % 4 = 3) (hp : Nat.Prime 408) : ∃ k : ℕ, 0 < k ∧ k < 408 ∧ (408 - k).Prime ∧ (408 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_409 (hm : 409 % 4 = 3) (hp : Nat.Prime 409) : ∃ k : ℕ, 0 < k ∧ k < 409 ∧ (409 - k).Prime ∧ (409 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_410 (hm : 410 % 4 = 3) (hp : Nat.Prime 410) : ∃ k : ℕ, 0 < k ∧ k < 410 ∧ (410 - k).Prime ∧ (410 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_411 (hm : 411 % 4 = 3) (hp : Nat.Prime 411) : ∃ k : ℕ, 0 < k ∧ k < 411 ∧ (411 - k).Prime ∧ (411 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_412 (hm : 412 % 4 = 3) (hp : Nat.Prime 412) : ∃ k : ℕ, 0 < k ∧ k < 412 ∧ (412 - k).Prime ∧ (412 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_413 (hm : 413 % 4 = 3) (hp : Nat.Prime 413) : ∃ k : ℕ, 0 < k ∧ k < 413 ∧ (413 - k).Prime ∧ (413 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_414 (hm : 414 % 4 = 3) (hp : Nat.Prime 414) : ∃ k : ℕ, 0 < k ∧ k < 414 ∧ (414 - k).Prime ∧ (414 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_415 (hm : 415 % 4 = 3) (hp : Nat.Prime 415) : ∃ k : ℕ, 0 < k ∧ k < 415 ∧ (415 - k).Prime ∧ (415 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_416 (hm : 416 % 4 = 3) (hp : Nat.Prime 416) : ∃ k : ℕ, 0 < k ∧ k < 416 ∧ (416 - k).Prime ∧ (416 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_417 (hm : 417 % 4 = 3) (hp : Nat.Prime 417) : ∃ k : ℕ, 0 < k ∧ k < 417 ∧ (417 - k).Prime ∧ (417 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_418 (hm : 418 % 4 = 3) (hp : Nat.Prime 418) : ∃ k : ℕ, 0 < k ∧ k < 418 ∧ (418 - k).Prime ∧ (418 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_419 (hm : 419 % 4 = 3) (hp : Nat.Prime 419) : ∃ k : ℕ, 0 < k ∧ k < 419 ∧ (419 - k).Prime ∧ (419 + k).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (hm : 420 % 4 = 3) (hp : Nat.Prime 420) : ∃ k : ℕ, 0 < k ∧ k < 420 ∧ (420 - k).Prime ∧ (420 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_421 (hm : 421 % 4 = 3) (hp : Nat.Prime 421) : ∃ k : ℕ, 0 < k ∧ k < 421 ∧ (421 - k).Prime ∧ (421 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_422 (hm : 422 % 4 = 3) (hp : Nat.Prime 422) : ∃ k : ℕ, 0 < k ∧ k < 422 ∧ (422 - k).Prime ∧ (422 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_423 (hm : 423 % 4 = 3) (hp : Nat.Prime 423) : ∃ k : ℕ, 0 < k ∧ k < 423 ∧ (423 - k).Prime ∧ (423 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_424 (hm : 424 % 4 = 3) (hp : Nat.Prime 424) : ∃ k : ℕ, 0 < k ∧ k < 424 ∧ (424 - k).Prime ∧ (424 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_425 (hm : 425 % 4 = 3) (hp : Nat.Prime 425) : ∃ k : ℕ, 0 < k ∧ k < 425 ∧ (425 - k).Prime ∧ (425 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_426 (hm : 426 % 4 = 3) (hp : Nat.Prime 426) : ∃ k : ℕ, 0 < k ∧ k < 426 ∧ (426 - k).Prime ∧ (426 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_427 (hm : 427 % 4 = 3) (hp : Nat.Prime 427) : ∃ k : ℕ, 0 < k ∧ k < 427 ∧ (427 - k).Prime ∧ (427 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_428 (hm : 428 % 4 = 3) (hp : Nat.Prime 428) : ∃ k : ℕ, 0 < k ∧ k < 428 ∧ (428 - k).Prime ∧ (428 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_429 (hm : 429 % 4 = 3) (hp : Nat.Prime 429) : ∃ k : ℕ, 0 < k ∧ k < 429 ∧ (429 - k).Prime ∧ (429 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_430 (hm : 430 % 4 = 3) (hp : Nat.Prime 430) : ∃ k : ℕ, 0 < k ∧ k < 430 ∧ (430 - k).Prime ∧ (430 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_431 (hm : 431 % 4 = 3) (hp : Nat.Prime 431) : ∃ k : ℕ, 0 < k ∧ k < 431 ∧ (431 - k).Prime ∧ (431 + k).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hm : 432 % 4 = 3) (hp : Nat.Prime 432) : ∃ k : ℕ, 0 < k ∧ k < 432 ∧ (432 - k).Prime ∧ (432 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_433 (hm : 433 % 4 = 3) (hp : Nat.Prime 433) : ∃ k : ℕ, 0 < k ∧ k < 433 ∧ (433 - k).Prime ∧ (433 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_434 (hm : 434 % 4 = 3) (hp : Nat.Prime 434) : ∃ k : ℕ, 0 < k ∧ k < 434 ∧ (434 - k).Prime ∧ (434 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_435 (hm : 435 % 4 = 3) (hp : Nat.Prime 435) : ∃ k : ℕ, 0 < k ∧ k < 435 ∧ (435 - k).Prime ∧ (435 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_436 (hm : 436 % 4 = 3) (hp : Nat.Prime 436) : ∃ k : ℕ, 0 < k ∧ k < 436 ∧ (436 - k).Prime ∧ (436 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_437 (hm : 437 % 4 = 3) (hp : Nat.Prime 437) : ∃ k : ℕ, 0 < k ∧ k < 437 ∧ (437 - k).Prime ∧ (437 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_438 (hm : 438 % 4 = 3) (hp : Nat.Prime 438) : ∃ k : ℕ, 0 < k ∧ k < 438 ∧ (438 - k).Prime ∧ (438 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_439 (hm : 439 % 4 = 3) (hp : Nat.Prime 439) : ∃ k : ℕ, 0 < k ∧ k < 439 ∧ (439 - k).Prime ∧ (439 + k).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (hm : 440 % 4 = 3) (hp : Nat.Prime 440) : ∃ k : ℕ, 0 < k ∧ k < 440 ∧ (440 - k).Prime ∧ (440 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_441 (hm : 441 % 4 = 3) (hp : Nat.Prime 441) : ∃ k : ℕ, 0 < k ∧ k < 441 ∧ (441 - k).Prime ∧ (441 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_442 (hm : 442 % 4 = 3) (hp : Nat.Prime 442) : ∃ k : ℕ, 0 < k ∧ k < 442 ∧ (442 - k).Prime ∧ (442 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_443 (hm : 443 % 4 = 3) (hp : Nat.Prime 443) : ∃ k : ℕ, 0 < k ∧ k < 443 ∧ (443 - k).Prime ∧ (443 + k).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hm : 444 % 4 = 3) (hp : Nat.Prime 444) : ∃ k : ℕ, 0 < k ∧ k < 444 ∧ (444 - k).Prime ∧ (444 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_445 (hm : 445 % 4 = 3) (hp : Nat.Prime 445) : ∃ k : ℕ, 0 < k ∧ k < 445 ∧ (445 - k).Prime ∧ (445 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_446 (hm : 446 % 4 = 3) (hp : Nat.Prime 446) : ∃ k : ℕ, 0 < k ∧ k < 446 ∧ (446 - k).Prime ∧ (446 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_447 (hm : 447 % 4 = 3) (hp : Nat.Prime 447) : ∃ k : ℕ, 0 < k ∧ k < 447 ∧ (447 - k).Prime ∧ (447 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_448 (hm : 448 % 4 = 3) (hp : Nat.Prime 448) : ∃ k : ℕ, 0 < k ∧ k < 448 ∧ (448 - k).Prime ∧ (448 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_449 (hm : 449 % 4 = 3) (hp : Nat.Prime 449) : ∃ k : ℕ, 0 < k ∧ k < 449 ∧ (449 - k).Prime ∧ (449 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_450 (hm : 450 % 4 = 3) (hp : Nat.Prime 450) : ∃ k : ℕ, 0 < k ∧ k < 450 ∧ (450 - k).Prime ∧ (450 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_block_301_320 (p : ℕ) (hlo : 301 ≤ p) (hhi : p ≤ 320) (hm : p % 4 = 3) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_301 hm hp
  · exact exists_302 hm hp
  · exact exists_303 hm hp
  · exact exists_304 hm hp
  · exact exists_305 hm hp
  · exact exists_306 hm hp
  · exact exists_307 hm hp
  · exact exists_308 hm hp
  · exact exists_309 hm hp
  · exact exists_310 hm hp
  · exact exists_311 hm hp
  · exact exists_312 hm hp
  · exact exists_313 hm hp
  · exact exists_314 hm hp
  · exact exists_315 hm hp
  · exact exists_316 hm hp
  · exact exists_317 hm hp
  · exact exists_318 hm hp
  · exact exists_319 hm hp
  · exact exists_320 hm hp
private theorem exists_block_321_340 (p : ℕ) (hlo : 321 ≤ p) (hhi : p ≤ 340) (hm : p % 4 = 3) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_321 hm hp
  · exact exists_322 hm hp
  · exact exists_323 hm hp
  · exact exists_324 hm hp
  · exact exists_325 hm hp
  · exact exists_326 hm hp
  · exact exists_327 hm hp
  · exact exists_328 hm hp
  · exact exists_329 hm hp
  · exact exists_330 hm hp
  · exact exists_331 hm hp
  · exact exists_332 hm hp
  · exact exists_333 hm hp
  · exact exists_334 hm hp
  · exact exists_335 hm hp
  · exact exists_336 hm hp
  · exact exists_337 hm hp
  · exact exists_338 hm hp
  · exact exists_339 hm hp
  · exact exists_340 hm hp
private theorem exists_block_341_360 (p : ℕ) (hlo : 341 ≤ p) (hhi : p ≤ 360) (hm : p % 4 = 3) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_341 hm hp
  · exact exists_342 hm hp
  · exact exists_343 hm hp
  · exact exists_344 hm hp
  · exact exists_345 hm hp
  · exact exists_346 hm hp
  · exact exists_347 hm hp
  · exact exists_348 hm hp
  · exact exists_349 hm hp
  · exact exists_350 hm hp
  · exact exists_351 hm hp
  · exact exists_352 hm hp
  · exact exists_353 hm hp
  · exact exists_354 hm hp
  · exact exists_355 hm hp
  · exact exists_356 hm hp
  · exact exists_357 hm hp
  · exact exists_358 hm hp
  · exact exists_359 hm hp
  · exact exists_360 hm hp
private theorem exists_block_361_380 (p : ℕ) (hlo : 361 ≤ p) (hhi : p ≤ 380) (hm : p % 4 = 3) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_361 hm hp
  · exact exists_362 hm hp
  · exact exists_363 hm hp
  · exact exists_364 hm hp
  · exact exists_365 hm hp
  · exact exists_366 hm hp
  · exact exists_367 hm hp
  · exact exists_368 hm hp
  · exact exists_369 hm hp
  · exact exists_370 hm hp
  · exact exists_371 hm hp
  · exact exists_372 hm hp
  · exact exists_373 hm hp
  · exact exists_374 hm hp
  · exact exists_375 hm hp
  · exact exists_376 hm hp
  · exact exists_377 hm hp
  · exact exists_378 hm hp
  · exact exists_379 hm hp
  · exact exists_380 hm hp
private theorem exists_block_381_400 (p : ℕ) (hlo : 381 ≤ p) (hhi : p ≤ 400) (hm : p % 4 = 3) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_381 hm hp
  · exact exists_382 hm hp
  · exact exists_383 hm hp
  · exact exists_384 hm hp
  · exact exists_385 hm hp
  · exact exists_386 hm hp
  · exact exists_387 hm hp
  · exact exists_388 hm hp
  · exact exists_389 hm hp
  · exact exists_390 hm hp
  · exact exists_391 hm hp
  · exact exists_392 hm hp
  · exact exists_393 hm hp
  · exact exists_394 hm hp
  · exact exists_395 hm hp
  · exact exists_396 hm hp
  · exact exists_397 hm hp
  · exact exists_398 hm hp
  · exact exists_399 hm hp
  · exact exists_400 hm hp
private theorem exists_block_401_420 (p : ℕ) (hlo : 401 ≤ p) (hhi : p ≤ 420) (hm : p % 4 = 3) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_401 hm hp
  · exact exists_402 hm hp
  · exact exists_403 hm hp
  · exact exists_404 hm hp
  · exact exists_405 hm hp
  · exact exists_406 hm hp
  · exact exists_407 hm hp
  · exact exists_408 hm hp
  · exact exists_409 hm hp
  · exact exists_410 hm hp
  · exact exists_411 hm hp
  · exact exists_412 hm hp
  · exact exists_413 hm hp
  · exact exists_414 hm hp
  · exact exists_415 hm hp
  · exact exists_416 hm hp
  · exact exists_417 hm hp
  · exact exists_418 hm hp
  · exact exists_419 hm hp
  · exact exists_420 hm hp
private theorem exists_block_421_440 (p : ℕ) (hlo : 421 ≤ p) (hhi : p ≤ 440) (hm : p % 4 = 3) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_421 hm hp
  · exact exists_422 hm hp
  · exact exists_423 hm hp
  · exact exists_424 hm hp
  · exact exists_425 hm hp
  · exact exists_426 hm hp
  · exact exists_427 hm hp
  · exact exists_428 hm hp
  · exact exists_429 hm hp
  · exact exists_430 hm hp
  · exact exists_431 hm hp
  · exact exists_432 hm hp
  · exact exists_433 hm hp
  · exact exists_434 hm hp
  · exact exists_435 hm hp
  · exact exists_436 hm hp
  · exact exists_437 hm hp
  · exact exists_438 hm hp
  · exact exists_439 hm hp
  · exact exists_440 hm hp
private theorem exists_block_441_450 (p : ℕ) (hlo : 441 ≤ p) (hhi : p ≤ 450) (hm : p % 4 = 3) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_441 hm hp
  · exact exists_442 hm hp
  · exact exists_443 hm hp
  · exact exists_444 hm hp
  · exact exists_445 hm hp
  · exact exists_446 hm hp
  · exact exists_447 hm hp
  · exact exists_448 hm hp
  · exact exists_449 hm hp
  · exact exists_450 hm hp

private theorem exists_of_range (p : ℕ) (hn : 300 < p) (hN : p ≤ 450) (hm : p % 4 = 3) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  rcases Nat.lt_or_ge p 321 with h321 | h321
  · exact exists_block_301_320 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) hm hp
  rcases Nat.lt_or_ge p 341 with h341 | h341
  · exact exists_block_321_340 p h321 (Nat.lt_succ_iff.mp h341) hm hp
  rcases Nat.lt_or_ge p 361 with h361 | h361
  · exact exists_block_341_360 p h341 (Nat.lt_succ_iff.mp h361) hm hp
  rcases Nat.lt_or_ge p 381 with h381 | h381
  · exact exists_block_361_380 p h361 (Nat.lt_succ_iff.mp h381) hm hp
  rcases Nat.lt_or_ge p 401 with h401 | h401
  · exact exists_block_381_400 p h381 (Nat.lt_succ_iff.mp h401) hm hp
  rcases Nat.lt_or_ge p 421 with h421 | h421
  · exact exists_block_401_420 p h401 (Nat.lt_succ_iff.mp h421) hm hp
  rcases Nat.lt_or_ge p 441 with h441 | h441
  · exact exists_block_421_440 p h421 (Nat.lt_succ_iff.mp h441) hm hp
  exact exists_block_441_450 p h441 hN hm hp

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 450 → p % 4 = 3 → Nat.Prime p → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime

def H2 : Prop :=
  ∀ p : ℕ, 450 < p → p % 4 = 3 → p.Prime → 3 < p → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime

theorem H1_holds : H1 := by
  intro p hn hN hm hp
  exact exists_of_range p hn hN hm hp

theorem main : H1 → H2 → OMA.R_oeis_a078611_R2.H2 := by
  intro h1 h2 p hl hm hp h3
  rcases Nat.lt_or_ge 450 p with h | h
  · exact h2 p h hm hp h3
  · exact h1 p hl h hm hp

end OMA.R_oeis_a078611_R2_H2_R1
