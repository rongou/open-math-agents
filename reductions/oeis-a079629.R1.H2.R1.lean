import OMAReductions.R_oeis_a079629_R1
import Mathlib

/-
  Every twin-prime pair p, p + 2 with 300 < p ≤ 450 has twin primes strictly between p^2 and (p+2)^2.
  The leftover is every such p > 450.
-/

namespace OMA.R_oeis_a079629_R1_H2_R1

private theorem exists_301 (hp : Nat.Prime 301) (hq : Nat.Prime (301 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 301 ^ 2 < r ∧ r + 2 < (301 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_302 (hp : Nat.Prime 302) (hq : Nat.Prime (302 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 302 ^ 2 < r ∧ r + 2 < (302 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_303 (hp : Nat.Prime 303) (hq : Nat.Prime (303 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 303 ^ 2 < r ∧ r + 2 < (303 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_304 (hp : Nat.Prime 304) (hq : Nat.Prime (304 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 304 ^ 2 < r ∧ r + 2 < (304 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_305 (hp : Nat.Prime 305) (hq : Nat.Prime (305 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 305 ^ 2 < r ∧ r + 2 < (305 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_306 (hp : Nat.Prime 306) (hq : Nat.Prime (306 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 306 ^ 2 < r ∧ r + 2 < (306 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_307 (hp : Nat.Prime 307) (hq : Nat.Prime (307 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 307 ^ 2 < r ∧ r + 2 < (307 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_308 (hp : Nat.Prime 308) (hq : Nat.Prime (308 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 308 ^ 2 < r ∧ r + 2 < (308 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_309 (hp : Nat.Prime 309) (hq : Nat.Prime (309 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 309 ^ 2 < r ∧ r + 2 < (309 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_310 (hp : Nat.Prime 310) (hq : Nat.Prime (310 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 310 ^ 2 < r ∧ r + 2 < (310 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_311 (hp : Nat.Prime 311) (hq : Nat.Prime (311 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 311 ^ 2 < r ∧ r + 2 < (311 + 2) ^ 2 :=
  ⟨96737, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 (hp : Nat.Prime 312) (hq : Nat.Prime (312 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 312 ^ 2 < r ∧ r + 2 < (312 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_313 (hp : Nat.Prime 313) (hq : Nat.Prime (313 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 313 ^ 2 < r ∧ r + 2 < (313 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_314 (hp : Nat.Prime 314) (hq : Nat.Prime (314 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 314 ^ 2 < r ∧ r + 2 < (314 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_315 (hp : Nat.Prime 315) (hq : Nat.Prime (315 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 315 ^ 2 < r ∧ r + 2 < (315 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_316 (hp : Nat.Prime 316) (hq : Nat.Prime (316 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 316 ^ 2 < r ∧ r + 2 < (316 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_317 (hp : Nat.Prime 317) (hq : Nat.Prime (317 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 317 ^ 2 < r ∧ r + 2 < (317 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_318 (hp : Nat.Prime 318) (hq : Nat.Prime (318 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 318 ^ 2 < r ∧ r + 2 < (318 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_319 (hp : Nat.Prime 319) (hq : Nat.Prime (319 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 319 ^ 2 < r ∧ r + 2 < (319 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_320 (hp : Nat.Prime 320) (hq : Nat.Prime (320 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 320 ^ 2 < r ∧ r + 2 < (320 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_321 (hp : Nat.Prime 321) (hq : Nat.Prime (321 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 321 ^ 2 < r ∧ r + 2 < (321 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_322 (hp : Nat.Prime 322) (hq : Nat.Prime (322 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 322 ^ 2 < r ∧ r + 2 < (322 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_323 (hp : Nat.Prime 323) (hq : Nat.Prime (323 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 323 ^ 2 < r ∧ r + 2 < (323 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_324 (hp : Nat.Prime 324) (hq : Nat.Prime (324 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 324 ^ 2 < r ∧ r + 2 < (324 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_325 (hp : Nat.Prime 325) (hq : Nat.Prime (325 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 325 ^ 2 < r ∧ r + 2 < (325 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_326 (hp : Nat.Prime 326) (hq : Nat.Prime (326 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 326 ^ 2 < r ∧ r + 2 < (326 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_327 (hp : Nat.Prime 327) (hq : Nat.Prime (327 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 327 ^ 2 < r ∧ r + 2 < (327 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_328 (hp : Nat.Prime 328) (hq : Nat.Prime (328 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 328 ^ 2 < r ∧ r + 2 < (328 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_329 (hp : Nat.Prime 329) (hq : Nat.Prime (329 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 329 ^ 2 < r ∧ r + 2 < (329 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_330 (hp : Nat.Prime 330) (hq : Nat.Prime (330 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 330 ^ 2 < r ∧ r + 2 < (330 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_331 (hp : Nat.Prime 331) (hq : Nat.Prime (331 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 331 ^ 2 < r ∧ r + 2 < (331 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_332 (hp : Nat.Prime 332) (hq : Nat.Prime (332 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 332 ^ 2 < r ∧ r + 2 < (332 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_333 (hp : Nat.Prime 333) (hq : Nat.Prime (333 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 333 ^ 2 < r ∧ r + 2 < (333 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_334 (hp : Nat.Prime 334) (hq : Nat.Prime (334 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 334 ^ 2 < r ∧ r + 2 < (334 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_335 (hp : Nat.Prime 335) (hq : Nat.Prime (335 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 335 ^ 2 < r ∧ r + 2 < (335 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_336 (hp : Nat.Prime 336) (hq : Nat.Prime (336 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 336 ^ 2 < r ∧ r + 2 < (336 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_337 (hp : Nat.Prime 337) (hq : Nat.Prime (337 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 337 ^ 2 < r ∧ r + 2 < (337 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_338 (hp : Nat.Prime 338) (hq : Nat.Prime (338 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 338 ^ 2 < r ∧ r + 2 < (338 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_339 (hp : Nat.Prime 339) (hq : Nat.Prime (339 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 339 ^ 2 < r ∧ r + 2 < (339 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_340 (hp : Nat.Prime 340) (hq : Nat.Prime (340 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 340 ^ 2 < r ∧ r + 2 < (340 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_341 (hp : Nat.Prime 341) (hq : Nat.Prime (341 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 341 ^ 2 < r ∧ r + 2 < (341 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_342 (hp : Nat.Prime 342) (hq : Nat.Prime (342 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 342 ^ 2 < r ∧ r + 2 < (342 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_343 (hp : Nat.Prime 343) (hq : Nat.Prime (343 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 343 ^ 2 < r ∧ r + 2 < (343 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_344 (hp : Nat.Prime 344) (hq : Nat.Prime (344 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 344 ^ 2 < r ∧ r + 2 < (344 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_345 (hp : Nat.Prime 345) (hq : Nat.Prime (345 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 345 ^ 2 < r ∧ r + 2 < (345 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_346 (hp : Nat.Prime 346) (hq : Nat.Prime (346 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 346 ^ 2 < r ∧ r + 2 < (346 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_347 (hp : Nat.Prime 347) (hq : Nat.Prime (347 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 347 ^ 2 < r ∧ r + 2 < (347 + 2) ^ 2 :=
  ⟨120689, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (hp : Nat.Prime 348) (hq : Nat.Prime (348 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 348 ^ 2 < r ∧ r + 2 < (348 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_349 (hp : Nat.Prime 349) (hq : Nat.Prime (349 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 349 ^ 2 < r ∧ r + 2 < (349 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_350 (hp : Nat.Prime 350) (hq : Nat.Prime (350 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 350 ^ 2 < r ∧ r + 2 < (350 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_351 (hp : Nat.Prime 351) (hq : Nat.Prime (351 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 351 ^ 2 < r ∧ r + 2 < (351 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_352 (hp : Nat.Prime 352) (hq : Nat.Prime (352 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 352 ^ 2 < r ∧ r + 2 < (352 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_353 (hp : Nat.Prime 353) (hq : Nat.Prime (353 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 353 ^ 2 < r ∧ r + 2 < (353 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_354 (hp : Nat.Prime 354) (hq : Nat.Prime (354 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 354 ^ 2 < r ∧ r + 2 < (354 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_355 (hp : Nat.Prime 355) (hq : Nat.Prime (355 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 355 ^ 2 < r ∧ r + 2 < (355 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_356 (hp : Nat.Prime 356) (hq : Nat.Prime (356 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 356 ^ 2 < r ∧ r + 2 < (356 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_357 (hp : Nat.Prime 357) (hq : Nat.Prime (357 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 357 ^ 2 < r ∧ r + 2 < (357 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_358 (hp : Nat.Prime 358) (hq : Nat.Prime (358 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 358 ^ 2 < r ∧ r + 2 < (358 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_359 (hp : Nat.Prime 359) (hq : Nat.Prime (359 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 359 ^ 2 < r ∧ r + 2 < (359 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_360 (hp : Nat.Prime 360) (hq : Nat.Prime (360 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 360 ^ 2 < r ∧ r + 2 < (360 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_361 (hp : Nat.Prime 361) (hq : Nat.Prime (361 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 361 ^ 2 < r ∧ r + 2 < (361 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_362 (hp : Nat.Prime 362) (hq : Nat.Prime (362 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 362 ^ 2 < r ∧ r + 2 < (362 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_363 (hp : Nat.Prime 363) (hq : Nat.Prime (363 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 363 ^ 2 < r ∧ r + 2 < (363 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_364 (hp : Nat.Prime 364) (hq : Nat.Prime (364 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 364 ^ 2 < r ∧ r + 2 < (364 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_365 (hp : Nat.Prime 365) (hq : Nat.Prime (365 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 365 ^ 2 < r ∧ r + 2 < (365 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_366 (hp : Nat.Prime 366) (hq : Nat.Prime (366 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 366 ^ 2 < r ∧ r + 2 < (366 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_367 (hp : Nat.Prime 367) (hq : Nat.Prime (367 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 367 ^ 2 < r ∧ r + 2 < (367 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_368 (hp : Nat.Prime 368) (hq : Nat.Prime (368 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 368 ^ 2 < r ∧ r + 2 < (368 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_369 (hp : Nat.Prime 369) (hq : Nat.Prime (369 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 369 ^ 2 < r ∧ r + 2 < (369 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_370 (hp : Nat.Prime 370) (hq : Nat.Prime (370 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 370 ^ 2 < r ∧ r + 2 < (370 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_371 (hp : Nat.Prime 371) (hq : Nat.Prime (371 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 371 ^ 2 < r ∧ r + 2 < (371 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_372 (hp : Nat.Prime 372) (hq : Nat.Prime (372 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 372 ^ 2 < r ∧ r + 2 < (372 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_373 (hp : Nat.Prime 373) (hq : Nat.Prime (373 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 373 ^ 2 < r ∧ r + 2 < (373 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_374 (hp : Nat.Prime 374) (hq : Nat.Prime (374 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 374 ^ 2 < r ∧ r + 2 < (374 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_375 (hp : Nat.Prime 375) (hq : Nat.Prime (375 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 375 ^ 2 < r ∧ r + 2 < (375 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_376 (hp : Nat.Prime 376) (hq : Nat.Prime (376 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 376 ^ 2 < r ∧ r + 2 < (376 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_377 (hp : Nat.Prime 377) (hq : Nat.Prime (377 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 377 ^ 2 < r ∧ r + 2 < (377 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_378 (hp : Nat.Prime 378) (hq : Nat.Prime (378 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 378 ^ 2 < r ∧ r + 2 < (378 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_379 (hp : Nat.Prime 379) (hq : Nat.Prime (379 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 379 ^ 2 < r ∧ r + 2 < (379 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_380 (hp : Nat.Prime 380) (hq : Nat.Prime (380 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 380 ^ 2 < r ∧ r + 2 < (380 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_381 (hp : Nat.Prime 381) (hq : Nat.Prime (381 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 381 ^ 2 < r ∧ r + 2 < (381 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_382 (hp : Nat.Prime 382) (hq : Nat.Prime (382 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 382 ^ 2 < r ∧ r + 2 < (382 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_383 (hp : Nat.Prime 383) (hq : Nat.Prime (383 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 383 ^ 2 < r ∧ r + 2 < (383 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_384 (hp : Nat.Prime 384) (hq : Nat.Prime (384 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 384 ^ 2 < r ∧ r + 2 < (384 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_385 (hp : Nat.Prime 385) (hq : Nat.Prime (385 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 385 ^ 2 < r ∧ r + 2 < (385 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_386 (hp : Nat.Prime 386) (hq : Nat.Prime (386 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 386 ^ 2 < r ∧ r + 2 < (386 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_387 (hp : Nat.Prime 387) (hq : Nat.Prime (387 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 387 ^ 2 < r ∧ r + 2 < (387 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_388 (hp : Nat.Prime 388) (hq : Nat.Prime (388 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 388 ^ 2 < r ∧ r + 2 < (388 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_389 (hp : Nat.Prime 389) (hq : Nat.Prime (389 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 389 ^ 2 < r ∧ r + 2 < (389 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_390 (hp : Nat.Prime 390) (hq : Nat.Prime (390 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 390 ^ 2 < r ∧ r + 2 < (390 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_391 (hp : Nat.Prime 391) (hq : Nat.Prime (391 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 391 ^ 2 < r ∧ r + 2 < (391 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_392 (hp : Nat.Prime 392) (hq : Nat.Prime (392 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 392 ^ 2 < r ∧ r + 2 < (392 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_393 (hp : Nat.Prime 393) (hq : Nat.Prime (393 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 393 ^ 2 < r ∧ r + 2 < (393 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_394 (hp : Nat.Prime 394) (hq : Nat.Prime (394 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 394 ^ 2 < r ∧ r + 2 < (394 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_395 (hp : Nat.Prime 395) (hq : Nat.Prime (395 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 395 ^ 2 < r ∧ r + 2 < (395 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_396 (hp : Nat.Prime 396) (hq : Nat.Prime (396 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 396 ^ 2 < r ∧ r + 2 < (396 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_397 (hp : Nat.Prime 397) (hq : Nat.Prime (397 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 397 ^ 2 < r ∧ r + 2 < (397 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_398 (hp : Nat.Prime 398) (hq : Nat.Prime (398 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 398 ^ 2 < r ∧ r + 2 < (398 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_399 (hp : Nat.Prime 399) (hq : Nat.Prime (399 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 399 ^ 2 < r ∧ r + 2 < (399 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_400 (hp : Nat.Prime 400) (hq : Nat.Prime (400 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 400 ^ 2 < r ∧ r + 2 < (400 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_401 (hp : Nat.Prime 401) (hq : Nat.Prime (401 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 401 ^ 2 < r ∧ r + 2 < (401 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_402 (hp : Nat.Prime 402) (hq : Nat.Prime (402 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 402 ^ 2 < r ∧ r + 2 < (402 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_403 (hp : Nat.Prime 403) (hq : Nat.Prime (403 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 403 ^ 2 < r ∧ r + 2 < (403 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_404 (hp : Nat.Prime 404) (hq : Nat.Prime (404 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 404 ^ 2 < r ∧ r + 2 < (404 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : Nat.Prime 405) (hq : Nat.Prime (405 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 405 ^ 2 < r ∧ r + 2 < (405 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_406 (hp : Nat.Prime 406) (hq : Nat.Prime (406 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 406 ^ 2 < r ∧ r + 2 < (406 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_407 (hp : Nat.Prime 407) (hq : Nat.Prime (407 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 407 ^ 2 < r ∧ r + 2 < (407 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_408 (hp : Nat.Prime 408) (hq : Nat.Prime (408 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 408 ^ 2 < r ∧ r + 2 < (408 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_409 (hp : Nat.Prime 409) (hq : Nat.Prime (409 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 409 ^ 2 < r ∧ r + 2 < (409 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_410 (hp : Nat.Prime 410) (hq : Nat.Prime (410 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 410 ^ 2 < r ∧ r + 2 < (410 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : Nat.Prime 411) (hq : Nat.Prime (411 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 411 ^ 2 < r ∧ r + 2 < (411 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_412 (hp : Nat.Prime 412) (hq : Nat.Prime (412 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 412 ^ 2 < r ∧ r + 2 < (412 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_413 (hp : Nat.Prime 413) (hq : Nat.Prime (413 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 413 ^ 2 < r ∧ r + 2 < (413 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : Nat.Prime 414) (hq : Nat.Prime (414 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 414 ^ 2 < r ∧ r + 2 < (414 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_415 (hp : Nat.Prime 415) (hq : Nat.Prime (415 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 415 ^ 2 < r ∧ r + 2 < (415 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_416 (hp : Nat.Prime 416) (hq : Nat.Prime (416 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 416 ^ 2 < r ∧ r + 2 < (416 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : Nat.Prime 417) (hq : Nat.Prime (417 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 417 ^ 2 < r ∧ r + 2 < (417 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_418 (hp : Nat.Prime 418) (hq : Nat.Prime (418 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 418 ^ 2 < r ∧ r + 2 < (418 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_419 (hp : Nat.Prime 419) (hq : Nat.Prime (419 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 419 ^ 2 < r ∧ r + 2 < (419 + 2) ^ 2 :=
  ⟨175631, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (hp : Nat.Prime 420) (hq : Nat.Prime (420 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 420 ^ 2 < r ∧ r + 2 < (420 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_421 (hp : Nat.Prime 421) (hq : Nat.Prime (421 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 421 ^ 2 < r ∧ r + 2 < (421 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_422 (hp : Nat.Prime 422) (hq : Nat.Prime (422 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 422 ^ 2 < r ∧ r + 2 < (422 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : Nat.Prime 423) (hq : Nat.Prime (423 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 423 ^ 2 < r ∧ r + 2 < (423 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_424 (hp : Nat.Prime 424) (hq : Nat.Prime (424 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 424 ^ 2 < r ∧ r + 2 < (424 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_425 (hp : Nat.Prime 425) (hq : Nat.Prime (425 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 425 ^ 2 < r ∧ r + 2 < (425 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_426 (hp : Nat.Prime 426) (hq : Nat.Prime (426 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 426 ^ 2 < r ∧ r + 2 < (426 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_427 (hp : Nat.Prime 427) (hq : Nat.Prime (427 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 427 ^ 2 < r ∧ r + 2 < (427 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_428 (hp : Nat.Prime 428) (hq : Nat.Prime (428 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 428 ^ 2 < r ∧ r + 2 < (428 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : Nat.Prime 429) (hq : Nat.Prime (429 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 429 ^ 2 < r ∧ r + 2 < (429 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_430 (hp : Nat.Prime 430) (hq : Nat.Prime (430 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 430 ^ 2 < r ∧ r + 2 < (430 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_431 (hp : Nat.Prime 431) (hq : Nat.Prime (431 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 431 ^ 2 < r ∧ r + 2 < (431 + 2) ^ 2 :=
  ⟨185819, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hp : Nat.Prime 432) (hq : Nat.Prime (432 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 432 ^ 2 < r ∧ r + 2 < (432 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_433 (hp : Nat.Prime 433) (hq : Nat.Prime (433 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 433 ^ 2 < r ∧ r + 2 < (433 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_434 (hp : Nat.Prime 434) (hq : Nat.Prime (434 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 434 ^ 2 < r ∧ r + 2 < (434 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_435 (hp : Nat.Prime 435) (hq : Nat.Prime (435 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 435 ^ 2 < r ∧ r + 2 < (435 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_436 (hp : Nat.Prime 436) (hq : Nat.Prime (436 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 436 ^ 2 < r ∧ r + 2 < (436 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_437 (hp : Nat.Prime 437) (hq : Nat.Prime (437 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 437 ^ 2 < r ∧ r + 2 < (437 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : Nat.Prime 438) (hq : Nat.Prime (438 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 438 ^ 2 < r ∧ r + 2 < (438 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_439 (hp : Nat.Prime 439) (hq : Nat.Prime (439 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 439 ^ 2 < r ∧ r + 2 < (439 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_440 (hp : Nat.Prime 440) (hq : Nat.Prime (440 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 440 ^ 2 < r ∧ r + 2 < (440 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : Nat.Prime 441) (hq : Nat.Prime (441 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 441 ^ 2 < r ∧ r + 2 < (441 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_442 (hp : Nat.Prime 442) (hq : Nat.Prime (442 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 442 ^ 2 < r ∧ r + 2 < (442 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_443 (hp : Nat.Prime 443) (hq : Nat.Prime (443 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 443 ^ 2 < r ∧ r + 2 < (443 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_444 (hp : Nat.Prime 444) (hq : Nat.Prime (444 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 444 ^ 2 < r ∧ r + 2 < (444 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_445 (hp : Nat.Prime 445) (hq : Nat.Prime (445 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 445 ^ 2 < r ∧ r + 2 < (445 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_446 (hp : Nat.Prime 446) (hq : Nat.Prime (446 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 446 ^ 2 < r ∧ r + 2 < (446 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_447 (hp : Nat.Prime 447) (hq : Nat.Prime (447 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 447 ^ 2 < r ∧ r + 2 < (447 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_448 (hp : Nat.Prime 448) (hq : Nat.Prime (448 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 448 ^ 2 < r ∧ r + 2 < (448 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_449 (hp : Nat.Prime 449) (hq : Nat.Prime (449 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 449 ^ 2 < r ∧ r + 2 < (449 + 2) ^ 2 :=
  absurd hq (by norm_num)
private theorem exists_450 (hp : Nat.Prime 450) (hq : Nat.Prime (450 + 2)) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ 450 ^ 2 < r ∧ r + 2 < (450 + 2) ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_block_301_320 (p : ℕ) (hlo : 301 ≤ p) (hhi : p ≤ 320) (hp : Nat.Prime p) (hq : Nat.Prime (p + 2)) :
    ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  interval_cases p
  · exact exists_301 hp hq
  · exact exists_302 hp hq
  · exact exists_303 hp hq
  · exact exists_304 hp hq
  · exact exists_305 hp hq
  · exact exists_306 hp hq
  · exact exists_307 hp hq
  · exact exists_308 hp hq
  · exact exists_309 hp hq
  · exact exists_310 hp hq
  · exact exists_311 hp hq
  · exact exists_312 hp hq
  · exact exists_313 hp hq
  · exact exists_314 hp hq
  · exact exists_315 hp hq
  · exact exists_316 hp hq
  · exact exists_317 hp hq
  · exact exists_318 hp hq
  · exact exists_319 hp hq
  · exact exists_320 hp hq
private theorem exists_block_321_340 (p : ℕ) (hlo : 321 ≤ p) (hhi : p ≤ 340) (hp : Nat.Prime p) (hq : Nat.Prime (p + 2)) :
    ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  interval_cases p
  · exact exists_321 hp hq
  · exact exists_322 hp hq
  · exact exists_323 hp hq
  · exact exists_324 hp hq
  · exact exists_325 hp hq
  · exact exists_326 hp hq
  · exact exists_327 hp hq
  · exact exists_328 hp hq
  · exact exists_329 hp hq
  · exact exists_330 hp hq
  · exact exists_331 hp hq
  · exact exists_332 hp hq
  · exact exists_333 hp hq
  · exact exists_334 hp hq
  · exact exists_335 hp hq
  · exact exists_336 hp hq
  · exact exists_337 hp hq
  · exact exists_338 hp hq
  · exact exists_339 hp hq
  · exact exists_340 hp hq
private theorem exists_block_341_360 (p : ℕ) (hlo : 341 ≤ p) (hhi : p ≤ 360) (hp : Nat.Prime p) (hq : Nat.Prime (p + 2)) :
    ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  interval_cases p
  · exact exists_341 hp hq
  · exact exists_342 hp hq
  · exact exists_343 hp hq
  · exact exists_344 hp hq
  · exact exists_345 hp hq
  · exact exists_346 hp hq
  · exact exists_347 hp hq
  · exact exists_348 hp hq
  · exact exists_349 hp hq
  · exact exists_350 hp hq
  · exact exists_351 hp hq
  · exact exists_352 hp hq
  · exact exists_353 hp hq
  · exact exists_354 hp hq
  · exact exists_355 hp hq
  · exact exists_356 hp hq
  · exact exists_357 hp hq
  · exact exists_358 hp hq
  · exact exists_359 hp hq
  · exact exists_360 hp hq
private theorem exists_block_361_380 (p : ℕ) (hlo : 361 ≤ p) (hhi : p ≤ 380) (hp : Nat.Prime p) (hq : Nat.Prime (p + 2)) :
    ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  interval_cases p
  · exact exists_361 hp hq
  · exact exists_362 hp hq
  · exact exists_363 hp hq
  · exact exists_364 hp hq
  · exact exists_365 hp hq
  · exact exists_366 hp hq
  · exact exists_367 hp hq
  · exact exists_368 hp hq
  · exact exists_369 hp hq
  · exact exists_370 hp hq
  · exact exists_371 hp hq
  · exact exists_372 hp hq
  · exact exists_373 hp hq
  · exact exists_374 hp hq
  · exact exists_375 hp hq
  · exact exists_376 hp hq
  · exact exists_377 hp hq
  · exact exists_378 hp hq
  · exact exists_379 hp hq
  · exact exists_380 hp hq
private theorem exists_block_381_400 (p : ℕ) (hlo : 381 ≤ p) (hhi : p ≤ 400) (hp : Nat.Prime p) (hq : Nat.Prime (p + 2)) :
    ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  interval_cases p
  · exact exists_381 hp hq
  · exact exists_382 hp hq
  · exact exists_383 hp hq
  · exact exists_384 hp hq
  · exact exists_385 hp hq
  · exact exists_386 hp hq
  · exact exists_387 hp hq
  · exact exists_388 hp hq
  · exact exists_389 hp hq
  · exact exists_390 hp hq
  · exact exists_391 hp hq
  · exact exists_392 hp hq
  · exact exists_393 hp hq
  · exact exists_394 hp hq
  · exact exists_395 hp hq
  · exact exists_396 hp hq
  · exact exists_397 hp hq
  · exact exists_398 hp hq
  · exact exists_399 hp hq
  · exact exists_400 hp hq
private theorem exists_block_401_420 (p : ℕ) (hlo : 401 ≤ p) (hhi : p ≤ 420) (hp : Nat.Prime p) (hq : Nat.Prime (p + 2)) :
    ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  interval_cases p
  · exact exists_401 hp hq
  · exact exists_402 hp hq
  · exact exists_403 hp hq
  · exact exists_404 hp hq
  · exact exists_405 hp hq
  · exact exists_406 hp hq
  · exact exists_407 hp hq
  · exact exists_408 hp hq
  · exact exists_409 hp hq
  · exact exists_410 hp hq
  · exact exists_411 hp hq
  · exact exists_412 hp hq
  · exact exists_413 hp hq
  · exact exists_414 hp hq
  · exact exists_415 hp hq
  · exact exists_416 hp hq
  · exact exists_417 hp hq
  · exact exists_418 hp hq
  · exact exists_419 hp hq
  · exact exists_420 hp hq
private theorem exists_block_421_440 (p : ℕ) (hlo : 421 ≤ p) (hhi : p ≤ 440) (hp : Nat.Prime p) (hq : Nat.Prime (p + 2)) :
    ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  interval_cases p
  · exact exists_421 hp hq
  · exact exists_422 hp hq
  · exact exists_423 hp hq
  · exact exists_424 hp hq
  · exact exists_425 hp hq
  · exact exists_426 hp hq
  · exact exists_427 hp hq
  · exact exists_428 hp hq
  · exact exists_429 hp hq
  · exact exists_430 hp hq
  · exact exists_431 hp hq
  · exact exists_432 hp hq
  · exact exists_433 hp hq
  · exact exists_434 hp hq
  · exact exists_435 hp hq
  · exact exists_436 hp hq
  · exact exists_437 hp hq
  · exact exists_438 hp hq
  · exact exists_439 hp hq
  · exact exists_440 hp hq
private theorem exists_block_441_450 (p : ℕ) (hlo : 441 ≤ p) (hhi : p ≤ 450) (hp : Nat.Prime p) (hq : Nat.Prime (p + 2)) :
    ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  interval_cases p
  · exact exists_441 hp hq
  · exact exists_442 hp hq
  · exact exists_443 hp hq
  · exact exists_444 hp hq
  · exact exists_445 hp hq
  · exact exists_446 hp hq
  · exact exists_447 hp hq
  · exact exists_448 hp hq
  · exact exists_449 hp hq
  · exact exists_450 hp hq

private theorem exists_of_range (p : ℕ) (hn : 300 < p) (hN : p ≤ 450) (hp : Nat.Prime p) (hq : Nat.Prime (p + 2)) :
    ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  rcases Nat.lt_or_ge p 321 with h321 | h321
  · exact exists_block_301_320 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) hp hq
  rcases Nat.lt_or_ge p 341 with h341 | h341
  · exact exists_block_321_340 p h321 (Nat.lt_succ_iff.mp h341) hp hq
  rcases Nat.lt_or_ge p 361 with h361 | h361
  · exact exists_block_341_360 p h341 (Nat.lt_succ_iff.mp h361) hp hq
  rcases Nat.lt_or_ge p 381 with h381 | h381
  · exact exists_block_361_380 p h361 (Nat.lt_succ_iff.mp h381) hp hq
  rcases Nat.lt_or_ge p 401 with h401 | h401
  · exact exists_block_381_400 p h381 (Nat.lt_succ_iff.mp h401) hp hq
  rcases Nat.lt_or_ge p 421 with h421 | h421
  · exact exists_block_401_420 p h401 (Nat.lt_succ_iff.mp h421) hp hq
  rcases Nat.lt_or_ge p 441 with h441 | h441
  · exact exists_block_421_440 p h421 (Nat.lt_succ_iff.mp h441) hp hq
  exact exists_block_441_450 p h441 hN hp hq

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 450 → Nat.Prime p → Nat.Prime (p + 2) → ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2

def H2 : Prop :=
  ∀ p : ℕ, 450 < p → p.Prime → (p + 2).Prime → ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2

theorem H1_holds : H1 := by
  intro p hn hN hp hq
  exact exists_of_range p hn hN hp hq

theorem main : H1 → H2 → OMA.R_oeis_a079629_R1.H2 := by
  intro h1 h2 p hl hp hq
  rcases Nat.lt_or_ge 450 p with h | h
  · exact h2 p h hp hq
  · exact h1 p hl h hp hq

end OMA.R_oeis_a079629_R1_H2_R1
