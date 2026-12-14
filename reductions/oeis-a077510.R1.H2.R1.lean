import OMAReductions.R_oeis_a077510_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 has a prime q with n < q ≤ n + π(n).
  The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a077510_R1_H2_R1

private theorem exists_301 :
    5 < 301 → ∃ q : ℕ, q.Prime ∧ 301 < q ∧ q ≤ 301 + Nat.primeCounting 301 := by
  intro
  have hpi : Nat.primeCounting 301 = 62 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_302 :
    5 < 302 → ∃ q : ℕ, q.Prime ∧ 302 < q ∧ q ≤ 302 + Nat.primeCounting 302 := by
  intro
  have hpi : Nat.primeCounting 302 = 62 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_303 :
    5 < 303 → ∃ q : ℕ, q.Prime ∧ 303 < q ∧ q ≤ 303 + Nat.primeCounting 303 := by
  intro
  have hpi : Nat.primeCounting 303 = 62 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_304 :
    5 < 304 → ∃ q : ℕ, q.Prime ∧ 304 < q ∧ q ≤ 304 + Nat.primeCounting 304 := by
  intro
  have hpi : Nat.primeCounting 304 = 62 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_305 :
    5 < 305 → ∃ q : ℕ, q.Prime ∧ 305 < q ∧ q ≤ 305 + Nat.primeCounting 305 := by
  intro
  have hpi : Nat.primeCounting 305 = 62 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_306 :
    5 < 306 → ∃ q : ℕ, q.Prime ∧ 306 < q ∧ q ≤ 306 + Nat.primeCounting 306 := by
  intro
  have hpi : Nat.primeCounting 306 = 62 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_307 :
    5 < 307 → ∃ q : ℕ, q.Prime ∧ 307 < q ∧ q ≤ 307 + Nat.primeCounting 307 := by
  intro
  have hpi : Nat.primeCounting 307 = 63 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨311, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_308 :
    5 < 308 → ∃ q : ℕ, q.Prime ∧ 308 < q ∧ q ≤ 308 + Nat.primeCounting 308 := by
  intro
  have hpi : Nat.primeCounting 308 = 63 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨311, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_309 :
    5 < 309 → ∃ q : ℕ, q.Prime ∧ 309 < q ∧ q ≤ 309 + Nat.primeCounting 309 := by
  intro
  have hpi : Nat.primeCounting 309 = 63 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨311, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_310 :
    5 < 310 → ∃ q : ℕ, q.Prime ∧ 310 < q ∧ q ≤ 310 + Nat.primeCounting 310 := by
  intro
  have hpi : Nat.primeCounting 310 = 63 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨311, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_311 :
    5 < 311 → ∃ q : ℕ, q.Prime ∧ 311 < q ∧ q ≤ 311 + Nat.primeCounting 311 := by
  intro
  have hpi : Nat.primeCounting 311 = 64 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨313, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_312 :
    5 < 312 → ∃ q : ℕ, q.Prime ∧ 312 < q ∧ q ≤ 312 + Nat.primeCounting 312 := by
  intro
  have hpi : Nat.primeCounting 312 = 64 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨313, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_313 :
    5 < 313 → ∃ q : ℕ, q.Prime ∧ 313 < q ∧ q ≤ 313 + Nat.primeCounting 313 := by
  intro
  have hpi : Nat.primeCounting 313 = 65 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨317, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_314 :
    5 < 314 → ∃ q : ℕ, q.Prime ∧ 314 < q ∧ q ≤ 314 + Nat.primeCounting 314 := by
  intro
  have hpi : Nat.primeCounting 314 = 65 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨317, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_315 :
    5 < 315 → ∃ q : ℕ, q.Prime ∧ 315 < q ∧ q ≤ 315 + Nat.primeCounting 315 := by
  intro
  have hpi : Nat.primeCounting 315 = 65 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨317, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_316 :
    5 < 316 → ∃ q : ℕ, q.Prime ∧ 316 < q ∧ q ≤ 316 + Nat.primeCounting 316 := by
  intro
  have hpi : Nat.primeCounting 316 = 65 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨317, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_317 :
    5 < 317 → ∃ q : ℕ, q.Prime ∧ 317 < q ∧ q ≤ 317 + Nat.primeCounting 317 := by
  intro
  have hpi : Nat.primeCounting 317 = 66 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_318 :
    5 < 318 → ∃ q : ℕ, q.Prime ∧ 318 < q ∧ q ≤ 318 + Nat.primeCounting 318 := by
  intro
  have hpi : Nat.primeCounting 318 = 66 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_319 :
    5 < 319 → ∃ q : ℕ, q.Prime ∧ 319 < q ∧ q ≤ 319 + Nat.primeCounting 319 := by
  intro
  have hpi : Nat.primeCounting 319 = 66 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_320 :
    5 < 320 → ∃ q : ℕ, q.Prime ∧ 320 < q ∧ q ≤ 320 + Nat.primeCounting 320 := by
  intro
  have hpi : Nat.primeCounting 320 = 66 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_321 :
    5 < 321 → ∃ q : ℕ, q.Prime ∧ 321 < q ∧ q ≤ 321 + Nat.primeCounting 321 := by
  intro
  have hpi : Nat.primeCounting 321 = 66 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_322 :
    5 < 322 → ∃ q : ℕ, q.Prime ∧ 322 < q ∧ q ≤ 322 + Nat.primeCounting 322 := by
  intro
  have hpi : Nat.primeCounting 322 = 66 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_323 :
    5 < 323 → ∃ q : ℕ, q.Prime ∧ 323 < q ∧ q ≤ 323 + Nat.primeCounting 323 := by
  intro
  have hpi : Nat.primeCounting 323 = 66 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_324 :
    5 < 324 → ∃ q : ℕ, q.Prime ∧ 324 < q ∧ q ≤ 324 + Nat.primeCounting 324 := by
  intro
  have hpi : Nat.primeCounting 324 = 66 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_325 :
    5 < 325 → ∃ q : ℕ, q.Prime ∧ 325 < q ∧ q ≤ 325 + Nat.primeCounting 325 := by
  intro
  have hpi : Nat.primeCounting 325 = 66 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_326 :
    5 < 326 → ∃ q : ℕ, q.Prime ∧ 326 < q ∧ q ≤ 326 + Nat.primeCounting 326 := by
  intro
  have hpi : Nat.primeCounting 326 = 66 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_327 :
    5 < 327 → ∃ q : ℕ, q.Prime ∧ 327 < q ∧ q ≤ 327 + Nat.primeCounting 327 := by
  intro
  have hpi : Nat.primeCounting 327 = 66 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_328 :
    5 < 328 → ∃ q : ℕ, q.Prime ∧ 328 < q ∧ q ≤ 328 + Nat.primeCounting 328 := by
  intro
  have hpi : Nat.primeCounting 328 = 66 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_329 :
    5 < 329 → ∃ q : ℕ, q.Prime ∧ 329 < q ∧ q ≤ 329 + Nat.primeCounting 329 := by
  intro
  have hpi : Nat.primeCounting 329 = 66 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_330 :
    5 < 330 → ∃ q : ℕ, q.Prime ∧ 330 < q ∧ q ≤ 330 + Nat.primeCounting 330 := by
  intro
  have hpi : Nat.primeCounting 330 = 66 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_331 :
    5 < 331 → ∃ q : ℕ, q.Prime ∧ 331 < q ∧ q ≤ 331 + Nat.primeCounting 331 := by
  intro
  have hpi : Nat.primeCounting 331 = 67 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨337, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_332 :
    5 < 332 → ∃ q : ℕ, q.Prime ∧ 332 < q ∧ q ≤ 332 + Nat.primeCounting 332 := by
  intro
  have hpi : Nat.primeCounting 332 = 67 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨337, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_333 :
    5 < 333 → ∃ q : ℕ, q.Prime ∧ 333 < q ∧ q ≤ 333 + Nat.primeCounting 333 := by
  intro
  have hpi : Nat.primeCounting 333 = 67 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨337, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_334 :
    5 < 334 → ∃ q : ℕ, q.Prime ∧ 334 < q ∧ q ≤ 334 + Nat.primeCounting 334 := by
  intro
  have hpi : Nat.primeCounting 334 = 67 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨337, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_335 :
    5 < 335 → ∃ q : ℕ, q.Prime ∧ 335 < q ∧ q ≤ 335 + Nat.primeCounting 335 := by
  intro
  have hpi : Nat.primeCounting 335 = 67 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨337, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_336 :
    5 < 336 → ∃ q : ℕ, q.Prime ∧ 336 < q ∧ q ≤ 336 + Nat.primeCounting 336 := by
  intro
  have hpi : Nat.primeCounting 336 = 67 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨337, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_337 :
    5 < 337 → ∃ q : ℕ, q.Prime ∧ 337 < q ∧ q ≤ 337 + Nat.primeCounting 337 := by
  intro
  have hpi : Nat.primeCounting 337 = 68 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_338 :
    5 < 338 → ∃ q : ℕ, q.Prime ∧ 338 < q ∧ q ≤ 338 + Nat.primeCounting 338 := by
  intro
  have hpi : Nat.primeCounting 338 = 68 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_339 :
    5 < 339 → ∃ q : ℕ, q.Prime ∧ 339 < q ∧ q ≤ 339 + Nat.primeCounting 339 := by
  intro
  have hpi : Nat.primeCounting 339 = 68 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_340 :
    5 < 340 → ∃ q : ℕ, q.Prime ∧ 340 < q ∧ q ≤ 340 + Nat.primeCounting 340 := by
  intro
  have hpi : Nat.primeCounting 340 = 68 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_341 :
    5 < 341 → ∃ q : ℕ, q.Prime ∧ 341 < q ∧ q ≤ 341 + Nat.primeCounting 341 := by
  intro
  have hpi : Nat.primeCounting 341 = 68 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_342 :
    5 < 342 → ∃ q : ℕ, q.Prime ∧ 342 < q ∧ q ≤ 342 + Nat.primeCounting 342 := by
  intro
  have hpi : Nat.primeCounting 342 = 68 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_343 :
    5 < 343 → ∃ q : ℕ, q.Prime ∧ 343 < q ∧ q ≤ 343 + Nat.primeCounting 343 := by
  intro
  have hpi : Nat.primeCounting 343 = 68 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_344 :
    5 < 344 → ∃ q : ℕ, q.Prime ∧ 344 < q ∧ q ≤ 344 + Nat.primeCounting 344 := by
  intro
  have hpi : Nat.primeCounting 344 = 68 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_345 :
    5 < 345 → ∃ q : ℕ, q.Prime ∧ 345 < q ∧ q ≤ 345 + Nat.primeCounting 345 := by
  intro
  have hpi : Nat.primeCounting 345 = 68 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_346 :
    5 < 346 → ∃ q : ℕ, q.Prime ∧ 346 < q ∧ q ≤ 346 + Nat.primeCounting 346 := by
  intro
  have hpi : Nat.primeCounting 346 = 68 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_347 :
    5 < 347 → ∃ q : ℕ, q.Prime ∧ 347 < q ∧ q ≤ 347 + Nat.primeCounting 347 := by
  intro
  have hpi : Nat.primeCounting 347 = 69 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨349, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_348 :
    5 < 348 → ∃ q : ℕ, q.Prime ∧ 348 < q ∧ q ≤ 348 + Nat.primeCounting 348 := by
  intro
  have hpi : Nat.primeCounting 348 = 69 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨349, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_349 :
    5 < 349 → ∃ q : ℕ, q.Prime ∧ 349 < q ∧ q ≤ 349 + Nat.primeCounting 349 := by
  intro
  have hpi : Nat.primeCounting 349 = 70 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨353, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_350 :
    5 < 350 → ∃ q : ℕ, q.Prime ∧ 350 < q ∧ q ≤ 350 + Nat.primeCounting 350 := by
  intro
  have hpi : Nat.primeCounting 350 = 70 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨353, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_351 :
    5 < 351 → ∃ q : ℕ, q.Prime ∧ 351 < q ∧ q ≤ 351 + Nat.primeCounting 351 := by
  intro
  have hpi : Nat.primeCounting 351 = 70 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨353, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_352 :
    5 < 352 → ∃ q : ℕ, q.Prime ∧ 352 < q ∧ q ≤ 352 + Nat.primeCounting 352 := by
  intro
  have hpi : Nat.primeCounting 352 = 70 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨353, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_353 :
    5 < 353 → ∃ q : ℕ, q.Prime ∧ 353 < q ∧ q ≤ 353 + Nat.primeCounting 353 := by
  intro
  have hpi : Nat.primeCounting 353 = 71 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨359, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_354 :
    5 < 354 → ∃ q : ℕ, q.Prime ∧ 354 < q ∧ q ≤ 354 + Nat.primeCounting 354 := by
  intro
  have hpi : Nat.primeCounting 354 = 71 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨359, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_355 :
    5 < 355 → ∃ q : ℕ, q.Prime ∧ 355 < q ∧ q ≤ 355 + Nat.primeCounting 355 := by
  intro
  have hpi : Nat.primeCounting 355 = 71 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨359, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_356 :
    5 < 356 → ∃ q : ℕ, q.Prime ∧ 356 < q ∧ q ≤ 356 + Nat.primeCounting 356 := by
  intro
  have hpi : Nat.primeCounting 356 = 71 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨359, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_357 :
    5 < 357 → ∃ q : ℕ, q.Prime ∧ 357 < q ∧ q ≤ 357 + Nat.primeCounting 357 := by
  intro
  have hpi : Nat.primeCounting 357 = 71 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨359, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_358 :
    5 < 358 → ∃ q : ℕ, q.Prime ∧ 358 < q ∧ q ≤ 358 + Nat.primeCounting 358 := by
  intro
  have hpi : Nat.primeCounting 358 = 71 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨359, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_359 :
    5 < 359 → ∃ q : ℕ, q.Prime ∧ 359 < q ∧ q ≤ 359 + Nat.primeCounting 359 := by
  intro
  have hpi : Nat.primeCounting 359 = 72 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨367, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_360 :
    5 < 360 → ∃ q : ℕ, q.Prime ∧ 360 < q ∧ q ≤ 360 + Nat.primeCounting 360 := by
  intro
  have hpi : Nat.primeCounting 360 = 72 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨367, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_361 :
    5 < 361 → ∃ q : ℕ, q.Prime ∧ 361 < q ∧ q ≤ 361 + Nat.primeCounting 361 := by
  intro
  have hpi : Nat.primeCounting 361 = 72 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨367, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_362 :
    5 < 362 → ∃ q : ℕ, q.Prime ∧ 362 < q ∧ q ≤ 362 + Nat.primeCounting 362 := by
  intro
  have hpi : Nat.primeCounting 362 = 72 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨367, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_363 :
    5 < 363 → ∃ q : ℕ, q.Prime ∧ 363 < q ∧ q ≤ 363 + Nat.primeCounting 363 := by
  intro
  have hpi : Nat.primeCounting 363 = 72 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨367, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_364 :
    5 < 364 → ∃ q : ℕ, q.Prime ∧ 364 < q ∧ q ≤ 364 + Nat.primeCounting 364 := by
  intro
  have hpi : Nat.primeCounting 364 = 72 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨367, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_365 :
    5 < 365 → ∃ q : ℕ, q.Prime ∧ 365 < q ∧ q ≤ 365 + Nat.primeCounting 365 := by
  intro
  have hpi : Nat.primeCounting 365 = 72 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨367, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_366 :
    5 < 366 → ∃ q : ℕ, q.Prime ∧ 366 < q ∧ q ≤ 366 + Nat.primeCounting 366 := by
  intro
  have hpi : Nat.primeCounting 366 = 72 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨367, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_367 :
    5 < 367 → ∃ q : ℕ, q.Prime ∧ 367 < q ∧ q ≤ 367 + Nat.primeCounting 367 := by
  intro
  have hpi : Nat.primeCounting 367 = 73 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨373, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_368 :
    5 < 368 → ∃ q : ℕ, q.Prime ∧ 368 < q ∧ q ≤ 368 + Nat.primeCounting 368 := by
  intro
  have hpi : Nat.primeCounting 368 = 73 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨373, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_369 :
    5 < 369 → ∃ q : ℕ, q.Prime ∧ 369 < q ∧ q ≤ 369 + Nat.primeCounting 369 := by
  intro
  have hpi : Nat.primeCounting 369 = 73 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨373, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_370 :
    5 < 370 → ∃ q : ℕ, q.Prime ∧ 370 < q ∧ q ≤ 370 + Nat.primeCounting 370 := by
  intro
  have hpi : Nat.primeCounting 370 = 73 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨373, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_371 :
    5 < 371 → ∃ q : ℕ, q.Prime ∧ 371 < q ∧ q ≤ 371 + Nat.primeCounting 371 := by
  intro
  have hpi : Nat.primeCounting 371 = 73 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨373, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_372 :
    5 < 372 → ∃ q : ℕ, q.Prime ∧ 372 < q ∧ q ≤ 372 + Nat.primeCounting 372 := by
  intro
  have hpi : Nat.primeCounting 372 = 73 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨373, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_373 :
    5 < 373 → ∃ q : ℕ, q.Prime ∧ 373 < q ∧ q ≤ 373 + Nat.primeCounting 373 := by
  intro
  have hpi : Nat.primeCounting 373 = 74 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨379, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_374 :
    5 < 374 → ∃ q : ℕ, q.Prime ∧ 374 < q ∧ q ≤ 374 + Nat.primeCounting 374 := by
  intro
  have hpi : Nat.primeCounting 374 = 74 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨379, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_375 :
    5 < 375 → ∃ q : ℕ, q.Prime ∧ 375 < q ∧ q ≤ 375 + Nat.primeCounting 375 := by
  intro
  have hpi : Nat.primeCounting 375 = 74 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨379, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_376 :
    5 < 376 → ∃ q : ℕ, q.Prime ∧ 376 < q ∧ q ≤ 376 + Nat.primeCounting 376 := by
  intro
  have hpi : Nat.primeCounting 376 = 74 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨379, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_377 :
    5 < 377 → ∃ q : ℕ, q.Prime ∧ 377 < q ∧ q ≤ 377 + Nat.primeCounting 377 := by
  intro
  have hpi : Nat.primeCounting 377 = 74 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨379, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_378 :
    5 < 378 → ∃ q : ℕ, q.Prime ∧ 378 < q ∧ q ≤ 378 + Nat.primeCounting 378 := by
  intro
  have hpi : Nat.primeCounting 378 = 74 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨379, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_379 :
    5 < 379 → ∃ q : ℕ, q.Prime ∧ 379 < q ∧ q ≤ 379 + Nat.primeCounting 379 := by
  intro
  have hpi : Nat.primeCounting 379 = 75 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨383, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_380 :
    5 < 380 → ∃ q : ℕ, q.Prime ∧ 380 < q ∧ q ≤ 380 + Nat.primeCounting 380 := by
  intro
  have hpi : Nat.primeCounting 380 = 75 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨383, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_381 :
    5 < 381 → ∃ q : ℕ, q.Prime ∧ 381 < q ∧ q ≤ 381 + Nat.primeCounting 381 := by
  intro
  have hpi : Nat.primeCounting 381 = 75 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨383, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_382 :
    5 < 382 → ∃ q : ℕ, q.Prime ∧ 382 < q ∧ q ≤ 382 + Nat.primeCounting 382 := by
  intro
  have hpi : Nat.primeCounting 382 = 75 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨383, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_383 :
    5 < 383 → ∃ q : ℕ, q.Prime ∧ 383 < q ∧ q ≤ 383 + Nat.primeCounting 383 := by
  intro
  have hpi : Nat.primeCounting 383 = 76 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨389, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_384 :
    5 < 384 → ∃ q : ℕ, q.Prime ∧ 384 < q ∧ q ≤ 384 + Nat.primeCounting 384 := by
  intro
  have hpi : Nat.primeCounting 384 = 76 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨389, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_385 :
    5 < 385 → ∃ q : ℕ, q.Prime ∧ 385 < q ∧ q ≤ 385 + Nat.primeCounting 385 := by
  intro
  have hpi : Nat.primeCounting 385 = 76 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨389, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_386 :
    5 < 386 → ∃ q : ℕ, q.Prime ∧ 386 < q ∧ q ≤ 386 + Nat.primeCounting 386 := by
  intro
  have hpi : Nat.primeCounting 386 = 76 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨389, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_387 :
    5 < 387 → ∃ q : ℕ, q.Prime ∧ 387 < q ∧ q ≤ 387 + Nat.primeCounting 387 := by
  intro
  have hpi : Nat.primeCounting 387 = 76 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨389, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_388 :
    5 < 388 → ∃ q : ℕ, q.Prime ∧ 388 < q ∧ q ≤ 388 + Nat.primeCounting 388 := by
  intro
  have hpi : Nat.primeCounting 388 = 76 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨389, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_389 :
    5 < 389 → ∃ q : ℕ, q.Prime ∧ 389 < q ∧ q ≤ 389 + Nat.primeCounting 389 := by
  intro
  have hpi : Nat.primeCounting 389 = 77 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨397, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_390 :
    5 < 390 → ∃ q : ℕ, q.Prime ∧ 390 < q ∧ q ≤ 390 + Nat.primeCounting 390 := by
  intro
  have hpi : Nat.primeCounting 390 = 77 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨397, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_391 :
    5 < 391 → ∃ q : ℕ, q.Prime ∧ 391 < q ∧ q ≤ 391 + Nat.primeCounting 391 := by
  intro
  have hpi : Nat.primeCounting 391 = 77 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨397, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_392 :
    5 < 392 → ∃ q : ℕ, q.Prime ∧ 392 < q ∧ q ≤ 392 + Nat.primeCounting 392 := by
  intro
  have hpi : Nat.primeCounting 392 = 77 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨397, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_393 :
    5 < 393 → ∃ q : ℕ, q.Prime ∧ 393 < q ∧ q ≤ 393 + Nat.primeCounting 393 := by
  intro
  have hpi : Nat.primeCounting 393 = 77 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨397, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_394 :
    5 < 394 → ∃ q : ℕ, q.Prime ∧ 394 < q ∧ q ≤ 394 + Nat.primeCounting 394 := by
  intro
  have hpi : Nat.primeCounting 394 = 77 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨397, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_395 :
    5 < 395 → ∃ q : ℕ, q.Prime ∧ 395 < q ∧ q ≤ 395 + Nat.primeCounting 395 := by
  intro
  have hpi : Nat.primeCounting 395 = 77 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨397, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_396 :
    5 < 396 → ∃ q : ℕ, q.Prime ∧ 396 < q ∧ q ≤ 396 + Nat.primeCounting 396 := by
  intro
  have hpi : Nat.primeCounting 396 = 77 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨397, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_397 :
    5 < 397 → ∃ q : ℕ, q.Prime ∧ 397 < q ∧ q ≤ 397 + Nat.primeCounting 397 := by
  intro
  have hpi : Nat.primeCounting 397 = 78 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨401, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_398 :
    5 < 398 → ∃ q : ℕ, q.Prime ∧ 398 < q ∧ q ≤ 398 + Nat.primeCounting 398 := by
  intro
  have hpi : Nat.primeCounting 398 = 78 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨401, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_399 :
    5 < 399 → ∃ q : ℕ, q.Prime ∧ 399 < q ∧ q ≤ 399 + Nat.primeCounting 399 := by
  intro
  have hpi : Nat.primeCounting 399 = 78 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨401, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_400 :
    5 < 400 → ∃ q : ℕ, q.Prime ∧ 400 < q ∧ q ≤ 400 + Nat.primeCounting 400 := by
  intro
  have hpi : Nat.primeCounting 400 = 78 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨401, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_401 :
    5 < 401 → ∃ q : ℕ, q.Prime ∧ 401 < q ∧ q ≤ 401 + Nat.primeCounting 401 := by
  intro
  have hpi : Nat.primeCounting 401 = 79 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨409, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_402 :
    5 < 402 → ∃ q : ℕ, q.Prime ∧ 402 < q ∧ q ≤ 402 + Nat.primeCounting 402 := by
  intro
  have hpi : Nat.primeCounting 402 = 79 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨409, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_403 :
    5 < 403 → ∃ q : ℕ, q.Prime ∧ 403 < q ∧ q ≤ 403 + Nat.primeCounting 403 := by
  intro
  have hpi : Nat.primeCounting 403 = 79 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨409, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_404 :
    5 < 404 → ∃ q : ℕ, q.Prime ∧ 404 < q ∧ q ≤ 404 + Nat.primeCounting 404 := by
  intro
  have hpi : Nat.primeCounting 404 = 79 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨409, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_405 :
    5 < 405 → ∃ q : ℕ, q.Prime ∧ 405 < q ∧ q ≤ 405 + Nat.primeCounting 405 := by
  intro
  have hpi : Nat.primeCounting 405 = 79 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨409, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_406 :
    5 < 406 → ∃ q : ℕ, q.Prime ∧ 406 < q ∧ q ≤ 406 + Nat.primeCounting 406 := by
  intro
  have hpi : Nat.primeCounting 406 = 79 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨409, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_407 :
    5 < 407 → ∃ q : ℕ, q.Prime ∧ 407 < q ∧ q ≤ 407 + Nat.primeCounting 407 := by
  intro
  have hpi : Nat.primeCounting 407 = 79 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨409, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_408 :
    5 < 408 → ∃ q : ℕ, q.Prime ∧ 408 < q ∧ q ≤ 408 + Nat.primeCounting 408 := by
  intro
  have hpi : Nat.primeCounting 408 = 79 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨409, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_409 :
    5 < 409 → ∃ q : ℕ, q.Prime ∧ 409 < q ∧ q ≤ 409 + Nat.primeCounting 409 := by
  intro
  have hpi : Nat.primeCounting 409 = 80 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_410 :
    5 < 410 → ∃ q : ℕ, q.Prime ∧ 410 < q ∧ q ≤ 410 + Nat.primeCounting 410 := by
  intro
  have hpi : Nat.primeCounting 410 = 80 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_411 :
    5 < 411 → ∃ q : ℕ, q.Prime ∧ 411 < q ∧ q ≤ 411 + Nat.primeCounting 411 := by
  intro
  have hpi : Nat.primeCounting 411 = 80 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_412 :
    5 < 412 → ∃ q : ℕ, q.Prime ∧ 412 < q ∧ q ≤ 412 + Nat.primeCounting 412 := by
  intro
  have hpi : Nat.primeCounting 412 = 80 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_413 :
    5 < 413 → ∃ q : ℕ, q.Prime ∧ 413 < q ∧ q ≤ 413 + Nat.primeCounting 413 := by
  intro
  have hpi : Nat.primeCounting 413 = 80 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_414 :
    5 < 414 → ∃ q : ℕ, q.Prime ∧ 414 < q ∧ q ≤ 414 + Nat.primeCounting 414 := by
  intro
  have hpi : Nat.primeCounting 414 = 80 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_415 :
    5 < 415 → ∃ q : ℕ, q.Prime ∧ 415 < q ∧ q ≤ 415 + Nat.primeCounting 415 := by
  intro
  have hpi : Nat.primeCounting 415 = 80 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_416 :
    5 < 416 → ∃ q : ℕ, q.Prime ∧ 416 < q ∧ q ≤ 416 + Nat.primeCounting 416 := by
  intro
  have hpi : Nat.primeCounting 416 = 80 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_417 :
    5 < 417 → ∃ q : ℕ, q.Prime ∧ 417 < q ∧ q ≤ 417 + Nat.primeCounting 417 := by
  intro
  have hpi : Nat.primeCounting 417 = 80 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_418 :
    5 < 418 → ∃ q : ℕ, q.Prime ∧ 418 < q ∧ q ≤ 418 + Nat.primeCounting 418 := by
  intro
  have hpi : Nat.primeCounting 418 = 80 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_419 :
    5 < 419 → ∃ q : ℕ, q.Prime ∧ 419 < q ∧ q ≤ 419 + Nat.primeCounting 419 := by
  intro
  have hpi : Nat.primeCounting 419 = 81 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨421, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_420 :
    5 < 420 → ∃ q : ℕ, q.Prime ∧ 420 < q ∧ q ≤ 420 + Nat.primeCounting 420 := by
  intro
  have hpi : Nat.primeCounting 420 = 81 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨421, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_421 :
    5 < 421 → ∃ q : ℕ, q.Prime ∧ 421 < q ∧ q ≤ 421 + Nat.primeCounting 421 := by
  intro
  have hpi : Nat.primeCounting 421 = 82 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_422 :
    5 < 422 → ∃ q : ℕ, q.Prime ∧ 422 < q ∧ q ≤ 422 + Nat.primeCounting 422 := by
  intro
  have hpi : Nat.primeCounting 422 = 82 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_423 :
    5 < 423 → ∃ q : ℕ, q.Prime ∧ 423 < q ∧ q ≤ 423 + Nat.primeCounting 423 := by
  intro
  have hpi : Nat.primeCounting 423 = 82 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_424 :
    5 < 424 → ∃ q : ℕ, q.Prime ∧ 424 < q ∧ q ≤ 424 + Nat.primeCounting 424 := by
  intro
  have hpi : Nat.primeCounting 424 = 82 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_425 :
    5 < 425 → ∃ q : ℕ, q.Prime ∧ 425 < q ∧ q ≤ 425 + Nat.primeCounting 425 := by
  intro
  have hpi : Nat.primeCounting 425 = 82 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_426 :
    5 < 426 → ∃ q : ℕ, q.Prime ∧ 426 < q ∧ q ≤ 426 + Nat.primeCounting 426 := by
  intro
  have hpi : Nat.primeCounting 426 = 82 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_427 :
    5 < 427 → ∃ q : ℕ, q.Prime ∧ 427 < q ∧ q ≤ 427 + Nat.primeCounting 427 := by
  intro
  have hpi : Nat.primeCounting 427 = 82 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_428 :
    5 < 428 → ∃ q : ℕ, q.Prime ∧ 428 < q ∧ q ≤ 428 + Nat.primeCounting 428 := by
  intro
  have hpi : Nat.primeCounting 428 = 82 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_429 :
    5 < 429 → ∃ q : ℕ, q.Prime ∧ 429 < q ∧ q ≤ 429 + Nat.primeCounting 429 := by
  intro
  have hpi : Nat.primeCounting 429 = 82 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_430 :
    5 < 430 → ∃ q : ℕ, q.Prime ∧ 430 < q ∧ q ≤ 430 + Nat.primeCounting 430 := by
  intro
  have hpi : Nat.primeCounting 430 = 82 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_431 :
    5 < 431 → ∃ q : ℕ, q.Prime ∧ 431 < q ∧ q ≤ 431 + Nat.primeCounting 431 := by
  intro
  have hpi : Nat.primeCounting 431 = 83 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨433, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_432 :
    5 < 432 → ∃ q : ℕ, q.Prime ∧ 432 < q ∧ q ≤ 432 + Nat.primeCounting 432 := by
  intro
  have hpi : Nat.primeCounting 432 = 83 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨433, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_433 :
    5 < 433 → ∃ q : ℕ, q.Prime ∧ 433 < q ∧ q ≤ 433 + Nat.primeCounting 433 := by
  intro
  have hpi : Nat.primeCounting 433 = 84 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨439, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_434 :
    5 < 434 → ∃ q : ℕ, q.Prime ∧ 434 < q ∧ q ≤ 434 + Nat.primeCounting 434 := by
  intro
  have hpi : Nat.primeCounting 434 = 84 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨439, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_435 :
    5 < 435 → ∃ q : ℕ, q.Prime ∧ 435 < q ∧ q ≤ 435 + Nat.primeCounting 435 := by
  intro
  have hpi : Nat.primeCounting 435 = 84 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨439, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_436 :
    5 < 436 → ∃ q : ℕ, q.Prime ∧ 436 < q ∧ q ≤ 436 + Nat.primeCounting 436 := by
  intro
  have hpi : Nat.primeCounting 436 = 84 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨439, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_437 :
    5 < 437 → ∃ q : ℕ, q.Prime ∧ 437 < q ∧ q ≤ 437 + Nat.primeCounting 437 := by
  intro
  have hpi : Nat.primeCounting 437 = 84 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨439, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_438 :
    5 < 438 → ∃ q : ℕ, q.Prime ∧ 438 < q ∧ q ≤ 438 + Nat.primeCounting 438 := by
  intro
  have hpi : Nat.primeCounting 438 = 84 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨439, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_439 :
    5 < 439 → ∃ q : ℕ, q.Prime ∧ 439 < q ∧ q ≤ 439 + Nat.primeCounting 439 := by
  intro
  have hpi : Nat.primeCounting 439 = 85 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨443, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_440 :
    5 < 440 → ∃ q : ℕ, q.Prime ∧ 440 < q ∧ q ≤ 440 + Nat.primeCounting 440 := by
  intro
  have hpi : Nat.primeCounting 440 = 85 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨443, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_441 :
    5 < 441 → ∃ q : ℕ, q.Prime ∧ 441 < q ∧ q ≤ 441 + Nat.primeCounting 441 := by
  intro
  have hpi : Nat.primeCounting 441 = 85 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨443, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_442 :
    5 < 442 → ∃ q : ℕ, q.Prime ∧ 442 < q ∧ q ≤ 442 + Nat.primeCounting 442 := by
  intro
  have hpi : Nat.primeCounting 442 = 85 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨443, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_443 :
    5 < 443 → ∃ q : ℕ, q.Prime ∧ 443 < q ∧ q ≤ 443 + Nat.primeCounting 443 := by
  intro
  have hpi : Nat.primeCounting 443 = 86 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨449, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_444 :
    5 < 444 → ∃ q : ℕ, q.Prime ∧ 444 < q ∧ q ≤ 444 + Nat.primeCounting 444 := by
  intro
  have hpi : Nat.primeCounting 444 = 86 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨449, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_445 :
    5 < 445 → ∃ q : ℕ, q.Prime ∧ 445 < q ∧ q ≤ 445 + Nat.primeCounting 445 := by
  intro
  have hpi : Nat.primeCounting 445 = 86 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨449, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_446 :
    5 < 446 → ∃ q : ℕ, q.Prime ∧ 446 < q ∧ q ≤ 446 + Nat.primeCounting 446 := by
  intro
  have hpi : Nat.primeCounting 446 = 86 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨449, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_447 :
    5 < 447 → ∃ q : ℕ, q.Prime ∧ 447 < q ∧ q ≤ 447 + Nat.primeCounting 447 := by
  intro
  have hpi : Nat.primeCounting 447 = 86 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨449, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_448 :
    5 < 448 → ∃ q : ℕ, q.Prime ∧ 448 < q ∧ q ≤ 448 + Nat.primeCounting 448 := by
  intro
  have hpi : Nat.primeCounting 448 = 86 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨449, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_449 :
    5 < 449 → ∃ q : ℕ, q.Prime ∧ 449 < q ∧ q ≤ 449 + Nat.primeCounting 449 := by
  intro
  have hpi : Nat.primeCounting 449 = 87 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨457, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide
private theorem exists_450 :
    5 < 450 → ∃ q : ℕ, q.Prime ∧ 450 < q ∧ q ≤ 450 + Nat.primeCounting 450 := by
  intro
  have hpi : Nat.primeCounting 450 = 87 := by
    set_option maxRecDepth 1000000 in
    decide
  refine ⟨457, by norm_num, by decide, ?_⟩
  rw [hpi]
  decide

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    5 < n → ∃ q : ℕ, q.Prime ∧ n < q ∧ q ≤ n + Nat.primeCounting n := by
  interval_cases n
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) :
    5 < n → ∃ q : ℕ, q.Prime ∧ n < q ∧ q ≤ n + Nat.primeCounting n := by
  interval_cases n
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) :
    5 < n → ∃ q : ℕ, q.Prime ∧ n < q ∧ q ≤ n + Nat.primeCounting n := by
  interval_cases n
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) :
    5 < n → ∃ q : ℕ, q.Prime ∧ n < q ∧ q ≤ n + Nat.primeCounting n := by
  interval_cases n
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
  · exact exists_378
  · exact exists_379
  · exact exists_380
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) :
    5 < n → ∃ q : ℕ, q.Prime ∧ n < q ∧ q ≤ n + Nat.primeCounting n := by
  interval_cases n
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
  · exact exists_398
  · exact exists_399
  · exact exists_400
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) :
    5 < n → ∃ q : ℕ, q.Prime ∧ n < q ∧ q ≤ n + Nat.primeCounting n := by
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
    5 < n → ∃ q : ℕ, q.Prime ∧ n < q ∧ q ≤ n + Nat.primeCounting n := by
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
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) :
    5 < n → ∃ q : ℕ, q.Prime ∧ n < q ∧ q ≤ n + Nat.primeCounting n := by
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) :
    5 < n → ∃ q : ℕ, q.Prime ∧ n < q ∧ q ≤ n + Nat.primeCounting n := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321)
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341)
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361)
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381)
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401)
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421)
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441)
  exact exists_block_441_450 n hcut441 hhi

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 450 →
    (5 < k → ∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ k + Nat.primeCounting k)

def H2 : Prop :=
  ∀ k : ℕ, 450 < k →
    (5 < k → ∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ k + Nat.primeCounting k)

theorem H1_holds : H1 := by
  intro k hn hN
  exact exists_of_range k hn hN

theorem main : H1 → H2 → OMA.R_oeis_a077510_R1.H2 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge 450 k with h | h
  · exact h2 k h
  · exact h1 k hk h

end OMA.R_oeis_a077510_R1_H2_R1
