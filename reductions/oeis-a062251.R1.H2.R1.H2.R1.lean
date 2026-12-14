import OMAReductions.R_oeis_a062251_R1_H2_R1
import Mathlib

/-
  Every n with 250 < n ≤ 400 has primes p, q with p + 1 = n(q + 1).
  The leftover is every n > 400.
-/

namespace OMA.R_oeis_a062251_R1_H2_R1_H2_R1

private theorem exists_251 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 251 * (q + 1) :=
  ⟨3011, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 252 * (q + 1) :=
  ⟨1511, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 253 * (q + 1) :=
  ⟨3541, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 254 * (q + 1) :=
  ⟨761, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 255 * (q + 1) :=
  ⟨1019, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 256 * (q + 1) :=
  ⟨3583, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 257 * (q + 1) :=
  ⟨3083, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 258 * (q + 1) :=
  ⟨773, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 259 * (q + 1) :=
  ⟨1553, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 260 * (q + 1) :=
  ⟨1039, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 261 * (q + 1) :=
  ⟨2087, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 262 * (q + 1) :=
  ⟨1571, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 263 * (q + 1) :=
  ⟨1051, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 264 * (q + 1) :=
  ⟨1583, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 265 * (q + 1) :=
  ⟨3709, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_266 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 266 * (q + 1) :=
  ⟨797, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 267 * (q + 1) :=
  ⟨1601, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 268 * (q + 1) :=
  ⟨1607, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 269 * (q + 1) :=
  ⟨1613, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 270 * (q + 1) :=
  ⟨809, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 271 * (q + 1) :=
  ⟨3251, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 272 * (q + 1) :=
  ⟨1087, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 273 * (q + 1) :=
  ⟨1091, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 274 * (q + 1) :=
  ⟨821, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 275 * (q + 1) :=
  ⟨3299, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 276 * (q + 1) :=
  ⟨827, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 277 * (q + 1) :=
  ⟨3323, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 278 * (q + 1) :=
  ⟨1667, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 279 * (q + 1) :=
  ⟨3347, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 280 * (q + 1) :=
  ⟨839, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 281 * (q + 1) :=
  ⟨1123, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 282 * (q + 1) :=
  ⟨3947, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 283 * (q + 1) :=
  ⟨1697, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 284 * (q + 1) :=
  ⟨3407, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 285 * (q + 1) :=
  ⟨1709, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 286 * (q + 1) :=
  ⟨857, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 287 * (q + 1) :=
  ⟨1721, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 288 * (q + 1) :=
  ⟨863, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 289 * (q + 1) :=
  ⟨1733, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_290 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 290 * (q + 1) :=
  ⟨6959, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 291 * (q + 1) :=
  ⟨1163, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 292 * (q + 1) :=
  ⟨5839, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 293 * (q + 1) :=
  ⟨1171, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 294 * (q + 1) :=
  ⟨881, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 295 * (q + 1) :=
  ⟨3539, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 296 * (q + 1) :=
  ⟨887, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 297 * (q + 1) :=
  ⟨1187, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 298 * (q + 1) :=
  ⟨1787, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 299 * (q + 1) :=
  ⟨5381, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 300 * (q + 1) :=
  ⟨2399, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_301 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 301 * (q + 1) :=
  ⟨5417, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 302 * (q + 1) :=
  ⟨1811, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 303 * (q + 1) :=
  ⟨2423, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 304 * (q + 1) :=
  ⟨911, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 305 * (q + 1) :=
  ⟨3659, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 306 * (q + 1) :=
  ⟨1223, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 307 * (q + 1) :=
  ⟨4297, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 308 * (q + 1) :=
  ⟨1231, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 309 * (q + 1) :=
  ⟨9887, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 310 * (q + 1) :=
  ⟨929, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 311 * (q + 1) :=
  ⟨22391, 71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 312 * (q + 1) :=
  ⟨1871, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 313 * (q + 1) :=
  ⟨1877, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 314 * (q + 1) :=
  ⟨941, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 315 * (q + 1) :=
  ⟨1259, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 316 * (q + 1) :=
  ⟨947, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 317 * (q + 1) :=
  ⟨1901, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 318 * (q + 1) :=
  ⟨953, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 319 * (q + 1) :=
  ⟨1913, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 320 * (q + 1) :=
  ⟨1279, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 321 * (q + 1) :=
  ⟨1283, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 322 * (q + 1) :=
  ⟨1931, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 323 * (q + 1) :=
  ⟨1291, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 324 * (q + 1) :=
  ⟨971, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 325 * (q + 1) :=
  ⟨1949, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 326 * (q + 1) :=
  ⟨977, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 327 * (q + 1) :=
  ⟨1307, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 328 * (q + 1) :=
  ⟨983, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 329 * (q + 1) :=
  ⟨1973, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 330 * (q + 1) :=
  ⟨1319, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 331 * (q + 1) :=
  ⟨2647, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 332 * (q + 1) :=
  ⟨1327, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 333 * (q + 1) :=
  ⟨1997, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 334 * (q + 1) :=
  ⟨2003, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 335 * (q + 1) :=
  ⟨4019, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 336 * (q + 1) :=
  ⟨2687, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 337 * (q + 1) :=
  ⟨8087, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 338 * (q + 1) :=
  ⟨1013, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 339 * (q + 1) :=
  ⟨2711, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 340 * (q + 1) :=
  ⟨1019, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 341 * (q + 1) :=
  ⟨4091, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 342 * (q + 1) :=
  ⟨1367, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 343 * (q + 1) :=
  ⟨4801, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 344 * (q + 1) :=
  ⟨1031, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 345 * (q + 1) :=
  ⟨2069, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 346 * (q + 1) :=
  ⟨2767, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 347 * (q + 1) :=
  ⟨2081, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 348 * (q + 1) :=
  ⟨2087, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 349 * (q + 1) :=
  ⟨2791, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 350 * (q + 1) :=
  ⟨1049, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 351 * (q + 1) :=
  ⟨4211, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 352 * (q + 1) :=
  ⟨2111, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 353 * (q + 1) :=
  ⟨6353, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 354 * (q + 1) :=
  ⟨1061, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 355 * (q + 1) :=
  ⟨2129, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 356 * (q + 1) :=
  ⟨1423, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 357 * (q + 1) :=
  ⟨1427, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 358 * (q + 1) :=
  ⟨5011, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 359 * (q + 1) :=
  ⟨2153, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 360 * (q + 1) :=
  ⟨1439, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 361 * (q + 1) :=
  ⟨2887, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 362 * (q + 1) :=
  ⟨1447, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 363 * (q + 1) :=
  ⟨1451, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 364 * (q + 1) :=
  ⟨1091, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 365 * (q + 1) :=
  ⟨1459, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 366 * (q + 1) :=
  ⟨1097, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 367 * (q + 1) :=
  ⟨8807, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 368 * (q + 1) :=
  ⟨1103, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 369 * (q + 1) :=
  ⟨2213, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 370 * (q + 1) :=
  ⟨1109, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 371 * (q + 1) :=
  ⟨1483, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 372 * (q + 1) :=
  ⟨1487, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 373 * (q + 1) :=
  ⟨2237, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 374 * (q + 1) :=
  ⟨2243, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 375 * (q + 1) :=
  ⟨1499, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 376 * (q + 1) :=
  ⟨11279, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 377 * (q + 1) :=
  ⟨4523, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 378 * (q + 1) :=
  ⟨1511, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 379 * (q + 1) :=
  ⟨2273, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 380 * (q + 1) :=
  ⟨11399, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 381 * (q + 1) :=
  ⟨1523, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 382 * (q + 1) :=
  ⟨4583, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 383 * (q + 1) :=
  ⟨1531, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 384 * (q + 1) :=
  ⟨1151, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 385 * (q + 1) :=
  ⟨2309, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 386 * (q + 1) :=
  ⟨1543, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 387 * (q + 1) :=
  ⟨4643, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 388 * (q + 1) :=
  ⟨1163, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 389 * (q + 1) :=
  ⟨2333, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 390 * (q + 1) :=
  ⟨1559, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 391 * (q + 1) :=
  ⟨4691, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 392 * (q + 1) :=
  ⟨1567, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 393 * (q + 1) :=
  ⟨1571, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 394 * (q + 1) :=
  ⟨1181, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 395 * (q + 1) :=
  ⟨1579, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 396 * (q + 1) :=
  ⟨1187, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 397 * (q + 1) :=
  ⟨2381, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 398 * (q + 1) :=
  ⟨1193, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 399 * (q + 1) :=
  ⟨2393, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 400 * (q + 1) :=
  ⟨2399, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_251_270 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 270) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
  interval_cases n
  · exact exists_251
  · exact exists_252
  · exact exists_253
  · exact exists_254
  · exact exists_255
  · exact exists_256
  · exact exists_257
  · exact exists_258
  · exact exists_259
  · exact exists_260
  · exact exists_261
  · exact exists_262
  · exact exists_263
  · exact exists_264
  · exact exists_265
  · exact exists_266
  · exact exists_267
  · exact exists_268
  · exact exists_269
  · exact exists_270
private theorem exists_block_271_290 (n : ℕ) (hlo : 271 ≤ n) (hhi : n ≤ 290) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
  interval_cases n
  · exact exists_271
  · exact exists_272
  · exact exists_273
  · exact exists_274
  · exact exists_275
  · exact exists_276
  · exact exists_277
  · exact exists_278
  · exact exists_279
  · exact exists_280
  · exact exists_281
  · exact exists_282
  · exact exists_283
  · exact exists_284
  · exact exists_285
  · exact exists_286
  · exact exists_287
  · exact exists_288
  · exact exists_289
  · exact exists_290
private theorem exists_block_291_310 (n : ℕ) (hlo : 291 ≤ n) (hhi : n ≤ 310) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
  interval_cases n
  · exact exists_291
  · exact exists_292
  · exact exists_293
  · exact exists_294
  · exact exists_295
  · exact exists_296
  · exact exists_297
  · exact exists_298
  · exact exists_299
  · exact exists_300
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
private theorem exists_block_311_330 (n : ℕ) (hlo : 311 ≤ n) (hhi : n ≤ 330) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
  interval_cases n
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
private theorem exists_block_331_350 (n : ℕ) (hlo : 331 ≤ n) (hhi : n ≤ 350) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
  interval_cases n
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
private theorem exists_block_351_370 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 370) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
private theorem exists_block_391_400 (n : ℕ) (hlo : 391 ≤ n) (hhi : n ≤ 400) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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

private theorem exists_of_range (n : ℕ) (hn : 250 < n) (hN : n ≤ 400) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
  rcases Nat.lt_or_ge n 271 with h271 | h271
  · exact exists_block_251_270 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h271)
  rcases Nat.lt_or_ge n 291 with h291 | h291
  · exact exists_block_271_290 n h271 (Nat.lt_succ_iff.mp h291)
  rcases Nat.lt_or_ge n 311 with h311 | h311
  · exact exists_block_291_310 n h291 (Nat.lt_succ_iff.mp h311)
  rcases Nat.lt_or_ge n 331 with h331 | h331
  · exact exists_block_311_330 n h311 (Nat.lt_succ_iff.mp h331)
  rcases Nat.lt_or_ge n 351 with h351 | h351
  · exact exists_block_331_350 n h331 (Nat.lt_succ_iff.mp h351)
  rcases Nat.lt_or_ge n 371 with h371 | h371
  · exact exists_block_351_370 n h351 (Nat.lt_succ_iff.mp h371)
  rcases Nat.lt_or_ge n 391 with h391 | h391
  · exact exists_block_371_390 n h371 (Nat.lt_succ_iff.mp h391)
  exact exists_block_391_400 n h391 hN

def H1 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 400 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1)

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → 1 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a062251_R1_H2_R1.H2 := by
  intro h1 h2 n hn h1n
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h h1n
  · exact h1 n hn h

end OMA.R_oeis_a062251_R1_H2_R1_H2_R1
