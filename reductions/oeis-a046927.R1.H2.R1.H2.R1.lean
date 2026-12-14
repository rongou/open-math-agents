import OMAReductions.R_oeis_a046927_R1_H2_R1
import Mathlib

/-!
Every odd `n` with `226 < n ≤ 376` is `p + 2 * q` for primes `p` and `q`
with `n + 2 * p` or `n + 2 * q` prime. The tail stays split at `550`.
-/

namespace OMA.R_oeis_a046927_R1_H2_R1_H2_R1

private theorem exists_227 (ho : Odd 227) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 227 = p + 2 * q →
      ¬ Nat.Prime (227 + 2 * p) ∧ ¬ Nat.Prime (227 + 2 * q) := by
  intro h
  have h := h 223 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_228 (ho : Odd 228) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 228 = p + 2 * q →
      ¬ Nat.Prime (228 + 2 * p) ∧ ¬ Nat.Prime (228 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_229 (ho : Odd 229) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 229 = p + 2 * q →
      ¬ Nat.Prime (229 + 2 * p) ∧ ¬ Nat.Prime (229 + 2 * q) := by
  intro h
  have h := h 167 31 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_230 (ho : Odd 230) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 230 = p + 2 * q →
      ¬ Nat.Prime (230 + 2 * p) ∧ ¬ Nat.Prime (230 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_231 (ho : Odd 231) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 231 = p + 2 * q →
      ¬ Nat.Prime (231 + 2 * p) ∧ ¬ Nat.Prime (231 + 2 * q) := by
  intro h
  have h := h 193 19 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_232 (ho : Odd 232) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 232 = p + 2 * q →
      ¬ Nat.Prime (232 + 2 * p) ∧ ¬ Nat.Prime (232 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_233 (ho : Odd 233) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 233 = p + 2 * q →
      ¬ Nat.Prime (233 + 2 * p) ∧ ¬ Nat.Prime (233 + 2 * q) := by
  intro h
  have h := h 229 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_234 (ho : Odd 234) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 234 = p + 2 * q →
      ¬ Nat.Prime (234 + 2 * p) ∧ ¬ Nat.Prime (234 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_235 (ho : Odd 235) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 235 = p + 2 * q →
      ¬ Nat.Prime (235 + 2 * p) ∧ ¬ Nat.Prime (235 + 2 * q) := by
  intro h
  have h := h 229 3 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_236 (ho : Odd 236) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 236 = p + 2 * q →
      ¬ Nat.Prime (236 + 2 * p) ∧ ¬ Nat.Prime (236 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_237 (ho : Odd 237) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 237 = p + 2 * q →
      ¬ Nat.Prime (237 + 2 * p) ∧ ¬ Nat.Prime (237 + 2 * q) := by
  intro h
  have h := h 233 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_238 (ho : Odd 238) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 238 = p + 2 * q →
      ¬ Nat.Prime (238 + 2 * p) ∧ ¬ Nat.Prime (238 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_239 (ho : Odd 239) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 239 = p + 2 * q →
      ¬ Nat.Prime (239 + 2 * p) ∧ ¬ Nat.Prime (239 + 2 * q) := by
  intro h
  have h := h 181 29 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_240 (ho : Odd 240) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 240 = p + 2 * q →
      ¬ Nat.Prime (240 + 2 * p) ∧ ¬ Nat.Prime (240 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_241 (ho : Odd 241) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 241 = p + 2 * q →
      ¬ Nat.Prime (241 + 2 * p) ∧ ¬ Nat.Prime (241 + 2 * q) := by
  intro h
  have h := h 179 31 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_242 (ho : Odd 242) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 242 = p + 2 * q →
      ¬ Nat.Prime (242 + 2 * p) ∧ ¬ Nat.Prime (242 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_243 (ho : Odd 243) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 243 = p + 2 * q →
      ¬ Nat.Prime (243 + 2 * p) ∧ ¬ Nat.Prime (243 + 2 * q) := by
  intro h
  have h := h 233 5 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_244 (ho : Odd 244) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 244 = p + 2 * q →
      ¬ Nat.Prime (244 + 2 * p) ∧ ¬ Nat.Prime (244 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_245 (ho : Odd 245) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 245 = p + 2 * q →
      ¬ Nat.Prime (245 + 2 * p) ∧ ¬ Nat.Prime (245 + 2 * q) := by
  intro h
  have h := h 241 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_246 (ho : Odd 246) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 246 = p + 2 * q →
      ¬ Nat.Prime (246 + 2 * p) ∧ ¬ Nat.Prime (246 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_247 (ho : Odd 247) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 247 = p + 2 * q →
      ¬ Nat.Prime (247 + 2 * p) ∧ ¬ Nat.Prime (247 + 2 * q) := by
  intro h
  have h := h 173 37 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_248 (ho : Odd 248) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 248 = p + 2 * q →
      ¬ Nat.Prime (248 + 2 * p) ∧ ¬ Nat.Prime (248 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_249 (ho : Odd 249) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 249 = p + 2 * q →
      ¬ Nat.Prime (249 + 2 * p) ∧ ¬ Nat.Prime (249 + 2 * q) := by
  intro h
  have h := h 239 5 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_250 (ho : Odd 250) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 250 = p + 2 * q →
      ¬ Nat.Prime (250 + 2 * p) ∧ ¬ Nat.Prime (250 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_251 (ho : Odd 251) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 251 = p + 2 * q →
      ¬ Nat.Prime (251 + 2 * p) ∧ ¬ Nat.Prime (251 + 2 * q) := by
  intro h
  have h := h 241 5 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_252 (ho : Odd 252) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 252 = p + 2 * q →
      ¬ Nat.Prime (252 + 2 * p) ∧ ¬ Nat.Prime (252 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_253 (ho : Odd 253) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 253 = p + 2 * q →
      ¬ Nat.Prime (253 + 2 * p) ∧ ¬ Nat.Prime (253 + 2 * q) := by
  intro h
  have h := h 167 43 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_254 (ho : Odd 254) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 254 = p + 2 * q →
      ¬ Nat.Prime (254 + 2 * p) ∧ ¬ Nat.Prime (254 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_255 (ho : Odd 255) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 255 = p + 2 * q →
      ¬ Nat.Prime (255 + 2 * p) ∧ ¬ Nat.Prime (255 + 2 * q) := by
  intro h
  have h := h 251 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_256 (ho : Odd 256) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 256 = p + 2 * q →
      ¬ Nat.Prime (256 + 2 * p) ∧ ¬ Nat.Prime (256 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_257 (ho : Odd 257) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 257 = p + 2 * q →
      ¬ Nat.Prime (257 + 2 * p) ∧ ¬ Nat.Prime (257 + 2 * q) := by
  intro h
  have h := h 251 3 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_258 (ho : Odd 258) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 258 = p + 2 * q →
      ¬ Nat.Prime (258 + 2 * p) ∧ ¬ Nat.Prime (258 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_259 (ho : Odd 259) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 259 = p + 2 * q →
      ¬ Nat.Prime (259 + 2 * p) ∧ ¬ Nat.Prime (259 + 2 * q) := by
  intro h
  have h := h 197 31 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_260 (ho : Odd 260) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 260 = p + 2 * q →
      ¬ Nat.Prime (260 + 2 * p) ∧ ¬ Nat.Prime (260 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_261 (ho : Odd 261) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 261 = p + 2 * q →
      ¬ Nat.Prime (261 + 2 * p) ∧ ¬ Nat.Prime (261 + 2 * q) := by
  intro h
  have h := h 251 5 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_262 (ho : Odd 262) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 262 = p + 2 * q →
      ¬ Nat.Prime (262 + 2 * p) ∧ ¬ Nat.Prime (262 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_263 (ho : Odd 263) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 263 = p + 2 * q →
      ¬ Nat.Prime (263 + 2 * p) ∧ ¬ Nat.Prime (263 + 2 * q) := by
  intro h
  have h := h 257 3 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_264 (ho : Odd 264) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 264 = p + 2 * q →
      ¬ Nat.Prime (264 + 2 * p) ∧ ¬ Nat.Prime (264 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_265 (ho : Odd 265) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 265 = p + 2 * q →
      ¬ Nat.Prime (265 + 2 * p) ∧ ¬ Nat.Prime (265 + 2 * q) := by
  intro h
  have h := h 239 13 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_266 (ho : Odd 266) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 266 = p + 2 * q →
      ¬ Nat.Prime (266 + 2 * p) ∧ ¬ Nat.Prime (266 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_267 (ho : Odd 267) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 267 = p + 2 * q →
      ¬ Nat.Prime (267 + 2 * p) ∧ ¬ Nat.Prime (267 + 2 * q) := by
  intro h
  have h := h 263 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_268 (ho : Odd 268) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 268 = p + 2 * q →
      ¬ Nat.Prime (268 + 2 * p) ∧ ¬ Nat.Prime (268 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_269 (ho : Odd 269) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 269 = p + 2 * q →
      ¬ Nat.Prime (269 + 2 * p) ∧ ¬ Nat.Prime (269 + 2 * q) := by
  intro h
  have h := h 211 29 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_270 (ho : Odd 270) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 270 = p + 2 * q →
      ¬ Nat.Prime (270 + 2 * p) ∧ ¬ Nat.Prime (270 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_271 (ho : Odd 271) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 271 = p + 2 * q →
      ¬ Nat.Prime (271 + 2 * p) ∧ ¬ Nat.Prime (271 + 2 * q) := by
  intro h
  have h := h 149 61 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_272 (ho : Odd 272) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 272 = p + 2 * q →
      ¬ Nat.Prime (272 + 2 * p) ∧ ¬ Nat.Prime (272 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_273 (ho : Odd 273) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 273 = p + 2 * q →
      ¬ Nat.Prime (273 + 2 * p) ∧ ¬ Nat.Prime (273 + 2 * q) := by
  intro h
  have h := h 269 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_274 (ho : Odd 274) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 274 = p + 2 * q →
      ¬ Nat.Prime (274 + 2 * p) ∧ ¬ Nat.Prime (274 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_275 (ho : Odd 275) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 275 = p + 2 * q →
      ¬ Nat.Prime (275 + 2 * p) ∧ ¬ Nat.Prime (275 + 2 * q) := by
  intro h
  have h := h 269 3 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_276 (ho : Odd 276) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 276 = p + 2 * q →
      ¬ Nat.Prime (276 + 2 * p) ∧ ¬ Nat.Prime (276 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_277 (ho : Odd 277) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 277 = p + 2 * q →
      ¬ Nat.Prime (277 + 2 * p) ∧ ¬ Nat.Prime (277 + 2 * q) := by
  intro h
  have h := h 271 3 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_278 (ho : Odd 278) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 278 = p + 2 * q →
      ¬ Nat.Prime (278 + 2 * p) ∧ ¬ Nat.Prime (278 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_279 (ho : Odd 279) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 279 = p + 2 * q →
      ¬ Nat.Prime (279 + 2 * p) ∧ ¬ Nat.Prime (279 + 2 * q) := by
  intro h
  have h := h 241 19 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_280 (ho : Odd 280) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 280 = p + 2 * q →
      ¬ Nat.Prime (280 + 2 * p) ∧ ¬ Nat.Prime (280 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_281 (ho : Odd 281) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 281 = p + 2 * q →
      ¬ Nat.Prime (281 + 2 * p) ∧ ¬ Nat.Prime (281 + 2 * q) := by
  intro h
  have h := h 271 5 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_282 (ho : Odd 282) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 282 = p + 2 * q →
      ¬ Nat.Prime (282 + 2 * p) ∧ ¬ Nat.Prime (282 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_283 (ho : Odd 283) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 283 = p + 2 * q →
      ¬ Nat.Prime (283 + 2 * p) ∧ ¬ Nat.Prime (283 + 2 * q) := by
  intro h
  have h := h 269 7 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_284 (ho : Odd 284) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 284 = p + 2 * q →
      ¬ Nat.Prime (284 + 2 * p) ∧ ¬ Nat.Prime (284 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_285 (ho : Odd 285) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 285 = p + 2 * q →
      ¬ Nat.Prime (285 + 2 * p) ∧ ¬ Nat.Prime (285 + 2 * q) := by
  intro h
  have h := h 271 7 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_286 (ho : Odd 286) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 286 = p + 2 * q →
      ¬ Nat.Prime (286 + 2 * p) ∧ ¬ Nat.Prime (286 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_287 (ho : Odd 287) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 287 = p + 2 * q →
      ¬ Nat.Prime (287 + 2 * p) ∧ ¬ Nat.Prime (287 + 2 * q) := by
  intro h
  have h := h 283 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_288 (ho : Odd 288) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 288 = p + 2 * q →
      ¬ Nat.Prime (288 + 2 * p) ∧ ¬ Nat.Prime (288 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_289 (ho : Odd 289) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 289 = p + 2 * q →
      ¬ Nat.Prime (289 + 2 * p) ∧ ¬ Nat.Prime (289 + 2 * q) := by
  intro h
  have h := h 227 31 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_290 (ho : Odd 290) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 290 = p + 2 * q →
      ¬ Nat.Prime (290 + 2 * p) ∧ ¬ Nat.Prime (290 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_291 (ho : Odd 291) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 291 = p + 2 * q →
      ¬ Nat.Prime (291 + 2 * p) ∧ ¬ Nat.Prime (291 + 2 * q) := by
  intro h
  have h := h 281 5 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_292 (ho : Odd 292) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 292 = p + 2 * q →
      ¬ Nat.Prime (292 + 2 * p) ∧ ¬ Nat.Prime (292 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_293 (ho : Odd 293) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 293 = p + 2 * q →
      ¬ Nat.Prime (293 + 2 * p) ∧ ¬ Nat.Prime (293 + 2 * q) := by
  intro h
  have h := h 283 5 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_294 (ho : Odd 294) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 294 = p + 2 * q →
      ¬ Nat.Prime (294 + 2 * p) ∧ ¬ Nat.Prime (294 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_295 (ho : Odd 295) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 295 = p + 2 * q →
      ¬ Nat.Prime (295 + 2 * p) ∧ ¬ Nat.Prime (295 + 2 * q) := by
  intro h
  have h := h 281 7 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_296 (ho : Odd 296) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 296 = p + 2 * q →
      ¬ Nat.Prime (296 + 2 * p) ∧ ¬ Nat.Prime (296 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_297 (ho : Odd 297) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 297 = p + 2 * q →
      ¬ Nat.Prime (297 + 2 * p) ∧ ¬ Nat.Prime (297 + 2 * q) := by
  intro h
  have h := h 293 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_298 (ho : Odd 298) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 298 = p + 2 * q →
      ¬ Nat.Prime (298 + 2 * p) ∧ ¬ Nat.Prime (298 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_299 (ho : Odd 299) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 299 = p + 2 * q →
      ¬ Nat.Prime (299 + 2 * p) ∧ ¬ Nat.Prime (299 + 2 * q) := by
  intro h
  have h := h 277 11 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_300 (ho : Odd 300) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 300 = p + 2 * q →
      ¬ Nat.Prime (300 + 2 * p) ∧ ¬ Nat.Prime (300 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_301 (ho : Odd 301) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 301 = p + 2 * q →
      ¬ Nat.Prime (301 + 2 * p) ∧ ¬ Nat.Prime (301 + 2 * q) := by
  intro h
  have h := h 263 19 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_302 (ho : Odd 302) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 302 = p + 2 * q →
      ¬ Nat.Prime (302 + 2 * p) ∧ ¬ Nat.Prime (302 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_303 (ho : Odd 303) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 303 = p + 2 * q →
      ¬ Nat.Prime (303 + 2 * p) ∧ ¬ Nat.Prime (303 + 2 * q) := by
  intro h
  have h := h 293 5 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_304 (ho : Odd 304) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 304 = p + 2 * q →
      ¬ Nat.Prime (304 + 2 * p) ∧ ¬ Nat.Prime (304 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_305 (ho : Odd 305) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 305 = p + 2 * q →
      ¬ Nat.Prime (305 + 2 * p) ∧ ¬ Nat.Prime (305 + 2 * q) := by
  intro h
  have h := h 223 41 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_306 (ho : Odd 306) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 306 = p + 2 * q →
      ¬ Nat.Prime (306 + 2 * p) ∧ ¬ Nat.Prime (306 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_307 (ho : Odd 307) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 307 = p + 2 * q →
      ¬ Nat.Prime (307 + 2 * p) ∧ ¬ Nat.Prime (307 + 2 * q) := by
  intro h
  have h := h 233 37 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_308 (ho : Odd 308) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 308 = p + 2 * q →
      ¬ Nat.Prime (308 + 2 * p) ∧ ¬ Nat.Prime (308 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_309 (ho : Odd 309) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 309 = p + 2 * q →
      ¬ Nat.Prime (309 + 2 * p) ∧ ¬ Nat.Prime (309 + 2 * q) := by
  intro h
  have h := h 271 19 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_310 (ho : Odd 310) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 310 = p + 2 * q →
      ¬ Nat.Prime (310 + 2 * p) ∧ ¬ Nat.Prime (310 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_311 (ho : Odd 311) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 311 = p + 2 * q →
      ¬ Nat.Prime (311 + 2 * p) ∧ ¬ Nat.Prime (311 + 2 * q) := by
  intro h
  have h := h 229 41 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_312 (ho : Odd 312) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 312 = p + 2 * q →
      ¬ Nat.Prime (312 + 2 * p) ∧ ¬ Nat.Prime (312 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_313 (ho : Odd 313) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 313 = p + 2 * q →
      ¬ Nat.Prime (313 + 2 * p) ∧ ¬ Nat.Prime (313 + 2 * q) := by
  intro h
  have h := h 167 73 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_314 (ho : Odd 314) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 314 = p + 2 * q →
      ¬ Nat.Prime (314 + 2 * p) ∧ ¬ Nat.Prime (314 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_315 (ho : Odd 315) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 315 = p + 2 * q →
      ¬ Nat.Prime (315 + 2 * p) ∧ ¬ Nat.Prime (315 + 2 * q) := by
  intro h
  have h := h 311 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_316 (ho : Odd 316) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 316 = p + 2 * q →
      ¬ Nat.Prime (316 + 2 * p) ∧ ¬ Nat.Prime (316 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_317 (ho : Odd 317) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 317 = p + 2 * q →
      ¬ Nat.Prime (317 + 2 * p) ∧ ¬ Nat.Prime (317 + 2 * q) := by
  intro h
  have h := h 283 17 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_318 (ho : Odd 318) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 318 = p + 2 * q →
      ¬ Nat.Prime (318 + 2 * p) ∧ ¬ Nat.Prime (318 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_319 (ho : Odd 319) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 319 = p + 2 * q →
      ¬ Nat.Prime (319 + 2 * p) ∧ ¬ Nat.Prime (319 + 2 * q) := by
  intro h
  have h := h 281 19 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_320 (ho : Odd 320) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 320 = p + 2 * q →
      ¬ Nat.Prime (320 + 2 * p) ∧ ¬ Nat.Prime (320 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_321 (ho : Odd 321) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 321 = p + 2 * q →
      ¬ Nat.Prime (321 + 2 * p) ∧ ¬ Nat.Prime (321 + 2 * q) := by
  intro h
  have h := h 311 5 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_322 (ho : Odd 322) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 322 = p + 2 * q →
      ¬ Nat.Prime (322 + 2 * p) ∧ ¬ Nat.Prime (322 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_323 (ho : Odd 323) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 323 = p + 2 * q →
      ¬ Nat.Prime (323 + 2 * p) ∧ ¬ Nat.Prime (323 + 2 * q) := by
  intro h
  have h := h 277 23 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_324 (ho : Odd 324) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 324 = p + 2 * q →
      ¬ Nat.Prime (324 + 2 * p) ∧ ¬ Nat.Prime (324 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_325 (ho : Odd 325) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 325 = p + 2 * q →
      ¬ Nat.Prime (325 + 2 * p) ∧ ¬ Nat.Prime (325 + 2 * q) := by
  intro h
  have h := h 311 7 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_326 (ho : Odd 326) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 326 = p + 2 * q →
      ¬ Nat.Prime (326 + 2 * p) ∧ ¬ Nat.Prime (326 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_327 (ho : Odd 327) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 327 = p + 2 * q →
      ¬ Nat.Prime (327 + 2 * p) ∧ ¬ Nat.Prime (327 + 2 * q) := by
  intro h
  have h := h 317 5 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_328 (ho : Odd 328) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 328 = p + 2 * q →
      ¬ Nat.Prime (328 + 2 * p) ∧ ¬ Nat.Prime (328 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_329 (ho : Odd 329) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 329 = p + 2 * q →
      ¬ Nat.Prime (329 + 2 * p) ∧ ¬ Nat.Prime (329 + 2 * q) := by
  intro h
  have h := h 211 59 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_330 (ho : Odd 330) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 330 = p + 2 * q →
      ¬ Nat.Prime (330 + 2 * p) ∧ ¬ Nat.Prime (330 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_331 (ho : Odd 331) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 331 = p + 2 * q →
      ¬ Nat.Prime (331 + 2 * p) ∧ ¬ Nat.Prime (331 + 2 * q) := by
  intro h
  have h := h 173 79 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_332 (ho : Odd 332) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 332 = p + 2 * q →
      ¬ Nat.Prime (332 + 2 * p) ∧ ¬ Nat.Prime (332 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_333 (ho : Odd 333) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 333 = p + 2 * q →
      ¬ Nat.Prime (333 + 2 * p) ∧ ¬ Nat.Prime (333 + 2 * q) := by
  intro h
  have h := h 307 13 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_334 (ho : Odd 334) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 334 = p + 2 * q →
      ¬ Nat.Prime (334 + 2 * p) ∧ ¬ Nat.Prime (334 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_335 (ho : Odd 335) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 335 = p + 2 * q →
      ¬ Nat.Prime (335 + 2 * p) ∧ ¬ Nat.Prime (335 + 2 * q) := by
  intro h
  have h := h 331 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_336 (ho : Odd 336) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 336 = p + 2 * q →
      ¬ Nat.Prime (336 + 2 * p) ∧ ¬ Nat.Prime (336 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_337 (ho : Odd 337) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 337 = p + 2 * q →
      ¬ Nat.Prime (337 + 2 * p) ∧ ¬ Nat.Prime (337 + 2 * q) := by
  intro h
  have h := h 263 37 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_338 (ho : Odd 338) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 338 = p + 2 * q →
      ¬ Nat.Prime (338 + 2 * p) ∧ ¬ Nat.Prime (338 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_339 (ho : Odd 339) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 339 = p + 2 * q →
      ¬ Nat.Prime (339 + 2 * p) ∧ ¬ Nat.Prime (339 + 2 * q) := by
  intro h
  have h := h 281 29 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_340 (ho : Odd 340) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 340 = p + 2 * q →
      ¬ Nat.Prime (340 + 2 * p) ∧ ¬ Nat.Prime (340 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_341 (ho : Odd 341) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 341 = p + 2 * q →
      ¬ Nat.Prime (341 + 2 * p) ∧ ¬ Nat.Prime (341 + 2 * q) := by
  intro h
  have h := h 283 29 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_342 (ho : Odd 342) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 342 = p + 2 * q →
      ¬ Nat.Prime (342 + 2 * p) ∧ ¬ Nat.Prime (342 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_343 (ho : Odd 343) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 343 = p + 2 * q →
      ¬ Nat.Prime (343 + 2 * p) ∧ ¬ Nat.Prime (343 + 2 * q) := by
  intro h
  have h := h 337 3 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_344 (ho : Odd 344) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 344 = p + 2 * q →
      ¬ Nat.Prime (344 + 2 * p) ∧ ¬ Nat.Prime (344 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_345 (ho : Odd 345) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 345 = p + 2 * q →
      ¬ Nat.Prime (345 + 2 * p) ∧ ¬ Nat.Prime (345 + 2 * q) := by
  intro h
  have h := h 331 7 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_346 (ho : Odd 346) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 346 = p + 2 * q →
      ¬ Nat.Prime (346 + 2 * p) ∧ ¬ Nat.Prime (346 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_347 (ho : Odd 347) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 347 = p + 2 * q →
      ¬ Nat.Prime (347 + 2 * p) ∧ ¬ Nat.Prime (347 + 2 * q) := by
  intro h
  have h := h 337 5 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_348 (ho : Odd 348) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 348 = p + 2 * q →
      ¬ Nat.Prime (348 + 2 * p) ∧ ¬ Nat.Prime (348 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_349 (ho : Odd 349) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 349 = p + 2 * q →
      ¬ Nat.Prime (349 + 2 * p) ∧ ¬ Nat.Prime (349 + 2 * q) := by
  intro h
  have h := h 311 19 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_350 (ho : Odd 350) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 350 = p + 2 * q →
      ¬ Nat.Prime (350 + 2 * p) ∧ ¬ Nat.Prime (350 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_351 (ho : Odd 351) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 351 = p + 2 * q →
      ¬ Nat.Prime (351 + 2 * p) ∧ ¬ Nat.Prime (351 + 2 * q) := by
  intro h
  have h := h 313 19 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_352 (ho : Odd 352) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 352 = p + 2 * q →
      ¬ Nat.Prime (352 + 2 * p) ∧ ¬ Nat.Prime (352 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_353 (ho : Odd 353) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 353 = p + 2 * q →
      ¬ Nat.Prime (353 + 2 * p) ∧ ¬ Nat.Prime (353 + 2 * q) := by
  intro h
  have h := h 349 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_354 (ho : Odd 354) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 354 = p + 2 * q →
      ¬ Nat.Prime (354 + 2 * p) ∧ ¬ Nat.Prime (354 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_355 (ho : Odd 355) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 355 = p + 2 * q →
      ¬ Nat.Prime (355 + 2 * p) ∧ ¬ Nat.Prime (355 + 2 * q) := by
  intro h
  have h := h 293 31 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_356 (ho : Odd 356) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 356 = p + 2 * q →
      ¬ Nat.Prime (356 + 2 * p) ∧ ¬ Nat.Prime (356 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_357 (ho : Odd 357) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 357 = p + 2 * q →
      ¬ Nat.Prime (357 + 2 * p) ∧ ¬ Nat.Prime (357 + 2 * q) := by
  intro h
  have h := h 353 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_358 (ho : Odd 358) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 358 = p + 2 * q →
      ¬ Nat.Prime (358 + 2 * p) ∧ ¬ Nat.Prime (358 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_359 (ho : Odd 359) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 359 = p + 2 * q →
      ¬ Nat.Prime (359 + 2 * p) ∧ ¬ Nat.Prime (359 + 2 * q) := by
  intro h
  have h := h 337 11 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_360 (ho : Odd 360) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 360 = p + 2 * q →
      ¬ Nat.Prime (360 + 2 * p) ∧ ¬ Nat.Prime (360 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_361 (ho : Odd 361) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 361 = p + 2 * q →
      ¬ Nat.Prime (361 + 2 * p) ∧ ¬ Nat.Prime (361 + 2 * q) := by
  intro h
  have h := h 239 61 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_362 (ho : Odd 362) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 362 = p + 2 * q →
      ¬ Nat.Prime (362 + 2 * p) ∧ ¬ Nat.Prime (362 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_363 (ho : Odd 363) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 363 = p + 2 * q →
      ¬ Nat.Prime (363 + 2 * p) ∧ ¬ Nat.Prime (363 + 2 * q) := by
  intro h
  have h := h 359 2 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_364 (ho : Odd 364) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 364 = p + 2 * q →
      ¬ Nat.Prime (364 + 2 * p) ∧ ¬ Nat.Prime (364 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_365 (ho : Odd 365) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 365 = p + 2 * q →
      ¬ Nat.Prime (365 + 2 * p) ∧ ¬ Nat.Prime (365 + 2 * q) := by
  intro h
  have h := h 271 47 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_366 (ho : Odd 366) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 366 = p + 2 * q →
      ¬ Nat.Prime (366 + 2 * p) ∧ ¬ Nat.Prime (366 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_367 (ho : Odd 367) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 367 = p + 2 * q →
      ¬ Nat.Prime (367 + 2 * p) ∧ ¬ Nat.Prime (367 + 2 * q) := by
  intro h
  have h := h 293 37 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_368 (ho : Odd 368) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 368 = p + 2 * q →
      ¬ Nat.Prime (368 + 2 * p) ∧ ¬ Nat.Prime (368 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_369 (ho : Odd 369) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 369 = p + 2 * q →
      ¬ Nat.Prime (369 + 2 * p) ∧ ¬ Nat.Prime (369 + 2 * q) := by
  intro h
  have h := h 359 5 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_370 (ho : Odd 370) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 370 = p + 2 * q →
      ¬ Nat.Prime (370 + 2 * p) ∧ ¬ Nat.Prime (370 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_371 (ho : Odd 371) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 371 = p + 2 * q →
      ¬ Nat.Prime (371 + 2 * p) ∧ ¬ Nat.Prime (371 + 2 * q) := by
  intro h
  have h := h 349 11 (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (by norm_num)
private theorem exists_372 (ho : Odd 372) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 372 = p + 2 * q →
      ¬ Nat.Prime (372 + 2 * p) ∧ ¬ Nat.Prime (372 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_373 (ho : Odd 373) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 373 = p + 2 * q →
      ¬ Nat.Prime (373 + 2 * p) ∧ ¬ Nat.Prime (373 + 2 * q) := by
  intro h
  have h := h 367 3 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_374 (ho : Odd 374) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 374 = p + 2 * q →
      ¬ Nat.Prime (374 + 2 * p) ∧ ¬ Nat.Prime (374 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_375 (ho : Odd 375) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 375 = p + 2 * q →
      ¬ Nat.Prime (375 + 2 * p) ∧ ¬ Nat.Prime (375 + 2 * q) := by
  intro h
  have h := h 353 11 (by norm_num) (by norm_num) (by norm_num)
  exact h.2 (by norm_num)
private theorem exists_376 (ho : Odd 376) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 376 = p + 2 * q →
      ¬ Nat.Prime (376 + 2 * p) ∧ ¬ Nat.Prime (376 + 2 * q) := by
  exact absurd ho (by decide)
private theorem exists_block_227_246 (n : ℕ) (hlo : 227 ≤ n) (hhi : n ≤ 246) (ho : Odd n) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q →
      ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q) := by
  interval_cases n
  · exact exists_227 ho
  · exact exists_228 ho
  · exact exists_229 ho
  · exact exists_230 ho
  · exact exists_231 ho
  · exact exists_232 ho
  · exact exists_233 ho
  · exact exists_234 ho
  · exact exists_235 ho
  · exact exists_236 ho
  · exact exists_237 ho
  · exact exists_238 ho
  · exact exists_239 ho
  · exact exists_240 ho
  · exact exists_241 ho
  · exact exists_242 ho
  · exact exists_243 ho
  · exact exists_244 ho
  · exact exists_245 ho
  · exact exists_246 ho
private theorem exists_block_247_266 (n : ℕ) (hlo : 247 ≤ n) (hhi : n ≤ 266) (ho : Odd n) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q →
      ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q) := by
  interval_cases n
  · exact exists_247 ho
  · exact exists_248 ho
  · exact exists_249 ho
  · exact exists_250 ho
  · exact exists_251 ho
  · exact exists_252 ho
  · exact exists_253 ho
  · exact exists_254 ho
  · exact exists_255 ho
  · exact exists_256 ho
  · exact exists_257 ho
  · exact exists_258 ho
  · exact exists_259 ho
  · exact exists_260 ho
  · exact exists_261 ho
  · exact exists_262 ho
  · exact exists_263 ho
  · exact exists_264 ho
  · exact exists_265 ho
  · exact exists_266 ho
private theorem exists_block_267_286 (n : ℕ) (hlo : 267 ≤ n) (hhi : n ≤ 286) (ho : Odd n) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q →
      ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q) := by
  interval_cases n
  · exact exists_267 ho
  · exact exists_268 ho
  · exact exists_269 ho
  · exact exists_270 ho
  · exact exists_271 ho
  · exact exists_272 ho
  · exact exists_273 ho
  · exact exists_274 ho
  · exact exists_275 ho
  · exact exists_276 ho
  · exact exists_277 ho
  · exact exists_278 ho
  · exact exists_279 ho
  · exact exists_280 ho
  · exact exists_281 ho
  · exact exists_282 ho
  · exact exists_283 ho
  · exact exists_284 ho
  · exact exists_285 ho
  · exact exists_286 ho
private theorem exists_block_287_306 (n : ℕ) (hlo : 287 ≤ n) (hhi : n ≤ 306) (ho : Odd n) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q →
      ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q) := by
  interval_cases n
  · exact exists_287 ho
  · exact exists_288 ho
  · exact exists_289 ho
  · exact exists_290 ho
  · exact exists_291 ho
  · exact exists_292 ho
  · exact exists_293 ho
  · exact exists_294 ho
  · exact exists_295 ho
  · exact exists_296 ho
  · exact exists_297 ho
  · exact exists_298 ho
  · exact exists_299 ho
  · exact exists_300 ho
  · exact exists_301 ho
  · exact exists_302 ho
  · exact exists_303 ho
  · exact exists_304 ho
  · exact exists_305 ho
  · exact exists_306 ho
private theorem exists_block_307_326 (n : ℕ) (hlo : 307 ≤ n) (hhi : n ≤ 326) (ho : Odd n) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q →
      ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q) := by
  interval_cases n
  · exact exists_307 ho
  · exact exists_308 ho
  · exact exists_309 ho
  · exact exists_310 ho
  · exact exists_311 ho
  · exact exists_312 ho
  · exact exists_313 ho
  · exact exists_314 ho
  · exact exists_315 ho
  · exact exists_316 ho
  · exact exists_317 ho
  · exact exists_318 ho
  · exact exists_319 ho
  · exact exists_320 ho
  · exact exists_321 ho
  · exact exists_322 ho
  · exact exists_323 ho
  · exact exists_324 ho
  · exact exists_325 ho
  · exact exists_326 ho
private theorem exists_block_327_346 (n : ℕ) (hlo : 327 ≤ n) (hhi : n ≤ 346) (ho : Odd n) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q →
      ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q) := by
  interval_cases n
  · exact exists_327 ho
  · exact exists_328 ho
  · exact exists_329 ho
  · exact exists_330 ho
  · exact exists_331 ho
  · exact exists_332 ho
  · exact exists_333 ho
  · exact exists_334 ho
  · exact exists_335 ho
  · exact exists_336 ho
  · exact exists_337 ho
  · exact exists_338 ho
  · exact exists_339 ho
  · exact exists_340 ho
  · exact exists_341 ho
  · exact exists_342 ho
  · exact exists_343 ho
  · exact exists_344 ho
  · exact exists_345 ho
  · exact exists_346 ho
private theorem exists_block_347_366 (n : ℕ) (hlo : 347 ≤ n) (hhi : n ≤ 366) (ho : Odd n) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q →
      ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q) := by
  interval_cases n
  · exact exists_347 ho
  · exact exists_348 ho
  · exact exists_349 ho
  · exact exists_350 ho
  · exact exists_351 ho
  · exact exists_352 ho
  · exact exists_353 ho
  · exact exists_354 ho
  · exact exists_355 ho
  · exact exists_356 ho
  · exact exists_357 ho
  · exact exists_358 ho
  · exact exists_359 ho
  · exact exists_360 ho
  · exact exists_361 ho
  · exact exists_362 ho
  · exact exists_363 ho
  · exact exists_364 ho
  · exact exists_365 ho
  · exact exists_366 ho
private theorem exists_block_367_376 (n : ℕ) (hlo : 367 ≤ n) (hhi : n ≤ 376) (ho : Odd n) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q →
      ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q) := by
  interval_cases n
  · exact exists_367 ho
  · exact exists_368 ho
  · exact exists_369 ho
  · exact exists_370 ho
  · exact exists_371 ho
  · exact exists_372 ho
  · exact exists_373 ho
  · exact exists_374 ho
  · exact exists_375 ho
  · exact exists_376 ho
private theorem finite (n : ℕ) (hn : 226 < n) (hN : n ≤ 376) (ho : Odd n) :
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q →
      ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q) := by
  rcases Nat.lt_or_ge n 247 with h0 | h0
  · exact exists_block_227_246 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h0) ho
  rcases Nat.lt_or_ge n 267 with h1 | h1
  · exact exists_block_247_266 n h0 (Nat.lt_succ_iff.mp h1) ho
  rcases Nat.lt_or_ge n 287 with h2 | h2
  · exact exists_block_267_286 n h1 (Nat.lt_succ_iff.mp h2) ho
  rcases Nat.lt_or_ge n 307 with h3 | h3
  · exact exists_block_287_306 n h2 (Nat.lt_succ_iff.mp h3) ho
  rcases Nat.lt_or_ge n 327 with h4 | h4
  · exact exists_block_307_326 n h3 (Nat.lt_succ_iff.mp h4) ho
  rcases Nat.lt_or_ge n 347 with h5 | h5
  · exact exists_block_327_346 n h4 (Nat.lt_succ_iff.mp h5) ho
  rcases Nat.lt_or_ge n 367 with h6 | h6
  · exact exists_block_347_366 n h5 (Nat.lt_succ_iff.mp h6) ho
  exact exists_block_367_376 n h6 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 376 < n → n ≤ 550 → Odd n →
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q →
      ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q)

def H2 : Prop :=
  ∀ n : ℕ, 550 < n → Odd n →
    ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q →
      ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q)

theorem main : H1 → H2 → OMA.R_oeis_a046927_R1_H2_R1.H2 := by
  intro hmid hrest n hn ho
  by_cases hsmall : n ≤ 376
  · exact finite n hn hsmall ho
  · by_cases hcut : n ≤ 550
    · exact hmid n (by omega) hcut ho
    · exact hrest n (by omega) ho

end OMA.R_oeis_a046927_R1_H2_R1_H2_R1
