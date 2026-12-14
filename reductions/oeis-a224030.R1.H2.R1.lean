import OMAReductions.R_oeis_a224030_R1
import Mathlib

/-
  Every n with 217 < n ≤ 367 has 0 < k < n with 2n + k and 2n^3 + k^3 prime.
  The leftover is every n > 367.
-/

namespace OMA.R_oeis_a224030_R1_H2_R1

private theorem exists_218 : ∃ k : ℕ, 0 < k ∧ k < 218 ∧ Nat.Prime (2 * 218 + k) ∧ Nat.Prime (2 * 218 ^ 3 + k ^ 3) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 : ∃ k : ℕ, 0 < k ∧ k < 219 ∧ Nat.Prime (2 * 219 + k) ∧ Nat.Prime (2 * 219 ^ 3 + k ^ 3) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 : ∃ k : ℕ, 0 < k ∧ k < 220 ∧ Nat.Prime (2 * 220 + k) ∧ Nat.Prime (2 * 220 ^ 3 + k ^ 3) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 : ∃ k : ℕ, 0 < k ∧ k < 221 ∧ Nat.Prime (2 * 221 + k) ∧ Nat.Prime (2 * 221 ^ 3 + k ^ 3) :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 : ∃ k : ℕ, 0 < k ∧ k < 222 ∧ Nat.Prime (2 * 222 + k) ∧ Nat.Prime (2 * 222 ^ 3 + k ^ 3) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 : ∃ k : ℕ, 0 < k ∧ k < 223 ∧ Nat.Prime (2 * 223 + k) ∧ Nat.Prime (2 * 223 ^ 3 + k ^ 3) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 : ∃ k : ℕ, 0 < k ∧ k < 224 ∧ Nat.Prime (2 * 224 + k) ∧ Nat.Prime (2 * 224 ^ 3 + k ^ 3) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 : ∃ k : ℕ, 0 < k ∧ k < 225 ∧ Nat.Prime (2 * 225 + k) ∧ Nat.Prime (2 * 225 ^ 3 + k ^ 3) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_226 : ∃ k : ℕ, 0 < k ∧ k < 226 ∧ Nat.Prime (2 * 226 + k) ∧ Nat.Prime (2 * 226 ^ 3 + k ^ 3) :=
  ⟨105, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 : ∃ k : ℕ, 0 < k ∧ k < 227 ∧ Nat.Prime (2 * 227 + k) ∧ Nat.Prime (2 * 227 ^ 3 + k ^ 3) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 : ∃ k : ℕ, 0 < k ∧ k < 228 ∧ Nat.Prime (2 * 228 + k) ∧ Nat.Prime (2 * 228 ^ 3 + k ^ 3) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 : ∃ k : ℕ, 0 < k ∧ k < 229 ∧ Nat.Prime (2 * 229 + k) ∧ Nat.Prime (2 * 229 ^ 3 + k ^ 3) :=
  ⟨51, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 : ∃ k : ℕ, 0 < k ∧ k < 230 ∧ Nat.Prime (2 * 230 + k) ∧ Nat.Prime (2 * 230 ^ 3 + k ^ 3) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 : ∃ k : ℕ, 0 < k ∧ k < 231 ∧ Nat.Prime (2 * 231 + k) ∧ Nat.Prime (2 * 231 ^ 3 + k ^ 3) :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 : ∃ k : ℕ, 0 < k ∧ k < 232 ∧ Nat.Prime (2 * 232 + k) ∧ Nat.Prime (2 * 232 ^ 3 + k ^ 3) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 : ∃ k : ℕ, 0 < k ∧ k < 233 ∧ Nat.Prime (2 * 233 + k) ∧ Nat.Prime (2 * 233 ^ 3 + k ^ 3) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 : ∃ k : ℕ, 0 < k ∧ k < 234 ∧ Nat.Prime (2 * 234 + k) ∧ Nat.Prime (2 * 234 ^ 3 + k ^ 3) :=
  ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 : ∃ k : ℕ, 0 < k ∧ k < 235 ∧ Nat.Prime (2 * 235 + k) ∧ Nat.Prime (2 * 235 ^ 3 + k ^ 3) :=
  ⟨33, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 : ∃ k : ℕ, 0 < k ∧ k < 236 ∧ Nat.Prime (2 * 236 + k) ∧ Nat.Prime (2 * 236 ^ 3 + k ^ 3) :=
  ⟨121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 : ∃ k : ℕ, 0 < k ∧ k < 237 ∧ Nat.Prime (2 * 237 + k) ∧ Nat.Prime (2 * 237 ^ 3 + k ^ 3) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_238 : ∃ k : ℕ, 0 < k ∧ k < 238 ∧ Nat.Prime (2 * 238 + k) ∧ Nat.Prime (2 * 238 ^ 3 + k ^ 3) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 : ∃ k : ℕ, 0 < k ∧ k < 239 ∧ Nat.Prime (2 * 239 + k) ∧ Nat.Prime (2 * 239 ^ 3 + k ^ 3) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 : ∃ k : ℕ, 0 < k ∧ k < 240 ∧ Nat.Prime (2 * 240 + k) ∧ Nat.Prime (2 * 240 ^ 3 + k ^ 3) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_241 : ∃ k : ℕ, 0 < k ∧ k < 241 ∧ Nat.Prime (2 * 241 + k) ∧ Nat.Prime (2 * 241 ^ 3 + k ^ 3) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 : ∃ k : ℕ, 0 < k ∧ k < 242 ∧ Nat.Prime (2 * 242 + k) ∧ Nat.Prime (2 * 242 ^ 3 + k ^ 3) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 : ∃ k : ℕ, 0 < k ∧ k < 243 ∧ Nat.Prime (2 * 243 + k) ∧ Nat.Prime (2 * 243 ^ 3 + k ^ 3) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 : ∃ k : ℕ, 0 < k ∧ k < 244 ∧ Nat.Prime (2 * 244 + k) ∧ Nat.Prime (2 * 244 ^ 3 + k ^ 3) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 : ∃ k : ℕ, 0 < k ∧ k < 245 ∧ Nat.Prime (2 * 245 + k) ∧ Nat.Prime (2 * 245 ^ 3 + k ^ 3) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 : ∃ k : ℕ, 0 < k ∧ k < 246 ∧ Nat.Prime (2 * 246 + k) ∧ Nat.Prime (2 * 246 ^ 3 + k ^ 3) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 : ∃ k : ℕ, 0 < k ∧ k < 247 ∧ Nat.Prime (2 * 247 + k) ∧ Nat.Prime (2 * 247 ^ 3 + k ^ 3) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 : ∃ k : ℕ, 0 < k ∧ k < 248 ∧ Nat.Prime (2 * 248 + k) ∧ Nat.Prime (2 * 248 ^ 3 + k ^ 3) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 : ∃ k : ℕ, 0 < k ∧ k < 249 ∧ Nat.Prime (2 * 249 + k) ∧ Nat.Prime (2 * 249 ^ 3 + k ^ 3) :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_250 : ∃ k : ℕ, 0 < k ∧ k < 250 ∧ Nat.Prime (2 * 250 + k) ∧ Nat.Prime (2 * 250 ^ 3 + k ^ 3) :=
  ⟨63, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 : ∃ k : ℕ, 0 < k ∧ k < 251 ∧ Nat.Prime (2 * 251 + k) ∧ Nat.Prime (2 * 251 ^ 3 + k ^ 3) :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 : ∃ k : ℕ, 0 < k ∧ k < 252 ∧ Nat.Prime (2 * 252 + k) ∧ Nat.Prime (2 * 252 ^ 3 + k ^ 3) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 : ∃ k : ℕ, 0 < k ∧ k < 253 ∧ Nat.Prime (2 * 253 + k) ∧ Nat.Prime (2 * 253 ^ 3 + k ^ 3) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 : ∃ k : ℕ, 0 < k ∧ k < 254 ∧ Nat.Prime (2 * 254 + k) ∧ Nat.Prime (2 * 254 ^ 3 + k ^ 3) :=
  ⟨55, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 : ∃ k : ℕ, 0 < k ∧ k < 255 ∧ Nat.Prime (2 * 255 + k) ∧ Nat.Prime (2 * 255 ^ 3 + k ^ 3) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 : ∃ k : ℕ, 0 < k ∧ k < 256 ∧ Nat.Prime (2 * 256 + k) ∧ Nat.Prime (2 * 256 ^ 3 + k ^ 3) :=
  ⟨35, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 : ∃ k : ℕ, 0 < k ∧ k < 257 ∧ Nat.Prime (2 * 257 + k) ∧ Nat.Prime (2 * 257 ^ 3 + k ^ 3) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 : ∃ k : ℕ, 0 < k ∧ k < 258 ∧ Nat.Prime (2 * 258 + k) ∧ Nat.Prime (2 * 258 ^ 3 + k ^ 3) :=
  ⟨125, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 : ∃ k : ℕ, 0 < k ∧ k < 259 ∧ Nat.Prime (2 * 259 + k) ∧ Nat.Prime (2 * 259 ^ 3 + k ^ 3) :=
  ⟨165, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 : ∃ k : ℕ, 0 < k ∧ k < 260 ∧ Nat.Prime (2 * 260 + k) ∧ Nat.Prime (2 * 260 ^ 3 + k ^ 3) :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 : ∃ k : ℕ, 0 < k ∧ k < 261 ∧ Nat.Prime (2 * 261 + k) ∧ Nat.Prime (2 * 261 ^ 3 + k ^ 3) :=
  ⟨49, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 : ∃ k : ℕ, 0 < k ∧ k < 262 ∧ Nat.Prime (2 * 262 + k) ∧ Nat.Prime (2 * 262 ^ 3 + k ^ 3) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 : ∃ k : ℕ, 0 < k ∧ k < 263 ∧ Nat.Prime (2 * 263 + k) ∧ Nat.Prime (2 * 263 ^ 3 + k ^ 3) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 : ∃ k : ℕ, 0 < k ∧ k < 264 ∧ Nat.Prime (2 * 264 + k) ∧ Nat.Prime (2 * 264 ^ 3 + k ^ 3) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 : ∃ k : ℕ, 0 < k ∧ k < 265 ∧ Nat.Prime (2 * 265 + k) ∧ Nat.Prime (2 * 265 ^ 3 + k ^ 3) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_266 : ∃ k : ℕ, 0 < k ∧ k < 266 ∧ Nat.Prime (2 * 266 + k) ∧ Nat.Prime (2 * 266 ^ 3 + k ^ 3) :=
  ⟨25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 : ∃ k : ℕ, 0 < k ∧ k < 267 ∧ Nat.Prime (2 * 267 + k) ∧ Nat.Prime (2 * 267 ^ 3 + k ^ 3) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 : ∃ k : ℕ, 0 < k ∧ k < 268 ∧ Nat.Prime (2 * 268 + k) ∧ Nat.Prime (2 * 268 ^ 3 + k ^ 3) :=
  ⟨35, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 : ∃ k : ℕ, 0 < k ∧ k < 269 ∧ Nat.Prime (2 * 269 + k) ∧ Nat.Prime (2 * 269 ^ 3 + k ^ 3) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 : ∃ k : ℕ, 0 < k ∧ k < 270 ∧ Nat.Prime (2 * 270 + k) ∧ Nat.Prime (2 * 270 ^ 3 + k ^ 3) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 : ∃ k : ℕ, 0 < k ∧ k < 271 ∧ Nat.Prime (2 * 271 + k) ∧ Nat.Prime (2 * 271 ^ 3 + k ^ 3) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 : ∃ k : ℕ, 0 < k ∧ k < 272 ∧ Nat.Prime (2 * 272 + k) ∧ Nat.Prime (2 * 272 ^ 3 + k ^ 3) :=
  ⟨55, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 : ∃ k : ℕ, 0 < k ∧ k < 273 ∧ Nat.Prime (2 * 273 + k) ∧ Nat.Prime (2 * 273 ^ 3 + k ^ 3) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 : ∃ k : ℕ, 0 < k ∧ k < 274 ∧ Nat.Prime (2 * 274 + k) ∧ Nat.Prime (2 * 274 ^ 3 + k ^ 3) :=
  ⟨99, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 : ∃ k : ℕ, 0 < k ∧ k < 275 ∧ Nat.Prime (2 * 275 + k) ∧ Nat.Prime (2 * 275 ^ 3 + k ^ 3) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 : ∃ k : ℕ, 0 < k ∧ k < 276 ∧ Nat.Prime (2 * 276 + k) ∧ Nat.Prime (2 * 276 ^ 3 + k ^ 3) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 : ∃ k : ℕ, 0 < k ∧ k < 277 ∧ Nat.Prime (2 * 277 + k) ∧ Nat.Prime (2 * 277 ^ 3 + k ^ 3) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 : ∃ k : ℕ, 0 < k ∧ k < 278 ∧ Nat.Prime (2 * 278 + k) ∧ Nat.Prime (2 * 278 ^ 3 + k ^ 3) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 : ∃ k : ℕ, 0 < k ∧ k < 279 ∧ Nat.Prime (2 * 279 + k) ∧ Nat.Prime (2 * 279 ^ 3 + k ^ 3) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 : ∃ k : ℕ, 0 < k ∧ k < 280 ∧ Nat.Prime (2 * 280 + k) ∧ Nat.Prime (2 * 280 ^ 3 + k ^ 3) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 : ∃ k : ℕ, 0 < k ∧ k < 281 ∧ Nat.Prime (2 * 281 + k) ∧ Nat.Prime (2 * 281 ^ 3 + k ^ 3) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 : ∃ k : ℕ, 0 < k ∧ k < 282 ∧ Nat.Prime (2 * 282 + k) ∧ Nat.Prime (2 * 282 ^ 3 + k ^ 3) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 : ∃ k : ℕ, 0 < k ∧ k < 283 ∧ Nat.Prime (2 * 283 + k) ∧ Nat.Prime (2 * 283 ^ 3 + k ^ 3) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 : ∃ k : ℕ, 0 < k ∧ k < 284 ∧ Nat.Prime (2 * 284 + k) ∧ Nat.Prime (2 * 284 ^ 3 + k ^ 3) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 : ∃ k : ℕ, 0 < k ∧ k < 285 ∧ Nat.Prime (2 * 285 + k) ∧ Nat.Prime (2 * 285 ^ 3 + k ^ 3) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 : ∃ k : ℕ, 0 < k ∧ k < 286 ∧ Nat.Prime (2 * 286 + k) ∧ Nat.Prime (2 * 286 ^ 3 + k ^ 3) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 : ∃ k : ℕ, 0 < k ∧ k < 287 ∧ Nat.Prime (2 * 287 + k) ∧ Nat.Prime (2 * 287 ^ 3 + k ^ 3) :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 : ∃ k : ℕ, 0 < k ∧ k < 288 ∧ Nat.Prime (2 * 288 + k) ∧ Nat.Prime (2 * 288 ^ 3 + k ^ 3) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 : ∃ k : ℕ, 0 < k ∧ k < 289 ∧ Nat.Prime (2 * 289 + k) ∧ Nat.Prime (2 * 289 ^ 3 + k ^ 3) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_290 : ∃ k : ℕ, 0 < k ∧ k < 290 ∧ Nat.Prime (2 * 290 + k) ∧ Nat.Prime (2 * 290 ^ 3 + k ^ 3) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 : ∃ k : ℕ, 0 < k ∧ k < 291 ∧ Nat.Prime (2 * 291 + k) ∧ Nat.Prime (2 * 291 ^ 3 + k ^ 3) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 : ∃ k : ℕ, 0 < k ∧ k < 292 ∧ Nat.Prime (2 * 292 + k) ∧ Nat.Prime (2 * 292 ^ 3 + k ^ 3) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 : ∃ k : ℕ, 0 < k ∧ k < 293 ∧ Nat.Prime (2 * 293 + k) ∧ Nat.Prime (2 * 293 ^ 3 + k ^ 3) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 : ∃ k : ℕ, 0 < k ∧ k < 294 ∧ Nat.Prime (2 * 294 + k) ∧ Nat.Prime (2 * 294 ^ 3 + k ^ 3) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 : ∃ k : ℕ, 0 < k ∧ k < 295 ∧ Nat.Prime (2 * 295 + k) ∧ Nat.Prime (2 * 295 ^ 3 + k ^ 3) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 : ∃ k : ℕ, 0 < k ∧ k < 296 ∧ Nat.Prime (2 * 296 + k) ∧ Nat.Prime (2 * 296 ^ 3 + k ^ 3) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 : ∃ k : ℕ, 0 < k ∧ k < 297 ∧ Nat.Prime (2 * 297 + k) ∧ Nat.Prime (2 * 297 ^ 3 + k ^ 3) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 : ∃ k : ℕ, 0 < k ∧ k < 298 ∧ Nat.Prime (2 * 298 + k) ∧ Nat.Prime (2 * 298 ^ 3 + k ^ 3) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 : ∃ k : ℕ, 0 < k ∧ k < 299 ∧ Nat.Prime (2 * 299 + k) ∧ Nat.Prime (2 * 299 ^ 3 + k ^ 3) :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 : ∃ k : ℕ, 0 < k ∧ k < 300 ∧ Nat.Prime (2 * 300 + k) ∧ Nat.Prime (2 * 300 ^ 3 + k ^ 3) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_301 : ∃ k : ℕ, 0 < k ∧ k < 301 ∧ Nat.Prime (2 * 301 + k) ∧ Nat.Prime (2 * 301 ^ 3 + k ^ 3) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 : ∃ k : ℕ, 0 < k ∧ k < 302 ∧ Nat.Prime (2 * 302 + k) ∧ Nat.Prime (2 * 302 ^ 3 + k ^ 3) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 : ∃ k : ℕ, 0 < k ∧ k < 303 ∧ Nat.Prime (2 * 303 + k) ∧ Nat.Prime (2 * 303 ^ 3 + k ^ 3) :=
  ⟨25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 : ∃ k : ℕ, 0 < k ∧ k < 304 ∧ Nat.Prime (2 * 304 + k) ∧ Nat.Prime (2 * 304 ^ 3 + k ^ 3) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 : ∃ k : ℕ, 0 < k ∧ k < 305 ∧ Nat.Prime (2 * 305 + k) ∧ Nat.Prime (2 * 305 ^ 3 + k ^ 3) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 : ∃ k : ℕ, 0 < k ∧ k < 306 ∧ Nat.Prime (2 * 306 + k) ∧ Nat.Prime (2 * 306 ^ 3 + k ^ 3) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 : ∃ k : ℕ, 0 < k ∧ k < 307 ∧ Nat.Prime (2 * 307 + k) ∧ Nat.Prime (2 * 307 ^ 3 + k ^ 3) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 : ∃ k : ℕ, 0 < k ∧ k < 308 ∧ Nat.Prime (2 * 308 + k) ∧ Nat.Prime (2 * 308 ^ 3 + k ^ 3) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 : ∃ k : ℕ, 0 < k ∧ k < 309 ∧ Nat.Prime (2 * 309 + k) ∧ Nat.Prime (2 * 309 ^ 3 + k ^ 3) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 : ∃ k : ℕ, 0 < k ∧ k < 310 ∧ Nat.Prime (2 * 310 + k) ∧ Nat.Prime (2 * 310 ^ 3 + k ^ 3) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 : ∃ k : ℕ, 0 < k ∧ k < 311 ∧ Nat.Prime (2 * 311 + k) ∧ Nat.Prime (2 * 311 ^ 3 + k ^ 3) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 : ∃ k : ℕ, 0 < k ∧ k < 312 ∧ Nat.Prime (2 * 312 + k) ∧ Nat.Prime (2 * 312 ^ 3 + k ^ 3) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 : ∃ k : ℕ, 0 < k ∧ k < 313 ∧ Nat.Prime (2 * 313 + k) ∧ Nat.Prime (2 * 313 ^ 3 + k ^ 3) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 : ∃ k : ℕ, 0 < k ∧ k < 314 ∧ Nat.Prime (2 * 314 + k) ∧ Nat.Prime (2 * 314 ^ 3 + k ^ 3) :=
  ⟨25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 : ∃ k : ℕ, 0 < k ∧ k < 315 ∧ Nat.Prime (2 * 315 + k) ∧ Nat.Prime (2 * 315 ^ 3 + k ^ 3) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 : ∃ k : ℕ, 0 < k ∧ k < 316 ∧ Nat.Prime (2 * 316 + k) ∧ Nat.Prime (2 * 316 ^ 3 + k ^ 3) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 : ∃ k : ℕ, 0 < k ∧ k < 317 ∧ Nat.Prime (2 * 317 + k) ∧ Nat.Prime (2 * 317 ^ 3 + k ^ 3) :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 : ∃ k : ℕ, 0 < k ∧ k < 318 ∧ Nat.Prime (2 * 318 + k) ∧ Nat.Prime (2 * 318 ^ 3 + k ^ 3) :=
  ⟨65, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 : ∃ k : ℕ, 0 < k ∧ k < 319 ∧ Nat.Prime (2 * 319 + k) ∧ Nat.Prime (2 * 319 ^ 3 + k ^ 3) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 : ∃ k : ℕ, 0 < k ∧ k < 320 ∧ Nat.Prime (2 * 320 + k) ∧ Nat.Prime (2 * 320 ^ 3 + k ^ 3) :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 : ∃ k : ℕ, 0 < k ∧ k < 321 ∧ Nat.Prime (2 * 321 + k) ∧ Nat.Prime (2 * 321 ^ 3 + k ^ 3) :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 : ∃ k : ℕ, 0 < k ∧ k < 322 ∧ Nat.Prime (2 * 322 + k) ∧ Nat.Prime (2 * 322 ^ 3 + k ^ 3) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 : ∃ k : ℕ, 0 < k ∧ k < 323 ∧ Nat.Prime (2 * 323 + k) ∧ Nat.Prime (2 * 323 ^ 3 + k ^ 3) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 : ∃ k : ℕ, 0 < k ∧ k < 324 ∧ Nat.Prime (2 * 324 + k) ∧ Nat.Prime (2 * 324 ^ 3 + k ^ 3) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 : ∃ k : ℕ, 0 < k ∧ k < 325 ∧ Nat.Prime (2 * 325 + k) ∧ Nat.Prime (2 * 325 ^ 3 + k ^ 3) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 : ∃ k : ℕ, 0 < k ∧ k < 326 ∧ Nat.Prime (2 * 326 + k) ∧ Nat.Prime (2 * 326 ^ 3 + k ^ 3) :=
  ⟨25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 : ∃ k : ℕ, 0 < k ∧ k < 327 ∧ Nat.Prime (2 * 327 + k) ∧ Nat.Prime (2 * 327 ^ 3 + k ^ 3) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 : ∃ k : ℕ, 0 < k ∧ k < 328 ∧ Nat.Prime (2 * 328 + k) ∧ Nat.Prime (2 * 328 ^ 3 + k ^ 3) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 : ∃ k : ℕ, 0 < k ∧ k < 329 ∧ Nat.Prime (2 * 329 + k) ∧ Nat.Prime (2 * 329 ^ 3 + k ^ 3) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 : ∃ k : ℕ, 0 < k ∧ k < 330 ∧ Nat.Prime (2 * 330 + k) ∧ Nat.Prime (2 * 330 ^ 3 + k ^ 3) :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 : ∃ k : ℕ, 0 < k ∧ k < 331 ∧ Nat.Prime (2 * 331 + k) ∧ Nat.Prime (2 * 331 ^ 3 + k ^ 3) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 : ∃ k : ℕ, 0 < k ∧ k < 332 ∧ Nat.Prime (2 * 332 + k) ∧ Nat.Prime (2 * 332 ^ 3 + k ^ 3) :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 : ∃ k : ℕ, 0 < k ∧ k < 333 ∧ Nat.Prime (2 * 333 + k) ∧ Nat.Prime (2 * 333 ^ 3 + k ^ 3) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 : ∃ k : ℕ, 0 < k ∧ k < 334 ∧ Nat.Prime (2 * 334 + k) ∧ Nat.Prime (2 * 334 ^ 3 + k ^ 3) :=
  ⟨51, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 : ∃ k : ℕ, 0 < k ∧ k < 335 ∧ Nat.Prime (2 * 335 + k) ∧ Nat.Prime (2 * 335 ^ 3 + k ^ 3) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 : ∃ k : ℕ, 0 < k ∧ k < 336 ∧ Nat.Prime (2 * 336 + k) ∧ Nat.Prime (2 * 336 ^ 3 + k ^ 3) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 : ∃ k : ℕ, 0 < k ∧ k < 337 ∧ Nat.Prime (2 * 337 + k) ∧ Nat.Prime (2 * 337 ^ 3 + k ^ 3) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 : ∃ k : ℕ, 0 < k ∧ k < 338 ∧ Nat.Prime (2 * 338 + k) ∧ Nat.Prime (2 * 338 ^ 3 + k ^ 3) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 : ∃ k : ℕ, 0 < k ∧ k < 339 ∧ Nat.Prime (2 * 339 + k) ∧ Nat.Prime (2 * 339 ^ 3 + k ^ 3) :=
  ⟨49, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 : ∃ k : ℕ, 0 < k ∧ k < 340 ∧ Nat.Prime (2 * 340 + k) ∧ Nat.Prime (2 * 340 ^ 3 + k ^ 3) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 : ∃ k : ℕ, 0 < k ∧ k < 341 ∧ Nat.Prime (2 * 341 + k) ∧ Nat.Prime (2 * 341 ^ 3 + k ^ 3) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 : ∃ k : ℕ, 0 < k ∧ k < 342 ∧ Nat.Prime (2 * 342 + k) ∧ Nat.Prime (2 * 342 ^ 3 + k ^ 3) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 : ∃ k : ℕ, 0 < k ∧ k < 343 ∧ Nat.Prime (2 * 343 + k) ∧ Nat.Prime (2 * 343 ^ 3 + k ^ 3) :=
  ⟨33, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 : ∃ k : ℕ, 0 < k ∧ k < 344 ∧ Nat.Prime (2 * 344 + k) ∧ Nat.Prime (2 * 344 ^ 3 + k ^ 3) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 : ∃ k : ℕ, 0 < k ∧ k < 345 ∧ Nat.Prime (2 * 345 + k) ∧ Nat.Prime (2 * 345 ^ 3 + k ^ 3) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 : ∃ k : ℕ, 0 < k ∧ k < 346 ∧ Nat.Prime (2 * 346 + k) ∧ Nat.Prime (2 * 346 ^ 3 + k ^ 3) :=
  ⟨35, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 : ∃ k : ℕ, 0 < k ∧ k < 347 ∧ Nat.Prime (2 * 347 + k) ∧ Nat.Prime (2 * 347 ^ 3 + k ^ 3) :=
  ⟨25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 : ∃ k : ℕ, 0 < k ∧ k < 348 ∧ Nat.Prime (2 * 348 + k) ∧ Nat.Prime (2 * 348 ^ 3 + k ^ 3) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 : ∃ k : ℕ, 0 < k ∧ k < 349 ∧ Nat.Prime (2 * 349 + k) ∧ Nat.Prime (2 * 349 ^ 3 + k ^ 3) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 : ∃ k : ℕ, 0 < k ∧ k < 350 ∧ Nat.Prime (2 * 350 + k) ∧ Nat.Prime (2 * 350 ^ 3 + k ^ 3) :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 : ∃ k : ℕ, 0 < k ∧ k < 351 ∧ Nat.Prime (2 * 351 + k) ∧ Nat.Prime (2 * 351 ^ 3 + k ^ 3) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 : ∃ k : ℕ, 0 < k ∧ k < 352 ∧ Nat.Prime (2 * 352 + k) ∧ Nat.Prime (2 * 352 ^ 3 + k ^ 3) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 : ∃ k : ℕ, 0 < k ∧ k < 353 ∧ Nat.Prime (2 * 353 + k) ∧ Nat.Prime (2 * 353 ^ 3 + k ^ 3) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 : ∃ k : ℕ, 0 < k ∧ k < 354 ∧ Nat.Prime (2 * 354 + k) ∧ Nat.Prime (2 * 354 ^ 3 + k ^ 3) :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 : ∃ k : ℕ, 0 < k ∧ k < 355 ∧ Nat.Prime (2 * 355 + k) ∧ Nat.Prime (2 * 355 ^ 3 + k ^ 3) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 : ∃ k : ℕ, 0 < k ∧ k < 356 ∧ Nat.Prime (2 * 356 + k) ∧ Nat.Prime (2 * 356 ^ 3 + k ^ 3) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 : ∃ k : ℕ, 0 < k ∧ k < 357 ∧ Nat.Prime (2 * 357 + k) ∧ Nat.Prime (2 * 357 ^ 3 + k ^ 3) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 : ∃ k : ℕ, 0 < k ∧ k < 358 ∧ Nat.Prime (2 * 358 + k) ∧ Nat.Prime (2 * 358 ^ 3 + k ^ 3) :=
  ⟨93, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 : ∃ k : ℕ, 0 < k ∧ k < 359 ∧ Nat.Prime (2 * 359 + k) ∧ Nat.Prime (2 * 359 ^ 3 + k ^ 3) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 : ∃ k : ℕ, 0 < k ∧ k < 360 ∧ Nat.Prime (2 * 360 + k) ∧ Nat.Prime (2 * 360 ^ 3 + k ^ 3) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 : ∃ k : ℕ, 0 < k ∧ k < 361 ∧ Nat.Prime (2 * 361 + k) ∧ Nat.Prime (2 * 361 ^ 3 + k ^ 3) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 : ∃ k : ℕ, 0 < k ∧ k < 362 ∧ Nat.Prime (2 * 362 + k) ∧ Nat.Prime (2 * 362 ^ 3 + k ^ 3) :=
  ⟨63, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 : ∃ k : ℕ, 0 < k ∧ k < 363 ∧ Nat.Prime (2 * 363 + k) ∧ Nat.Prime (2 * 363 ^ 3 + k ^ 3) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 : ∃ k : ℕ, 0 < k ∧ k < 364 ∧ Nat.Prime (2 * 364 + k) ∧ Nat.Prime (2 * 364 ^ 3 + k ^ 3) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 : ∃ k : ℕ, 0 < k ∧ k < 365 ∧ Nat.Prime (2 * 365 + k) ∧ Nat.Prime (2 * 365 ^ 3 + k ^ 3) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 : ∃ k : ℕ, 0 < k ∧ k < 366 ∧ Nat.Prime (2 * 366 + k) ∧ Nat.Prime (2 * 366 ^ 3 + k ^ 3) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 : ∃ k : ℕ, 0 < k ∧ k < 367 ∧ Nat.Prime (2 * 367 + k) ∧ Nat.Prime (2 * 367 ^ 3 + k ^ 3) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_218_237 (n : ℕ) (hlo : 218 ≤ n) (hhi : n ≤ 237) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * n + k) ∧ Nat.Prime (2 * n ^ 3 + k ^ 3) := by
  interval_cases n
  · exact exists_218
  · exact exists_219
  · exact exists_220
  · exact exists_221
  · exact exists_222
  · exact exists_223
  · exact exists_224
  · exact exists_225
  · exact exists_226
  · exact exists_227
  · exact exists_228
  · exact exists_229
  · exact exists_230
  · exact exists_231
  · exact exists_232
  · exact exists_233
  · exact exists_234
  · exact exists_235
  · exact exists_236
  · exact exists_237
private theorem exists_block_238_257 (n : ℕ) (hlo : 238 ≤ n) (hhi : n ≤ 257) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * n + k) ∧ Nat.Prime (2 * n ^ 3 + k ^ 3) := by
  interval_cases n
  · exact exists_238
  · exact exists_239
  · exact exists_240
  · exact exists_241
  · exact exists_242
  · exact exists_243
  · exact exists_244
  · exact exists_245
  · exact exists_246
  · exact exists_247
  · exact exists_248
  · exact exists_249
  · exact exists_250
  · exact exists_251
  · exact exists_252
  · exact exists_253
  · exact exists_254
  · exact exists_255
  · exact exists_256
  · exact exists_257
private theorem exists_block_258_277 (n : ℕ) (hlo : 258 ≤ n) (hhi : n ≤ 277) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * n + k) ∧ Nat.Prime (2 * n ^ 3 + k ^ 3) := by
  interval_cases n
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
  · exact exists_271
  · exact exists_272
  · exact exists_273
  · exact exists_274
  · exact exists_275
  · exact exists_276
  · exact exists_277
private theorem exists_block_278_297 (n : ℕ) (hlo : 278 ≤ n) (hhi : n ≤ 297) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * n + k) ∧ Nat.Prime (2 * n ^ 3 + k ^ 3) := by
  interval_cases n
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
  · exact exists_291
  · exact exists_292
  · exact exists_293
  · exact exists_294
  · exact exists_295
  · exact exists_296
  · exact exists_297
private theorem exists_block_298_317 (n : ℕ) (hlo : 298 ≤ n) (hhi : n ≤ 317) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * n + k) ∧ Nat.Prime (2 * n ^ 3 + k ^ 3) := by
  interval_cases n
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
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
private theorem exists_block_318_337 (n : ℕ) (hlo : 318 ≤ n) (hhi : n ≤ 337) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * n + k) ∧ Nat.Prime (2 * n ^ 3 + k ^ 3) := by
  interval_cases n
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
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
private theorem exists_block_338_357 (n : ℕ) (hlo : 338 ≤ n) (hhi : n ≤ 357) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * n + k) ∧ Nat.Prime (2 * n ^ 3 + k ^ 3) := by
  interval_cases n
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
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
private theorem exists_block_358_367 (n : ℕ) (hlo : 358 ≤ n) (hhi : n ≤ 367) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * n + k) ∧ Nat.Prime (2 * n ^ 3 + k ^ 3) := by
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

private theorem exists_of_range (n : ℕ) (hn : 217 < n) (hN : n ≤ 367) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * n + k) ∧ Nat.Prime (2 * n ^ 3 + k ^ 3) := by
  rcases Nat.lt_or_ge n 238 with h238 | h238
  · exact exists_block_218_237 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h238)
  rcases Nat.lt_or_ge n 258 with h258 | h258
  · exact exists_block_238_257 n h238 (Nat.lt_succ_iff.mp h258)
  rcases Nat.lt_or_ge n 278 with h278 | h278
  · exact exists_block_258_277 n h258 (Nat.lt_succ_iff.mp h278)
  rcases Nat.lt_or_ge n 298 with h298 | h298
  · exact exists_block_278_297 n h278 (Nat.lt_succ_iff.mp h298)
  rcases Nat.lt_or_ge n 318 with h318 | h318
  · exact exists_block_298_317 n h298 (Nat.lt_succ_iff.mp h318)
  rcases Nat.lt_or_ge n 338 with h338 | h338
  · exact exists_block_318_337 n h318 (Nat.lt_succ_iff.mp h338)
  rcases Nat.lt_or_ge n 358 with h358 | h358
  · exact exists_block_338_357 n h338 (Nat.lt_succ_iff.mp h358)
  exact exists_block_358_367 n h358 hN

def H1 : Prop :=
  ∀ n : ℕ, 217 < n → n ≤ 367 → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * n + k) ∧ Nat.Prime (2 * n ^ 3 + k ^ 3)

def H2 : Prop :=
  ∀ n : ℕ, 367 < n → 4 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * n + k) ∧ Nat.Prime (2 * n ^ 3 + k ^ 3)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a224030_R1.H2 := by
  intro h1 h2 n h4 hl
  rcases Nat.lt_or_ge 367 n with h | h
  · exact h2 n h h4
  · exact h1 n hl h

end OMA.R_oeis_a224030_R1_H2_R1
