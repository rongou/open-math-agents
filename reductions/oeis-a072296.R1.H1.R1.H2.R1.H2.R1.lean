import OMAReductions.R_oeis_a072296_R1_H1_R1_H2_R1
import Mathlib

/-
  Every m with 210 < m ≤ 360 and m % 6 ∈ {2, 4} is a sum of two primes.
  The leftover is every such m > 360 (with the parent side conditions).
-/

namespace OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1

private theorem exists_211 (hm : (211 % 6 = 2 ∨ 211 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 211 :=
  absurd hm (by decide)
private theorem exists_212 (hm : (212 % 6 = 2 ∨ 212 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 212 :=
  ⟨13, 199, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 (hm : (213 % 6 = 2 ∨ 213 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 213 :=
  absurd hm (by decide)
private theorem exists_214 (hm : (214 % 6 = 2 ∨ 214 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 214 :=
  ⟨3, 211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 (hm : (215 % 6 = 2 ∨ 215 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 215 :=
  absurd hm (by decide)
private theorem exists_216 (hm : (216 % 6 = 2 ∨ 216 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 216 :=
  absurd hm (by decide)
private theorem exists_217 (hm : (217 % 6 = 2 ∨ 217 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 217 :=
  absurd hm (by decide)
private theorem exists_218 (hm : (218 % 6 = 2 ∨ 218 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 218 :=
  ⟨7, 211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 (hm : (219 % 6 = 2 ∨ 219 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 219 :=
  absurd hm (by decide)
private theorem exists_220 (hm : (220 % 6 = 2 ∨ 220 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 220 :=
  ⟨23, 197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 (hm : (221 % 6 = 2 ∨ 221 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 221 :=
  absurd hm (by decide)
private theorem exists_222 (hm : (222 % 6 = 2 ∨ 222 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 222 :=
  absurd hm (by decide)
private theorem exists_223 (hm : (223 % 6 = 2 ∨ 223 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 223 :=
  absurd hm (by decide)
private theorem exists_224 (hm : (224 % 6 = 2 ∨ 224 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 224 :=
  ⟨13, 211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 (hm : (225 % 6 = 2 ∨ 225 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 225 :=
  absurd hm (by decide)
private theorem exists_226 (hm : (226 % 6 = 2 ∨ 226 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 226 :=
  ⟨3, 223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 (hm : (227 % 6 = 2 ∨ 227 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 227 :=
  absurd hm (by decide)
private theorem exists_228 (hm : (228 % 6 = 2 ∨ 228 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 228 :=
  absurd hm (by decide)
private theorem exists_229 (hm : (229 % 6 = 2 ∨ 229 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 229 :=
  absurd hm (by decide)
private theorem exists_230 (hm : (230 % 6 = 2 ∨ 230 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 230 :=
  ⟨3, 227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 (hm : (231 % 6 = 2 ∨ 231 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 231 :=
  absurd hm (by decide)
private theorem exists_232 (hm : (232 % 6 = 2 ∨ 232 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 232 :=
  ⟨3, 229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 (hm : (233 % 6 = 2 ∨ 233 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 233 :=
  absurd hm (by decide)
private theorem exists_234 (hm : (234 % 6 = 2 ∨ 234 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 234 :=
  absurd hm (by decide)
private theorem exists_235 (hm : (235 % 6 = 2 ∨ 235 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 235 :=
  absurd hm (by decide)
private theorem exists_236 (hm : (236 % 6 = 2 ∨ 236 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 236 :=
  ⟨3, 233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 (hm : (237 % 6 = 2 ∨ 237 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 237 :=
  absurd hm (by decide)
private theorem exists_238 (hm : (238 % 6 = 2 ∨ 238 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 238 :=
  ⟨5, 233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 (hm : (239 % 6 = 2 ∨ 239 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 239 :=
  absurd hm (by decide)
private theorem exists_240 (hm : (240 % 6 = 2 ∨ 240 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 240 :=
  absurd hm (by decide)
private theorem exists_241 (hm : (241 % 6 = 2 ∨ 241 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 241 :=
  absurd hm (by decide)
private theorem exists_242 (hm : (242 % 6 = 2 ∨ 242 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 242 :=
  ⟨3, 239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 (hm : (243 % 6 = 2 ∨ 243 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 243 :=
  absurd hm (by decide)
private theorem exists_244 (hm : (244 % 6 = 2 ∨ 244 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 244 :=
  ⟨3, 241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 (hm : (245 % 6 = 2 ∨ 245 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 245 :=
  absurd hm (by decide)
private theorem exists_246 (hm : (246 % 6 = 2 ∨ 246 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 246 :=
  absurd hm (by decide)
private theorem exists_247 (hm : (247 % 6 = 2 ∨ 247 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 247 :=
  absurd hm (by decide)
private theorem exists_248 (hm : (248 % 6 = 2 ∨ 248 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 248 :=
  ⟨7, 241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 (hm : (249 % 6 = 2 ∨ 249 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 249 :=
  absurd hm (by decide)
private theorem exists_250 (hm : (250 % 6 = 2 ∨ 250 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 250 :=
  ⟨11, 239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 (hm : (251 % 6 = 2 ∨ 251 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 251 :=
  absurd hm (by decide)
private theorem exists_252 (hm : (252 % 6 = 2 ∨ 252 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 252 :=
  absurd hm (by decide)
private theorem exists_253 (hm : (253 % 6 = 2 ∨ 253 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 253 :=
  absurd hm (by decide)
private theorem exists_254 (hm : (254 % 6 = 2 ∨ 254 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 254 :=
  ⟨3, 251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 (hm : (255 % 6 = 2 ∨ 255 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 255 :=
  absurd hm (by decide)
private theorem exists_256 (hm : (256 % 6 = 2 ∨ 256 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 256 :=
  ⟨5, 251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 (hm : (257 % 6 = 2 ∨ 257 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 257 :=
  absurd hm (by decide)
private theorem exists_258 (hm : (258 % 6 = 2 ∨ 258 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 258 :=
  absurd hm (by decide)
private theorem exists_259 (hm : (259 % 6 = 2 ∨ 259 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 259 :=
  absurd hm (by decide)
private theorem exists_260 (hm : (260 % 6 = 2 ∨ 260 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 260 :=
  ⟨3, 257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 (hm : (261 % 6 = 2 ∨ 261 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 261 :=
  absurd hm (by decide)
private theorem exists_262 (hm : (262 % 6 = 2 ∨ 262 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 262 :=
  ⟨5, 257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 (hm : (263 % 6 = 2 ∨ 263 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 263 :=
  absurd hm (by decide)
private theorem exists_264 (hm : (264 % 6 = 2 ∨ 264 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 264 :=
  absurd hm (by decide)
private theorem exists_265 (hm : (265 % 6 = 2 ∨ 265 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 265 :=
  absurd hm (by decide)
private theorem exists_266 (hm : (266 % 6 = 2 ∨ 266 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 266 :=
  ⟨3, 263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 (hm : (267 % 6 = 2 ∨ 267 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 267 :=
  absurd hm (by decide)
private theorem exists_268 (hm : (268 % 6 = 2 ∨ 268 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 268 :=
  ⟨5, 263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 (hm : (269 % 6 = 2 ∨ 269 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 269 :=
  absurd hm (by decide)
private theorem exists_270 (hm : (270 % 6 = 2 ∨ 270 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 270 :=
  absurd hm (by decide)
private theorem exists_271 (hm : (271 % 6 = 2 ∨ 271 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 271 :=
  absurd hm (by decide)
private theorem exists_272 (hm : (272 % 6 = 2 ∨ 272 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 272 :=
  ⟨3, 269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 (hm : (273 % 6 = 2 ∨ 273 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 273 :=
  absurd hm (by decide)
private theorem exists_274 (hm : (274 % 6 = 2 ∨ 274 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 274 :=
  ⟨3, 271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 (hm : (275 % 6 = 2 ∨ 275 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 275 :=
  absurd hm (by decide)
private theorem exists_276 (hm : (276 % 6 = 2 ∨ 276 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 276 :=
  absurd hm (by decide)
private theorem exists_277 (hm : (277 % 6 = 2 ∨ 277 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 277 :=
  absurd hm (by decide)
private theorem exists_278 (hm : (278 % 6 = 2 ∨ 278 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 278 :=
  ⟨7, 271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 (hm : (279 % 6 = 2 ∨ 279 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 279 :=
  absurd hm (by decide)
private theorem exists_280 (hm : (280 % 6 = 2 ∨ 280 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 280 :=
  ⟨3, 277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 (hm : (281 % 6 = 2 ∨ 281 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 281 :=
  absurd hm (by decide)
private theorem exists_282 (hm : (282 % 6 = 2 ∨ 282 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 282 :=
  absurd hm (by decide)
private theorem exists_283 (hm : (283 % 6 = 2 ∨ 283 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 283 :=
  absurd hm (by decide)
private theorem exists_284 (hm : (284 % 6 = 2 ∨ 284 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 284 :=
  ⟨3, 281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 (hm : (285 % 6 = 2 ∨ 285 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 285 :=
  absurd hm (by decide)
private theorem exists_286 (hm : (286 % 6 = 2 ∨ 286 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 286 :=
  ⟨3, 283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 (hm : (287 % 6 = 2 ∨ 287 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 287 :=
  absurd hm (by decide)
private theorem exists_288 (hm : (288 % 6 = 2 ∨ 288 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 288 :=
  absurd hm (by decide)
private theorem exists_289 (hm : (289 % 6 = 2 ∨ 289 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 289 :=
  absurd hm (by decide)
private theorem exists_290 (hm : (290 % 6 = 2 ∨ 290 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 290 :=
  ⟨7, 283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 (hm : (291 % 6 = 2 ∨ 291 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 291 :=
  absurd hm (by decide)
private theorem exists_292 (hm : (292 % 6 = 2 ∨ 292 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 292 :=
  ⟨11, 281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 (hm : (293 % 6 = 2 ∨ 293 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 293 :=
  absurd hm (by decide)
private theorem exists_294 (hm : (294 % 6 = 2 ∨ 294 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 294 :=
  absurd hm (by decide)
private theorem exists_295 (hm : (295 % 6 = 2 ∨ 295 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 295 :=
  absurd hm (by decide)
private theorem exists_296 (hm : (296 % 6 = 2 ∨ 296 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 296 :=
  ⟨3, 293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 (hm : (297 % 6 = 2 ∨ 297 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 297 :=
  absurd hm (by decide)
private theorem exists_298 (hm : (298 % 6 = 2 ∨ 298 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 298 :=
  ⟨5, 293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 (hm : (299 % 6 = 2 ∨ 299 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 299 :=
  absurd hm (by decide)
private theorem exists_300 (hm : (300 % 6 = 2 ∨ 300 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 300 :=
  absurd hm (by decide)
private theorem exists_301 (hm : (301 % 6 = 2 ∨ 301 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 301 :=
  absurd hm (by decide)
private theorem exists_302 (hm : (302 % 6 = 2 ∨ 302 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 302 :=
  ⟨19, 283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 (hm : (303 % 6 = 2 ∨ 303 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 303 :=
  absurd hm (by decide)
private theorem exists_304 (hm : (304 % 6 = 2 ∨ 304 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 304 :=
  ⟨11, 293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 (hm : (305 % 6 = 2 ∨ 305 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 305 :=
  absurd hm (by decide)
private theorem exists_306 (hm : (306 % 6 = 2 ∨ 306 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 306 :=
  absurd hm (by decide)
private theorem exists_307 (hm : (307 % 6 = 2 ∨ 307 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 307 :=
  absurd hm (by decide)
private theorem exists_308 (hm : (308 % 6 = 2 ∨ 308 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 308 :=
  ⟨31, 277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 (hm : (309 % 6 = 2 ∨ 309 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 309 :=
  absurd hm (by decide)
private theorem exists_310 (hm : (310 % 6 = 2 ∨ 310 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 310 :=
  ⟨3, 307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 (hm : (311 % 6 = 2 ∨ 311 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 311 :=
  absurd hm (by decide)
private theorem exists_312 (hm : (312 % 6 = 2 ∨ 312 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 312 :=
  absurd hm (by decide)
private theorem exists_313 (hm : (313 % 6 = 2 ∨ 313 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 313 :=
  absurd hm (by decide)
private theorem exists_314 (hm : (314 % 6 = 2 ∨ 314 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 314 :=
  ⟨3, 311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 (hm : (315 % 6 = 2 ∨ 315 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 315 :=
  absurd hm (by decide)
private theorem exists_316 (hm : (316 % 6 = 2 ∨ 316 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 316 :=
  ⟨3, 313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 (hm : (317 % 6 = 2 ∨ 317 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 317 :=
  absurd hm (by decide)
private theorem exists_318 (hm : (318 % 6 = 2 ∨ 318 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 318 :=
  absurd hm (by decide)
private theorem exists_319 (hm : (319 % 6 = 2 ∨ 319 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 319 :=
  absurd hm (by decide)
private theorem exists_320 (hm : (320 % 6 = 2 ∨ 320 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 320 :=
  ⟨3, 317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 (hm : (321 % 6 = 2 ∨ 321 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 321 :=
  absurd hm (by decide)
private theorem exists_322 (hm : (322 % 6 = 2 ∨ 322 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 322 :=
  ⟨5, 317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 (hm : (323 % 6 = 2 ∨ 323 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 323 :=
  absurd hm (by decide)
private theorem exists_324 (hm : (324 % 6 = 2 ∨ 324 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 324 :=
  absurd hm (by decide)
private theorem exists_325 (hm : (325 % 6 = 2 ∨ 325 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 325 :=
  absurd hm (by decide)
private theorem exists_326 (hm : (326 % 6 = 2 ∨ 326 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 326 :=
  ⟨13, 313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 (hm : (327 % 6 = 2 ∨ 327 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 327 :=
  absurd hm (by decide)
private theorem exists_328 (hm : (328 % 6 = 2 ∨ 328 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 328 :=
  ⟨11, 317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 (hm : (329 % 6 = 2 ∨ 329 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 329 :=
  absurd hm (by decide)
private theorem exists_330 (hm : (330 % 6 = 2 ∨ 330 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 330 :=
  absurd hm (by decide)
private theorem exists_331 (hm : (331 % 6 = 2 ∨ 331 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 331 :=
  absurd hm (by decide)
private theorem exists_332 (hm : (332 % 6 = 2 ∨ 332 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 332 :=
  ⟨19, 313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 (hm : (333 % 6 = 2 ∨ 333 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 333 :=
  absurd hm (by decide)
private theorem exists_334 (hm : (334 % 6 = 2 ∨ 334 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 334 :=
  ⟨3, 331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 (hm : (335 % 6 = 2 ∨ 335 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 335 :=
  absurd hm (by decide)
private theorem exists_336 (hm : (336 % 6 = 2 ∨ 336 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 336 :=
  absurd hm (by decide)
private theorem exists_337 (hm : (337 % 6 = 2 ∨ 337 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 337 :=
  absurd hm (by decide)
private theorem exists_338 (hm : (338 % 6 = 2 ∨ 338 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 338 :=
  ⟨7, 331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 (hm : (339 % 6 = 2 ∨ 339 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 339 :=
  absurd hm (by decide)
private theorem exists_340 (hm : (340 % 6 = 2 ∨ 340 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 340 :=
  ⟨3, 337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 (hm : (341 % 6 = 2 ∨ 341 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 341 :=
  absurd hm (by decide)
private theorem exists_342 (hm : (342 % 6 = 2 ∨ 342 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 342 :=
  absurd hm (by decide)
private theorem exists_343 (hm : (343 % 6 = 2 ∨ 343 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 343 :=
  absurd hm (by decide)
private theorem exists_344 (hm : (344 % 6 = 2 ∨ 344 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 344 :=
  ⟨7, 337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 (hm : (345 % 6 = 2 ∨ 345 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 345 :=
  absurd hm (by decide)
private theorem exists_346 (hm : (346 % 6 = 2 ∨ 346 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 346 :=
  ⟨29, 317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 (hm : (347 % 6 = 2 ∨ 347 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 347 :=
  absurd hm (by decide)
private theorem exists_348 (hm : (348 % 6 = 2 ∨ 348 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 348 :=
  absurd hm (by decide)
private theorem exists_349 (hm : (349 % 6 = 2 ∨ 349 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 349 :=
  absurd hm (by decide)
private theorem exists_350 (hm : (350 % 6 = 2 ∨ 350 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 350 :=
  ⟨3, 347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 (hm : (351 % 6 = 2 ∨ 351 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 351 :=
  absurd hm (by decide)
private theorem exists_352 (hm : (352 % 6 = 2 ∨ 352 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 352 :=
  ⟨3, 349, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 (hm : (353 % 6 = 2 ∨ 353 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 353 :=
  absurd hm (by decide)
private theorem exists_354 (hm : (354 % 6 = 2 ∨ 354 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 354 :=
  absurd hm (by decide)
private theorem exists_355 (hm : (355 % 6 = 2 ∨ 355 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 355 :=
  absurd hm (by decide)
private theorem exists_356 (hm : (356 % 6 = 2 ∨ 356 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 356 :=
  ⟨3, 353, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 (hm : (357 % 6 = 2 ∨ 357 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 357 :=
  absurd hm (by decide)
private theorem exists_358 (hm : (358 % 6 = 2 ∨ 358 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 358 :=
  ⟨5, 353, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 (hm : (359 % 6 = 2 ∨ 359 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 359 :=
  absurd hm (by decide)
private theorem exists_360 (hm : (360 % 6 = 2 ∨ 360 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 360 :=
  absurd hm (by decide)
private theorem exists_block_211_230 (m : ℕ) (hlo : 211 ≤ m) (hhi : m ≤ 230) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_211 hm
  · exact exists_212 hm
  · exact exists_213 hm
  · exact exists_214 hm
  · exact exists_215 hm
  · exact exists_216 hm
  · exact exists_217 hm
  · exact exists_218 hm
  · exact exists_219 hm
  · exact exists_220 hm
  · exact exists_221 hm
  · exact exists_222 hm
  · exact exists_223 hm
  · exact exists_224 hm
  · exact exists_225 hm
  · exact exists_226 hm
  · exact exists_227 hm
  · exact exists_228 hm
  · exact exists_229 hm
  · exact exists_230 hm
private theorem exists_block_231_250 (m : ℕ) (hlo : 231 ≤ m) (hhi : m ≤ 250) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_231 hm
  · exact exists_232 hm
  · exact exists_233 hm
  · exact exists_234 hm
  · exact exists_235 hm
  · exact exists_236 hm
  · exact exists_237 hm
  · exact exists_238 hm
  · exact exists_239 hm
  · exact exists_240 hm
  · exact exists_241 hm
  · exact exists_242 hm
  · exact exists_243 hm
  · exact exists_244 hm
  · exact exists_245 hm
  · exact exists_246 hm
  · exact exists_247 hm
  · exact exists_248 hm
  · exact exists_249 hm
  · exact exists_250 hm
private theorem exists_block_251_270 (m : ℕ) (hlo : 251 ≤ m) (hhi : m ≤ 270) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_251 hm
  · exact exists_252 hm
  · exact exists_253 hm
  · exact exists_254 hm
  · exact exists_255 hm
  · exact exists_256 hm
  · exact exists_257 hm
  · exact exists_258 hm
  · exact exists_259 hm
  · exact exists_260 hm
  · exact exists_261 hm
  · exact exists_262 hm
  · exact exists_263 hm
  · exact exists_264 hm
  · exact exists_265 hm
  · exact exists_266 hm
  · exact exists_267 hm
  · exact exists_268 hm
  · exact exists_269 hm
  · exact exists_270 hm
private theorem exists_block_271_290 (m : ℕ) (hlo : 271 ≤ m) (hhi : m ≤ 290) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_271 hm
  · exact exists_272 hm
  · exact exists_273 hm
  · exact exists_274 hm
  · exact exists_275 hm
  · exact exists_276 hm
  · exact exists_277 hm
  · exact exists_278 hm
  · exact exists_279 hm
  · exact exists_280 hm
  · exact exists_281 hm
  · exact exists_282 hm
  · exact exists_283 hm
  · exact exists_284 hm
  · exact exists_285 hm
  · exact exists_286 hm
  · exact exists_287 hm
  · exact exists_288 hm
  · exact exists_289 hm
  · exact exists_290 hm
private theorem exists_block_291_310 (m : ℕ) (hlo : 291 ≤ m) (hhi : m ≤ 310) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_291 hm
  · exact exists_292 hm
  · exact exists_293 hm
  · exact exists_294 hm
  · exact exists_295 hm
  · exact exists_296 hm
  · exact exists_297 hm
  · exact exists_298 hm
  · exact exists_299 hm
  · exact exists_300 hm
  · exact exists_301 hm
  · exact exists_302 hm
  · exact exists_303 hm
  · exact exists_304 hm
  · exact exists_305 hm
  · exact exists_306 hm
  · exact exists_307 hm
  · exact exists_308 hm
  · exact exists_309 hm
  · exact exists_310 hm
private theorem exists_block_311_330 (m : ℕ) (hlo : 311 ≤ m) (hhi : m ≤ 330) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_311 hm
  · exact exists_312 hm
  · exact exists_313 hm
  · exact exists_314 hm
  · exact exists_315 hm
  · exact exists_316 hm
  · exact exists_317 hm
  · exact exists_318 hm
  · exact exists_319 hm
  · exact exists_320 hm
  · exact exists_321 hm
  · exact exists_322 hm
  · exact exists_323 hm
  · exact exists_324 hm
  · exact exists_325 hm
  · exact exists_326 hm
  · exact exists_327 hm
  · exact exists_328 hm
  · exact exists_329 hm
  · exact exists_330 hm
private theorem exists_block_331_350 (m : ℕ) (hlo : 331 ≤ m) (hhi : m ≤ 350) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_331 hm
  · exact exists_332 hm
  · exact exists_333 hm
  · exact exists_334 hm
  · exact exists_335 hm
  · exact exists_336 hm
  · exact exists_337 hm
  · exact exists_338 hm
  · exact exists_339 hm
  · exact exists_340 hm
  · exact exists_341 hm
  · exact exists_342 hm
  · exact exists_343 hm
  · exact exists_344 hm
  · exact exists_345 hm
  · exact exists_346 hm
  · exact exists_347 hm
  · exact exists_348 hm
  · exact exists_349 hm
  · exact exists_350 hm
private theorem exists_block_351_360 (m : ℕ) (hlo : 351 ≤ m) (hhi : m ≤ 360) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_351 hm
  · exact exists_352 hm
  · exact exists_353 hm
  · exact exists_354 hm
  · exact exists_355 hm
  · exact exists_356 hm
  · exact exists_357 hm
  · exact exists_358 hm
  · exact exists_359 hm
  · exact exists_360 hm

private theorem exists_of_range (m : ℕ) (hn : 210 < m) (hN : m ≤ 360) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  rcases Nat.lt_or_ge m 231 with h231 | h231
  · exact exists_block_211_230 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h231) hm
  rcases Nat.lt_or_ge m 251 with h251 | h251
  · exact exists_block_231_250 m h231 (Nat.lt_succ_iff.mp h251) hm
  rcases Nat.lt_or_ge m 271 with h271 | h271
  · exact exists_block_251_270 m h251 (Nat.lt_succ_iff.mp h271) hm
  rcases Nat.lt_or_ge m 291 with h291 | h291
  · exact exists_block_271_290 m h271 (Nat.lt_succ_iff.mp h291) hm
  rcases Nat.lt_or_ge m 311 with h311 | h311
  · exact exists_block_291_310 m h291 (Nat.lt_succ_iff.mp h311) hm
  rcases Nat.lt_or_ge m 331 with h331 | h331
  · exact exists_block_311_330 m h311 (Nat.lt_succ_iff.mp h331) hm
  rcases Nat.lt_or_ge m 351 with h351 | h351
  · exact exists_block_331_350 m h331 (Nat.lt_succ_iff.mp h351) hm
  exact exists_block_351_360 m h351 hN hm

def H1 : Prop :=
  ∀ m : ℕ, 210 < m → m ≤ 360 → (m % 6 = 2 ∨ m % 6 = 4) → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

def H2 : Prop :=
  ∀ m : ℕ, 360 < m → (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

theorem H1_holds : H1 := by
  intro m hn hN hm
  exact exists_of_range m hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a072296_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hl hm n1 n2 n3 n4
  rcases Nat.lt_or_ge 360 m with h | h
  · exact h2 m h hm n1 n2 n3 n4
  · exact h1 m hl h hm

end OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1
