import OMAReductions.R_oeis_a056927_R1_H2_R1
import Mathlib

/-
  Every odd m with 213 < m ≤ 363 has a prime strictly between m^2 and (m+1)^2.
  The leftover is every odd m > 363.
-/

namespace OMA.R_oeis_a056927_R1_H2_R1_H2_R1

private theorem exists_214 (ho : Odd 214) : ∃ p : ℕ, 214 ^ 2 < p ∧ p < (214 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_215 (ho : Odd 215) : ∃ p : ℕ, 215 ^ 2 < p ∧ p < (215 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨46229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 (ho : Odd 216) : ∃ p : ℕ, 216 ^ 2 < p ∧ p < (216 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_217 (ho : Odd 217) : ∃ p : ℕ, 217 ^ 2 < p ∧ p < (217 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨47093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 (ho : Odd 218) : ∃ p : ℕ, 218 ^ 2 < p ∧ p < (218 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_219 (ho : Odd 219) : ∃ p : ℕ, 219 ^ 2 < p ∧ p < (219 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨47963, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 (ho : Odd 220) : ∃ p : ℕ, 220 ^ 2 < p ∧ p < (220 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_221 (ho : Odd 221) : ∃ p : ℕ, 221 ^ 2 < p ∧ p < (221 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨48847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 (ho : Odd 222) : ∃ p : ℕ, 222 ^ 2 < p ∧ p < (222 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_223 (ho : Odd 223) : ∃ p : ℕ, 223 ^ 2 < p ∧ p < (223 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨49739, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 (ho : Odd 224) : ∃ p : ℕ, 224 ^ 2 < p ∧ p < (224 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_225 (ho : Odd 225) : ∃ p : ℕ, 225 ^ 2 < p ∧ p < (225 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨50627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_226 (ho : Odd 226) : ∃ p : ℕ, 226 ^ 2 < p ∧ p < (226 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_227 (ho : Odd 227) : ∃ p : ℕ, 227 ^ 2 < p ∧ p < (227 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨51539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 (ho : Odd 228) : ∃ p : ℕ, 228 ^ 2 < p ∧ p < (228 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_229 (ho : Odd 229) : ∃ p : ℕ, 229 ^ 2 < p ∧ p < (229 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨52453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 (ho : Odd 230) : ∃ p : ℕ, 230 ^ 2 < p ∧ p < (230 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_231 (ho : Odd 231) : ∃ p : ℕ, 231 ^ 2 < p ∧ p < (231 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨53377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 (ho : Odd 232) : ∃ p : ℕ, 232 ^ 2 < p ∧ p < (232 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_233 (ho : Odd 233) : ∃ p : ℕ, 233 ^ 2 < p ∧ p < (233 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨54293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 (ho : Odd 234) : ∃ p : ℕ, 234 ^ 2 < p ∧ p < (234 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_235 (ho : Odd 235) : ∃ p : ℕ, 235 ^ 2 < p ∧ p < (235 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨55229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 (ho : Odd 236) : ∃ p : ℕ, 236 ^ 2 < p ∧ p < (236 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_237 (ho : Odd 237) : ∃ p : ℕ, 237 ^ 2 < p ∧ p < (237 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨56171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_238 (ho : Odd 238) : ∃ p : ℕ, 238 ^ 2 < p ∧ p < (238 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_239 (ho : Odd 239) : ∃ p : ℕ, 239 ^ 2 < p ∧ p < (239 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨57131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (ho : Odd 240) : ∃ p : ℕ, 240 ^ 2 < p ∧ p < (240 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_241 (ho : Odd 241) : ∃ p : ℕ, 241 ^ 2 < p ∧ p < (241 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨58099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 (ho : Odd 242) : ∃ p : ℕ, 242 ^ 2 < p ∧ p < (242 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_243 (ho : Odd 243) : ∃ p : ℕ, 243 ^ 2 < p ∧ p < (243 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨59051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 (ho : Odd 244) : ∃ p : ℕ, 244 ^ 2 < p ∧ p < (244 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_245 (ho : Odd 245) : ∃ p : ℕ, 245 ^ 2 < p ∧ p < (245 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨60029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 (ho : Odd 246) : ∃ p : ℕ, 246 ^ 2 < p ∧ p < (246 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_247 (ho : Odd 247) : ∃ p : ℕ, 247 ^ 2 < p ∧ p < (247 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨61027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 (ho : Odd 248) : ∃ p : ℕ, 248 ^ 2 < p ∧ p < (248 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_249 (ho : Odd 249) : ∃ p : ℕ, 249 ^ 2 < p ∧ p < (249 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨62003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_250 (ho : Odd 250) : ∃ p : ℕ, 250 ^ 2 < p ∧ p < (250 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_251 (ho : Odd 251) : ∃ p : ℕ, 251 ^ 2 < p ∧ p < (251 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨63029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 (ho : Odd 252) : ∃ p : ℕ, 252 ^ 2 < p ∧ p < (252 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_253 (ho : Odd 253) : ∃ p : ℕ, 253 ^ 2 < p ∧ p < (253 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨64013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 (ho : Odd 254) : ∃ p : ℕ, 254 ^ 2 < p ∧ p < (254 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_255 (ho : Odd 255) : ∃ p : ℕ, 255 ^ 2 < p ∧ p < (255 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨65027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 (ho : Odd 256) : ∃ p : ℕ, 256 ^ 2 < p ∧ p < (256 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_257 (ho : Odd 257) : ∃ p : ℕ, 257 ^ 2 < p ∧ p < (257 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨66067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 (ho : Odd 258) : ∃ p : ℕ, 258 ^ 2 < p ∧ p < (258 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_259 (ho : Odd 259) : ∃ p : ℕ, 259 ^ 2 < p ∧ p < (259 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨67103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 (ho : Odd 260) : ∃ p : ℕ, 260 ^ 2 < p ∧ p < (260 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_261 (ho : Odd 261) : ∃ p : ℕ, 261 ^ 2 < p ∧ p < (261 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨68141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 (ho : Odd 262) : ∃ p : ℕ, 262 ^ 2 < p ∧ p < (262 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_263 (ho : Odd 263) : ∃ p : ℕ, 263 ^ 2 < p ∧ p < (263 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨69191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 (ho : Odd 264) : ∃ p : ℕ, 264 ^ 2 < p ∧ p < (264 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_265 (ho : Odd 265) : ∃ p : ℕ, 265 ^ 2 < p ∧ p < (265 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨70229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_266 (ho : Odd 266) : ∃ p : ℕ, 266 ^ 2 < p ∧ p < (266 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_267 (ho : Odd 267) : ∃ p : ℕ, 267 ^ 2 < p ∧ p < (267 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨71293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 (ho : Odd 268) : ∃ p : ℕ, 268 ^ 2 < p ∧ p < (268 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_269 (ho : Odd 269) : ∃ p : ℕ, 269 ^ 2 < p ∧ p < (269 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨72367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 (ho : Odd 270) : ∃ p : ℕ, 270 ^ 2 < p ∧ p < (270 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_271 (ho : Odd 271) : ∃ p : ℕ, 271 ^ 2 < p ∧ p < (271 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨73453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 (ho : Odd 272) : ∃ p : ℕ, 272 ^ 2 < p ∧ p < (272 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_273 (ho : Odd 273) : ∃ p : ℕ, 273 ^ 2 < p ∧ p < (273 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨74531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 (ho : Odd 274) : ∃ p : ℕ, 274 ^ 2 < p ∧ p < (274 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_275 (ho : Odd 275) : ∃ p : ℕ, 275 ^ 2 < p ∧ p < (275 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨75629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 (ho : Odd 276) : ∃ p : ℕ, 276 ^ 2 < p ∧ p < (276 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_277 (ho : Odd 277) : ∃ p : ℕ, 277 ^ 2 < p ∧ p < (277 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨76733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 (ho : Odd 278) : ∃ p : ℕ, 278 ^ 2 < p ∧ p < (278 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_279 (ho : Odd 279) : ∃ p : ℕ, 279 ^ 2 < p ∧ p < (279 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨77849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 (ho : Odd 280) : ∃ p : ℕ, 280 ^ 2 < p ∧ p < (280 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_281 (ho : Odd 281) : ∃ p : ℕ, 281 ^ 2 < p ∧ p < (281 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨78977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 (ho : Odd 282) : ∃ p : ℕ, 282 ^ 2 < p ∧ p < (282 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_283 (ho : Odd 283) : ∃ p : ℕ, 283 ^ 2 < p ∧ p < (283 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨80107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 (ho : Odd 284) : ∃ p : ℕ, 284 ^ 2 < p ∧ p < (284 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_285 (ho : Odd 285) : ∃ p : ℕ, 285 ^ 2 < p ∧ p < (285 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨81233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 (ho : Odd 286) : ∃ p : ℕ, 286 ^ 2 < p ∧ p < (286 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_287 (ho : Odd 287) : ∃ p : ℕ, 287 ^ 2 < p ∧ p < (287 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨82373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 (ho : Odd 288) : ∃ p : ℕ, 288 ^ 2 < p ∧ p < (288 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_289 (ho : Odd 289) : ∃ p : ℕ, 289 ^ 2 < p ∧ p < (289 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨83537, by norm_num, by norm_num, by norm_num⟩
private theorem exists_290 (ho : Odd 290) : ∃ p : ℕ, 290 ^ 2 < p ∧ p < (290 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_291 (ho : Odd 291) : ∃ p : ℕ, 291 ^ 2 < p ∧ p < (291 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨84691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 (ho : Odd 292) : ∃ p : ℕ, 292 ^ 2 < p ∧ p < (292 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_293 (ho : Odd 293) : ∃ p : ℕ, 293 ^ 2 < p ∧ p < (293 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨85853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 (ho : Odd 294) : ∃ p : ℕ, 294 ^ 2 < p ∧ p < (294 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_295 (ho : Odd 295) : ∃ p : ℕ, 295 ^ 2 < p ∧ p < (295 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨87037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 (ho : Odd 296) : ∃ p : ℕ, 296 ^ 2 < p ∧ p < (296 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_297 (ho : Odd 297) : ∃ p : ℕ, 297 ^ 2 < p ∧ p < (297 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨88211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 (ho : Odd 298) : ∃ p : ℕ, 298 ^ 2 < p ∧ p < (298 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_299 (ho : Odd 299) : ∃ p : ℕ, 299 ^ 2 < p ∧ p < (299 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨89413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 (ho : Odd 300) : ∃ p : ℕ, 300 ^ 2 < p ∧ p < (300 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_301 (ho : Odd 301) : ∃ p : ℕ, 301 ^ 2 < p ∧ p < (301 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨90617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 (ho : Odd 302) : ∃ p : ℕ, 302 ^ 2 < p ∧ p < (302 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_303 (ho : Odd 303) : ∃ p : ℕ, 303 ^ 2 < p ∧ p < (303 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨91811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 (ho : Odd 304) : ∃ p : ℕ, 304 ^ 2 < p ∧ p < (304 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_305 (ho : Odd 305) : ∃ p : ℕ, 305 ^ 2 < p ∧ p < (305 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨93047, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 (ho : Odd 306) : ∃ p : ℕ, 306 ^ 2 < p ∧ p < (306 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_307 (ho : Odd 307) : ∃ p : ℕ, 307 ^ 2 < p ∧ p < (307 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨94253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 (ho : Odd 308) : ∃ p : ℕ, 308 ^ 2 < p ∧ p < (308 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_309 (ho : Odd 309) : ∃ p : ℕ, 309 ^ 2 < p ∧ p < (309 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨95483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 (ho : Odd 310) : ∃ p : ℕ, 310 ^ 2 < p ∧ p < (310 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_311 (ho : Odd 311) : ∃ p : ℕ, 311 ^ 2 < p ∧ p < (311 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨96731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 (ho : Odd 312) : ∃ p : ℕ, 312 ^ 2 < p ∧ p < (312 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_313 (ho : Odd 313) : ∃ p : ℕ, 313 ^ 2 < p ∧ p < (313 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨97973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 (ho : Odd 314) : ∃ p : ℕ, 314 ^ 2 < p ∧ p < (314 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_315 (ho : Odd 315) : ∃ p : ℕ, 315 ^ 2 < p ∧ p < (315 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨99233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 (ho : Odd 316) : ∃ p : ℕ, 316 ^ 2 < p ∧ p < (316 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_317 (ho : Odd 317) : ∃ p : ℕ, 317 ^ 2 < p ∧ p < (317 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨100493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 (ho : Odd 318) : ∃ p : ℕ, 318 ^ 2 < p ∧ p < (318 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_319 (ho : Odd 319) : ∃ p : ℕ, 319 ^ 2 < p ∧ p < (319 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨101771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 (ho : Odd 320) : ∃ p : ℕ, 320 ^ 2 < p ∧ p < (320 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_321 (ho : Odd 321) : ∃ p : ℕ, 321 ^ 2 < p ∧ p < (321 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨103043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 (ho : Odd 322) : ∃ p : ℕ, 322 ^ 2 < p ∧ p < (322 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_323 (ho : Odd 323) : ∃ p : ℕ, 323 ^ 2 < p ∧ p < (323 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨104347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 (ho : Odd 324) : ∃ p : ℕ, 324 ^ 2 < p ∧ p < (324 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_325 (ho : Odd 325) : ∃ p : ℕ, 325 ^ 2 < p ∧ p < (325 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨105649, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 (ho : Odd 326) : ∃ p : ℕ, 326 ^ 2 < p ∧ p < (326 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_327 (ho : Odd 327) : ∃ p : ℕ, 327 ^ 2 < p ∧ p < (327 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨106937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 (ho : Odd 328) : ∃ p : ℕ, 328 ^ 2 < p ∧ p < (328 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_329 (ho : Odd 329) : ∃ p : ℕ, 329 ^ 2 < p ∧ p < (329 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨108247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 (ho : Odd 330) : ∃ p : ℕ, 330 ^ 2 < p ∧ p < (330 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_331 (ho : Odd 331) : ∃ p : ℕ, 331 ^ 2 < p ∧ p < (331 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨109567, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 (ho : Odd 332) : ∃ p : ℕ, 332 ^ 2 < p ∧ p < (332 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_333 (ho : Odd 333) : ∃ p : ℕ, 333 ^ 2 < p ∧ p < (333 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨110899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 (ho : Odd 334) : ∃ p : ℕ, 334 ^ 2 < p ∧ p < (334 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_335 (ho : Odd 335) : ∃ p : ℕ, 335 ^ 2 < p ∧ p < (335 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨112237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 (ho : Odd 336) : ∃ p : ℕ, 336 ^ 2 < p ∧ p < (336 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_337 (ho : Odd 337) : ∃ p : ℕ, 337 ^ 2 < p ∧ p < (337 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨113591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 (ho : Odd 338) : ∃ p : ℕ, 338 ^ 2 < p ∧ p < (338 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_339 (ho : Odd 339) : ∃ p : ℕ, 339 ^ 2 < p ∧ p < (339 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨114941, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 (ho : Odd 340) : ∃ p : ℕ, 340 ^ 2 < p ∧ p < (340 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_341 (ho : Odd 341) : ∃ p : ℕ, 341 ^ 2 < p ∧ p < (341 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨116293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 (ho : Odd 342) : ∃ p : ℕ, 342 ^ 2 < p ∧ p < (342 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_343 (ho : Odd 343) : ∃ p : ℕ, 343 ^ 2 < p ∧ p < (343 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨117659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 (ho : Odd 344) : ∃ p : ℕ, 344 ^ 2 < p ∧ p < (344 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_345 (ho : Odd 345) : ∃ p : ℕ, 345 ^ 2 < p ∧ p < (345 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨119027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 (ho : Odd 346) : ∃ p : ℕ, 346 ^ 2 < p ∧ p < (346 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_347 (ho : Odd 347) : ∃ p : ℕ, 347 ^ 2 < p ∧ p < (347 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨120413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (ho : Odd 348) : ∃ p : ℕ, 348 ^ 2 < p ∧ p < (348 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_349 (ho : Odd 349) : ∃ p : ℕ, 349 ^ 2 < p ∧ p < (349 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨121843, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 (ho : Odd 350) : ∃ p : ℕ, 350 ^ 2 < p ∧ p < (350 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_351 (ho : Odd 351) : ∃ p : ℕ, 351 ^ 2 < p ∧ p < (351 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨123203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 (ho : Odd 352) : ∃ p : ℕ, 352 ^ 2 < p ∧ p < (352 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_353 (ho : Odd 353) : ∃ p : ℕ, 353 ^ 2 < p ∧ p < (353 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨124633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 (ho : Odd 354) : ∃ p : ℕ, 354 ^ 2 < p ∧ p < (354 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_355 (ho : Odd 355) : ∃ p : ℕ, 355 ^ 2 < p ∧ p < (355 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨126031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 (ho : Odd 356) : ∃ p : ℕ, 356 ^ 2 < p ∧ p < (356 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_357 (ho : Odd 357) : ∃ p : ℕ, 357 ^ 2 < p ∧ p < (357 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨127453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 (ho : Odd 358) : ∃ p : ℕ, 358 ^ 2 < p ∧ p < (358 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_359 (ho : Odd 359) : ∃ p : ℕ, 359 ^ 2 < p ∧ p < (359 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨128903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (ho : Odd 360) : ∃ p : ℕ, 360 ^ 2 < p ∧ p < (360 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_361 (ho : Odd 361) : ∃ p : ℕ, 361 ^ 2 < p ∧ p < (361 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨130337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 (ho : Odd 362) : ∃ p : ℕ, 362 ^ 2 < p ∧ p < (362 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_363 (ho : Odd 363) : ∃ p : ℕ, 363 ^ 2 < p ∧ p < (363 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨131771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_214_233 (m : ℕ) (hlo : 214 ≤ m) (hhi : m ≤ 233) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
  · exact exists_214 ho
  · exact exists_215 ho
  · exact exists_216 ho
  · exact exists_217 ho
  · exact exists_218 ho
  · exact exists_219 ho
  · exact exists_220 ho
  · exact exists_221 ho
  · exact exists_222 ho
  · exact exists_223 ho
  · exact exists_224 ho
  · exact exists_225 ho
  · exact exists_226 ho
  · exact exists_227 ho
  · exact exists_228 ho
  · exact exists_229 ho
  · exact exists_230 ho
  · exact exists_231 ho
  · exact exists_232 ho
  · exact exists_233 ho
private theorem exists_block_234_253 (m : ℕ) (hlo : 234 ≤ m) (hhi : m ≤ 253) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
  · exact exists_247 ho
  · exact exists_248 ho
  · exact exists_249 ho
  · exact exists_250 ho
  · exact exists_251 ho
  · exact exists_252 ho
  · exact exists_253 ho
private theorem exists_block_254_273 (m : ℕ) (hlo : 254 ≤ m) (hhi : m ≤ 273) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
  · exact exists_267 ho
  · exact exists_268 ho
  · exact exists_269 ho
  · exact exists_270 ho
  · exact exists_271 ho
  · exact exists_272 ho
  · exact exists_273 ho
private theorem exists_block_274_293 (m : ℕ) (hlo : 274 ≤ m) (hhi : m ≤ 293) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
  · exact exists_287 ho
  · exact exists_288 ho
  · exact exists_289 ho
  · exact exists_290 ho
  · exact exists_291 ho
  · exact exists_292 ho
  · exact exists_293 ho
private theorem exists_block_294_313 (m : ℕ) (hlo : 294 ≤ m) (hhi : m ≤ 313) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
  · exact exists_307 ho
  · exact exists_308 ho
  · exact exists_309 ho
  · exact exists_310 ho
  · exact exists_311 ho
  · exact exists_312 ho
  · exact exists_313 ho
private theorem exists_block_314_333 (m : ℕ) (hlo : 314 ≤ m) (hhi : m ≤ 333) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
  · exact exists_327 ho
  · exact exists_328 ho
  · exact exists_329 ho
  · exact exists_330 ho
  · exact exists_331 ho
  · exact exists_332 ho
  · exact exists_333 ho
private theorem exists_block_334_353 (m : ℕ) (hlo : 334 ≤ m) (hhi : m ≤ 353) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
  · exact exists_347 ho
  · exact exists_348 ho
  · exact exists_349 ho
  · exact exists_350 ho
  · exact exists_351 ho
  · exact exists_352 ho
  · exact exists_353 ho
private theorem exists_block_354_363 (m : ℕ) (hlo : 354 ≤ m) (hhi : m ≤ 363) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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

private theorem exists_of_range (m : ℕ) (hn : 213 < m) (hN : m ≤ 363) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  rcases Nat.lt_or_ge m 234 with h234 | h234
  · exact exists_block_214_233 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h234) ho
  rcases Nat.lt_or_ge m 254 with h254 | h254
  · exact exists_block_234_253 m h234 (Nat.lt_succ_iff.mp h254) ho
  rcases Nat.lt_or_ge m 274 with h274 | h274
  · exact exists_block_254_273 m h254 (Nat.lt_succ_iff.mp h274) ho
  rcases Nat.lt_or_ge m 294 with h294 | h294
  · exact exists_block_274_293 m h274 (Nat.lt_succ_iff.mp h294) ho
  rcases Nat.lt_or_ge m 314 with h314 | h314
  · exact exists_block_294_313 m h294 (Nat.lt_succ_iff.mp h314) ho
  rcases Nat.lt_or_ge m 334 with h334 | h334
  · exact exists_block_314_333 m h314 (Nat.lt_succ_iff.mp h334) ho
  rcases Nat.lt_or_ge m 354 with h354 | h354
  · exact exists_block_334_353 m h334 (Nat.lt_succ_iff.mp h354) ho
  exact exists_block_354_363 m h354 hN ho

def H1 : Prop :=
  ∀ m : ℕ, 213 < m → m ≤ 363 → Odd m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p

def H2 : Prop :=
  ∀ m : ℕ, 363 < m → Odd m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p

theorem H1_holds : H1 := by
  intro m hn hN ho
  exact exists_of_range m hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a056927_R1_H2_R1.H2 := by
  intro h1 h2 m hm ho
  rcases Nat.lt_or_ge 363 m with h | h
  · exact h2 m h ho
  · exact h1 m hm h ho

end OMA.R_oeis_a056927_R1_H2_R1_H2_R1
