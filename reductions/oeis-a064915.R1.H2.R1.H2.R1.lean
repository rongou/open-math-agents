import OMAReductions.R_oeis_a064915_R1_H2_R1
import Mathlib

/-
  Every m with 210 < m ≤ 360 and ¬ 5 ∣ m has a prime q with 6m - 25q prime.
  The leftover is every such m > 360.
-/

namespace OMA.R_oeis_a064915_R1_H2_R1_H2_R1

private theorem exists_211 (hd : (¬ 5 ∣ 211)) : ∃ q : ℕ, q.Prime ∧ (6 * 211 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_212 (hd : (¬ 5 ∣ 212)) : ∃ q : ℕ, q.Prime ∧ (6 * 212 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_213 (hd : (¬ 5 ∣ 213)) : ∃ q : ℕ, q.Prime ∧ (6 * 213 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_214 (hd : (¬ 5 ∣ 214)) : ∃ q : ℕ, q.Prime ∧ (6 * 214 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_215 (hd : (¬ 5 ∣ 215)) : ∃ q : ℕ, q.Prime ∧ (6 * 215 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_216 (hd : (¬ 5 ∣ 216)) : ∃ q : ℕ, q.Prime ∧ (6 * 216 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_217 (hd : (¬ 5 ∣ 217)) : ∃ q : ℕ, q.Prime ∧ (6 * 217 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_218 (hd : (¬ 5 ∣ 218)) : ∃ q : ℕ, q.Prime ∧ (6 * 218 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_219 (hd : (¬ 5 ∣ 219)) : ∃ q : ℕ, q.Prime ∧ (6 * 219 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_220 (hd : (¬ 5 ∣ 220)) : ∃ q : ℕ, q.Prime ∧ (6 * 220 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_221 (hd : (¬ 5 ∣ 221)) : ∃ q : ℕ, q.Prime ∧ (6 * 221 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_222 (hd : (¬ 5 ∣ 222)) : ∃ q : ℕ, q.Prime ∧ (6 * 222 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_223 (hd : (¬ 5 ∣ 223)) : ∃ q : ℕ, q.Prime ∧ (6 * 223 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_224 (hd : (¬ 5 ∣ 224)) : ∃ q : ℕ, q.Prime ∧ (6 * 224 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_225 (hd : (¬ 5 ∣ 225)) : ∃ q : ℕ, q.Prime ∧ (6 * 225 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_226 (hd : (¬ 5 ∣ 226)) : ∃ q : ℕ, q.Prime ∧ (6 * 226 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_227 (hd : (¬ 5 ∣ 227)) : ∃ q : ℕ, q.Prime ∧ (6 * 227 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_228 (hd : (¬ 5 ∣ 228)) : ∃ q : ℕ, q.Prime ∧ (6 * 228 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_229 (hd : (¬ 5 ∣ 229)) : ∃ q : ℕ, q.Prime ∧ (6 * 229 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_230 (hd : (¬ 5 ∣ 230)) : ∃ q : ℕ, q.Prime ∧ (6 * 230 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_231 (hd : (¬ 5 ∣ 231)) : ∃ q : ℕ, q.Prime ∧ (6 * 231 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_232 (hd : (¬ 5 ∣ 232)) : ∃ q : ℕ, q.Prime ∧ (6 * 232 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_233 (hd : (¬ 5 ∣ 233)) : ∃ q : ℕ, q.Prime ∧ (6 * 233 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_234 (hd : (¬ 5 ∣ 234)) : ∃ q : ℕ, q.Prime ∧ (6 * 234 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_235 (hd : (¬ 5 ∣ 235)) : ∃ q : ℕ, q.Prime ∧ (6 * 235 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_236 (hd : (¬ 5 ∣ 236)) : ∃ q : ℕ, q.Prime ∧ (6 * 236 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_237 (hd : (¬ 5 ∣ 237)) : ∃ q : ℕ, q.Prime ∧ (6 * 237 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_238 (hd : (¬ 5 ∣ 238)) : ∃ q : ℕ, q.Prime ∧ (6 * 238 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_239 (hd : (¬ 5 ∣ 239)) : ∃ q : ℕ, q.Prime ∧ (6 * 239 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_240 (hd : (¬ 5 ∣ 240)) : ∃ q : ℕ, q.Prime ∧ (6 * 240 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_241 (hd : (¬ 5 ∣ 241)) : ∃ q : ℕ, q.Prime ∧ (6 * 241 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_242 (hd : (¬ 5 ∣ 242)) : ∃ q : ℕ, q.Prime ∧ (6 * 242 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_243 (hd : (¬ 5 ∣ 243)) : ∃ q : ℕ, q.Prime ∧ (6 * 243 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_244 (hd : (¬ 5 ∣ 244)) : ∃ q : ℕ, q.Prime ∧ (6 * 244 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_245 (hd : (¬ 5 ∣ 245)) : ∃ q : ℕ, q.Prime ∧ (6 * 245 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_246 (hd : (¬ 5 ∣ 246)) : ∃ q : ℕ, q.Prime ∧ (6 * 246 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_247 (hd : (¬ 5 ∣ 247)) : ∃ q : ℕ, q.Prime ∧ (6 * 247 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_248 (hd : (¬ 5 ∣ 248)) : ∃ q : ℕ, q.Prime ∧ (6 * 248 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_249 (hd : (¬ 5 ∣ 249)) : ∃ q : ℕ, q.Prime ∧ (6 * 249 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_250 (hd : (¬ 5 ∣ 250)) : ∃ q : ℕ, q.Prime ∧ (6 * 250 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_251 (hd : (¬ 5 ∣ 251)) : ∃ q : ℕ, q.Prime ∧ (6 * 251 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_252 (hd : (¬ 5 ∣ 252)) : ∃ q : ℕ, q.Prime ∧ (6 * 252 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_253 (hd : (¬ 5 ∣ 253)) : ∃ q : ℕ, q.Prime ∧ (6 * 253 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_254 (hd : (¬ 5 ∣ 254)) : ∃ q : ℕ, q.Prime ∧ (6 * 254 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_255 (hd : (¬ 5 ∣ 255)) : ∃ q : ℕ, q.Prime ∧ (6 * 255 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_256 (hd : (¬ 5 ∣ 256)) : ∃ q : ℕ, q.Prime ∧ (6 * 256 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_257 (hd : (¬ 5 ∣ 257)) : ∃ q : ℕ, q.Prime ∧ (6 * 257 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_258 (hd : (¬ 5 ∣ 258)) : ∃ q : ℕ, q.Prime ∧ (6 * 258 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_259 (hd : (¬ 5 ∣ 259)) : ∃ q : ℕ, q.Prime ∧ (6 * 259 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_260 (hd : (¬ 5 ∣ 260)) : ∃ q : ℕ, q.Prime ∧ (6 * 260 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_261 (hd : (¬ 5 ∣ 261)) : ∃ q : ℕ, q.Prime ∧ (6 * 261 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_262 (hd : (¬ 5 ∣ 262)) : ∃ q : ℕ, q.Prime ∧ (6 * 262 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_263 (hd : (¬ 5 ∣ 263)) : ∃ q : ℕ, q.Prime ∧ (6 * 263 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_264 (hd : (¬ 5 ∣ 264)) : ∃ q : ℕ, q.Prime ∧ (6 * 264 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_265 (hd : (¬ 5 ∣ 265)) : ∃ q : ℕ, q.Prime ∧ (6 * 265 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_266 (hd : (¬ 5 ∣ 266)) : ∃ q : ℕ, q.Prime ∧ (6 * 266 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_267 (hd : (¬ 5 ∣ 267)) : ∃ q : ℕ, q.Prime ∧ (6 * 267 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_268 (hd : (¬ 5 ∣ 268)) : ∃ q : ℕ, q.Prime ∧ (6 * 268 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_269 (hd : (¬ 5 ∣ 269)) : ∃ q : ℕ, q.Prime ∧ (6 * 269 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_270 (hd : (¬ 5 ∣ 270)) : ∃ q : ℕ, q.Prime ∧ (6 * 270 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_271 (hd : (¬ 5 ∣ 271)) : ∃ q : ℕ, q.Prime ∧ (6 * 271 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_272 (hd : (¬ 5 ∣ 272)) : ∃ q : ℕ, q.Prime ∧ (6 * 272 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_273 (hd : (¬ 5 ∣ 273)) : ∃ q : ℕ, q.Prime ∧ (6 * 273 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_274 (hd : (¬ 5 ∣ 274)) : ∃ q : ℕ, q.Prime ∧ (6 * 274 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_275 (hd : (¬ 5 ∣ 275)) : ∃ q : ℕ, q.Prime ∧ (6 * 275 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_276 (hd : (¬ 5 ∣ 276)) : ∃ q : ℕ, q.Prime ∧ (6 * 276 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_277 (hd : (¬ 5 ∣ 277)) : ∃ q : ℕ, q.Prime ∧ (6 * 277 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_278 (hd : (¬ 5 ∣ 278)) : ∃ q : ℕ, q.Prime ∧ (6 * 278 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_279 (hd : (¬ 5 ∣ 279)) : ∃ q : ℕ, q.Prime ∧ (6 * 279 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_280 (hd : (¬ 5 ∣ 280)) : ∃ q : ℕ, q.Prime ∧ (6 * 280 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_281 (hd : (¬ 5 ∣ 281)) : ∃ q : ℕ, q.Prime ∧ (6 * 281 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_282 (hd : (¬ 5 ∣ 282)) : ∃ q : ℕ, q.Prime ∧ (6 * 282 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_283 (hd : (¬ 5 ∣ 283)) : ∃ q : ℕ, q.Prime ∧ (6 * 283 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_284 (hd : (¬ 5 ∣ 284)) : ∃ q : ℕ, q.Prime ∧ (6 * 284 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_285 (hd : (¬ 5 ∣ 285)) : ∃ q : ℕ, q.Prime ∧ (6 * 285 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_286 (hd : (¬ 5 ∣ 286)) : ∃ q : ℕ, q.Prime ∧ (6 * 286 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_287 (hd : (¬ 5 ∣ 287)) : ∃ q : ℕ, q.Prime ∧ (6 * 287 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_288 (hd : (¬ 5 ∣ 288)) : ∃ q : ℕ, q.Prime ∧ (6 * 288 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_289 (hd : (¬ 5 ∣ 289)) : ∃ q : ℕ, q.Prime ∧ (6 * 289 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_290 (hd : (¬ 5 ∣ 290)) : ∃ q : ℕ, q.Prime ∧ (6 * 290 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_291 (hd : (¬ 5 ∣ 291)) : ∃ q : ℕ, q.Prime ∧ (6 * 291 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_292 (hd : (¬ 5 ∣ 292)) : ∃ q : ℕ, q.Prime ∧ (6 * 292 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_293 (hd : (¬ 5 ∣ 293)) : ∃ q : ℕ, q.Prime ∧ (6 * 293 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_294 (hd : (¬ 5 ∣ 294)) : ∃ q : ℕ, q.Prime ∧ (6 * 294 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_295 (hd : (¬ 5 ∣ 295)) : ∃ q : ℕ, q.Prime ∧ (6 * 295 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_296 (hd : (¬ 5 ∣ 296)) : ∃ q : ℕ, q.Prime ∧ (6 * 296 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_297 (hd : (¬ 5 ∣ 297)) : ∃ q : ℕ, q.Prime ∧ (6 * 297 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_298 (hd : (¬ 5 ∣ 298)) : ∃ q : ℕ, q.Prime ∧ (6 * 298 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_299 (hd : (¬ 5 ∣ 299)) : ∃ q : ℕ, q.Prime ∧ (6 * 299 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_300 (hd : (¬ 5 ∣ 300)) : ∃ q : ℕ, q.Prime ∧ (6 * 300 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_301 (hd : (¬ 5 ∣ 301)) : ∃ q : ℕ, q.Prime ∧ (6 * 301 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_302 (hd : (¬ 5 ∣ 302)) : ∃ q : ℕ, q.Prime ∧ (6 * 302 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_303 (hd : (¬ 5 ∣ 303)) : ∃ q : ℕ, q.Prime ∧ (6 * 303 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_304 (hd : (¬ 5 ∣ 304)) : ∃ q : ℕ, q.Prime ∧ (6 * 304 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_305 (hd : (¬ 5 ∣ 305)) : ∃ q : ℕ, q.Prime ∧ (6 * 305 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_306 (hd : (¬ 5 ∣ 306)) : ∃ q : ℕ, q.Prime ∧ (6 * 306 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_307 (hd : (¬ 5 ∣ 307)) : ∃ q : ℕ, q.Prime ∧ (6 * 307 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_308 (hd : (¬ 5 ∣ 308)) : ∃ q : ℕ, q.Prime ∧ (6 * 308 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_309 (hd : (¬ 5 ∣ 309)) : ∃ q : ℕ, q.Prime ∧ (6 * 309 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_310 (hd : (¬ 5 ∣ 310)) : ∃ q : ℕ, q.Prime ∧ (6 * 310 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_311 (hd : (¬ 5 ∣ 311)) : ∃ q : ℕ, q.Prime ∧ (6 * 311 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_312 (hd : (¬ 5 ∣ 312)) : ∃ q : ℕ, q.Prime ∧ (6 * 312 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_313 (hd : (¬ 5 ∣ 313)) : ∃ q : ℕ, q.Prime ∧ (6 * 313 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_314 (hd : (¬ 5 ∣ 314)) : ∃ q : ℕ, q.Prime ∧ (6 * 314 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_315 (hd : (¬ 5 ∣ 315)) : ∃ q : ℕ, q.Prime ∧ (6 * 315 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_316 (hd : (¬ 5 ∣ 316)) : ∃ q : ℕ, q.Prime ∧ (6 * 316 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_317 (hd : (¬ 5 ∣ 317)) : ∃ q : ℕ, q.Prime ∧ (6 * 317 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_318 (hd : (¬ 5 ∣ 318)) : ∃ q : ℕ, q.Prime ∧ (6 * 318 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_319 (hd : (¬ 5 ∣ 319)) : ∃ q : ℕ, q.Prime ∧ (6 * 319 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_320 (hd : (¬ 5 ∣ 320)) : ∃ q : ℕ, q.Prime ∧ (6 * 320 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_321 (hd : (¬ 5 ∣ 321)) : ∃ q : ℕ, q.Prime ∧ (6 * 321 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_322 (hd : (¬ 5 ∣ 322)) : ∃ q : ℕ, q.Prime ∧ (6 * 322 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_323 (hd : (¬ 5 ∣ 323)) : ∃ q : ℕ, q.Prime ∧ (6 * 323 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_324 (hd : (¬ 5 ∣ 324)) : ∃ q : ℕ, q.Prime ∧ (6 * 324 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_325 (hd : (¬ 5 ∣ 325)) : ∃ q : ℕ, q.Prime ∧ (6 * 325 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_326 (hd : (¬ 5 ∣ 326)) : ∃ q : ℕ, q.Prime ∧ (6 * 326 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_327 (hd : (¬ 5 ∣ 327)) : ∃ q : ℕ, q.Prime ∧ (6 * 327 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_328 (hd : (¬ 5 ∣ 328)) : ∃ q : ℕ, q.Prime ∧ (6 * 328 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_329 (hd : (¬ 5 ∣ 329)) : ∃ q : ℕ, q.Prime ∧ (6 * 329 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_330 (hd : (¬ 5 ∣ 330)) : ∃ q : ℕ, q.Prime ∧ (6 * 330 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_331 (hd : (¬ 5 ∣ 331)) : ∃ q : ℕ, q.Prime ∧ (6 * 331 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_332 (hd : (¬ 5 ∣ 332)) : ∃ q : ℕ, q.Prime ∧ (6 * 332 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_333 (hd : (¬ 5 ∣ 333)) : ∃ q : ℕ, q.Prime ∧ (6 * 333 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_334 (hd : (¬ 5 ∣ 334)) : ∃ q : ℕ, q.Prime ∧ (6 * 334 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_335 (hd : (¬ 5 ∣ 335)) : ∃ q : ℕ, q.Prime ∧ (6 * 335 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_336 (hd : (¬ 5 ∣ 336)) : ∃ q : ℕ, q.Prime ∧ (6 * 336 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_337 (hd : (¬ 5 ∣ 337)) : ∃ q : ℕ, q.Prime ∧ (6 * 337 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_338 (hd : (¬ 5 ∣ 338)) : ∃ q : ℕ, q.Prime ∧ (6 * 338 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_339 (hd : (¬ 5 ∣ 339)) : ∃ q : ℕ, q.Prime ∧ (6 * 339 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_340 (hd : (¬ 5 ∣ 340)) : ∃ q : ℕ, q.Prime ∧ (6 * 340 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_341 (hd : (¬ 5 ∣ 341)) : ∃ q : ℕ, q.Prime ∧ (6 * 341 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_342 (hd : (¬ 5 ∣ 342)) : ∃ q : ℕ, q.Prime ∧ (6 * 342 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_343 (hd : (¬ 5 ∣ 343)) : ∃ q : ℕ, q.Prime ∧ (6 * 343 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_344 (hd : (¬ 5 ∣ 344)) : ∃ q : ℕ, q.Prime ∧ (6 * 344 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_345 (hd : (¬ 5 ∣ 345)) : ∃ q : ℕ, q.Prime ∧ (6 * 345 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_346 (hd : (¬ 5 ∣ 346)) : ∃ q : ℕ, q.Prime ∧ (6 * 346 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_347 (hd : (¬ 5 ∣ 347)) : ∃ q : ℕ, q.Prime ∧ (6 * 347 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_348 (hd : (¬ 5 ∣ 348)) : ∃ q : ℕ, q.Prime ∧ (6 * 348 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_349 (hd : (¬ 5 ∣ 349)) : ∃ q : ℕ, q.Prime ∧ (6 * 349 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_350 (hd : (¬ 5 ∣ 350)) : ∃ q : ℕ, q.Prime ∧ (6 * 350 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_351 (hd : (¬ 5 ∣ 351)) : ∃ q : ℕ, q.Prime ∧ (6 * 351 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_352 (hd : (¬ 5 ∣ 352)) : ∃ q : ℕ, q.Prime ∧ (6 * 352 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_353 (hd : (¬ 5 ∣ 353)) : ∃ q : ℕ, q.Prime ∧ (6 * 353 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_354 (hd : (¬ 5 ∣ 354)) : ∃ q : ℕ, q.Prime ∧ (6 * 354 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_355 (hd : (¬ 5 ∣ 355)) : ∃ q : ℕ, q.Prime ∧ (6 * 355 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_356 (hd : (¬ 5 ∣ 356)) : ∃ q : ℕ, q.Prime ∧ (6 * 356 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_357 (hd : (¬ 5 ∣ 357)) : ∃ q : ℕ, q.Prime ∧ (6 * 357 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_358 (hd : (¬ 5 ∣ 358)) : ∃ q : ℕ, q.Prime ∧ (6 * 358 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_359 (hd : (¬ 5 ∣ 359)) : ∃ q : ℕ, q.Prime ∧ (6 * 359 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_360 (hd : (¬ 5 ∣ 360)) : ∃ q : ℕ, q.Prime ∧ (6 * 360 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_block_211_230 (m : ℕ) (hlo : 211 ≤ m) (hhi : m ≤ 230) (hd : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_211 hd
  · exact exists_212 hd
  · exact exists_213 hd
  · exact exists_214 hd
  · exact exists_215 hd
  · exact exists_216 hd
  · exact exists_217 hd
  · exact exists_218 hd
  · exact exists_219 hd
  · exact exists_220 hd
  · exact exists_221 hd
  · exact exists_222 hd
  · exact exists_223 hd
  · exact exists_224 hd
  · exact exists_225 hd
  · exact exists_226 hd
  · exact exists_227 hd
  · exact exists_228 hd
  · exact exists_229 hd
  · exact exists_230 hd
private theorem exists_block_231_250 (m : ℕ) (hlo : 231 ≤ m) (hhi : m ≤ 250) (hd : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_231 hd
  · exact exists_232 hd
  · exact exists_233 hd
  · exact exists_234 hd
  · exact exists_235 hd
  · exact exists_236 hd
  · exact exists_237 hd
  · exact exists_238 hd
  · exact exists_239 hd
  · exact exists_240 hd
  · exact exists_241 hd
  · exact exists_242 hd
  · exact exists_243 hd
  · exact exists_244 hd
  · exact exists_245 hd
  · exact exists_246 hd
  · exact exists_247 hd
  · exact exists_248 hd
  · exact exists_249 hd
  · exact exists_250 hd
private theorem exists_block_251_270 (m : ℕ) (hlo : 251 ≤ m) (hhi : m ≤ 270) (hd : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_251 hd
  · exact exists_252 hd
  · exact exists_253 hd
  · exact exists_254 hd
  · exact exists_255 hd
  · exact exists_256 hd
  · exact exists_257 hd
  · exact exists_258 hd
  · exact exists_259 hd
  · exact exists_260 hd
  · exact exists_261 hd
  · exact exists_262 hd
  · exact exists_263 hd
  · exact exists_264 hd
  · exact exists_265 hd
  · exact exists_266 hd
  · exact exists_267 hd
  · exact exists_268 hd
  · exact exists_269 hd
  · exact exists_270 hd
private theorem exists_block_271_290 (m : ℕ) (hlo : 271 ≤ m) (hhi : m ≤ 290) (hd : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_271 hd
  · exact exists_272 hd
  · exact exists_273 hd
  · exact exists_274 hd
  · exact exists_275 hd
  · exact exists_276 hd
  · exact exists_277 hd
  · exact exists_278 hd
  · exact exists_279 hd
  · exact exists_280 hd
  · exact exists_281 hd
  · exact exists_282 hd
  · exact exists_283 hd
  · exact exists_284 hd
  · exact exists_285 hd
  · exact exists_286 hd
  · exact exists_287 hd
  · exact exists_288 hd
  · exact exists_289 hd
  · exact exists_290 hd
private theorem exists_block_291_310 (m : ℕ) (hlo : 291 ≤ m) (hhi : m ≤ 310) (hd : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_291 hd
  · exact exists_292 hd
  · exact exists_293 hd
  · exact exists_294 hd
  · exact exists_295 hd
  · exact exists_296 hd
  · exact exists_297 hd
  · exact exists_298 hd
  · exact exists_299 hd
  · exact exists_300 hd
  · exact exists_301 hd
  · exact exists_302 hd
  · exact exists_303 hd
  · exact exists_304 hd
  · exact exists_305 hd
  · exact exists_306 hd
  · exact exists_307 hd
  · exact exists_308 hd
  · exact exists_309 hd
  · exact exists_310 hd
private theorem exists_block_311_330 (m : ℕ) (hlo : 311 ≤ m) (hhi : m ≤ 330) (hd : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_311 hd
  · exact exists_312 hd
  · exact exists_313 hd
  · exact exists_314 hd
  · exact exists_315 hd
  · exact exists_316 hd
  · exact exists_317 hd
  · exact exists_318 hd
  · exact exists_319 hd
  · exact exists_320 hd
  · exact exists_321 hd
  · exact exists_322 hd
  · exact exists_323 hd
  · exact exists_324 hd
  · exact exists_325 hd
  · exact exists_326 hd
  · exact exists_327 hd
  · exact exists_328 hd
  · exact exists_329 hd
  · exact exists_330 hd
private theorem exists_block_331_350 (m : ℕ) (hlo : 331 ≤ m) (hhi : m ≤ 350) (hd : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_331 hd
  · exact exists_332 hd
  · exact exists_333 hd
  · exact exists_334 hd
  · exact exists_335 hd
  · exact exists_336 hd
  · exact exists_337 hd
  · exact exists_338 hd
  · exact exists_339 hd
  · exact exists_340 hd
  · exact exists_341 hd
  · exact exists_342 hd
  · exact exists_343 hd
  · exact exists_344 hd
  · exact exists_345 hd
  · exact exists_346 hd
  · exact exists_347 hd
  · exact exists_348 hd
  · exact exists_349 hd
  · exact exists_350 hd
private theorem exists_block_351_360 (m : ℕ) (hlo : 351 ≤ m) (hhi : m ≤ 360) (hd : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_351 hd
  · exact exists_352 hd
  · exact exists_353 hd
  · exact exists_354 hd
  · exact exists_355 hd
  · exact exists_356 hd
  · exact exists_357 hd
  · exact exists_358 hd
  · exact exists_359 hd
  · exact exists_360 hd

private theorem exists_of_range (m : ℕ) (hn : 210 < m) (hN : m ≤ 360) (hd : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  rcases Nat.lt_or_ge m 231 with h231 | h231
  · exact exists_block_211_230 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h231) hd
  rcases Nat.lt_or_ge m 251 with h251 | h251
  · exact exists_block_231_250 m h231 (Nat.lt_succ_iff.mp h251) hd
  rcases Nat.lt_or_ge m 271 with h271 | h271
  · exact exists_block_251_270 m h251 (Nat.lt_succ_iff.mp h271) hd
  rcases Nat.lt_or_ge m 291 with h291 | h291
  · exact exists_block_271_290 m h271 (Nat.lt_succ_iff.mp h291) hd
  rcases Nat.lt_or_ge m 311 with h311 | h311
  · exact exists_block_291_310 m h291 (Nat.lt_succ_iff.mp h311) hd
  rcases Nat.lt_or_ge m 331 with h331 | h331
  · exact exists_block_311_330 m h311 (Nat.lt_succ_iff.mp h331) hd
  rcases Nat.lt_or_ge m 351 with h351 | h351
  · exact exists_block_331_350 m h331 (Nat.lt_succ_iff.mp h351) hd
  exact exists_block_351_360 m h351 hN hd

def H1 : Prop :=
  ∀ m : ℕ, 210 < m → m ≤ 360 → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

def H2 : Prop :=
  ∀ m : ℕ, 360 < m → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

theorem H1_holds : H1 := by
  intro m hn hN hd
  exact exists_of_range m hn hN hd

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1.H2 := by
  intro h1 h2 m hm hd
  rcases Nat.lt_or_ge 360 m with h | h
  · exact h2 m h hd
  · exact h1 m hm h hd

end OMA.R_oeis_a064915_R1_H2_R1_H2_R1
