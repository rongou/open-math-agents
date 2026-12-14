import OMAReductions.R_oeis_a309121_R1
import Mathlib

/-
  Every j with 200 < j ≤ 350 has a prime p with (j^2 + 3j - 2)/2 ≤ p ≤ j(j + 5)/2.
  The leftover is every j > 350.
-/

namespace OMA.R_oeis_a309121_R1_H2_R1

private theorem exists_201 : ∃ p : ℕ, Nat.Prime p ∧ (201 ^ 2 + 3 * 201 - 2) / 2 ≤ p ∧ p ≤ 201 * (201 + 5) / 2 :=
  ⟨20507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_202 : ∃ p : ℕ, Nat.Prime p ∧ (202 ^ 2 + 3 * 202 - 2) / 2 ≤ p ∧ p ≤ 202 * (202 + 5) / 2 :=
  ⟨20707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 : ∃ p : ℕ, Nat.Prime p ∧ (203 ^ 2 + 3 * 203 - 2) / 2 ≤ p ∧ p ≤ 203 * (203 + 5) / 2 :=
  ⟨20921, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 : ∃ p : ℕ, Nat.Prime p ∧ (204 ^ 2 + 3 * 204 - 2) / 2 ≤ p ∧ p ≤ 204 * (204 + 5) / 2 :=
  ⟨21121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 : ∃ p : ℕ, Nat.Prime p ∧ (205 ^ 2 + 3 * 205 - 2) / 2 ≤ p ∧ p ≤ 205 * (205 + 5) / 2 :=
  ⟨21319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_206 : ∃ p : ℕ, Nat.Prime p ∧ (206 ^ 2 + 3 * 206 - 2) / 2 ≤ p ∧ p ≤ 206 * (206 + 5) / 2 :=
  ⟨21529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 : ∃ p : ℕ, Nat.Prime p ∧ (207 ^ 2 + 3 * 207 - 2) / 2 ≤ p ∧ p ≤ 207 * (207 + 5) / 2 :=
  ⟨21737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 : ∃ p : ℕ, Nat.Prime p ∧ (208 ^ 2 + 3 * 208 - 2) / 2 ≤ p ∧ p ≤ 208 * (208 + 5) / 2 :=
  ⟨21943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 : ∃ p : ℕ, Nat.Prime p ∧ (209 ^ 2 + 3 * 209 - 2) / 2 ≤ p ∧ p ≤ 209 * (209 + 5) / 2 :=
  ⟨22153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 : ∃ p : ℕ, Nat.Prime p ∧ (210 ^ 2 + 3 * 210 - 2) / 2 ≤ p ∧ p ≤ 210 * (210 + 5) / 2 :=
  ⟨22367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_211 : ∃ p : ℕ, Nat.Prime p ∧ (211 ^ 2 + 3 * 211 - 2) / 2 ≤ p ∧ p ≤ 211 * (211 + 5) / 2 :=
  ⟨22613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 : ∃ p : ℕ, Nat.Prime p ∧ (212 ^ 2 + 3 * 212 - 2) / 2 ≤ p ∧ p ≤ 212 * (212 + 5) / 2 :=
  ⟨22807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 : ∃ p : ℕ, Nat.Prime p ∧ (213 ^ 2 + 3 * 213 - 2) / 2 ≤ p ∧ p ≤ 213 * (213 + 5) / 2 :=
  ⟨23003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_214 : ∃ p : ℕ, Nat.Prime p ∧ (214 ^ 2 + 3 * 214 - 2) / 2 ≤ p ∧ p ≤ 214 * (214 + 5) / 2 :=
  ⟨23227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 : ∃ p : ℕ, Nat.Prime p ∧ (215 ^ 2 + 3 * 215 - 2) / 2 ≤ p ∧ p ≤ 215 * (215 + 5) / 2 :=
  ⟨23447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 : ∃ p : ℕ, Nat.Prime p ∧ (216 ^ 2 + 3 * 216 - 2) / 2 ≤ p ∧ p ≤ 216 * (216 + 5) / 2 :=
  ⟨23663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 : ∃ p : ℕ, Nat.Prime p ∧ (217 ^ 2 + 3 * 217 - 2) / 2 ≤ p ∧ p ≤ 217 * (217 + 5) / 2 :=
  ⟨23869, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 : ∃ p : ℕ, Nat.Prime p ∧ (218 ^ 2 + 3 * 218 - 2) / 2 ≤ p ∧ p ≤ 218 * (218 + 5) / 2 :=
  ⟨24091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 : ∃ p : ℕ, Nat.Prime p ∧ (219 ^ 2 + 3 * 219 - 2) / 2 ≤ p ∧ p ≤ 219 * (219 + 5) / 2 :=
  ⟨24317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 : ∃ p : ℕ, Nat.Prime p ∧ (220 ^ 2 + 3 * 220 - 2) / 2 ≤ p ∧ p ≤ 220 * (220 + 5) / 2 :=
  ⟨24533, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 : ∃ p : ℕ, Nat.Prime p ∧ (221 ^ 2 + 3 * 221 - 2) / 2 ≤ p ∧ p ≤ 221 * (221 + 5) / 2 :=
  ⟨24763, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 : ∃ p : ℕ, Nat.Prime p ∧ (222 ^ 2 + 3 * 222 - 2) / 2 ≤ p ∧ p ≤ 222 * (222 + 5) / 2 :=
  ⟨24977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 : ∃ p : ℕ, Nat.Prime p ∧ (223 ^ 2 + 3 * 223 - 2) / 2 ≤ p ∧ p ≤ 223 * (223 + 5) / 2 :=
  ⟨25219, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 : ∃ p : ℕ, Nat.Prime p ∧ (224 ^ 2 + 3 * 224 - 2) / 2 ≤ p ∧ p ≤ 224 * (224 + 5) / 2 :=
  ⟨25423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 : ∃ p : ℕ, Nat.Prime p ∧ (225 ^ 2 + 3 * 225 - 2) / 2 ≤ p ∧ p ≤ 225 * (225 + 5) / 2 :=
  ⟨25657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_226 : ∃ p : ℕ, Nat.Prime p ∧ (226 ^ 2 + 3 * 226 - 2) / 2 ≤ p ∧ p ≤ 226 * (226 + 5) / 2 :=
  ⟨25889, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 : ∃ p : ℕ, Nat.Prime p ∧ (227 ^ 2 + 3 * 227 - 2) / 2 ≤ p ∧ p ≤ 227 * (227 + 5) / 2 :=
  ⟨26107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 : ∃ p : ℕ, Nat.Prime p ∧ (228 ^ 2 + 3 * 228 - 2) / 2 ≤ p ∧ p ≤ 228 * (228 + 5) / 2 :=
  ⟨26339, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 : ∃ p : ℕ, Nat.Prime p ∧ (229 ^ 2 + 3 * 229 - 2) / 2 ≤ p ∧ p ≤ 229 * (229 + 5) / 2 :=
  ⟨26573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 : ∃ p : ℕ, Nat.Prime p ∧ (230 ^ 2 + 3 * 230 - 2) / 2 ≤ p ∧ p ≤ 230 * (230 + 5) / 2 :=
  ⟨26801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 : ∃ p : ℕ, Nat.Prime p ∧ (231 ^ 2 + 3 * 231 - 2) / 2 ≤ p ∧ p ≤ 231 * (231 + 5) / 2 :=
  ⟨27031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 : ∃ p : ℕ, Nat.Prime p ∧ (232 ^ 2 + 3 * 232 - 2) / 2 ≤ p ∧ p ≤ 232 * (232 + 5) / 2 :=
  ⟨27259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 : ∃ p : ℕ, Nat.Prime p ∧ (233 ^ 2 + 3 * 233 - 2) / 2 ≤ p ∧ p ≤ 233 * (233 + 5) / 2 :=
  ⟨27509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 : ∃ p : ℕ, Nat.Prime p ∧ (234 ^ 2 + 3 * 234 - 2) / 2 ≤ p ∧ p ≤ 234 * (234 + 5) / 2 :=
  ⟨27733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 : ∃ p : ℕ, Nat.Prime p ∧ (235 ^ 2 + 3 * 235 - 2) / 2 ≤ p ∧ p ≤ 235 * (235 + 5) / 2 :=
  ⟨27967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 : ∃ p : ℕ, Nat.Prime p ∧ (236 ^ 2 + 3 * 236 - 2) / 2 ≤ p ∧ p ≤ 236 * (236 + 5) / 2 :=
  ⟨28201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 : ∃ p : ℕ, Nat.Prime p ∧ (237 ^ 2 + 3 * 237 - 2) / 2 ≤ p ∧ p ≤ 237 * (237 + 5) / 2 :=
  ⟨28439, by norm_num, by norm_num, by norm_num⟩
private theorem exists_238 : ∃ p : ℕ, Nat.Prime p ∧ (238 ^ 2 + 3 * 238 - 2) / 2 ≤ p ∧ p ≤ 238 * (238 + 5) / 2 :=
  ⟨28687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 : ∃ p : ℕ, Nat.Prime p ∧ (239 ^ 2 + 3 * 239 - 2) / 2 ≤ p ∧ p ≤ 239 * (239 + 5) / 2 :=
  ⟨28921, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 : ∃ p : ℕ, Nat.Prime p ∧ (240 ^ 2 + 3 * 240 - 2) / 2 ≤ p ∧ p ≤ 240 * (240 + 5) / 2 :=
  ⟨29167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_241 : ∃ p : ℕ, Nat.Prime p ∧ (241 ^ 2 + 3 * 241 - 2) / 2 ≤ p ∧ p ≤ 241 * (241 + 5) / 2 :=
  ⟨29401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 : ∃ p : ℕ, Nat.Prime p ∧ (242 ^ 2 + 3 * 242 - 2) / 2 ≤ p ∧ p ≤ 242 * (242 + 5) / 2 :=
  ⟨29663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 : ∃ p : ℕ, Nat.Prime p ∧ (243 ^ 2 + 3 * 243 - 2) / 2 ≤ p ∧ p ≤ 243 * (243 + 5) / 2 :=
  ⟨29917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 : ∃ p : ℕ, Nat.Prime p ∧ (244 ^ 2 + 3 * 244 - 2) / 2 ≤ p ∧ p ≤ 244 * (244 + 5) / 2 :=
  ⟨30133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 : ∃ p : ℕ, Nat.Prime p ∧ (245 ^ 2 + 3 * 245 - 2) / 2 ≤ p ∧ p ≤ 245 * (245 + 5) / 2 :=
  ⟨30389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 : ∃ p : ℕ, Nat.Prime p ∧ (246 ^ 2 + 3 * 246 - 2) / 2 ≤ p ∧ p ≤ 246 * (246 + 5) / 2 :=
  ⟨30631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 : ∃ p : ℕ, Nat.Prime p ∧ (247 ^ 2 + 3 * 247 - 2) / 2 ≤ p ∧ p ≤ 247 * (247 + 5) / 2 :=
  ⟨30881, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 : ∃ p : ℕ, Nat.Prime p ∧ (248 ^ 2 + 3 * 248 - 2) / 2 ≤ p ∧ p ≤ 248 * (248 + 5) / 2 :=
  ⟨31123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 : ∃ p : ℕ, Nat.Prime p ∧ (249 ^ 2 + 3 * 249 - 2) / 2 ≤ p ∧ p ≤ 249 * (249 + 5) / 2 :=
  ⟨31379, by norm_num, by norm_num, by norm_num⟩
private theorem exists_250 : ∃ p : ℕ, Nat.Prime p ∧ (250 ^ 2 + 3 * 250 - 2) / 2 ≤ p ∧ p ≤ 250 * (250 + 5) / 2 :=
  ⟨31627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 : ∃ p : ℕ, Nat.Prime p ∧ (251 ^ 2 + 3 * 251 - 2) / 2 ≤ p ∧ p ≤ 251 * (251 + 5) / 2 :=
  ⟨31883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 : ∃ p : ℕ, Nat.Prime p ∧ (252 ^ 2 + 3 * 252 - 2) / 2 ≤ p ∧ p ≤ 252 * (252 + 5) / 2 :=
  ⟨32141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 : ∃ p : ℕ, Nat.Prime p ∧ (253 ^ 2 + 3 * 253 - 2) / 2 ≤ p ∧ p ≤ 253 * (253 + 5) / 2 :=
  ⟨32401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 : ∃ p : ℕ, Nat.Prime p ∧ (254 ^ 2 + 3 * 254 - 2) / 2 ≤ p ∧ p ≤ 254 * (254 + 5) / 2 :=
  ⟨32647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 : ∃ p : ℕ, Nat.Prime p ∧ (255 ^ 2 + 3 * 255 - 2) / 2 ≤ p ∧ p ≤ 255 * (255 + 5) / 2 :=
  ⟨32909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 : ∃ p : ℕ, Nat.Prime p ∧ (256 ^ 2 + 3 * 256 - 2) / 2 ≤ p ∧ p ≤ 256 * (256 + 5) / 2 :=
  ⟨33151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 : ∃ p : ℕ, Nat.Prime p ∧ (257 ^ 2 + 3 * 257 - 2) / 2 ≤ p ∧ p ≤ 257 * (257 + 5) / 2 :=
  ⟨33409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 : ∃ p : ℕ, Nat.Prime p ∧ (258 ^ 2 + 3 * 258 - 2) / 2 ≤ p ∧ p ≤ 258 * (258 + 5) / 2 :=
  ⟨33679, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 : ∃ p : ℕ, Nat.Prime p ∧ (259 ^ 2 + 3 * 259 - 2) / 2 ≤ p ∧ p ≤ 259 * (259 + 5) / 2 :=
  ⟨33931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 : ∃ p : ℕ, Nat.Prime p ∧ (260 ^ 2 + 3 * 260 - 2) / 2 ≤ p ∧ p ≤ 260 * (260 + 5) / 2 :=
  ⟨34211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 : ∃ p : ℕ, Nat.Prime p ∧ (261 ^ 2 + 3 * 261 - 2) / 2 ≤ p ∧ p ≤ 261 * (261 + 5) / 2 :=
  ⟨34457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 : ∃ p : ℕ, Nat.Prime p ∧ (262 ^ 2 + 3 * 262 - 2) / 2 ≤ p ∧ p ≤ 262 * (262 + 5) / 2 :=
  ⟨34721, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 : ∃ p : ℕ, Nat.Prime p ∧ (263 ^ 2 + 3 * 263 - 2) / 2 ≤ p ∧ p ≤ 263 * (263 + 5) / 2 :=
  ⟨34981, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 : ∃ p : ℕ, Nat.Prime p ∧ (264 ^ 2 + 3 * 264 - 2) / 2 ≤ p ∧ p ≤ 264 * (264 + 5) / 2 :=
  ⟨35251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 : ∃ p : ℕ, Nat.Prime p ∧ (265 ^ 2 + 3 * 265 - 2) / 2 ≤ p ∧ p ≤ 265 * (265 + 5) / 2 :=
  ⟨35509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_266 : ∃ p : ℕ, Nat.Prime p ∧ (266 ^ 2 + 3 * 266 - 2) / 2 ≤ p ∧ p ≤ 266 * (266 + 5) / 2 :=
  ⟨35797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 : ∃ p : ℕ, Nat.Prime p ∧ (267 ^ 2 + 3 * 267 - 2) / 2 ≤ p ∧ p ≤ 267 * (267 + 5) / 2 :=
  ⟨36061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 : ∃ p : ℕ, Nat.Prime p ∧ (268 ^ 2 + 3 * 268 - 2) / 2 ≤ p ∧ p ≤ 268 * (268 + 5) / 2 :=
  ⟨36313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 : ∃ p : ℕ, Nat.Prime p ∧ (269 ^ 2 + 3 * 269 - 2) / 2 ≤ p ∧ p ≤ 269 * (269 + 5) / 2 :=
  ⟨36583, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 : ∃ p : ℕ, Nat.Prime p ∧ (270 ^ 2 + 3 * 270 - 2) / 2 ≤ p ∧ p ≤ 270 * (270 + 5) / 2 :=
  ⟨36857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 : ∃ p : ℕ, Nat.Prime p ∧ (271 ^ 2 + 3 * 271 - 2) / 2 ≤ p ∧ p ≤ 271 * (271 + 5) / 2 :=
  ⟨37139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 : ∃ p : ℕ, Nat.Prime p ∧ (272 ^ 2 + 3 * 272 - 2) / 2 ≤ p ∧ p ≤ 272 * (272 + 5) / 2 :=
  ⟨37409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 : ∃ p : ℕ, Nat.Prime p ∧ (273 ^ 2 + 3 * 273 - 2) / 2 ≤ p ∧ p ≤ 273 * (273 + 5) / 2 :=
  ⟨37691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 : ∃ p : ℕ, Nat.Prime p ∧ (274 ^ 2 + 3 * 274 - 2) / 2 ≤ p ∧ p ≤ 274 * (274 + 5) / 2 :=
  ⟨37951, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 : ∃ p : ℕ, Nat.Prime p ∧ (275 ^ 2 + 3 * 275 - 2) / 2 ≤ p ∧ p ≤ 275 * (275 + 5) / 2 :=
  ⟨38231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 : ∃ p : ℕ, Nat.Prime p ∧ (276 ^ 2 + 3 * 276 - 2) / 2 ≤ p ∧ p ≤ 276 * (276 + 5) / 2 :=
  ⟨38501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 : ∃ p : ℕ, Nat.Prime p ∧ (277 ^ 2 + 3 * 277 - 2) / 2 ≤ p ∧ p ≤ 277 * (277 + 5) / 2 :=
  ⟨38783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 : ∃ p : ℕ, Nat.Prime p ∧ (278 ^ 2 + 3 * 278 - 2) / 2 ≤ p ∧ p ≤ 278 * (278 + 5) / 2 :=
  ⟨39079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 : ∃ p : ℕ, Nat.Prime p ∧ (279 ^ 2 + 3 * 279 - 2) / 2 ≤ p ∧ p ≤ 279 * (279 + 5) / 2 :=
  ⟨39341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 : ∃ p : ℕ, Nat.Prime p ∧ (280 ^ 2 + 3 * 280 - 2) / 2 ≤ p ∧ p ≤ 280 * (280 + 5) / 2 :=
  ⟨39619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 : ∃ p : ℕ, Nat.Prime p ∧ (281 ^ 2 + 3 * 281 - 2) / 2 ≤ p ∧ p ≤ 281 * (281 + 5) / 2 :=
  ⟨39901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 : ∃ p : ℕ, Nat.Prime p ∧ (282 ^ 2 + 3 * 282 - 2) / 2 ≤ p ∧ p ≤ 282 * (282 + 5) / 2 :=
  ⟨40189, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 : ∃ p : ℕ, Nat.Prime p ∧ (283 ^ 2 + 3 * 283 - 2) / 2 ≤ p ∧ p ≤ 283 * (283 + 5) / 2 :=
  ⟨40471, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 : ∃ p : ℕ, Nat.Prime p ∧ (284 ^ 2 + 3 * 284 - 2) / 2 ≤ p ∧ p ≤ 284 * (284 + 5) / 2 :=
  ⟨40759, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 : ∃ p : ℕ, Nat.Prime p ∧ (285 ^ 2 + 3 * 285 - 2) / 2 ≤ p ∧ p ≤ 285 * (285 + 5) / 2 :=
  ⟨41039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 : ∃ p : ℕ, Nat.Prime p ∧ (286 ^ 2 + 3 * 286 - 2) / 2 ≤ p ∧ p ≤ 286 * (286 + 5) / 2 :=
  ⟨41333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 : ∃ p : ℕ, Nat.Prime p ∧ (287 ^ 2 + 3 * 287 - 2) / 2 ≤ p ∧ p ≤ 287 * (287 + 5) / 2 :=
  ⟨41617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 : ∃ p : ℕ, Nat.Prime p ∧ (288 ^ 2 + 3 * 288 - 2) / 2 ≤ p ∧ p ≤ 288 * (288 + 5) / 2 :=
  ⟨41903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 : ∃ p : ℕ, Nat.Prime p ∧ (289 ^ 2 + 3 * 289 - 2) / 2 ≤ p ∧ p ≤ 289 * (289 + 5) / 2 :=
  ⟨42193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_290 : ∃ p : ℕ, Nat.Prime p ∧ (290 ^ 2 + 3 * 290 - 2) / 2 ≤ p ∧ p ≤ 290 * (290 + 5) / 2 :=
  ⟨42487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 : ∃ p : ℕ, Nat.Prime p ∧ (291 ^ 2 + 3 * 291 - 2) / 2 ≤ p ∧ p ≤ 291 * (291 + 5) / 2 :=
  ⟨42787, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 : ∃ p : ℕ, Nat.Prime p ∧ (292 ^ 2 + 3 * 292 - 2) / 2 ≤ p ∧ p ≤ 292 * (292 + 5) / 2 :=
  ⟨43093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 : ∃ p : ℕ, Nat.Prime p ∧ (293 ^ 2 + 3 * 293 - 2) / 2 ≤ p ∧ p ≤ 293 * (293 + 5) / 2 :=
  ⟨43391, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 : ∃ p : ℕ, Nat.Prime p ∧ (294 ^ 2 + 3 * 294 - 2) / 2 ≤ p ∧ p ≤ 294 * (294 + 5) / 2 :=
  ⟨43661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 : ∃ p : ℕ, Nat.Prime p ∧ (295 ^ 2 + 3 * 295 - 2) / 2 ≤ p ∧ p ≤ 295 * (295 + 5) / 2 :=
  ⟨43961, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 : ∃ p : ℕ, Nat.Prime p ∧ (296 ^ 2 + 3 * 296 - 2) / 2 ≤ p ∧ p ≤ 296 * (296 + 5) / 2 :=
  ⟨44257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 : ∃ p : ℕ, Nat.Prime p ∧ (297 ^ 2 + 3 * 297 - 2) / 2 ≤ p ∧ p ≤ 297 * (297 + 5) / 2 :=
  ⟨44549, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 : ∃ p : ℕ, Nat.Prime p ∧ (298 ^ 2 + 3 * 298 - 2) / 2 ≤ p ∧ p ≤ 298 * (298 + 5) / 2 :=
  ⟨44851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 : ∃ p : ℕ, Nat.Prime p ∧ (299 ^ 2 + 3 * 299 - 2) / 2 ≤ p ∧ p ≤ 299 * (299 + 5) / 2 :=
  ⟨45161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 : ∃ p : ℕ, Nat.Prime p ∧ (300 ^ 2 + 3 * 300 - 2) / 2 ≤ p ∧ p ≤ 300 * (300 + 5) / 2 :=
  ⟨45481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_301 : ∃ p : ℕ, Nat.Prime p ∧ (301 ^ 2 + 3 * 301 - 2) / 2 ≤ p ∧ p ≤ 301 * (301 + 5) / 2 :=
  ⟨45751, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 : ∃ p : ℕ, Nat.Prime p ∧ (302 ^ 2 + 3 * 302 - 2) / 2 ≤ p ∧ p ≤ 302 * (302 + 5) / 2 :=
  ⟨46061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 : ∃ p : ℕ, Nat.Prime p ∧ (303 ^ 2 + 3 * 303 - 2) / 2 ≤ p ∧ p ≤ 303 * (303 + 5) / 2 :=
  ⟨46381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 : ∃ p : ℕ, Nat.Prime p ∧ (304 ^ 2 + 3 * 304 - 2) / 2 ≤ p ∧ p ≤ 304 * (304 + 5) / 2 :=
  ⟨46663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 : ∃ p : ℕ, Nat.Prime p ∧ (305 ^ 2 + 3 * 305 - 2) / 2 ≤ p ∧ p ≤ 305 * (305 + 5) / 2 :=
  ⟨46993, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 : ∃ p : ℕ, Nat.Prime p ∧ (306 ^ 2 + 3 * 306 - 2) / 2 ≤ p ∧ p ≤ 306 * (306 + 5) / 2 :=
  ⟨47279, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 : ∃ p : ℕ, Nat.Prime p ∧ (307 ^ 2 + 3 * 307 - 2) / 2 ≤ p ∧ p ≤ 307 * (307 + 5) / 2 :=
  ⟨47591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 : ∃ p : ℕ, Nat.Prime p ∧ (308 ^ 2 + 3 * 308 - 2) / 2 ≤ p ∧ p ≤ 308 * (308 + 5) / 2 :=
  ⟨47903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 : ∃ p : ℕ, Nat.Prime p ∧ (309 ^ 2 + 3 * 309 - 2) / 2 ≤ p ∧ p ≤ 309 * (309 + 5) / 2 :=
  ⟨48221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 : ∃ p : ℕ, Nat.Prime p ∧ (310 ^ 2 + 3 * 310 - 2) / 2 ≤ p ∧ p ≤ 310 * (310 + 5) / 2 :=
  ⟨48523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 : ∃ p : ℕ, Nat.Prime p ∧ (311 ^ 2 + 3 * 311 - 2) / 2 ≤ p ∧ p ≤ 311 * (311 + 5) / 2 :=
  ⟨48847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 : ∃ p : ℕ, Nat.Prime p ∧ (312 ^ 2 + 3 * 312 - 2) / 2 ≤ p ∧ p ≤ 312 * (312 + 5) / 2 :=
  ⟨49139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 : ∃ p : ℕ, Nat.Prime p ∧ (313 ^ 2 + 3 * 313 - 2) / 2 ≤ p ∧ p ≤ 313 * (313 + 5) / 2 :=
  ⟨49459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 : ∃ p : ℕ, Nat.Prime p ∧ (314 ^ 2 + 3 * 314 - 2) / 2 ≤ p ∧ p ≤ 314 * (314 + 5) / 2 :=
  ⟨49783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 : ∃ p : ℕ, Nat.Prime p ∧ (315 ^ 2 + 3 * 315 - 2) / 2 ≤ p ∧ p ≤ 315 * (315 + 5) / 2 :=
  ⟨50087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 : ∃ p : ℕ, Nat.Prime p ∧ (316 ^ 2 + 3 * 316 - 2) / 2 ≤ p ∧ p ≤ 316 * (316 + 5) / 2 :=
  ⟨50411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 : ∃ p : ℕ, Nat.Prime p ∧ (317 ^ 2 + 3 * 317 - 2) / 2 ≤ p ∧ p ≤ 317 * (317 + 5) / 2 :=
  ⟨50723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 : ∃ p : ℕ, Nat.Prime p ∧ (318 ^ 2 + 3 * 318 - 2) / 2 ≤ p ∧ p ≤ 318 * (318 + 5) / 2 :=
  ⟨51043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 : ∃ p : ℕ, Nat.Prime p ∧ (319 ^ 2 + 3 * 319 - 2) / 2 ≤ p ∧ p ≤ 319 * (319 + 5) / 2 :=
  ⟨51361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 : ∃ p : ℕ, Nat.Prime p ∧ (320 ^ 2 + 3 * 320 - 2) / 2 ≤ p ∧ p ≤ 320 * (320 + 5) / 2 :=
  ⟨51679, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 : ∃ p : ℕ, Nat.Prime p ∧ (321 ^ 2 + 3 * 321 - 2) / 2 ≤ p ∧ p ≤ 321 * (321 + 5) / 2 :=
  ⟨52009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 : ∃ p : ℕ, Nat.Prime p ∧ (322 ^ 2 + 3 * 322 - 2) / 2 ≤ p ∧ p ≤ 322 * (322 + 5) / 2 :=
  ⟨52361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 : ∃ p : ℕ, Nat.Prime p ∧ (323 ^ 2 + 3 * 323 - 2) / 2 ≤ p ∧ p ≤ 323 * (323 + 5) / 2 :=
  ⟨52667, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 : ∃ p : ℕ, Nat.Prime p ∧ (324 ^ 2 + 3 * 324 - 2) / 2 ≤ p ∧ p ≤ 324 * (324 + 5) / 2 :=
  ⟨52973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 : ∃ p : ℕ, Nat.Prime p ∧ (325 ^ 2 + 3 * 325 - 2) / 2 ≤ p ∧ p ≤ 325 * (325 + 5) / 2 :=
  ⟨53299, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 : ∃ p : ℕ, Nat.Prime p ∧ (326 ^ 2 + 3 * 326 - 2) / 2 ≤ p ∧ p ≤ 326 * (326 + 5) / 2 :=
  ⟨53629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 : ∃ p : ℕ, Nat.Prime p ∧ (327 ^ 2 + 3 * 327 - 2) / 2 ≤ p ∧ p ≤ 327 * (327 + 5) / 2 :=
  ⟨53959, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 : ∃ p : ℕ, Nat.Prime p ∧ (328 ^ 2 + 3 * 328 - 2) / 2 ≤ p ∧ p ≤ 328 * (328 + 5) / 2 :=
  ⟨54287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 : ∃ p : ℕ, Nat.Prime p ∧ (329 ^ 2 + 3 * 329 - 2) / 2 ≤ p ∧ p ≤ 329 * (329 + 5) / 2 :=
  ⟨54617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 : ∃ p : ℕ, Nat.Prime p ∧ (330 ^ 2 + 3 * 330 - 2) / 2 ≤ p ∧ p ≤ 330 * (330 + 5) / 2 :=
  ⟨54949, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 : ∃ p : ℕ, Nat.Prime p ∧ (331 ^ 2 + 3 * 331 - 2) / 2 ≤ p ∧ p ≤ 331 * (331 + 5) / 2 :=
  ⟨55291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 : ∃ p : ℕ, Nat.Prime p ∧ (332 ^ 2 + 3 * 332 - 2) / 2 ≤ p ∧ p ≤ 332 * (332 + 5) / 2 :=
  ⟨55609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 : ∃ p : ℕ, Nat.Prime p ∧ (333 ^ 2 + 3 * 333 - 2) / 2 ≤ p ∧ p ≤ 333 * (333 + 5) / 2 :=
  ⟨55949, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 : ∃ p : ℕ, Nat.Prime p ∧ (334 ^ 2 + 3 * 334 - 2) / 2 ≤ p ∧ p ≤ 334 * (334 + 5) / 2 :=
  ⟨56299, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 : ∃ p : ℕ, Nat.Prime p ∧ (335 ^ 2 + 3 * 335 - 2) / 2 ≤ p ∧ p ≤ 335 * (335 + 5) / 2 :=
  ⟨56629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 : ∃ p : ℕ, Nat.Prime p ∧ (336 ^ 2 + 3 * 336 - 2) / 2 ≤ p ∧ p ≤ 336 * (336 + 5) / 2 :=
  ⟨56951, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 : ∃ p : ℕ, Nat.Prime p ∧ (337 ^ 2 + 3 * 337 - 2) / 2 ≤ p ∧ p ≤ 337 * (337 + 5) / 2 :=
  ⟨57301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 : ∃ p : ℕ, Nat.Prime p ∧ (338 ^ 2 + 3 * 338 - 2) / 2 ≤ p ∧ p ≤ 338 * (338 + 5) / 2 :=
  ⟨57637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 : ∃ p : ℕ, Nat.Prime p ∧ (339 ^ 2 + 3 * 339 - 2) / 2 ≤ p ∧ p ≤ 339 * (339 + 5) / 2 :=
  ⟨57973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 : ∃ p : ℕ, Nat.Prime p ∧ (340 ^ 2 + 3 * 340 - 2) / 2 ≤ p ∧ p ≤ 340 * (340 + 5) / 2 :=
  ⟨58309, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 : ∃ p : ℕ, Nat.Prime p ∧ (341 ^ 2 + 3 * 341 - 2) / 2 ≤ p ∧ p ≤ 341 * (341 + 5) / 2 :=
  ⟨58657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 : ∃ p : ℕ, Nat.Prime p ∧ (342 ^ 2 + 3 * 342 - 2) / 2 ≤ p ∧ p ≤ 342 * (342 + 5) / 2 :=
  ⟨58997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 : ∃ p : ℕ, Nat.Prime p ∧ (343 ^ 2 + 3 * 343 - 2) / 2 ≤ p ∧ p ≤ 343 * (343 + 5) / 2 :=
  ⟨59341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 : ∃ p : ℕ, Nat.Prime p ∧ (344 ^ 2 + 3 * 344 - 2) / 2 ≤ p ∧ p ≤ 344 * (344 + 5) / 2 :=
  ⟨59693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 : ∃ p : ℕ, Nat.Prime p ∧ (345 ^ 2 + 3 * 345 - 2) / 2 ≤ p ∧ p ≤ 345 * (345 + 5) / 2 :=
  ⟨60029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 : ∃ p : ℕ, Nat.Prime p ∧ (346 ^ 2 + 3 * 346 - 2) / 2 ≤ p ∧ p ≤ 346 * (346 + 5) / 2 :=
  ⟨60383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 : ∃ p : ℕ, Nat.Prime p ∧ (347 ^ 2 + 3 * 347 - 2) / 2 ≤ p ∧ p ≤ 347 * (347 + 5) / 2 :=
  ⟨60727, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 : ∃ p : ℕ, Nat.Prime p ∧ (348 ^ 2 + 3 * 348 - 2) / 2 ≤ p ∧ p ≤ 348 * (348 + 5) / 2 :=
  ⟨61091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 : ∃ p : ℕ, Nat.Prime p ∧ (349 ^ 2 + 3 * 349 - 2) / 2 ≤ p ∧ p ≤ 349 * (349 + 5) / 2 :=
  ⟨61441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 : ∃ p : ℕ, Nat.Prime p ∧ (350 ^ 2 + 3 * 350 - 2) / 2 ≤ p ∧ p ≤ 350 * (350 + 5) / 2 :=
  ⟨61781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_201_220 (j : ℕ) (hlo : 201 ≤ j) (hhi : j ≤ 220) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_201
  · exact exists_202
  · exact exists_203
  · exact exists_204
  · exact exists_205
  · exact exists_206
  · exact exists_207
  · exact exists_208
  · exact exists_209
  · exact exists_210
  · exact exists_211
  · exact exists_212
  · exact exists_213
  · exact exists_214
  · exact exists_215
  · exact exists_216
  · exact exists_217
  · exact exists_218
  · exact exists_219
  · exact exists_220
private theorem exists_block_221_240 (j : ℕ) (hlo : 221 ≤ j) (hhi : j ≤ 240) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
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
  · exact exists_238
  · exact exists_239
  · exact exists_240
private theorem exists_block_241_260 (j : ℕ) (hlo : 241 ≤ j) (hhi : j ≤ 260) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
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
  · exact exists_258
  · exact exists_259
  · exact exists_260
private theorem exists_block_261_280 (j : ℕ) (hlo : 261 ≤ j) (hhi : j ≤ 280) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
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
  · exact exists_278
  · exact exists_279
  · exact exists_280
private theorem exists_block_281_300 (j : ℕ) (hlo : 281 ≤ j) (hhi : j ≤ 300) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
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
  · exact exists_298
  · exact exists_299
  · exact exists_300
private theorem exists_block_301_320 (j : ℕ) (hlo : 301 ≤ j) (hhi : j ≤ 320) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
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
private theorem exists_block_321_340 (j : ℕ) (hlo : 321 ≤ j) (hhi : j ≤ 340) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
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
private theorem exists_block_341_350 (j : ℕ) (hlo : 341 ≤ j) (hhi : j ≤ 350) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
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

private theorem exists_of_range (j : ℕ) (hn : 200 < j) (hN : j ≤ 350) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  rcases Nat.lt_or_ge j 221 with h221 | h221
  · exact exists_block_201_220 j (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h221)
  rcases Nat.lt_or_ge j 241 with h241 | h241
  · exact exists_block_221_240 j h221 (Nat.lt_succ_iff.mp h241)
  rcases Nat.lt_or_ge j 261 with h261 | h261
  · exact exists_block_241_260 j h241 (Nat.lt_succ_iff.mp h261)
  rcases Nat.lt_or_ge j 281 with h281 | h281
  · exact exists_block_261_280 j h261 (Nat.lt_succ_iff.mp h281)
  rcases Nat.lt_or_ge j 301 with h301 | h301
  · exact exists_block_281_300 j h281 (Nat.lt_succ_iff.mp h301)
  rcases Nat.lt_or_ge j 321 with h321 | h321
  · exact exists_block_301_320 j h301 (Nat.lt_succ_iff.mp h321)
  rcases Nat.lt_or_ge j 341 with h341 | h341
  · exact exists_block_321_340 j h321 (Nat.lt_succ_iff.mp h341)
  exact exists_block_341_350 j h341 hN

def H1 : Prop :=
  ∀ j : ℕ, 200 < j → j ≤ 350 → ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2

def H2 : Prop :=
  ∀ j : ℕ, 350 < j → ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2

theorem H1_holds : H1 := by
  intro j hn hN
  exact exists_of_range j hn hN

theorem main : H1 → H2 → OMA.R_oeis_a309121_R1.H2 := by
  intro h1 h2 j hl
  rcases Nat.lt_or_ge 350 j with h | h
  · exact h2 j h
  · exact h1 j hl h

end OMA.R_oeis_a309121_R1_H2_R1
