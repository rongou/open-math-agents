import OMAReductions.R_oeis_a087243_R1_H2_R1
import Mathlib

/-
  Every k with 167 ≤ k ≤ 316 has a with 6a + 5 and 6(a + k + 1) + 1 prime.
  The leftover is every such k > 316.
-/

namespace OMA.R_oeis_a087243_R1_H2_R1_H2_R1

private theorem exists_167 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 167 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_168 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 168 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_169 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 169 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_170 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 170 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_171 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 171 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_172 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 172 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_173 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 173 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_174 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 174 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_175 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 175 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_176 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 176 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_177 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 177 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_178 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 178 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_179 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 179 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_180 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 180 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_181 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 181 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_182 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 182 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_183 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 183 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_184 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 184 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_185 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 185 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_186 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 186 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_187 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 187 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_188 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 188 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_189 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 189 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_190 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 190 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_191 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 191 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_192 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 192 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_193 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 193 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_194 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 194 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_195 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 195 + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_196 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 196 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_197 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 197 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_198 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 198 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_199 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 199 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_200 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 200 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_201 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 201 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_202 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 202 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_203 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 203 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_204 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 204 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_205 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 205 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_206 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 206 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_207 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 207 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_208 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 208 + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_209 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 209 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_210 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 210 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_211 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 211 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_212 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 212 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_213 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 213 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_214 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 214 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_215 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 215 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_216 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 216 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_217 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 217 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_218 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 218 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_219 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 219 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_220 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 220 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_221 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 221 + 1) + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_222 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 222 + 1) + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_223 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 223 + 1) + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_224 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 224 + 1) + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_225 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 225 + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_226 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 226 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_227 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 227 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_228 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 228 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_229 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 229 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_230 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 230 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_231 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 231 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_232 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 232 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_233 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 233 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_234 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 234 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_235 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 235 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_236 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 236 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_237 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 237 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_238 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 238 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_239 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 239 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_240 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 240 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_241 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 241 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_242 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 242 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_243 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 243 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_244 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 244 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_245 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 245 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_246 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 246 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_247 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 247 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_248 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 248 + 1) + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_249 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 249 + 1) + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_250 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 250 + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_251 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 251 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_252 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 252 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_253 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 253 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_254 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 254 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_255 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 255 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_256 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 256 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_257 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 257 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_258 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 258 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_259 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 259 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_260 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 260 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_261 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 261 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_262 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 262 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_263 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 263 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_264 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 264 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_265 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 265 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_266 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 266 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_267 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 267 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_268 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 268 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_269 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 269 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_270 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 270 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_271 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 271 + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_272 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 272 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_273 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 273 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_274 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 274 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_275 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 275 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_276 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 276 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_277 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 277 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_278 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 278 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_279 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 279 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_280 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 280 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_281 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 281 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_282 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 282 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_283 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 283 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_284 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 284 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_285 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 285 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_286 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 286 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_287 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 287 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_288 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 288 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_289 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 289 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_290 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 290 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_291 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 291 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_292 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 292 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_293 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 293 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_294 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 294 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_295 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 295 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_296 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 296 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_297 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 297 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_298 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 298 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_299 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 299 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_300 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 300 + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_301 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 301 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_302 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 302 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_303 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 303 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_304 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 304 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_305 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 305 + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_306 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 306 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_307 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 307 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_308 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 308 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_309 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 309 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_310 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 310 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_311 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 311 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_312 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 312 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_313 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 313 + 1) + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_314 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 314 + 1) + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_315 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 315 + 1) + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_316 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 316 + 1) + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_block_167_186 (k : ℕ) (hlo : 167 ≤ k) (hhi : k ≤ 186) :
    ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime := by
  interval_cases k
  · exact exists_167
  · exact exists_168
  · exact exists_169
  · exact exists_170
  · exact exists_171
  · exact exists_172
  · exact exists_173
  · exact exists_174
  · exact exists_175
  · exact exists_176
  · exact exists_177
  · exact exists_178
  · exact exists_179
  · exact exists_180
  · exact exists_181
  · exact exists_182
  · exact exists_183
  · exact exists_184
  · exact exists_185
  · exact exists_186
private theorem exists_block_187_206 (k : ℕ) (hlo : 187 ≤ k) (hhi : k ≤ 206) :
    ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime := by
  interval_cases k
  · exact exists_187
  · exact exists_188
  · exact exists_189
  · exact exists_190
  · exact exists_191
  · exact exists_192
  · exact exists_193
  · exact exists_194
  · exact exists_195
  · exact exists_196
  · exact exists_197
  · exact exists_198
  · exact exists_199
  · exact exists_200
  · exact exists_201
  · exact exists_202
  · exact exists_203
  · exact exists_204
  · exact exists_205
  · exact exists_206
private theorem exists_block_207_226 (k : ℕ) (hlo : 207 ≤ k) (hhi : k ≤ 226) :
    ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime := by
  interval_cases k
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
  · exact exists_221
  · exact exists_222
  · exact exists_223
  · exact exists_224
  · exact exists_225
  · exact exists_226
private theorem exists_block_227_246 (k : ℕ) (hlo : 227 ≤ k) (hhi : k ≤ 246) :
    ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime := by
  interval_cases k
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
  · exact exists_241
  · exact exists_242
  · exact exists_243
  · exact exists_244
  · exact exists_245
  · exact exists_246
private theorem exists_block_247_266 (k : ℕ) (hlo : 247 ≤ k) (hhi : k ≤ 266) :
    ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime := by
  interval_cases k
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
  · exact exists_261
  · exact exists_262
  · exact exists_263
  · exact exists_264
  · exact exists_265
  · exact exists_266
private theorem exists_block_267_286 (k : ℕ) (hlo : 267 ≤ k) (hhi : k ≤ 286) :
    ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime := by
  interval_cases k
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
  · exact exists_281
  · exact exists_282
  · exact exists_283
  · exact exists_284
  · exact exists_285
  · exact exists_286
private theorem exists_block_287_306 (k : ℕ) (hlo : 287 ≤ k) (hhi : k ≤ 306) :
    ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime := by
  interval_cases k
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
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
private theorem exists_block_307_316 (k : ℕ) (hlo : 307 ≤ k) (hhi : k ≤ 316) :
    ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime := by
  interval_cases k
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

private theorem exists_of_range (k : ℕ) (hn : 166 < k) (hN : k ≤ 316) :
    ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime := by
  rcases Nat.lt_or_ge k 187 with h187 | h187
  · exact exists_block_167_186 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h187)
  rcases Nat.lt_or_ge k 207 with h207 | h207
  · exact exists_block_187_206 k h187 (Nat.lt_succ_iff.mp h207)
  rcases Nat.lt_or_ge k 227 with h227 | h227
  · exact exists_block_207_226 k h207 (Nat.lt_succ_iff.mp h227)
  rcases Nat.lt_or_ge k 247 with h247 | h247
  · exact exists_block_227_246 k h227 (Nat.lt_succ_iff.mp h247)
  rcases Nat.lt_or_ge k 267 with h267 | h267
  · exact exists_block_247_266 k h247 (Nat.lt_succ_iff.mp h267)
  rcases Nat.lt_or_ge k 287 with h287 | h287
  · exact exists_block_267_286 k h267 (Nat.lt_succ_iff.mp h287)
  rcases Nat.lt_or_ge k 307 with h307 | h307
  · exact exists_block_287_306 k h287 (Nat.lt_succ_iff.mp h307)
  exact exists_block_307_316 k h307 hN

def H1 : Prop :=
  ∀ k : ℕ, 167 ≤ k → k ≤ 316 → ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime

def H2 : Prop :=
  ∀ k : ℕ, 316 < k → ¬ (6 * k + 5).Prime → ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime

theorem H1_holds : H1 := by
  intro k hn hN
  exact exists_of_range k hn hN

theorem main : H1 → H2 → OMA.R_oeis_a087243_R1_H2_R1.H2 := by
  intro h1 h2 k hk hn
  rcases Nat.lt_or_ge 316 k with h | h
  · exact h2 k h hn
  · exact h1 k hk h

end OMA.R_oeis_a087243_R1_H2_R1_H2_R1
