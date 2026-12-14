import OMAReductions.R_oeis_a087243_R1_H2_R1
import Mathlib

/-
  Every k with 167 ≤ k ≤ 316 has a, r ∈ {1, 5} with 6a + r and 6(a + k) + r prime.
  The leftover is every k > 316.
-/

namespace OMA.R_oeis_a087243_R1_H2_R1_H1_R1

private theorem exists_167 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 167) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_168 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 168) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_169 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 169) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_170 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 170) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_171 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 171) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_172 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 172) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_173 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 173) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_174 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 174) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_175 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 175) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_176 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 176) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_177 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 177) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_178 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 178) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_179 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 179) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_180 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 180) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_181 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 181) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_182 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 182) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_183 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 183) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_184 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 184) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_185 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 185) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_186 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 186) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_187 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 187) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_188 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 188) + r).Prime :=
  ⟨7, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_189 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 189) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_190 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 190) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_191 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 191) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_192 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 192) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_193 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 193) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_194 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 194) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_195 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 195) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_196 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 196) + r).Prime :=
  ⟨6, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_197 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 197) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_198 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 198) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_199 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 199) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_200 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 200) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_201 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 201) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_202 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 202) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_203 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 203) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_204 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 204) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_205 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 205) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_206 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 206) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_207 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 207) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_208 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 208) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_209 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 209) + r).Prime :=
  ⟨6, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_210 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 210) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_211 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 211) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_212 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 212) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_213 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 213) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_214 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 214) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_215 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 215) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_216 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 216) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_217 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 217) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_218 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 218) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_219 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 219) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_220 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 220) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_221 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 221) + r).Prime :=
  ⟨12, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_222 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 222) + r).Prime :=
  ⟨11, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_223 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 223) + r).Prime :=
  ⟨7, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_224 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 224) + r).Prime :=
  ⟨6, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_225 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 225) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_226 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 226) + r).Prime :=
  ⟨7, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_227 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 227) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_228 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 228) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_229 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 229) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_230 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 230) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_231 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 231) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_232 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 232) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_233 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 233) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_234 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 234) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_235 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 235) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_236 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 236) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_237 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 237) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_238 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 238) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_239 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 239) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_240 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 240) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_241 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 241) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_242 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 242) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_243 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 243) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_244 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 244) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_245 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 245) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_246 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 246) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_247 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 247) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_248 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 248) + r).Prime :=
  ⟨7, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_249 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 249) + r).Prime :=
  ⟨6, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_250 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 250) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_251 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 251) + r).Prime :=
  ⟨6, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_252 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 252) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_253 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 253) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_254 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 254) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_255 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 255) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_256 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 256) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_257 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 257) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_258 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 258) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_259 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 259) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_260 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 260) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_261 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 261) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_262 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 262) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_263 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 263) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_264 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 264) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_265 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 265) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_266 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 266) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_267 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 267) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_268 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 268) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_269 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 269) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_270 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 270) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_271 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 271) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_272 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 272) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_273 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 273) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_274 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 274) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_275 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 275) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_276 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 276) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_277 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 277) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_278 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 278) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_279 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 279) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_280 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 280) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_281 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 281) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_282 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 282) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_283 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 283) + r).Prime :=
  ⟨7, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_284 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 284) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_285 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 285) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_286 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 286) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_287 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 287) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_288 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 288) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_289 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 289) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_290 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 290) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_291 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 291) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_292 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 292) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_293 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 293) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_294 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 294) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_295 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 295) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_296 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 296) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_297 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 297) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_298 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 298) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_299 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 299) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_300 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 300) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_301 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 301) + r).Prime :=
  ⟨10, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_302 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 302) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_303 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 303) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_304 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 304) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_305 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 305) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_306 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 306) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_307 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 307) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_308 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 308) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_309 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 309) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_310 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 310) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_311 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 311) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_312 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 312) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_313 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 313) + r).Prime :=
  ⟨12, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_314 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 314) + r).Prime :=
  ⟨11, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_315 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 315) + r).Prime :=
  ⟨7, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_316 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 316) + r).Prime :=
  ⟨6, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_block_167_186 (k : ℕ) (hlo : 167 ≤ k) (hhi : k ≤ 186) :
    ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime := by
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
    ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime := by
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
    ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime := by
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
    ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime := by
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
    ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime := by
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
    ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime := by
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
    ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime := by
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
    ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime := by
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
    ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime := by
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
  ∀ k : ℕ, 167 ≤ k → k ≤ 316 → ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime

def H2 : Prop :=
  ∀ k : ℕ, 316 < k → ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime

theorem H1_holds : H1 := by
  intro k hn hN
  exact exists_of_range k hn hN

theorem main : H1 → H2 → OMA.R_oeis_a087243_R1_H2_R1.H1 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge 316 k with h | h
  · exact h2 k h
  · exact h1 k hk h

end OMA.R_oeis_a087243_R1_H2_R1_H1_R1
