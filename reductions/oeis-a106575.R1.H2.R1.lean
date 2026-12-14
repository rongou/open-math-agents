import OMAReductions.R_oeis_a106575_R1
import Mathlib

/-
  For every m with 150 < m ≤ 300, (2m)^2 is a sum of two primes and a difference of two primes.
  The leftover is every m > 300.
-/

namespace OMA.R_oeis_a106575_R1_H2_R1

private theorem exists_151 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 151) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 151) ^ 2 = p) :=
  ⟨⟨5, 91199, by norm_num, by norm_num, by norm_num⟩, ⟨91283, 79, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_152 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 152) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 152) ^ 2 = p) :=
  ⟨⟨3, 92413, by norm_num, by norm_num, by norm_num⟩, ⟨92419, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_153 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 153) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 153) ^ 2 = p) :=
  ⟨⟨7, 93629, by norm_num, by norm_num, by norm_num⟩, ⟨93683, 47, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_154 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 154) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 154) ^ 2 = p) :=
  ⟨⟨17, 94847, by norm_num, by norm_num, by norm_num⟩, ⟨94907, 43, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_155 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 155) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 155) ^ 2 = p) :=
  ⟨⟨3, 96097, by norm_num, by norm_num, by norm_num⟩, ⟨96137, 37, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_156 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 156) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 156) ^ 2 = p) :=
  ⟨⟨17, 97327, by norm_num, by norm_num, by norm_num⟩, ⟨97367, 23, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_157 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 157) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 157) ^ 2 = p) :=
  ⟨⟨23, 98573, by norm_num, by norm_num, by norm_num⟩, ⟨98627, 31, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_158 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 158) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 158) ^ 2 = p) :=
  ⟨⟨17, 99839, by norm_num, by norm_num, by norm_num⟩, ⟨99859, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_159 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 159) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 159) ^ 2 = p) :=
  ⟨⟨5, 101119, by norm_num, by norm_num, by norm_num⟩, ⟨101141, 17, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_160 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 160) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 160) ^ 2 = p) :=
  ⟨⟨3, 102397, by norm_num, by norm_num, by norm_num⟩, ⟨102407, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_161 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 161) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 161) ^ 2 = p) :=
  ⟨⟨3, 103681, by norm_num, by norm_num, by norm_num⟩, ⟨103687, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_162 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 162) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 162) ^ 2 = p) :=
  ⟨⟨5, 104971, by norm_num, by norm_num, by norm_num⟩, ⟨104987, 11, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_163 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 163) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 163) ^ 2 = p) :=
  ⟨⟨3, 106273, by norm_num, by norm_num, by norm_num⟩, ⟨106279, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_164 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 164) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 164) ^ 2 = p) :=
  ⟨⟨3, 107581, by norm_num, by norm_num, by norm_num⟩, ⟨107603, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_165 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 165) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 165) ^ 2 = p) :=
  ⟨⟨7, 108893, by norm_num, by norm_num, by norm_num⟩, ⟨108907, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_166 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 166) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 166) ^ 2 = p) :=
  ⟨⟨3, 110221, by norm_num, by norm_num, by norm_num⟩, ⟨110237, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_167 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 167) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 167) ^ 2 = p) :=
  ⟨⟨17, 111539, by norm_num, by norm_num, by norm_num⟩, ⟨111593, 37, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_168 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 168) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 168) ^ 2 = p) :=
  ⟨⟨19, 112877, by norm_num, by norm_num, by norm_num⟩, ⟨112901, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_169 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 169) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 169) ^ 2 = p) :=
  ⟨⟨23, 114221, by norm_num, by norm_num, by norm_num⟩, ⟨114281, 37, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_170 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 170) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 170) ^ 2 = p) :=
  ⟨⟨3, 115597, by norm_num, by norm_num, by norm_num⟩, ⟨115603, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_171 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 171) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 171) ^ 2 = p) :=
  ⟨⟨5, 116959, by norm_num, by norm_num, by norm_num⟩, ⟨116969, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_172 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 172) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 172) ^ 2 = p) :=
  ⟨⟨59, 118277, by norm_num, by norm_num, by norm_num⟩, ⟨118343, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_173 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 173) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 173) ^ 2 = p) :=
  ⟨⟨17, 119699, by norm_num, by norm_num, by norm_num⟩, ⟨119723, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_174 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 174) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 174) ^ 2 = p) :=
  ⟨⟨23, 121081, by norm_num, by norm_num, by norm_num⟩, ⟨121123, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_175 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 175) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 175) ^ 2 = p) :=
  ⟨⟨3, 122497, by norm_num, by norm_num, by norm_num⟩, ⟨122503, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_176 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 176) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 176) ^ 2 = p) :=
  ⟨⟨17, 123887, by norm_num, by norm_num, by norm_num⟩, ⟨123911, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_177 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 177) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 177) ^ 2 = p) :=
  ⟨⟨5, 125311, by norm_num, by norm_num, by norm_num⟩, ⟨125329, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_178 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 178) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 178) ^ 2 = p) :=
  ⟨⟨3, 126733, by norm_num, by norm_num, by norm_num⟩, ⟨126739, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_179 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 179) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 179) ^ 2 = p) :=
  ⟨⟨5, 128159, by norm_num, by norm_num, by norm_num⟩, ⟨128201, 37, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_180 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 180) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 180) ^ 2 = p) :=
  ⟨⟨7, 129593, by norm_num, by norm_num, by norm_num⟩, ⟨129607, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_181 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 181) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 181) ^ 2 = p) :=
  ⟨⟨3, 131041, by norm_num, by norm_num, by norm_num⟩, ⟨131063, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_182 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 182) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 182) ^ 2 = p) :=
  ⟨⟨5, 132491, by norm_num, by norm_num, by norm_num⟩, ⟨132499, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_183 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 183) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 183) ^ 2 = p) :=
  ⟨⟨7, 133949, by norm_num, by norm_num, by norm_num⟩, ⟨133963, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_184 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 184) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 184) ^ 2 = p) :=
  ⟨⟨71, 135353, by norm_num, by norm_num, by norm_num⟩, ⟨135427, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_185 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 185) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 185) ^ 2 = p) :=
  ⟨⟨3, 136897, by norm_num, by norm_num, by norm_num⟩, ⟨136943, 43, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_186 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 186) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 186) ^ 2 = p) :=
  ⟨⟨11, 138373, by norm_num, by norm_num, by norm_num⟩, ⟨138389, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_187 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 187) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 187) ^ 2 = p) :=
  ⟨⟨5, 139871, by norm_num, by norm_num, by norm_num⟩, ⟨139883, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_188 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 188) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 188) ^ 2 = p) :=
  ⟨⟨5, 141371, by norm_num, by norm_num, by norm_num⟩, ⟨141413, 37, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_189 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 189) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 189) ^ 2 = p) :=
  ⟨⟨11, 142873, by norm_num, by norm_num, by norm_num⟩, ⟨142897, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_190 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 190) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 190) ^ 2 = p) :=
  ⟨⟨17, 144383, by norm_num, by norm_num, by norm_num⟩, ⟨144407, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_191 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 191) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 191) ^ 2 = p) :=
  ⟨⟨101, 145823, by norm_num, by norm_num, by norm_num⟩, ⟨145931, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_192 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 192) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 192) ^ 2 = p) :=
  ⟨⟨5, 147451, by norm_num, by norm_num, by norm_num⟩, ⟨147487, 31, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_193 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 193) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 193) ^ 2 = p) :=
  ⟨⟨5, 148991, by norm_num, by norm_num, by norm_num⟩, ⟨149027, 31, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_194 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 194) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 194) ^ 2 = p) :=
  ⟨⟨11, 150533, by norm_num, by norm_num, by norm_num⟩, ⟨150551, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_195 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 195) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 195) ^ 2 = p) :=
  ⟨⟨7, 152093, by norm_num, by norm_num, by norm_num⟩, ⟨152111, 11, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_196 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 196) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 196) ^ 2 = p) :=
  ⟨⟨23, 153641, by norm_num, by norm_num, by norm_num⟩, ⟨153701, 37, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_197 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 197) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 197) ^ 2 = p) :=
  ⟨⟨5, 155231, by norm_num, by norm_num, by norm_num⟩, ⟨155303, 67, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_198 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 198) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 198) ^ 2 = p) :=
  ⟨⟨17, 156799, by norm_num, by norm_num, by norm_num⟩, ⟨156823, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_199 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 199) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 199) ^ 2 = p) :=
  ⟨⟨11, 158393, by norm_num, by norm_num, by norm_num⟩, ⟨158407, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_200 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 200) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 200) ^ 2 = p) :=
  ⟨⟨23, 159977, by norm_num, by norm_num, by norm_num⟩, ⟨160019, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_201 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 201) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 201) ^ 2 = p) :=
  ⟨⟨5, 161599, by norm_num, by norm_num, by norm_num⟩, ⟨161611, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_202 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 202) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 202) ^ 2 = p) :=
  ⟨⟨5, 163211, by norm_num, by norm_num, by norm_num⟩, ⟨163223, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_203 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 203) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 203) ^ 2 = p) :=
  ⟨⟨5, 164831, by norm_num, by norm_num, by norm_num⟩, ⟨164839, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_204 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 204) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 204) ^ 2 = p) :=
  ⟨⟨7, 166457, by norm_num, by norm_num, by norm_num⟩, ⟨166471, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_205 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 205) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 205) ^ 2 = p) :=
  ⟨⟨11, 168089, by norm_num, by norm_num, by norm_num⟩, ⟨168143, 43, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_206 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 206) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 206) ^ 2 = p) :=
  ⟨⟨11, 169733, by norm_num, by norm_num, by norm_num⟩, ⟨169751, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_207 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 207) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 207) ^ 2 = p) :=
  ⟨⟨13, 171383, by norm_num, by norm_num, by norm_num⟩, ⟨171401, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_208 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 208) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 208) ^ 2 = p) :=
  ⟨⟨3, 173053, by norm_num, by norm_num, by norm_num⟩, ⟨173059, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_209 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 209) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 209) ^ 2 = p) :=
  ⟨⟨3, 174721, by norm_num, by norm_num, by norm_num⟩, ⟨174737, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_210 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 210) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 210) ^ 2 = p) :=
  ⟨⟨11, 176389, by norm_num, by norm_num, by norm_num⟩, ⟨176413, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_211 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 211) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 211) ^ 2 = p) :=
  ⟨⟨17, 178067, by norm_num, by norm_num, by norm_num⟩, ⟨178091, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_212 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 212) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 212) ^ 2 = p) :=
  ⟨⟨59, 179717, by norm_num, by norm_num, by norm_num⟩, ⟨179779, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_213 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 213) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 213) ^ 2 = p) :=
  ⟨⟨17, 181459, by norm_num, by norm_num, by norm_num⟩, ⟨181499, 23, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_214 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 214) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 214) ^ 2 = p) :=
  ⟨⟨17, 183167, by norm_num, by norm_num, by norm_num⟩, ⟨183191, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_215 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 215) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 215) ^ 2 = p) :=
  ⟨⟨41, 184859, by norm_num, by norm_num, by norm_num⟩, ⟨184903, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_216 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 216) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 216) ^ 2 = p) :=
  ⟨⟨5, 186619, by norm_num, by norm_num, by norm_num⟩, ⟨186629, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_217 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 217) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 217) ^ 2 = p) :=
  ⟨⟨5, 188351, by norm_num, by norm_num, by norm_num⟩, ⟨188359, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_218 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 218) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 218) ^ 2 = p) :=
  ⟨⟨3, 190093, by norm_num, by norm_num, by norm_num⟩, ⟨190367, 271, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_219 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 219) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 219) ^ 2 = p) :=
  ⟨⟨7, 191837, by norm_num, by norm_num, by norm_num⟩, ⟨191861, 17, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_220 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 220) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 220) ^ 2 = p) :=
  ⟨⟨3, 193597, by norm_num, by norm_num, by norm_num⟩, ⟨193603, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_221 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 221) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 221) ^ 2 = p) :=
  ⟨⟨5, 195359, by norm_num, by norm_num, by norm_num⟩, ⟨195401, 37, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_222 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 222) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 222) ^ 2 = p) :=
  ⟨⟨13, 197123, by norm_num, by norm_num, by norm_num⟩, ⟨197147, 11, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_223 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 223) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 223) ^ 2 = p) :=
  ⟨⟨17, 198899, by norm_num, by norm_num, by norm_num⟩, ⟨198929, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_224 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 224) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 224) ^ 2 = p) :=
  ⟨⟨5, 200699, by norm_num, by norm_num, by norm_num⟩, ⟨200723, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_225 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 225) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 225) ^ 2 = p) :=
  ⟨⟨7, 202493, by norm_num, by norm_num, by norm_num⟩, ⟨202519, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_226 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 226) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 226) ^ 2 = p) :=
  ⟨⟨3, 204301, by norm_num, by norm_num, by norm_num⟩, ⟨204311, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_227 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 227) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 227) ^ 2 = p) :=
  ⟨⟨47, 206069, by norm_num, by norm_num, by norm_num⟩, ⟨206123, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_228 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 228) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 228) ^ 2 = p) :=
  ⟨⟨5, 207931, by norm_num, by norm_num, by norm_num⟩, ⟨207941, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_229 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 229) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 229) ^ 2 = p) :=
  ⟨⟨47, 209717, by norm_num, by norm_num, by norm_num⟩, ⟨209767, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_230 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 230) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 230) ^ 2 = p) :=
  ⟨⟨3, 211597, by norm_num, by norm_num, by norm_num⟩, ⟨211619, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_231 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 231) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 231) ^ 2 = p) :=
  ⟨⟨37, 213407, by norm_num, by norm_num, by norm_num⟩, ⟨213449, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_232 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 232) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 232) ^ 2 = p) :=
  ⟨⟨17, 215279, by norm_num, by norm_num, by norm_num⟩, ⟨215309, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_233 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 233) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 233) ^ 2 = p) :=
  ⟨⟨239, 216917, by norm_num, by norm_num, by norm_num⟩, ⟨217163, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_234 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 234) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 234) ^ 2 = p) :=
  ⟨⟨5, 219019, by norm_num, by norm_num, by norm_num⟩, ⟨219031, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_235 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 235) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 235) ^ 2 = p) :=
  ⟨⟨3, 220897, by norm_num, by norm_num, by norm_num⟩, ⟨220903, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_236 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 236) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 236) ^ 2 = p) :=
  ⟨⟨5, 222779, by norm_num, by norm_num, by norm_num⟩, ⟨222787, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_237 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 237) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 237) ^ 2 = p) :=
  ⟨⟨7, 224669, by norm_num, by norm_num, by norm_num⟩, ⟨224683, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_238 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 238) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 238) ^ 2 = p) :=
  ⟨⟨5, 226571, by norm_num, by norm_num, by norm_num⟩, ⟨226637, 61, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_239 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 239) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 239) ^ 2 = p) :=
  ⟨⟨5, 228479, by norm_num, by norm_num, by norm_num⟩, ⟨228521, 37, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_240 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 240) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 240) ^ 2 = p) :=
  ⟨⟨7, 230393, by norm_num, by norm_num, by norm_num⟩, ⟨230431, 31, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_241 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 241) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 241) ^ 2 = p) :=
  ⟨⟨17, 232307, by norm_num, by norm_num, by norm_num⟩, ⟨232367, 43, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_242 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 242) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 242) ^ 2 = p) :=
  ⟨⟨17, 234239, by norm_num, by norm_num, by norm_num⟩, ⟨234259, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_243 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 243) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 243) ^ 2 = p) :=
  ⟨⟨29, 236167, by norm_num, by norm_num, by norm_num⟩, ⟨236207, 11, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_244 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 244) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 244) ^ 2 = p) :=
  ⟨⟨3, 238141, by norm_num, by norm_num, by norm_num⟩, ⟨238151, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_245 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 245) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 245) ^ 2 = p) :=
  ⟨⟨11, 240089, by norm_num, by norm_num, by norm_num⟩, ⟨240113, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_246 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 246) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 246) ^ 2 = p) :=
  ⟨⟨5, 242059, by norm_num, by norm_num, by norm_num⟩, ⟨242069, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_247 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 247) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 247) ^ 2 = p) :=
  ⟨⟨3, 244033, by norm_num, by norm_num, by norm_num⟩, ⟨244043, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_248 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 248) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 248) ^ 2 = p) :=
  ⟨⟨5, 246011, by norm_num, by norm_num, by norm_num⟩, ⟨246119, 103, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_249 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 249) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 249) ^ 2 = p) :=
  ⟨⟨5, 247999, by norm_num, by norm_num, by norm_num⟩, ⟨248021, 17, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_250 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 250) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 250) ^ 2 = p) :=
  ⟨⟨11, 249989, by norm_num, by norm_num, by norm_num⟩, ⟨250007, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_251 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 251) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 251) ^ 2 = p) :=
  ⟨⟨3, 252001, by norm_num, by norm_num, by norm_num⟩, ⟨252017, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_252 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 252) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 252) ^ 2 = p) :=
  ⟨⟨13, 254003, by norm_num, by norm_num, by norm_num⟩, ⟨254021, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_253 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 253) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 253) ^ 2 = p) :=
  ⟨⟨3, 256033, by norm_num, by norm_num, by norm_num⟩, ⟨256049, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_254 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 254) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 254) ^ 2 = p) :=
  ⟨⟨3, 258061, by norm_num, by norm_num, by norm_num⟩, ⟨258067, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_255 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 255) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 255) ^ 2 = p) :=
  ⟨⟨11, 260089, by norm_num, by norm_num, by norm_num⟩, ⟨260111, 11, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_256 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 256) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 256) ^ 2 = p) :=
  ⟨⟨5, 262139, by norm_num, by norm_num, by norm_num⟩, ⟨262147, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_257 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 257) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 257) ^ 2 = p) :=
  ⟨⟨17, 264179, by norm_num, by norm_num, by norm_num⟩, ⟨264263, 67, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_258 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 258) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 258) ^ 2 = p) :=
  ⟨⟨17, 266239, by norm_num, by norm_num, by norm_num⟩, ⟨266261, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_259 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 259) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 259) ^ 2 = p) :=
  ⟨⟨41, 268283, by norm_num, by norm_num, by norm_num⟩, ⟨268343, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_260 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 260) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 260) ^ 2 = p) :=
  ⟨⟨29, 270371, by norm_num, by norm_num, by norm_num⟩, ⟨270407, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_261 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 261) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 261) ^ 2 = p) :=
  ⟨⟨7, 272477, by norm_num, by norm_num, by norm_num⟩, ⟨272507, 23, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_262 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 262) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 262) ^ 2 = p) :=
  ⟨⟨47, 274529, by norm_num, by norm_num, by norm_num⟩, ⟨274579, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_263 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 263) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 263) ^ 2 = p) :=
  ⟨⟨3, 276673, by norm_num, by norm_num, by norm_num⟩, ⟨276707, 31, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_264 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 264) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 264) ^ 2 = p) :=
  ⟨⟨17, 278767, by norm_num, by norm_num, by norm_num⟩, ⟨278801, 17, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_265 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 265) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 265) ^ 2 = p) :=
  ⟨⟨3, 280897, by norm_num, by norm_num, by norm_num⟩, ⟨280913, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_266 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 266) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 266) ^ 2 = p) :=
  ⟨⟨17, 283007, by norm_num, by norm_num, by norm_num⟩, ⟨283027, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_267 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 267) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 267) ^ 2 = p) :=
  ⟨⟨5, 285151, by norm_num, by norm_num, by norm_num⟩, ⟨285161, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_268 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 268) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 268) ^ 2 = p) :=
  ⟨⟨5, 287291, by norm_num, by norm_num, by norm_num⟩, ⟨287327, 31, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_269 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 269) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 269) ^ 2 = p) :=
  ⟨⟨5, 289439, by norm_num, by norm_num, by norm_num⟩, ⟨289463, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_270 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 270) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 270) ^ 2 = p) :=
  ⟨⟨31, 291569, by norm_num, by norm_num, by norm_num⟩, ⟨291619, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_271 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 271) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 271) ^ 2 = p) :=
  ⟨⟨41, 293723, by norm_num, by norm_num, by norm_num⟩, ⟨293767, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_272 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 272) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 272) ^ 2 = p) :=
  ⟨⟨59, 295877, by norm_num, by norm_num, by norm_num⟩, ⟨295943, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_273 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 273) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 273) ^ 2 = p) :=
  ⟨⟨17, 298099, by norm_num, by norm_num, by norm_num⟩, ⟨298153, 37, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_274 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 274) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 274) ^ 2 = p) :=
  ⟨⟨3, 300301, by norm_num, by norm_num, by norm_num⟩, ⟨300317, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_275 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 275) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 275) ^ 2 = p) :=
  ⟨⟨17, 302483, by norm_num, by norm_num, by norm_num⟩, ⟨302507, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_276 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 276) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 276) ^ 2 = p) :=
  ⟨⟨17, 304687, by norm_num, by norm_num, by norm_num⟩, ⟨304709, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_277 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 277) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 277) ^ 2 = p) :=
  ⟨⟨3, 306913, by norm_num, by norm_num, by norm_num⟩, ⟨306919, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_278 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 278) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 278) ^ 2 = p) :=
  ⟨⟨5, 309131, by norm_num, by norm_num, by norm_num⟩, ⟨309167, 31, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_279 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 279) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 279) ^ 2 = p) :=
  ⟨⟨5, 311359, by norm_num, by norm_num, by norm_num⟩, ⟨311371, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_280 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 280) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 280) ^ 2 = p) :=
  ⟨⟨3, 313597, by norm_num, by norm_num, by norm_num⟩, ⟨313603, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_281 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 281) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 281) ^ 2 = p) :=
  ⟨⟨41, 315803, by norm_num, by norm_num, by norm_num⟩, ⟨315851, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_282 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 282) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 282) ^ 2 = p) :=
  ⟨⟨19, 318077, by norm_num, by norm_num, by norm_num⟩, ⟨318103, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_283 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 283) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 283) ^ 2 = p) :=
  ⟨⟨17, 320339, by norm_num, by norm_num, by norm_num⟩, ⟨320387, 31, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_284 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 284) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 284) ^ 2 = p) :=
  ⟨⟨11, 322613, by norm_num, by norm_num, by norm_num⟩, ⟨322627, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_285 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 285) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 285) ^ 2 = p) :=
  ⟨⟨7, 324893, by norm_num, by norm_num, by norm_num⟩, ⟨324931, 31, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_286 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 286) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 286) ^ 2 = p) :=
  ⟨⟨5, 327179, by norm_num, by norm_num, by norm_num⟩, ⟨327203, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_287 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 287) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 287) ^ 2 = p) :=
  ⟨⟨3, 329473, by norm_num, by norm_num, by norm_num⟩, ⟨329489, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_288 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 288) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 288) ^ 2 = p) :=
  ⟨⟨7, 331769, by norm_num, by norm_num, by norm_num⟩, ⟨331781, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_289 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 289) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 289) ^ 2 = p) :=
  ⟨⟨41, 334043, by norm_num, by norm_num, by norm_num⟩, ⟨334127, 43, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_290 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 290) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 290) ^ 2 = p) :=
  ⟨⟨3, 336397, by norm_num, by norm_num, by norm_num⟩, ⟨336403, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_291 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 291) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 291) ^ 2 = p) :=
  ⟨⟨7, 338717, by norm_num, by norm_num, by norm_num⟩, ⟨338731, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_292 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 292) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 292) ^ 2 = p) :=
  ⟨⟨29, 341027, by norm_num, by norm_num, by norm_num⟩, ⟨341059, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_293 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 293) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 293) ^ 2 = p) :=
  ⟨⟨3, 343393, by norm_num, by norm_num, by norm_num⟩, ⟨343433, 37, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_294 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 294) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 294) ^ 2 = p) :=
  ⟨⟨5, 345739, by norm_num, by norm_num, by norm_num⟩, ⟨345749, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_295 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 295) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 295) ^ 2 = p) :=
  ⟨⟨3, 348097, by norm_num, by norm_num, by norm_num⟩, ⟨348209, 109, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_296 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 296) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 296) ^ 2 = p) :=
  ⟨⟨5, 350459, by norm_num, by norm_num, by norm_num⟩, ⟨350561, 97, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_297 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 297) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 297) ^ 2 = p) :=
  ⟨⟨5, 352831, by norm_num, by norm_num, by norm_num⟩, ⟨352841, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_298 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 298) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 298) ^ 2 = p) :=
  ⟨⟨5, 355211, by norm_num, by norm_num, by norm_num⟩, ⟨355343, 127, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_299 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 299) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 299) ^ 2 = p) :=
  ⟨⟨11, 357593, by norm_num, by norm_num, by norm_num⟩, ⟨357611, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_300 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 300) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 300) ^ 2 = p) :=
  ⟨⟨13, 359987, by norm_num, by norm_num, by norm_num⟩, ⟨360007, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_block_151_170 (m : ℕ) (hlo : 151 ≤ m) (hhi : m ≤ 170) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p) := by
  interval_cases m
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164
  · exact exists_165
  · exact exists_166
  · exact exists_167
  · exact exists_168
  · exact exists_169
  · exact exists_170
private theorem exists_block_171_190 (m : ℕ) (hlo : 171 ≤ m) (hhi : m ≤ 190) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p) := by
  interval_cases m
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
  · exact exists_187
  · exact exists_188
  · exact exists_189
  · exact exists_190
private theorem exists_block_191_210 (m : ℕ) (hlo : 191 ≤ m) (hhi : m ≤ 210) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p) := by
  interval_cases m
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
  · exact exists_207
  · exact exists_208
  · exact exists_209
  · exact exists_210
private theorem exists_block_211_230 (m : ℕ) (hlo : 211 ≤ m) (hhi : m ≤ 230) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p) := by
  interval_cases m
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
  · exact exists_227
  · exact exists_228
  · exact exists_229
  · exact exists_230
private theorem exists_block_231_250 (m : ℕ) (hlo : 231 ≤ m) (hhi : m ≤ 250) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p) := by
  interval_cases m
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
  · exact exists_247
  · exact exists_248
  · exact exists_249
  · exact exists_250
private theorem exists_block_251_270 (m : ℕ) (hlo : 251 ≤ m) (hhi : m ≤ 270) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p) := by
  interval_cases m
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
private theorem exists_block_271_290 (m : ℕ) (hlo : 271 ≤ m) (hhi : m ≤ 290) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p) := by
  interval_cases m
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
private theorem exists_block_291_300 (m : ℕ) (hlo : 291 ≤ m) (hhi : m ≤ 300) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p) := by
  interval_cases m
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

private theorem exists_of_range (m : ℕ) (hn : 150 < m) (hN : m ≤ 300) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p) := by
  rcases Nat.lt_or_ge m 171 with h171 | h171
  · exact exists_block_151_170 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h171)
  rcases Nat.lt_or_ge m 191 with h191 | h191
  · exact exists_block_171_190 m h171 (Nat.lt_succ_iff.mp h191)
  rcases Nat.lt_or_ge m 211 with h211 | h211
  · exact exists_block_191_210 m h191 (Nat.lt_succ_iff.mp h211)
  rcases Nat.lt_or_ge m 231 with h231 | h231
  · exact exists_block_211_230 m h211 (Nat.lt_succ_iff.mp h231)
  rcases Nat.lt_or_ge m 251 with h251 | h251
  · exact exists_block_231_250 m h231 (Nat.lt_succ_iff.mp h251)
  rcases Nat.lt_or_ge m 271 with h271 | h271
  · exact exists_block_251_270 m h251 (Nat.lt_succ_iff.mp h271)
  rcases Nat.lt_or_ge m 291 with h291 | h291
  · exact exists_block_271_290 m h271 (Nat.lt_succ_iff.mp h291)
  exact exists_block_291_300 m h291 hN

def H1 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p)

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → 0 < m → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p)

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a106575_R1.H2 := by
  intro h1 h2 m hl h0
  rcases Nat.lt_or_ge 300 m with h | h
  · exact h2 m h h0
  · exact h1 m hl h

end OMA.R_oeis_a106575_R1_H2_R1
