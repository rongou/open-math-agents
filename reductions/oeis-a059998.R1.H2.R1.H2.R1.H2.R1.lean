import OMAReductions.R_oeis_a059998_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 6150 < n ≤ 6300 is a sum of three primes.
  The leftover is every n > 6300.
-/

namespace OMA.R_oeis_a059998_R1_H2_R1_H2_R1_H2_R1

private theorem exists_6151 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6151 :=
  ⟨3, 5, 6143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6152 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6152 :=
  ⟨2, 7, 6143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6153 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6153 :=
  ⟨3, 7, 6143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6154 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6154 :=
  ⟨2, 19, 6133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6155 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6155 :=
  ⟨3, 19, 6133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6156 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6156 :=
  ⟨2, 3, 6151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6157 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6157 :=
  ⟨3, 3, 6151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6158 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6158 :=
  ⟨2, 5, 6151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6159 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6159 :=
  ⟨3, 5, 6151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6160 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6160 :=
  ⟨2, 7, 6151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6161 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6161 :=
  ⟨3, 7, 6151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6162 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6162 :=
  ⟨2, 17, 6143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6163 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6163 :=
  ⟨3, 17, 6143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6164 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6164 :=
  ⟨2, 11, 6151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6165 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6165 :=
  ⟨3, 11, 6151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6166 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6166 :=
  ⟨2, 13, 6151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6167 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6167 :=
  ⟨3, 13, 6151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6168 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6168 :=
  ⟨2, 3, 6163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6169 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6169 :=
  ⟨3, 3, 6163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6170 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6170 :=
  ⟨2, 5, 6163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6171 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6171 :=
  ⟨3, 5, 6163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6172 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6172 :=
  ⟨2, 7, 6163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6173 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6173 :=
  ⟨3, 7, 6163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6174 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6174 :=
  ⟨2, 29, 6143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6175 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6175 :=
  ⟨3, 29, 6143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6176 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6176 :=
  ⟨2, 11, 6163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6177 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6177 :=
  ⟨3, 11, 6163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6178 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6178 :=
  ⟨2, 3, 6173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6179 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6179 :=
  ⟨3, 3, 6173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6180 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6180 :=
  ⟨2, 5, 6173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6181 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6181 :=
  ⟨3, 5, 6173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6182 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6182 :=
  ⟨2, 7, 6173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6183 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6183 :=
  ⟨3, 7, 6173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6184 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6184 :=
  ⟨2, 19, 6163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6185 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6185 :=
  ⟨3, 19, 6163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6186 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6186 :=
  ⟨2, 11, 6173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6187 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6187 :=
  ⟨3, 11, 6173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6188 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6188 :=
  ⟨2, 13, 6173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6189 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6189 :=
  ⟨3, 13, 6173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6190 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6190 :=
  ⟨2, 37, 6151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6191 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6191 :=
  ⟨3, 37, 6151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6192 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6192 :=
  ⟨2, 17, 6173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6193 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6193 :=
  ⟨3, 17, 6173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6194 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6194 :=
  ⟨2, 19, 6173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6195 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6195 :=
  ⟨3, 19, 6173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6196 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6196 :=
  ⟨2, 31, 6163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6197 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6197 :=
  ⟨3, 31, 6163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6198 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6198 :=
  ⟨2, 23, 6173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6199 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6199 :=
  ⟨3, 23, 6173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6200 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6200 :=
  ⟨2, 47, 6151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6201 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6201 :=
  ⟨3, 47, 6151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6202 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6202 :=
  ⟨2, 3, 6197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6203 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6203 :=
  ⟨3, 3, 6197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6204 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6204 :=
  ⟨2, 3, 6199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6205 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6205 :=
  ⟨3, 3, 6199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6206 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6206 :=
  ⟨2, 5, 6199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6207 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6207 :=
  ⟨3, 5, 6199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6208 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6208 :=
  ⟨2, 3, 6203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6209 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6209 :=
  ⟨3, 3, 6203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6210 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6210 :=
  ⟨2, 5, 6203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6211 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6211 :=
  ⟨3, 5, 6203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6212 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6212 :=
  ⟨2, 7, 6203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6213 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6213 :=
  ⟨3, 7, 6203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6214 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6214 :=
  ⟨2, 13, 6199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6215 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6215 :=
  ⟨3, 13, 6199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6216 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6216 :=
  ⟨2, 3, 6211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6217 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6217 :=
  ⟨3, 3, 6211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6218 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6218 :=
  ⟨2, 5, 6211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6219 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6219 :=
  ⟨3, 5, 6211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6220 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6220 :=
  ⟨2, 7, 6211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6221 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6221 :=
  ⟨3, 7, 6211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6222 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6222 :=
  ⟨2, 3, 6217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6223 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6223 :=
  ⟨3, 3, 6217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6224 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6224 :=
  ⟨2, 5, 6217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6225 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6225 :=
  ⟨3, 5, 6217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6226 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6226 :=
  ⟨2, 3, 6221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6227 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6227 :=
  ⟨3, 3, 6221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6228 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6228 :=
  ⟨2, 5, 6221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6229 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6229 :=
  ⟨3, 5, 6221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6230 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6230 :=
  ⟨2, 7, 6221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6231 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6231 :=
  ⟨3, 7, 6221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6232 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6232 :=
  ⟨2, 13, 6217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6233 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6233 :=
  ⟨3, 13, 6217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6234 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6234 :=
  ⟨2, 3, 6229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6235 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6235 :=
  ⟨3, 3, 6229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6236 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6236 :=
  ⟨2, 5, 6229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6237 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6237 :=
  ⟨3, 5, 6229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6238 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6238 :=
  ⟨2, 7, 6229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6239 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6239 :=
  ⟨3, 7, 6229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6240 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6240 :=
  ⟨2, 17, 6221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6241 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6241 :=
  ⟨3, 17, 6221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6242 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6242 :=
  ⟨2, 11, 6229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6243 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6243 :=
  ⟨3, 11, 6229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6244 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6244 :=
  ⟨2, 13, 6229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6245 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6245 :=
  ⟨3, 13, 6229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6246 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6246 :=
  ⟨2, 23, 6221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6247 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6247 :=
  ⟨3, 23, 6221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6248 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6248 :=
  ⟨2, 17, 6229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6249 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6249 :=
  ⟨3, 17, 6229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6250 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6250 :=
  ⟨2, 19, 6229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6251 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6251 :=
  ⟨3, 19, 6229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6252 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6252 :=
  ⟨2, 3, 6247, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6253 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6253 :=
  ⟨3, 3, 6247, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6254 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6254 :=
  ⟨2, 5, 6247, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6255 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6255 :=
  ⟨3, 5, 6247, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6256 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6256 :=
  ⟨2, 7, 6247, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6257 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6257 :=
  ⟨3, 7, 6247, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6258 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6258 :=
  ⟨2, 53, 6203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6259 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6259 :=
  ⟨3, 53, 6203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6260 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6260 :=
  ⟨2, 11, 6247, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6261 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6261 :=
  ⟨3, 11, 6247, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6262 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6262 :=
  ⟨2, 3, 6257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6263 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6263 :=
  ⟨3, 3, 6257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6264 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6264 :=
  ⟨2, 5, 6257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6265 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6265 :=
  ⟨3, 5, 6257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6266 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6266 :=
  ⟨2, 7, 6257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6267 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6267 :=
  ⟨3, 7, 6257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6268 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6268 :=
  ⟨2, 3, 6263, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6269 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6269 :=
  ⟨3, 3, 6263, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6270 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6270 :=
  ⟨2, 5, 6263, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6271 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6271 :=
  ⟨3, 5, 6263, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6272 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6272 :=
  ⟨2, 7, 6263, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6273 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6273 :=
  ⟨3, 7, 6263, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6274 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6274 :=
  ⟨2, 3, 6269, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6275 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6275 :=
  ⟨3, 3, 6269, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6276 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6276 :=
  ⟨2, 3, 6271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6277 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6277 :=
  ⟨3, 3, 6271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6278 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6278 :=
  ⟨2, 5, 6271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6279 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6279 :=
  ⟨3, 5, 6271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6280 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6280 :=
  ⟨2, 7, 6271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6281 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6281 :=
  ⟨3, 7, 6271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6282 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6282 :=
  ⟨2, 3, 6277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6283 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6283 :=
  ⟨3, 3, 6277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6284 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6284 :=
  ⟨2, 5, 6277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6285 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6285 :=
  ⟨3, 5, 6277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6286 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6286 :=
  ⟨2, 7, 6277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6287 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6287 :=
  ⟨3, 7, 6277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6288 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6288 :=
  ⟨2, 17, 6269, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6289 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6289 :=
  ⟨3, 17, 6269, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6290 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6290 :=
  ⟨2, 11, 6277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6291 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6291 :=
  ⟨3, 11, 6277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6292 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6292 :=
  ⟨2, 3, 6287, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6293 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6293 :=
  ⟨3, 3, 6287, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6294 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6294 :=
  ⟨2, 5, 6287, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6295 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6295 :=
  ⟨3, 5, 6287, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6296 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6296 :=
  ⟨2, 7, 6287, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6297 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6297 :=
  ⟨3, 7, 6287, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6298 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6298 :=
  ⟨2, 19, 6277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6299 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6299 :=
  ⟨3, 19, 6277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6300 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6300 :=
  ⟨2, 11, 6287, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_6151_6170 (n : ℕ) (hlo : 6151 ≤ n) (hhi : n ≤ 6170) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_6151
  · exact exists_6152
  · exact exists_6153
  · exact exists_6154
  · exact exists_6155
  · exact exists_6156
  · exact exists_6157
  · exact exists_6158
  · exact exists_6159
  · exact exists_6160
  · exact exists_6161
  · exact exists_6162
  · exact exists_6163
  · exact exists_6164
  · exact exists_6165
  · exact exists_6166
  · exact exists_6167
  · exact exists_6168
  · exact exists_6169
  · exact exists_6170
private theorem exists_block_6171_6190 (n : ℕ) (hlo : 6171 ≤ n) (hhi : n ≤ 6190) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_6171
  · exact exists_6172
  · exact exists_6173
  · exact exists_6174
  · exact exists_6175
  · exact exists_6176
  · exact exists_6177
  · exact exists_6178
  · exact exists_6179
  · exact exists_6180
  · exact exists_6181
  · exact exists_6182
  · exact exists_6183
  · exact exists_6184
  · exact exists_6185
  · exact exists_6186
  · exact exists_6187
  · exact exists_6188
  · exact exists_6189
  · exact exists_6190
private theorem exists_block_6191_6210 (n : ℕ) (hlo : 6191 ≤ n) (hhi : n ≤ 6210) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_6191
  · exact exists_6192
  · exact exists_6193
  · exact exists_6194
  · exact exists_6195
  · exact exists_6196
  · exact exists_6197
  · exact exists_6198
  · exact exists_6199
  · exact exists_6200
  · exact exists_6201
  · exact exists_6202
  · exact exists_6203
  · exact exists_6204
  · exact exists_6205
  · exact exists_6206
  · exact exists_6207
  · exact exists_6208
  · exact exists_6209
  · exact exists_6210
private theorem exists_block_6211_6230 (n : ℕ) (hlo : 6211 ≤ n) (hhi : n ≤ 6230) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_6211
  · exact exists_6212
  · exact exists_6213
  · exact exists_6214
  · exact exists_6215
  · exact exists_6216
  · exact exists_6217
  · exact exists_6218
  · exact exists_6219
  · exact exists_6220
  · exact exists_6221
  · exact exists_6222
  · exact exists_6223
  · exact exists_6224
  · exact exists_6225
  · exact exists_6226
  · exact exists_6227
  · exact exists_6228
  · exact exists_6229
  · exact exists_6230
private theorem exists_block_6231_6250 (n : ℕ) (hlo : 6231 ≤ n) (hhi : n ≤ 6250) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_6231
  · exact exists_6232
  · exact exists_6233
  · exact exists_6234
  · exact exists_6235
  · exact exists_6236
  · exact exists_6237
  · exact exists_6238
  · exact exists_6239
  · exact exists_6240
  · exact exists_6241
  · exact exists_6242
  · exact exists_6243
  · exact exists_6244
  · exact exists_6245
  · exact exists_6246
  · exact exists_6247
  · exact exists_6248
  · exact exists_6249
  · exact exists_6250
private theorem exists_block_6251_6270 (n : ℕ) (hlo : 6251 ≤ n) (hhi : n ≤ 6270) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_6251
  · exact exists_6252
  · exact exists_6253
  · exact exists_6254
  · exact exists_6255
  · exact exists_6256
  · exact exists_6257
  · exact exists_6258
  · exact exists_6259
  · exact exists_6260
  · exact exists_6261
  · exact exists_6262
  · exact exists_6263
  · exact exists_6264
  · exact exists_6265
  · exact exists_6266
  · exact exists_6267
  · exact exists_6268
  · exact exists_6269
  · exact exists_6270
private theorem exists_block_6271_6290 (n : ℕ) (hlo : 6271 ≤ n) (hhi : n ≤ 6290) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_6271
  · exact exists_6272
  · exact exists_6273
  · exact exists_6274
  · exact exists_6275
  · exact exists_6276
  · exact exists_6277
  · exact exists_6278
  · exact exists_6279
  · exact exists_6280
  · exact exists_6281
  · exact exists_6282
  · exact exists_6283
  · exact exists_6284
  · exact exists_6285
  · exact exists_6286
  · exact exists_6287
  · exact exists_6288
  · exact exists_6289
  · exact exists_6290
private theorem exists_block_6291_6300 (n : ℕ) (hlo : 6291 ≤ n) (hhi : n ≤ 6300) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_6291
  · exact exists_6292
  · exact exists_6293
  · exact exists_6294
  · exact exists_6295
  · exact exists_6296
  · exact exists_6297
  · exact exists_6298
  · exact exists_6299
  · exact exists_6300

private theorem exists_of_range (n : ℕ) (hn : 6150 < n) (hN : n ≤ 6300) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  rcases Nat.lt_or_ge n 6171 with h6171 | h6171
  · exact exists_block_6151_6170 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h6171)
  rcases Nat.lt_or_ge n 6191 with h6191 | h6191
  · exact exists_block_6171_6190 n h6171 (Nat.lt_succ_iff.mp h6191)
  rcases Nat.lt_or_ge n 6211 with h6211 | h6211
  · exact exists_block_6191_6210 n h6191 (Nat.lt_succ_iff.mp h6211)
  rcases Nat.lt_or_ge n 6231 with h6231 | h6231
  · exact exists_block_6211_6230 n h6211 (Nat.lt_succ_iff.mp h6231)
  rcases Nat.lt_or_ge n 6251 with h6251 | h6251
  · exact exists_block_6231_6250 n h6231 (Nat.lt_succ_iff.mp h6251)
  rcases Nat.lt_or_ge n 6271 with h6271 | h6271
  · exact exists_block_6251_6270 n h6251 (Nat.lt_succ_iff.mp h6271)
  rcases Nat.lt_or_ge n 6291 with h6291 | h6291
  · exact exists_block_6271_6290 n h6271 (Nat.lt_succ_iff.mp h6291)
  exact exists_block_6291_6300 n h6291 hN

def H1 : Prop :=
  ∀ n : ℕ, 6150 < n → n ≤ 6300 → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, 6300 < n → 5 < n → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a059998_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hl h5
  rcases Nat.lt_or_ge 6300 n with h | h
  · exact h2 n h h5
  · exact h1 n hl h

end OMA.R_oeis_a059998_R1_H2_R1_H2_R1_H2_R1
