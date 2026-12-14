import OMAReductions.R_oeis_a219025_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 5150 < n ≤ 5300 has a prime p < n with 6n - p and 6n + p prime.
  The leftover is every n > 5300.
-/

namespace OMA.R_oeis_a219025_R1_H2_R1_H2_R1_H2_R1

private theorem exists_5151 : ∃ p : ℕ, p < 5151 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5151 - p) ∧ Nat.Prime (6 * 5151 + p) :=
  ⟨313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5152 : ∃ p : ℕ, p < 5152 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5152 - p) ∧ Nat.Prime (6 * 5152 + p) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5153 : ∃ p : ℕ, p < 5153 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5153 - p) ∧ Nat.Prime (6 * 5153 + p) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5154 : ∃ p : ℕ, p < 5154 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5154 - p) ∧ Nat.Prime (6 * 5154 + p) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5155 : ∃ p : ℕ, p < 5155 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5155 - p) ∧ Nat.Prime (6 * 5155 + p) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5156 : ∃ p : ℕ, p < 5156 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5156 - p) ∧ Nat.Prime (6 * 5156 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5157 : ∃ p : ℕ, p < 5157 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5157 - p) ∧ Nat.Prime (6 * 5157 + p) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5158 : ∃ p : ℕ, p < 5158 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5158 - p) ∧ Nat.Prime (6 * 5158 + p) :=
  ⟨131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5159 : ∃ p : ℕ, p < 5159 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5159 - p) ∧ Nat.Prime (6 * 5159 + p) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5160 : ∃ p : ℕ, p < 5160 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5160 - p) ∧ Nat.Prime (6 * 5160 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5161 : ∃ p : ℕ, p < 5161 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5161 - p) ∧ Nat.Prime (6 * 5161 + p) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5162 : ∃ p : ℕ, p < 5162 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5162 - p) ∧ Nat.Prime (6 * 5162 + p) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5163 : ∃ p : ℕ, p < 5163 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5163 - p) ∧ Nat.Prime (6 * 5163 + p) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5164 : ∃ p : ℕ, p < 5164 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5164 - p) ∧ Nat.Prime (6 * 5164 + p) :=
  ⟨167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5165 : ∃ p : ℕ, p < 5165 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5165 - p) ∧ Nat.Prime (6 * 5165 + p) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5166 : ∃ p : ℕ, p < 5166 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5166 - p) ∧ Nat.Prime (6 * 5166 + p) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5167 : ∃ p : ℕ, p < 5167 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5167 - p) ∧ Nat.Prime (6 * 5167 + p) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5168 : ∃ p : ℕ, p < 5168 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5168 - p) ∧ Nat.Prime (6 * 5168 + p) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5169 : ∃ p : ℕ, p < 5169 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5169 - p) ∧ Nat.Prime (6 * 5169 + p) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5170 : ∃ p : ℕ, p < 5170 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5170 - p) ∧ Nat.Prime (6 * 5170 + p) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5171 : ∃ p : ℕ, p < 5171 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5171 - p) ∧ Nat.Prime (6 * 5171 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5172 : ∃ p : ℕ, p < 5172 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5172 - p) ∧ Nat.Prime (6 * 5172 + p) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5173 : ∃ p : ℕ, p < 5173 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5173 - p) ∧ Nat.Prime (6 * 5173 + p) :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5174 : ∃ p : ℕ, p < 5174 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5174 - p) ∧ Nat.Prime (6 * 5174 + p) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5175 : ∃ p : ℕ, p < 5175 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5175 - p) ∧ Nat.Prime (6 * 5175 + p) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5176 : ∃ p : ℕ, p < 5176 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5176 - p) ∧ Nat.Prime (6 * 5176 + p) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5177 : ∃ p : ℕ, p < 5177 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5177 - p) ∧ Nat.Prime (6 * 5177 + p) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5178 : ∃ p : ℕ, p < 5178 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5178 - p) ∧ Nat.Prime (6 * 5178 + p) :=
  ⟨199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5179 : ∃ p : ℕ, p < 5179 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5179 - p) ∧ Nat.Prime (6 * 5179 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5180 : ∃ p : ℕ, p < 5180 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5180 - p) ∧ Nat.Prime (6 * 5180 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5181 : ∃ p : ℕ, p < 5181 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5181 - p) ∧ Nat.Prime (6 * 5181 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5182 : ∃ p : ℕ, p < 5182 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5182 - p) ∧ Nat.Prime (6 * 5182 + p) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5183 : ∃ p : ℕ, p < 5183 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5183 - p) ∧ Nat.Prime (6 * 5183 + p) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5184 : ∃ p : ℕ, p < 5184 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5184 - p) ∧ Nat.Prime (6 * 5184 + p) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5185 : ∃ p : ℕ, p < 5185 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5185 - p) ∧ Nat.Prime (6 * 5185 + p) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5186 : ∃ p : ℕ, p < 5186 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5186 - p) ∧ Nat.Prime (6 * 5186 + p) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5187 : ∃ p : ℕ, p < 5187 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5187 - p) ∧ Nat.Prime (6 * 5187 + p) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5188 : ∃ p : ℕ, p < 5188 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5188 - p) ∧ Nat.Prime (6 * 5188 + p) :=
  ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5189 : ∃ p : ℕ, p < 5189 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5189 - p) ∧ Nat.Prime (6 * 5189 + p) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5190 : ∃ p : ℕ, p < 5190 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5190 - p) ∧ Nat.Prime (6 * 5190 + p) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5191 : ∃ p : ℕ, p < 5191 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5191 - p) ∧ Nat.Prime (6 * 5191 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5192 : ∃ p : ℕ, p < 5192 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5192 - p) ∧ Nat.Prime (6 * 5192 + p) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5193 : ∃ p : ℕ, p < 5193 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5193 - p) ∧ Nat.Prime (6 * 5193 + p) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5194 : ∃ p : ℕ, p < 5194 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5194 - p) ∧ Nat.Prime (6 * 5194 + p) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5195 : ∃ p : ℕ, p < 5195 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5195 - p) ∧ Nat.Prime (6 * 5195 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5196 : ∃ p : ℕ, p < 5196 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5196 - p) ∧ Nat.Prime (6 * 5196 + p) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5197 : ∃ p : ℕ, p < 5197 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5197 - p) ∧ Nat.Prime (6 * 5197 + p) :=
  ⟨211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5198 : ∃ p : ℕ, p < 5198 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5198 - p) ∧ Nat.Prime (6 * 5198 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5199 : ∃ p : ℕ, p < 5199 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5199 - p) ∧ Nat.Prime (6 * 5199 + p) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5200 : ∃ p : ℕ, p < 5200 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5200 - p) ∧ Nat.Prime (6 * 5200 + p) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5201 : ∃ p : ℕ, p < 5201 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5201 - p) ∧ Nat.Prime (6 * 5201 + p) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5202 : ∃ p : ℕ, p < 5202 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5202 - p) ∧ Nat.Prime (6 * 5202 + p) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5203 : ∃ p : ℕ, p < 5203 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5203 - p) ∧ Nat.Prime (6 * 5203 + p) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5204 : ∃ p : ℕ, p < 5204 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5204 - p) ∧ Nat.Prime (6 * 5204 + p) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5205 : ∃ p : ℕ, p < 5205 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5205 - p) ∧ Nat.Prime (6 * 5205 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5206 : ∃ p : ℕ, p < 5206 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5206 - p) ∧ Nat.Prime (6 * 5206 + p) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5207 : ∃ p : ℕ, p < 5207 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5207 - p) ∧ Nat.Prime (6 * 5207 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5208 : ∃ p : ℕ, p < 5208 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5208 - p) ∧ Nat.Prime (6 * 5208 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5209 : ∃ p : ℕ, p < 5209 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5209 - p) ∧ Nat.Prime (6 * 5209 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5210 : ∃ p : ℕ, p < 5210 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5210 - p) ∧ Nat.Prime (6 * 5210 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5211 : ∃ p : ℕ, p < 5211 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5211 - p) ∧ Nat.Prime (6 * 5211 + p) :=
  ⟨113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5212 : ∃ p : ℕ, p < 5212 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5212 - p) ∧ Nat.Prime (6 * 5212 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5213 : ∃ p : ℕ, p < 5213 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5213 - p) ∧ Nat.Prime (6 * 5213 + p) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5214 : ∃ p : ℕ, p < 5214 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5214 - p) ∧ Nat.Prime (6 * 5214 + p) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5215 : ∃ p : ℕ, p < 5215 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5215 - p) ∧ Nat.Prime (6 * 5215 + p) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5216 : ∃ p : ℕ, p < 5216 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5216 - p) ∧ Nat.Prime (6 * 5216 + p) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5217 : ∃ p : ℕ, p < 5217 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5217 - p) ∧ Nat.Prime (6 * 5217 + p) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5218 : ∃ p : ℕ, p < 5218 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5218 - p) ∧ Nat.Prime (6 * 5218 + p) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5219 : ∃ p : ℕ, p < 5219 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5219 - p) ∧ Nat.Prime (6 * 5219 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5220 : ∃ p : ℕ, p < 5220 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5220 - p) ∧ Nat.Prime (6 * 5220 + p) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5221 : ∃ p : ℕ, p < 5221 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5221 - p) ∧ Nat.Prime (6 * 5221 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5222 : ∃ p : ℕ, p < 5222 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5222 - p) ∧ Nat.Prime (6 * 5222 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5223 : ∃ p : ℕ, p < 5223 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5223 - p) ∧ Nat.Prime (6 * 5223 + p) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5224 : ∃ p : ℕ, p < 5224 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5224 - p) ∧ Nat.Prime (6 * 5224 + p) :=
  ⟨167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5225 : ∃ p : ℕ, p < 5225 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5225 - p) ∧ Nat.Prime (6 * 5225 + p) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5226 : ∃ p : ℕ, p < 5226 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5226 - p) ∧ Nat.Prime (6 * 5226 + p) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5227 : ∃ p : ℕ, p < 5227 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5227 - p) ∧ Nat.Prime (6 * 5227 + p) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5228 : ∃ p : ℕ, p < 5228 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5228 - p) ∧ Nat.Prime (6 * 5228 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5229 : ∃ p : ℕ, p < 5229 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5229 - p) ∧ Nat.Prime (6 * 5229 + p) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5230 : ∃ p : ℕ, p < 5230 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5230 - p) ∧ Nat.Prime (6 * 5230 + p) :=
  ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5231 : ∃ p : ℕ, p < 5231 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5231 - p) ∧ Nat.Prime (6 * 5231 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5232 : ∃ p : ℕ, p < 5232 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5232 - p) ∧ Nat.Prime (6 * 5232 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5233 : ∃ p : ℕ, p < 5233 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5233 - p) ∧ Nat.Prime (6 * 5233 + p) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5234 : ∃ p : ℕ, p < 5234 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5234 - p) ∧ Nat.Prime (6 * 5234 + p) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5235 : ∃ p : ℕ, p < 5235 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5235 - p) ∧ Nat.Prime (6 * 5235 + p) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5236 : ∃ p : ℕ, p < 5236 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5236 - p) ∧ Nat.Prime (6 * 5236 + p) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5237 : ∃ p : ℕ, p < 5237 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5237 - p) ∧ Nat.Prime (6 * 5237 + p) :=
  ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5238 : ∃ p : ℕ, p < 5238 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5238 - p) ∧ Nat.Prime (6 * 5238 + p) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5239 : ∃ p : ℕ, p < 5239 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5239 - p) ∧ Nat.Prime (6 * 5239 + p) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5240 : ∃ p : ℕ, p < 5240 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5240 - p) ∧ Nat.Prime (6 * 5240 + p) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5241 : ∃ p : ℕ, p < 5241 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5241 - p) ∧ Nat.Prime (6 * 5241 + p) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5242 : ∃ p : ℕ, p < 5242 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5242 - p) ∧ Nat.Prime (6 * 5242 + p) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5243 : ∃ p : ℕ, p < 5243 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5243 - p) ∧ Nat.Prime (6 * 5243 + p) :=
  ⟨191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5244 : ∃ p : ℕ, p < 5244 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5244 - p) ∧ Nat.Prime (6 * 5244 + p) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5245 : ∃ p : ℕ, p < 5245 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5245 - p) ∧ Nat.Prime (6 * 5245 + p) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5246 : ∃ p : ℕ, p < 5246 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5246 - p) ∧ Nat.Prime (6 * 5246 + p) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5247 : ∃ p : ℕ, p < 5247 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5247 - p) ∧ Nat.Prime (6 * 5247 + p) :=
  ⟨401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5248 : ∃ p : ℕ, p < 5248 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5248 - p) ∧ Nat.Prime (6 * 5248 + p) :=
  ⟨211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5249 : ∃ p : ℕ, p < 5249 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5249 - p) ∧ Nat.Prime (6 * 5249 + p) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5250 : ∃ p : ℕ, p < 5250 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5250 - p) ∧ Nat.Prime (6 * 5250 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5251 : ∃ p : ℕ, p < 5251 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5251 - p) ∧ Nat.Prime (6 * 5251 + p) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5252 : ∃ p : ℕ, p < 5252 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5252 - p) ∧ Nat.Prime (6 * 5252 + p) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5253 : ∃ p : ℕ, p < 5253 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5253 - p) ∧ Nat.Prime (6 * 5253 + p) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5254 : ∃ p : ℕ, p < 5254 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5254 - p) ∧ Nat.Prime (6 * 5254 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5255 : ∃ p : ℕ, p < 5255 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5255 - p) ∧ Nat.Prime (6 * 5255 + p) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5256 : ∃ p : ℕ, p < 5256 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5256 - p) ∧ Nat.Prime (6 * 5256 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5257 : ∃ p : ℕ, p < 5257 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5257 - p) ∧ Nat.Prime (6 * 5257 + p) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5258 : ∃ p : ℕ, p < 5258 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5258 - p) ∧ Nat.Prime (6 * 5258 + p) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5259 : ∃ p : ℕ, p < 5259 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5259 - p) ∧ Nat.Prime (6 * 5259 + p) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5260 : ∃ p : ℕ, p < 5260 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5260 - p) ∧ Nat.Prime (6 * 5260 + p) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5261 : ∃ p : ℕ, p < 5261 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5261 - p) ∧ Nat.Prime (6 * 5261 + p) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5262 : ∃ p : ℕ, p < 5262 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5262 - p) ∧ Nat.Prime (6 * 5262 + p) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5263 : ∃ p : ℕ, p < 5263 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5263 - p) ∧ Nat.Prime (6 * 5263 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5264 : ∃ p : ℕ, p < 5264 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5264 - p) ∧ Nat.Prime (6 * 5264 + p) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5265 : ∃ p : ℕ, p < 5265 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5265 - p) ∧ Nat.Prime (6 * 5265 + p) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5266 : ∃ p : ℕ, p < 5266 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5266 - p) ∧ Nat.Prime (6 * 5266 + p) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5267 : ∃ p : ℕ, p < 5267 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5267 - p) ∧ Nat.Prime (6 * 5267 + p) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5268 : ∃ p : ℕ, p < 5268 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5268 - p) ∧ Nat.Prime (6 * 5268 + p) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5269 : ∃ p : ℕ, p < 5269 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5269 - p) ∧ Nat.Prime (6 * 5269 + p) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5270 : ∃ p : ℕ, p < 5270 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5270 - p) ∧ Nat.Prime (6 * 5270 + p) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5271 : ∃ p : ℕ, p < 5271 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5271 - p) ∧ Nat.Prime (6 * 5271 + p) :=
  ⟨233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5272 : ∃ p : ℕ, p < 5272 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5272 - p) ∧ Nat.Prime (6 * 5272 + p) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5273 : ∃ p : ℕ, p < 5273 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5273 - p) ∧ Nat.Prime (6 * 5273 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5274 : ∃ p : ℕ, p < 5274 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5274 - p) ∧ Nat.Prime (6 * 5274 + p) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5275 : ∃ p : ℕ, p < 5275 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5275 - p) ∧ Nat.Prime (6 * 5275 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5276 : ∃ p : ℕ, p < 5276 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5276 - p) ∧ Nat.Prime (6 * 5276 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5277 : ∃ p : ℕ, p < 5277 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5277 - p) ∧ Nat.Prime (6 * 5277 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5278 : ∃ p : ℕ, p < 5278 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5278 - p) ∧ Nat.Prime (6 * 5278 + p) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5279 : ∃ p : ℕ, p < 5279 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5279 - p) ∧ Nat.Prime (6 * 5279 + p) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5280 : ∃ p : ℕ, p < 5280 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5280 - p) ∧ Nat.Prime (6 * 5280 + p) :=
  ⟨113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5281 : ∃ p : ℕ, p < 5281 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5281 - p) ∧ Nat.Prime (6 * 5281 + p) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5282 : ∃ p : ℕ, p < 5282 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5282 - p) ∧ Nat.Prime (6 * 5282 + p) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5283 : ∃ p : ℕ, p < 5283 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5283 - p) ∧ Nat.Prime (6 * 5283 + p) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5284 : ∃ p : ℕ, p < 5284 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5284 - p) ∧ Nat.Prime (6 * 5284 + p) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5285 : ∃ p : ℕ, p < 5285 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5285 - p) ∧ Nat.Prime (6 * 5285 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5286 : ∃ p : ℕ, p < 5286 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5286 - p) ∧ Nat.Prime (6 * 5286 + p) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5287 : ∃ p : ℕ, p < 5287 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5287 - p) ∧ Nat.Prime (6 * 5287 + p) :=
  ⟨241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5288 : ∃ p : ℕ, p < 5288 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5288 - p) ∧ Nat.Prime (6 * 5288 + p) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5289 : ∃ p : ℕ, p < 5289 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5289 - p) ∧ Nat.Prime (6 * 5289 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5290 : ∃ p : ℕ, p < 5290 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5290 - p) ∧ Nat.Prime (6 * 5290 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5291 : ∃ p : ℕ, p < 5291 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5291 - p) ∧ Nat.Prime (6 * 5291 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5292 : ∃ p : ℕ, p < 5292 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5292 - p) ∧ Nat.Prime (6 * 5292 + p) :=
  ⟨211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5293 : ∃ p : ℕ, p < 5293 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5293 - p) ∧ Nat.Prime (6 * 5293 + p) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5294 : ∃ p : ℕ, p < 5294 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5294 - p) ∧ Nat.Prime (6 * 5294 + p) :=
  ⟨487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5295 : ∃ p : ℕ, p < 5295 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5295 - p) ∧ Nat.Prime (6 * 5295 + p) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5296 : ∃ p : ℕ, p < 5296 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5296 - p) ∧ Nat.Prime (6 * 5296 + p) :=
  ⟨233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5297 : ∃ p : ℕ, p < 5297 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5297 - p) ∧ Nat.Prime (6 * 5297 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5298 : ∃ p : ℕ, p < 5298 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5298 - p) ∧ Nat.Prime (6 * 5298 + p) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5299 : ∃ p : ℕ, p < 5299 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5299 - p) ∧ Nat.Prime (6 * 5299 + p) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5300 : ∃ p : ℕ, p < 5300 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5300 - p) ∧ Nat.Prime (6 * 5300 + p) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_5151_5170 (n : ℕ) (hlo : 5151 ≤ n) (hhi : n ≤ 5170) :
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p) := by
  interval_cases n
  · exact exists_5151
  · exact exists_5152
  · exact exists_5153
  · exact exists_5154
  · exact exists_5155
  · exact exists_5156
  · exact exists_5157
  · exact exists_5158
  · exact exists_5159
  · exact exists_5160
  · exact exists_5161
  · exact exists_5162
  · exact exists_5163
  · exact exists_5164
  · exact exists_5165
  · exact exists_5166
  · exact exists_5167
  · exact exists_5168
  · exact exists_5169
  · exact exists_5170
private theorem exists_block_5171_5190 (n : ℕ) (hlo : 5171 ≤ n) (hhi : n ≤ 5190) :
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p) := by
  interval_cases n
  · exact exists_5171
  · exact exists_5172
  · exact exists_5173
  · exact exists_5174
  · exact exists_5175
  · exact exists_5176
  · exact exists_5177
  · exact exists_5178
  · exact exists_5179
  · exact exists_5180
  · exact exists_5181
  · exact exists_5182
  · exact exists_5183
  · exact exists_5184
  · exact exists_5185
  · exact exists_5186
  · exact exists_5187
  · exact exists_5188
  · exact exists_5189
  · exact exists_5190
private theorem exists_block_5191_5210 (n : ℕ) (hlo : 5191 ≤ n) (hhi : n ≤ 5210) :
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p) := by
  interval_cases n
  · exact exists_5191
  · exact exists_5192
  · exact exists_5193
  · exact exists_5194
  · exact exists_5195
  · exact exists_5196
  · exact exists_5197
  · exact exists_5198
  · exact exists_5199
  · exact exists_5200
  · exact exists_5201
  · exact exists_5202
  · exact exists_5203
  · exact exists_5204
  · exact exists_5205
  · exact exists_5206
  · exact exists_5207
  · exact exists_5208
  · exact exists_5209
  · exact exists_5210
private theorem exists_block_5211_5230 (n : ℕ) (hlo : 5211 ≤ n) (hhi : n ≤ 5230) :
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p) := by
  interval_cases n
  · exact exists_5211
  · exact exists_5212
  · exact exists_5213
  · exact exists_5214
  · exact exists_5215
  · exact exists_5216
  · exact exists_5217
  · exact exists_5218
  · exact exists_5219
  · exact exists_5220
  · exact exists_5221
  · exact exists_5222
  · exact exists_5223
  · exact exists_5224
  · exact exists_5225
  · exact exists_5226
  · exact exists_5227
  · exact exists_5228
  · exact exists_5229
  · exact exists_5230
private theorem exists_block_5231_5250 (n : ℕ) (hlo : 5231 ≤ n) (hhi : n ≤ 5250) :
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p) := by
  interval_cases n
  · exact exists_5231
  · exact exists_5232
  · exact exists_5233
  · exact exists_5234
  · exact exists_5235
  · exact exists_5236
  · exact exists_5237
  · exact exists_5238
  · exact exists_5239
  · exact exists_5240
  · exact exists_5241
  · exact exists_5242
  · exact exists_5243
  · exact exists_5244
  · exact exists_5245
  · exact exists_5246
  · exact exists_5247
  · exact exists_5248
  · exact exists_5249
  · exact exists_5250
private theorem exists_block_5251_5270 (n : ℕ) (hlo : 5251 ≤ n) (hhi : n ≤ 5270) :
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p) := by
  interval_cases n
  · exact exists_5251
  · exact exists_5252
  · exact exists_5253
  · exact exists_5254
  · exact exists_5255
  · exact exists_5256
  · exact exists_5257
  · exact exists_5258
  · exact exists_5259
  · exact exists_5260
  · exact exists_5261
  · exact exists_5262
  · exact exists_5263
  · exact exists_5264
  · exact exists_5265
  · exact exists_5266
  · exact exists_5267
  · exact exists_5268
  · exact exists_5269
  · exact exists_5270
private theorem exists_block_5271_5290 (n : ℕ) (hlo : 5271 ≤ n) (hhi : n ≤ 5290) :
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p) := by
  interval_cases n
  · exact exists_5271
  · exact exists_5272
  · exact exists_5273
  · exact exists_5274
  · exact exists_5275
  · exact exists_5276
  · exact exists_5277
  · exact exists_5278
  · exact exists_5279
  · exact exists_5280
  · exact exists_5281
  · exact exists_5282
  · exact exists_5283
  · exact exists_5284
  · exact exists_5285
  · exact exists_5286
  · exact exists_5287
  · exact exists_5288
  · exact exists_5289
  · exact exists_5290
private theorem exists_block_5291_5300 (n : ℕ) (hlo : 5291 ≤ n) (hhi : n ≤ 5300) :
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p) := by
  interval_cases n
  · exact exists_5291
  · exact exists_5292
  · exact exists_5293
  · exact exists_5294
  · exact exists_5295
  · exact exists_5296
  · exact exists_5297
  · exact exists_5298
  · exact exists_5299
  · exact exists_5300

private theorem exists_of_range (n : ℕ) (hn : 5150 < n) (hN : n ≤ 5300) :
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p) := by
  rcases Nat.lt_or_ge n 5171 with h5171 | h5171
  · exact exists_block_5151_5170 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h5171)
  rcases Nat.lt_or_ge n 5191 with h5191 | h5191
  · exact exists_block_5171_5190 n h5171 (Nat.lt_succ_iff.mp h5191)
  rcases Nat.lt_or_ge n 5211 with h5211 | h5211
  · exact exists_block_5191_5210 n h5191 (Nat.lt_succ_iff.mp h5211)
  rcases Nat.lt_or_ge n 5231 with h5231 | h5231
  · exact exists_block_5211_5230 n h5211 (Nat.lt_succ_iff.mp h5231)
  rcases Nat.lt_or_ge n 5251 with h5251 | h5251
  · exact exists_block_5231_5250 n h5231 (Nat.lt_succ_iff.mp h5251)
  rcases Nat.lt_or_ge n 5271 with h5271 | h5271
  · exact exists_block_5251_5270 n h5251 (Nat.lt_succ_iff.mp h5271)
  rcases Nat.lt_or_ge n 5291 with h5291 | h5291
  · exact exists_block_5271_5290 n h5271 (Nat.lt_succ_iff.mp h5291)
  exact exists_block_5291_5300 n h5291 hN

def H1 : Prop :=
  ∀ n : ℕ, 5150 < n → n ≤ 5300 → ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p)

def H2 : Prop :=
  ∀ n : ℕ, 5300 < n → 6 ≤ n → ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a219025_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hl h6
  rcases Nat.lt_or_ge 5300 n with h | h
  · exact h2 n h h6
  · exact h1 n hl h

end OMA.R_oeis_a219025_R1_H2_R1_H2_R1_H2_R1
