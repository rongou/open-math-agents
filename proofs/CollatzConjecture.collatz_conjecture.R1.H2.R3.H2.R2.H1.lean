import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R3.H2.R2.H1
-- Credit: @shingokmg
-- Method: for every 1 ≤ K < 10500 the kernel certifies an L₀ with 2^(L₀-1) ≤ 3^K and
-- 3000·3^K ≤ 2999·2^L₀ (a walker over K); any L with 3^K < 2^L has L ≥ L₀, and then
-- L log 2 - K log 3 = log (2^L / 3^K) ≥ log (3000/2999) ≥ 1/3000.

open CollatzConjecture

namespace OMA.P_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2_H1

def ok (K L : ℕ) : Bool := decide (2 ^ (L - 1) ≤ 3 ^ K) && decide (3000 * 3 ^ K ≤ 2999 * 2 ^ L)

def nextL (K L : ℕ) : ℕ := if 3 ^ (K + 1) < 2 ^ (L + 1) then L + 1 else L + 2

def go : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | K, L, f + 1 => ok K L && go (K + 1) (nextL K L) f

lemma go_sound : ∀ f K L, go K L f = true → ∀ K', K ≤ K' → K' < K + f → ∃ L0, ok K' L0 = true
  | 0, K, L, _, K', h1, h2 => by omega
  | f + 1, K, L, h, K', h1, h2 => by
    simp only [go, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact ⟨L, h.1⟩
    · exact go_sound f (K + 1) _ h.2 K' (by omega) (by omega)

set_option maxRecDepth 100000 in
lemma c0 : go 1 2 2100 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c1 : go 2101 3331 2100 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c2 : go 4201 6659 2100 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c3 : go 6301 9987 2100 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c4 : go 8401 13316 2099 = true := by decide +kernel

lemma cover (K : ℕ) (h1 : 1 ≤ K) (h2 : K < 10500) : ∃ L0, ok K L0 = true := by
  rcases (show (1 ≤ K ∧ K < 2101) ∨ (2101 ≤ K ∧ K < 4201) ∨ (4201 ≤ K ∧ K < 6301) ∨ (6301 ≤ K ∧ K < 8401) ∨ (8401 ≤ K ∧ K < 10500) by omega) with h | h | h | h | h
  · exact go_sound _ _ _ c0 K (by omega) (by omega)
  · exact go_sound _ _ _ c1 K (by omega) (by omega)
  · exact go_sound _ _ _ c2 K (by omega) (by omega)
  · exact go_sound _ _ _ c3 K (by omega) (by omega)
  · exact go_sound _ _ _ c4 K (by omega) (by omega)

end OMA.P_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2_H1

open OMA.P_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2_H1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2.H1 := by
  intro K L h1 h2 h3
  obtain ⟨L0, h⟩ := cover K h1 h2
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ha, hb⟩ := h
  have hlt : 2 ^ (L0 - 1) < 2 ^ L := lt_of_le_of_lt ha h3
  have hk : L0 - 1 < L := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt
  have hle : 2 ^ L0 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have key : 3000 * 3 ^ K ≤ 2999 * 2 ^ L := hb.trans (Nat.mul_le_mul_left _ hle)
  have keyR : (3000 : ℝ) * 3 ^ K ≤ 2999 * 2 ^ L := by exact_mod_cast key
  have h3K : (0 : ℝ) < 3 ^ K := by positivity
  have h2L : (0 : ℝ) < 2 ^ L := by positivity
  have hratio : (3000 / 2999 : ℝ) ≤ 2 ^ L / 3 ^ K := by
    rw [div_le_div_iff₀ (by norm_num) h3K]; linarith
  have hlog : Real.log (3000 / 2999) ≤ Real.log (2 ^ L / 3 ^ K) :=
    Real.log_le_log (by norm_num) hratio
  have hl1 : (1 : ℝ) / 3000 ≤ Real.log (3000 / 2999) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3000 / 2999 by norm_num)
    norm_num at this ⊢; linarith
  rw [Real.log_div h2L.ne' h3K.ne', Real.log_pow, Real.log_pow] at hlog
  linarith
