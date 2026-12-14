import OMAStatements.S_oeis_a197918
import Mathlib

-- A shorter proof, written independently of the proof that was merged first.

namespace A197918Proof

lemma xor_split (p c : ℕ) (hc : c < 32) :
    p ^^^ c = 32 * (p / 32) + ((p % 32) ^^^ c) := by
  have h1 : (p ^^^ c) % 2 ^ 5 = p % 2 ^ 5 ^^^ c % 2 ^ 5 := Nat.xor_mod_two_pow
  have h2 : (p ^^^ c) / 2 ^ 5 = p / 2 ^ 5 ^^^ c / 2 ^ 5 := Nat.xor_div_two_pow
  have e5 : (2 : ℕ) ^ 5 = 32 := by norm_num
  rw [e5] at h1 h2
  have hc1 : c % 32 = c := Nat.mod_eq_of_lt hc
  have hc2 : c / 32 = 0 := Nat.div_eq_of_lt hc
  rw [hc1] at h1
  rw [hc2, Nat.xor_zero] at h2
  have h3 := Nat.div_add_mod (p ^^^ c) 32
  rw [h1, h2] at h3
  exact h3.symm

lemma low_five : ∀ r : ℕ, r < 32 → r % 4 = 1 → (r / 4) % 2 = 1 → r ^^^ 5 = r - 5 := by
  decide

lemma low_seventeen : ∀ r : ℕ, r < 32 → r % 4 = 1 → 16 ≤ r → r ^^^ 17 = r - 17 := by
  decide

lemma low_clear : ∀ r : ℕ, r < 32 → r % 4 = 1 → (r / 4) % 2 = 0 → r < 16 → r ^^^ 22 = r + 22 := by
  decide

end A197918Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a197918.main := by
  intro p hp h2 h5 h17
  obtain ⟨hprime, hmod, hq⟩ := hp
  have hm : p % 4 = 1 := by
    rcases hmod with h | h
    · exact absurd h h2
    · exact h
  have hr : p % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have hr4 : (p % 32) % 4 = 1 := by omega
  have hdm := Nat.div_add_mod p 32
  by_cases hb2 : ((p % 32) / 4) % 2 = 1
  · exfalso
    have hx := A197918Proof.xor_split p 5 (by norm_num)
    rw [A197918Proof.low_five (p % 32) hr hr4 hb2] at hx
    have hlt : 5 < p := by omega
    exact hq 5 (by norm_num) hlt (by omega)
  · by_cases hb4 : 16 ≤ p % 32
    · exfalso
      have hx := A197918Proof.xor_split p 17 (by norm_num)
      rw [A197918Proof.low_seventeen (p % 32) hr hr4 hb4] at hx
      have hlt : 17 < p := by omega
      exact hq 17 (by norm_num) hlt (by omega)
    · have hx := A197918Proof.xor_split p 22 (by norm_num)
      rw [A197918Proof.low_clear (p % 32) hr hr4 (by omega) (by omega)] at hx
      omega
