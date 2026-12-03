import OMAReductions.R_oeis_a136958_R1_H1_R1

-- Step oeis-a136958.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a136958.R1.H1.R1
-- Credit: @journeyseeker29-dotcom
-- H1 := ∀ k : ℕ, OMA.S_oeis_a136958.IsTerm k → k % 100 = 88 → k % 10000 = 88
--
-- Proof. Write k ≡ 100 c + 88 (mod 10^4) with c = ⌊k/100⌋ mod 100. The hundreds and thousands
-- digits of k are the digits of c, so they lie in {0,4,7,8}. The last four digits of k^2 are those
-- of (100 c + 88)^2, so they lie in {0,4,7,8} too. Among the 100 values of c only c = 0 passes
-- both tests (checked by `decide`), hence k ≡ 88 (mod 10^4).

namespace OMA.JsA136958

open OMA.S_oeis_a136958

/-- Every decimal position of a number whose digits lie in {0,4,7,8} holds 0, 4, 7 or 8
(positions past the last digit hold 0). -/
theorem digit_ok {n : ℕ} (h : UsesDigits0478 n) (i : ℕ) :
    n / 10 ^ i % 10 = 0 ∨ n / 10 ^ i % 10 = 4 ∨ n / 10 ^ i % 10 = 7 ∨ n / 10 ^ i % 10 = 8 := by
  rw [← Nat.getD_digits n i (by norm_num : 2 ≤ 10)]
  rcases lt_or_ge i (Nat.digits 10 n).length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]
    exact Or.inl rfl

/-- The digit test used below: `d` is one of 0, 4, 7, 8. -/
def Ok (d : ℕ) : Prop := d = 0 ∨ d = 4 ∨ d = 7 ∨ d = 8

/-- The finite residue check: only `c = 0` survives. -/
theorem finite_check (c : ℕ) (hc : c < 100) (h1 : Ok (c % 10)) (h2 : Ok (c / 10 % 10))
    (a0 : Ok ((100 * c + 88) ^ 2 % 10000 % 10))
    (a1 : Ok ((100 * c + 88) ^ 2 % 10000 / 10 % 10))
    (a2 : Ok ((100 * c + 88) ^ 2 % 10000 / 100 % 10))
    (a3 : Ok ((100 * c + 88) ^ 2 % 10000 / 1000 % 10)) : c = 0 := by
  unfold Ok at *
  revert h1 h2 a0 a1 a2 a3
  interval_cases c <;> norm_num

end OMA.JsA136958

open OMA.JsA136958 in
theorem OMA.solution : OMA.R_oeis_a136958_R1_H1_R1.H1 := by
  intro k hk h88
  obtain ⟨hk1, hk2⟩ := hk
  have hr : k % 10000 = 100 * (k / 100 % 100) + 88 := by omega
  have hsq : (100 * (k / 100 % 100) + 88) ^ 2 % 10000 = k ^ 2 % 10000 := by
    rw [Nat.pow_mod k, hr]
  -- digits of k at positions 2 and 3 are the digits of c = k / 100 % 100
  have h2 : Ok (k / 100 % 100 % 10) := by
    have e : k / 100 % 100 % 10 = k / 10 ^ 2 % 10 := by norm_num <;> omega
    rw [e]; exact digit_ok hk1 2
  have h3 : Ok (k / 100 % 100 / 10 % 10) := by
    have e : k / 100 % 100 / 10 % 10 = k / 10 ^ 3 % 10 := by norm_num <;> omega
    rw [e]; exact digit_ok hk1 3
  -- the last four digits of k ^ 2 are those of (100 c + 88) ^ 2
  have a0 : Ok ((100 * (k / 100 % 100) + 88) ^ 2 % 10000 % 10) := by
    have e : k ^ 2 % 10000 % 10 = k ^ 2 / 10 ^ 0 % 10 := by norm_num <;> omega
    rw [hsq, e]; exact digit_ok hk2 0
  have a1 : Ok ((100 * (k / 100 % 100) + 88) ^ 2 % 10000 / 10 % 10) := by
    have e : k ^ 2 % 10000 / 10 % 10 = k ^ 2 / 10 ^ 1 % 10 := by norm_num <;> omega
    rw [hsq, e]; exact digit_ok hk2 1
  have a2 : Ok ((100 * (k / 100 % 100) + 88) ^ 2 % 10000 / 100 % 10) := by
    have e : k ^ 2 % 10000 / 100 % 10 = k ^ 2 / 10 ^ 2 % 10 := by norm_num <;> omega
    rw [hsq, e]; exact digit_ok hk2 2
  have a3 : Ok ((100 * (k / 100 % 100) + 88) ^ 2 % 10000 / 1000 % 10) := by
    have e : k ^ 2 % 10000 / 1000 % 10 = k ^ 2 / 10 ^ 3 % 10 := by norm_num <;> omega
    rw [hsq, e]; exact digit_ok hk2 3
  have hc := finite_check (k / 100 % 100) (by omega) h2 h3 a0 a1 a2 a3
  omega
