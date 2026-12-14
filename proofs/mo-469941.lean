import OMAStatements.S_mo_469941
import Mathlib

/-- The primes below 200 that are `1 (mod 3)`. -/
theorem OMA.pr (p : ℕ) (hp : p.Prime) (h200 : p < 200) (h3 : p % 3 = 1) :
    p ∈ [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199] := by
  interval_cases p <;> (try decide) <;> (try norm_num at h3) <;> (try norm_num at hp)

set_option maxRecDepth 100000 in
theorem OMA.tb :
    ∀ p ∈ [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199],
      ∀ L < 29, ∀ M < 6, L ^ 2 + 27 * M ^ 2 = 4 * p →
        ((∃ x < p, x ^ 3 % p = 3 % p) ↔ M % 3 = 0) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_469941.main := by
  intro p hp h200 h3 L M hLM
  rw [Nat.dvd_iff_mod_eq_zero, ← OMA.tb p (OMA.pr p hp h200 h3) L (by nlinarith) M (by nlinarith) hLM]
  exact ⟨fun ⟨x, hx⟩ => ⟨x % p, Nat.mod_lt _ hp.pos, Nat.pow_mod x 3 p ▸ hx⟩, fun ⟨x, _, hx⟩ => ⟨x, hx⟩⟩
