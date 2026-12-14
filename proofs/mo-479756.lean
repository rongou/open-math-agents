import OMAStatements.S_mo_479756
import Mathlib
open OMA.S_mo_479756
theorem OMA.solution : type_of% @OMA.S_mo_479756.main := by
  intro d q e f χ _ a g
  have : NeZero d := ⟨e.ne'⟩
  have k N : passes (fun p i => a p i * χ (p : ZMod q)) N ↔ 0 < N ∧ ∀ p : ℕ, p.Prime → p ∣ q → p ∣ N := and_congr_right fun _ => forall₂_congr fun p h => by
    simp [g p h, MulChar.apply_ne_zero_iff, ZMod.isUnit_prime_iff_not_dvd h, not_imp_not]
  exact ⟨k, (k _).2 ⟨pow_pos f d, fun p _ h => h.trans (dvd_pow_self q e.ne')⟩, (k _).2 ⟨by positivity, fun p _ h => (h.trans (dvd_pow_self q e.ne')).trans (dvd_mul_left _ _)⟩, by have := pow_pos f d; omega⟩
