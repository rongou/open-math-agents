import OMAStatements.S_arxiv_2407_10190
import Mathlib

/-!
Write `W = ω ^ β`. Three facts are used.
(F1) `x + W * q = W * (x / W + q)` for `q > 0`: the remainder of `x` modulo `W` is absorbed.
(F2) If `r < W` and `x + r` is a multiple of `W` then `r = 0`: reduce modulo `W`, using that `W`
is additively principal.
(F3) Every nonzero ordinal is of the form `γ + ω ^ ε` (well-founded induction: either it is
additively principal, hence a power of `ω`, or it splits as a sum of two smaller ordinals).
Lemma 3.3 follows from (F3) and (F1), Corollary 3.4 from (F1) and (F2).
-/

open Ordinal in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_10190.main := by
  have hW : ∀ β : Ordinal, ω ^ β ≠ 0 := fun β => (Ordinal.opow_pos β Ordinal.omega0_pos).ne'
  have F1 : ∀ (β x q : Ordinal), 0 < q → x + ω ^ β * q = ω ^ β * (x / ω ^ β + q) := by
    intro β x q hq
    have h1 : x % ω ^ β + ω ^ β * q = ω ^ β * q :=
      Ordinal.add_of_omega0_opow_le (Ordinal.mod_lt x (hW β)) (Ordinal.le_mul_left _ hq)
    calc x + ω ^ β * q = (ω ^ β * (x / ω ^ β) + x % ω ^ β) + ω ^ β * q := by
          rw [Ordinal.div_add_mod]
      _ = ω ^ β * (x / ω ^ β) + (x % ω ^ β + ω ^ β * q) := add_assoc _ _ _
      _ = ω ^ β * (x / ω ^ β + q) := by rw [h1, mul_add]
  have F2 : ∀ (β x r c : Ordinal), r < ω ^ β → x + r = ω ^ β * c → r = 0 := by
    intro β x r c hr h
    have hlt : x % ω ^ β + r < ω ^ β :=
      Ordinal.isPrincipal_add_omega0_opow β (Ordinal.mod_lt x (hW β)) hr
    have e : x + r = ω ^ β * (x / ω ^ β) + (x % ω ^ β + r) := by
      rw [← add_assoc, Ordinal.div_add_mod]
    have m : (x + r) % ω ^ β = x % ω ^ β + r := by
      rw [e, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hlt]
    rw [h, Ordinal.mul_mod] at m
    have h1 : r ≤ x % ω ^ β + r := le_add_self
    rw [← m] at h1
    exact nonpos_iff_eq_zero.mp h1
  have F3 : ∀ ρ : Ordinal, ρ ≠ 0 → ∃ γ' ε : Ordinal, ρ = γ' + ω ^ ε := by
    intro ρ
    induction ρ using WellFoundedLT.induction with
    | _ ρ ih =>
      intro hρ
      by_cases hp : Ordinal.IsPrincipal (· + ·) ρ
      · rcases Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.1 hp with h0 | ⟨ε, hε⟩
        · exact absurd h0 hρ
        · exact ⟨0, ε, by rw [zero_add]; exact hε.symm⟩
      · obtain ⟨b, hb, c, hc, hbc⟩ := Ordinal.exists_lt_add_of_not_isPrincipal_add hp
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [add_zero] at hbc
          exact hb.ne hbc
        obtain ⟨γ', ε, h⟩ := ih c hc hc0
        exact ⟨b + γ', ε, by rw [add_assoc, ← h, hbc]⟩
  refine ⟨fun α β => ⟨?_, ?_⟩, fun α₁ α₂ β h2 => ⟨?_, ?_⟩⟩
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨γ', ε, h⟩ := F3 γ hγ.ne'
    exact ⟨ω ^ β * γ', β + ε, by rw [h, mul_add, Ordinal.opow_add], le_self_add⟩
  · rintro ⟨γ, δ, rfl, hβδ⟩
    refine ⟨γ / ω ^ β + ω ^ (δ - β),
      lt_of_lt_of_le (Ordinal.opow_pos _ Ordinal.omega0_pos) le_add_self, ?_⟩
    rw [← F1 β γ _ (Ordinal.opow_pos _ Ordinal.omega0_pos), ← Ordinal.opow_add,
      Ordinal.add_sub_cancel_of_le hβδ]
  · rintro ⟨c, -, hc⟩
    have hr : α₂ % ω ^ β = 0 := by
      refine F2 β (α₁ + ω ^ β * (α₂ / ω ^ β)) _ c (Ordinal.mod_lt _ (hW β)) ?_
      rw [add_assoc, Ordinal.div_add_mod]
      exact hc
    have h3 : α₂ = ω ^ β * (α₂ / ω ^ β) := by
      have h4 := Ordinal.div_add_mod α₂ (ω ^ β)
      rw [hr, add_zero] at h4
      exact h4.symm
    refine ⟨α₂ / ω ^ β, ?_, h3⟩
    rw [pos_iff_ne_zero]
    intro h0
    rw [h0, mul_zero] at h3
    exact h2.ne' h3
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨α₁ / ω ^ β + γ, lt_of_lt_of_le hγ le_add_self, F1 β α₁ γ hγ⟩
