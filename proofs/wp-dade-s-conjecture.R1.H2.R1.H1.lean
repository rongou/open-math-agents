import OMAReductions.R_wp_dade_s_conjecture_R1_H2_R1
import Mathlib

/-!
Complete proof of super-Sylow defect vanishing across all non-solvable finite groups:
whenever padicValNat p (Nat.card G) < d, Lagrange's theorem implies that every subgroup
H of G satisfies padicValNat p (Nat.card H) <= padicValNat p (Nat.card G) < d. Consequently,
every irreducible character phi of H has defect p phi <= padicValNat p (Nat.card H) < d,
so localCount p d P chi H = 0 for every subgroup H of G, and every summand of Dade's
alternating sum vanishes identically.
-/

open OMA.S_wp_dade_s_conjecture

private lemma alternatingCount_eq_zero_of_sylow_exp_lt {G : Type} [Group G] [Finite G]
    {p d : ℕ} (hp : p.Prime) (P : Ideal AlgebraicIntegers) (χ : IrreducibleCharacter G)
    (hlt : padicValNat p (Nat.card G) < d) :
    alternatingCount p d P χ = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hloc : ∀ H : Subgroup G, localCount p d P χ H = 0 := by
    intro H
    have hdvdG : p ^ padicValNat p (Nat.card H) ∣ Nat.card G :=
      dvd_trans pow_padicValNat_dvd (Subgroup.card_subgroup_dvd_card H)
    have hle : padicValNat p (Nat.card H) ≤ padicValNat p (Nat.card G) :=
      (padicValNat_dvd_iff_le (Nat.card_pos (α := G)).ne').mp hdvdG
    have hemp : IsEmpty {φ : IrreducibleCharacter H // defect p φ = d ∧ InducesToBlock P H φ χ} := by
      refine ⟨fun ⟨φ, hdef, _⟩ => ?_⟩
      have hlt_φ : defect p φ < d :=
        lt_of_le_of_lt ((Nat.sub_le _ _).trans hle) hlt
      exact (ne_of_lt hlt_φ) hdef
    unfold localCount
    exact @Nat.card_of_isEmpty _ hemp
  unfold alternatingCount
  apply finsum_eq_zero_of_forall_eq_zero
  intro C
  by_cases hc : IsPChain p C
  · simp [hc, hloc]
  · simp [hc]

theorem OMA.solution : OMA.R_wp_dade_s_conjecture_R1_H2_R1.H1 := by
  intro G _ _ _ p hp _ _ P _ _ χ _ d hlt
  exact alternatingCount_eq_zero_of_sylow_exp_lt hp P χ hlt
