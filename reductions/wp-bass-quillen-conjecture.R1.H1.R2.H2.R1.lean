import OMAReductions.R_wp_bass_quillen_conjecture_R1_H1_R2
import Mathlib

/-!
# Regime decomposition of positive-variable high-rank local Bass-Quillen

Over a regular local domain `R`, the maximal-ideal generator bound
`(IsLocalRing.maximalIdeal R).spanFinrank = ringKrullDim R` partitions `R` into two
mutually exclusive regimes:
* `IsField R` and `ringKrullDim R = 0`, which splits further into the univariate PID
  case `n = 1` (`H1`) and the multivariate Quillen-Suslin theorem `2 ≤ n` (`H2`,
  Serre's problem over a field, proved independently by Quillen and Suslin in 1976);
* `¬ IsField R` and `1 ≤ ringKrullDim R`, the positive-dimensional local Bass-Quillen
  conjecture for modules of generic rank at least two (`H3`, Lindel 1981 in the
  geometric equicharacteristic case and Popescu 1986-1989 via general Neron
  desingularization in the general case).
-/

namespace OMA.R_wp_bass_quillen_conjecture_R1_H1_R2_H2_R1

private lemma isField_or_one_le_ringKrullDim (R : Type) [CommRing R] [IsRegularLocalRing R]
    [IsDomain R] :
    (IsField R ∧ ringKrullDim R = 0) ∨ (¬ IsField R ∧ 1 ≤ ringKrullDim R) := by
  by_cases hF : IsField R
  · exact Or.inl ⟨hF, ringKrullDim_eq_zero_of_isField hF⟩
  · refine Or.inr ⟨hF, ?_⟩
    have hk : ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
      IsRegularLocalRing.spanFinrank_maximalIdeal
    rw [← hk]
    rcases Nat.eq_zero_or_pos (IsLocalRing.maximalIdeal R).spanFinrank with h0 | hpos
    · exfalso
      have hdim0 : ringKrullDim R ≤ (0 : ℕ) := by
        rw [← hk, h0]
      have _ : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr hdim0
      have _ : (⊥ : Ideal R).IsPrime := Ideal.isPrime_bot
      have hbot_max : (⊥ : Ideal R).IsMaximal := Ideal.isMaximal_of_isPrime ⊥
      have hmax_eq : (⊥ : Ideal R) = IsLocalRing.maximalIdeal R :=
        IsLocalRing.eq_maximalIdeal hbot_max
      exact hF (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hmax_eq.symm)
    · exact Nat.cast_le.mpr hpos

/-- Univariate zero-dimensional case (`IsField R`, `n = 1`, `ringKrullDim R = 0`). -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] [IsDomain R],
    IsField R → ringKrullDim R = 0 →
    ∀ (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin 1) R) P]
      [Module.Finite (MvPolynomial (Fin 1) R) P]
      [Module.Projective (MvPolynomial (Fin 1) R) P],
      2 ≤ Module.rankAtStalk P ⟨(⊥ : Ideal (MvPolynomial (Fin 1) R)), inferInstance⟩ →
      Module.Free (MvPolynomial (Fin 1) R) P

/-- Multivariate zero-dimensional case: the Quillen-Suslin theorem (1976) for Serre's
problem over a field in `2 ≤ n` variables. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] [IsDomain R],
    IsField R → ringKrullDim R = 0 →
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin n) R) P]
      [Module.Finite (MvPolynomial (Fin n) R) P]
      [Module.Projective (MvPolynomial (Fin n) R) P],
      2 ≤ Module.rankAtStalk P ⟨(⊥ : Ideal (MvPolynomial (Fin n) R)), inferInstance⟩ →
      Module.Free (MvPolynomial (Fin n) R) P

/-- Positive-dimensional local Bass-Quillen conjecture (`¬ IsField R`,
`1 ≤ ringKrullDim R`, `0 < n`) for modules of generic rank at least two. -/
def H3 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] [IsDomain R],
    ¬ IsField R → 1 ≤ ringKrullDim R →
    ∀ (n : ℕ) (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin n) R) P]
      [Module.Finite (MvPolynomial (Fin n) R) P]
      [Module.Projective (MvPolynomial (Fin n) R) P], 0 < n →
      2 ≤ Module.rankAtStalk P ⟨(⊥ : Ideal (MvPolynomial (Fin n) R)), inferInstance⟩ →
      Module.Free (MvPolynomial (Fin n) R) P

theorem main : H1 → H2 → H3 → OMA.R_wp_bass_quillen_conjecture_R1_H1_R2.H2 := by
  intro h1 h2 h3 R _ _ _ n P _ _ _ _ hn hrank
  rcases isField_or_one_le_ringKrullDim R with ⟨hF, hdim0⟩ | ⟨hnF, hdim1⟩
  · obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
    · exact h1 R hF hdim0 P hrank
    · exact h2 R hF hdim0 n hn2 P hrank
  · exact h3 R hnF hdim1 n P hn hrank

end OMA.R_wp_bass_quillen_conjecture_R1_H1_R2_H2_R1
