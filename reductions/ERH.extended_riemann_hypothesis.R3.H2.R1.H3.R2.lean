import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1
import Mathlib.NumberTheory.NumberField.CMField

/-!
# Reduce the remaining Dedekind zeta strip to Galois fields

Aramata–Brauer gives an entire quotient for a Galois extension. Multiplying
the given continuation of a number field by that quotient constructs the
continuation for its Galois closure, so nonvanishing descends. The first two
hypotheses distinguish the totally real and CM cases from the other Galois
fields.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2

open NumberField

/-- The required strip is zero-free for totally real or CM Galois fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    (IsTotallyReal K ∨ IsCMField K) →
    ∀ Z : ℂ → ℂ, ERH.IsDedekindZeta K Z →
      ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 31 / 32 → Z s ≠ 0

/-- The remaining zero-free assertion is restricted to Galois fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    ¬ (IsTotallyReal K ∨ IsCMField K) →
    ∀ Z : ℂ → ℂ, ERH.IsDedekindZeta K Z →
      ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 31 / 32 → Z s ≠ 0

/-- The Galois closure quotient extends to an entire function. This
    Aramata–Brauer input refers only to the convergent Dirichlet series. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ¬ IsGalois ℚ K →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (_ : IsGalois K L) (_ : IsGalois ℚ L) (F : ℂ → ℂ),
      Differentiable ℂ F ∧
        ∀ z : ℂ, 1 < z.re → dedekindZeta L z = dedekindZeta K z * F z

theorem main : H1 → H2 → H3 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1.H3 := by
  classical
  intro covered remaining closure K _ _ Z hZ s hlo hhi
  have galois {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
      (W : ℂ → ℂ) (hW : ERH.IsDedekindZeta L W) : W s ≠ 0 := by
    by_cases hc : IsTotallyReal L ∨ IsCMField L
    · exact covered L hc W hW s hlo hhi
    · exact remaining L hc W hW s hlo hhi
  by_cases hk : IsGalois ℚ K
  · let : IsGalois ℚ K := hk
    exact galois Z hZ
  · obtain ⟨L, fieldL, nfL, _, _, normalL, F, hF, hFactor⟩ := closure K hk
    let : Field L := fieldL
    let : NumberField L := nfL
    let : IsGalois ℚ L := normalL
    let W : ℂ → ℂ := fun z => Z z * F z
    have hW : ERH.IsDedekindZeta L W := by
      refine ⟨hZ.1.mul hF.differentiableOn, ?_⟩
      intro z hz
      change Z z * F z = dedekindZeta L z
      rw [hZ.2 z hz, hFactor z hz]
    intro hzero
    exact galois W hW (by simp [W, hzero])

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2
