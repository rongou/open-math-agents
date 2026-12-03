import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1

-- Credit: @Oceanswave

/-!
# Schwarz Reflection & Upper-Half-Plane Zero-Freeness Reduction for CM/Totally-Real ERH

`ERH.extended_riemann_hypothesis.R2.H3.R1.H4.R1.H1` asks that for every number field `K`
carrying a global complex conjugation, there exists an entire function `F : ℂ → ℂ` agreeing
with `(s - 1) * dedekindZeta K s` on `1 < s.re` and non-vanishing on the entire half-plane
`1 / 2 < s.re`.

Because `dedekindZeta K` has real (nonnegative integer) Dirichlet coefficients, it satisfies
`star (dedekindZeta K (star s)) = dedekindZeta K s`. By the Schwarz reflection principle and
the identity theorem for entire functions, any entire continuation `F` of `(s - 1) * ζ_K(s)`
automatically satisfies `star (F (star s)) = F s` on all of `ℂ`, so zero-freeness in the
closed upper right quadrant `1 / 2 < s.re ∧ 0 ≤ s.im` suffices for all of `1 / 2 < s.re`:
* `H1`: **Schwarz Reflection Symmetry for Entire Dedekind Zeta Continuations**: for every
  number field `K : Type` and entire `F : ℂ → ℂ` agreeing with `(s - 1) * dedekindZeta K s`
  on `1 < s.re`, we have `∀ s : ℂ, star (F (star s)) = F s`.
* `H2`: **Upper-Half-Plane Zero-Freeness for CM/Totally-Real Fields**: existence of an entire
  continuation `F` of `(s - 1) * dedekindZeta K s` with `F s ≠ 0` whenever `1 / 2 < s.re` and
  `0 ≤ s.im`.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H1_R1

/-- Schwarz reflection symmetry for entire continuations of `(s - 1) * ζ_K(s)`: any entire
`F : ℂ → ℂ` matching `(s - 1) * dedekindZeta K s` on `1 < s.re` satisfies
`star (F (star s)) = F s` everywhere on `ℂ`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (F : ℂ → ℂ),
    Differentiable ℂ F →
    (∀ s : ℂ, 1 < s.re → F s = (s - 1) * NumberField.dedekindZeta K s) →
    ∀ s : ℂ, star (F (star s)) = F s

/-- Upper-half-plane ERH for number fields with a global complex conjugation: existence of an
entire continuation `F` of `(s - 1) * dedekindZeta K s` that never vanishes on
`{s : ℂ | 1 / 2 < s.re ∧ 0 ≤ s.im}`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x)) →
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 1 < s.re → F s = (s - 1) * NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 1 / 2 < s.re → 0 ≤ s.im → F s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1.H1 := by
  intro h1 h2 K _ _ hconj
  obtain ⟨F, hF, hseries, hupper⟩ := h2 K hconj
  refine ⟨F, hF, hseries, fun s hs => ?_⟩
  rcases le_total 0 s.im with him | him
  · exact hupper s hs him
  · have hre : 1 / 2 < (star s).re := by
      rw [Complex.star_def, Complex.conj_re]
      exact hs
    have him' : 0 ≤ (star s).im := by
      rw [Complex.star_def, Complex.conj_im]
      linarith
    have hne : F (star s) ≠ 0 := hupper (star s) hre him'
    intro h0
    apply hne
    have hsym := h1 K F hF hseries s
    rw [h0] at hsym
    have hst := congrArg star hsym
    rw [star_star, star_zero] at hst
    exact hst

end OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H1_R1
