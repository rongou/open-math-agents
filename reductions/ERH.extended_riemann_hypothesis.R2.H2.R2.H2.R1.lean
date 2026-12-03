import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2

-- Credit: @Oceanswave

/-!
# Extended Riemann Hypothesis Right Half-Strip: Conjugate Symmetry, `q = 2` Elimination, and `ζ` Split

`ERH.extended_riemann_hypothesis.R2.H2.R2.H2` asks that no primitive Dirichlet L-function
`χ.LFunction` (for `q : ℕ`, `[NeZero q]`, `χ : DirichletCharacter ℂ q`, `χ.IsPrimitive`) has a
zero in the open right half-strip `1 / 2 < s.re < 1`.

This reduction performs three genuine structural simplifications:
1. Discharges modulus `q = 2` completely: `(ZMod 2)ˣ` is trivial, so every character mod `2` is
   trivial with conductor `1 ≠ 2`, hence no primitive character mod `2` exists.
2. Separates `q = 1` as `riemannZeta` directly via `DirichletCharacter.LFunction_modOne_eq`.
3. Halves the imaginary axis to the upper half-strip `0 ≤ s.im` by proving conjugate-character
   analytic continuation symmetry: for any primitive `χ` mod `q`, `χ⁻¹` is primitive and
   `χ⁻¹.LFunction s = starRingEnd ℂ (χ.LFunction (starRingEnd ℂ s))` for all `s ≠ 1`.

* `H1`: Bridge proving nonexistence of primitive characters mod `2`, primitivity of `χ⁻¹`, and
  the conjugate symmetry identity `χ⁻¹.LFunction s = starRingEnd ℂ (χ.LFunction (starRingEnd ℂ s))`
  for all `s ≠ 1`.
* `H2`: Nonvanishing in the upper right half-strip `{s : ℂ | 1 / 2 < s.re ∧ s.re < 1 ∧ 0 ≤ s.im}`
  for `riemannZeta` and for all primitive Dirichlet characters of modulus `q ≥ 3`.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1

/-- Bridge: no primitive Dirichlet character exists mod `2`, and for every primitive character `χ`
mod `q`, `χ⁻¹` is primitive and satisfies conjugate L-function symmetry away from `s = 1`. -/
def H1 : Prop :=
  (∀ χ : DirichletCharacter ℂ 2, ¬ χ.IsPrimitive) ∧
  (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    χ⁻¹.IsPrimitive ∧ ∀ s : ℂ, s ≠ 1 →
      χ⁻¹.LFunction s = starRingEnd ℂ (χ.LFunction (starRingEnd ℂ s)))

/-- Upper right half-strip nonvanishing (`1 / 2 < s.re < 1`, `0 ≤ s.im`) for `riemannZeta` and
for all primitive Dirichlet L-functions of modulus `q ≥ 3`. -/
def H2 : Prop :=
  (∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → riemannZeta s ≠ 0) ∧
  (∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → χ.LFunction s ≠ 0)

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2.H2 := by
  intro h1 h2 q _ χ hχ s hre1 hre2 hzero
  have hupper : ∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r), ψ.IsPrimitive →
      ∀ z : ℂ, 1 / 2 < z.re → z.re < 1 → 0 ≤ z.im → ψ.LFunction z ≠ 0 := by
    intro r _ ψ hψ z hz1 hz2 hzim
    have hr_pos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
    rcases (by omega : r = 1 ∨ r = 2 ∨ 3 ≤ r) with rfl | rfl | hr3
    · rw [DirichletCharacter.LFunction_modOne_eq]
      exact h2.1 z hz1 hz2 hzim
    · exact False.elim (h1.1 ψ hψ)
    · exact h2.2 r hr3 ψ hψ z hz1 hz2 hzim
  exfalso
  by_cases him : 0 ≤ s.im
  · exact hupper q χ hχ s hre1 hre2 him hzero
  · let w : ℂ := starRingEnd ℂ s
    have hw_re : w.re = s.re := Complex.conj_re s
    have hw_im : 0 ≤ w.im := by
      have him_eq : w.im = -s.im := Complex.conj_im s
      linarith
    have hw_ne1 : w ≠ 1 := by
      intro heq
      rw [heq] at hw_re
      norm_num at hw_re
      linarith
    obtain ⟨hχinv, hconj⟩ := h1.2 q χ hχ
    have hw_zero : χ⁻¹.LFunction w = 0 := by
      rw [hconj w hw_ne1, Complex.conj_conj, hzero, map_zero]
    exact hupper q χ⁻¹ hχinv w (by linarith) (by linarith) hw_im hw_zero

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1
