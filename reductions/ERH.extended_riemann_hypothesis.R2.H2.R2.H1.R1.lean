import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2

-- Credit: @Oceanswave

/-!
# Extended Riemann Hypothesis (Left Half): Functional-Equation Reflection and Conductor Split

`ERH.extended_riemann_hypothesis.R2.H2.R2.H1` asks that every zero `s` of a primitive
Dirichlet `L`-function in the left half-strip `0 < Re(s) ≤ 1/2` has `Re(s) = 1/2`.

This reduction discharges three structural regimes via the functional equation and conductor
arithmetic:
1. The boundary line `Re(s) = 1/2` holds immediately; every zero with `0 < Re(s) < 1/2`
   reflects via the functional equation `completedLFunction_one_sub` to a zero of the primitive
   inverse character `χ⁻¹` at `1 - s` in the right half-strip `1/2 < Re(1 - s) < 1`.
2. Modulus `q = 2` is vacuous because `(ZMod 2)ˣ` is trivial, so no Dirichlet character mod `2`
   is primitive.
3. Modulus `q = 1` reduces identically to `riemannZeta` via `DirichletCharacter.LFunction_modOne_eq`,
   cleanly separating the classical Riemann Hypothesis (`H2`) from non-principal primitive
   characters of conductor `q ≥ 3` (`H3`).

* `H1`: Bridge proving the functional-equation reflection `0 < Re(s) < 1/2 → L(1 - s, χ⁻¹) = 0`,
  non-existence of primitive characters modulo `2`, and `L(s, χ) = ζ(s)` for modulus `1`.
* `H2`: Classical Riemann Hypothesis right-half nonvanishing (`1/2 < Re(s) < 1 → ζ(s) ≠ 0`).
* `H3`: Right-half nonvanishing for primitive Dirichlet `L`-functions of conductor `q ≥ 3`.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1

/-- Bridge: functional-equation reflection from `0 < Re(s) < 1/2` to `1/2 < Re(1 - s) < 1`,
non-existence of primitive characters mod `2`, and identification of mod `1` with `riemannZeta`. -/
def H1 : Prop :=
  (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → χ.LFunction s = 0 →
      χ⁻¹.IsPrimitive ∧ χ⁻¹.LFunction (1 - s) = 0) ∧
  (∀ (χ : DirichletCharacter ℂ 2), ¬ χ.IsPrimitive) ∧
  (∀ (χ : DirichletCharacter ℂ 1), χ.LFunction = riemannZeta)

/-- Right-half nonvanishing of the Riemann zeta function (`1/2 < Re(s) < 1`). -/
def H2 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0

/-- Right-half nonvanishing of primitive Dirichlet `L`-functions of conductor `q ≥ 3`. -/
def H3 : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → χ.LFunction s ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2.H1 := by
  intro h1 h2 h3 q _ χ hχ s hre0 hre_le _ hzero
  rcases eq_or_lt_of_le hre_le with hhalf | hlt
  · exact hhalf
  · exfalso
    obtain ⟨h_refl, h_no2, h_mod1⟩ := h1
    obtain ⟨hχinv, hzero'⟩ := h_refl q χ hχ s hre0 hlt hzero
    have hre1 : 1 / 2 < (1 - s).re := by simp; linarith
    have hre2 : (1 - s).re < 1 := by simp; linarith
    have hq0 : q ≠ 0 := NeZero.ne q
    rcases lt_or_ge q 3 with hqlt | hq3
    · have hq12 : q = 1 ∨ q = 2 := by omega
      rcases hq12 with rfl | rfl
      · rw [h_mod1 χ⁻¹] at hzero'
        exact h2 (1 - s) hre1 hre2 hzero'
      · exact h_no2 χ hχ
    · exact h3 q hq3 χ⁻¹ hχinv (1 - s) hre1 hre2 hzero'

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1
