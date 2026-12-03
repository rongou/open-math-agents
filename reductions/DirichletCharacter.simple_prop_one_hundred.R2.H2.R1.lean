import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R2

-- Credit: @Oceanswave

/-!
# Almost All Zeros of `L(s, χ)` Are Simple and Critical: Conductor Split and Threshold Discretization

`DirichletCharacter.simple_prop_one_hundred.R2.H2` asks that for every primitive Dirichlet
character `χ` of modulus `M` and every `j ≥ 1`, `(j - 1) * N(T, 2T) ≤ j * Ns(T, 2T)` holds for
all sufficiently large real `T ≥ T₀`.

This reduction cleanly separates and normalizes the problem:
1. Discharges `j = 1` unconditionally (`(1 - 1) * N = 0 ≤ 1 * Ns`) and eliminates `Nat.sub` by
   reparameterizing `j = k + 2` (`(k + 1) * N ≤ (k + 2) * Ns`).
2. Discharges modulus `M = 2` unconditionally (no primitive Dirichlet character exists mod `2`).
3. Identifies modulus `M = 1` with `riemannZeta` via `DirichletCharacter.LFunction_modOne_eq`
   (`H2`), while providing `χ ≠ 1` and entirety `Differentiable ℂ χ.LFunction` for all primitive
   characters of modulus `M ≥ 3` (`H3`).
4. Discretizes the real threshold `T₀ : ℝ` to a positive integer `N₀ : ℕ` (`1 ≤ N₀`).

* `H1`: Bridge proving non-existence of primitive characters mod `2`, `L(·, χ) = ζ` at `M = 1`,
  and non-triviality plus entirety (`χ ≠ 1 ∧ Differentiable ℂ χ.LFunction`) for primitive `χ`
  with `3 ≤ M`.
* `H2`: Integer-ratio core for `riemannZeta` (`j = k + 2`, integer threshold `N₀ ≥ 1`).
* `H3`: Integer-ratio core for non-principal entire primitive Dirichlet `L`-functions (`3 ≤ M`,
  `j = k + 2`, integer threshold `N₀ ≥ 1`).
-/

namespace OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1

open ZetaZeros

/-- Bridge: no primitive character modulo `2`, identification of modulus `1` with `riemannZeta`,
and non-triviality plus entirety of `χ.LFunction` for primitive characters of modulus `M ≥ 3`. -/
def H1 : Prop :=
  (∀ (χ : DirichletCharacter ℂ 2), ¬ χ.IsPrimitive) ∧
  (∀ (χ : DirichletCharacter ℂ 1), χ.LFunction = riemannZeta) ∧
  (∀ (M : ℕ) [NeZero M], 3 ≤ M → ∀ (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    χ ≠ 1 ∧ Differentiable ℂ χ.LFunction)

/-- Integer-ratio simple-critical-zeros core for `riemannZeta` with `Nat.sub` eliminated and
integer threshold `N₀ ≥ 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ T : ℝ, (N₀ : ℝ) ≤ T →
    (k + 1) * N riemannZeta T (2 * T) ≤ (k + 2) * Ns riemannZeta T (2 * T)

/-- Integer-ratio simple-critical-zeros core for primitive Dirichlet `L`-functions of modulus
`M ≥ 3`, with `χ ≠ 1`, entirety `Differentiable ℂ χ.LFunction`, `Nat.sub` eliminated, and
integer threshold `N₀ ≥ 1`. -/
def H3 : Prop :=
  ∀ (M : ℕ) [NeZero M], 3 ≤ M → ∀ (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    χ ≠ 1 → Differentiable ℂ χ.LFunction →
    ∀ k : ℕ, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ T : ℝ, (N₀ : ℝ) ≤ T →
      (k + 1) * N χ.LFunction T (2 * T) ≤ (k + 2) * Ns χ.LFunction T (2 * T)

theorem main : H1 → H2 → H3 → OMA.R_DirichletCharacter_simple_prop_one_hundred_R2.H2 := by
  intro h1 h2 h3 M _ χ hχ j hj
  obtain ⟨hno2, hmod1, hge3⟩ := h1
  rcases eq_or_lt_of_le hj with rfl | hj2
  · exact ⟨0, fun _ _ => by simp⟩
  · have hM0 : M ≠ 0 := NeZero.ne M
    have hj_sub : j - 1 = (j - 2) + 1 := by omega
    have hj_eq : j = (j - 2) + 2 := by omega
    rcases lt_or_ge M 3 with hMlt | hM3
    · have hM12 : M = 1 ∨ M = 2 := by omega
      rcases hM12 with rfl | rfl
      · obtain ⟨N₀, _, hN₀⟩ := h2 (j - 2)
        refine ⟨(N₀ : ℝ), fun T hT => ?_⟩
        rw [hmod1 χ, hj_sub, hj_eq]
        exact hN₀ T hT
      · exact absurd hχ (hno2 χ)
    · obtain ⟨hne1, hdiff⟩ := hge3 M hM3 χ hχ
      obtain ⟨N₀, _, hN₀⟩ := h3 M hM3 χ hχ hne1 hdiff (j - 2)
      refine ⟨(N₀ : ℝ), fun T hT => ?_⟩
      rw [hj_sub, hj_eq]
      exact hN₀ T hT

end OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1
