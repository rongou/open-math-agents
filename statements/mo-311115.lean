import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic

/-!
# Existence of harmonic symplectic structure on symplectic Riemannian manifold

Source: https://mathoverflow.net/questions/311115
Credit: @yhay81

The question asks, for a Riemannian manifold `(M, g)` whose tangent bundle `TM` is
equipped with the Sasaki metric `g_s` and the canonical symplectic `2`-form `ω`, under
which conditions on `(M, g)` the symplectic `2`-form `ω` is harmonic on `(TM, g_s)`.

The answer is that no curvature or extra condition on `(M, g)` is needed: `(TM, g_s, J, ω)`
is an almost Kähler manifold, and on any `2n`-dimensional almost Kähler manifold
`(g, J, ω)` (where `ω` is closed, `dω = 0`, and compatible with `g` via an orthogonal
almost complex structure `J`), the canonical `2`-form `ω` is always harmonic.

We formalize both halves of this proof:
1. **Pointwise Hodge-star identity in a Darboux orthonormal frame** on `ℝ^{2n}` (`n ≥ 1`):
   in `ExteriorAlgebra ℝ (Fin n × Fin 2 → ℝ)` with `ω = ∑ i, e_i ∧ f_i`,
   `vol = ∏ i, (e_i ∧ f_i)`, and `⋆ω = ∑ i, ∏_{j ≠ i} (e_j ∧ f_j)`, we prove that:
   - `⋆ω` satisfies the characterizing Hodge-star pairings with every basis `2`-form
     (`(e_i ∧ f_i) ∧ (⋆ω) = vol`, while `(e_i ∧ e_j) ∧ (⋆ω) = 0`, `(f_i ∧ f_j) ∧ (⋆ω) = 0`,
     and `(e_i ∧ f_j) ∧ (⋆ω) = 0` for `i ≠ j`),
   - `⋆ω = ((n - 1)! : ℝ)⁻¹ • ω ^ (n - 1)`, and `ω ^ n = (n! : ℝ) • vol`.
2. **Global harmonicity on any almost Kähler manifold**: in any real algebra `A`
   (modeling even-degree differential forms) with a derivation `d : A →ₗ[ℝ] A` and
   linear Hodge star `star : A →ₗ[ℝ] A`, if `d ω = 0` and `star ω = c • ω ^ (n - 1)`
   for a scalar `c : ℝ`, then `d (star ω) = 0`, the codifferential `δ ω = s • star (d (star ω))`
   vanishes, and the Hodge Laplacian `Δ ω = d (δ ω) + δ (d ω)` vanishes.
-/

namespace OMA.S_mo_311115

/-- Coordinates for a Darboux orthonormal frame `(e_0, f_0, ..., e_{n-1}, f_{n-1})` on `ℝ^{2n}`. -/
abbrev DarbouxSpace (n : ℕ) := Fin n × Fin 2 → ℝ

/-- The `i`-th basis `1`-form `e_i` in the Darboux frame. -/
noncomputable def eForm {n : ℕ} (i : Fin n) : ExteriorAlgebra ℝ (DarbouxSpace n) :=
  ExteriorAlgebra.ι ℝ (Pi.single (i, (0 : Fin 2)) 1)

/-- The `i`-th conjugate basis `1`-form `f_i = J e_i` in the Darboux frame. -/
noncomputable def fForm {n : ℕ} (i : Fin n) : ExteriorAlgebra ℝ (DarbouxSpace n) :=
  ExteriorAlgebra.ι ℝ (Pi.single (i, (1 : Fin 2)) 1)

/-- The `i`-th canonical symplectic pair `2`-form `ω_i = e_i ∧ f_i`. -/
noncomputable def pairForm {n : ℕ} (i : Fin n) : ExteriorAlgebra ℝ (DarbouxSpace n) :=
  eForm i * fForm i

/-- The canonical symplectic `2`-form `ω = ∑ i, e_i ∧ f_i` on `ℝ^{2n}`. -/
noncomputable def sympForm (n : ℕ) : ExteriorAlgebra ℝ (DarbouxSpace n) :=
  ((List.finRange n).map pairForm).sum

/-- The Riemannian volume `2n`-form `vol = ∏ i, (e_i ∧ f_i)` on `ℝ^{2n}`. -/
noncomputable def volForm (n : ℕ) : ExteriorAlgebra ℝ (DarbouxSpace n) :=
  ((List.finRange n).map pairForm).prod

/-- The Hodge star `⋆(e_i ∧ f_i) = ∏_{j ≠ i} (e_j ∧ f_j)` of the `i`-th pair `2`-form. -/
noncomputable def hodgeStarPair {n : ℕ} (i : Fin n) : ExteriorAlgebra ℝ (DarbouxSpace n) :=
  (((List.finRange n).filter (· ≠ i)).map pairForm).prod

/-- The Hodge star `⋆ω = ∑ i, ∏_{j ≠ i} (e_j ∧ f_j)` of the canonical symplectic `2`-form. -/
noncomputable def hodgeStarSymp (n : ℕ) : ExteriorAlgebra ℝ (DarbouxSpace n) :=
  ((List.finRange n).map hodgeStarPair).sum

theorem main :
    (∀ (n : ℕ), 1 ≤ n →
      (sympForm n) ^ n = ((n.factorial : ℕ) : ℝ) • volForm n ∧
      (((n - 1).factorial : ℕ) : ℝ)⁻¹ • (sympForm n) ^ (n - 1) = hodgeStarSymp n ∧
      (∀ i : Fin n, pairForm i * hodgeStarSymp n = volForm n) ∧
      (∀ i j : Fin n, eForm i * eForm j * hodgeStarSymp n = 0) ∧
      (∀ i j : Fin n, fForm i * fForm j * hodgeStarSymp n = 0) ∧
      (∀ i j : Fin n, i ≠ j → eForm i * fForm j * hodgeStarSymp n = 0)) ∧
    (∀ (A : Type) [Ring A] [Algebra ℝ A]
      (d star : A →ₗ[ℝ] A) (s c : ℝ) (n : ℕ) (ω : A),
      (∀ x y : A, d (x * y) = d x * y + x * d y) →
      d 1 = 0 →
      d ω = 0 →
      star ω = c • ω ^ (n - 1) →
      let δ : A → A := fun α => s • star (d (star α))
      d (star ω) = 0 ∧ δ ω = 0 ∧ d (δ ω) + δ (d ω) = 0) := by
  sorry

end OMA.S_mo_311115
