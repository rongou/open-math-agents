import Mathlib.GroupTheory.Coset.Defs
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Trivialization and explicit derivative of the projection `π : G × 𝔤 → G ×_K 𝔤`

Source: https://mathoverflow.net/questions/416886

Credit: @yhay81

The question asks for an explicit formula for the derivative `dπ_{(g, X)}(Z₁, Z₂)` of the
quotient projection `π : G × 𝔤 → G ×_K 𝔤` (where `K ≤ G` acts by `(g, X) · k = (gk, Ad_{k⁻¹} X)`),
identifying `T_{(g, X)}(G × 𝔤) ≃ 𝔤 × 𝔤` and `T_{π(g, X)}(G ×_K 𝔤) ≃ (𝔤 / 𝔨) × 𝔤`.

We formalize the complete answer in three parts:
1. **Global trivialization of `G ×_K V`:** For any group `G`, subgroup `K ≤ G`, and
   `G`-action on `V`, the associated bundle `G ×_K V` (quotient of `G × V` by
   `(g * k, k⁻¹ • v) ~ (g, v)`) is canonically equivalent to `(G ⧸ K) × V` via
   `Φ([g, v]) = (g K, g • v)`, under which `Φ ∘ π(g, v) = (g K, g • v)`.
2. **Infinitesimal derivative formula:** In any normed `ℝ`-algebra `A` (such as `M_n(ℝ)`
   for a matrix Lie group `G ≤ GL_n(ℝ)`), for an invertible `g : Aˣ` and `X, Z₁, Z₂ : A`,
   the derivative at `t = 0` of `t ↦ g * (1 + t • Z₁) * (X + t • Z₂) * (1 - t • Z₁) * g⁻¹`
   equals `g * (Z₁ * X - X * Z₁ + Z₂) * g⁻¹ = Ad_g([Z₁, X] + Z₂)`.
3. **Differential `dπ_{(g, X)}` and its kernel:** For any real Lie algebra `𝔤`, subspace
   `𝔨 ≤ 𝔤`, linear automorphism `Ad_g : 𝔤 ≃ₗ[ℝ] 𝔤`, and `X : 𝔤`, the linear map
   `dπ(Z₁, Z₂) = (Z₁ mod 𝔨, Ad_g(⁅Z₁, X⁆ + Z₂)) : 𝔤 × 𝔤 →ₗ[ℝ] (𝔤 ⧸ 𝔨) × 𝔤` is surjective
   and has exact kernel `{(Z₁, Z₂) | Z₁ ∈ 𝔨 ∧ Z₂ = -⁅Z₁, X⁆}`.
-/

namespace OMA.S_mo_416886

/-- The equivalence relation `(g, v) ~ (g', v') ↔ ∃ k : K, g * k = g' ∧ k⁻¹ • v = v'`
defining the associated bundle `G ×_K V`. -/
def assocSetoid (G : Type) [Group G] (K : Subgroup G) (V : Type) [MulAction G V] :
    Setoid (G × V) where
  r p q := ∃ k : K, p.1 * (k : G) = q.1 ∧ (k⁻¹ : G) • p.2 = q.2
  iseqv :=
    { refl := fun p => ⟨1, by simp, by simp⟩
      symm := fun ⟨k, h1, h2⟩ => ⟨k⁻¹, by rw [← h1]; simp [mul_assoc], by rw [← h2]; simp⟩
      trans := fun ⟨k₁, h1, h2⟩ ⟨k₂, h3, h4⟩ =>
        ⟨k₁ * k₂, by rw [← h3, ← h1, Subgroup.coe_mul, mul_assoc],
          by rw [← h4, ← h2, Subgroup.coe_mul, mul_inv_rev, mul_smul]⟩ }

/-- The associated bundle `G ×_K V`. -/
abbrev AssocBundle (G : Type) [Group G] (K : Subgroup G) (V : Type) [MulAction G V] : Type :=
  Quotient (assocSetoid G K V)

theorem main :
    (∀ (G : Type) [Group G] (K : Subgroup G) (V : Type) [MulAction G V],
      ∃ Φ : AssocBundle G K V ≃ (G ⧸ K) × V,
        ∀ (g : G) (v : V),
          Φ (Quotient.mk (assocSetoid G K V) (g, v)) = (QuotientGroup.mk g, g • v)) ∧
    (∀ (A : Type) [NormedRing A] [NormedAlgebra ℝ A] (g : Aˣ) (X Z₁ Z₂ : A),
      HasDerivAt
        (fun t : ℝ => (g : A) * (1 + t • Z₁) * (X + t • Z₂) * (1 - t • Z₁) * ((g⁻¹ : Aˣ) : A))
        ((g : A) * (Z₁ * X - X * Z₁ + Z₂) * ((g⁻¹ : Aˣ) : A)) 0) ∧
    (∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (𝔨 : Submodule ℝ 𝔤) (Adg : 𝔤 ≃ₗ[ℝ] 𝔤) (X : 𝔤),
      ∃ dpi : (𝔤 × 𝔤) →ₗ[ℝ] (𝔤 ⧸ 𝔨) × 𝔤,
        (∀ Z₁ Z₂ : 𝔤, dpi (Z₁, Z₂) = (Submodule.Quotient.mk Z₁, Adg (⁅Z₁, X⁆ + Z₂))) ∧
        Function.Surjective dpi ∧
        ∀ Z₁ Z₂ : 𝔤, dpi (Z₁, Z₂) = 0 ↔ Z₁ ∈ 𝔨 ∧ Z₂ = -⁅Z₁, X⁆) := by
  sorry

end OMA.S_mo_416886
