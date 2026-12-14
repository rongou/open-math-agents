import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Corner embedding `U(2) ↪ U(3)` and surjectivity of nonzero equivariant maps to irreducible representations

Source: https://mathoverflow.net/questions/420651, question body and seventh comment
("Let `H` be the subgroup `U(2)` embedded 'in the corners'... `!![a, b; c, d] ↦ !![a, 0, b; 0, 1, 0; c, 0, d] ∈ U(3)`";
"Given a linear map `T ∈ Hom_H(V, W)`, the image of `V` under `T` is an `H`-invariant subspace
of `W`, thus is either all of this space or the zero vector by irreducibility. Since `T` is
nontrivial, the image must be all of this space, and hence `T` must be surjective.").

We formalize both claims:
1. The corner map `cornerEmbed : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 3) (Fin 3) ℂ` restricts
   to an injective group homomorphism `Matrix.unitaryGroup (Fin 2) ℂ →* Matrix.unitaryGroup (Fin 3) ℂ`.
2. For any group `H`, `ℂ`-linear representations `ρV : H →* (V →ₗ[ℂ] V)` and `ρW : H →* (W →ₗ[ℂ] W)`,
   if `W` is irreducible (every `ρW`-invariant `ℂ`-subspace is `⊥` or `⊤`) and `T : V →ₗ[ℂ] W`
   is nonzero and `H`-equivariant (`∀ h v, T (ρV h v) = ρW h (T v)`), then `Function.Surjective T`.

Credit: @yhay81

Not stated here: unramified principal series representations of `p`-adic unitary groups and
exactness of compact-open fixed vectors.
-/

namespace OMA.S_mo_420651

/-- The corner embedding of `2 × 2` complex matrices into `3 × 3` complex matrices. -/
def cornerEmbed (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![M 0 0, 0, M 0 1; 0, 1, 0; M 1 0, 0, M 1 1]

/-- The corner embedding gives an injective homomorphism `U(2) →* U(3)`, and any nonzero
`H`-equivariant linear map into an irreducible `H`-representation is surjective. -/
theorem main :
    (∃ φ : Matrix.unitaryGroup (Fin 2) ℂ →* Matrix.unitaryGroup (Fin 3) ℂ,
      (∀ U, (φ U).1 = cornerEmbed U.1) ∧ Function.Injective φ) ∧
    (∀ {H V W : Type} [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (ρV : H →* (V →ₗ[ℂ] V)) (ρW : H →* (W →ₗ[ℂ] W)),
      (∀ S : Submodule ℂ W, (∀ h : H, ∀ w ∈ S, ρW h w ∈ S) → S = ⊥ ∨ S = ⊤) →
      ∀ T : V →ₗ[ℂ] W, T ≠ 0 → (∀ h v, T (ρV h v) = ρW h (T v)) →
        Function.Surjective T) := by
  sorry

end OMA.S_mo_420651
