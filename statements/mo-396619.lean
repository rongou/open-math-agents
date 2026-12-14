import Mathlib

namespace OMA.S_mo_396619

/-- The block-diagonal embedding GL_n(R) → SL_{n+1}(R) sending g ↦ diag(g, det(g)⁻¹),
    indexed by Option (Fin n). -/
def embedGL {R : Type} [CommRing R] {n : ℕ}
    (g : Matrix (Fin n) (Fin n) R) (d : R) :
    Matrix (Option (Fin n)) (Option (Fin n)) R :=
  fun a b => match a, b with
    | some i, some j => g i j
    | none, none => d
    | _, _ => 0

/-- For any commutative ring R and n : ℕ, the canonical embedding ι : gl_n(R) → sl_{n+1}(R)
    is a traceless, Lie-bracket-preserving, GL_n-equivariant R-linear map that admits a
    GL_n-equivariant R-linear retraction π : sl_{n+1}(R) → gl_n(R). Consequently, for any
    principal GL_n-bundle P, the associated adjoint bundle g_P is a direct summand of h_P,
    so H¹(X, g_P) → H¹(X, h_P) is injective. -/
theorem main :
    ∀ (R : Type) [CommRing R] (n : ℕ),
    ∃ (ι : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Option (Fin n)) (Option (Fin n)) R)
      (π : Matrix (Option (Fin n)) (Option (Fin n)) R →ₗ[R] Matrix (Fin n) (Fin n) R),
      (∀ X, Matrix.trace (ι X) = 0) ∧
      (∀ X Y, ι (X * Y - Y * X) = ι X * ι Y - ι Y * ι X) ∧
      (∀ X, π (ι X) = X) ∧
      (∀ (g : (Matrix (Fin n) (Fin n) R)ˣ) (X : Matrix (Fin n) (Fin n) R),
        embedGL g.1 (Matrix.det g.inv) * ι X * embedGL g.inv (Matrix.det g.1) =
          ι (g.1 * X * g.inv)) ∧
      (∀ (g : (Matrix (Fin n) (Fin n) R)ˣ) (Y : Matrix (Option (Fin n)) (Option (Fin n)) R),
        π (embedGL g.1 (Matrix.det g.inv) * Y * embedGL g.inv (Matrix.det g.1)) =
          g.1 * π Y * g.inv) := by
  sorry

end OMA.S_mo_396619
