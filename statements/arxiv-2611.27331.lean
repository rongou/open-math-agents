import Mathlib

/-!
# Trivial stabilizers for a generated framed quiver representation

Michela Varagnolo and Eric Vasserot, *The non symmetric Hikita conjecture*,
Lemma 4.1(a), the group and Lie algebra stabilizer assertions.
https://arxiv.org/abs/2611.27331

Use the direct sums of the vertex spaces, extending arrow maps by zero on the other
summands, and index the letters by the arrows of the doubled quiver. If the words in
these maps applied to the framing image span the representation, its linear
automorphism stabilizer is the identity and its infinitesimal stabilizer is zero.
Restricting to flag-preserving or grading-preserving gauge maps inherits trivial stabilizers.
-/

namespace OMA.S_arxiv_2611_27331

def wordAction {E V : Type*} (B : E → V → V) (w : List E) (v : V) : V :=
  w.foldr (fun e x => B e x) v

theorem main : ∀ {E W V : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V] (B : E → V →ₗ[ℂ] V) (A : W →ₗ[ℂ] V)
    (Adual : V →ₗ[ℂ] W),
    Submodule.span ℂ (Set.range fun wu : List E × W =>
      wordAction (fun e => B e) wu.1 (A wu.2)) = ⊤ →
    (∀ g : V ≃ₗ[ℂ] V, g.toLinearMap.comp A = A →
      (∀ e, g.toLinearMap.comp (B e) = (B e).comp g.toLinearMap) →
      Adual.comp g.toLinearMap = Adual → g = LinearEquiv.refl ℂ V) ∧
    (∀ z : V →ₗ[ℂ] V, z.comp A = 0 →
      (∀ e, z.comp (B e) = (B e).comp z) →
      Adual.comp z = 0 → z = 0) := by
  sorry

end OMA.S_arxiv_2611_27331
