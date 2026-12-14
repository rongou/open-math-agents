import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Permutation equivalence of Boolean functions is an equivalence relation preserving weight

Source: https://mathoverflow.net/questions/227610 (question body).
In asking about the computational complexity of deciding OBDD isomorphism, the question defines
two Boolean functions `f₁, f₂` on `n` variables to be permutation-isomorphic if there exists a
permutation `π` of the `n` variables such that `f₁(x) = f₂(x ∘ π)` for all `x : Fin n → Bool`.
We formalize the basic algebraic and combinatorial properties of this relation for every `n : ℕ`:
(1) `PermEquiv` is an equivalence relation (`Equivalence (PermEquiv n)`);
(2) permutation-equivalent Boolean functions have the same Hamming weight (number of satisfying
assignments): `PermEquiv n f₁ f₂ → (Finset.univ.filter (fun x => f₁ x = true)).card =
(Finset.univ.filter (fun x => f₂ x = true)).card`.
Credit: @yhay81

Not stated here: the open computational complexity question of deciding isomorphism of Ordered
Binary Decision Diagrams (OBDDs).
-/

namespace OMA.S_mo_227610

def PermEquiv (n : ℕ) (f₁ f₂ : (Fin n → Bool) → Bool) : Prop :=
  ∃ π : Equiv.Perm (Fin n), ∀ x : Fin n → Bool, f₁ x = f₂ (x ∘ π)

theorem main :
    ∀ n : ℕ,
      Equivalence (PermEquiv n) ∧
      (∀ f₁ f₂ : (Fin n → Bool) → Bool,
        PermEquiv n f₁ f₂ →
        (Finset.univ.filter (fun x : Fin n → Bool => f₁ x = true)).card =
          (Finset.univ.filter (fun x : Fin n → Bool => f₂ x = true)).card) := by
  sorry

end OMA.S_mo_227610
