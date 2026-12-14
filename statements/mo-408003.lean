import Mathlib.Data.Matrix.Mul

/-!
# Curves not invariant by non-trivial projective automorphisms

Source: https://mathoverflow.net/questions/408003
Credit: @yhay81

For smooth irreducible curves `C ⊂ ℙ³` of degree `d` and genus `g`, the question asks when
the locus `U_{g,d}` of curves with trivial stabilizer in `PGL₄` is dense open in `H_{g,d}`,
and notes cases where `U_{g,d} = ∅` (all plane curves, including `U_{3,4} = ∅`, and smooth
elliptic quartics `U_{1,4} = ∅`, which are complete intersections of two simultaneously
diagonalized quadrics in `ℙ³`).

We formalize both negative obstructions over any field `K` of characteristic `≠ 2`, modeling
elements of `PGL₄(K)` by invertible matrices `M ∈ GL₄(K)` modulo nonzero scalar multiples:
1. There is a non-scalar invertible matrix `M` fixing pointwise every homogeneous vector in
   the hyperplane `{X₃ = 0}` (hence fixing every plane curve in `{X₃ = 0}`).
2. For every `a : Fin 4 → K`, there are 8 invertible matrices representing 8 distinct classes
   in `PGL₄(K)` (hence 7 nontrivial projective automorphisms) that each preserve both quadrics
   `∑ Xᵢ²` and `∑ aᵢ Xᵢ²`, and therefore preserve their complete intersection `C ⊂ ℙ³(K)`.
-/

namespace OMA.S_mo_408003

theorem main :
    ∀ {K : Type} [Field K], (2 : K) ≠ 0 →
      (∃ M : Matrix (Fin 4) (Fin 4) K,
        IsUnit M ∧
        (∀ c : K, M ≠ c • (1 : Matrix (Fin 4) (Fin 4) K)) ∧
        (∀ x : Fin 4 → K, x 3 = 0 → M.mulVec x = x)) ∧
      (∀ a : Fin 4 → K,
        ∃ M : Fin 8 → Matrix (Fin 4) (Fin 4) K,
          (∀ k : Fin 8, IsUnit (M k)) ∧
          (∀ i j : Fin 8, (∃ c : K, c ≠ 0 ∧ M i = c • M j) → i = j) ∧
          (∀ (k : Fin 8) (x : Fin 4 → K),
            (∑ i : Fin 4, ((M k).mulVec x i) ^ 2 = ∑ i : Fin 4, (x i) ^ 2) ∧
            (∑ i : Fin 4, a i * ((M k).mulVec x i) ^ 2 = ∑ i : Fin 4, a i * (x i) ^ 2))) := by
  sorry

end OMA.S_mo_408003
