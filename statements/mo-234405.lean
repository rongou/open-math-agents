import Mathlib

/-!
# Tensor matricizations and their decompositions

Source: https://mathoverflow.net/questions/234405
Credit: @zaileron
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @zaileron.

The post takes a 4-index tensor `t i j k l` with all four dimensions of equal size `n`, and two
matricizations of it: `M` with rows `(i, j)` and columns `(k, l)`, and `N` with rows `(i, k)` and
columns `(j, l)`. Its first question asks: assuming the rank of `M` is `R1`, how can the rank of
`N` be estimated?

`main` states the sharp answer to that question, over any `RCLike` field `K` (that is, the real
or the complex numbers, the fields where the post's SVD lives) and for every size `n ≥ 1`:
* `M` has rank zero exactly when `N` has rank zero (both are zero exactly when `t` is);
* for every `R1` with `1 ≤ R1 ≤ n ^ 2`, among all tensors with `rank M = R1`, the largest possible
  rank of `N` is `n ^ 2` (so no nontrivial upper bound exists), and the smallest possible rank of
  `N` is `1` when `R1 = a * b` for some integers `1 ≤ a, b ≤ n`, and `2` otherwise.

Indices run over `Fin n`; ranks are `Matrix.rank` (natural numbers). The set in each clause is
the set of ranks of `N` attained by tensors with `rank M = R1`; `IsGreatest` and `IsLeast` say the
stated value is attained and is an upper, respectively lower, bound for that set; the minimum
clause is split into the product case (minimum `1`) and the non-product case (minimum `2`).

Not formalized: the post's second question (a map between the singular vectors of `M` and `N`),
and the mirror statement with `M` and `N` exchanged, which is the same statement after relabeling
the tensor indices `j` and `k`.
-/

namespace OMA.S_mo_234405

/-- The matricization `M (i, j) (k, l) = t i j k l`. -/
def matM {K : Type*} {n : ℕ} (t : Fin n → Fin n → Fin n → Fin n → K) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
  fun p q => t p.1 p.2 q.1 q.2

/-- The matricization `N (i, k) (j, l) = t i j k l`. -/
def matN {K : Type*} {n : ℕ} (t : Fin n → Fin n → Fin n → Fin n → K) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
  fun p q => t p.1 q.1 p.2 q.2

theorem main :
    ∀ (K : Type) [RCLike K] (n : ℕ), 1 ≤ n →
      (∀ t : Fin n → Fin n → Fin n → Fin n → K, (matM t).rank = 0 ↔ (matN t).rank = 0) ∧
      ∀ R1 : ℕ, 1 ≤ R1 → R1 ≤ n ^ 2 →
        IsGreatest {r : ℕ | ∃ t : Fin n → Fin n → Fin n → Fin n → K,
            (matM t).rank = R1 ∧ (matN t).rank = r} (n ^ 2) ∧
        ((∃ a b : ℕ, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ a * b = R1) →
          IsLeast {r : ℕ | ∃ t : Fin n → Fin n → Fin n → Fin n → K,
            (matM t).rank = R1 ∧ (matN t).rank = r} 1) ∧
        ((¬ ∃ a b : ℕ, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ a * b = R1) →
          IsLeast {r : ℕ | ∃ t : Fin n → Fin n → Fin n → Fin n → K,
            (matM t).rank = R1 ∧ (matN t).rank = r} 2) := by
  sorry

end OMA.S_mo_234405
