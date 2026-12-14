import Mathlib

/-!
# Products of principal submatrices of nonnegative matrices, and the block contraction bound

Source: https://arxiv.org/abs/2512.24483, Lemma 1 (Products of Principal Submatrices) together
with the block bound (13) derived from it in Step 2 of the proof of Theorem 1 (Liyuan Liang,
Yilong Song and Kun Yuan, "Decentralized Optimization over Time-Varying Row-Stochastic Digraphs")

For an n × n real matrix X and an index ℓ, let X_{-ℓ,-ℓ} be the principal submatrix obtained by
deleting row ℓ and column ℓ. Products are taken by consecutive left multiplication, so the
product of A^(0), ..., A^(s-1) is A^(s-1) ⋯ A^(0).

* Lemma 1: if A^(0), ..., A^(s-1) are entrywise nonnegative, then entrywise
  0 ≤ ∏_r A^(r)_{-ℓ,-ℓ} ≤ (∏_r A^(r))_{-ℓ,-ℓ}.
* Bound (13): if moreover each A^(r), r < B, is row-stochastic and every entry of the B-step
  product P = A^(B-1) ⋯ A^(0) is at least η, then the infinity operator norm (maximum absolute
  row sum) of ∏_{r<B} A^(r)_{-ℓ,-ℓ} is at most 1 - η.

Modelling notes. Matrices are indexed by `Fin n`; the deleted submatrix is indexed by the subtype
`{i // i ≠ ℓ}`. The left product is `lprod A s = A (s-1) * ... * A 0`. The paper states (13) for
a window A^(k), ..., A^(k+B-1) of a sequence; since the sequence here is arbitrary, the window
starting at 0 is the same statement. The norm bound is stated as a bound on every absolute row
sum. The entrywise lower bound η on the window product is the conclusion of the paper's
Proposition 1 and is taken as a hypothesis, exactly as it is used in the paper. The convergence
theorems of the paper are not what is stated here.
-/

namespace OMA.S_arxiv_2512_24483

/-- Left product of the first `s` matrices of a sequence: `lprod A s = A (s-1) * ⋯ * A 1 * A 0`,
with `lprod A 0 = 1`. -/
def lprod {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | s + 1 => A s * lprod A s

/-- The principal submatrix `X_{-ℓ,-ℓ}` obtained by deleting row `ℓ` and column `ℓ`. -/
def del {n : ℕ} (ℓ : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix {i : Fin n // i ≠ ℓ} {i : Fin n // i ≠ ℓ} ℝ :=
  X.submatrix Subtype.val Subtype.val

theorem main : ∀ (n : ℕ) (ℓ : Fin n) (A : ℕ → Matrix (Fin n) (Fin n) ℝ),
    (∀ s : ℕ, (∀ r < s, ∀ i j, 0 ≤ A r i j) →
      ∀ i j, 0 ≤ lprod (fun r => del ℓ (A r)) s i j ∧
        lprod (fun r => del ℓ (A r)) s i j ≤ del ℓ (lprod A s) i j) ∧
    (∀ (B : ℕ) (η : ℝ), (∀ r < B, ∀ i j, 0 ≤ A r i j) → (∀ r < B, ∀ i, ∑ j, A r i j = 1) →
      (∀ i j, η ≤ lprod A B i j) →
      ∀ i, ∑ j, |lprod (fun r => del ℓ (A r)) B i j| ≤ 1 - η) := by
  sorry

end OMA.S_arxiv_2512_24483
