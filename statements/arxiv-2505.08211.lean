import Mathlib

/-!
# Braid matrices preserve the minors on the first columns of other sizes

Source: https://arxiv.org/abs/2505.08211, Lemma 2.10 (Eugene Gorsky, Soyeon Kim, Tonie Scroggin
and José Simental, Splicing braid varieties)

For i = 1, ..., k - 1 the braid matrix B_i(z) is the k × k identity matrix except in rows and
columns i and i + 1, where it has the block with rows (z, -1) and (1, 0). For index sets I, J of
the same size, Δ_{I,J}(M) is the determinant of the submatrix of M with rows I and columns J, and
[i] = {1, ..., i}. Lemma 2.10: for M a k × k matrix, i, j in {1, ..., k - 1} with i ≠ j, and a set
I of i row indices, Δ_{I,[i]}(M B_j(z)) = Δ_{I,[i]}(M).

Modelling notes: matrices are complex k × k matrices indexed by `Fin k`, where the element `r`
of `Fin k` stands for the paper's index r + 1; so [i] is the set of `c` with `c.val < i`, and
the labels i, j are natural numbers as in the paper. Submatrices keep the rows and columns in
increasing order (via `Finset.orderEmbOfFin`). The paper writes I ⊆ [n]; since M is k × k, the
row set I is taken inside the k row indices.
-/

namespace OMA.S_arxiv_2505_08211

/-- The braid matrix B_j(z) of size k × k: the identity, except that the entries in rows and
columns j and j + 1 (1-based) form the block with rows (z, -1) and (1, 0). -/
def braidMatrix (k j : ℕ) (z : ℂ) : Matrix (Fin k) (Fin k) ℂ := fun r c =>
  if r.val + 1 = j ∧ c.val + 1 = j then z
  else if r.val + 1 = j ∧ c.val + 1 = j + 1 then -1
  else if r.val + 1 = j + 1 ∧ c.val + 1 = j then 1
  else if r.val + 1 = j + 1 ∧ c.val + 1 = j + 1 then 0
  else (1 : Matrix (Fin k) (Fin k) ℂ) r c

/-- The minor Δ_{I,J}(M): the determinant of the submatrix of `M` with rows `I` and columns `J`,
both listed in increasing order. -/
noncomputable def minor {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (I J : Finset (Fin k))
    (h : J.card = I.card) : ℂ :=
  (M.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h)).det

/-- The index set [i] = {1, ..., i}, as the elements of `Fin k` with value below `i`. -/
def firstIndices (k i : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun c : Fin k => c.val < i)

/-- Lemma 2.10 of arXiv:2505.08211: for i ≠ j in {1, ..., k - 1} and a set I of i row indices,
Δ_{I,[i]}(M B_j(z)) = Δ_{I,[i]}(M). -/
theorem main : ∀ (k i j : ℕ), 1 ≤ i → i ≤ k - 1 → 1 ≤ j → j ≤ k - 1 → i ≠ j →
    ∀ (M : Matrix (Fin k) (Fin k) ℂ) (z : ℂ) (I : Finset (Fin k)), I.card = i →
    ∀ h : (firstIndices k i).card = I.card,
    minor (M * braidMatrix k j z) I (firstIndices k i) h = minor M I (firstIndices k i) h := by
  sorry

end OMA.S_arxiv_2505_08211
