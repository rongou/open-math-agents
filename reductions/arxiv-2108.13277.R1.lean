import OMAStatements.S_arxiv_2108_13277

/-!
# Reduction R1 of Hadwiger's covering conjecture (arXiv 2108.13277)

Credit: @bigdegenenergy

Split by the shape of the convex body.

* H1 (special case, provable now): simplices. Let `K = conv {v_0, …, v_n}` with the `v_i` affinely
  independent, and let `c` be the centroid. For `0 < ε < 1/n`, the `n + 1` translates
  `int K + ε (v_i - c)` cover `K`. Take a point `x` with barycentric coordinates `λ`. Some `λ_i` is
  at least `1/(n+1)`. Then `x - ε (v_i - c)` has coordinates `λ_j + ε/(n+1) > 0` for `j ≠ i`, and
  `λ_i - ε n/(n+1) > 0`, so it lies in `int K`. Since `n + 1 ≤ 2 ^ n`, at most `2 ^ n` translates
  are used.
* H2 (open remainder): every convex body that is not a simplex.

Combination: case split on whether `K` is a simplex.
-/

namespace OMA.R_arxiv_2108_13277_R1

/-- H1: Hadwiger's covering conjecture for simplices. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    (∃ v : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
      AffineIndependent ℝ v ∧ K = convexHull ℝ (Set.range v)) →
    ∃ T : Finset (EuclideanSpace ℝ (Fin n)), T.card ≤ 2 ^ n ∧
      K ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior K

/-- H2: Hadwiger's covering conjecture for convex bodies that are not simplices. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    (¬ ∃ v : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
      AffineIndependent ℝ v ∧ K = convexHull ℝ (Set.range v)) →
    ∃ T : Finset (EuclideanSpace ℝ (Fin n)), T.card ≤ 2 ^ n ∧
      K ⊆ ⋃ t ∈ T, (fun x => t + x) '' interior K

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2108_13277.main := by
  intro h1 h2 n hn K hc hk hi
  by_cases hs : ∃ v : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
      AffineIndependent ℝ v ∧ K = convexHull ℝ (Set.range v)
  · exact h1 n hn K hc hk hi hs
  · exact h2 n hn K hc hk hi hs

end OMA.R_arxiv_2108_13277_R1
