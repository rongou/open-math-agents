import OMAStatements.S_arxiv_2609_39917

/-!
Reduction R1 for arxiv-2609.39917 (Question 1.6, generalized Barvinok log-concavity).
Credit: @bigdegenenergy.

Split on the number of rows `m` of the unimodular matrix.

* H1 (provable special case): `m ≤ 1`. For `m = 0` the fiber is the whole of `ℕⁿ` and the
  weight is a point mass, so the claim is direct. For `m = 1` a unimodular row has entries in
  `{-1, 0, 1}`. A row with both signs, or with a zero entry next to a nonzero one, gives
  infinite or empty fibers. Otherwise the row is `±(1,…,1)` with `k` entries, the count is
  `C(a+k-1, k-1) = ∏_{j<k} (a+j)/j` for `a ≥ 0`, and the log of the count is concave.
  Jensen's inequality for countable weights then gives the bound.
* H2 (open remainder): `2 ≤ m`. This is the general multi-row conjecture.

Combination: given `m`, either `m ≤ 1` (use H1) or `2 ≤ m` (use H2).
The private definitions of the statement are unfolded inline in H1 and H2.
-/

open scoped BigOperators ENNReal

namespace OMA.R_arxiv_2609_39917_R1

def H1 : Prop :=
  ∀ (m n : ℕ), m ≤ 1 → ∀ (M : Matrix (Fin m) (Fin n) ℤ),
    (∀ (rows : Fin ((M.map fun x : ℤ => (x : ℚ)).rank) ↪ Fin m)
        (cols : Fin ((M.map fun x : ℤ => (x : ℚ)).rank) ↪ Fin n),
        (M.submatrix rows cols).det ∈ ({-1, 0, 1} : Set ℤ)) →
      ∀ (weight : (Fin m → ℤ) → ℝ) (b : Fin m → ℤ),
        (∀ a, 0 ≤ weight a) → HasSum weight 1 →
        (∀ i, HasSum (fun a : Fin m → ℤ => weight a * (a i : ℝ)) (b i : ℝ)) →
        @ite ℝ≥0∞ (∃ a, 0 < weight a ∧
            ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal = 0)
          (Classical.propDecidable _) 0
          (⨆ s : Finset (Fin m → ℤ), ∏ a ∈ s, ENNReal.rpow
            (({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal)
            (weight a))
          ≤ ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = b} : Set _).encard.toENNReal

def H2 : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → ∀ (M : Matrix (Fin m) (Fin n) ℤ),
    (∀ (rows : Fin ((M.map fun x : ℤ => (x : ℚ)).rank) ↪ Fin m)
        (cols : Fin ((M.map fun x : ℤ => (x : ℚ)).rank) ↪ Fin n),
        (M.submatrix rows cols).det ∈ ({-1, 0, 1} : Set ℤ)) →
      ∀ (weight : (Fin m → ℤ) → ℝ) (b : Fin m → ℤ),
        (∀ a, 0 ≤ weight a) → HasSum weight 1 →
        (∀ i, HasSum (fun a : Fin m → ℤ => weight a * (a i : ℝ)) (b i : ℝ)) →
        @ite ℝ≥0∞ (∃ a, 0 < weight a ∧
            ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal = 0)
          (Classical.propDecidable _) 0
          (⨆ s : Finset (Fin m → ℤ), ∏ a ∈ s, ENNReal.rpow
            (({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal)
            (weight a))
          ≤ ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = b} : Set _).encard.toENNReal

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_39917.main := by
  intro h1 h2 m n M hU w b hw hs hb
  rcases le_or_gt m 1 with hm | hm
  · exact h1 m n hm M hU w b hw hs hb
  · exact h2 m n hm M hU w b hw hs hb

end OMA.R_arxiv_2609_39917_R1
