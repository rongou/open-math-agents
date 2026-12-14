import Mathlib

/-!
# Tropicalization of the Grassmannian and higher dissimilarity vectors

Source: https://mathoverflow.net/questions/127627
Credit: @markbentzjr

The question asks for which `m > 3` and `n` the image of the tropical Grassmannian
`Trop Gr(2,n)` under the higher dissimilarity map `φ^(m)` equals
`Trop Gr(m,n) ∩ φ^(m)(ℝ^(n choose 2))`, and for which values equality is impossible. The
statement below isolates the sharp negative first open case `(m,n) = (4,7)`: the two displayed
sets are unequal there.

## Conventions

* Pair coordinates are indexed by unordered pairs `{i,j}` with `i < j`. Extending them to all
  ordered pairs uses symmetry and assigns value `0` on the diagonal.
* An `m`-subset coordinate is indexed by the subtype of finsets of cardinal `m`.
* A cyclic ordering of an `m`-subset is represented by a list permutation of its sorted elements.
  Every cyclic permutation is represented this way; rotations of the same cycle occur repeatedly,
  which does not affect the minimum. The cyclic tour sum has the factor `1/2` displayed in the
  question.
* `Trop Gr(m,n)` is encoded directly as the finite part of the tropicalization of the
  Grassmannian: it is the closure of the negative-valuation image of the maximal-minor vectors
  of full-rank `m × n` matrices over valued algebraically closed fields of characteristic zero.
  This is the max-plus convention used in the tree-metric literature underlying the question.
  Since the question uses finite real coordinate vectors, matrices with a zero maximal minor are
  excluded rather than assigning an infinite coordinate. For `m = 2`, the resulting
  two-element-subset coordinates are reindexed as the increasingly ordered pair coordinates used
  as the domain of `φ^(m)`.
* The original post asks for a classification. Since a classification is not a single yes/no
  proposition, this file formalizes the most conspicuous sharp case singled out in the later
  literature, namely failure of the proposed equality in the first open case `m = 4`, `n = 7`.
-/

namespace OMA.S_mo_127627

/-- Unordered pairs of distinct indices in `{0, …, n-1}`, oriented increasingly. -/
abbrev PairIndex (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Coordinates indexed by the `m`-element subsets of `{0, …, n-1}`. -/
abbrev SubsetIndex (m n : ℕ) := {s : Finset (Fin n) // s.card = m}

/-- The full pair-coordinate space `ℝ^(n choose 2)`. -/
abbrev PairCoordinates (n : ℕ) := PairIndex n → ℝ

/-- The full `m`-subset-coordinate space `ℝ^(n choose m)`. -/
abbrev MCoordinates (m n : ℕ) := SubsetIndex m n → ℝ

/-- Reindex a two-element-subset coordinate vector as a vector on increasingly ordered pairs. -/
def pairVectorOfSubsetVector {n : ℕ} (w : MCoordinates 2 n) : PairCoordinates n :=
  fun p : PairIndex n => w ⟨{p.1.1, p.1.2}, Finset.card_pair (Fin.ne_of_lt p.2)⟩

/-- Extend symmetric pair coordinates to all ordered pairs, with zero diagonal. -/
def pairValue {n : ℕ} (X : PairCoordinates n) (i j : Fin n) : ℝ :=
  if h : i < j then X ⟨(i, j), h⟩
  else if h' : j < i then X ⟨(j, i), h'⟩
  else 0

/-- Half the length of the cyclic tour whose successive vertices are given by the list `l`. -/
noncomputable def cyclicTourHalfLength {n : ℕ} (X : PairCoordinates n) (l : List (Fin n)) : ℝ :=
  (((l.zip (l.rotate 1)).map fun uv => pairValue X uv.1 uv.2).sum) / 2

/-- The minimum of a list of real numbers, with `0` as the irrelevant empty-list fallback. -/
noncomputable def listMin : List ℝ → ℝ
  | [] => 0
  | x :: xs => xs.foldl (fun a b => min a b) x

/-- A canonically ordered list of the elements of a finite index set. -/
def subsetVertices {n : ℕ} (s : Finset (Fin n)) : List (Fin n) :=
  s.sort (· ≤ ·)

/-- The higher dissimilarity weight of one finite index set: the minimum, over all cyclic
orderings, of half the corresponding cyclic tour length. -/
noncomputable def subtreeWeight {n : ℕ} (X : PairCoordinates n) (s : Finset (Fin n)) : ℝ :=
  listMin (((subsetVertices s).permutations).map fun l => cyclicTourHalfLength X l)

/-- The higher dissimilarity map `φ^(m)` on pair-coordinate space. -/
noncomputable def dissimilarityMap (m n : ℕ) (X : PairCoordinates n) : MCoordinates m n :=
  fun s => subtreeWeight X s.1

/-- Convert a finite additive valuation to the corresponding max-plus tropical coordinate.
The fallback at the infinite value `⊤` is irrelevant in the finite part used below. -/
noncomputable def negativeValuationCoordinate (x : WithTop ℝ) : ℝ :=
  -(x.untopD 0)

/-- The maximal minor of an `m × n` matrix selected by an `m`-element column set, in increasing
column order. -/
def maximalMinor {m n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin m) (Fin n) K) (s : SubsetIndex m n) : K :=
  (A.submatrix (fun i : Fin m => i)
    (fun i : Fin m => (s.1.orderEmbOfFin s.2) i)).det

/-- Membership in the finite part of the tropical Grassmannian: coordinates come from the
negative additive valuations of the maximal minors of a full-rank matrix over a valued
algebraically closed field of characteristic zero. -/
def InTropicalGrassmannian (m n : ℕ) (w : MCoordinates m n) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : CharZero K)
    (v : AddValuation K (WithTop ℝ)) (A : Matrix (Fin m) (Fin n) K),
      A.rank = m ∧
        ∀ s : SubsetIndex m n,
          maximalMinor A s ≠ 0 ∧
            w s = negativeValuationCoordinate (v (maximalMinor A s))

/-- The finite part of the tropical Grassmannian in `m`-subset Plücker coordinates. -/
noncomputable def tropicalGrassmannian (m n : ℕ) : Set (MCoordinates m n) :=
  closure {w | InTropicalGrassmannian m n w}

/-- The image of `Trop Gr(2,n)` under the higher dissimilarity map. -/
noncomputable def dissimilarityImageOfTreeSpace (m n : ℕ) : Set (MCoordinates m n) :=
  (dissimilarityMap m n) ''
    ((pairVectorOfSubsetVector (n := n)) '' (tropicalGrassmannian 2 n))

/-- The set equality asked about in the MathOverflow post. -/
def DissimilarityGrassmannianEquality (m n : ℕ) : Prop :=
  dissimilarityImageOfTreeSpace m n =
    tropicalGrassmannian m n ∩ Set.range (dissimilarityMap m n)

/-- In the first open case, `(m,n) = (4,7)`, the two sides of the proposed equality are not
equal. -/
theorem main : ¬ DissimilarityGrassmannianEquality 4 7 := by
  sorry

end OMA.S_mo_127627
