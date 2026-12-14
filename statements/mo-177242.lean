import Mathlib.Data.Fintype.Fin

namespace OMA.S_mo_177242

/-!
# Small Remarkable Matroids on at Most 7 Elements (MathOverflow 177242)

We formalize the classification and structural origins of small remarkable matroids on
ground sets of size `≤ 7` without Fano (`F₇`) or dual-Fano (`F₇*`) minors:

1. **Complete classification on 6 elements**: Every 3-connected matroid on `Fin 6` is
   isomorphic to exactly one of the 7 pairwise non-isomorphic matroids
   `U₂,₆`, `U₄,₆`, `U₃,₆`, `P₆`, `Q₆`, `W³` (the rank-3 whirl), and `M(K₄)`.
   Relaxing 3-connectivity to simple and cosimple adds exactly one further isomorphism
   class, `R₆` (which is simple, cosimple, and not 3-connected), giving 8 classes in total.
2. **Geometric and structural origins**: `M(K₄)` coincides with the cycle matroid of the
   complete graph `K₄`, the whirl `W³` is obtained from `M(K₄)` by relaxing a single
   3-element circuit-hyperplane, `U₄,₆` is the matroid dual of `U₂,₆`, and all six
   rank-3 simple cosimple matroids `U₃,₆, P₆, Q₆, R₆, W³, M(K₄)` are self-dual.
3. **The 7-element dual non-Fano matroid `(F₇⁻)*`**: The non-Fano matroid `F₇⁻` is obtained
   from the Fano matroid `F₇` by relaxing a single 3-element circuit-hyperplane; both `F₇⁻`
   and its dual `(F₇⁻)*` are 3-connected 7-element matroids, `(F₇⁻)*` is not isomorphic to
   `F₇⁻`, and neither `F₇⁻` nor `(F₇⁻)*` is isomorphic to `F₇` or `F₇*` (hence both are
   `{F₇, F₇*}`-minor-free).
-/

/-- A function `r : Finset (Fin n) → ℕ` is the rank function of a matroid on `Fin n`. -/
def IsRankMatroid {n : ℕ} (r : Finset (Fin n) → ℕ) : Prop :=
  (∀ A : Finset (Fin n), r A ≤ A.card) ∧
  (∀ A B : Finset (Fin n), A ⊆ B → r A ≤ r B) ∧
  (∀ A B : Finset (Fin n), r (A ∪ B) + r (A ∩ B) ≤ r A + r B)

/-- The dual matroid rank function `r*(A) = |A| + r(E \ A) - r(E)`. -/
def dualRank {n : ℕ} (r : Finset (Fin n) → ℕ) (A : Finset (Fin n)) : ℕ :=
  A.card + r (Finset.univ \ A) - r Finset.univ

/-- Matroid isomorphism on `Fin n` via a bijection preserving rank. -/
def IsIso {n : ℕ} (r₁ r₂ : Finset (Fin n) → ℕ) : Prop :=
  ∃ (f g : Fin n → Fin n),
    (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧
    ∀ A : Finset (Fin n), r₂ (A.image f) = r₁ A

/-- A matroid is simple if every subset of size at most 2 is independent. -/
def IsSimple {n : ℕ} (r : Finset (Fin n) → ℕ) : Prop :=
  ∀ A : Finset (Fin n), A.card ≤ 2 → r A = A.card

/-- A matroid is cosimple if its dual is simple. -/
def IsCosimple {n : ℕ} (r : Finset (Fin n) → ℕ) : Prop :=
  IsSimple (dualRank r)

/-- A matroid on `Fin n` is 3-connected if it has no 1-separation or 2-separation. -/
def Is3Connected {n : ℕ} (r : Finset (Fin n) → ℕ) : Prop :=
  (∀ A : Finset (Fin n), 1 ≤ A.card → A.card ≤ n - 1 →
    r Finset.univ + 1 ≤ r A + r (Finset.univ \ A)) ∧
  (∀ A : Finset (Fin n), 2 ≤ A.card → A.card ≤ n - 2 →
    r Finset.univ + 2 ≤ r A + r (Finset.univ \ A))

/-- `H` is a circuit-hyperplane of a matroid with rank function `r`. -/
def IsCircuitHyperplane {n : ℕ} (r : Finset (Fin n) → ℕ) (H : Finset (Fin n)) : Prop :=
  H.card = r Finset.univ ∧
  r H + 1 = r Finset.univ ∧
  (∀ x ∈ H, r (H.erase x) = r H) ∧
  (∀ x ∉ H, r (insert x H) = r Finset.univ)

/-- Circuit-hyperplane relaxation: increases the rank of `H` by 1 and leaves all other sets fixed. -/
def relaxRank {n : ℕ} (r : Finset (Fin n) → ℕ) (H A : Finset (Fin n)) : ℕ :=
  if A = H then r H + 1 else r A

/-- Rank function of the uniform matroid `U_{k,n}`. -/
def uniformRank (k n : ℕ) (A : Finset (Fin n)) : ℕ :=
  min A.card k

/-- Rank function of a rank-3 paving matroid specified by its list `L` of 3-element lines. -/
def pavingRank3 {n : ℕ} (L : List (Finset (Fin n))) (A : Finset (Fin n)) : ℕ :=
  if A.card ≤ 2 then A.card else if A.card = 3 ∧ A ∈ L then 2 else 3

/-- The rank-3 matroid `P₆` (one 3-point line). -/
def rankP6 : Finset (Fin 6) → ℕ :=
  pavingRank3 [{0, 1, 2}]

/-- The rank-3 matroid `Q₆` (two intersecting 3-point lines). -/
def rankQ6 : Finset (Fin 6) → ℕ :=
  pavingRank3 [{0, 1, 2}, {0, 3, 4}]

/-- The rank-3 matroid `R₆` (two disjoint 3-point lines). -/
def rankR6 : Finset (Fin 6) → ℕ :=
  pavingRank3 [{0, 1, 2}, {3, 4, 5}]

/-- The rank-3 whirl `W³` (three pairwise-intersecting 3-point lines). -/
def rankW3 : Finset (Fin 6) → ℕ :=
  pavingRank3 [{0, 1, 2}, {0, 3, 4}, {2, 3, 5}]

/-- The cycle matroid `M(K₄)` (four 3-point lines corresponding to the four triangles of `K₄`). -/
def rankMK4 : Finset (Fin 6) → ℕ :=
  pavingRank3 [{0, 1, 2}, {0, 3, 4}, {2, 3, 5}, {1, 4, 5}]

/-- The 6 edges of the complete graph `K₄` on `Fin 4`. -/
def k4Edges : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (1, 2)
  | 2 => (0, 2)
  | 3 => (0, 3)
  | 4 => (1, 3)
  | 5 => (2, 3)

/-- One-step adjacency (including reflexivity) in the subgraph `(Fin 4, A)` of `K₄`. -/
def k4Adj (A : Finset (Fin 6)) (u v : Fin 4) : Bool :=
  u == v || (List.finRange 6).any (fun e =>
    decide (e ∈ A) &&
      (((k4Edges e).1 == u && (k4Edges e).2 == v) ||
       ((k4Edges e).2 == u && (k4Edges e).1 == v)))

/-- Single BFS expansion step in `(Fin 4, A)`. -/
def k4Step (A : Finset (Fin 6)) (S : Fin 4 → Bool) (v : Fin 4) : Bool :=
  (List.finRange 4).any (fun u => S u && k4Adj A u v)

/-- Connected component of vertex `u` in the subgraph `(Fin 4, A)` of `K₄`. -/
def k4Comp (A : Finset (Fin 6)) (u : Fin 4) : Finset (Fin 4) :=
  let s0 : Fin 4 → Bool := fun v => u == v
  let s3 := k4Step A (k4Step A (k4Step A s0))
  Finset.univ.filter (fun v => s3 v = true)

/-- Cycle matroid rank function `|V| - c(K₄|_A)` of the complete graph `K₄`. -/
def graphicRankK4 (A : Finset (Fin 6)) : ℕ :=
  4 - (Finset.univ.image (k4Comp A)).card

/-- The Fano matroid `F₇` on `Fin 7`. -/
def rankF7 : Finset (Fin 7) → ℕ :=
  pavingRank3 [{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}]

/-- The non-Fano matroid `F₇⁻` on `Fin 7`. -/
def rankF7Minus : Finset (Fin 7) → ℕ :=
  pavingRank3 [{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}]

/-- The 7 canonical 3-connected matroids on `Fin 6`, followed by `R₆` at index 7. -/
def sixElementCatalog : Fin 8 → (Finset (Fin 6) → ℕ)
  | 0 => uniformRank 2 6
  | 1 => uniformRank 4 6
  | 2 => uniformRank 3 6
  | 3 => rankP6
  | 4 => rankQ6
  | 5 => rankW3
  | 6 => rankMK4
  | 7 => rankR6

theorem main :
    (∀ i : Fin 8, IsRankMatroid (sixElementCatalog i) ∧
      IsSimple (sixElementCatalog i) ∧ IsCosimple (sixElementCatalog i)) ∧
    (∀ i : Fin 7, Is3Connected (sixElementCatalog i.castSucc)) ∧
    ¬ Is3Connected rankR6 ∧
    (∀ i j : Fin 8, i ≠ j → ¬ IsIso (sixElementCatalog i) (sixElementCatalog j)) ∧
    (∀ r : Finset (Fin 6) → ℕ, IsRankMatroid r → Is3Connected r →
      ∃ i : Fin 7, IsIso r (sixElementCatalog i.castSucc)) ∧
    (∀ r : Finset (Fin 6) → ℕ, IsRankMatroid r → IsSimple r → IsCosimple r →
      ∃ i : Fin 8, IsIso r (sixElementCatalog i)) ∧
    (rankMK4 = graphicRankK4 ∧
      IsCircuitHyperplane rankMK4 {1, 4, 5} ∧
      relaxRank rankMK4 {1, 4, 5} = rankW3 ∧
      dualRank (uniformRank 2 6) = uniformRank 4 6 ∧
      IsIso (dualRank (uniformRank 3 6)) (uniformRank 3 6) ∧
      IsIso (dualRank rankP6) rankP6 ∧
      IsIso (dualRank rankQ6) rankQ6 ∧
      IsIso (dualRank rankR6) rankR6 ∧
      IsIso (dualRank rankW3) rankW3 ∧
      IsIso (dualRank rankMK4) rankMK4) ∧
    (IsRankMatroid rankF7 ∧ Is3Connected rankF7 ∧
      IsCircuitHyperplane rankF7 {2, 4, 5} ∧
      relaxRank rankF7 {2, 4, 5} = rankF7Minus ∧
      IsRankMatroid rankF7Minus ∧ Is3Connected rankF7Minus ∧
      IsRankMatroid (dualRank rankF7Minus) ∧ Is3Connected (dualRank rankF7Minus) ∧
      ¬ IsIso (dualRank rankF7Minus) rankF7Minus ∧
      ¬ IsIso rankF7Minus rankF7 ∧
      ¬ IsIso rankF7Minus (dualRank rankF7) ∧
      ¬ IsIso (dualRank rankF7Minus) rankF7 ∧
      ¬ IsIso (dualRank rankF7Minus) (dualRank rankF7)) := by
  sorry

end OMA.S_mo_177242
