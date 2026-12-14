import Mathlib

/-!
# Excursion decomposition of random walk on a tree

Source: https://mathoverflow.net/questions/275970
Asker: Tobias Johnson
Credit: @evnsnclr

Insert conditionally independent batches of excursions at the successive vertices of a
uniform nonbacktracking walk from `v₀` on an infinite `(d + 1)`-regular tree. With the
geometric batch sizes and excursion laws in the question, the resulting walk is a simple
random walk from `v₀`.

The first bullet specifies a geometric law on the nonnegative integers with parameter
`(d - 1) / d`. A geometric law on this support gives mass `p * (1 - p)^k` to `k`,
so the indicated parameter requires `d ≥ 2`. The second bullet uses `p = d / (d + 1)`.
The sentence defining the excursion makes the next step toward its base the adjacent
vertex at smaller graph distance. The excursion ends on its first return, and the
list representing it starts with the first step and includes the return vertex.
This is the concatenation convention spelled out in Appendix A of the paper linked
in the update. The two bullets sample each first step uniformly from the specified
neighbors, including the next spine vertex among the eligible choices. Conditional
on the spine, each batch has its own independent geometric count and the excursions
have product law given that count, as in the proposition linked in the update.

The last mathematical sentence asserts that the concatenated walk has the simple
random walk law. The statement expresses this on every finite prefix of `n` steps.
The first `n` batches and the first `n + 1` spine vertices suffice, since even an
empty batch is followed by a step to the next spine vertex. The sum marginalizes
over the entire contents of those batches, including any excursion extending beyond
the tested prefix.

Settled by Proposition A.1 of Hoffman, Johnson, and Junge, as noted in the update.
https://arxiv.org/html/1710.05884#Thmtheorem35

Not stated here: the request for earlier appearances of the decomposition is bibliographic.

Numerical controls used exact rational arithmetic on the rooted models of the infinite
regular trees with `d = 2` and `d = 3`. By the memoryless geometric law, at a spine
vertex the simulation either advances the spine or starts another excursion. It
summed over these hidden choices and compared each nearest-neighbor prefix of
zero through six steps with its simple random walk probability `(d + 1)⁻ⁿ`.
All 1093 prefixes for `d = 2` and all 5461 for `d = 3` matched.
-/

namespace OMA.S_mo_275970

open scoped BigOperators ENNReal
open scoped Classical

variable {V : Type*}

/-- Uniform move from `v`, with the preceding spine vertex excluded when supplied. -/
noncomputable def forwardMass (T : SimpleGraph V) (d : ℕ)
    (previous : Option V) (v u : V) : ℝ≥0∞ :=
  if T.Adj v u ∧ some u ≠ previous then
    match previous with
    | none => ((d : ℝ≥0∞) + 1)⁻¹
    | some _ => (d : ℝ≥0∞)⁻¹
  else 0

/-- Probability of the remaining excursion vertices, starting at `v`. -/
noncomputable def returnMass (T : SimpleGraph V) (d : ℕ) (base : V) :
    V → List V → ℝ≥0∞
  | v, [] => if v = base then 1 else 0
  | v, u :: rest =>
      if v ≠ base ∧ T.Adj v u then
        (if T.dist u base < T.dist v base then
          (d : ℝ≥0∞) / ((d : ℝ≥0∞) + 1)
        else ((d : ℝ≥0∞) * ((d : ℝ≥0∞) + 1))⁻¹) *
          returnMass T d base u rest
      else 0

/-- Probability of a single excursion, including the random choice of its first step. -/
noncomputable def excursionMass (T : SimpleGraph V) (d : ℕ)
    (previous : Option V) (base : V) : List V → ℝ≥0∞
  | [] => 0
  | u :: rest => forwardMass T d previous base u * returnMass T d base u rest

/-- Conditional mass of an ordered batch given its position on the spine. -/
noncomputable def batchMass (T : SimpleGraph V) (d : ℕ)
    (previous : Option V) (base : V) (batch : List (List V)) : ℝ≥0∞ :=
  let stop : ℝ≥0∞ := match previous with
    | none => ((d : ℝ≥0∞) - 1) / (d : ℝ≥0∞)
    | some _ => (d : ℝ≥0∞) / ((d : ℝ≥0∞) + 1)
  let repeatProbability : ℝ≥0∞ := match previous with
    | none => (d : ℝ≥0∞)⁻¹
    | some _ => ((d : ℝ≥0∞) + 1)⁻¹
  stop * repeatProbability ^ batch.length *
    (batch.map (excursionMass T d previous base)).prod

def previousVertex {n : ℕ} (x : Fin (n + 1) → V) (j : Fin (n + 1)) : Option V :=
  if j.val = 0 then none
  else some (x ⟨j.val - 1, (Nat.sub_le _ _).trans_lt j.isLt⟩)

/-- Joint mass of a spine prefix and the batches preceding its consecutive steps. -/
noncomputable def decompositionMass (T : SimpleGraph V) (d : ℕ) (v₀ : V) {n : ℕ}
    (x : Fin (n + 1) → V) (batches : Fin n → List (List V)) : ℝ≥0∞ :=
  if x 0 = v₀ then
    ∏ j : Fin n,
      forwardMass T d (previousVertex x j.castSucc) (x j.castSucc) (x j.succ) *
        batchMass T d (previousVertex x j.castSucc) (x j.castSucc) (batches j)
  else 0

/-- Concatenate the excursions and spine steps, sharing vertices at the joins. -/
def concatenate {n : ℕ} (x : Fin (n + 1) → V)
    (batches : Fin n → List (List V)) : List V :=
  (List.ofFn (fun j : Fin n => x j.castSucc :: (batches j).flatten)).flatten ++
    [x (Fin.last n)]

noncomputable def decomposedPrefixMass (T : SimpleGraph V) (d : ℕ) (v₀ : V)
    {n : ℕ} (y : Fin (n + 1) → V) : ℝ≥0∞ :=
  ∑' sample : (Fin (n + 1) → V) × (Fin n → List (List V)),
    if (concatenate sample.1 sample.2).take (n + 1) = List.ofFn y then
      decompositionMass T d v₀ sample.1 sample.2
    else 0

/-- Cylinder probability for simple random walk from `v₀`. -/
noncomputable def simplePrefixMass (T : SimpleGraph V) (d : ℕ) (v₀ : V)
    {n : ℕ} (y : Fin (n + 1) → V) : ℝ≥0∞ :=
  if y 0 = v₀ ∧ (∀ j : Fin n, T.Adj (y j.castSucc) (y j.succ)) then
    ((d : ℝ≥0∞) + 1)⁻¹ ^ n
  else 0

theorem main :
    ∀ {V : Type*} [Infinite V] (T : SimpleGraph V) [T.LocallyFinite] (d : ℕ),
      2 ≤ d → T.IsTree → T.IsRegularOfDegree (d + 1) →
      ∀ (v₀ : V) (n : ℕ) (y : Fin (n + 1) → V),
        decomposedPrefixMass T d v₀ y = simplePrefixMass T d v₀ y := by
  sorry

end OMA.S_mo_275970
