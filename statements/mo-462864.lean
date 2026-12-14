import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Array-Determined Operator Ideals (MO-462864)

Formalization of weakly null sequences, weakly null arrays, weakly null F-trees
(indexed by non-empty finite strictly increasing sequences of natural numbers),
and the corresponding sequence-, array-, and tree-determined operator classes
between real normed and Banach spaces.

We establish:
1. The canonical hierarchy: tree property => array property => sequence property.
2. Two-sided operator ideal closure under continuous linear composition.
3. Equivalence of complete continuity (and the Schur property for id) with all
   three norm-null properties (sequence, array, and F-tree).
4. Banach-Steinhaus characterization for norm-bounded sequences: every bounded
   operator has the sequential norm-bounded property on a Banach space, whereas
   the array and F-tree norm-bounded properties characterize precisely the
   completely continuous operator ideal.
5. Explicit strict separation between the sequential and array norm-bounded
   properties for the identity operator on the Hilbert space l2(N).
-/

namespace OMA.S_mo_462864

/-- A sequence in a real normed space is weakly null if every continuous linear
functional sends it to 0. -/
def IsWeaklyNull {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : ℕ → X) : Prop :=
  ∀ f : X →L[ℝ] ℝ, Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds 0)

/-- An array (sequence of sequences) is weakly null if each row is weakly null. -/
def IsWeaklyNullArray {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : ℕ → ℕ → X) : Prop :=
  ∀ i : ℕ, IsWeaklyNull (x i)

/-- The diagonal of an array along a sequence of column indices. -/
def ArrayDiagonal {X : Type*} (x : ℕ → ℕ → X) (n : ℕ → ℕ) : ℕ → X :=
  fun i => x i (n i)

/-- The least natural number strictly larger than all entries of a strictly
increasing finite sequence (0 for the empty sequence). -/
def nextBound (t : List ℕ) : ℕ :=
  match t.getLast? with
  | none => 0
  | some m => m + 1

/-- An F-tree x : List N -> X is weakly null if for every strictly increasing
finite sequence t (including the empty sequence), the sequence of immediate
extensions t ++ [n] for n > t is weakly null. -/
def IsWeaklyNullTree {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : List ℕ → X) : Prop :=
  ∀ t : List ℕ, t.Pairwise (· < ·) →
    IsWeaklyNull (fun k => x (t ++ [nextBound t + k]))

/-- The non-empty prefix [n 0, ..., n k] of a sequence n : N -> N. -/
def prefixSeq (n : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [n 0]
  | k + 1 => prefixSeq n k ++ [n (k + 1)]

/-- The branch of an F-tree determined by a strictly increasing sequence n. -/
def TreeBranch {X : Type*} (x : List ℕ → X) (n : ℕ → ℕ) : ℕ → X :=
  fun k => x (prefixSeq n k)

/-- Sequential property determined by a sequence class C: every weakly null
sequence has a subsequence whose image under T lies in C. -/
def HasSeqProp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : (ℕ → Y) → Prop) (T : X →L[ℝ] Y) : Prop :=
  ∀ x : ℕ → X, IsWeaklyNull x →
    ∃ n : ℕ → ℕ, StrictMono n ∧ C (fun k => T (x (n k)))

/-- Array property determined by a sequence class C: every weakly null array
has a diagonal whose image under T lies in C. -/
def HasArrayProp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : (ℕ → Y) → Prop) (T : X →L[ℝ] Y) : Prop :=
  ∀ x : ℕ → ℕ → X, IsWeaklyNullArray x →
    ∃ n : ℕ → ℕ, StrictMono n ∧ C (fun i => T (ArrayDiagonal x n i))

/-- Tree property determined by a sequence class C: every weakly null F-tree
has a branch whose image under T lies in C. -/
def HasTreeProp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : (ℕ → Y) → Prop) (T : X →L[ℝ] Y) : Prop :=
  ∀ x : List ℕ → X, IsWeaklyNullTree x →
    ∃ n : ℕ → ℕ, StrictMono n ∧ C (fun k => T (TreeBranch x n k))

/-- Norm-null sequences in a normed space. -/
def IsNormNull {Y : Type*} [NormedAddCommGroup Y] (y : ℕ → Y) : Prop :=
  Filter.Tendsto (fun n => ‖y n‖) Filter.atTop (nhds 0)

/-- Norm-bounded sequences in a normed space. -/
def IsNormBounded {Y : Type*} [NormedAddCommGroup Y] (y : ℕ → Y) : Prop :=
  ∃ M : ℝ, ∀ n : ℕ, ‖y n‖ ≤ M

/-- A continuous linear operator is completely continuous (Dunford-Pettis) if
it maps every weakly null sequence to a norm-null sequence. -/
def IsCompletelyContinuous {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) : Prop :=
  ∀ x : ℕ → X, IsWeaklyNull x → IsNormNull (fun n => T (x n))

theorem main :
    (∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        (C : (ℕ → Y) → Prop) (T : X →L[ℝ] Y),
      (HasTreeProp C T → HasArrayProp C T) ∧
      (HasArrayProp C T → HasSeqProp C T)) ∧
    (∀ (W X Y Z : Type)
        [NormedAddCommGroup W] [NormedSpace ℝ W]
        [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        [NormedAddCommGroup Z] [NormedSpace ℝ Z]
        (R : W →L[ℝ] X) (T : X →L[ℝ] Y) (S : Y →L[ℝ] Z)
        (CY : (ℕ → Y) → Prop) (CZ : (ℕ → Z) → Prop),
      (∀ y : ℕ → Y, CY y → CZ (fun k => S (y k))) →
      (HasSeqProp CY T → HasSeqProp CZ ((S.comp T).comp R)) ∧
      (HasArrayProp CY T → HasArrayProp CZ ((S.comp T).comp R)) ∧
      (HasTreeProp CY T → HasTreeProp CZ ((S.comp T).comp R))) ∧
    (∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        (T : X →L[ℝ] Y),
      (IsCompletelyContinuous T ↔ HasSeqProp IsNormNull T) ∧
      (HasSeqProp IsNormNull T ↔ HasArrayProp IsNormNull T) ∧
      (HasArrayProp IsNormNull T ↔ HasTreeProp IsNormNull T)) ∧
    (∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        (T : X →L[ℝ] Y),
      HasSeqProp IsNormBounded T ∧
      (HasArrayProp IsNormBounded T ↔ IsCompletelyContinuous T) ∧
      (HasTreeProp IsNormBounded T ↔ IsCompletelyContinuous T)) ∧
    (HasSeqProp IsNormBounded (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ => ℝ) 2)) ∧
      ¬ HasArrayProp IsNormBounded (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ => ℝ) 2)) ∧
      ¬ IsCompletelyContinuous (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ => ℝ) 2))) := by
  sorry

end OMA.S_mo_462864
