import Mathlib

/-!
# The existence of $T$-ultrafilters in ZFC

Source: https://mathoverflow.net/questions/351906 (Taras Banakh, 2020-02-04, asked on behalf of
Igor Protasov; listed on the desk as https://lefttosolve.com/p/mo-351906)

The source defines, for a family `𝔓` of partitions of `ω = ℕ`:
* a partition of `ω` is a cover of `ω` by pairwise disjoint nonempty subsets;
* a partition `𝒫` is finitary if `sup_{P ∈ 𝒫} |P|` is finite;
* an infinite `T ⊆ ω` is `𝔓`-thin if for every partition `𝒫 ∈ 𝔓` there is a finite `F ⊆ T`
  such that for every `P ∈ 𝒫` the set `P ∩ (T \ F)` has at most one point;
* a free ultrafilter `U` on `ω` is a `T`-point (a `T`-ultrafilter) if for every countable
  family `𝔓` of finitary partitions of `ω` there is a `𝔓`-thin set `T ∈ U`.

What is stated. The question the source poses (Problem 1 of the MathOverflow post) is
"Can the existence of `T`-points be proved in ZFC?". The metamathematical negative answer
(consistency of "there is no `T`-point") is not a Lean proposition, so, as usual for such
questions, `main` states the existence sentence itself: "there is a `T`-point on `ω`". A proof
of `main` answers the question yes (Lean's logic includes classical choice; strictly, its
universe hierarchy makes it somewhat stronger than ZFC, and a proof of `main` is read, as is
standard, as the intended ZFC proof). The question is open as of the source, which has no
answers or comments.

Not stated: Problem 2 of the same post (whether Kunen's OK-points are `T`-points) is a
separate question and is not part of this statement.

Conventions.
- `ω` is `ℕ`; a free ultrafilter on `ω` is an `Ultrafilter ℕ` containing no singleton
  (for an ultrafilter this is the same as containing no finite set, i.e. being non-principal).
- In the Lean code a partition (the source's `𝒫`) is named `p` and its blocks `P`, because
  `𝒫` is Mathlib's power-set notation.
- A family of partitions is a `Set (Set (Set ℕ))`; "countable family" is `Set.Countable`
  (finite families included).
- `sup_{P ∈ 𝒫} |P|` is the supremum in `ℕ∞` of `Set.encard P`; "finite" means `< ⊤`, i.e.
  every block is finite and the block sizes are bounded.
- "Finite set `F ⊆ T`" is `F.Finite ∧ F ⊆ T`; "at most one point" is `Set.Subsingleton`.
-/

namespace OMA.S_mo_351906

/-- A partition of `ω = ℕ`: a cover of `ℕ` by pairwise disjoint nonempty sets. -/
def IsPartitionOfNat (p : Set (Set ℕ)) : Prop :=
  (∀ P ∈ p, P.Nonempty) ∧
  (∀ P ∈ p, ∀ Q ∈ p, P ≠ Q → Disjoint P Q) ∧
  ⋃₀ p = Set.univ

/-- A finitary partition of `ℕ`: a partition whose supremum of block sizes is finite. -/
def IsFinitaryPartition (p : Set (Set ℕ)) : Prop :=
  IsPartitionOfNat p ∧ (⨆ P ∈ p, P.encard) < ⊤

/-- `T` is `𝔓`-thin: `T` is infinite, and for every partition `p ∈ 𝔓` there is a finite
`F ⊆ T` such that every block `P ∈ p` meets `T \ F` in at most one point. -/
def IsThin (𝔓 : Set (Set (Set ℕ))) (T : Set ℕ) : Prop :=
  T.Infinite ∧
    ∀ p ∈ 𝔓, ∃ F : Set ℕ, F.Finite ∧ F ⊆ T ∧ ∀ P ∈ p, (P ∩ (T \ F)).Subsingleton

/-- `U` is a `T`-point (a `T`-ultrafilter): `U` is a free ultrafilter on `ℕ`, and for every
countable family `𝔓` of finitary partitions of `ℕ` there is a `𝔓`-thin set `T ∈ U`. -/
def IsTPoint (U : Ultrafilter ℕ) : Prop :=
  (∀ n : ℕ, ({n} : Set ℕ) ∉ U) ∧
    ∀ 𝔓 : Set (Set (Set ℕ)), 𝔓.Countable → (∀ p ∈ 𝔓, IsFinitaryPartition p) →
      ∃ T : Set ℕ, T ∈ U ∧ IsThin 𝔓 T

/-- There exists a `T`-ultrafilter on `ω` (Problem 1 of the source, positive answer). -/
theorem main : ∃ U : Ultrafilter ℕ, IsTPoint U := by
  sorry

end OMA.S_mo_351906
