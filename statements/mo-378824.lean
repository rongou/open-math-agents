import Mathlib

namespace OMA.S_mo_378824

/-- The weakest topology on `ℤ` making every character `n ↦ z ^ n` (`z ∈ A`) continuous. -/
noncomputable def bohrTop (A : Set Circle) : TopologicalSpace ℤ :=
  ⨅ z ∈ A, TopologicalSpace.induced (fun n : ℤ => (z : Circle) ^ n) inferInstance

/-- The difference set `I - I = {x - y | x, y ∈ I}`. -/
def diffSet (I : Set ℤ) : Set ℤ :=
  { d : ℤ | ∃ x ∈ I, ∃ y ∈ I, d = x - y }

/-- A subset `S ⊆ ℤ` contains a non-trivial convergent sequence in `(ℤ, τ_A)` if there is
an injective sequence in `S` converging to some point of `ℤ` in `τ_A`. -/
def HasNontrivialConvSeq (A : Set Circle) (S : Set ℤ) : Prop :=
  ∃ (f : ℕ → ℤ) (a : ℤ),
    Function.Injective f ∧
    (∀ n, f n ∈ S) ∧
    @Filter.Tendsto ℕ ℤ f Filter.atTop (@nhds ℤ (bohrTop A) a)

/-- A family `F ⊆ P(ℕ)` is a splitting family if every infinite subset of `ℕ` is split
into two infinite pieces by some member of `F`. -/
def IsSplittingFamily (F : Set (Set ℕ)) : Prop :=
  ∀ X : Set ℕ, X.Infinite → ∃ S ∈ F, (X ∩ S).Infinite ∧ (X \ S).Infinite

/-- The splitting number `𝔰`. -/
noncomputable def splittingNumber : Cardinal :=
  sInf { c : Cardinal | ∃ F : Set (Set ℕ), IsSplittingFamily F ∧ Cardinal.mk F = c }

/-- The cardinal `𝔰_-(ℤ)`: smallest cardinality of `A ⊆ 𝕋` for which there exists an infinite
`I ⊆ ℤ` such that `I - I` contains no non-trivial convergent sequence in `(ℤ, τ_A)`. -/
noncomputable def sMinusZ : Cardinal :=
  sInf { c : Cardinal | ∃ (A : Set Circle) (I : Set ℤ),
    I.Infinite ∧ ¬ HasNontrivialConvSeq A (diffSet I) ∧ Cardinal.mk A = c }

/-- The cardinal `𝔰(ℤ)`: smallest cardinality of `A ⊆ 𝕋` such that `(ℤ, τ_A)` contains
no non-trivial convergent sequence. -/
noncomputable def sZ : Cardinal :=
  sInf { c : Cardinal | ∃ A : Set Circle,
    ¬ HasNontrivialConvSeq A Set.univ ∧ Cardinal.mk A = c }

/-- The fundamental inequality `𝔰 ≤ 𝔰_-(ℤ) ≤ 𝔰(ℤ)`. -/
theorem main : splittingNumber ≤ sMinusZ ∧ sMinusZ ≤ sZ := by
  sorry

end OMA.S_mo_378824
