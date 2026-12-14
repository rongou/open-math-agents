import Mathlib

/-!
# Is there a $\Sigma^0_3$-complete ideal on $\omega$?

Source: https://mathoverflow.net/questions/207997
Credit: @lwcfr

The question. Kechris, "Classical Descriptive Set Theory", Ch. 23, claims that for every
`ξ ≥ 3` there is a `Σ⁰_ξ`-complete ideal on `ω`. The asker cannot see why their candidate
construction works and asks, in the title, whether there is a `Σ⁰₃`-complete ideal on `ω`
(and for a construction). This file states the title question for `ξ = 3`.

Reading choices.
* Subsets of `ω = ℕ` are identified with points of the Cantor space `ℕ → Bool`
  (`x ↦ {n | x n = true}`), which is how `P(ω)` is topologized in Kechris; so a family
  `I ⊆ P(ℕ)` is coded by `codeSet I = {x : ℕ → Bool | {n | x n = true} ∈ I}`.
* Finite Borel classes on a topological space: `Σ⁰₁` = open sets, and
  `Σ⁰_{n+1}` = countable unions of complements of `Σ⁰_n` sets (`Π⁰_n = ¬Σ⁰_n`).
* `Σ⁰₃`-complete (Kechris 22.9): the set is `Σ⁰₃`, and every `Σ⁰₃` subset `B` of a
  zero-dimensional Polish space `X` is a continuous preimage of it. We quantify only over the
  Baire space `X = ℕ → ℕ`. This is equivalent: every zero-dimensional Polish space is
  homeomorphic to a closed subset `F` of `ℕ → ℕ` (Kechris 7.8), there is a continuous retraction
  of `ℕ → ℕ` onto a nonempty closed `F` (Kechris 2.8), and composing with it turns a reduction
  of `r⁻¹(B)` (a `Σ⁰₃` set) into a reduction of `B`.
* Ideal on `ℕ`: contains every finite set, is closed under subsets and under finite unions,
  and is proper (`ℕ ∉ I`). This is the usual convention for ideals on `ω` in this part of
  Kechris (e.g. `Fin` is the `Σ⁰₂`-complete ideal). Requiring these extra properties only makes
  the existence claim stronger.
-/

namespace OMA.S_mo_207997

open Set

/-- The finite Borel class `Σ⁰_(n+1)` on a topological space `X`:
`sigma0 X 0` is `Σ⁰₁` (open sets), and `sigma0 X (n+1)` consists of countable unions of
complements of sets in `sigma0 X n`. So `sigma0 X 2` is `Σ⁰₃`. -/
def sigma0 (X : Type*) [TopologicalSpace X] : ℕ → Set (Set X)
  | 0 => {U | IsOpen U}
  | n + 1 => {A | ∃ B : ℕ → Set X, (∀ i, B i ∈ sigma0 X n) ∧ A = ⋃ i, (B i)ᶜ}

/-- `Σ⁰₃` sets of `X`. -/
def Sigma03 (X : Type*) [TopologicalSpace X] : Set (Set X) := sigma0 X 2

/-- `A ⊆ Y` is `Σ⁰₃`-complete (Kechris 22.9): it is `Σ⁰₃`, and every `Σ⁰₃` subset of the
Baire space `ℕ → ℕ` is a continuous preimage of `A`. -/
def IsSigma03Complete {Y : Type*} [TopologicalSpace Y] (A : Set Y) : Prop :=
  A ∈ Sigma03 Y ∧
    ∀ B : Set (ℕ → ℕ), B ∈ Sigma03 (ℕ → ℕ) →
      ∃ f : (ℕ → ℕ) → Y, Continuous f ∧ B = f ⁻¹' A

/-- An ideal on `ℕ` (containing all finite sets, and proper). -/
def IsIdealOnNat (I : Set (Set ℕ)) : Prop :=
  (∀ s : Set ℕ, s.Finite → s ∈ I) ∧
  (∀ s t : Set ℕ, s ⊆ t → t ∈ I → s ∈ I) ∧
  (∀ s t : Set ℕ, s ∈ I → t ∈ I → s ∪ t ∈ I) ∧
  (univ : Set ℕ) ∉ I

/-- A family of subsets of `ℕ`, viewed as a subset of the Cantor space `ℕ → Bool`. -/
def codeSet (I : Set (Set ℕ)) : Set (ℕ → Bool) :=
  {x | {n | x n = true} ∈ I}

/-- There is a `Σ⁰₃`-complete ideal on `ω`. -/
theorem main : ∃ I : Set (Set ℕ), IsIdealOnNat I ∧ IsSigma03Complete (codeSet I) := by
  sorry

end OMA.S_mo_207997
