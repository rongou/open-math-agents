import Mathlib

/-!
# Composition of conditional expectations for a product measure

Source: https://arxiv.org/abs/2105.06043, Lemma 2.2 (Kenichi Bannai and Makiko Sasada,
"A Decomposition Theorem of Varadhan Type for Closed Co-local Forms")

Let `S` be a finite set of states and `ν` a probability measure on `S` with `ν({s}) > 0` for
every `s`, and let `μ = ν^{⊗X}` be the product measure. For a finite set of sites `Λ` and
`Λ' ⊆ Λ`, the conditional expectation `π^{Λ'} f = E_μ[f | ℱ_{Λ'}]` of a function `f` on `S^Λ` is
the function on `S^{Λ'}` given, for the product measure, by
`π^{Λ'} f (η') = ∑_{η ∈ S^Λ, pr_{Λ'}(η) = η'} f(η) ∏_{x ∈ Λ \ Λ'} ν(η_x)`.
Lemma 2.2: for all `Λ', Λ'' ⊆ Λ` and every `f : S^Λ → ℝ`,
`π^{Λ'}(π^{Λ''} f) = π^{Λ' ∩ Λ''} f`.

Modelling notes.
* The finite set `Λ` is a finite type `Λ`, configurations are `η : Λ → S`, and `Λ'`, `Λ''` are
  finsets of `Λ`. Only the sites in `Λ` matter for the lemma, so the ambient locale `X` is not
  needed.
* As in the paper, a function on `S^{Λ'}` is viewed as a function on `S^Λ` by pullback along
  the restriction `pr_{Λ'}`. Accordingly `condExp ν Λ' f` is a function on `Λ → S` that only
  depends on the coordinates in `Λ'`, namely the pullback of the paper's `π^{Λ'} f`. Pullback
  is injective, so the equality below is exactly the paper's equality in `C(S^{Λ'})`.
* `condExp` is the paper's explicit product-measure formula for formula (2), stated in the
  proof of Lemma 2.2.
-/

namespace OMA.S_arxiv_2105_06043

open Finset

/-- The conditional expectation `π^{Λ'} f = E_μ[f | ℱ_{Λ'}]` for the product measure
`μ = ν^{⊗Λ}`, pulled back to `Λ → S`: the sum of `f(ξ) ∏_{x ∉ Λ'} ν(ξ_x)` over all
configurations `ξ` that agree with `η` on `Λ'`. -/
noncomputable def condExp {S Λ : Type*} [Fintype S] [DecidableEq S] [Fintype Λ] [DecidableEq Λ]
    (ν : S → ℝ) (Λ' : Finset Λ) (f : (Λ → S) → ℝ) (η : Λ → S) : ℝ :=
  ∑ ξ ∈ univ.filter (fun ξ : Λ → S => ∀ x ∈ Λ', ξ x = η x), f ξ * ∏ x ∈ Λ'ᶜ, ν (ξ x)

/-- Lemma 2.2: for a probability measure `ν` on the finite set `S` with full support, and the
product measure `ν^{⊗Λ}`, `π^{Λ'} (π^{Λ''} f) = π^{Λ' ∩ Λ''} f` for all `Λ', Λ'' ⊆ Λ`. -/
theorem main : ∀ (S Λ : Type) [Fintype S] [DecidableEq S] [Fintype Λ] [DecidableEq Λ]
    (ν : S → ℝ), (∀ s, 0 < ν s) → ∑ s, ν s = 1 →
    ∀ (Λ' Λ'' : Finset Λ) (f : (Λ → S) → ℝ),
      condExp ν Λ' (condExp ν Λ'' f) = condExp ν (Λ' ∩ Λ'') f := by
  sorry

end OMA.S_arxiv_2105_06043
