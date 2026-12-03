import Mathlib

/-!
# How many ways can one cover $\mathbb Q_p$ with the images of polynomials?

Source: https://mathoverflow.net/questions/112458
Credit: @zaileron
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @zaileron.

The post calls a finite set of polynomials over a field `K` a cover of `K` if the union of
their images (as functions `K → K`) is all of `K`, and a minimal cover if moreover no proper
subset is a cover. It observes that if `S` is a set of coset representatives of
`ℚ_p^× / (ℚ_p^×)^n`, then `{s x^n | s ∈ S}` is a minimal cover of `ℚ_p`, and asks:
is this the only kind of minimal cover of `ℚ_p`, up to translation and other obvious changes?

`main` states the affirmative answer, for every prime `p`: every minimal cover `C` of `ℚ_p`
has the form `{s x^n | s ∈ S}` for some `n ≥ 1` and some set `S` of coset representatives of
`ℚ_p^× / (ℚ_p^×)^n`, up to obvious changes. The obvious changes are read as generously as
possible: each member may be changed separately by an affine substitution `x ↦ α x + β`
(`α ≠ 0`) and an affine map `y ↦ γ y + δ` on the values (`γ ≠ 0`), with different `α, β, γ, δ`
for different members. So `C` has this form when every member of `C` is such a change of some
`s x^n` with `s ∈ S`, and every `s x^n` with `s ∈ S` has such a change in `C`. The case `n = 1`
(a single linear polynomial) is allowed. `ℚ_p` has no nontrivial field automorphisms, so no
other change is added. Coset representatives: the elements of `S` are nonzero, and every
nonzero `y` equals `s * z ^ n` with `z ≠ 0` for exactly one `s ∈ S`.

The post's broader request, to classify all minimal covers, is not a yes or no claim and is
not formalized; only its concrete question above is.
-/

namespace OMA.S_mo_112458

open Polynomial

/-- A finite set of polynomials covers `K` if the union of their images is `K`. -/
def IsCover (K : Type*) [Field K] (C : Finset K[X]) : Prop :=
  ∀ y : K, ∃ f ∈ C, ∃ x : K, f.eval x = y

/-- A minimal cover: a cover none of whose proper subsets is a cover. -/
def IsMinimalCover (K : Type*) [Field K] (C : Finset K[X]) : Prop :=
  IsCover K C ∧ ∀ D ⊂ C, ¬ IsCover K D

/-- `S` is a set of coset representatives of `ℚ_p^× / (ℚ_p^×)^n`. -/
def IsCosetReps (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset ℚ_[p]) : Prop :=
  (∀ s ∈ S, s ≠ 0) ∧
    ∀ y : ℚ_[p], y ≠ 0 → ∃! s : ℚ_[p], s ∈ S ∧ ∃ z : ℚ_[p], z ≠ 0 ∧ y = s * z ^ n

/-- `f` arises from `g` by an obvious change: `f(x) = γ g(α x + β) + δ` with `α, γ ≠ 0`. -/
def IsObviousChange (p : ℕ) [Fact p.Prime] (f g : ℚ_[p][X]) : Prop :=
  ∃ α β γ δ : ℚ_[p], α ≠ 0 ∧ γ ≠ 0 ∧ f = C γ * g.comp (C α * X + C β) + C δ

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (Cv : Finset ℚ_[p][X]), IsMinimalCover ℚ_[p] Cv →
      ∃ n : ℕ, 1 ≤ n ∧ ∃ S : Finset ℚ_[p], IsCosetReps p n S ∧
        (∀ f ∈ Cv, ∃ s ∈ S, IsObviousChange p f (C s * X ^ n)) ∧
        (∀ s ∈ S, ∃ f ∈ Cv, IsObviousChange p f (C s * X ^ n)) := by
  sorry

end OMA.S_mo_112458
