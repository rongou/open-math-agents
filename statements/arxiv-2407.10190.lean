import Mathlib

/-!
# Right multiples of powers of omega and the last exponent of the Cantor normal form

Source: https://arxiv.org/abs/2407.10190, Lemma 3.3 and Corollary 3.4 (Lev D. Beklemishev and
Yunsong Wang, "Periodic frames")

The paper calls an ordinal α a (right) multiple of β if α = β · γ for some γ > 0, and writes
ℓ(α) = δ when α = γ + ω^δ for some γ, so that ℓ(α) is the last (smallest) exponent of the Cantor
normal form of α.

* Lemma 3.3: the multiples of ω^β are precisely the ordinals α with ℓ(α) ≥ β.
* Corollary 3.4: α₁ + α₂ is a multiple of ω^β if and only if α₂ is a multiple of ω^β.

Modelling notes. Ordinals are Mathlib's `Ordinal`, in an arbitrary universe. The condition
ℓ(α) ≥ β is rendered as: α = γ + ω^δ for some γ and some δ ≥ β; the exponent δ in such a
decomposition is unique, and a decomposition exists exactly when α > 0. The paper also sets
ℓ(0) = 0, but 0 is not a multiple of anything in the paper's sense (γ > 0 is required), so the
lemma is read for α > 0; with the rendering above both sides fail at α = 0 and no hypothesis on α
is needed. Corollary 3.4 is stated for α₂ > 0, the case in which the last exponent of α₁ + α₂ is
that of α₂ (for α₂ = 0 the right side is false while the left side may hold). These are auxiliary
results of the paper on ordinal arithmetic, used in its study of ultimately periodic words; the
paper has no open question that is being stated here.
-/

namespace OMA.S_arxiv_2407_10190

open Ordinal

universe u

/-- `IsMultiple α β`: the ordinal `α` is a (right) multiple of `β`, that is `α = β * γ` for some
`γ > 0`. -/
def IsMultiple (α β : Ordinal.{u}) : Prop :=
  ∃ γ : Ordinal.{u}, 0 < γ ∧ α = β * γ

theorem main :
    (∀ α β : Ordinal.{u},
      IsMultiple α (ω ^ β) ↔ ∃ γ δ : Ordinal.{u}, α = γ + ω ^ δ ∧ β ≤ δ) ∧
    (∀ α₁ α₂ β : Ordinal.{u}, 0 < α₂ →
      (IsMultiple (α₁ + α₂) (ω ^ β) ↔ IsMultiple α₂ (ω ^ β))) := by
  sorry

end OMA.S_arxiv_2407_10190
