import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finite.Defs

/-!
# MathOverflow 218650: Maximum relator length in Dehn presentations and hyperbolicity bounds

Formalizes the two core structural facts answering MathOverflow question 218650 (and Igor
Rivin's Comment [4]):

1. **Finiteness & uniform bounding function**: for any fixed rank `r` and maximum relator
   length `m`, the type `DehnPres r m` of Dehn presentations over `r` generators whose
   relators `u v⁻¹` have length `|u| + |v| ≤ m` (with `|v| < |u|`) is finite; consequently,
   every real-valued invariant `δ : DehnPres r m → ℝ` (in particular, the minimal Gromov
   hyperbolicity constant) admits a uniform upper bound `B` depending only on `r` and `m`.
2. **Linear Dehn function**: every Dehn reduction sequence `w = w₀ → w₁ → ... → w_k` in a
   Dehn presentation satisfies `k + |w_k| ≤ |w|`; in particular, any trivial word `w`
   reducing to the empty word `[]` does so in at most `|w|` Dehn steps.

Credit: @yhay81
-/

namespace OMA.S_mo_218650

/-- Letters in a rank-`r` group alphabet (generators `inl i` and formal inverses `inr i`). -/
abbrev Sym (r : ℕ) : Type := Fin r ⊕ Fin r

/-- Words over the rank-`r` group alphabet. -/
abbrev Word (r : ℕ) : Type := List (Sym r)

/-- A Dehn presentation of rank `r` with maximum relator length `m`: a finite set of
length-decreasing rewrite rules `(u, v)` (`|v| < |u|`) whose relator `u v⁻¹` has length
`|u| + |v| ≤ m`. -/
structure DehnPres (r m : ℕ) : Type where
  rules : Finset (Word r × Word r)
  valid : ∀ p ∈ rules, p.2.length < p.1.length ∧ p.1.length + p.2.length ≤ m

/-- One Dehn replacement step `p ++ u ++ s → p ++ v ++ s` using a rule `(u, v) ∈ P.rules`. -/
def DehnStep {r m : ℕ} (P : DehnPres r m) (w₁ w₂ : Word r) : Prop :=
  ∃ (pre suf : Word r) (rule : Word r × Word r),
    rule ∈ P.rules ∧ w₁ = pre ++ rule.1 ++ suf ∧ w₂ = pre ++ rule.2 ++ suf

/-- A sequence of `k` consecutive Dehn replacement steps from `w₁` to `w₂`. -/
inductive DehnSteps {r m : ℕ} (P : DehnPres r m) : ℕ → Word r → Word r → Prop
  | refl (w : Word r) : DehnSteps P 0 w w
  | step {k : ℕ} {w₁ w₂ w₃ : Word r} :
      DehnStep P w₁ w₂ → DehnSteps P k w₂ w₃ → DehnSteps P (k + 1) w₁ w₃

theorem main :
    (∀ r m : ℕ,
      Finite (DehnPres r m) ∧
      ∀ δ : DehnPres r m → ℝ, ∃ B : ℝ, ∀ P : DehnPres r m, δ P ≤ B) ∧
    (∀ (r m : ℕ) (P : DehnPres r m) (k : ℕ) (w₁ w₂ : Word r),
      DehnSteps P k w₁ w₂ → k + w₂.length ≤ w₁.length) := by
  sorry

end OMA.S_mo_218650
