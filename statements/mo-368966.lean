import Mathlib

namespace OMA.S_mo_368966

/-- Multi-index pairs `(α, β)` on `ℂ^n` of total order `|α| + |β| ≤ j`. -/
abbrev MultiIndexPair (n j : ℕ) :=
  { p : (Fin n → Fin (j + 1)) × (Fin n → Fin (j + 1)) //
    (∑ k : Fin n, (p.1 k).val) + (∑ k : Fin n, (p.2 k).val) ≤ j }

/-- Greene–Krantz sum `C^j`-norm over a finite atlas of `l` charts. -/
def gkSumNorm {n j l : ℕ} (d : Fin l → MultiIndexPair n j → NNReal) : NNReal :=
  ∑ i : Fin l, ∑ p : MultiIndexPair n j, d i p

/-- Wittmann max `C^j`-norm over a finite atlas of `l` charts. -/
def wittmannMaxNorm {n j l : ℕ} (d : Fin l → MultiIndexPair n j → NNReal) : NNReal :=
  Finset.univ.sup (fun i : Fin l => Finset.univ.sup (fun p : MultiIndexPair n j => d i p))

/-- On a compact manifold with a finite coordinate atlas of `l ≥ 1` charts,
the Greene–Krantz sum `C^j`-norm and the Wittmann max `C^j`-norm are equivalent
norms (with constants depending only on `n`, `j`, and `l`). -/
theorem main :
    ∀ (n j l : ℕ), 0 < l →
      ∃ c₁ c₂ : NNReal, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ d : Fin l → MultiIndexPair n j → NNReal,
          c₁ * wittmannMaxNorm d ≤ gkSumNorm d ∧
          gkSumNorm d ≤ c₂ * wittmannMaxNorm d := by
  sorry

end OMA.S_mo_368966
