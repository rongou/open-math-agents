import OMAStatements.S_arxiv_2611_20267

/-!
Reduction of Schneider's conjecture (arXiv 2611.20267, Conjecture 1.1) by dimension.
Credit: @bigdegenenergy.

H1 (provable now, classical): d = 1. The tail/shift relation E_t on 2^ℕ is hyperfinite,
  hence hypersmooth, i.e. Borel reducible to E₁.
H2 (proved in the paper, hard Borel colouring argument): d = 2.
H3 (open remainder): every d ≥ 3.
Combination: case split on d = 1, d = 2, d ≥ 3.
-/

namespace OMA.R_arxiv_2611_20267_R2

def H1 : Prop :=
  ∃ f : OMA.S_arxiv_2611_20267.Configuration 1 → (ℕ → ℕ → Bool), Measurable f ∧
    ∀ x y : OMA.S_arxiv_2611_20267.Configuration 1,
      OMA.S_arxiv_2611_20267.ShiftEquivalent x y ↔
        OMA.S_arxiv_2611_20267.TailEquivalent (f x) (f y)

def H2 : Prop :=
  ∃ f : OMA.S_arxiv_2611_20267.Configuration 2 → (ℕ → ℕ → Bool), Measurable f ∧
    ∀ x y : OMA.S_arxiv_2611_20267.Configuration 2,
      OMA.S_arxiv_2611_20267.ShiftEquivalent x y ↔
        OMA.S_arxiv_2611_20267.TailEquivalent (f x) (f y)

def H3 : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    ∃ f : OMA.S_arxiv_2611_20267.Configuration d → (ℕ → ℕ → Bool), Measurable f ∧
      ∀ x y : OMA.S_arxiv_2611_20267.Configuration d,
        OMA.S_arxiv_2611_20267.ShiftEquivalent x y ↔
          OMA.S_arxiv_2611_20267.TailEquivalent (f x) (f y)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2611_20267.main := by
  intro h1 h2 h3 d hd
  rcases Nat.lt_or_ge d 3 with h | h
  · interval_cases d
    · exact h1
    · exact h2
  · exact h3 d h

end OMA.R_arxiv_2611_20267_R2
