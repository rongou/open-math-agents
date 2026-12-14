import OMAStatements.S_arxiv_2407_00238

/-!
# Reduction of arxiv-2407.00238 (braid indices of two families of links)

The target determines the braid index of every link in two infinite families, and of their
mirror images. The two families are handled by separate arguments in the source (the
Morton–Franks–Williams bound is sharp for the larger family, while the exceptional family needs
a separate count), so the target is split along them:

* H1: for m > 1 and a list a of integers > 1 with some entry ≤ m, every link of the larger
  family and of its mirror has braid index 2 + Σ a.
* H2: for a list a of integers ≥ 2, every link of the exceptional family and of its mirror has
  braid index 1 + Σ (a ++ [2, 1]).
-/

namespace OMA.R_arxiv_2407_00238_R1

open OMA.S_arxiv_2407_00238

/-- Braid index of the larger family and of its mirror. -/
def H1 : Prop :=
  ∀ (m : ℕ) (a : List ℕ), 1 < m → (∀ k ∈ a, 1 < k) → (∃ k ∈ a, k ≤ m) →
    AllBraidIndex (largerFamily m a) (2 + a.sum) ∧
      AllBraidIndex (mirrorStrips (largerFamily m a)) (2 + a.sum)

/-- Braid index of the exceptional family and of its mirror. -/
def H2 : Prop :=
  ∀ a : List ℕ, (∀ k ∈ a, 2 ≤ k) →
    AllBraidIndex (exceptionalFamily a) (1 + (a ++ [2, 1]).sum) ∧
      AllBraidIndex (mirrorStrips (exceptionalFamily a)) (1 + (a ++ [2, 1]).sum)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2407_00238.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2407_00238_R1
