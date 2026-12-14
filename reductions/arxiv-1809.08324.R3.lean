import OMAStatements.S_arxiv_1809_08324

/-!
# Reduction R3 for arXiv 1809.08324 (Seymour–Spirkl, Conjecture 1.5)

Credit: @bigdegenenergy

Split on the cycle-length parameter k.
* H1 covers k ≤ 2, the case the paper proves. For k = 1, if there is no 2-cycle then
  the A→B and B→A edge sets are disjoint subsets of A × B, which contradicts α + β > 1.
  For k = 2 the paper uses a short degree-counting argument.
* H2 covers k ≥ 3, the open remainder. It is stated for all α, β with kα + β > 1.
Combination: given k, split on whether k ≤ 2 or 3 ≤ k.
-/

namespace OMA.R_arxiv_1809_08324_R3

def H1 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → k ≤ 2 → ∀ α β : ℝ, 0 < α → 0 < β → 1 < k * α + β →
    ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
      (r : A → B → Prop) (s : B → A → Prop) [∀ a, DecidablePred (r a)]
      [∀ b, DecidablePred (s b)],
      (∀ a, β * Fintype.card B ≤ (Finset.univ.filter (r a)).card) →
      (∀ b, α * Fintype.card A ≤ (Finset.univ.filter (s b)).card) →
      ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ (a : ℕ → A) (b : ℕ → B), a j = a 0 ∧
        ∀ i < j, r (a i) (b i) ∧ s (b i) (a (i + 1))

def H2 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ α β : ℝ, 0 < α → 0 < β → 1 < k * α + β →
    ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
      (r : A → B → Prop) (s : B → A → Prop) [∀ a, DecidablePred (r a)]
      [∀ b, DecidablePred (s b)],
      (∀ a, β * Fintype.card B ≤ (Finset.univ.filter (r a)).card) →
      (∀ b, α * Fintype.card A ≤ (Finset.univ.filter (s b)).card) →
      ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ (a : ℕ → A) (b : ℕ → B), a j = a 0 ∧
        ∀ i < j, r (a i) (b i) ∧ s (b i) (a (i + 1))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1809_08324.main := by
  intro h1 h2 k hk α β hα hβ hkab A B _ _ _ _ r s _ _ hr hs
  by_cases hk2 : k ≤ 2
  · exact h1 k hk hk2 α β hα hβ hkab A B r s hr hs
  · exact h2 k (by omega) α β hα hβ hkab A B r s hr hs

end OMA.R_arxiv_1809_08324_R3
