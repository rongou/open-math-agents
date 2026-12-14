import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2

-- Proof of ComplexityTheory.NP_ne_coNP.R2.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `ComplexityTheory.NP_ne_coNP.R2.H1`

Proves:
1. `NP ⊆ coNP ↔ coNP ⊆ NP` via `compl_compl` on `DecisionProblem`.
2. `NP = coNP ↔ ∀ L ∈ NP, Lᶜ ∈ NP`.
3. `NP ≠ coNP ↔ ∃ L ∈ NP, ∀ p R, IsPolyTime R → ∃ x, ¬ ((!L x = true) ↔ ∃ w, w.length ≤ p.eval x.length ∧ R (x, w) = true)`.
-/

namespace OMA.P_ComplexityTheory_NP_ne_coNP_R2_H1

open ComplexityTheory

lemma np_sub_conp_iff : NP ⊆ coNP ↔ coNP ⊆ NP := by
  constructor
  · intro h L hL
    have hLc : Lᶜ ∈ NP := hL
    have hLcc : Lᶜ ∈ coNP := h hLc
    change (Lᶜ)ᶜ ∈ NP at hLcc
    rwa [compl_compl] at hLcc
  · intro h L hL
    change Lᶜ ∈ NP
    apply h
    change (Lᶜ)ᶜ ∈ NP
    rwa [compl_compl]

lemma np_eq_conp_iff : NP = coNP ↔ ∀ L ∈ NP, Lᶜ ∈ NP := by
  constructor
  · intro heq L hL
    have hco : L ∈ coNP := heq ▸ hL
    exact hco
  · intro hcl
    have h1 : NP ⊆ coNP := fun L hL => hcl L hL
    have h2 : coNP ⊆ NP := np_sub_conp_iff.mp h1
    exact Set.Subset.antisymm h1 h2

lemma compl_apply_eq_not (L : DecisionProblem) (x : List Bool) : Lᶜ x = !L x := rfl

lemma np_ne_conp_iff :
    NP ≠ coNP ↔
      ∃ L : DecisionProblem, L ∈ NP ∧
        ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
          IsPolyTime R →
          ∃ x : List Bool,
            ¬ ((!L x = true) ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) := by
  rw [ne_eq, np_eq_conp_iff]
  push Not
  refine exists_congr fun L => and_congr_right fun _ => ?_
  change (¬ ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R ∧ ∀ x, (Lᶜ x = true) ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) ↔ _
  simp only [compl_apply_eq_not]
  push Not
  simp

end OMA.P_ComplexityTheory_NP_ne_coNP_R2_H1

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R2.H1 :=
  ⟨OMA.P_ComplexityTheory_NP_ne_coNP_R2_H1.np_sub_conp_iff,
   OMA.P_ComplexityTheory_NP_ne_coNP_R2_H1.np_eq_conp_iff,
   OMA.P_ComplexityTheory_NP_ne_coNP_R2_H1.np_ne_conp_iff⟩
