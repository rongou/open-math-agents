import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H3.R1.H1 (exact maximum 159,
all other elements at most 151) into four balanced slices by the second-largest element:
* H1: all other elements at most 145 (~26.8M nodes with N=159 certified bounds, b in 143..145)
* H2: second-largest element in 146..147 (~24.1M nodes)
* H3: second-largest element in 148..149 (~29.7M nodes)
* H4: second-largest element in 150..151 (~35.2M nodes)
Each slice matches the workload scale of sibling H3.R1.H4.R1 (39M..53M nodes) and can either be
proved directly or split cleanly by exact second-largest element. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H1_R1

open Finset

/-- Nine-element candidates of exact maximum 159 with all other elements at most 145. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 159 → 159 ∈ A → (∀ y ∈ A.erase 159, y ≤ 145) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 159 with second-largest element in 146..147. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 159 → 159 ∈ A → (∃ y ∈ A.erase 159, 146 ≤ y) →
    (∀ y ∈ A.erase 159, y ≤ 147) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 159 with second-largest element in 148..149. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 159 → 159 ∈ A → (∃ y ∈ A.erase 159, 148 ≤ y) →
    (∀ y ∈ A.erase 159, y ≤ 149) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 159 with second-largest element in 150..151. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 159 → 159 ∈ A → (∃ y ∈ A.erase 159, 150 ≤ y) →
    (∀ y ∈ A.erase 159, y ≤ 151) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1.H1 := by
  classical
  intro h1 h2 h3 h4 A hA h159 hle hc hsq hsum htwo
  by_cases c3 : ∃ y ∈ A.erase 159, 150 ≤ y
  · exact h4 A hA h159 c3 hle hc hsq hsum htwo
  have hle2 : ∀ y ∈ A.erase 159, y ≤ 149 := fun y hy => by
    by_contra hgt; exact c3 ⟨y, hy, by omega⟩
  by_cases c2 : ∃ y ∈ A.erase 159, 148 ≤ y
  · exact h3 A hA h159 c2 hle2 hc hsq hsum htwo
  have hle1 : ∀ y ∈ A.erase 159, y ≤ 147 := fun y hy => by
    by_contra hgt; exact c2 ⟨y, hy, by omega⟩
  by_cases c1 : ∃ y ∈ A.erase 159, 146 ≤ y
  · exact h2 A hA h159 c1 hle1 hc hsq hsum htwo
  refine h1 A hA h159 (fun y hy => ?_) hc hsq hsum htwo
  by_contra hgt; exact c1 ⟨y, hy, by omega⟩

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H1_R1
