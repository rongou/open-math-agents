import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1

/-!
Reduction Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1 of step
Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2 (`n = 13`, `20 <= |L_3|`, `|H_9(S')| = 3`,
all blocks of size `<= 3`, `|Z(S')| <= 2`).

Splits the pure-triple bounded-6 Hall regime along the cardinality `|Z(S')| <= 2`
of the set `Z(S')` of outside points of degree 3 in `G' = {b in S' | |b| = 2}`:
- `H1`: `|Z(S')| = 1` or `|Z(S')| = 2`;
- `H2`: `|Z(S')| = 0`.
-/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1

open scoped Classical

/-- Sub-regime 1: `|Z(S')| in {1, 2}`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    20 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ∀ (S' : Finset (Finset (Fin 13))), S' ⊆ L →
    (∀ e ∈ S', ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ S'.erase e, ∀ b ∈ S'.erase e, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) →
    ((Finset.univ : Finset (Fin 13)).filter fun v => 9 ≤ (S'.filter fun b => v ∈ b).card).card = 3 →
    (∀ b ∈ L, b.card ≤ 3) →
    (((Finset.univ \ ((Finset.univ : Finset (Fin 13)).filter fun v =>
      9 ≤ (S'.filter fun b => v ∈ b).card)).filter fun u =>
      ((S'.filter fun b => b.card = 2).filter fun b => u ∈ b).card = 3).card = 1 ∨
     ((Finset.univ \ ((Finset.univ : Finset (Fin 13)).filter fun v =>
      9 ≤ (S'.filter fun b => v ∈ b).card)).filter fun u =>
      ((S'.filter fun b => b.card = 2).filter fun b => u ∈ b).card = 3).card = 2) →
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

/-- Sub-regime 2: `|Z(S')| = 0`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    20 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ∀ (S' : Finset (Finset (Fin 13))), S' ⊆ L →
    (∀ e ∈ S', ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ S'.erase e, ∀ b ∈ S'.erase e, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) →
    ((Finset.univ : Finset (Fin 13)).filter fun v => 9 ≤ (S'.filter fun b => v ∈ b).card).card = 3 →
    (∀ b ∈ L, b.card ≤ 3) →
    ((Finset.univ \ ((Finset.univ : Finset (Fin 13)).filter fun v =>
      9 ≤ (S'.filter fun b => v ∈ b).card)).filter fun u =>
      ((S'.filter fun b => b.card = 2).filter fun b => u ∈ b).card = 3).card = 0 →
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2 L hsize hlin hcov hcore hL3 S' hS'L hmin hH9_3 hle3 hZle2
  by_cases h0 : ((Finset.univ \ ((Finset.univ : Finset (Fin 13)).filter fun v =>
      9 ≤ (S'.filter fun b => v ∈ b).card)).filter fun u =>
      ((S'.filter fun b => b.card = 2).filter fun b => u ∈ b).card = 3).card = 0
  · exact h2 L hsize hlin hcov hcore hL3 S' hS'L hmin hH9_3 hle3 h0
  · exact h1 L hsize hlin hcov hcore hL3 S' hS'L hmin hH9_3 hle3 (by omega)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
