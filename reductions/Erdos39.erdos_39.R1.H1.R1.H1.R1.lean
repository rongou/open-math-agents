import OMAReductions.R_Erdos39_erdos_39_R1_H1_R1
import Mathlib

-- Finite palettes may have repeated differences across neighboring scales.
-- A conflict is charged once per pair of endpoints, regardless of its multiplicity.
namespace OMA.R_Erdos39_erdos_39_R1_H1_R1_H1_R1

open Filter Asymptotics

def H1 : Prop :=
  ∃ (g : ℕ → ℕ) (J : ℕ),
    (∀ ε > (0 : ℝ), (fun j : ℕ => (2 : ℝ) ^ ((1 / 2 - ε) * (j : ℝ))) =O[atTop]
      fun j => (g j : ℝ)) ∧
    ∀ N : ℕ, ∃ (C : ℕ → Finset ℕ) (P : ℕ → Finset (ℕ × ℕ)),
      (∀ j, C j ⊆ Finset.Ico (2 ^ j) (2 ^ (j+1))) ∧
      (∀ j, IsSidon (C j : Set ℕ)) ∧
      (∀ j, ∀ e ∈ P j, e.1 ∈ C j ∧ e.2 ∈ C j ∧ e.2 < e.1) ∧
      (∀ j, J ≤ j → j ≤ N → 0 < (C j).card ∧
        g j * ((C j).card + 2 * (P j).card) ≤ (C j).card ^ 2) ∧
      ∀ i j, j / 3 < i → i < j → ∀ a ∈ C i, ∀ b ∈ C i, ∀ u ∈ C j, ∀ v ∈ C j,
        b < a → v < u → a-b = u-v → (u,v) ∈ P j

-- The finite Turán bound, in multiplicative form. Ordered endpoints encode
-- an undirected simple graph exactly once. It is independent of Sidon sets.
def H2 : Prop :=
  ∀ (C : Finset ℕ) (P : Finset (ℕ × ℕ)),
    (∀ e ∈ P, e.1 ∈ C ∧ e.2 ∈ C ∧ e.2 < e.1) →
    ∃ S ⊆ C, C.card ^ 2 ≤ S.card * (C.card + 2 * P.card) ∧
      ∀ e ∈ P, e.1 ∈ S → e.2 ∉ S

theorem main : H1 → H2 → OMA.R_Erdos39_erdos_39_R1_H1_R1.H1 := by
  rintro ⟨g, J, hg, h⟩ thin
  refine ⟨g, J, hg, ?_⟩
  intro N
  obtain ⟨C, P, interval, sidon, edge, density, conflict⟩ := h N
  choose S sub size free using fun j => thin (C j) (P j) (edge j)
  refine ⟨S, fun j => (sub j).trans (interval j), ?_, ?_, ?_⟩
  · intro j a ha b hb c hc d hd
    exact sidon j a (sub j ha) b (sub j hb) c (sub j hc) d (sub j hd)
  · intro j hj hN
    obtain ⟨hp, hmul⟩ := density j hj hN
    exact Nat.le_of_mul_le_mul_right (hmul.trans (size j)) (by omega)
  · intro i j hnear hij a ha b hb u hu v hv hab huv heq
    exact free j (u,v) (conflict i j hnear hij a (sub i ha) b (sub i hb)
      u (sub j hu) v (sub j hv) hab huv heq) hu hv

end OMA.R_Erdos39_erdos_39_R1_H1_R1_H1_R1
