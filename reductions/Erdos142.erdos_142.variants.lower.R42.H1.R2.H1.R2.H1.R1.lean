import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R1

open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R42

/-- Quantitative cyclic Szemerédi estimate, counting only progressions with distinct terms. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∃ C : ℝ, ∀ j : ℕ,
    ∀ B : Finset (ZMod (2 * 2 ^ j)),
    C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2 < B.card →
    ∃ a d : ZMod (2 * 2 ^ j), Function.Injective (fun i : Fin k => a + i.val • d) ∧
      ∀ i : Fin k, a + i.val • d ∈ B

/-- Embedding a half interval into a cyclic group preserves size and reflects progressions. -/
def H2 : Prop :=
  ∀ (N k : ℕ), 0 < N → 3 ≤ k → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    ∃ B : Finset (ZMod (2 * N)), B.card = S.card ∧
      (∀ a d : ZMod (2 * N), Function.Injective (fun i : Fin k => a + i.val • d) →
        (∀ i : Fin k, a + i.val • d ∈ B) →
        ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i * e ∈ S)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2.H1 := by
  intro hcyc hlift k hk hodd
  obtain ⟨C, hC⟩ := hcyc k hk hodd
  refine ⟨C, fun j => ?_⟩
  obtain ⟨S, hS, hf, he⟩ := exists_maximizer (k := k) (by omega) (2 ^ j)
  obtain ⟨B, hc, hB⟩ := hlift (2 ^ j) k (by positivity) hk S hS
  rw [he, ← hc]
  by_contra! h
  obtain ⟨a, d, hinj, hmem⟩ := hC j B h
  exact (apFree_iff (by omega)).mp hf (hB a d hinj hmem)

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R1
