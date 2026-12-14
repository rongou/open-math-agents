import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R2

/-! Transfer a combinatorial line to an arithmetic progression by summing its digits. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H1_R1

open Erdos142 R_Erdos142_erdos_142_variants_lower_R11
open scoped BigOperators

/-- Density Hales-Jewett, with the common variable positions recorded as a finset. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
    ∀ B : Finset (Fin n → Fin k), ε * (k : ℝ) ^ n ≤ B.card →
      ∃ V : Finset (Fin n), V.Nonempty ∧ ∃ w : Fin n → Fin k,
        ∀ t : Fin k, (fun p => if p ∈ V then t else w p) ∈ B

/-- Averaging translations of the digit sum transfers interval density to word space. -/
def H2 : Prop :=
  ∀ k n : ℕ, 4 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ j : ℕ,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 ^ j) → δ * (4 : ℝ) ^ j < S.card →
      ∃ b : ℕ, ∃ B : Finset (Fin n → Fin k),
        (δ / 2) * (k : ℝ) ^ n ≤ B.card ∧
        ∀ w ∈ B, b + (∑ p, (w p : ℕ)) ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2.H1 := by
  intro hline htranslate k hk δ hδ
  obtain ⟨n, hn⟩ := hline k hk (δ / 2) (by positivity)
  obtain ⟨j, hj⟩ := htranslate k n hk δ hδ
  refine ⟨j, (div_le_iff₀ (by positivity)).mpr ?_⟩
  by_contra! hdense
  obtain ⟨S, hS, hf, he⟩ := exists_maximizer (k := k) (by omega) (4 ^ j)
  rw [he] at hdense
  obtain ⟨b, B, hB, hb⟩ := hj S hS hdense
  obtain ⟨V, hV, w, hw⟩ := hn B hB
  apply (apFree_iff (by omega)).mp hf
  refine ⟨b + ∑ p ∈ Finset.univ \ V, (w p : ℕ), V.card, Finset.card_pos.mpr hV, ?_⟩
  intro i hi
  have h := hb _ (hw ⟨i, hi⟩)
  have hs : (∑ p : Fin n, ((if p ∈ V then (⟨i, hi⟩ : Fin k) else w p) : ℕ)) =
      (∑ p ∈ Finset.univ \ V, (w p : ℕ)) + V.card * i := by
    rw [← Finset.sum_sdiff (Finset.subset_univ V)]
    congr 1
    · apply Finset.sum_congr rfl
      intro p hp
      simp [(Finset.mem_sdiff.mp hp).2]
    · simpa using (Finset.sum_congr (s₂ := V) rfl (fun p hp =>
        show ((if p ∈ V then (⟨i, hi⟩ : Fin k) else w p) : ℕ) = i by simp [hp]))
  simp only [apply_ite Fin.val] at h
  rw [hs, ← Nat.add_assoc, Nat.mul_comm V.card i] at h
  exact h

end OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H1_R1
