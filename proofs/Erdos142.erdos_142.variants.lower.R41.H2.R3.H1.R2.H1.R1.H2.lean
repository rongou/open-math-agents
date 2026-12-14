import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R2_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R41.H2.R3.H1.R2.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R41.H2.R3.H1.R2.H1.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R41.H2.R3.H1.R1.H1.R1, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R41.H2.R3.H1.R1.H1.R1.H2.lean

/-! A strict second moment bound selects a dense progression of occupied indices. -/

open Finset

private lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h a d hd hall
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have hAP : Set.IsAPOfLength
        (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
          Finset.card_range]
      · ext x
        simp [smul_eq_mul]
    have hsub : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hall i hi
    have h1 : (k : ℕ∞) ≤ 1 := h _ hsub hAP
    have h2 : k ≤ 1 := by exact_mod_cast h1
    omega
  · intro h t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        constructor
        · rintro ⟨n, -, rfl⟩
          simp
        · intro hx
          have hx' : x = a := hx
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [hx']⟩
      rw [ht1] at hcard
      simp at hcard
      have : k = 1 := by exact_mod_cast hcard.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R2_H1_R1.H2 := by
  classical
  intro k M A F t hM hA hF
  let B := fun p : ℕ × ℕ => (Icc 1 M).filter fun i => p.1 + p.2 * i ∈ A
  let c := fun p => ((B p).card : ℝ)
  change (t * M) * (∑ p ∈ F, c p) < ∑ p ∈ F, c p ^ 2 → _
  intro hmom
  obtain ⟨p, hp, hlarge⟩ : ∃ p ∈ F, t * M < c p := by
    by_contra! h
    apply hmom.not_ge
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro p hp
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h p hp) (Nat.cast_nonneg _)
  refine ⟨B p, filter_subset _ _, ?_, (le_div_iff₀ (by exact_mod_cast hM)).2 hlarge.le⟩
  by_cases hk : 2 ≤ k
  · apply (isAPOfLengthFree_iff hk _).2
    intro a d hd hall
    apply (isAPOfLengthFree_iff hk _).1 hA (p.1 + p.2 * a) (p.2 * d)
      (Nat.mul_pos (hF p hp) hd)
    intro i hi
    have hx := (mem_filter.mp (hall i hi)).2
    change p.1 + p.2 * a + i * (p.2 * d) ∈ A
    simpa only [Nat.mul_add, ← Nat.add_assoc, Nat.mul_left_comm] using hx
  · intro S hS hprog
    exact_mod_cast (show k ≤ 1 by omega)
