import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R30.H1.R3.H2.R3.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R30.H1.R3.H2.R3.H1.R1
-- Credit: @MatEE404
-- H2 := r k N <= r l N for 3 <= k <= l.
-- Proof: a set without nontrivial k-term progressions has no nontrivial l-term progressions
-- (the first k terms of one would be a k-term progression), so every competitor for r k N is
-- a competitor for r l N; the sets of sizes are bounded by N, so the suprema compare.

open Erdos142

namespace OMA.ST3mono

lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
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

theorem mono : ∀ k l N : ℕ, 3 ≤ k → k ≤ l → r k N ≤ r l N := by
  intro k l N hk hkl
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le_csSup
  · refine ⟨N, ?_⟩
    rintro n ⟨S, hS, _, rfl⟩
    simpa using Finset.card_le_card hS
  · refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    rw [isAPOfLengthFree_iff (by omega)]
    intro a d _ h
    simpa using h 0 (by omega)
  · rintro n ⟨S, hS, hf, rfl⟩
    refine ⟨S, hS, ?_, rfl⟩
    rw [isAPOfLengthFree_iff (by omega)] at hf ⊢
    intro a d hd h
    exact hf a d hd (fun i hi => h i (by omega))

end OMA.ST3mono

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3_H1_R1.H2 :=
  OMA.ST3mono.mono
