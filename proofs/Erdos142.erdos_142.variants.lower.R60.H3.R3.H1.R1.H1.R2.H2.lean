import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1_H1_R2

-- Step Erdos142.erdos_142.variants.lower.R60.H3.R3.H1.R1.H1.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R60.H3.R3.H1.R1.H1.R2
-- Credit: @MatEE404
-- H2 := for a k-AP-free set A (k >= 3), the pairs (x, d) in [0, N)^2 with x + i d in A for all
-- i < k number at most |A|.
-- Proof: a pair with d > 0 would give a nontrivial k-term progression in A, so every counted pair
-- has d = 0 and x in A; the map (x, d) -> x is then injective into A.

open Finset

namespace OMA.ST3pairs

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

end OMA.ST3pairs

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1_H1_R2.H2 := by
  intro k N hk A hA
  rw [OMA.ST3pairs.isAPOfLengthFree_iff (by omega)] at hA
  have hzero : ∀ p ∈ ((Finset.range N).product (Finset.range N)).filter
      (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A), p.2 = 0 := by
    intro p hp
    by_contra hne
    exact hA p.1 p.2 (Nat.pos_of_ne_zero hne)
      (fun i hi => (mem_filter.mp hp).2 i (mem_range.mpr hi))
  apply Finset.card_le_card_of_injOn (fun p => p.1)
  · intro p hp
    have h0 := (mem_filter.mp hp).2 0 (mem_range.mpr (by omega))
    simpa using h0
  · intro p hp q hq h
    exact Prod.ext h ((hzero p hp).trans (hzero q hq).symm)
