import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R2_H1_R2

-- Step Erdos142.erdos_142.variants.lower.R12.H2.R3.H1.R2.H1.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R12.H2.R3.H1.R2.H1.R2
-- Credit: @MatEE404
-- H2: j -> r k (2^(j+1)) / 2^j is antitone.
-- Proof: r k (2N) <= 2 r k N (a k-AP-free subset of [1, 2N] splits into two translates of k-AP-free
-- subsets of [1, N]), applied with N = 2^(j+1).

open Erdos142 Finset

namespace OMA.X0k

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

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma key (k N : ℕ) (hk : 2 ≤ k) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * N))
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ 2 * r k N := by
  rw [isAPOfLengthFree_iff hk] at hf
  have hc := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ N)
  have h1 : (S.filter (fun x => x ≤ N)).card ≤ r k N := by
    apply card_le_r
    · intro x hx
      have hx' := mem_filter.mp hx
      have := mem_Icc.mp (hS hx'.1)
      exact mem_Icc.mpr ⟨this.1, hx'.2⟩
    · rw [isAPOfLengthFree_iff hk]
      intro a d hd h
      exact hf a d hd (fun i hi => (mem_filter.mp (h i hi)).1)
  have hinj : Set.InjOn (fun x => x - N) ((S.filter (fun x => ¬ x ≤ N)) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    simp only at hxy
    omega
  have h2 : (S.filter (fun x => ¬ x ≤ N)).card ≤ r k N := by
    rw [← Finset.card_image_of_injOn hinj]
    apply card_le_r
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have hx' := mem_filter.mp hx
      have := mem_Icc.mp (hS hx'.1)
      have := hx'.2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [isAPOfLengthFree_iff hk]
      intro a d hd h
      apply hf (a + N) d hd
      intro i hi
      obtain ⟨x, hx, hxe⟩ := mem_image.mp (h i hi)
      have hx' := mem_filter.mp hx
      have hxN := hx'.2
      have : a + N + i * d = x := by omega
      rw [this]
      exact hx'.1
  omega

lemma double (k N : ℕ) (hk : 2 ≤ k) : r k (2 * N) ≤ 2 * r k N := by
  have hne : ({Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 (2 * N))
      (_ : (S : Set ℕ).IsAPOfLengthFree k)} : Set ℕ).Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    rw [isAPOfLengthFree_iff hk]
    intro a d _ h
    simpa using h 0 (by omega)
  show sSup _ ≤ _
  apply csSup_le hne
  rintro n ⟨S, hS, hf, rfl⟩
  exact key k N hk S hS hf

end OMA.X0k

namespace OMA.X0k

lemma double_all (k N : ℕ) : r k (2 * N) ≤ 2 * r k N := by
  rcases lt_or_ge k 2 with hk | hk
  · interval_cases k
    · simp only [r, Set.IsAPOfLengthFree.maxCard_zero]; rfl
    · simp only [r, Set.IsAPOfLengthFree.maxCard_one]; rfl
  · exact double k N hk

lemma mono {k N M : ℕ} (h : N ≤ M) : r k N ≤ r k M := by
  show sSup _ ≤ _
  apply csSup_le'
  rintro _ ⟨S, hS, hf, rfl⟩
  exact card_le_r (hS.trans (Finset.Icc_subset_Icc_right h)) hf

end OMA.X0k

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R2_H1_R2.H2 := by
  intro k hk
  apply antitone_nat_of_succ_le
  intro j
  have h := OMA.X0k.double_all k (2 ^ (j + 1))
  have h' : (r k (2 ^ (j + 1 + 1)) : ℝ) ≤ 2 * (r k (2 ^ (j + 1)) : ℝ) := by
    exact_mod_cast (by simpa only [pow_succ, Nat.mul_comm] using h :
      r k (2 ^ (j + 1 + 1)) ≤ 2 * r k (2 ^ (j + 1)))
  rw [show (2 : ℝ) ^ (j + 1) = 2 ^ j * 2 by rw [pow_succ]]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ (2 : ℝ) ^ j by positivity)]
