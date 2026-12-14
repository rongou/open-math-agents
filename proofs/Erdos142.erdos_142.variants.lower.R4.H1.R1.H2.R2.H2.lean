import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R1.H2.R1
-- Credit: @josusanmartin
-- Take a maximum k AP free subset; a pair with positive difference would give a k term AP inside it, so only the pairs with difference zero count.

lemma oma_ap_set (a d k : ℕ) (hd : 0 < d) :
    ((Finset.image (fun i => a + i * d) (Finset.range k) : Finset ℕ) : Set ℕ).IsAPOfLength (k : ℕ∞) := by
  have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
    intro x y h
    have h' : x * d = y * d := by simpa using h
    exact Nat.eq_of_mul_eq_mul_right hd h'
  refine ⟨a, d, ?_, ?_⟩
  · have := Set.encard_coe_eq_coe_finsetCard (Finset.image (fun i => a + i * d) (Finset.range k))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at this
    exact this
  · ext x
    simp [smul_eq_mul, eq_comm]

lemma oma_count_ap (k N : ℕ) (hk : 3 ≤ k) (A : Finset ℕ) (hfree : (A : Set ℕ).IsAPOfLengthFree k)
    (C : Finset (ℕ × ℕ))
    (hC : ∀ p, p ∈ C ↔ p ∈ A ×ˢ Finset.range (N + 1) ∧ ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A) :
    C.card = A.card := by
  have hCe : C = A.image (fun a => (a, 0)) := by
    ext ⟨a, d⟩
    rw [hC, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd
        exact ⟨a, (Finset.mem_product.mp h1).1, rfl⟩
      · exfalso
        have hsub : ((Finset.image (fun i => a + i * d) (Finset.range k) : Finset ℕ) : Set ℕ) ⊆ A := by
          intro x hx
          rw [Finset.mem_coe, Finset.mem_image] at hx
          obtain ⟨i, hi, rfl⟩ := hx
          exact h2 i hi
        have h3 := hfree _ hsub (oma_ap_set a d k hd)
        have h4 : k ≤ 1 := by exact_mod_cast h3
        omega
    · rintro ⟨x, hx, hxe⟩
      simp only [Prod.mk.injEq] at hxe
      obtain ⟨rfl, rfl⟩ := hxe
      refine ⟨Finset.mem_product.mpr ⟨hx, by simp⟩, fun i _ => by simpa using hx⟩
  rw [hCe, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R2.H2 := by
  intro k N hk
  classical
  obtain ⟨A, hA, hAeq⟩ := Finset.exists_mem_eq_sup
    ((Finset.Icc 1 N).powerset.filter fun t : Finset ℕ => (t : Set ℕ).IsAPOfLengthFree k)
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by
      intro t ht htap
      have ht0 : t = ∅ := by simpa using ht
      subst ht0
      exfalso
      have := htap.card
      simp at this
      have hk0 : k = 0 := by exact_mod_cast this.symm
      omega⟩⟩ Finset.card
  obtain ⟨hA1, hA2⟩ := Finset.mem_filter.mp hA
  refine ⟨A, Finset.mem_powerset.mp hA1, hAeq.symm, ?_⟩
  exact oma_count_ap k N hk A hA2 _ (fun p => Finset.mem_filter)
