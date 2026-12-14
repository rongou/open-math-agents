import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R1.H2.R3.H2
-- Credit: @saques
-- Every x ∈ S with 3 ≤ x is x % 3 + (x / 3) * 3 with x / 3 ≥ 1; only 1 and 2 are left over.

namespace OMA.P_Erdos142_R3_H2

theorem residue_split : ∀ (N : ℕ) (S : Finset ℕ), 6 ≤ N → S ⊆ Finset.Icc 1 N →
    (∀ r ∈ ({0, 1, 2} : Finset ℕ), ∀ j ∈ Finset.Icc 1 ((N - r) / 3), r + j * 3 ∈ Finset.Icc 1 N) ∧
    S.card ≤ (∑ r ∈ Finset.range 3,
      ((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + j * 3 ∈ S)).card) + 2 := by
  intro N S hN hS
  refine ⟨?_, ?_⟩
  · intro r hr j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    simp only [Finset.mem_Icc] at hj ⊢
    rcases hr with rfl | rfl | rfl <;> omega
  · have hsplit : S.card ≤ (S.filter (fun x => 3 ≤ x)).card + 2 := by
      have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun x => 3 ≤ x)
      have h2 : (S.filter (fun x => ¬ 3 ≤ x)).card ≤ ({1, 2} : Finset ℕ).card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_filter] at hx
        have hx' := hS hx.1
        rw [Finset.mem_Icc] at hx'
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have h3 : ({1, 2} : Finset ℕ).card = 2 := by decide
      omega
    have hinj : (S.filter (fun x => 3 ≤ x)).card ≤
        ((Finset.range 3).sigma (fun r =>
          (Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + j * 3 ∈ S))).card := by
      refine Finset.card_le_card_of_injOn (fun x => (⟨x % 3, x / 3⟩ : Σ _ : ℕ, ℕ)) ?_ ?_
      · intro x hx
        have hx1 : x ∈ S ∧ 3 ≤ x := by simpa using hx
        have hxN := hS hx1.1
        rw [Finset.mem_Icc] at hxN
        have e : x % 3 + x / 3 * 3 = x := by omega
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio,
          Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
        refine ⟨by omega, ⟨by omega, by omega⟩, ?_⟩
        rw [e]; exact hx1.1
      · intro x _ y _ hxy
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at hxy
        omega
    rw [Finset.card_sigma] at hinj
    omega

end OMA.P_Erdos142_R3_H2

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R3.H2 :=
  OMA.P_Erdos142_R3_H2.residue_split
