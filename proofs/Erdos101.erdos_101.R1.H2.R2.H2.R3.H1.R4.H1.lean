import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R4
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R4.H1`

Maximizes the linear potential `Φ(B) = (B.card : ℝ) - δ * (n : ℝ) * (active(B).card : ℝ)` over
`B ∈ A.powerset`. Any active vertex `p ∈ S` of `A'` with degree strictly less than `δ * n` could
be removed along with its incident lines to strictly increase `Φ`, contradicting maximality.
-/

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R4.H1 := by
  intro δ hδ n S A
  let active (B : Finset (AffineSubspace ℝ ℝ²)) : Finset ℝ² :=
    S.filter (fun p => ∃ L ∈ B, p ∈ L)
  let Φ (B : Finset (AffineSubspace ℝ ℝ²)) : ℝ :=
    (B.card : ℝ) - δ * (n : ℝ) * ((active B).card : ℝ)
  have hne : A.powerset.Nonempty := ⟨A, Finset.mem_powerset.mpr (Finset.Subset.refl A)⟩
  obtain ⟨A', hA'mem, hmax⟩ := Finset.exists_max_image A.powerset Φ hne
  have hsub : A' ⊆ A := Finset.mem_powerset.mp hA'mem
  refine ⟨A', hsub, ?_, ?_⟩
  · have hA_le : Φ A ≤ Φ A' := hmax A (Finset.mem_powerset.mpr (Finset.Subset.refl A))
    have hact_le : ((active A).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
    have hact'_nonneg : (0 : ℝ) ≤ δ * (n : ℝ) * ((active A').card : ℝ) := by positivity
    have hmul : δ * (n : ℝ) * ((active A).card : ℝ) ≤ δ * (n : ℝ) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hact_le (by positivity)
    dsimp only [Φ] at hA_le
    linarith
  · intro p hpS hex
    by_contra hlt
    push_neg at hlt
    let A'' : Finset (AffineSubspace ℝ ℝ²) := A'.filter (fun L => p ∉ L)
    have hA''sub : A'' ⊆ A := (Finset.filter_subset _ A').trans hsub
    have hmax'' : Φ A'' ≤ Φ A' := hmax A'' (Finset.mem_powerset.mpr hA''sub)
    have hsplit : (A'.filter (fun L => p ∈ L)).card + A''.card = A'.card := by
      simpa [A''] using Finset.card_filter_add_card_filter_not (s := A') (p := fun L => p ∈ L)
    have hact_sub : active A'' ⊆ (active A').erase p := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqS, L, hLA'', hqL⟩
      rcases Finset.mem_filter.mp hLA'' with ⟨hLA', hpnotL⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hqS, L, hLA', hqL⟩⟩
      rintro rfl
      exact hpnotL hqL
    have hp_act : p ∈ active A' := Finset.mem_filter.mpr ⟨hpS, hex⟩
    have hact_lt : (active A'').card + 1 ≤ (active A').card := by
      have h1 := Finset.card_le_card hact_sub
      rw [Finset.card_erase_of_mem hp_act] at h1
      have hpos : 1 ≤ (active A').card := Finset.one_le_card.mpr ⟨p, hp_act⟩
      omega
    have hsplit_r : ((A'.filter (fun L => p ∈ L)).card : ℝ) + (A''.card : ℝ) = (A'.card : ℝ) := by
      exact_mod_cast hsplit
    have hact_r : ((active A'').card : ℝ) + 1 ≤ ((active A').card : ℝ) := by
      exact_mod_cast hact_lt
    dsimp only [Φ] at hmax''
    have hdn_nonneg : 0 ≤ δ * (n : ℝ) := by positivity
    nlinarith
