import OMAStatements.S_mo_467528
import Mathlib.Data.Finset.Image

open OMA.S_mo_467528

namespace OMA.P_mo_467528

private theorem projStab_eq_of_support_eq {G K : Type} [Field K] {m : ℕ}
    (χ : Fin (m + 1) → G → K) (z₁ z₂ : Fin (m + 1) → K)
    (hsupp : ∀ i : Fin (m + 1), z₁ i ≠ 0 ↔ z₂ i ≠ 0) :
    projStab χ z₁ = projStab χ z₂ := by
  ext g
  constructor
  · rintro ⟨c, hc, h1⟩
    refine ⟨c, hc, fun i => ?_⟩
    by_cases hz2 : z₂ i = 0
    · simp [hz2]
    · have hz1 : z₁ i ≠ 0 := (hsupp i).mpr hz2
      have hchi : χ i g = c := mul_right_cancel₀ hz1 (h1 i)
      rw [hchi]
  · rintro ⟨c, hc, h2⟩
    refine ⟨c, hc, fun i => ?_⟩
    by_cases hz1 : z₁ i = 0
    · simp [hz1]
    · have hz2 : z₂ i ≠ 0 := (hsupp i).mp hz1
      have hchi : χ i g = c := mul_right_cancel₀ hz2 (h2 i)
      rw [hchi]

end OMA.P_mo_467528

theorem OMA.solution : type_of% @OMA.S_mo_467528.main := by
  intro G K _ m χ
  refine ⟨fun z₁ z₂ hsupp => OMA.P_mo_467528.projStab_eq_of_support_eq χ z₁ z₂ hsupp, ?_⟩
  intro S hS
  classical
  let indicator : Finset (Fin (m + 1)) → (Fin (m + 1) → K) :=
    fun I i => if i ∈ I then (1 : K) else 0
  let stabOfSupp : Finset (Fin (m + 1)) → Set G :=
    fun I => projStab χ (indicator I)
  let nonEmptySubsets : Finset (Finset (Fin (m + 1))) :=
    (Finset.univ : Finset (Fin (m + 1))).powerset.erase ∅
  have hsub : S ⊆ nonEmptySubsets.image stabOfSupp := by
    intro H hH
    rcases hS H hH with ⟨z, hz, rfl⟩
    let I : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => z i ≠ 0)
    have hIne : I ≠ ∅ := by
      intro hI
      apply hz
      funext i
      by_contra hzi
      have hmem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩
      rw [hI] at hmem
      exact Finset.notMem_empty i hmem
    refine Finset.mem_image.mpr ⟨I, ?_, ?_⟩
    · exact Finset.mem_erase.mpr ⟨hIne, Finset.mem_powerset.mpr (Finset.subset_univ I)⟩
    · apply OMA.P_mo_467528.projStab_eq_of_support_eq
      intro i
      simp only [indicator, I, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hzi : z i = 0
      · simp [hzi]
      · simp [hzi]
  have hcard1 : S.card ≤ (nonEmptySubsets.image stabOfSupp).card :=
    Finset.card_le_card hsub
  have hcard2 : (nonEmptySubsets.image stabOfSupp).card ≤ nonEmptySubsets.card :=
    Finset.card_image_le
  have hpow_mem : (∅ : Finset (Fin (m + 1))) ∈ (Finset.univ : Finset (Fin (m + 1))).powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hcard3 : nonEmptySubsets.card = 2 ^ (m + 1) - 1 := by
    rw [Finset.card_erase_of_mem hpow_mem, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  have hle : S.card ≤ 2 ^ (m + 1) - 1 := by
    calc S.card ≤ (nonEmptySubsets.image stabOfSupp).card := hcard1
      _ ≤ nonEmptySubsets.card := hcard2
      _ = 2 ^ (m + 1) - 1 := hcard3
  have hpow_pos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
  exact ⟨hle, by omega⟩
