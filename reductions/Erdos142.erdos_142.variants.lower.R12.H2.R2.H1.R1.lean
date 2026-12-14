import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R2

/-! A largest member of the cover restricted to the interval has reciprocal density
at most the number of covering sets. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1

open Filter Real

/-- A finite quantitative Szemerédi bound at reciprocal integer density. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C : ℕ, 0 < C ∧
    ∀ N r : ℕ, 0 < N → 0 < r →
      C * (1 + log (r : ℝ)) ^ C ≤ log (N : ℝ) →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → N ≤ r * S.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

/-- Any fixed power of the iterated logarithm fits inside the logarithmic budget. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 0 < r →
    (r : ℝ) ≤ (log (N : ℝ)) ^ 4 →
      C * (1 + log (r : ℝ)) ^ C ≤ log (N : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2.H1 := by
  classical
  intro hdensity hgrowth k hk _
  obtain ⟨C, _, hC⟩ := hdensity k hk
  filter_upwards [hgrowth C, eventually_gt_atTop (0 : ℕ)] with N hlog hN
  intro T B hsize hcover
  obtain ⟨u, hu, _⟩ := hcover 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
  let S (t : ℕ) := (Finset.Icc 1 N).filter (fun x => x ∈ B t)
  obtain ⟨t, ht, hmax⟩ := T.exists_max_image (fun j => (S j).card) ⟨u, hu⟩
  have hsub : Finset.Icc 1 N ⊆ T.biUnion S := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := hcover x hx
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hx, hxj⟩⟩
  have hmass : N ≤ T.card * (S t).card := calc
    N = (Finset.Icc 1 N).card := by simp
    _ ≤ (T.biUnion S).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ T, (S j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ T, (S t).card := Finset.sum_le_sum hmax
    _ = _ := by simp
  have hpos := Finset.card_pos.mpr (show T.Nonempty from ⟨u, hu⟩)
  obtain ⟨a, d, hd, hall⟩ := hC N T.card hN hpos (hlog _ hpos hsize)
    (S t) (Finset.filter_subset _ _) hmass
  exact ⟨t, ht, a, d, hd, fun i hi => (Finset.mem_filter.mp (hall i hi)).2⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1
