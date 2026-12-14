import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
# Step H1 of reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1

Splitting off an even prefix. For `d ∈ T` with `u ⊆ d` and every element of `d \ u` below every
element of `u`, the map `d ↦ d \ u` is a bijection onto the sets `s` of primes of `P` below
`m = min u` with `u ∪ s ∈ T` (inverse `s ↦ u ∪ s`). Since `u` and `s` are disjoint and `|u|` is even,
`(-1)^|d| = (-1)^|s|` and `D d = D u · D s`, which gives the identity term by term.
-/

open Filter Finset Real
open scoped Classical

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro P T hT u huT hu heven m D I S
  have hmu : ∀ p ∈ u, m ≤ p := fun p hp => Finset.min'_le u p hp
  have hmem : m ∈ u := Finset.min'_mem u hu
  have hDmul : ∀ s, Disjoint u s → D (u ∪ s) = D u * D s := fun s h => Finset.prod_union h
  have hsign : ∀ s, Disjoint u s → (-1 : ℝ) ^ (u ∪ s).card = (-1) ^ s.card := by
    intro s h
    rw [Finset.card_union_of_disjoint h, pow_add, heven.neg_one_pow, one_mul]
  have hSmem : ∀ s, s ∈ S ↔ s ∈ (P.filter (· < m)).powerset ∧ u ∪ s ∈ T := fun s =>
    Finset.mem_filter
  have hImem : ∀ d, d ∈ T.filter I ↔ d ∈ T ∧ (u ⊆ d ∧ ∀ p ∈ u, ∀ q ∈ d \ u, q < p) := fun d =>
    Finset.mem_filter
  have hdisj : ∀ s ∈ S, Disjoint u s := by
    intro s hs
    rw [Finset.disjoint_left]
    intro p hpu hps
    have h1 := ((hSmem s).mp hs).1
    have h2 : p < m := (Finset.mem_filter.mp ((Finset.mem_powerset.mp h1) hps)).2
    exact absurd (hmu p hpu) (not_le.mpr h2)
  rw [Finset.sum_div]
  refine Finset.sum_nbij' (fun d => d \ u) (fun s => u ∪ s) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hdT, hsub, hlt⟩ := (hImem d).mp hd
    rw [hSmem, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro q hq
      rw [Finset.mem_filter]
      exact ⟨(Finset.mem_powerset.mp (hT hdT)) (Finset.sdiff_subset hq), hlt m hmem q hq⟩
    · rw [Finset.union_sdiff_of_subset hsub]
      exact hdT
  · intro s hs
    have hs' := (hSmem s).mp hs
    rw [hImem]
    refine ⟨hs'.2, Finset.subset_union_left, ?_⟩
    intro p hp q hq
    have hqs : q ∈ s := by
      rw [Finset.mem_sdiff, Finset.mem_union] at hq
      rcases hq.1 with h | h
      · exact absurd h hq.2
      · exact h
    have h2 : q < m := (Finset.mem_filter.mp ((Finset.mem_powerset.mp hs'.1) hqs)).2
    exact lt_of_lt_of_le h2 (hmu p hp)
  · intro d hd
    exact Finset.union_sdiff_of_subset ((hImem d).mp hd).2.1
  · intro s hs
    exact Finset.union_sdiff_cancel_left (hdisj s hs)
  · intro d hd
    have hsub := ((hImem d).mp hd).2.1
    have hdj : Disjoint u (d \ u) := Finset.disjoint_sdiff
    have hd_eq : d = u ∪ (d \ u) := (Finset.union_sdiff_of_subset hsub).symm
    show (-1 : ℝ) ^ d.card / D d = (-1 : ℝ) ^ (d \ u).card / D (d \ u) / D u
    conv_lhs => rw [hd_eq]
    rw [hsign _ hdj, hDmul _ hdj, div_div, mul_comm (D (d \ u))]
