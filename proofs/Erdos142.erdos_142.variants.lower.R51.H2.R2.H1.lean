import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R2
open Finset

/-!
# A large subset symmetric under a reflection

Step H1 of reduction R51.H2.R2 of Erdős 142 (reduction by @bennybuoy): every A ⊆ [1, N] has a
subset B closed under x ↦ s - x for some s, with |A|^2 ≤ 2N |B|. A pigeonhole argument.

Proof. The |A|^2 pairs (x, y) in A × A have sums in [1, 2N], so some sum s is attained by at
least |A|^2 / (2N) pairs. Let B be the set of first coordinates of those pairs. The pair is
determined by its first coordinate, so |B| is the number of pairs, and (x, y) ↦ (y, x) shows
that B is closed under x ↦ s - x.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2.H1 := by
  intro N hN A hA
  have hmaps : ∀ p ∈ A ×ˢ A, p.1 + p.2 ∈ Icc 1 (2 * N) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    have a1 := mem_Icc.mp (hA h1)
    have a2 := mem_Icc.mp (hA h2)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum := card_eq_sum_card_fiberwise hmaps
  have hex : ∃ s ∈ Icc 1 (2 * N),
      A.card ^ 2 ≤ (2 * N) * ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card := by
    by_contra h
    push_neg at h
    have hne : (Icc 1 (2 * N)).Nonempty :=
      ⟨1, mem_Icc.mpr ⟨le_refl _, by omega⟩⟩
    have hlt := sum_lt_sum_of_nonempty hne h
    rw [← mul_sum, ← hsum, sum_const, card_product, Nat.card_Icc,
      smul_eq_mul] at hlt
    have h2 : 2 * N + 1 - 1 = 2 * N := by omega
    rw [h2, pow_two] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨s, -, hs⟩ := hex
  refine ⟨((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).image Prod.fst, ?_, ⟨s, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp1
    refine ⟨p.2, mem_image.mpr ⟨(p.2, p.1), mem_filter.mpr
      ⟨mem_product.mpr ⟨h2, h1⟩, ?_⟩, rfl⟩, hp2⟩
    show p.2 + p.1 = s
    omega
  · rw [card_image_of_injOn]
    · exact hs
    · intro p hp q hq hpq
      have e1 := (mem_filter.mp (mem_coe.mp hp)).2
      have e2 := (mem_filter.mp (mem_coe.mp hq)).2
      have hpq' : p.1 = q.1 := hpq
      exact Prod.ext hpq' (by omega)
