import OMAStatements.S_mo_378880
import Mathlib

open OMA.S_mo_378880 in
theorem OMA.solution : type_of% @OMA.S_mo_378880.main := by
  have hv : ∀ i : Fin 4, vert i ∈ Set.range vert := fun i => ⟨i, rfl⟩
  have hplane : Convex ℝ {x : Fin 3 → ℝ | x 0 + x 1 + x 2 = 0} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    linear_combination a * hx + b * hy
  have hseg : ∀ (i j : Fin 4) (s t : ℝ) (p : Fin 3 → ℝ), 0 ≤ s → 0 ≤ t → s + t = 1 →
      s • vert i + t • vert j = p → p ∈ convexHull ℝ (Set.range vert) := by
    intro i j s t p hs ht hst hp
    exact segment_subset_convexHull (hv i) (hv j) ⟨s, t, hs, ht, hst, hp⟩
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hx2⟩
    simp only [Set.mem_setOf_eq] at hx2
    have hbox : convexHull ℝ (Set.range vert) ⊆
        {x : Fin 3 → ℝ | -1 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ 1} := by
      apply convexHull_min
      · rintro _ ⟨i, rfl⟩
        fin_cases i <;> simp [vert] <;> norm_num
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
        obtain ⟨h1, h2, h3, h4⟩ := hx
        obtain ⟨g1, g2, g3, g4⟩ := hy
        refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    obtain ⟨h1, h2, h3, h4⟩ := hbox hx
    set S : Set (Fin 3 → ℝ) := {![-1, 0, 1], ![-1, 1 / 2, 1 / 2], ![-1 / 2, -1 / 2, 1], ![0, 0, 0]}
    have hm : ∀ (w : Fin 3 → ℝ) (z : Fin 3 → Fin 3 → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        (∀ i, z i ∈ S) → ∑ i, w i • z i = x → x ∈ convexHull ℝ S := by
      intro w z hw h1 hz hx
      rw [← hx]
      exact (convex_convexHull ℝ S).sum_mem (fun i _ => hw i) h1
        (fun i _ => subset_convexHull ℝ S (hz i))
    rcases le_total 0 (x 1) with h | h
    · apply hm ![-x 0 - 2 * x 1, 2 * x 1, 1 + x 0]
        ![![-1, 0, 1], ![-1, 1 / 2, 1 / 2], ![0, 0, 0]]
      · intro i; fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_three]; try ring
      · intro i; fin_cases i <;> simp [S]
      · funext k; fin_cases k <;> simp [Fin.sum_univ_three] <;> linarith
    · apply hm ![x 1 - x 0, -2 * x 1, 1 + x 0 + x 1]
        ![![-1, 0, 1], ![-1 / 2, -1 / 2, 1], ![0, 0, 0]]
      · intro i; fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_three]; try ring
      · intro i; fin_cases i <;> simp [S]
      · funext k; fin_cases k <;> simp [Fin.sum_univ_three] <;> linarith
  · apply convexHull_min _ ((convex_convexHull ℝ _).inter hplane)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    refine ⟨?_, ?_⟩
    · rcases hp with rfl | rfl | rfl | rfl
      · exact hseg 1 2 (1/2) (1/2) _ (by norm_num) (by norm_num) (by norm_num)
          (by funext k; fin_cases k <;> simp [vert] <;> norm_num)
      · exact hseg 1 3 (3/4) (1/4) _ (by norm_num) (by norm_num) (by norm_num)
          (by funext k; fin_cases k <;> simp [vert] <;> norm_num)
      · exact hseg 0 2 (1/4) (3/4) _ (by norm_num) (by norm_num) (by norm_num)
          (by funext k; fin_cases k <;> simp [vert] <;> norm_num)
      · exact hseg 0 3 (1/2) (1/2) _ (by norm_num) (by norm_num) (by norm_num)
          (by funext k; fin_cases k <;> simp [vert] <;> norm_num)
    · rcases hp with rfl | rfl | rfl | rfl <;> simp <;> norm_num
