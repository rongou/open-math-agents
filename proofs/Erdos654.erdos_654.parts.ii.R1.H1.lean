import OMAReductions.R_Erdos654_erdos_654_parts_ii_R1
import Mathlib

namespace OMA.Aux_Erdos654_erdos_654_parts_ii_R1_H1

open EuclideanGeometry

/-- Squared Euclidean distance in the plane in coordinates. -/
lemma dist_sq_coord (q r : ℝ²) :
    dist q r ^ 2 = (q 0 - r 0) ^ 2 + (q 1 - r 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

end OMA.Aux_Erdos654_erdos_654_parts_ii_R1_H1

open Filter Finset EuclideanGeometry OMA.Aux_Erdos654_erdos_654_parts_ii_R1_H1 in
theorem OMA.solution : OMA.R_Erdos654_erdos_654_parts_ii_R1.H1 := by
  rintro ⟨d, N, hd, h⟩
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨1 / d, by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨N, ?_⟩
  intro n hn A hA hconc
  subst hA
  let e := A.equivFin
  let p : Fin A.card → ℝ² := fun i => (e.symm i).1
  have hpmem : ∀ i, p i ∈ A := fun i => (e.symm i).2
  have hpinj : Function.Injective p := by
    intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  have hdis : ∀ i j : Fin A.card, i ≠ j → (p i 0, p i 1) ≠ (p j 0, p j 1) := by
    intro i j hij heq
    apply hij
    apply hpinj
    have h0 := (Prod.mk.inj heq).1
    have h1 := (Prod.mk.inj heq).2
    ext k
    fin_cases k
    · exact h0
    · exact h1
  have hcirc : ∀ cx cy r2 : ℝ, (univ.filter fun i : Fin A.card =>
      (p i 0 - cx) ^ 2 + (p i 1 - cy) ^ 2 = r2).card ≤ 3 := by
    intro cx cy r2
    by_contra hcon
    have hcon' : 4 ≤ (univ.filter fun i : Fin A.card =>
        (p i 0 - cx) ^ 2 + (p i 1 - cy) ^ 2 = r2).card := not_le.1 hcon
    obtain ⟨T, hT, hT4⟩ := exists_subset_card_eq hcon'
    apply hconc (↑(T.image p))
    · intro q hq
      simp only [coe_image, Set.mem_image, mem_coe] at hq
      obtain ⟨j, _, rfl⟩ := hq
      exact mem_coe.2 (hpmem j)
    · rw [Set.ncard_coe_finset, card_image_of_injective _ hpinj, hT4]
    · refine ⟨!₂[cx, cy], Real.sqrt r2, ?_⟩
      intro q hq
      simp only [coe_image, Set.mem_image, mem_coe] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      have hj2 := (mem_filter.1 (hT hj)).2
      rw [← Real.sqrt_sq (dist_nonneg (x := p j) (y := !₂[cx, cy])), dist_sq_coord]
      simpa using congrArg Real.sqrt hj2
  obtain ⟨i, hi⟩ := h A.card hn (fun i => p i 0) (fun i => p i 1) hdis
    (fun cx cy r2 => by convert hcirc cx cy r2)
  refine ⟨p i, hpmem i, ?_⟩
  have h1 : (d + 3) * A.card < 3 * d * distinctDistancesFrom A (p i) := by
    refine lt_of_lt_of_le hi (Nat.mul_le_mul_left (3 * d) ?_)
    unfold distinctDistancesFrom
    refine le_trans (card_le_card ?_) (card_image_le (f := fun t : ℝ => t ^ 2))
    intro t ht
    simp only [mem_image, mem_erase, mem_univ, and_true] at ht ⊢
    obtain ⟨j, hj, rfl⟩ := ht
    refine ⟨dist (p j) (p i), ⟨p j, ⟨fun hh => hj (hpinj hh), hpmem j⟩, rfl⟩, ?_⟩
    rw [dist_sq_coord]
  have h2 : ((d : ℝ) + 3) * (A.card : ℝ)
      < 3 * d * (distinctDistancesFrom A (p i) : ℝ) := by exact_mod_cast h1
  have h3 : (1 / 3 + 1 / (d : ℝ)) * (A.card : ℝ)
      = ((d : ℝ) + 3) * A.card / (3 * d) := by
    field_simp
  rw [h3, div_lt_iff₀ (by positivity)]
  linarith
