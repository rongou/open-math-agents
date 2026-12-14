import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R2

/-!
# Monomial conjecture, step H1 of reduction R2: the case of Krull dimension `d ≤ 1`

Credit: @bigdegenenergy

* `d = 0`: the empty product is `1` and the ideal is `⊥`, and `1 ≠ 0` in a local ring.
* `d = 1`: from `a ^ t = a ^ (t+1) * c` we get `a ^ t * (1 - a * c) = 0`. Here `1 - a * c` is a
  unit, so `a ^ t = 0`. Every prime then contains `a`, hence contains `radical (a) = 𝔪`, so every
  prime is maximal. That gives `dim R ≤ 0`, which contradicts `dim R = 1`.
-/

theorem OMA.solution : OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R2.H1 := by
  intro R _ _ _ d hd hdim x hx t hmem
  interval_cases d
  · simp at hmem
  · simp only [Fin.prod_univ_one] at hmem
    have hr : Set.range (fun i : Fin 1 => x i ^ (t + 1)) = {x 0 ^ (t + 1)} := by
      ext y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        rw [Subsingleton.elim i 0]
      · rintro rfl
        exact ⟨0, rfl⟩
    rw [hr, Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have ha : x 0 ∈ IsLocalRing.maximalIdeal R := by
      rw [← hx]
      exact Ideal.le_radical (Ideal.subset_span ⟨0, rfl⟩)
    have hu : IsUnit (1 - x 0 * c) := by
      by_contra h
      have h1 : 1 - x 0 * c ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).2 h
      have h2 : x 0 * c ∈ IsLocalRing.maximalIdeal R := Ideal.mul_mem_right _ _ ha
      have h3 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
        simpa using Ideal.add_mem _ h1 h2
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h3)
    have h0 : x 0 ^ t * (1 - x 0 * c) = 0 := by linear_combination hc
    have hat : x 0 ^ t = 0 := (hu.mul_left_eq_zero).1 h0
    have hK : Ring.KrullDimLE 0 R := by
      apply Ring.KrullDimLE.mk₀
      intro I hI
      have hle : IsLocalRing.maximalIdeal R ≤ I := by
        rw [← hx, hI.radical_le_iff, Ideal.span_le]
        rintro y ⟨i, rfl⟩
        rw [Subsingleton.elim i 0]
        exact hI.mem_of_pow_mem t (by rw [hat]; exact I.zero_mem)
      rw [← (IsLocalRing.maximalIdeal.isMaximal R).eq_of_le hI.ne_top hle]
      exact IsLocalRing.maximalIdeal.isMaximal R
    have h := Ring.krullDimLE_iff.1 hK
    rw [hdim] at h
    norm_num at h
