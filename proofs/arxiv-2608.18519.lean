import OMAStatements.S_arxiv_2608_18519

-- Problem: The radial derivative on the graded Möbius algebra
-- Upstream: formal-conjectures statements/arxiv-2608.18519.lean:0 (declaration OMA.S_arxiv_2608_18519.main)
-- Credit: @tomo3141592653 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2608_18519 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_18519.main := by
  intro L _ _ _ rank beta hb hr hat
  have key : ∀ (x a : L), a ∈ outsideAtoms x → rank (x ⊔ a) = rank x + 1 := by
    intro x a ha
    simp only [outsideAtoms, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact hr x a ha.1 ha.2
  constructor
  · funext x
    simp only [radialDerivative, Pi.zero_apply]
    rw [Finset.sum_eq_zero, zero_div]
    intro a ha
    simp [radial, key x a ha]
  · intro k hk
    funext x
    simp only [radialDerivative]
    by_cases h : rank x = k
    · have hne : (outsideAtoms x).Nonempty := by
        obtain ⟨a, ha⟩ := hat x (by rintro rfl; omega)
        exact ⟨a, by simpa only [outsideAtoms, Finset.mem_filter, Finset.mem_univ, true_and] using ha⟩
      have hc : ((outsideAtoms x).card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
      have ht : ∀ a ∈ outsideAtoms x,
          (rank (x ⊔ a) : ℝ) * (beta x / beta (x ⊔ a)) * radial rank beta (k + 1) (x ⊔ a)
            = ((k + 1 : ℕ) : ℝ) * beta x :=
        fun a ha => by
        simp only [radial, key x a ha, h, if_true]
        field_simp [hb (x ⊔ a)]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
      simp only [radial, h, if_true]
      field_simp
    · have ht : ∀ a ∈ outsideAtoms x,
          (rank (x ⊔ a) : ℝ) * (beta x / beta (x ⊔ a)) * radial rank beta (k + 1) (x ⊔ a) = 0 :=
        fun a ha => by
        simp only [radial, key x a ha, if_neg (by omega : ¬ (rank x + 1 = k + 1)), mul_zero]
      rw [Finset.sum_eq_zero ht, zero_div]
      simp [radial, h]
