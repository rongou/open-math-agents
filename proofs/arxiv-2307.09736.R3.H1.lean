import OMAReductions.R_arxiv_2307_09736_R3

/-!
Credit: @bigdegenenergy

Step H1 of reduction R3 for arxiv-2307.09736: Sylvester-type symmetric Hadamard
matrices of order `2 ^ k`, built as `H i j = ∏ t, (-1)^(i t && j t)` on `Fin k → Bool`
and transported to `Fin (2 ^ k)`.
-/

theorem sylvester_aux (k : ℕ) :
    ∃ H : Matrix (Fin k → Bool) (Fin k → Bool) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → ∑ l, H i l * H j l = 0 := by
  refine ⟨Matrix.of fun i j => ∏ t, (if (i t && j t) = true then (-1 : ℤ) else 1), ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.prod_congr rfl (fun x _ => by simp only [Bool.and_comm])
  · intro i j
    simp only [Matrix.of_apply]
    refine Finset.prod_induction _ (fun x => x = 1 ∨ x = -1) ?_ (Or.inl rfl) ?_
    · intro a b ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
    · intro t _
      by_cases h : (i t && j t) = true <;> simp [h]
  · intro i j hij
    obtain ⟨t, ht⟩ : ∃ t, i t ≠ j t := by
      by_contra h
      exact hij (funext fun s => by by_contra hs; exact h ⟨s, hs⟩)
    simp only [Matrix.of_apply]
    have h1 : ∀ l : Fin k → Bool,
        (∏ s, if (i s && l s) = true then (-1 : ℤ) else 1) *
          (∏ s, if (j s && l s) = true then (-1 : ℤ) else 1) =
        ∏ s, ((if (i s && l s) = true then (-1 : ℤ) else 1) *
          (if (j s && l s) = true then (-1 : ℤ) else 1)) :=
      fun l => (Finset.prod_mul_distrib).symm
    simp_rw [h1]
    have key := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset Bool))
      (fun s b => ((if (i s && b) = true then (-1 : ℤ) else 1) *
          (if (j s && b) = true then (-1 : ℤ) else 1)))
    rw [Fintype.piFinset_univ] at key
    rw [← key]
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    rw [Fintype.sum_bool]
    cases hi : i t <;> cases hj : j t <;> simp_all

theorem OMA.solution : OMA.R_arxiv_2307_09736_R3.H1 := by
  intro k
  obtain ⟨H, hs, hpm, ho⟩ := sylvester_aux k
  let e : Fin (2 ^ k) ≃ (Fin k → Bool) := Fintype.equivOfCardEq (by simp)
  refine ⟨Matrix.of fun a b => H (e a) (e b), ?_, ?_, ?_⟩
  · ext a b
    exact hs.apply (e a) (e b)
  · intro i j
    exact hpm (e i) (e j)
  · intro i j hij
    have h := ho (e i) (e j) (e.injective.ne hij)
    rw [← h]
    simp only [Matrix.of_apply]
    exact Equiv.sum_comp e (fun l => H (e i) l * H (e j) l)
