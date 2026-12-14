import OMAReductions.R_mse_5038841_R1

-- Step mse-5038841.R1.H1: hypothesis H1 of reduction mse-5038841.R1
-- Credit: @shanyao114

private def hits : ℕ → ℕ → Bool
  | 0, n => n == 1
  | k + 1, n => n == 1 || hits k (match n % 2 with | 0 => n / 2 | _ => 3 * n + 1)

theorem OMA.solution : OMA.R_mse_5038841_R1.H1 := by
  have hv : ∀ i : Fin 999, hits 178 (i.1 + 1) = true := by decide +kernel
  have hr : ∀ k n, hits k n = true → Relation.ReflTransGen OMA.S_mse_5038841.Move n 1 := by
    intro k
    induction k with
    | zero => intro n h; simp only [hits, beq_iff_eq] at h; subst h; exact .refl
    | succ k ih =>
      intro n h
      simp only [hits, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | h
      · exact .refl
      · refine .head ?_ (ih _ h)
        rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp only [e]
        · exact Or.inl ⟨Nat.even_iff.2 e, rfl⟩
        · exact Or.inr (Or.inr ⟨Nat.odd_iff.2 e, rfl⟩)
  intro n h0 h1
  exact Nat.sub_add_cancel h0 ▸ hr 178 _ (hv ⟨n - 1, by omega⟩)
