import OMAStatements.S_mo_84505

open Real OMA.S_mo_84505

theorem OMA.solution : type_of% @OMA.S_mo_84505.main := by
  rintro n k a b c d hne
  let L := {X : Matrix (Fin n) (Fin n) ℝ | ∀ s,
    X (a s) (c s) + X (b s) (d s) < X (a s) (d s) + X (b s) (c s)}
  have e : (fun X i j => -exp (X i j)) '' L = region a b c d := Set.ext fun B => ⟨by
    rintro ⟨X, hX, rfl⟩
    exact ⟨fun _ _ => neg_lt_zero.2 (exp_pos _), fun s => by simpa [← exp_add] using hX s⟩,
    fun ⟨h1, h2⟩ => ⟨fun i j => log (-B i j), fun s => by
      have p := fun i j => neg_pos.2 (h1 i j)
      dsimp [L]; rw [← log_mul (p _ _).ne' (p _ _).ne', ← log_mul (p _ _).ne' (p _ _).ne']
      exact log_lt_log (mul_pos (p _ _) (p _ _)) (by simpa using h2 s),
      by ext i j; simp only [exp_log (neg_pos.2 (h1 i j)), neg_neg]⟩⟩
  rw [← e] at hne ⊢
  exact ((show Convex ℝ L from fun X hX Y hY u v hu hv h1 s => by
    have := hX s; have := hY s; simp; rcases hu.eq_or_lt with rfl | _ <;> nlinarith).isPathConnected
    hne.of_image).image (continuous_pi fun _ => continuous_pi fun _ => by fun_prop)
