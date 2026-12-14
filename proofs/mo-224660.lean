import OMAStatements.S_mo_224660

/-!
Variation of constants for `Y = X - N`, with `Y' = A Y + (A N + b)`.
Let `k s = G s (A s (N s) + b s)` (continuous, so `∫₀ᵗ k` has derivative `k t`).
* `⇒`: `Z t = G t (Y t) - ∫₀ᵗ k` has derivative `0`, so `Z t = Z 0 = v`; applying `F t` gives
  `Y t = F t (v + ∫₀ᵗ k)`.
* `⇐`: differentiate `F t (v + ∫₀ᵗ k)` by the product rule; one simp call matches it with `A X + b`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_224660.main := by
  intro n A F G b N X v hA hb hN hN0 hF hG hF0 hG0 hFG
  have hint := fun t => ((continuous_iff_continuousAt.2 fun t => (hG t).continuousAt).clm_apply
    ((hA.clm_apply hN).add hb)).integral_hasStrictDerivAt 0 t |>.hasDerivAt
  refine ⟨fun ⟨hX0, hY⟩ t => ?_, fun hX => ⟨by simp [hX, hN0, hF0], fun t => ?_⟩⟩
  · have hZ := fun t => (((hG t).clm_apply (hY t)).sub (hint t)).congr_deriv (g' := 0) (by simp; abel)
    have := congrArg (F t)
      (is_const_of_deriv_eq_zero (fun s => (hZ s).differentiableAt) (fun s => (hZ s).deriv) t 0)
    simp [hFG, hX0, hN0, hG0] at this ⊢
    rw [← this]; abel
  · simpa [hX, hFG, add_comm, add_left_comm, add_assoc] using (hF t).clm_apply ((hint t).const_add v)
