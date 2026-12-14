import OMAStatements.S_mo_234984

/-!
Proof of mo-234984.
Credit: @yhay81

If `f > 0` everywhere then `f' = f ∘ f > 0`, so `f` is strictly increasing. Hence
`f' x = f (f x) > f 0` for every `x`, because `f x > 0`. The mean value theorem on `[-1, 0]`
gives `f 0 - f (-1) = f' ξ > f 0`, so `f (-1) < 0`, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_234984.main := by
  intro f hd hf hpos
  obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f (by norm_num : (-1 : ℝ) < 0)
    hd.continuous.continuousOn (hd.differentiableOn.mono Set.Ioo_subset_Icc_self)
  have h1 : f 0 < deriv f c := by
    rw [hf c]; exact strictMono_of_deriv_pos (fun x => by rw [hf x]; exact hpos _) (hpos c)
  rw [hc] at h1
  norm_num at h1
  linarith [hpos (-1)]
