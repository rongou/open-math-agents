import OMAStatements.S_arxiv_2205_04508

-- Credit: @Oceanswave
/-! Direct proof of `arxiv-2205.04508`: a periodic word in a totally ordered group has a strictly decreasing prefix subsequence iff its period value is `< 1`. -/

open OMA.S_arxiv_2205_04508

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_04508.main := by
  intro C G _ _ _ _ val word hne
  have hL : 0 < word.length := List.length_pos_of_ne_nil hne
  set g := (word.map val).prod
  constructor
  · rintro ⟨f, hmono, hanti⟩
    by_contra! hlt
    have hpow : Monotone (fun k => g ^ k) := monotone_nat_of_le_succ fun k => by
      simpa only [one_mul, ← pow_succ'] using mul_le_mul_left hlt (g ^ k)
    obtain ⟨a, b, hab, hmod⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n => (⟨f n % word.length, Nat.mod_lt _ hL⟩ : Fin word.length))
    have hcontra : ∀ {i j : ℕ}, i < j → f i % word.length = f j % word.length → False := fun hij hrem =>
      not_lt_of_ge (by
        dsimp only [prefixValue]; rw [hrem]
        exact mul_le_mul_left (hpow (Nat.div_le_div_right (hmono hij).le)) _) (hanti hij)
    exact (lt_or_gt_of_ne hab).elim (fun h => hcontra h (congrArg Fin.val hmod)) (fun h => hcontra h (congrArg Fin.val hmod).symm)
  · intro hg
    have hval : ∀ k, prefixValue val word (k * word.length) = g ^ k := fun k => by
      simp only [prefixValue, Nat.mul_div_cancel k hL,
        Nat.mod_eq_zero_of_dvd (dvd_mul_left word.length k), List.take_zero, List.map_nil, List.prod_nil, mul_one]
      rfl
    refine ⟨fun k => k * word.length, fun _ _ h => Nat.mul_lt_mul_of_pos_right h hL, strictAnti_nat_of_succ_lt fun k => ?_⟩
    rw [hval (k + 1), hval k]
    simpa only [← pow_succ, mul_one] using mul_lt_mul_right hg (g ^ k)
