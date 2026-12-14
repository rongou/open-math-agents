import OMAStatements.S_mo_417259

theorem OMA.solution : type_of% @OMA.S_mo_417259.main := by
  intro X _ _ P Q p q c s hcs hs hP hQ hpP hqQ hp_tot hq_tot
  have hs0 : s ≠ 0 := hs.ne'
  constructor
  · rintro ⟨h, F, hEmb, hFP, hFQ, hpF, hqF⟩
    refine ⟨h, ?_, ?_, ?_⟩
    · intro a
      have h1 := congr_arg Prod.fst (hFP a)
      have h2 := congr_arg Prod.fst (hFQ a)
      exact h1.symm.trans h2
    · intro a b hab
      have hPab : (P a).2 = (P b).2 := congr_arg Prod.snd (hpP a b hab)
      have hFa : (F a).2.1 = (P a).2 := congr_arg Prod.snd (hFP a)
      have hFb : (F b).2.1 = (P b).2 := congr_arg Prod.snd (hFP b)
      have hQa : (Q (h a)).2 = c * (F a).2.1 + s * (F a).2.2 := (congr_arg Prod.snd (hFQ a)).symm
      have hQb : (Q (h b)).2 = c * (F b).2.1 + s * (F b).2.2 := (congr_arg Prod.snd (hFQ b)).symm
      have hlt : s * (F b).2.2 < s * (F a).2.2 := mul_lt_mul_of_pos_left (hpF a b hab) hs
      have hFeq : (F a).2.1 = (F b).2.1 := by linarith
      rw [hFeq] at hQa
      linarith
    · intro a b hab
      have hQab : (Q (h a)).2 = (Q (h b)).2 := congr_arg Prod.snd (hqQ (h a) (h b) hab)
      have hFa : (F a).2.1 = (P a).2 := congr_arg Prod.snd (hFP a)
      have hFb : (F b).2.1 = (P b).2 := congr_arg Prod.snd (hFP b)
      have hQa : (Q (h a)).2 = c * (F a).2.1 + s * (F a).2.2 := (congr_arg Prod.snd (hFQ a)).symm
      have hQb : (Q (h b)).2 = c * (F b).2.1 + s * (F b).2.2 := (congr_arg Prod.snd (hFQ b)).symm
      have h1 : s * (s * (F b).2.1 - c * (F b).2.2) < s * (s * (F a).2.1 - c * (F a).2.2) :=
        mul_lt_mul_of_pos_left (hqF a b hab) hs
      have h2 : c * (c * (F a).2.1 + s * (F a).2.2) = c * (c * (F b).2.1 + s * (F b).2.2) := by
        rw [← hQa, ← hQb, hQab]
      have h3 : (c * c + s * s) * (F b).2.1 < (c * c + s * s) * (F a).2.1 := by linarith
      have hcs' : c * c + s * s = 1 := by linear_combination hcs
      rw [hcs', one_mul, one_mul] at h3
      linarith
  · rintro ⟨h, h1, hpQ, hqP⟩
    let F : X → ℝ × (ℝ × ℝ) := fun a => ((P a).1, ((P a).2, ((Q (h a)).2 - c * (P a).2) / s))
    have hF_cont : Continuous F := by
      refine Continuous.prodMk (continuous_fst.comp hP) ?_
      refine Continuous.prodMk (continuous_snd.comp hP) ?_
      exact (((continuous_snd.comp (hQ.comp h.continuous)).sub
        (continuous_const.mul (continuous_snd.comp hP))).div_const s)
    have hF_inj : Function.Injective F := by
      intro a b hab
      by_contra hne
      have hfst : (P a).1 = (P b).1 := congr_arg (fun x : ℝ × ℝ × ℝ => x.1) hab
      have hsnd1 : (P a).2 = (P b).2 := congr_arg (fun x : ℝ × ℝ × ℝ => x.2.1) hab
      have hPeq : P a = P b := Prod.ext hfst hsnd1
      have hsnd2 : ((Q (h a)).2 - c * (P a).2) / s = ((Q (h b)).2 - c * (P b).2) / s :=
        congr_arg (fun x : ℝ × ℝ × ℝ => x.2.2) hab
      have hQeq2 : (Q (h a)).2 = (Q (h b)).2 := by
        have hmul := congr_arg (· * s) hsnd2
        field_simp [hs0] at hmul
        rw [hsnd1] at hmul
        linarith
      rcases hp_tot a b hne hPeq with hpab | hpba
      · exact absurd (hpQ a b hpab) (by linarith)
      · exact absurd (hpQ b a hpba) (by linarith)
    refine ⟨h, F, (hF_cont.isClosedEmbedding hF_inj).isEmbedding, ?_, ?_, ?_, ?_⟩
    · intro a
      exact Prod.eta (P a)
    · intro a
      apply Prod.ext
      · exact h1 a
      · dsimp [F]
        field_simp [hs0]
        ring
    · intro a b hab
      have hPeq : (P a).2 = (P b).2 := congr_arg Prod.snd (hpP a b hab)
      have hlt : (Q (h b)).2 < (Q (h a)).2 := hpQ a b hab
      dsimp [F]
      rw [div_lt_div_iff_of_pos_right hs, hPeq]
      linarith
    · intro a b hab
      have hQeq : (Q (h a)).2 = (Q (h b)).2 := congr_arg Prod.snd (hqQ (h a) (h b) hab)
      have hlt : (P b).2 < (P a).2 := hqP a b hab
      dsimp [F]
      have hdiff : (s * (P a).2 - c * (((Q (h a)).2 - c * (P a).2) / s)) -
          (s * (P b).2 - c * (((Q (h b)).2 - c * (P b).2) / s)) =
          ((P a).2 - (P b).2) / s := by
        field_simp [hs0]
        linear_combination ((P a).2 - (P b).2) * hcs - c * hQeq
      have hpos : 0 < ((P a).2 - (P b).2) / s := div_pos (sub_pos.mpr hlt) hs
      linarith
