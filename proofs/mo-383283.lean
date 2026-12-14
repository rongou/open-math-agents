import OMAStatements.S_mo_383283

open OMA.S_mo_383283

theorem OMA.solution : type_of% @OMA.S_mo_383283.main := by
  intro E F _ _ _ _ _ _ i hi X P Q hPX hPid hPQ θ hθ0 hθ1
  ext x
  constructor
  · rintro ⟨y, ⟨f, g, hfc, hfd, ⟨C, hC0, hC⟩, hgc, ⟨D, hD0, hD⟩, hb, ht0, htg, hfθ⟩, rfl⟩
    refine ⟨y.2, (fun z => X.subtypeL (f z)),
      (fun t => (X.comap i.toLinearMap).subtypeL (g t)), ?_, ?_, ⟨C, hC0, fun z hz => ?_⟩, ?_,
      ⟨D, hD0, fun t => ?_⟩, ?_, ?_, ?_, ?_⟩
    · exact X.subtypeL.continuous.comp_continuousOn hfc
    · exact X.subtypeL.differentiable.comp_differentiableOn hfd
    · exact hC z hz
    · exact (X.comap i.toLinearMap).subtypeL.continuous.comp hgc
    · exact hD t
    · intro t
      show ((f (1 + t * Complex.I) : X) : E) = i ((g t : X.comap i.toLinearMap) : F)
      rw [hb t]
      rfl
    · have h := (X.subtypeL.continuous.tendsto 0).comp ht0
      rw [map_zero] at h
      exact h
    · have h := ((X.comap i.toLinearMap).subtypeL.continuous.tendsto 0).comp htg
      rw [map_zero] at h
      exact h
    · show ((f θ : X) : E) = X.subtypeL y
      rw [hfθ]
      rfl
  · rintro ⟨hxX, f, g, hfc, hfd, ⟨C, hC0, hC⟩, hgc, ⟨D, hD0, hD⟩, hb, ht0, htg, hfθ⟩
    have hQ : ∀ y, Q y ∈ X.comap i.toLinearMap := fun y => by
      show i (Q y) ∈ X
      rw [← hPQ]
      exact hPX _
    set P' := P.codRestrict X hPX with hP'
    set Q' := Q.codRestrict (X.comap i.toLinearMap) hQ with hQ'
    refine ⟨⟨x, hxX⟩, ⟨fun z => P' (f z), fun t => Q' (g t), ?_, ?_,
      ⟨‖P'‖ * C, mul_nonneg P'.opNorm_nonneg hC0, fun z hz => ?_⟩, ?_,
      ⟨‖Q'‖ * D, mul_nonneg Q'.opNorm_nonneg hD0, fun t => ?_⟩, ?_, ?_, ?_, ?_⟩, rfl⟩
    · exact P'.continuous.comp_continuousOn hfc
    · exact P'.differentiable.comp_differentiableOn hfd
    · exact (P'.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC z hz) P'.opNorm_nonneg)
    · exact Q'.continuous.comp hgc
    · exact (Q'.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hD t) Q'.opNorm_nonneg)
    · intro t
      apply Subtype.ext
      show P (f (1 + t * Complex.I)) = i (Q (g t))
      rw [hb t, hPQ]
    · have h := (P'.continuous.tendsto 0).comp ht0
      rw [map_zero] at h
      exact h
    · have h := (Q'.continuous.tendsto 0).comp htg
      rw [map_zero] at h
      exact h
    · apply Subtype.ext
      show P (f θ) = x
      rw [hfθ, hPid x hxX]
