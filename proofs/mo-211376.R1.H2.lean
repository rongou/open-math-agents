import OMAReductions.R_mo_211376_R1

-- Credit: @longvvy

open OMA.S_mo_211376 OMA.R_mo_211376_R1 Affine NormedSpace
open scoped RealInnerProductSpace

theorem OMA.solution : OMA.R_mo_211376_R1.H2 := by
  classical
  intro d _ s hs hc
  obtain ⟨ell, he⟩ := hs
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let c : Space d := ((d : ℝ) + 1)⁻¹ • ∑ j, s.points j
  let v (i : Fin (d + 1)) := s.points i - c
  have hv : ∑ j, v j = 0 := by
    have hmul : ((d : ℝ) + 1) * ((d : ℝ) + 1)⁻¹ = 1 :=
      mul_inv_cancel₀ (by positivity)
    simp only [v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one]
    simp [c, smul_smul, hmul]
  have hdist (i j : Fin (d + 1)) (h : i ≠ j) : ‖v i - v j‖ = ell := by
    simpa [v, sub_sub_sub_cancel_right, dist_eq_norm] using he i j h
  have hell : 0 < ell := by
    let j : Fin (d + 1) := ⟨1, by have := Nat.pos_of_ne_zero (NeZero.ne d); omega⟩
    have hne : (0 : Fin (d + 1)) ≠ j := by
      intro h
      have hz : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    rw [← he 0 j hne]
    exact dist_pos.mpr (fun h => hne (s.independent.injective h))
  -- Summing the squared edge lengths gives the Gram matrix of the centered vertices.
  have hrow (i : Fin (d + 1)) :
      (d : ℝ) * ell ^ 2 = ((d : ℝ) + 1) * ‖v i‖ ^ 2 + ∑ j, ‖v j‖ ^ 2 := by
    have hz : (∑ j, ⟪v i, v j⟫) = 0 := by rw [← inner_sum, hv, inner_zero_right]
    have heq : (∑ j, ‖v i - v j‖ ^ 2) = ∑ j, if j = i then 0 else ell ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · simp [h]
      · simp [h, hdist i j (Ne.symm h)]
    have hcard : (∑ j : Fin (d + 1), if j = i then (0 : ℝ) else ell ^ 2) =
        (d : ℝ) * ell ^ 2 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      rw [Finset.sum_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj))]
      simp [Finset.card_erase_of_mem (Finset.mem_univ i), nsmul_eq_mul]
    rw [hcard] at heq
    rw [← heq]
    simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_zero, sub_zero]
  let R := ‖v 0‖
  have hR (i : Fin (d + 1)) : ‖v i‖ = R := by
    have hh : ((d : ℝ) + 1) * ‖v i‖ ^ 2 = ((d : ℝ) + 1) * R ^ 2 := by
      linarith only [hrow i, hrow 0]
    have hsquare := mul_left_cancel₀ (show (d : ℝ) + 1 ≠ 0 by positivity) hh
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsquare
  have hscale : (d : ℝ) * ell ^ 2 = 2 * ((d : ℝ) + 1) * R ^ 2 := by
    have hh := hrow 0
    simp only [hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hh
    linarith only [hh]
  have hRpos : 0 < R := by
    have hpos : 0 < (d : ℝ) * ell ^ 2 := by positivity
    by_contra! hn
    have hz : R = 0 := le_antisymm hn (norm_nonneg _)
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hscale
    exact hpos.ne' hscale
  have hgram (i j : Fin (d + 1)) (h : i ≠ j) :
      ⟪v i, v j⟫ = R ^ 2 - ell ^ 2 / 2 := by
    have hsq := norm_sub_sq_real (v i) (v j)
    rw [hdist i j h, hR i, hR j] at hsq
    linarith only [hsq]

  -- Use the signed-distance description of the facets from the parent reduction.
  let raw (i : Fin (d + 1)) : Space d :=
    s.points i -ᵥ EuclideanGeometry.orthogonalProjection
      (affineSpan ℝ (s.points '' {i}ᶜ)) (s.points i)
  let u (i : Fin (d + 1)) := -normalize (raw i)
  have offset (i : Fin (d + 1)) (x : Space d) :
      s.signedInfDist i x = s.inradius - ⟪u i, x⟫ := by
    have hh := s.signedInfDist_incenter i
    rw [hc] at hh
    rw [← hh]
    have diff : s.signedInfDist i x - s.signedInfDist i 0 = -⟪u i, x⟫ := by
      simp only [Simplex.signedInfDist, AffineSubspace.signedInfDist_def, signedDist_apply_apply,
        vsub_eq_sub, u, raw, inner_neg_left, neg_neg, inner_sub_right, inner_zero_right]
      ring
    linarith only [diff]
  have hheight (i : Fin (d + 1)) : 0 < s.signedInfDist i (s.points i) := by
    simpa only [Simplex.signedInfDist_apply_self, Simplex.height, Simplex.altitudeFoot,
      dist_eq_norm_vsub] using s.height_pos i
  have unit (i : Fin (d + 1)) : ‖u i‖ = 1 := by
    rw [show u i = -normalize (raw i) from rfl, norm_neg, norm_normalize_eq_one_iff]
    intro hz
    have hh := hheight i
    dsimp only [raw] at hz
    simp only [Simplex.signedInfDist, AffineSubspace.signedInfDist_def, signedDist_apply_apply,
      hz, NormedSpace.normalize_zero_eq_zero, inner_zero_left] at hh
    exact (lt_irrefl 0) hh
  have hu (i : Fin (d + 1)) : u i = -(1 / R) • v i := by
    let H := s.signedInfDist i (s.points i)
    let k := -(H / (ell ^ 2 / 2))
    have hk : k * (ell ^ 2 / 2) = -H := by
      dsimp [k]
      field_simp
    have hkn : k < 0 := neg_neg_of_pos (div_pos (hheight i) (by positivity))
    let w := u i - k • v i
    have hdiff (j : Fin (d + 1)) : ⟪w, s.points j⟫ = ⟪w, s.points i⟫ := by
      by_cases hj : j = i
      · simp [hj]
      have hjv := offset i (s.points j)
      rw [s.signedInfDist_apply_of_ne hj] at hjv
      have hiv := offset i (s.points i)
      have hp : ⟪v i, s.points i⟫ - ⟪v i, s.points j⟫ = ell ^ 2 / 2 := by
        have aux := hgram i j (Ne.symm hj)
        have hself : ⟪v i, v i⟫ = R ^ 2 := by rw [real_inner_self_eq_norm_sq, hR]
        change ⟪v i, s.points j - c⟫ = _ at aux
        change ⟪v i, s.points i - c⟫ = _ at hself
        rw [inner_sub_right] at aux hself
        linarith only [aux, hself]
      simp only [w, inner_sub_left, real_inner_smul_left]
      change H = _ at hiv
      have hm := congrArg (k * ·) hp
      rw [mul_sub, hk] at hm
      linarith only [hm, hjv, hiv]
    -- The vertices affinely span the space, so a linear form constant on them is zero.
    have hconst (x : Space d) : ⟪w, x⟫ = ⟪w, s.points i⟫ := by
      have hx : x ∈ affineSpan ℝ (Set.range s.points) := by
        rw [s.span_eq_top (by simp [Space])]
        trivial
      obtain ⟨a, ha, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx
      rw [Finset.affineCombination_eq_linear_combination _ _ _ ha]
      simp only [inner_sum, real_inner_smul_right, hdiff,
        ← Finset.sum_mul, ha, one_mul]
    have hzero : w = 0 := by
      have h := (hconst w).trans (hconst 0).symm
      simpa [real_inner_self_eq_norm_sq] using h
    have heq : u i = k • v i := sub_eq_zero.mp hzero
    have hn := unit i
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_neg hkn, hR] at hn
    have hcoef : k = -(1 / R) := by
      calc
        k = -(-k) := (neg_neg k).symm
        _ = -(1 / R) := congrArg Neg.neg ((eq_div_iff hRpos.ne').2 hn)
    rw [heq, hcoef]
  refine ⟨u, unit, ?_, ?_⟩
  · intro i j hij
    rw [hu i, hu j, real_inner_smul_left, real_inner_smul_right, hgram _ _ hij]
    have hcross : (d : ℝ) * (R ^ 2 - ell ^ 2 / 2) = -(R ^ 2) := by
      nlinarith only [hscale]
    field_simp
    nlinarith only [hcross]
  · ext x
    rw [closed_iff]
    change (¬ ∃ i, s.inradius < ⟪u i, x⟫) ↔ _
    simp [offset, sub_nonneg]
