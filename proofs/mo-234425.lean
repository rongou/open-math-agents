import OMAStatements.S_mo_234425

namespace OMA.S_mo_234425

private def vec3 {K : Type} (x0 x1 x2 : K) : Fin 3 → K
  | 0 => x0
  | 1 => x1
  | 2 => x2

private lemma sym3_ext {K : Type} {M N : Sym3 K}
    (h00 : M.a00 = N.a00) (h11 : M.a11 = N.a11) (h22 : M.a22 = N.a22)
    (h01 : M.a01 = N.a01) (h02 : M.a02 = N.a02) (h12 : M.a12 = N.a12) : M = N := by
  cases M
  cases N
  congr

private lemma detSym3_secant {K : Type} [CommRing K] (u v : Fin 3 → K) (c₁ c₂ : K) :
    detSym3 (sym3Add (sym3Smul c₁ (veronese u)) (sym3Smul c₂ (veronese v))) = 0 := by
  unfold detSym3 sym3Add sym3Smul veronese
  ring

private lemma secant_of_det_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (M : Sym3 K) (hdet : detSym3 M = 0) : IsSecantPoint M := by
  by_cases h00 : M.a00 ≠ 0
  · set r11 : K := M.a11 - M.a00⁻¹ * (M.a01 * M.a01)
    set r22 : K := M.a22 - M.a00⁻¹ * (M.a02 * M.a02)
    set r12 : K := M.a12 - M.a00⁻¹ * (M.a01 * M.a02)
    have hminor : r11 * r22 - r12 * r12 = 0 := by
      have hd : detSym3 M = 0 := hdet
      unfold detSym3 at hd
      dsimp only [r11, r22, r12]
      have hmul : M.a00 * (M.a00 * ((M.a11 - M.a00⁻¹ * (M.a01 * M.a01)) *
          (M.a22 - M.a00⁻¹ * (M.a02 * M.a02)) -
          (M.a12 - M.a00⁻¹ * (M.a01 * M.a02)) * (M.a12 - M.a00⁻¹ * (M.a01 * M.a02)))) = 0 := by
        calc M.a00 * (M.a00 * ((M.a11 - M.a00⁻¹ * (M.a01 * M.a01)) *
              (M.a22 - M.a00⁻¹ * (M.a02 * M.a02)) -
              (M.a12 - M.a00⁻¹ * (M.a01 * M.a02)) * (M.a12 - M.a00⁻¹ * (M.a01 * M.a02))))
            = M.a00 * (M.a00 * (M.a11 * M.a22 - M.a12 * M.a12) -
                M.a01 * (M.a01 * M.a22 - M.a12 * M.a02) +
                M.a02 * (M.a01 * M.a12 - M.a11 * M.a02)) := by
              field_simp [h00]
              ring
          _ = M.a00 * 0 := by rw [hd]
          _ = 0 := mul_zero _
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h00)).resolve_left h00
    by_cases hr11 : r11 ≠ 0
    · refine ⟨vec3 M.a00 M.a01 M.a02, vec3 0 r11 r12, M.a00⁻¹, r11⁻¹, ?_⟩
      apply sym3_ext <;> dsimp only [sym3Add, sym3Smul, veronese, vec3]
      · field_simp [h00]; ring
      · field_simp [h00, hr11]; dsimp only [r11]; field_simp [h00]; ring
      · have hr22 : r12 * r12 = r11 * r22 := (sub_eq_zero.mp hminor).symm
        rw [hr22]
        have h1 : r11⁻¹ * (r11 * r22) = r22 := by field_simp [hr11]
        rw [h1]
        dsimp only [r22]
        ring
      · field_simp [h00]; ring
      · field_simp [h00]; ring
      · have h1 : r11⁻¹ * (r11 * r12) = r12 := by field_simp [hr11]
        rw [h1]
        dsimp only [r12]
        ring
    · push Not at hr11
      have hr12sq : r12 * r12 = 0 := by
        rw [hr11, zero_mul, zero_sub, neg_eq_zero] at hminor
        exact hminor
      have hr12 : r12 = 0 := mul_self_eq_zero.mp hr12sq
      refine ⟨vec3 M.a00 M.a01 M.a02, vec3 0 0 1, M.a00⁻¹, r22, ?_⟩
      apply sym3_ext <;> dsimp only [sym3Add, sym3Smul, veronese, vec3]
      · field_simp [h00]; ring
      · have h1 : M.a11 = M.a00⁻¹ * (M.a01 * M.a01) := sub_eq_zero.mp hr11
        rw [h1]; ring
      · dsimp only [r22]; ring
      · field_simp [h00]; ring
      · field_simp [h00]; ring
      · have h1 : M.a12 = M.a00⁻¹ * (M.a01 * M.a02) := sub_eq_zero.mp hr12
        rw [h1]; ring
  · push Not at h00
    by_cases h11 : M.a11 ≠ 0
    · set r00 : K := -M.a11⁻¹ * (M.a01 * M.a01)
      set r22 : K := M.a22 - M.a11⁻¹ * (M.a12 * M.a12)
      set r02 : K := M.a02 - M.a11⁻¹ * (M.a01 * M.a12)
      have hminor : r00 * r22 - r02 * r02 = 0 := by
        have hd : detSym3 M = 0 := hdet
        unfold detSym3 at hd
        rw [h00] at hd
        dsimp only [r00, r22, r02]
        have hmul : M.a11 * (M.a11 * ((-M.a11⁻¹ * (M.a01 * M.a01)) *
            (M.a22 - M.a11⁻¹ * (M.a12 * M.a12)) -
            (M.a02 - M.a11⁻¹ * (M.a01 * M.a12)) * (M.a02 - M.a11⁻¹ * (M.a01 * M.a12)))) = 0 := by
          calc M.a11 * (M.a11 * ((-M.a11⁻¹ * (M.a01 * M.a01)) *
                (M.a22 - M.a11⁻¹ * (M.a12 * M.a12)) -
                (M.a02 - M.a11⁻¹ * (M.a01 * M.a12)) * (M.a02 - M.a11⁻¹ * (M.a01 * M.a12))))
              = M.a11 * (0 * (M.a11 * M.a22 - M.a12 * M.a12) -
                  M.a01 * (M.a01 * M.a22 - M.a12 * M.a02) +
                  M.a02 * (M.a01 * M.a12 - M.a11 * M.a02)) := by
                field_simp [h11]
                ring
            _ = M.a11 * 0 := by rw [hd]
            _ = 0 := mul_zero _
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h11)).resolve_left h11
      by_cases hr00 : r00 ≠ 0
      · refine ⟨vec3 M.a01 M.a11 M.a12, vec3 r00 0 r02, M.a11⁻¹, r00⁻¹, ?_⟩
        apply sym3_ext <;> dsimp only [sym3Add, sym3Smul, veronese, vec3]
        · rw [h00]
          have h1 : r00⁻¹ * (r00 * r00) = r00 := by field_simp [hr00]
          rw [h1]; dsimp only [r00]; ring
        · field_simp [h11]; ring
        · have hr22 : r02 * r02 = r00 * r22 := (sub_eq_zero.mp hminor).symm
          rw [hr22]
          have h1 : r00⁻¹ * (r00 * r22) = r22 := by field_simp [hr00]
          rw [h1]; dsimp only [r22]; ring
        · field_simp [h11]; ring
        · have h1 : r00⁻¹ * (r00 * r02) = r02 := by field_simp [hr00]
          rw [h1]; dsimp only [r02]; ring
        · field_simp [h11]; ring
      · push Not at hr00
        have hr02sq : r02 * r02 = 0 := by
          rw [hr00, zero_mul, zero_sub, neg_eq_zero] at hminor
          exact hminor
        have hr02 : r02 = 0 := mul_self_eq_zero.mp hr02sq
        refine ⟨vec3 M.a01 M.a11 M.a12, vec3 0 0 1, M.a11⁻¹, r22, ?_⟩
        apply sym3_ext <;> dsimp only [sym3Add, sym3Smul, veronese, vec3]
        · rw [h00]
          have h1 : M.a11⁻¹ * (M.a01 * M.a01) = 0 := by
            dsimp only [r00] at hr00
            have h2' : -(M.a11⁻¹ * (M.a01 * M.a01)) = 0 := by
              calc -(M.a11⁻¹ * (M.a01 * M.a01)) = -M.a11⁻¹ * (M.a01 * M.a01) := by ring
                _ = 0 := hr00
            exact neg_eq_zero.mp h2'
          rw [h1]; ring
        · field_simp [h11]; ring
        · dsimp only [r22]; ring
        · field_simp [h11]; ring
        · have h1 : M.a02 = M.a11⁻¹ * (M.a01 * M.a12) := sub_eq_zero.mp hr02
          rw [h1]; ring
        · field_simp [h11]; ring
    · push Not at h11
      by_cases h22 : M.a22 ≠ 0
      · set r00 : K := -M.a22⁻¹ * (M.a02 * M.a02)
        set r11 : K := -M.a22⁻¹ * (M.a12 * M.a12)
        set r01 : K := M.a01 - M.a22⁻¹ * (M.a02 * M.a12)
        have hminor : r00 * r11 - r01 * r01 = 0 := by
          have hd : detSym3 M = 0 := hdet
          unfold detSym3 at hd
          rw [h00, h11] at hd
          dsimp only [r00, r11, r01]
          have hmul : M.a22 * (M.a22 * ((-M.a22⁻¹ * (M.a02 * M.a02)) *
              (-M.a22⁻¹ * (M.a12 * M.a12)) -
              (M.a01 - M.a22⁻¹ * (M.a02 * M.a12)) * (M.a01 - M.a22⁻¹ * (M.a02 * M.a12)))) = 0 := by
            calc M.a22 * (M.a22 * ((-M.a22⁻¹ * (M.a02 * M.a02)) *
                  (-M.a22⁻¹ * (M.a12 * M.a12)) -
                  (M.a01 - M.a22⁻¹ * (M.a02 * M.a12)) * (M.a01 - M.a22⁻¹ * (M.a02 * M.a12))))
                = M.a22 * (0 * (0 * M.a22 - M.a12 * M.a12) -
                    M.a01 * (M.a01 * M.a22 - M.a12 * M.a02) +
                    M.a02 * (M.a01 * M.a12 - 0 * M.a02)) := by
                  field_simp [h22]
                  ring
              _ = M.a22 * 0 := by rw [hd]
              _ = 0 := mul_zero _
          exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h22)).resolve_left h22
        by_cases hr00 : r00 ≠ 0
        · refine ⟨vec3 M.a02 M.a12 M.a22, vec3 r00 r01 0, M.a22⁻¹, r00⁻¹, ?_⟩
          apply sym3_ext <;> dsimp only [sym3Add, sym3Smul, veronese, vec3]
          · rw [h00]
            have h1 : r00⁻¹ * (r00 * r00) = r00 := by field_simp [hr00]
            rw [h1]; dsimp only [r00]; ring
          · rw [h11]
            have hr11 : r01 * r01 = r00 * r11 := (sub_eq_zero.mp hminor).symm
            rw [hr11]
            have h1 : r00⁻¹ * (r00 * r11) = r11 := by field_simp [hr00]
            rw [h1]; dsimp only [r11]; ring
          · field_simp [h22]; ring
          · have h1 : r00⁻¹ * (r00 * r01) = r01 := by field_simp [hr00]
            rw [h1]; dsimp only [r01]; ring
          · field_simp [h22]; ring
          · field_simp [h22]; ring
        · push Not at hr00
          have hr01sq : r01 * r01 = 0 := by
            rw [hr00, zero_mul, zero_sub, neg_eq_zero] at hminor
            exact hminor
          have hr01 : r01 = 0 := mul_self_eq_zero.mp hr01sq
          refine ⟨vec3 M.a02 M.a12 M.a22, vec3 0 1 0, M.a22⁻¹, r11, ?_⟩
          apply sym3_ext <;> dsimp only [sym3Add, sym3Smul, veronese, vec3]
          · rw [h00]
            have h1 : M.a22⁻¹ * (M.a02 * M.a02) = 0 := by
              dsimp only [r00] at hr00
              have h2' : -(M.a22⁻¹ * (M.a02 * M.a02)) = 0 := by
                calc -(M.a22⁻¹ * (M.a02 * M.a02)) = -M.a22⁻¹ * (M.a02 * M.a02) := by ring
                  _ = 0 := hr00
              exact neg_eq_zero.mp h2'
            rw [h1]; ring
          · rw [h11]; dsimp only [r11]; ring
          · field_simp [h22]; ring
          · have h1 : M.a01 = M.a22⁻¹ * (M.a02 * M.a12) := sub_eq_zero.mp hr01
            rw [h1]; ring
          · field_simp [h22]; ring
          · field_simp [h22]; ring
      · push Not at h22
        have hprod : 2 * M.a01 * M.a02 * M.a12 = 0 := by
          have hd : detSym3 M = 0 := hdet
          unfold detSym3 at hd
          rw [h00, h11, h22] at hd
          calc 2 * M.a01 * M.a02 * M.a12
              = 0 * (0 * 0 - M.a12 * M.a12) -
                  M.a01 * (M.a01 * 0 - M.a12 * M.a02) +
                  M.a02 * (M.a01 * M.a12 - 0 * M.a02) := by ring
            _ = 0 := hd
        have h3 : M.a01 = 0 ∨ M.a02 = 0 ∨ M.a12 = 0 := by
          rcases mul_eq_zero.mp hprod with h12 | h12
          · rcases mul_eq_zero.mp h12 with h01 | h02
            · exact Or.inl ((mul_eq_zero.mp h01).resolve_left h2)
            · exact Or.inr (Or.inl h02)
          · exact Or.inr (Or.inr h12)
        rcases h3 with h01 | h02 | h12
        · refine ⟨vec3 M.a02 M.a12 1, vec3 M.a02 M.a12 (-1), (2 : K)⁻¹, -(2 : K)⁻¹, ?_⟩
          apply sym3_ext <;> dsimp only [sym3Add, sym3Smul, veronese, vec3]
          · rw [h00]; ring
          · rw [h11]; ring
          · rw [h22]; ring
          · rw [h01]; ring
          · field_simp [h2]; ring
          · field_simp [h2]; ring
        · refine ⟨vec3 M.a01 1 M.a12, vec3 M.a01 (-1) M.a12, (2 : K)⁻¹, -(2 : K)⁻¹, ?_⟩
          apply sym3_ext <;> dsimp only [sym3Add, sym3Smul, veronese, vec3]
          · rw [h00]; ring
          · rw [h11]; ring
          · rw [h22]; ring
          · field_simp [h2]; ring
          · rw [h02]; ring
          · field_simp [h2]; ring
        · refine ⟨vec3 1 M.a01 M.a02, vec3 (-1) M.a01 M.a02, (2 : K)⁻¹, -(2 : K)⁻¹, ?_⟩
          apply sym3_ext <;> dsimp only [sym3Add, sym3Smul, veronese, vec3]
          · rw [h00]; ring
          · rw [h11]; ring
          · rw [h22]; ring
          · field_simp [h2]; ring
          · field_simp [h2]; ring
          · rw [h12]; ring

lemma secant_iff_det_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (M : Sym3 K) :
    IsSecantPoint M ↔ detSym3 M = 0 :=
  ⟨fun ⟨u, v, c₁, c₂, hM⟩ => by rw [hM]; exact detSym3_secant u v c₁ c₂,
   secant_of_det_zero h2 M⟩

lemma proj_from_id_isomorphic {K : Type} [Field K] :
    detSym3 (sym3One (K := K)) = 1 ∧
    ¬ IsSecantPoint (sym3One (K := K)) ∧
    (∀ (u v : Fin 3 → K) (c₁ c₂ t : K),
      sym3Add (sym3Smul c₁ (veronese u)) (sym3Smul c₂ (veroneseTangent u v)) =
        sym3Smul t (sym3One (K := K)) → t = 0) := by
  have hdet1 : detSym3 (sym3One (K := K)) = 1 := by
    unfold detSym3 sym3One
    ring
  refine ⟨hdet1, ?_, ?_⟩
  · rintro ⟨u, v, c₁, c₂, hM⟩
    have h0 : detSym3 (sym3One (K := K)) = 0 := by
      rw [hM]
      exact detSym3_secant u v c₁ c₂
    rw [hdet1] at h0
    exact one_ne_zero h0
  · intro u v c₁ c₂ t hEq
    have hdetT : detSym3 (sym3Add (sym3Smul c₁ (veronese u)) (sym3Smul c₂ (veroneseTangent u v))) = 0 := by
      unfold detSym3 sym3Add sym3Smul veronese veroneseTangent
      ring
    have hdetRHS : detSym3 (sym3Smul t (sym3One (K := K))) = t * t * t := by
      unfold detSym3 sym3Smul sym3One
      ring
    rw [hEq, hdetRHS] at hdetT
    rcases mul_eq_zero.mp hdetT with hsq | ht
    · exact mul_self_eq_zero.mp hsq
    · exact ht

lemma entry_locus_orthog {K : Type} [Field K] (u v w : Fin 3 → K) (c₁ c₂ : K)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hli : LinIndep2 u v)
    (hker : sym3MulVec (sym3Add (sym3Smul c₁ (veronese u)) (sym3Smul c₂ (veronese v))) w = 0) :
    dot3 u w = 0 ∧ dot3 v w = 0 := by
  have hcomb : (c₁ * dot3 u w) • u + (c₂ * dot3 v w) • v = 0 := by
    funext i
    have hi := congr_fun hker i
    match i with
    | 0 =>
      simp only [sym3MulVec, sym3Add, sym3Smul, veronese, dot3, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      calc c₁ * (u 0 * w 0 + u 1 * w 1 + u 2 * w 2) * u 0 +
            c₂ * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) * v 0
          = (c₁ * (u 0 * u 0) + c₂ * (v 0 * v 0)) * w 0 +
            (c₁ * (u 0 * u 1) + c₂ * (v 0 * v 1)) * w 1 +
            (c₁ * (u 0 * u 2) + c₂ * (v 0 * v 2)) * w 2 := by ring
        _ = 0 := hi
    | 1 =>
      simp only [sym3MulVec, sym3Add, sym3Smul, veronese, dot3, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      calc c₁ * (u 0 * w 0 + u 1 * w 1 + u 2 * w 2) * u 1 +
            c₂ * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) * v 1
          = (c₁ * (u 0 * u 1) + c₂ * (v 0 * v 1)) * w 0 +
            (c₁ * (u 1 * u 1) + c₂ * (v 1 * v 1)) * w 1 +
            (c₁ * (u 1 * u 2) + c₂ * (v 1 * v 2)) * w 2 := by ring
        _ = 0 := hi
    | 2 =>
      simp only [sym3MulVec, sym3Add, sym3Smul, veronese, dot3, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      calc c₁ * (u 0 * w 0 + u 1 * w 1 + u 2 * w 2) * u 2 +
            c₂ * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) * v 2
          = (c₁ * (u 0 * u 2) + c₂ * (v 0 * v 2)) * w 0 +
            (c₁ * (u 1 * u 2) + c₂ * (v 1 * v 2)) * w 1 +
            (c₁ * (u 2 * u 2) + c₂ * (v 2 * v 2)) * w 2 := by ring
        _ = 0 := hi
  have ⟨h1, h2⟩ := hli _ _ hcomb
  exact ⟨(mul_eq_zero.mp h1).resolve_left hc₁, (mul_eq_zero.mp h2).resolve_left hc₂⟩

lemma entry_locus_unique_inter {K : Type} [Field K] (w₁ w₂ : Fin 3 → K)
    (hli : LinIndep2 w₁ w₂) :
    cross3 w₁ w₂ ≠ 0 ∧
    dot3 (cross3 w₁ w₂) w₁ = 0 ∧
    dot3 (cross3 w₁ w₂) w₂ = 0 ∧
    (∀ x : Fin 3 → K, dot3 x w₁ = 0 → dot3 x w₂ = 0 →
      ∃ c : K, x = c • cross3 w₁ w₂ ∧
        veronese x = sym3Smul (c * c) (veronese (cross3 w₁ w₂))) := by
  have hne : cross3 w₁ w₂ ≠ 0 := by
    intro h0
    have hc0 : w₁ 1 * w₂ 2 - w₁ 2 * w₂ 1 = 0 := congr_fun h0 0
    have hc1 : w₁ 2 * w₂ 0 - w₁ 0 * w₂ 2 = 0 := congr_fun h0 1
    have hc2 : w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0 = 0 := congr_fun h0 2
    by_cases h00 : w₁ 0 ≠ 0
    · have hcomb : w₂ 0 • w₁ + (-w₁ 0) • w₂ = 0 := by
        funext i
        match i with
        | 0 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
        | 1 =>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          calc w₂ 0 * w₁ 1 + -w₁ 0 * w₂ 1 = -(w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0) := by ring
            _ = -0 := by rw [hc2]
            _ = 0 := neg_zero
        | 2 =>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          calc w₂ 0 * w₁ 2 + -w₁ 0 * w₂ 2 = w₁ 2 * w₂ 0 - w₁ 0 * w₂ 2 := by ring
            _ = 0 := hc1
      have ⟨_, hb⟩ := hli _ _ hcomb
      exact h00 (neg_eq_zero.mp hb)
    · push Not at h00
      by_cases h01 : w₁ 1 ≠ 0
      · have hcomb : w₂ 1 • w₁ + (-w₁ 1) • w₂ = 0 := by
          funext i
          match i with
          | 0 =>
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            calc w₂ 1 * w₁ 0 + -w₁ 1 * w₂ 0 = w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0 := by ring
              _ = 0 := hc2
          | 1 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
          | 2 =>
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            calc w₂ 1 * w₁ 2 + -w₁ 1 * w₂ 2 = -(w₁ 1 * w₂ 2 - w₁ 2 * w₂ 1) := by ring
              _ = -0 := by rw [hc0]
              _ = 0 := neg_zero
        have ⟨_, hb⟩ := hli _ _ hcomb
        exact h01 (neg_eq_zero.mp hb)
      · push Not at h01
        by_cases h02 : w₁ 2 ≠ 0
        · have hcomb : w₂ 2 • w₁ + (-w₁ 2) • w₂ = 0 := by
            funext i
            match i with
            | 0 =>
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
              calc w₂ 2 * w₁ 0 + -w₁ 2 * w₂ 0 = -(w₁ 2 * w₂ 0 - w₁ 0 * w₂ 2) := by ring
                _ = -0 := by rw [hc1]
                _ = 0 := neg_zero
            | 1 =>
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
              calc w₂ 2 * w₁ 1 + -w₁ 2 * w₂ 1 = w₁ 1 * w₂ 2 - w₁ 2 * w₂ 1 := by ring
                _ = 0 := hc0
            | 2 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
          have ⟨_, hb⟩ := hli _ _ hcomb
          exact h02 (neg_eq_zero.mp hb)
        · push Not at h02
          have hcomb : (1 : K) • w₁ + (0 : K) • w₂ = 0 := by
            funext i
            match i with
            | 0 => simp [h00]
            | 1 => simp [h01]
            | 2 => simp [h02]
          have ⟨ha, _⟩ := hli _ _ hcomb
          exact one_ne_zero ha
  have hd1 : dot3 (cross3 w₁ w₂) w₁ = 0 := by
    unfold dot3 cross3
    ring
  have hd2 : dot3 (cross3 w₁ w₂) w₂ = 0 := by
    unfold dot3 cross3
    ring
  refine ⟨hne, hd1, hd2, ?_⟩
  intro x hx1 hx2
  set u := cross3 w₁ w₂
  have hver : ∀ c : K, x = c • u → veronese x = sym3Smul (c * c) (veronese u) := by
    intro c hc
    subst hc
    apply sym3_ext <;> simp only [veronese, sym3Smul, Pi.smul_apply, smul_eq_mul] <;> ring
  have h12 : u 0 * x 1 = u 1 * x 0 := by
    apply sub_eq_zero.mp
    dsimp only [u, cross3]
    unfold dot3 at hx1 hx2
    calc (w₁ 1 * w₂ 2 - w₁ 2 * w₂ 1) * x 1 - (w₁ 2 * w₂ 0 - w₁ 0 * w₂ 2) * x 0
        = w₂ 2 * (x 0 * w₁ 0 + x 1 * w₁ 1 + x 2 * w₁ 2) -
          w₁ 2 * (x 0 * w₂ 0 + x 1 * w₂ 1 + x 2 * w₂ 2) := by ring
      _ = w₂ 2 * 0 - w₁ 2 * 0 := by rw [hx1, hx2]
      _ = 0 := by ring
  have h02 : u 0 * x 2 = u 2 * x 0 := by
    apply sub_eq_zero.mp
    dsimp only [u, cross3]
    unfold dot3 at hx1 hx2
    calc (w₁ 1 * w₂ 2 - w₁ 2 * w₂ 1) * x 2 - (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0) * x 0
        = -w₂ 1 * (x 0 * w₁ 0 + x 1 * w₁ 1 + x 2 * w₁ 2) +
          w₁ 1 * (x 0 * w₂ 0 + x 1 * w₂ 1 + x 2 * w₂ 2) := by ring
      _ = -w₂ 1 * 0 + w₁ 1 * 0 := by rw [hx1, hx2]
      _ = 0 := by ring
  have h21 : u 1 * x 2 = u 2 * x 1 := by
    apply sub_eq_zero.mp
    dsimp only [u, cross3]
    unfold dot3 at hx1 hx2
    calc (w₁ 2 * w₂ 0 - w₁ 0 * w₂ 2) * x 2 - (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0) * x 1
        = w₂ 0 * (x 0 * w₁ 0 + x 1 * w₁ 1 + x 2 * w₁ 2) -
          w₁ 0 * (x 0 * w₂ 0 + x 1 * w₂ 1 + x 2 * w₂ 2) := by ring
      _ = w₂ 0 * 0 - w₁ 0 * 0 := by rw [hx1, hx2]
      _ = 0 := by ring
  by_cases hu0 : u 0 ≠ 0
  · have hxeq : x = (x 0 / u 0) • u := by
      funext i
      match i with
      | 0 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu0]
      | 1 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu0]; rw [mul_comm (x 1), h12, mul_comm]
      | 2 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu0]; rw [mul_comm (x 2), h02, mul_comm]
    exact ⟨x 0 / u 0, hxeq, hver _ hxeq⟩
  · push Not at hu0
    by_cases hu1 : u 1 ≠ 0
    · have hxeq : x = (x 1 / u 1) • u := by
        funext i
        match i with
        | 0 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu1]; rw [mul_comm (x 0), ← h12, mul_comm]
        | 1 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu1]
        | 2 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu1]; rw [mul_comm (x 2), h21, mul_comm]
      exact ⟨x 1 / u 1, hxeq, hver _ hxeq⟩
    · push Not at hu1
      have hu2 : u 2 ≠ 0 := by
        intro h2z
        apply hne
        funext i
        match i with
        | 0 => exact hu0
        | 1 => exact hu1
        | 2 => exact h2z
      have hxeq : x = (x 2 / u 2) • u := by
        funext i
        match i with
        | 0 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu2]; rw [mul_comm (x 0), ← h02, mul_comm]
        | 1 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu2]; rw [mul_comm (x 1), ← h21, mul_comm]
        | 2 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu2]
      exact ⟨x 2 / u 2, hxeq, hver _ hxeq⟩

private lemma quadraticForm_expand {K : Type} [CommRing K] {f : (Fin 3 → K) → K}
    (hf : IsQuadraticForm f) (x : Fin 3 → K) :
    let e0 : Fin 3 → K := Pi.single 0 1
    let e1 : Fin 3 → K := Pi.single 1 1
    let e2 : Fin 3 → K := Pi.single 2 1
    let B : (Fin 3 → K) → (Fin 3 → K) → K := fun u v => f (u + v) - f u - f v
    f x =
      f e0 * (x 0 * x 0) + f e1 * (x 1 * x 1) + f e2 * (x 2 * x 2) +
      B e0 e1 * (x 0 * x 1) + B e0 e2 * (x 0 * x 2) + B e1 e2 * (x 1 * x 2) := by
  rcases hf with ⟨hscale, haddL, hsmulL⟩
  intro e0 e1 e2 B
  have hBsym : ∀ u v, B u v = B v u := by
    intro u v
    dsimp only [B]
    rw [add_comm u v]
    ring
  have hBaddR : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂ := by
    intro u v₁ v₂
    rw [hBsym u (v₁ + v₂), hBsym u v₁, hBsym u v₂]
    exact haddL v₁ v₂ u
  have hBsmulL : ∀ c u v, B (c • u) v = c * B u v := hsmulL
  have hBsmulR : ∀ c u v, B u (c • v) = c * B u v := by
    intro c u v
    rw [hBsym u (c • v), hBsym u v]
    exact hsmulL c v u
  have hx : x = x 0 • e0 + (x 1 • e1 + x 2 • e2) := by
    funext i
    match i with
    | 0 => simp [e0, e1, e2]
    | 1 => simp [e0, e1, e2]
    | 2 => simp [e0, e1, e2]
  have hstep1 : f (x 0 • e0 + (x 1 • e1 + x 2 • e2)) =
      f (x 0 • e0) + f (x 1 • e1 + x 2 • e2) + B (x 0 • e0) (x 1 • e1 + x 2 • e2) := by
    dsimp only [B]; ring
  have hstep2 : f (x 1 • e1 + x 2 • e2) =
      f (x 1 • e1) + f (x 2 • e2) + B (x 1 • e1) (x 2 • e2) := by
    dsimp only [B]; ring
  calc f x
      = f (x 0 • e0 + (x 1 • e1 + x 2 • e2)) := congr_arg f hx
    _ = f (x 0 • e0) + (f (x 1 • e1) + f (x 2 • e2) + B (x 1 • e1) (x 2 • e2)) +
        (B (x 0 • e0) (x 1 • e1) + B (x 0 • e0) (x 2 • e2)) := by
        rw [hstep1, hstep2, hBaddR]
    _ = f e0 * (x 0 * x 0) + f e1 * (x 1 * x 1) + f e2 * (x 2 * x 2) +
        B e0 e1 * (x 0 * x 1) + B e0 e2 * (x 0 * x 2) + B e1 e2 * (x 1 * x 2) := by
        rw [hBsmulL, hBsmulL, hBsmulL, hBsmulR, hBsmulR, hBsmulR, hscale, hscale, hscale]
        ring

lemma russo_severi_equiv {K : Type} [Field K] (psi : (Fin 3 → K) → (Fin 6 → K))
    (hquad : ∀ i : Fin 6, IsQuadraticForm (fun x => psi x i))
    (hnd : IsNondegenerate6 psi) :
    ∃ A : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K), ∀ x : Fin 3 → K, psi x = A (veroneseVec x) := by
  let e0 : Fin 3 → K := Pi.single 0 1
  let e1 : Fin 3 → K := Pi.single 1 1
  let e2 : Fin 3 → K := Pi.single 2 1
  let B : Fin 6 → (Fin 3 → K) → (Fin 3 → K) → K :=
    fun i u v => psi (u + v) i - psi u i - psi v i
  let M : Fin 6 → Fin 6 → K := fun i j =>
    match j with
    | 0 => psi e0 i
    | 1 => psi e1 i
    | 2 => psi e2 i
    | 3 => B i e0 e1
    | 4 => B i e0 e2
    | 5 => B i e1 e2
  have hpsi_eq : ∀ (x : Fin 3 → K) (i : Fin 6),
      psi x i = ∑ j : Fin 6, M i j * veroneseVec x j := by
    intro x i
    rw [Fin.sum_univ_six]
    exact quadraticForm_expand (hquad i) x
  let A : (Fin 6 → K) →ₗ[K] (Fin 6 → K) :=
    { toFun := fun v i => ∑ j : Fin 6, M i j * v j
      map_add' := fun u v => by
        funext i
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring }
  let MT : (Fin 6 → K) →ₗ[K] (Fin 6 → K) :=
    { toFun := fun α j => ∑ i : Fin 6, α i * M i j
      map_add' := fun α β => by
        funext j
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c α => by
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring }
  have hMT_inj : Function.Injective MT := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    apply hnd α
    intro x
    calc ∑ i : Fin 6, α i * psi x i
        = ∑ i : Fin 6, α i * ∑ j : Fin 6, M i j * veroneseVec x j := by
          refine Finset.sum_congr rfl fun i _ => by rw [hpsi_eq x i]
      _ = ∑ i : Fin 6, ∑ j : Fin 6, (α i * M i j) * veroneseVec x j := by
          refine Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin 6, (∑ i : Fin 6, α i * M i j) * veroneseVec x j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
      _ = ∑ j : Fin 6, MT α j * veroneseVec x j := rfl
      _ = 0 := by simp [hα]
  have hMT_surj : Function.Surjective MT := LinearMap.injective_iff_surjective.mp hMT_inj
  have hrows : ∀ k : Fin 6, ∃ r : Fin 6 → K, MT r = Pi.single k (1 : K) :=
    fun k => hMT_surj (Pi.single k 1)
  choose row hrow using hrows
  have hA_inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    funext k
    have hsum : ∑ i : Fin 6, row k i * A v i = 0 := by simp [hv]
    have hcalc : ∑ i : Fin 6, row k i * A v i = v k := by
      calc ∑ i : Fin 6, row k i * A v i
          = ∑ i : Fin 6, row k i * ∑ j : Fin 6, M i j * v j := rfl
        _ = ∑ i : Fin 6, ∑ j : Fin 6, (row k i * M i j) * v j := by
            refine Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin 6, (∑ i : Fin 6, row k i * M i j) * v j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
        _ = ∑ j : Fin 6, MT (row k) j * v j := rfl
        _ = ∑ j : Fin 6, (Pi.single k (1 : K) : Fin 6 → K) j * v j := by rw [hrow k]
        _ = v k := by
            rw [Finset.sum_eq_single k]
            · simp
            · intro j _ hjk
              simp [Pi.single_eq_of_ne hjk]
            · intro hk
              exact absurd (Finset.mem_univ k) hk
    rw [← hcalc, hsum]
    rfl
  have hA_bij : Function.Bijective A := ⟨hA_inj, LinearMap.injective_iff_surjective.mp hA_inj⟩
  refine ⟨LinearEquiv.ofBijective A hA_bij, ?_⟩
  intro x
  funext i
  exact hpsi_eq x i

end OMA.S_mo_234425

theorem OMA.solution : type_of% @OMA.S_mo_234425.main :=
  fun _ _ h2 =>
    ⟨OMA.S_mo_234425.secant_iff_det_zero h2,
     OMA.S_mo_234425.proj_from_id_isomorphic,
     OMA.S_mo_234425.entry_locus_orthog,
     OMA.S_mo_234425.entry_locus_unique_inter,
     OMA.S_mo_234425.russo_severi_equiv⟩
