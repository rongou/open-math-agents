import OMAStatements.S_mo_263740

open OMA.S_mo_263740

private lemma exists_sq_eq (c : ℂ) : ∃ a : ℂ, a ^ 2 = c :=
  IsAlgClosed.exists_pow_nat_eq c (show 0 < 2 by norm_num)

private lemma sl2_conj_diag_of_det_ne_zero (A : Matrix (Fin 2) (Fin 2) ℂ)
    (htr : A.trace = 0) (hdet : A.det ≠ 0) :
    ∃ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : ℂ),
      a ≠ 0 ∧ g.1 * A * g⁻¹.1 = !![a, 0; 0, -a] := by
  have h11 : A 1 1 = -A 0 0 := by
    have : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
    linear_combination this
  have hdet_eq : A.det = -(A 0 0 ^ 2 + A 0 1 * A 1 0) := by
    rw [Matrix.det_fin_two, h11]; ring
  by_cases h01 : A 0 1 = 0
  · have h00 : A 0 0 ≠ 0 := by
      intro h0
      apply hdet
      rw [hdet_eq, h01, h0]; ring
    let c : ℂ := A 1 0 / (2 * A 0 0)
    let gM : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; -c, 1]
    have hgM : gM.det = 1 := by simp [gM, Matrix.det_fin_two]
    let g : Matrix.SpecialLinearGroup (Fin 2) ℂ := ⟨gM, hgM⟩
    have hginv : g⁻¹.1 = !![1, 0; c, 1] := by
      have h1 : g.1 * !![1, 0; c, 1] = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [g, gM, Matrix.mul_apply, Fin.sum_univ_two]
      have h2 : g⁻¹.1 = g⁻¹.1 * (g.1 * !![1, 0; c, 1]) := by rw [h1, Matrix.mul_one]
      rw [← Matrix.mul_assoc, show g⁻¹.1 * g.1 = (g⁻¹ * g).1 from rfl, inv_mul_cancel,
        show (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 = 1 from rfl, Matrix.one_mul] at h2
      exact h2
    refine ⟨g, A 0 0, h00, ?_⟩
    rw [hginv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, gM, Matrix.mul_apply, Matrix.vecMul, Matrix.vecHead, Matrix.vecTail,
        Fin.sum_univ_two, h11, h01, c] <;>
      (try field_simp [h00]) <;>
      ring
  · obtain ⟨a, ha⟩ := exists_sq_eq (-A.det)
    have ha0 : a ≠ 0 := by
      intro h0; apply hdet; rw [h0] at ha; linear_combination ha
    have ha2 : a ^ 2 = A 0 0 ^ 2 + A 0 1 * A 1 0 := by rw [ha, hdet_eq]; ring
    obtain ⟨s, hs⟩ := exists_sq_eq (-(2 * a * A 0 1))
    have hs0 : s ≠ 0 := by
      intro h0
      have : -(2 * a * A 0 1) = 0 := by rw [← hs, h0]; ring
      have : a = 0 ∨ A 0 1 = 0 := by
        have h2 : (2 : ℂ) * a * A 0 1 = 0 := by linear_combination -this
        rcases mul_eq_zero.mp h2 with h2a | h01'
        · rcases mul_eq_zero.mp h2a with h2' | ha'
          · norm_num at h2'
          · exact Or.inl ha'
        · exact Or.inr h01'
      rcases this with h | h <;> contradiction
    let P : Matrix (Fin 2) (Fin 2) ℂ :=
      !![A 0 1 / s, A 0 1 / s; (a - A 0 0) / s, (-a - A 0 0) / s]
    have hPdet : P.det = 1 := by
      simp only [P, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hs2 : s ^ 2 = -(2 * a * A 0 1) := hs
      field_simp [hs0]
      linear_combination -hs2
    let pG : Matrix.SpecialLinearGroup (Fin 2) ℂ := ⟨P, hPdet⟩
    let g : Matrix.SpecialLinearGroup (Fin 2) ℂ := pG⁻¹
    have hAP : A * P = P * !![a, 0; 0, -a] := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [P, Matrix.mul_apply, Fin.sum_univ_two, h11]; field_simp [hs0]; ring
      · simp [P, Matrix.mul_apply, Fin.sum_univ_two, h11]; field_simp [hs0]; ring
      · simp [P, Matrix.mul_apply, Fin.sum_univ_two, h11]; field_simp [hs0]; linear_combination -ha2
      · simp [P, Matrix.mul_apply, Fin.sum_univ_two, h11]; field_simp [hs0]; linear_combination -ha2
    refine ⟨g, a, ha0, ?_⟩
    have hginv : g⁻¹.1 = P := by change (pG⁻¹⁻¹).1 = P; rw [inv_inv]
    rw [hginv, Matrix.mul_assoc, hAP, ← Matrix.mul_assoc,
      show g.1 * P = (pG⁻¹ * pG).1 from rfl, inv_mul_cancel,
      show (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 = 1 from rfl, Matrix.one_mul]

private lemma commute_diag_eq_diag (a : ℂ) (ha : a ≠ 0) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (htr : B.trace = 0) (hcomm : !![a, 0; 0, -a] * B = B * !![a, 0; 0, -a]) :
    B = !![B 0 0, 0; 0, -B 0 0] := by
  have h11 : B 1 1 = -B 0 0 := by
    have : B 0 0 + B 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
    linear_combination this
  have h01 : B 0 1 = 0 := by
    have h := congr_fun (congr_fun hcomm 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    have : 2 * a * B 0 1 = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h2a | h0
    · rcases mul_eq_zero.mp h2a with h2 | ha'
      · norm_num at h2
      · exact absurd ha' ha
    · exact h0
  have h10 : B 1 0 = 0 := by
    have h := congr_fun (congr_fun hcomm 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    have : 2 * a * B 1 0 = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h2a | h0
    · rcases mul_eq_zero.mp h2a with h2 | ha'
      · norm_num at h2
      · exact absurd ha' ha
    · exact h0
  ext i j; fin_cases i <;> fin_cases j <;> simp [h11, h01, h10]

private lemma eq_of_det_ne_zero (f₁ f₂ : CommPairs → ℂ)
    (hf₁ : IsInvPolyOnM f₁) (hf₂ : IsInvPolyOnM f₂)
    (hcart : ∀ z : ℂ × ℂ, f₁ (cartanPair z) = f₂ (cartanPair z))
    (p : CommPairs) (hdet : p.1.1.det ≠ 0) : f₁ p = f₂ p := by
  obtain ⟨g, a, ha, hgA⟩ := sl2_conj_diag_of_det_ne_zero p.1.1 p.2.1 hdet
  let B' : Matrix (Fin 2) (Fin 2) ℂ := g.1 * p.1.2 * g⁻¹.1
  have hB'tr : B'.trace = 0 := by
    have hginv : g⁻¹.1 * g.1 = 1 := by
      have : (g⁻¹ * g).1 = (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 := by rw [inv_mul_cancel]
      exact this
    calc B'.trace = (g⁻¹.1 * (g.1 * p.1.2)).trace := by rw [Matrix.trace_mul_comm]
      _ = ((g⁻¹.1 * g.1) * p.1.2).trace := by rw [Matrix.mul_assoc]
      _ = p.1.2.trace := by rw [hginv, Matrix.one_mul]
      _ = 0 := p.2.2.1
  have hcomm' : !![a, 0; 0, -a] * B' = B' * !![a, 0; 0, -a] := by
    rw [← hgA]
    have hginv : g⁻¹.1 * g.1 = 1 := by
      have : (g⁻¹ * g).1 = (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 := by rw [inv_mul_cancel]
      exact this
    calc (g.1 * p.1.1 * g⁻¹.1) * (g.1 * p.1.2 * g⁻¹.1)
        = g.1 * p.1.1 * (g⁻¹.1 * g.1) * p.1.2 * g⁻¹.1 := by simp [Matrix.mul_assoc]
      _ = g.1 * (p.1.1 * p.1.2) * g⁻¹.1 := by rw [hginv, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = g.1 * (p.1.2 * p.1.1) * g⁻¹.1 := by rw [p.2.2.2]
      _ = g.1 * p.1.2 * (g⁻¹.1 * g.1) * p.1.1 * g⁻¹.1 := by rw [hginv, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = (g.1 * p.1.2 * g⁻¹.1) * (g.1 * p.1.1 * g⁻¹.1) := by simp [Matrix.mul_assoc]
  have hB'eq : B' = !![B' 0 0, 0; 0, -B' 0 0] := commute_diag_eq_diag a ha B' hB'tr hcomm'
  have hq : (cartanPair (a, B' 0 0)).1 = (g.1 * p.1.1 * g⁻¹.1, g.1 * p.1.2 * g⁻¹.1) :=
    Prod.ext hgA.symm hB'eq.symm
  rw [← hf₁.2 g p (cartanPair (a, B' 0 0)) hq, ← hf₂.2 g p (cartanPair (a, B' 0 0)) hq]
  exact hcart (a, B' 0 0)

private lemma eq_of_det_snd_ne_zero (f₁ f₂ : CommPairs → ℂ)
    (hf₁ : IsInvPolyOnM f₁) (hf₂ : IsInvPolyOnM f₂)
    (hcart : ∀ z : ℂ × ℂ, f₁ (cartanPair z) = f₂ (cartanPair z))
    (p : CommPairs) (hdet : p.1.2.det ≠ 0) : f₁ p = f₂ p := by
  obtain ⟨g, b, hb, hgB⟩ := sl2_conj_diag_of_det_ne_zero p.1.2 p.2.2.1 hdet
  let A' : Matrix (Fin 2) (Fin 2) ℂ := g.1 * p.1.1 * g⁻¹.1
  have hA'tr : A'.trace = 0 := by
    have hginv : g⁻¹.1 * g.1 = 1 := by
      have : (g⁻¹ * g).1 = (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 := by rw [inv_mul_cancel]
      exact this
    calc A'.trace = (g⁻¹.1 * (g.1 * p.1.1)).trace := by rw [Matrix.trace_mul_comm]
      _ = ((g⁻¹.1 * g.1) * p.1.1).trace := by rw [Matrix.mul_assoc]
      _ = p.1.1.trace := by rw [hginv, Matrix.one_mul]
      _ = 0 := p.2.1
  have hcomm' : !![b, 0; 0, -b] * A' = A' * !![b, 0; 0, -b] := by
    rw [← hgB]
    have hginv : g⁻¹.1 * g.1 = 1 := by
      have : (g⁻¹ * g).1 = (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 := by rw [inv_mul_cancel]
      exact this
    calc (g.1 * p.1.2 * g⁻¹.1) * (g.1 * p.1.1 * g⁻¹.1)
        = g.1 * p.1.2 * (g⁻¹.1 * g.1) * p.1.1 * g⁻¹.1 := by simp [Matrix.mul_assoc]
      _ = g.1 * (p.1.2 * p.1.1) * g⁻¹.1 := by rw [hginv, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = g.1 * (p.1.1 * p.1.2) * g⁻¹.1 := by rw [p.2.2.2]
      _ = g.1 * p.1.1 * (g⁻¹.1 * g.1) * p.1.2 * g⁻¹.1 := by rw [hginv, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = (g.1 * p.1.1 * g⁻¹.1) * (g.1 * p.1.2 * g⁻¹.1) := by simp [Matrix.mul_assoc]
  have hA'eq : A' = !![A' 0 0, 0; 0, -A' 0 0] := commute_diag_eq_diag b hb A' hA'tr hcomm'
  have hq : (cartanPair (A' 0 0, b)).1 = (g.1 * p.1.1 * g⁻¹.1, g.1 * p.1.2 * g⁻¹.1) :=
    Prod.ext hA'eq.symm hgB.symm
  rw [← hf₁.2 g p (cartanPair (A' 0 0, b)) hq, ← hf₂.2 g p (cartanPair (A' 0 0, b)) hq]
  exact hcart (A' 0 0, b)

private lemma nilpotent_comm_smul (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hAtr : A.trace = 0) (hAdet : A.det = 0) (hAne : A ≠ 0)
    (hBtr : B.trace = 0) (hcomm : A * B = B * A) :
    ∃ c : ℂ, B = c • A := by
  have hA11 : A 1 1 = -A 0 0 := by
    have : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hAtr
    linear_combination this
  have hB11 : B 1 1 = -B 0 0 := by
    have : B 0 0 + B 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hBtr
    linear_combination this
  have hAdet' : A 0 0 ^ 2 + A 0 1 * A 1 0 = 0 := by
    have : -(A 0 0 ^ 2 + A 0 1 * A 1 0) = 0 := by rw [← hAdet, Matrix.det_fin_two, hA11]; ring
    linear_combination -this
  by_cases h01 : A 0 1 = 0
  · have h00 : A 0 0 = 0 := by
      have : A 0 0 ^ 2 = 0 := by rw [h01] at hAdet'; linear_combination hAdet'
      exact eq_zero_of_pow_eq_zero this
    have h10 : A 1 0 ≠ 0 := by
      intro h10
      apply hAne
      ext i j; fin_cases i <;> fin_cases j <;> simp [hA11, h01, h00, h10]
    have hB01 : B 0 1 = 0 := by
      have h := congr_fun (congr_fun hcomm 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, hA11] at h
      rcases h with h1 | h2
      · exact h1
      · exact absurd h2 h10
    have hB00 : B 0 0 = 0 := by
      have h := congr_fun (congr_fun hcomm 1) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, hA11, hB11] at h
      have : 2 * A 1 0 * B 0 0 = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h2a | h0
      · rcases mul_eq_zero.mp h2a with h2 | ha'
        · norm_num at h2
        · exact absurd ha' h10
      · exact h0
    refine ⟨B 1 0 / A 1 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [hA11, hB11, h01, h00, hB01, hB00]
    field_simp [h10]
  · refine ⟨B 0 1 / A 0 1, ?_⟩
    have h00_eq : B 0 0 = (B 0 1 / A 0 1) * A 0 0 := by
      have h := congr_fun (congr_fun hcomm 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two, hA11, hB11] at h
      field_simp [h01]
      linear_combination -h / 2
    have h10_eq : B 1 0 = (B 0 1 / A 0 1) * A 1 0 := by
      have h := congr_fun (congr_fun hcomm 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, hA11, hB11] at h
      field_simp [h01]
      linear_combination h
    ext i j; fin_cases i <;> fin_cases j <;> simp [hA11, hB11, h00_eq, h10_eq]
    field_simp [h01]

private lemma poly_zero_at_zero_of_ne_zero (R : Polynomial ℂ) (h : ∀ t : ℂ, t ≠ 0 → R.eval t = 0) :
    R.eval 0 = 0 := by
  have hinf : Set.Infinite {t : ℂ | R.eval t = 0} := by
    apply Set.Infinite.mono (s := {t : ℂ | t ≠ 0})
    · exact fun t ht => h t ht
    · exact (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hR : R = 0 := by
    by_contra hne
    have hfin : (R.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    apply hinf
    refine hfin.subset ?_
    intro t ht
    simp [Polynomial.mem_roots hne]
    exact ht
  simp [hR]

private lemma eval_linear_curve (P : MvPolynomial (Fin 2 × Fin 2 ⊕ Fin 2 × Fin 2) ℂ)
    (M₀ E₀ : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ R : Polynomial ℂ, ∀ t : ℂ,
      R.eval t = MvPolynomial.eval (matEntries (M₀.1 + t • E₀.1, M₀.2 + t • E₀.2)) P := by
  let φ : Fin 2 × Fin 2 ⊕ Fin 2 × Fin 2 → Polynomial ℂ := fun k =>
    Polynomial.C (matEntries M₀ k) + Polynomial.X * Polynomial.C (matEntries E₀ k)
  refine ⟨MvPolynomial.aeval φ P, fun t => ?_⟩
  have hcomp : Polynomial.evalRingHom t = (Polynomial.aeval t).toRingHom := rfl
  change Polynomial.evalRingHom t (MvPolynomial.eval₂ Polynomial.C φ P) = _
  rw [MvPolynomial.hom_eval₂]
  congr 1
  · ext c; simp
  · ext k
    cases k with
    | inl ij => simp [φ, matEntries]; ring
    | inr ij => simp [φ, matEntries]; ring

private lemma chevalley_injective (f₁ f₂ : CommPairs → ℂ)
    (hf₁ : IsInvPolyOnM f₁) (hf₂ : IsInvPolyOnM f₂)
    (hcart : ∀ z : ℂ × ℂ, f₁ (cartanPair z) = f₂ (cartanPair z)) : f₁ = f₂ := by
  funext p
  by_cases hdet1 : p.1.1.det ≠ 0
  · exact eq_of_det_ne_zero f₁ f₂ hf₁ hf₂ hcart p hdet1
  · push_neg at hdet1
    by_cases hdet2 : p.1.2.det ≠ 0
    · exact eq_of_det_snd_ne_zero f₁ f₂ hf₁ hf₂ hcart p hdet2
    · push_neg at hdet2
      obtain ⟨P₁, hP₁⟩ := hf₁.1
      obtain ⟨P₂, hP₂⟩ := hf₂.1
      by_cases hA0 : p.1.1 = 0
      · by_cases hB0 : p.1.2 = 0
        · have hp : p = cartanPair (0, 0) := by
            ext i j <;> fin_cases i <;> fin_cases j <;> simp [cartanPair, hA0, hB0]
          rw [hp]; exact hcart (0, 0)
        · -- A = 0, B ≠ 0, B.det = 0
          let E : Matrix (Fin 2) (Fin 2) ℂ :=
            if p.1.2 0 1 ≠ 0 then !![0, 0; 1, 0] else !![0, 1; 0, 0]
          have hEtr : E.trace = 0 := by
            by_cases h01 : p.1.2 0 1 = 0 <;> simp [E, h01, Matrix.trace, Fin.sum_univ_two]
          have hBdet_t : ∀ t : ℂ, t ≠ 0 → (p.1.2 + t • E).det ≠ 0 := by
            intro t ht
            have hB11 : p.1.2 1 1 = -p.1.2 0 0 := by
              have : p.1.2 0 0 + p.1.2 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using p.2.2.1
              linear_combination this
            by_cases h01 : p.1.2 0 1 ≠ 0
            · have hdet_eq : (p.1.2 + t • E).det = p.1.2.det - t * p.1.2 0 1 := by
                simp [E, h01, Matrix.det_fin_two]; ring
              rw [hdet_eq, hdet2, zero_sub]
              exact neg_ne_zero.mpr (mul_ne_zero ht h01)
            · push Not at h01
              have h00 : p.1.2 0 0 = 0 := by
                have : -(p.1.2 0 0 ^ 2) = 0 := by
                  rw [← hdet2, Matrix.det_fin_two, hB11, h01]; ring
                exact eq_zero_of_pow_eq_zero (neg_eq_zero.mp this)
              have h10 : p.1.2 1 0 ≠ 0 := by
                intro h10; apply hB0
                ext i j; fin_cases i <;> fin_cases j <;> simp [hB11, h01, h00, h10]
              have hdet_eq : (p.1.2 + t • E).det = p.1.2.det - t * p.1.2 1 0 := by
                simp [E, h01, Matrix.det_fin_two]
              rw [hdet_eq, hdet2, zero_sub]
              exact neg_ne_zero.mpr (mul_ne_zero ht h10)
          obtain ⟨R, hR⟩ := eval_linear_curve (P₁ - P₂) (p.1.1, p.1.2) (0, E)
          have hR0 : R.eval 0 = 0 := by
            apply poly_zero_at_zero_of_ne_zero R
            intro t ht
            rw [hR t, map_sub]
            let pt : CommPairs := ⟨(p.1.1 + t • 0, p.1.2 + t • E), by
              refine ⟨?_, ?_, ?_⟩
              · simp [hA0]
              · simp [Matrix.trace_add, Matrix.trace_smul, p.2.2.1, hEtr]
              · simp [hA0]⟩
            have heq := eq_of_det_snd_ne_zero f₁ f₂ hf₁ hf₂ hcart pt (hBdet_t t ht)
            rw [hP₁ pt, hP₂ pt] at heq
            exact sub_eq_zero.mpr heq
          have h0 := hR 0
          simp only [zero_smul, add_zero, map_sub] at h0
          rw [hR0] at h0
          rw [hP₁ p, hP₂ p]
          exact sub_eq_zero.mp h0.symm
      · -- A ≠ 0, A.det = 0
        obtain ⟨c, hc⟩ := nilpotent_comm_smul p.1.1 p.1.2 p.2.1 hdet1 hA0 p.2.2.1 p.2.2.2
        let E : Matrix (Fin 2) (Fin 2) ℂ :=
          if p.1.1 0 1 ≠ 0 then !![0, 0; 1, 0] else !![0, 1; 0, 0]
        have hEtr : E.trace = 0 := by
          by_cases h01 : p.1.1 0 1 = 0 <;> simp [E, h01, Matrix.trace, Fin.sum_univ_two]
        have hAdet_t : ∀ t : ℂ, t ≠ 0 → (p.1.1 + t • E).det ≠ 0 := by
          intro t ht
          have hA11 : p.1.1 1 1 = -p.1.1 0 0 := by
            have : p.1.1 0 0 + p.1.1 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using p.2.1
            linear_combination this
          by_cases h01 : p.1.1 0 1 ≠ 0
          · have hdet_eq : (p.1.1 + t • E).det = p.1.1.det - t * p.1.1 0 1 := by
              simp [E, h01, Matrix.det_fin_two]; ring
            rw [hdet_eq, hdet1, zero_sub]
            exact neg_ne_zero.mpr (mul_ne_zero ht h01)
          · push Not at h01
            have h00 : p.1.1 0 0 = 0 := by
              have : -(p.1.1 0 0 ^ 2) = 0 := by
                rw [← hdet1, Matrix.det_fin_two, hA11, h01]; ring
              exact eq_zero_of_pow_eq_zero (neg_eq_zero.mp this)
            have h10 : p.1.1 1 0 ≠ 0 := by
              intro h10; apply hA0
              ext i j; fin_cases i <;> fin_cases j <;> simp [hA11, h01, h00, h10]
            have hdet_eq : (p.1.1 + t • E).det = p.1.1.det - t * p.1.1 1 0 := by
              simp [E, h01, Matrix.det_fin_two]
            rw [hdet_eq, hdet1, zero_sub]
            exact neg_ne_zero.mpr (mul_ne_zero ht h10)
        obtain ⟨R, hR⟩ := eval_linear_curve (P₁ - P₂) (p.1.1, p.1.2) (E, c • E)
        have hR0 : R.eval 0 = 0 := by
          apply poly_zero_at_zero_of_ne_zero R
          intro t ht
          rw [hR t, map_sub]
          let pt : CommPairs := ⟨(p.1.1 + t • E, p.1.2 + t • (c • E)), by
            refine ⟨?_, ?_, ?_⟩
            · simp [Matrix.trace_add, Matrix.trace_smul, p.2.1, hEtr]
            · simp [Matrix.trace_add, Matrix.trace_smul, p.2.2.1, hEtr]
            · dsimp only
              have hsc : p.1.2 + t • c • E = c • (p.1.1 + t • E) := by
                rw [hc, smul_comm t c E, ← smul_add]
              rw [hsc, Matrix.mul_smul, Matrix.smul_mul]⟩
          have heq := eq_of_det_ne_zero f₁ f₂ hf₁ hf₂ hcart pt (hAdet_t t ht)
          rw [hP₁ pt, hP₂ pt] at heq
          exact sub_eq_zero.mpr heq
        have h0 := hR 0
        simp only [zero_smul, add_zero, map_sub] at h0
        rw [hR0] at h0
        rw [hP₁ p, hP₂ p]
        exact sub_eq_zero.mp h0.symm

-- Surjectivity helpers

private noncomputable def polyTrMul (a b : Bool) :
    MvPolynomial (Fin 2 × Fin 2 ⊕ Fin 2 × Fin 2) ℂ :=
  let var (side : Bool) (i j : Fin 2) : MvPolynomial (Fin 2 × Fin 2 ⊕ Fin 2 × Fin 2) ℂ :=
    if side then MvPolynomial.X (Sum.inl (i, j)) else MvPolynomial.X (Sum.inr (i, j))
  MvPolynomial.C (1 / 2 : ℂ) *
    ∑ i : Fin 2, ∑ j : Fin 2, var a i j * var b j i

private lemma eval_polyTrMul (a b : Bool) (p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial.eval (matEntries p) (polyTrMul a b) =
      (1 / 2 : ℂ) * ((if a then p.1 else p.2) * (if b then p.1 else p.2)).trace := by
  cases a <;> cases b <;>
    simp [polyTrMul, matEntries, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

private lemma trace_conj_mul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ((g.1 * A * g⁻¹.1) * (g.1 * B * g⁻¹.1)).trace = (A * B).trace := by
  have hginv : g⁻¹.1 * g.1 = 1 := by
    have : (g⁻¹ * g).1 = (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 := by rw [inv_mul_cancel]
    exact this
  calc ((g.1 * A * g⁻¹.1) * (g.1 * B * g⁻¹.1)).trace
      = (g.1 * A * (g⁻¹.1 * g.1) * B * g⁻¹.1).trace := by simp [Matrix.mul_assoc]
    _ = (g.1 * (A * B) * g⁻¹.1).trace := by rw [hginv, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = (g⁻¹.1 * (g.1 * (A * B))).trace := by rw [Matrix.trace_mul_comm]
    _ = ((g⁻¹.1 * g.1) * (A * B)).trace := by rw [Matrix.mul_assoc]
    _ = (A * B).trace := by rw [hginv, Matrix.one_mul]

private lemma chevalley_surjective (h : ℂ × ℂ → ℂ) (hh : IsWInvPoly h) :
    ∃ f : CommPairs → ℂ, IsInvPolyOnM f ∧ ∀ z : ℂ × ℂ, f (cartanPair z) = h z := by
  obtain ⟨Q, hQ⟩ := hh.1
  let Qneg : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.eval₂ MvPolynomial.C (fun i => -MvPolynomial.X i) Q
  have hQeq : Qneg = Q := by
    apply MvPolynomial.funext
    intro v
    have hv1 : MvPolynomial.eval v Qneg = MvPolynomial.eval (fun i => -v i) Q := by
      dsimp [Qneg]
      rw [MvPolynomial.hom_eval₂]
      congr 1
      · ext c; simp
      · ext i; simp
    rw [hv1]
    have hfun : (fun i : Fin 2 => -v i) = ![-v 0, -v 1] := by
      ext i; fin_cases i <;> rfl
    have hfun' : v = ![v 0, v 1] := by
      ext i; fin_cases i <;> rfl
    rw [hfun, ← hQ (-v 0, -v 1), hh.2 (v 0, v 1), hQ (v 0, v 1), ← hfun']
  have heven : ∀ d ∈ Q.support, Even (d 0 + d 1) := by
    intro d hd
    have hcoeff : MvPolynomial.coeff d Qneg = MvPolynomial.coeff d Q := by rw [hQeq]
    have hneg_coeff : MvPolynomial.coeff d Qneg = (-1 : ℂ) ^ (d 0 + d 1) * MvPolynomial.coeff d Q := by
      have hQneg_sum : Qneg = ∑ e ∈ Q.support,
          MvPolynomial.monomial e ((-1 : ℂ) ^ (e 0 + e 1) * MvPolynomial.coeff e Q) := by
        dsimp [Qneg]
        conv_lhs => rw [Q.as_sum]
        rw [MvPolynomial.eval₂_sum]
        apply Finset.sum_congr rfl
        intro e _
        rw [MvPolynomial.eval₂_monomial]
        have hprod : (Finsupp.prod e fun i k => (-MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) ^ k) =
            MvPolynomial.C ((-1 : ℂ) ^ (e 0 + e 1)) * MvPolynomial.monomial e 1 := by
          rw [Finsupp.prod_of_support_subset e (Finset.subset_univ e.support) _ (fun _ _ => pow_zero _)]
          rw [Fin.prod_univ_two, neg_pow, neg_pow, pow_add]
          rw [show (MvPolynomial.monomial e (1 : ℂ)) =
              MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset e (Finset.subset_univ e.support) _ (fun _ _ => pow_zero _)]
            simp [Fin.prod_univ_two]]
          simp only [map_mul, map_pow, map_neg, map_one]
          ring
        rw [hprod, ← mul_assoc, ← MvPolynomial.C_mul, MvPolynomial.C_mul_monomial, mul_one, mul_comm]
      rw [hQneg_sum, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', hd, ↓reduceIte]
    have hne : MvPolynomial.coeff d Q ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hpow : (-1 : ℂ) ^ (d 0 + d 1) = 1 := by
      have : ((-1 : ℂ) ^ (d 0 + d 1) - 1) * MvPolynomial.coeff d Q = 0 := by
        linear_combination hcoeff - hneg_coeff
      rcases mul_eq_zero.mp this with h1 | h2
      · linear_combination h1
      · exact absurd h2 hne
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow] at hpow
    norm_num at hpow
  let P_aa := polyTrMul true true
  let P_ab := polyTrMul true false
  let P_bb := polyTrMul false false
  let term (d : Fin 2 →₀ ℕ) : MvPolynomial (Fin 2 × Fin 2 ⊕ Fin 2 × Fin 2) ℂ :=
    MvPolynomial.C (MvPolynomial.coeff d Q) * P_aa ^ (d 0 / 2) * P_bb ^ (d 1 / 2) *
      if Even (d 0) then 1 else P_ab
  let P : MvPolynomial (Fin 2 × Fin 2 ⊕ Fin 2 × Fin 2) ℂ := ∑ d ∈ Q.support, term d
  refine ⟨fun p => MvPolynomial.eval (matEntries p.1) P, ⟨⟨P, fun _ => rfl⟩, ?_⟩, ?_⟩
  · intro g p q hq
    simp only [P, map_sum, term, map_mul, MvPolynomial.eval_C, map_pow]
    apply Finset.sum_congr rfl
    intro d _
    have h1 : MvPolynomial.eval (matEntries q.1) P_aa = MvPolynomial.eval (matEntries p.1) P_aa := by
      simp only [P_aa, eval_polyTrMul, ↓reduceIte, hq]; rw [trace_conj_mul]
    have h2 : MvPolynomial.eval (matEntries q.1) P_bb = MvPolynomial.eval (matEntries p.1) P_bb := by
      simp only [P_bb, eval_polyTrMul, Bool.false_eq_true, ↓reduceIte, hq]; rw [trace_conj_mul]
    have h3 : MvPolynomial.eval (matEntries q.1) P_ab = MvPolynomial.eval (matEntries p.1) P_ab := by
      simp only [P_ab, eval_polyTrMul, ↓reduceIte, Bool.false_eq_true, hq]; rw [trace_conj_mul]
    split_ifs <;> simp [h1, h2, h3]
  · intro z
    rw [hQ z]
    conv_rhs => rw [Q.as_sum]
    simp only [P, map_sum, term, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_monomial]
    apply Finset.sum_congr rfl
    intro d hd
    have h1 : MvPolynomial.eval (matEntries (cartanPair z).1) P_aa = z.1 ^ 2 := by
      simp [P_aa, eval_polyTrMul, cartanPair, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have h2 : MvPolynomial.eval (matEntries (cartanPair z).1) P_bb = z.2 ^ 2 := by
      simp [P_bb, eval_polyTrMul, cartanPair, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have h3 : MvPolynomial.eval (matEntries (cartanPair z).1) P_ab = z.1 * z.2 := by
      simp [P_ab, eval_polyTrMul, cartanPair, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hprod : (Finsupp.prod d fun i e => (![z.1, z.2] i) ^ e) = z.1 ^ d 0 * z.2 ^ d 1 := by
      rw [Finsupp.prod_of_support_subset d (Finset.subset_univ d.support) _ (fun _ _ => pow_zero _)]
      simp [Fin.prod_univ_two]
    rw [hprod, h1, h2]
    have hev := heven d hd
    by_cases hd0 : Even (d 0)
    · have hd1 : Even (d 1) := by
        rcases hev with ⟨m, hm⟩; rcases hd0 with ⟨k, hk⟩
        refine ⟨m - k, ?_⟩; omega
      simp only [hd0, ↓reduceIte, map_one, mul_one]
      rw [← pow_mul, ← pow_mul, show 2 * (d 0 / 2) = d 0 by rcases hd0 with ⟨k, hk⟩; omega,
        show 2 * (d 1 / 2) = d 1 by rcases hd1 with ⟨l, hl⟩; omega]
      ring
    · have hd0_odd : Odd (d 0) := Nat.not_even_iff_odd.mp hd0
      have hd1_odd : Odd (d 1) := by
        rcases hev with ⟨m, hm⟩; rcases hd0_odd with ⟨k, hk⟩
        refine ⟨m - k - 1, ?_⟩; omega
      simp only [hd0, ↓reduceIte, h3]
      rw [← pow_mul, ← pow_mul]
      have e0 : d 0 = 2 * (d 0 / 2) + 1 := by rcases hd0_odd with ⟨k, hk⟩; omega
      have e1 : d 1 = 2 * (d 1 / 2) + 1 := by rcases hd1_odd with ⟨l, hl⟩; omega
      conv_rhs => rw [e0, e1, pow_succ, pow_succ]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_263740.main :=
  ⟨chevalley_injective, chevalley_surjective⟩
