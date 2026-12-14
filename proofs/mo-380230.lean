import OMAStatements.S_mo_380230
import Mathlib

open Polynomial

theorem OMA.aux380230_sqrt : (2:ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 3 ∧ Real.sqrt 5 ^ 2 = 5 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  refine ⟨?_, ?_, h5⟩ <;> nlinarith

theorem OMA.aux380230_real (x1 x2 : ℝ) (t c : ℤ) (hc : c = 1 ∨ c = -1)
    (hre1 : x1 + x2 = t) (hre2 : x1 * x2 = c) (hu1 : 1 < x1 ^ 2)
    (huφ : x1 ^ 2 < (1 + Real.sqrt 5) / 2 + 1) : False := by
  obtain ⟨hs2, hs3, hs5⟩ := OMA.aux380230_sqrt
  have hsq : 0 < (x1 ^ 2 - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu1)
  have hu0 : (0:ℝ) ≤ x1 ^ 2 := by linarith
  rcases hc with rfl | rfl
  · have htx : (t:ℝ) * x1 = x1 ^ 2 + 1 := by
      rw [← hre1]; push_cast at hre2; linear_combination hre2
    have htu : (t:ℝ) ^ 2 * x1 ^ 2 = (x1 ^ 2 + 1) ^ 2 := by
      rw [← htx]; ring
    have h4 : (4:ℝ) < (t:ℝ) ^ 2 := by
      by_contra h
      have := mul_nonneg (sub_nonneg.mpr (not_lt.mp h)) hu0
      nlinarith
    have h9 : (t:ℝ) ^ 2 < 9 := by
      by_contra h
      have := mul_nonneg (sub_nonneg.mpr (not_lt.mp h)) hu0
      nlinarith
    have h4' : 4 < t ^ 2 := by exact_mod_cast h4
    have h9' : t ^ 2 < 9 := by exact_mod_cast h9
    have hlo : -3 < t := by nlinarith
    have hhi : t < 3 := by nlinarith
    interval_cases t <;> omega
  · have htx : (t:ℝ) * x1 = x1 ^ 2 - 1 := by
      rw [← hre1]; push_cast at hre2; linear_combination hre2
    have htu : (t:ℝ) ^ 2 * x1 ^ 2 = (x1 ^ 2 - 1) ^ 2 := by
      rw [← htx]; ring
    have h0 : (0:ℝ) < (t:ℝ) ^ 2 := by
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hu0
      linarith
    have h1' : (t:ℝ) ^ 2 < 1 := by
      by_contra h
      have h3 := mul_nonneg (sub_nonneg.mpr (not_lt.mp h)) hu0
      have h4 : (x1 ^ 2 - ((1 + Real.sqrt 5) / 2 + 1)) * (x1 ^ 2 - (2 - (1 + Real.sqrt 5) / 2)) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by linarith)
      nlinarith [h3, h4, hs5]
    have h0' : 0 < t ^ 2 := by exact_mod_cast h0
    have h1'' : t ^ 2 < 1 := by exact_mod_cast h1'
    omega

theorem OMA.aux380230_key (r1 r2 : ℂ) (t c : ℤ) (h1 : r1 + r2 = t) (h2 : r1 * r2 = c)
    (hle : ‖r2‖ ≤ ‖r1‖) (hM : 1 < max 1 ‖r1‖ * max 1 ‖r2‖) :
    (1 + Real.sqrt 5) / 2 ≤ max 1 ‖r1‖ * max 1 ‖r2‖ := by
  obtain ⟨hs2, hs3, hs5⟩ := OMA.aux380230_sqrt
  have hab : ‖r1‖ * ‖r2‖ = |(c:ℝ)| := by
    rw [← norm_mul, h2]; simp
  have ha0 : 0 ≤ ‖r1‖ := norm_nonneg _
  have hb0 : 0 ≤ ‖r2‖ := norm_nonneg _
  by_cases hb : 1 < ‖r2‖
  · have ha : 1 < ‖r1‖ := lt_of_lt_of_le hb hle
    rw [max_eq_right ha.le, max_eq_right hb.le] at hM ⊢
    rw [hab] at hM ⊢
    have hc : (1:ℤ) < |c| := by exact_mod_cast hM
    have hc2 : (2:ℝ) ≤ |(c:ℝ)| := by exact_mod_cast (show (2:ℤ) ≤ |c| by omega)
    linarith
  · have hb1 : ‖r2‖ ≤ 1 := not_lt.mp hb
    rw [max_eq_left hb1, mul_one] at hM ⊢
    have ha : 1 < ‖r1‖ := by
      by_contra h
      rw [max_eq_left (not_lt.mp h)] at hM
      exact lt_irrefl _ hM
    rw [max_eq_right ha.le]
    by_contra hcon
    have haφ : ‖r1‖ < (1 + Real.sqrt 5) / 2 := not_le.mp hcon
    have hcabs : |(c:ℝ)| < 2 := by nlinarith
    have hc' : |c| < 2 := by exact_mod_cast hcabs
    have hre1 := congrArg Complex.re h1
    have him1 := congrArg Complex.im h1
    have hre2 := congrArg Complex.re h2
    have him2 := congrArg Complex.im h2
    simp at hre1 him1 hre2 him2
    have hA : ‖r1‖ ^ 2 = r1.re ^ 2 + r1.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hB : ‖r2‖ ^ 2 = r2.re ^ 2 + r2.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hcases : c = 0 ∨ c = 1 ∨ c = -1 := by
      rw [abs_lt] at hc'; omega
    rcases hcases with rfl | hc1
    · -- c = 0
      have hb : ‖r2‖ = 0 := by
        simp at hab
        rcases hab with h | h
        · exfalso; rw [h, norm_zero] at ha; linarith
        · simpa using h
      have hr2 : r2 = 0 := norm_eq_zero.mp hb
      rw [hr2, add_zero] at h1
      have hat : ‖r1‖ = |(t:ℝ)| := by rw [h1]; simp
      rw [hat] at ha haφ
      have h1t : (1:ℤ) < |t| := by exact_mod_cast ha
      have h2t : |(t:ℝ)| < 2 := by linarith
      have h2t' : |t| < 2 := by exact_mod_cast h2t
      omega
    · have hab1 : ‖r1‖ * ‖r2‖ = 1 := by
        rcases hc1 with rfl | rfl <;> simpa using hab
      have hy : r1.im * (r2.re - r1.re) = 0 := by
        have : r2.im = -r1.im := by linarith
        rw [this] at him2; linarith
      rcases mul_eq_zero.mp hy with hy0 | hx
      · -- both real
        have hy2 : r2.im = 0 := by linarith
        rw [hy0] at hA hre2
        rw [hy2] at hB
        simp at hA hre2
        have hu1 : 1 < r1.re ^ 2 := by rw [← hA]; nlinarith
        have huφ : r1.re ^ 2 < (1 + Real.sqrt 5) / 2 + 1 := by rw [← hA]; nlinarith
        exact OMA.aux380230_real r1.re r2.re t c hc1 hre1 hre2 hu1 huφ
      · -- conjugate roots: equal norms
        have hx' : r2.re = r1.re := by linarith
        have hy2 : r2.im = -r1.im := by linarith
        have : ‖r2‖ ^ 2 = ‖r1‖ ^ 2 := by rw [hA, hB, hx', hy2]; ring
        nlinarith

theorem OMA.aux380230_key' (r1 r2 : ℂ) (t c : ℤ) (h1 : r1 + r2 = t) (h2 : r1 * r2 = c)
    (hM : 1 < max 1 ‖r1‖ * max 1 ‖r2‖) :
    (1 + Real.sqrt 5) / 2 ≤ max 1 ‖r1‖ * max 1 ‖r2‖ := by
  rcases le_total ‖r2‖ ‖r1‖ with h | h
  · exact OMA.aux380230_key r1 r2 t c h1 h2 h hM
  · rw [mul_comm] at hM ⊢
    exact OMA.aux380230_key r2 r1 t c (by rw [add_comm]; exact h1) (by rw [mul_comm]; exact h2) h hM

theorem OMA.aux380230_lower (p : ℤ[X]) (hp : p.Monic) (hd : p.natDegree = 2)
    (hM : 1 < OMA.S_mo_380230.M p) : (1 + Real.sqrt 5) / 2 ≤ OMA.S_mo_380230.M p := by
  unfold OMA.S_mo_380230.M at hM ⊢
  set q := p.map (Int.castRingHom ℂ) with hq
  have hqm : q.Monic := hp.map _
  have hqd : q.natDegree = 2 := by rw [hq, hp.natDegree_map, hd]
  have hcard : Multiset.card q.roots = 2 := by rw [IsAlgClosed.card_roots_eq_natDegree, hqd]
  obtain ⟨r1, r2, hr⟩ := Multiset.card_eq_two.mp hcard
  have hfac : (X - C r1) * (X - C r2) = q := by
    have := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqm (by rw [hcard, hqd])
    rw [hr] at this
    simpa using this
  have hMq : q.mahlerMeasure = max 1 ‖r1‖ * max 1 ‖r2‖ := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hqm.leadingCoeff, hr]
    simp
  have e0 : q.eval 0 = ((p.eval 0 : ℤ) : ℂ) := by rw [hq, eval_zero_map]; simp
  have e1 : q.eval 1 = ((p.eval 1 : ℤ) : ℂ) := by rw [hq, eval_one_map]; simp
  rw [← hfac] at e0 e1
  simp at e0 e1
  rw [hMq] at hM ⊢
  refine OMA.aux380230_key' r1 r2 (1 + p.eval 0 - p.eval 1) (p.eval 0) ?_ ?_ hM
  · push_cast; linear_combination e0 - e1
  · rw [← e0]

theorem OMA.aux380230_attain :
    OMA.S_mo_380230.M (X ^ 2 - X - 1 : ℤ[X]) = (1 + Real.sqrt 5) / 2 := by
  obtain ⟨hs2, hs3, hs5⟩ := OMA.aux380230_sqrt
  unfold OMA.S_mo_380230.M
  have hs : (C (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) : ℂ[X]) + C (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) = 1 := by
    rw [← C_add, ← Complex.ofReal_add]
    have : (1 + Real.sqrt 5) / 2 + (1 - Real.sqrt 5) / 2 = 1 := by ring
    rw [this]; simp
  have hpr : (C (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) : ℂ[X]) * C (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) = -1 := by
    rw [← C_mul, ← Complex.ofReal_mul]
    have : (1 + Real.sqrt 5) / 2 * ((1 - Real.sqrt 5) / 2) = -1 := by nlinarith
    rw [this]; simp
  have hfac : ((X ^ 2 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ)) =
      (X - C (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)) * (X - C (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)) := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    linear_combination X * hs - hpr
  rw [hfac, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C]
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
  rw [max_eq_right (by linarith), max_eq_left (by linarith), mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_380230.main := by
  obtain ⟨hs2, hs3, hs5⟩ := OMA.aux380230_sqrt
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro p hp hd hM
    have := OMA.aux380230_lower p hp hd hM
    norm_num at this ⊢
    linarith
  · refine ⟨X ^ 2 - X - 1, ?_, ?_, OMA.aux380230_attain, by linarith⟩
    · monicity!
    · compute_degree!
  · rintro m ⟨p, hp, hd, rfl, hM⟩
    exact OMA.aux380230_lower p hp hd hM
