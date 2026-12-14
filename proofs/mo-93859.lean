import OMAStatements.S_mo_93859
import Mathlib
open OMA.S_mo_93859 Matrix

theorem OMA.S_mo_93859.res_x {K : Type*} [Field K] (b1 m1 d1 b2 m2 d2 x y : K) :
    binQuadRes b1 m1 d1 b2 m2 d2 * x ^ 3 =
      ((b1*d2^2 - b2*d1*d2 + d1*m2^2 - d2*m1*m2) * x + d2*(d1*m2 - d2*m1) * y) *
        binQuadEval b1 m1 d1 x y +
      ((-b1*d1*d2 + b2*d1^2 - d1*m1*m2 + d2*m1^2) * x - d1*(d1*m2 - d2*m1) * y) *
        binQuadEval b2 m2 d2 x y := by
  simp only [binQuadRes, binQuadEval]; ring

theorem OMA.S_mo_93859.res_y {K : Type*} [Field K] (b1 m1 d1 b2 m2 d2 x y : K) :
    binQuadRes b1 m1 d1 b2 m2 d2 * y ^ 3 =
      (b2*(b1*m2 - b2*m1) * x + (-b1*b2*d2 + b1*m2^2 + b2^2*d1 - b2*m1*m2) * y) *
        binQuadEval b1 m1 d1 x y +
      (-b1*(b1*m2 - b2*m1) * x + (b1^2*d2 - b1*b2*d1 - b1*m1*m2 + b2*m1^2) * y) *
        binQuadEval b2 m2 d2 x y := by
  simp only [binQuadRes, binQuadEval]; ring

theorem OMA.S_mo_93859.res_ne {K : Type*} [Field K] (b1 m1 d1 b2 m2 d2 : K)
    (h : binQuadRes b1 m1 d1 b2 m2 d2 ≠ 0) (x y : K)
    (h1 : binQuadEval b1 m1 d1 x y = 0) (h2 : binQuadEval b2 m2 d2 x y = 0) : x = 0 ∧ y = 0 := by
  have ex := OMA.S_mo_93859.res_x b1 m1 d1 b2 m2 d2 x y
  have ey := OMA.S_mo_93859.res_y b1 m1 d1 b2 m2 d2 x y
  rw [h1, h2] at ex ey
  simp only [mul_zero, add_zero, mul_eq_zero, h, false_or] at ex ey
  exact ⟨pow_eq_zero_iff (by norm_num) |>.mp ex, pow_eq_zero_iff (by norm_num) |>.mp ey⟩

theorem OMA.S_mo_93859.common_zero {K : Type*} [Field K]
    (H : ∀ a b c : K, ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ binQuadEval a b c x y = 0)
    (b m d b2 m2 d2 : K) (hR : binQuadRes b m d b2 m2 d2 = 0) :
    ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ binQuadEval b m d x y = 0 ∧ binQuadEval b2 m2 d2 x y = 0 := by
  obtain ⟨x0, y0, hnz, hP⟩ := H b m d
  simp only [binQuadEval] at hP
  obtain ⟨α, β, hb, hm, hd⟩ : ∃ α β : K, b = α * y0 ∧ m = β * y0 - α * x0 ∧ d = -β * x0 := by
    rcases hnz with hx | hy
    · by_cases hy : y0 = 0
      · subst hy
        refine ⟨(-d / x0 * 0 - m) / x0, -d / x0, ?_, ?_, ?_⟩
        · have : b * x0 ^ 2 = 0 := by linear_combination hP
          have hb : b = 0 := by
            rcases mul_eq_zero.mp this with h | h
            · exact h
            · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) hx
          rw [hb]; ring
        · field_simp; ring
        · field_simp
      · refine ⟨b / y0, (m + b / y0 * x0) / y0, by field_simp, by field_simp; ring, ?_⟩
        field_simp
        linear_combination hP
    · refine ⟨b / y0, (m + b / y0 * x0) / y0, by field_simp, by field_simp; ring, ?_⟩
      field_simp
      linear_combination hP
  have hRes : binQuadRes b m d b2 m2 d2 =
      binQuadEval b2 m2 d2 x0 y0 * binQuadEval b2 m2 d2 β (-α) := by
    rw [hb, hm, hd]; simp only [binQuadRes, binQuadEval]; ring
  rw [hR] at hRes
  rcases mul_eq_zero.mp hRes.symm with h | h
  · refine ⟨x0, y0, hnz, ?_, h⟩
    simp only [binQuadEval]; linear_combination hP
  · by_cases hab : β = 0 ∧ α = 0
    · obtain ⟨rfl, rfl⟩ := hab
      obtain ⟨x, y, hxy, hQ⟩ := H b2 m2 d2
      refine ⟨x, y, hxy, ?_, hQ⟩
      rw [hb, hm, hd]; simp only [binQuadEval]; ring
    · refine ⟨β, -α, ?_, ?_, h⟩
      · by_contra hc
        push_neg at hc
        exact hab ⟨hc.1, neg_eq_zero.mp hc.2⟩
      · rw [hb, hm, hd]; simp only [binQuadEval]; ring

/-- Smoothness of the conic is invertibility of its symmetric matrix (Matrix.exists_mulVec_eq_zero_iff);
the jet computations are explicit; the quadratic-jet discriminant equals a₀₀² times the
resultant, which vanishes on common zeros via explicit Sylvester certificates and, when binary
quadratics split, vanishes only at common zeros via Res(l₁l₂, q) = q(root₁)q(root₂); the
arithmetic conic statements are ring computations using 2 = 0 or 2 ≠ 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_93859.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro K _ h2 M
    obtain ⟨a, b, c, d, e, f⟩ := M
    let A : Matrix (Fin 3) (Fin 3) K := !![a, b, c; b, d, e; c, e, f]
    have hdet : A.det = sym3Det (⟨a, b, c, d, e, f⟩ : Sym3 K) := by
      simp only [A, Matrix.det_fin_three, sym3Det]
      simp; ring
    have hmv : ∀ v : Fin 3 → K, A *ᵥ v = 0 ↔
        gradQuad (⟨a, b, c, d, e, f⟩ : Sym3 K) (v 0) (v 1) (v 2) = (0, 0, 0) := by
      intro v
      simp only [gradQuad, Prod.mk.injEq, mul_eq_zero, h2, false_or]
      constructor
      · intro h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        have h2' := congrFun h 2
        simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2'
        exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2'⟩
      · rintro ⟨h0, h1, h2'⟩
        funext i
        fin_cases i
        · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination h0
        · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination h1
        · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination h2'
    constructor
    · intro hd x0 x1 x2 hg
      by_contra hne
      apply hd
      rw [← hdet, ← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨![x0, x1, x2], ?_, (hmv _).mpr hg⟩
      intro h
      apply hne
      refine ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    · intro hg hd
      rw [← hdet, ← Matrix.exists_mulVec_eq_zero_iff] at hd
      obtain ⟨v, hv, hAv⟩ := hd
      obtain ⟨e0, e1, e2⟩ := hg _ _ _ ((hmv v).mp hAv)
      apply hv
      funext i
      fin_cases i <;> simp [e0, e1, e2]
  · intro K _ h2 a0 a1 a2 h0 h1 h2c
    have hc0 : (sym3DetJet2 (sym3DiagJet2 a0 a1 a2)).c0 = a0.c0 * a1.c0 * a2.c0 := by
      simp only [sym3DetJet2, sym3DiagJet2, jet2Sub, jet2Add, jet2Two, jet2Mul, jet2Zero]; ring
    have hcu : (sym3DetJet2 (sym3DiagJet2 a0 a1 a2)).cu =
        a0.c0 * a1.c0 * a2.cu + (a0.c0 * a1.cu + a0.cu * a1.c0) * a2.c0 := by
      simp only [sym3DetJet2, sym3DiagJet2, jet2Sub, jet2Add, jet2Two, jet2Mul, jet2Zero]; ring
    have hcv : (sym3DetJet2 (sym3DiagJet2 a0 a1 a2)).cv =
        a0.c0 * a1.c0 * a2.cv + (a0.c0 * a1.cv + a0.cv * a1.c0) * a2.c0 := by
      simp only [sym3DetJet2, sym3DiagJet2, jet2Sub, jet2Add, jet2Two, jet2Mul, jet2Zero]; ring
    simp only [jet2IsSmooth, hc0, hcu, hcv, h2c, mul_zero, add_zero, true_and]
    have hu : a0.c0 * a1.c0 ≠ 0 := mul_ne_zero h0 h1
    constructor
    · rintro (h | h)
      · left; exact mul_ne_zero hu h
      · right; exact mul_ne_zero hu h
    · rintro (h | h)
      · left; intro h'; apply h; rw [h', mul_zero]
      · right; intro h'; apply h; rw [h', mul_zero]
  · intro K _ h2 M h00 h01 h02 h11 h12 h22
    obtain ⟨a00, a01, a02, a11, a12, a22⟩ := M
    simp only at h00 h01 h02 h11 h12 h22
    subst h01 h02
    dsimp only
    have hc0 : (sym3DetJet2 (⟨a00, jet2Zero, jet2Zero, a11, a12, a22⟩ : Sym3 (Jet2 K))).c0 = 0 := by
      simp only [sym3DetJet2, jet2Sub, jet2Add, jet2Two, jet2Mul, jet2Zero, h11, h12, h22]; ring
    have hcu : (sym3DetJet2 (⟨a00, jet2Zero, jet2Zero, a11, a12, a22⟩ : Sym3 (Jet2 K))).cu = 0 := by
      simp only [sym3DetJet2, jet2Sub, jet2Add, jet2Two, jet2Mul, jet2Zero, h11, h12, h22]; ring
    have hcv : (sym3DetJet2 (⟨a00, jet2Zero, jet2Zero, a11, a12, a22⟩ : Sym3 (Jet2 K))).cv = 0 := by
      simp only [sym3DetJet2, jet2Sub, jet2Add, jet2Two, jet2Mul, jet2Zero, h11, h12, h22]; ring
    have hdisc : (sym3DetJet2 (⟨a00, jet2Zero, jet2Zero, a11, a12, a22⟩ : Sym3 (Jet2 K))).cuv ^ 2 -
        4 * (sym3DetJet2 (⟨a00, jet2Zero, jet2Zero, a11, a12, a22⟩ : Sym3 (Jet2 K))).cuu *
          (sym3DetJet2 (⟨a00, jet2Zero, jet2Zero, a11, a12, a22⟩ : Sym3 (Jet2 K))).cvv =
        a00.c0 ^ 2 * binQuadRes a11.cu (2 * a12.cu) a22.cu a11.cv (2 * a12.cv) a22.cv := by
      simp only [sym3DetJet2, jet2Sub, jet2Add, jet2Two, jet2Mul, jet2Zero, h11, h12, h22,
        binQuadRes]
      ring
    have fwd : jet2IsODP (sym3DetJet2 (⟨a00, jet2Zero, jet2Zero, a11, a12, a22⟩ : Sym3 (Jet2 K))) →
        ∀ x1 x2 : K,
          binQuadEval a11.cu (2 * a12.cu) a22.cu x1 x2 = 0 →
          binQuadEval a11.cv (2 * a12.cv) a22.cv x1 x2 = 0 → x1 = 0 ∧ x2 = 0 := by
      intro hO x1 x2 e1 e2
      have hR := hO.2.2.2
      rw [hdisc] at hR
      exact OMA.S_mo_93859.res_ne _ _ _ _ _ _ (right_ne_zero_of_mul hR) x1 x2 e1 e2
    refine ⟨hc0, hcu, hcv, hdisc, fwd, fun H => ⟨fwd, fun hno => ?_⟩⟩
    refine ⟨hc0, hcu, hcv, ?_⟩
    rw [hdisc]
    refine mul_ne_zero (pow_ne_zero 2 h00) fun hR => ?_
    obtain ⟨x, y, hxy, e1, e2⟩ := OMA.S_mo_93859.common_zero H _ _ _ _ _ _ hR
    obtain ⟨rfl, rfl⟩ := hno x y e1 e2
    simp at hxy
  · intro R _ t s x0 x1 x2 hts
    simp only [arithConicEq]
    linear_combination (-(t * x1 ^ 2)) * hts
  · intro t ht
    simp only [sym3Det, arithConicMat]
    simpa using ht
  · intro K _ h2 x y t h
    simp only [arithConicEq] at h
    by_cases hy : y = 0
    · subst hy
      left
      refine mul_ne_zero h2 ?_
      rintro rfl
      simp at h
    · right; right; exact pow_ne_zero 2 hy
  · intro K _ h2 x y t h
    simp only [arithConicEq] at h
    by_cases hy : y = 0
    · subst hy
      right
      refine ⟨rfl, ?_⟩
      have : (x - 1) ^ 2 = 0 := by linear_combination h - x * h2
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linear_combination this
    · left; exact pow_ne_zero 2 hy
  · intro u y t
    simp only [arithConicEq]; ring
  · intro K _ h2 t r hr
    refine ⟨fun x0 x1 x2 => ?_, ?_⟩
    · simp only [arithConicEq]
      rw [← hr]
      linear_combination (-(x0 * r * x1) - x0 * x2 - r * x1 * x2) * h2
    · simp only [sym3Det, arithConicMat]
      linear_combination (2 * t) * h2
