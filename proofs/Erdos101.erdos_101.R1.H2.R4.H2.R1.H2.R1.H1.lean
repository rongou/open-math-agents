import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R1.H2.R4.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R4.H2.R1.H2.R1
-- Credit: @absane (adapted from the affine Bézout and complex conjugate-norm argument by @ubuwaits, @Denyven, @proxical)

/-!
A real irreducible plane curve that becomes reducible over `ℂ` has at most `(deg G / 2)^2`
(hence at most `(deg G)^2`) distinct real zeros.
-/

noncomputable section

namespace Erdos101H1Proof

open EuclideanGeometry MvPolynomial
open scoped Classical

private abbrev Poly := MvPolynomial (Fin 2) ℝ
private abbrev V (n : ℕ) := restrictTotalDegree (Fin 2) ℝ n

private lemma exponent_sum (m : Fin 2 →₀ ℕ) :
    (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

private def exponentEquiv (t : ℕ) :
    {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ t} ≃
      (Σ k : Fin (t + 1), Fin (k.val + 1)) where
  toFun m :=
    ⟨⟨m.val 0 + m.val 1, by have := m.property; rw [exponent_sum] at this; omega⟩,
     ⟨m.val 0, by dsimp; omega⟩⟩
  invFun p :=
    ⟨Finsupp.equivFunOnFinite.symm ![p.2.val, p.1.val - p.2.val], by
      rw [exponent_sum]
      change p.2.val + (p.1.val - p.2.val) ≤ t
      have := p.2.isLt
      have := p.1.isLt
      omega⟩
  left_inv m := by
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · change m.val 0 + m.val 1 - m.val 0 = m.val 1
      omega
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨j, hj⟩⟩
    change j < k + 1 at hj
    have he : j + (k - j) = k := by omega
    apply Sigma.ext
    · exact Fin.ext he
    · exact (Fin.heq_ext_iff (congrArg (· + 1) he)).2 rfl

private lemma twice_dimension (t : ℕ) :
    2 * Module.finrank ℝ (V t) = (t + 1) * (t + 2) := by
  classical
  change 2 * Module.finrank ℝ (restrictSupport ℝ {m : Fin 2 →₀ ℕ | (m.sum fun _ e => e) ≤ t}) = _
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _)]
  change 2 * Nat.card {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ t} = _
  rw [Nat.card_congr (exponentEquiv t), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    nlinarith only [ih]

private lemma pair_indicator {p q : ℝ²} (hne : p ≠ q) :
    ∃ F : Poly, eval (fun i => p i) F = 1 ∧ eval (fun i => q i) F = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := by
    by_contra! h
    exact hne (by ext i; exact h i)
  exact ⟨C ((p i - q i)⁻¹) * (X i - C (q i)), by simp [sub_ne_zero.mpr hi], by simp⟩

private lemma indicator (S : Finset ℝ²) (p : S) :
    ∃ F : Poly, ∀ q : S, eval (fun i => q.val i) F = if p = q then 1 else 0 := by
  classical
  have factors (q : {q : S // q ≠ p}) :=
    pair_indicator (p := p.val) (q := q.val.val) (fun h => q.property (Subtype.ext h.symm))
  let L := fun q => (factors q).choose
  refine ⟨∏ q, L q, ?_⟩
  intro q
  rw [map_prod]
  by_cases he : p = q
  · subst q
    simp [show ∀ q, eval (fun i => p.val i) (L q) = 1 from fun q => (factors q).choose_spec.1]
  · rw [if_neg he]
    let j : {r : S // r ≠ p} := ⟨q, Ne.symm he⟩
    have hz : eval (fun i => q.val i) (L j) = 0 := (factors j).choose_spec.2
    exact Finset.prod_eq_zero (f := fun r => eval (fun i => q.val i) (L r)) (Finset.mem_univ j) hz

private def evaluation (S : Finset ℝ²) (n : ℕ) : V n →ₗ[ℝ] (S → ℝ) :=
  LinearMap.pi (fun p => (aeval (fun i => p.val i) : Poly →ₐ[ℝ] ℝ).toLinearMap.comp (V n).subtype)

private lemma interpolation (S : Finset ℝ²) :
    ∃ k : ℕ, ∀ n : ℕ, k ≤ n → Function.Surjective (evaluation S n) := by
  classical
  choose Q hQ using indicator S
  refine ⟨Finset.univ.sup (fun p => (Q p).totalDegree), ?_⟩
  intro n hn f
  let P (p : S) : V n := ⟨Q p, (mem_restrictTotalDegree _ _ _).mpr
    ((Finset.le_sup (f := fun p => (Q p).totalDegree) (Finset.mem_univ p)).trans hn)⟩
  have hP (p q : S) : evaluation S n (P p) q = if p = q then 1 else 0 := hQ p q
  refine ⟨∑ p : S, f p • P p, ?_⟩
  ext q
  simp [map_sum, Finset.sum_apply, hP]

private def multiples (F : Poly) (s n : ℕ) (h : F.totalDegree + s ≤ n) : V s →ₗ[ℝ] V n :=
  (((Algebra.lmul ℝ Poly) F).comp (V s).subtype).codRestrict (V n) (fun Q =>
    (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul F Q.val).trans
      ((Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).mp Q.property) _).trans h)))

private lemma multiples_injective (F : Poly) (hF : F ≠ 0) (s n : ℕ) (h : F.totalDegree + s ≤ n) :
    Function.Injective (multiples F s n h) := by
  intro A B he
  exact Subtype.ext (mul_left_cancel₀ hF (congrArg Subtype.val he))

private lemma multiples_vanish (S : Finset ℝ²) (F : Poly)
    (hzero : ∀ p ∈ S, eval (fun i => p i) F = 0)
    (s n : ℕ) (h : F.totalDegree + s ≤ n) :
    LinearMap.range (multiples F s n h) ≤ LinearMap.ker (evaluation S n) := by
  rintro _ ⟨Q, rfl⟩
  apply LinearMap.mem_ker.mpr
  funext p
  change eval (fun i => p.val i) (F * Q.val) = 0
  simp [hzero p p.property]

private theorem card_common_zeros_le (S : Finset ℝ²) (F G : Poly)
    (hF : F ≠ 0) (hG : G ≠ 0) (hrel : IsRelPrime F G)
    (hzF : ∀ p ∈ S, eval (fun i => p i) F = 0)
    (hzG : ∀ p ∈ S, eval (fun i => p i) G = 0) :
    S.card ≤ F.totalDegree * G.totalDegree := by
  classical
  obtain ⟨k, hk⟩ := interpolation S
  let d := F.totalDegree
  let e := G.totalDegree
  let t := d + e + k
  have hp : (F * G).totalDegree + k ≤ t := by
    rw [totalDegree_mul_of_isDomain hF hG]
  let f := multiples F (e + k) t (by dsimp [t, d]; omega)
  let g := multiples G (d + k) t (by dsimp [t, e]; omega)
  let j := multiples (F * G) k t hp
  have hinter : LinearMap.range f ⊓ LinearMap.range g ≤ LinearMap.range j := by
    rintro P ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
    have hAB : F * A.val = G * B.val := congrArg Subtype.val (hA.trans hB.symm)
    have hFB : F ∣ G * B.val := ⟨A.val, hAB.symm⟩
    obtain ⟨R, hR⟩ := hrel.dvd_of_dvd_mul_left hFB
    have hdegR : R.totalDegree ≤ k := by
      by_cases hR0 : R = 0
      · simp [hR0]
      have hdegB := (mem_restrictTotalDegree _ _ _).mp B.property
      rw [hR, totalDegree_mul_of_isDomain hF hR0] at hdegB
      exact Nat.le_of_add_le_add_left hdegB
    refine ⟨⟨R, (mem_restrictTotalDegree _ _ _).mpr hdegR⟩, Subtype.ext ?_⟩
    change (F * G) * R = P.val
    calc
      _ = G * B.val := by rw [hR]; ring
      _ = _ := congrArg Subtype.val hB
  have hker : LinearMap.range f ⊔ LinearMap.range g ≤ LinearMap.ker (evaluation S t) :=
    sup_le (multiples_vanish S F hzF ..) (multiples_vanish S G hzG ..)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range g)
  have hf : Function.Injective f := multiples_injective F hF ..
  have hg : Function.Injective g := multiples_injective G hG ..
  rw [LinearMap.finrank_range_of_inj hf, LinearMap.finrank_range_of_inj hg] at hsum
  have heval := (evaluation S t).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (hk t (by dsimp [t]; omega)), finrank_top,
    Module.finrank_pi, Fintype.card_coe] at heval
  have hint := (Submodule.finrank_mono hinter).trans (LinearMap.finrank_range_le j)
  have hsub := Submodule.finrank_mono hker
  have hdim : S.card + Module.finrank ℝ (V (e + k)) + Module.finrank ℝ (V (d + k)) ≤
      Module.finrank ℝ (V t) + Module.finrank ℝ (V k) := by omega
  change S.card ≤ d * e
  dsimp [t] at hdim
  nlinarith only [hdim, twice_dimension (e + k), twice_dimension (d + k),
    twice_dimension (d + e + k), twice_dimension k]

private abbrev CP := MvPolynomial (Fin 2) ℂ
private abbrev liftR : Poly →+* CP := MvPolynomial.map (algebraMap ℝ ℂ)
private abbrev realPart (G : CP) : Poly := AddMonoidAlgebra.map Complex.reAddGroupHom G
private abbrev imagPart (G : CP) : Poly := AddMonoidAlgebra.map Complex.imAddGroupHom G

private lemma parts (G : CP) :
    liftR (realPart G) + C Complex.I * liftR (imagPart G) = G := by
  apply MvPolynomial.ext
  intro m
  simpa [liftR, realPart, imagPart, coeff_C_mul, coeff_map, mul_comm] using
    Complex.re_add_im (coeff m G)

private lemma parts_injective {F A B : Poly}
    (h : liftR F = liftR A + C Complex.I * liftR B) : F = A ∧ B = 0 := by
  constructor
  · apply MvPolynomial.ext
    intro m
    have hc := congrArg (fun P : CP => (coeff m P).re) h
    simpa [liftR, coeff_C_mul, coeff_map, Complex.mul_re] using hc
  · apply MvPolynomial.ext
    intro m
    have hc := congrArg (fun P : CP => (coeff m P).im) h
    simpa [liftR, coeff_C_mul, coeff_map, Complex.mul_im] using hc.symm

private lemma component_degree (f : ℂ →+ ℝ) (G : CP) :
    MvPolynomial.totalDegree (AddMonoidAlgebra.map f G : Poly) ≤ G.totalDegree := by
  unfold totalDegree
  apply Finset.sup_mono
  intro m hm
  apply MvPolynomial.mem_support_iff.mpr
  intro hz
  exact (MvPolynomial.mem_support_iff.mp hm) (by simp [coeff_addMonoidAlgebraMap, hz])

private lemma lift_degree (F : Poly) : (liftR F).totalDegree = F.totalDegree := by
  simp only [totalDegree, liftR,
    support_map_of_injective F (f := algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective]

private lemma i_sq : (C Complex.I : CP) ^ 2 = -1 := by
  rw [← map_pow, Complex.I_sq, map_neg, map_one]

private lemma factor_parts {F : Poly} {G H : CP} (h : liftR F = G * H) :
    F = realPart G * realPart H - imagPart G * imagPart H ∧
      realPart G * imagPart H + imagPart G * realPart H = 0 := by
  apply parts_injective
  calc
    liftR F = G * H := h
    _ = (liftR (realPart G) + C Complex.I * liftR (imagPart G)) *
        (liftR (realPart H) + C Complex.I * liftR (imagPart H)) := by
      rw [parts G, parts H]
    _ = _ := by
      simp only [map_sub, map_add, map_mul]
      linear_combination liftR (imagPart G) * liftR (imagPart H) * i_sq

private def normPoly (G : CP) : Poly := realPart G ^ 2 + imagPart G ^ 2

private lemma norm_nonunit {G : CP} (hG : ¬ IsUnit G) : ¬ IsUnit (normPoly G) := by
  intro hn
  apply hG
  have hfac : liftR (normPoly G) =
      G * (liftR (realPart G) - C Complex.I * liftR (imagPart G)) := by
    calc
      _ = (liftR (realPart G) + C Complex.I * liftR (imagPart G)) *
          (liftR (realPart G) - C Complex.I * liftR (imagPart G)) := by
        simp only [normPoly, map_add, map_pow]
        linear_combination liftR (imagPart G) ^ 2 * i_sq
      _ = _ := by rw [parts G]
  have hu := hn.map liftR
  rw [hfac] at hu
  exact isUnit_of_mul_isUnit_left hu

private lemma norm_product {F : Poly} {G H : CP} (h : liftR F = G * H) :
    F ^ 2 = normPoly G * normPoly H := by
  obtain ⟨hRe, hIm⟩ := factor_parts h
  rw [hRe]
  unfold normPoly
  linear_combination -(realPart G * imagPart H + imagPart G * realPart H) * hIm

private lemma associated_factor {F N P : Poly} (hF : Irreducible F)
    (hN : ¬ IsUnit N) (hP : ¬ IsUnit P) (hh : F ^ 2 = N * P) : Associated F N := by
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
  have hd : F ∣ N * P := hh ▸ dvd_pow_self F (by decide : 2 ≠ 0)
  rcases hp.dvd_mul.mp hd with h | h
  · obtain ⟨v, rfl⟩ := h
    have eq : F = v * P := mul_left_cancel₀ hF.ne_zero (by simpa [pow_two, mul_assoc] using hh)
    have hv := (hF.isUnit_or_isUnit eq).resolve_right hP
    exact (associated_mul_unit_left F v hv).symm
  · obtain ⟨v, rfl⟩ := h
    have eq : F = N * v := mul_left_cancel₀ hF.ne_zero (by
      simpa [pow_two, mul_comm, mul_assoc, mul_left_comm] using hh)
    exact (hF.dvd_iff.mp ⟨v, eq⟩).resolve_left hN

private lemma components_relprime {F : Poly} {G : CP} (hF : Irreducible F)
    (ha : Associated F (normPoly G)) : IsRelPrime (realPart G) (imagPart G) := by
  intro c hA hB
  apply hF.squarefree c
  apply dvd_trans _ ha.symm.dvd
  exact dvd_add (by simpa [pow_two] using mul_dvd_mul hA hA)
    (by simpa [pow_two] using mul_dvd_mul hB hB)

private lemma components_ne_zero {G : CP} (hn : ¬ IsUnit (normPoly G))
    (hr : IsRelPrime (realPart G) (imagPart G)) : realPart G ≠ 0 ∧ imagPart G ≠ 0 := by
  constructor
  · intro ha
    have hu := @hr (imagPart G) (by rw [ha]; exact dvd_zero _) dvd_rfl
    exact hn (by simpa [normPoly, ha] using hu.pow 2)
  · intro hb
    have hu := @hr (realPart G) dvd_rfl (by rw [hb]; exact dvd_zero _)
    exact hn (by simpa [normPoly, hb] using hu.pow 2)

private lemma smaller_factor {F : Poly} (hF : Irreducible F)
    (hsplit : ¬ Irreducible (liftR F)) :
    ∃ G H : CP, liftR F = G * H ∧ ¬ IsUnit G ∧ ¬ IsUnit H ∧
      G.totalDegree ≤ F.totalDegree / 2 := by
  have h0 : liftR F ≠ 0 := fun hz => hF.ne_zero
    (MvPolynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
      (by simpa using hz : liftR F = liftR 0))
  have hu : ¬ IsUnit (liftR F) := by
    intro hu
    apply hF.not_isUnit
    rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced] at hu ⊢
    have hd : F.totalDegree = 0 := (lift_degree F) ▸ hu.2
    have hc : coeff 0 F ≠ 0 := by
      intro hz
      have he := totalDegree_eq_zero_iff_eq_C.mp hd
      rw [hz, map_zero] at he
      exact hF.ne_zero he
    exact ⟨isUnit_iff_ne_zero.mpr hc, hd⟩
  have hex : ∃ G H : CP, liftR F = G * H ∧ ¬ IsUnit G ∧ ¬ IsUnit H := by
    by_contra! h
    apply hsplit
    refine ⟨hu, fun G H he => ?_⟩
    exact or_iff_not_imp_left.mpr (h G H he)
  obtain ⟨G, H, he, hG, hH⟩ := hex
  have hG0 : G ≠ 0 := by rintro rfl; simp_all
  have hH0 : H ≠ 0 := by rintro rfl; simp_all
  have hsum := congrArg MvPolynomial.totalDegree he
  rw [lift_degree, totalDegree_mul_of_isDomain hG0 hH0] at hsum
  by_cases hdeg : G.totalDegree ≤ H.totalDegree
  · exact ⟨G, H, he, hG, hH, by omega⟩
  · exact ⟨H, G, by simpa [mul_comm] using he, hH, hG, by omega⟩

theorem real_points_le_half_degree_sq (F : Poly) (hF : Irreducible F)
    (hsplit : ¬ Irreducible (liftR F)) (S : Finset ℝ²)
    (hz : ∀ p ∈ S, eval (fun i => p i) F = 0) :
    S.card ≤ (F.totalDegree / 2) ^ 2 := by
  classical
  obtain ⟨G, H, he, hG, hH, hdeg⟩ := smaller_factor hF hsplit
  have ha := associated_factor hF (norm_nonunit hG) (norm_nonunit hH) (norm_product he)
  have hr := components_relprime hF ha
  obtain ⟨hA, hB⟩ := components_ne_zero (norm_nonunit hG) hr
  obtain ⟨Q, hQ⟩ := ha.dvd
  have hzAB (p) (hp : p ∈ S) :
      eval (fun i => p i) (realPart G) = 0 ∧ eval (fun i => p i) (imagPart G) = 0 := by
    have hh := congrArg (eval (fun i => p i)) hQ
    simp only [normPoly, map_add, map_pow, map_mul, hz p hp, zero_mul] at hh
    simpa using (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hh
  calc
    S.card ≤ (realPart G).totalDegree * (imagPart G).totalDegree :=
      card_common_zeros_le S _ _ hA hB hr
        (fun p hp => (hzAB p hp).1) (fun p hp => (hzAB p hp).2)
    _ ≤ (F.totalDegree / 2) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul ((component_degree _ G).trans hdeg) ((component_degree _ G).trans hdeg)

end Erdos101H1Proof
end

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1.H1 := by
  intro G hG hsplit U hz
  exact (Erdos101H1Proof.real_points_le_half_degree_sq G hG hsplit U hz).trans
    (Nat.pow_le_pow_left (Nat.div_le_self _ _) 2)
