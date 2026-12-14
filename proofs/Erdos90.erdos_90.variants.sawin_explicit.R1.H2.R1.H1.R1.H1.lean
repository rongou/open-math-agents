import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H2_R1_H1_R1

-- Step Erdos90.erdos_90.variants.sawin_explicit.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos90.erdos_90.variants.sawin_explicit.R1.H2.R1.H1.R1
-- Credit: @ValyKay
-- H1 := let T : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43]
--   let S : List ℕ := [2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179]
--   ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsTotallyReal M)
--     (r : {q : ℕ // q ∈ T} → M),
--     (∀ q, (r q)^2 = (q.val : M)) ∧ Algebra.adjoin ℚ (Set.range r) = ⊤ ∧
--     |(discr M : ℝ)| ≤ (Real.sqrt 26165522663340060)^Module.finrank ℚ M ∧
--     ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M),
--       P.ramificationIdx ℤ = (if p ≤ 29 then 2 else 1)

namespace OMA.SawinH1

open NumberField Polynomial
open scoped NumberField

private def HasField (L : List ℕ) (D : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K)
    (r : {q : ℕ // q ∈ L} → K),
    (∀ q, (r q) ^ 2 = (q.val : K)) ∧
    Algebra.adjoin ℚ (Set.range r) = ⊤ ∧
    (discr K).natAbs ^ 2 ≤ D ^ Module.finrank ℚ K ∧
    ∀ p : ℕ, p.Prime → ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      P.ramificationIdx ℤ ≤ if p = 2 ∨ p ∈ L then 2 else 1

private lemma adjoin_of_not_fixed {F K : Type*} [Field F] [Field K] [Algebra F K]
    (deg : Module.finrank F K = 2) (σ : K ≃ₐ[F] K)
    (x : K) (hx : σ x ≠ x) : Algebra.adjoin F {x} = ⊤ := by
  have hprime : (Module.finrank F K).Prime := by rw [deg]; decide
  apply ((Subalgebra.isSimpleOrder_of_finrank_prime F K hprime).eq_bot_or_eq_top
    (Algebra.adjoin F {x})).resolve_left
  intro h
  have hmem : x ∈ Algebra.adjoin F ({x} : Set K) := Algebra.subset_adjoin (by simp)
  rw [h] at hmem
  obtain ⟨y, rfl⟩ := Algebra.mem_bot.mp hmem
  exact hx (σ.commutes y)

private lemma derivative_mem_int {K : Type*} [Field K] [NumberField K]
    (x : 𝓞 K) (primitive : Algebra.adjoin ℚ {(x : K)} = ⊤)
    (f : ℤ[X]) (ann : aeval x f = 0) :
    aeval x (derivative f) ∈ differentIdeal ℤ (𝓞 K) := by
  have h := aeval_derivative_mem_differentIdeal ℤ ℚ K x primitive
  obtain ⟨g, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral x) ann
  rw [derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  exact Ideal.mul_mem_right _ _ h

private lemma derivative_mem {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K]
    (x : 𝓞 K) (primitive : Algebra.adjoin F {(x : K)} = ⊤)
    (f : (𝓞 F)[X]) (ann : aeval x f = 0) :
    aeval x (derivative f) ∈ differentIdeal (𝓞 F) (𝓞 K) := by
  have h := aeval_derivative_mem_differentIdeal (𝓞 F) F K x primitive
  obtain ⟨g, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral x) ann
  rw [derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  exact Ideal.mul_mem_right _ _ h

private lemma not_sq_three_rat : ∀ x : ℚ, x ^ 2 ≠ (3 : ℚ) + 0 * x := by
  intro x hx
  have hsq : IsSquare ((3 : ℕ) : ℚ) := ⟨x, by rw [← pow_two, Nat.cast_ofNat]; linear_combination -hx⟩
  rw [Rat.isSquare_natCast_iff] at hsq
  exact (by decide : Nat.Prime 3).not_isSquare hsq

private lemma totallyReal_quadraticAlgebra (K : Type) [Field K] [IsTotallyReal K] (q : ℕ)
    [Fact (∀ x : K, x ^ 2 ≠ (q : K) + 0 * x)] :
    IsTotallyReal (QuadraticAlgebra K (q : K) 0) := by
  refine IsTotallyReal.mk fun w => InfinitePlace.isReal_iff.mpr ?_
  rw [NumberField.ComplexEmbedding.isReal_iff]
  let φ := InfinitePlace.embedding w
  let φK : K →+* ℂ := φ.comp (algebraMap K (QuadraticAlgebra K (q : K) 0))
  have hK : ∀ t : K, starRingEnd ℂ (φ (algebraMap K (QuadraticAlgebra K (q : K) 0) t)) =
      φ (algebraMap K (QuadraticAlgebra K (q : K) 0) t) := fun t => by
    have hr := NumberField.ComplexEmbedding.isReal_iff.mp
      (IsTotallyReal.complexEmbedding_isReal φK)
    exact RingHom.congr_fun hr t
  let c : ℂ := φ QuadraticAlgebra.omega
  have hc2 : c ^ 2 = (q : ℂ) := by
    have hω : (QuadraticAlgebra.omega : QuadraticAlgebra K (q : K) 0) ^ 2 =
        algebraMap K (QuadraticAlgebra K (q : K) 0) (q : K) := by
      simp [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simpa [c, map_pow, map_natCast] using congrArg φ hω
  have hc_im : c.im = 0 := by
    have hre : c.re * c.re - c.im * c.im = (q : ℝ) := by
      simpa [sq, Complex.mul_re] using congrArg Complex.re hc2
    have him : c.re * c.im + c.im * c.re = 0 := by
      simpa [sq, Complex.mul_im] using congrArg Complex.im hc2
    have him2 : c.re = 0 ∨ c.im = 0 := mul_eq_zero.mp (by linarith)
    rcases him2 with hre0 | him0
    · have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hcim2 : c.im * c.im = 0 := by nlinarith [mul_self_nonneg c.im]
      exact mul_self_eq_zero.mp hcim2
    · exact him0
  have hconj_c : starRingEnd ℂ c = c := Complex.conj_eq_iff_im.mpr hc_im
  refine RingHom.ext fun z => ?_
  change starRingEnd ℂ (φ z) = φ z
  rcases z with ⟨x, y⟩
  rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def]
  simp only [map_add, map_mul, hK, show starRingEnd ℂ (φ QuadraticAlgebra.omega) =
    φ QuadraticAlgebra.omega from hconj_c]

private lemma two_le_ramificationIdx_of_mem_sq {M : Type} [Field M] [NumberField M]
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 M)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] (hmem : (p : 𝓞 M) ∈ P ^ 2) :
    2 ≤ P.ramificationIdx ℤ := by
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp0 : (p : 𝓞 M) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hmap : pI.map (algebraMap ℤ (𝓞 M)) = Ideal.span {(p : 𝓞 M)} := by
    simp [pI, Ideal.map_span]
  have hpI : pI.map (algebraMap ℤ (𝓞 M)) ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]
    exact hp0
  have hP0 : P ≠ ⊥ := by
    intro hbot
    rw [hbot, ← Ideal.zero_eq_bot, zero_pow (by decide), Ideal.zero_eq_bot, Ideal.mem_bot] at hmem
    exact hp0 hmem
  have hdvd : P ^ 2 ∣ pI.map (algebraMap ℤ (𝓞 M)) := by
    rw [Ideal.dvd_iff_le, hmap]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hmem
  have hem := pow_dvd_iff_le_emultiplicity.mp hdvd
  rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
      (Ideal.prime_of_isPrime hP0 inferInstance).irreducible hpI,
    normalize_eq, ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count pI P hpI] at hem
  exact Nat.cast_le.mp hem

private lemma ramificationIdx_le_two_int {L : Type} [Field L] [NumberField L]
    (hdeg : Module.finrank ℚ L = 2)
    (p : Ideal ℤ) [p.IsPrime]
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] :
    P.ramificationIdx ℤ ≤ 2 := by
  classical
  letI : Fintype (p.primesOver (𝓞 L)) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 L)
  rw [← IsFractionRing.finrank_eq ℤ ℚ (𝓞 L) L, hdeg] at hsum
  let Q : p.primesOver (𝓞 L) := Ideal.primesOver.mk p P
  have hle1 : P.ramificationIdx ℤ ≤ P.ramificationIdx ℤ * P.inertiaDeg ℤ :=
    Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos P ℤ)
  have hle2 : Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ ≤
      ∑ q : p.primesOver (𝓞 L), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ :=
    Finset.single_le_sum (f := fun q : p.primesOver (𝓞 L) =>
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q)
  exact hle1.trans (hle2.trans hsum.le)

private lemma ramificationIdx_le_two_tower {F L : Type} [Field F] [Field L]
    [NumberField F] [NumberField L] [Algebra F L] (hdeg : Module.finrank F L = 2)
    (p : Ideal (𝓞 F)) [p.IsPrime]
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] :
    P.ramificationIdx (𝓞 F) ≤ 2 := by
  classical
  letI : Fintype (p.primesOver (𝓞 L)) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 L)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L, hdeg] at hsum
  let Q : p.primesOver (𝓞 L) := Ideal.primesOver.mk p P
  have hle1 : P.ramificationIdx (𝓞 F) ≤ P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) :=
    Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos P (𝓞 F))
  have hle2 : Q.1.ramificationIdx (𝓞 F) * Q.1.inertiaDeg (𝓞 F) ≤
      ∑ q : p.primesOver (𝓞 L), q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) :=
    Finset.single_le_sum (f := fun q : p.primesOver (𝓞 L) =>
      q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q)
  exact hle1.trans (hle2.trans hsum.le)

private lemma hasField_base : HasField [3] 12 := by
  classical
  haveI : Fact (∀ x : ℚ, x ^ 2 ≠ (3 : ℚ) + 0 * x) := ⟨not_sq_three_rat⟩
  let K₁ := QuadraticAlgebra ℚ (3 : ℚ) 0
  letI : Field K₁ := inferInstanceAs (Field (QuadraticAlgebra ℚ (3 : ℚ) 0))
  letI : NumberField K₁ := NumberField.of_module_finite ℚ K₁
  letI : IsTotallyReal K₁ := totallyReal_quadraticAlgebra ℚ 3
  have hdeg : Module.finrank ℚ K₁ = 2 := QuadraticAlgebra.finrank_eq_two (3 : ℚ) 0
  let ω : K₁ := QuadraticAlgebra.omega
  have hω : ω ^ 2 = (3 : K₁) := by
    change (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (3 : ℚ) 0) ^ 2 = 3
    simp [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  let r : {q : ℕ // q ∈ ([3] : List ℕ)} → K₁ := fun _ => ω
  have hr : ∀ q, (r q) ^ 2 = (q.val : K₁) := by
    intro q
    have hq3 : q.val = 3 := by simpa using q.2
    rw [hq3]
    exact hω
  have hgenω : Algebra.adjoin ℚ ({ω} : Set K₁) = ⊤ := by
    apply top_unique
    rintro ⟨x, y⟩ _
    rw [QuadraticAlgebra.mk_eq_add_smul_omega]
    exact (Algebra.adjoin ℚ ({ω} : Set K₁)).add_mem
      ((Algebra.adjoin ℚ ({ω} : Set K₁)).algebraMap_mem _)
      ((Algebra.adjoin ℚ ({ω} : Set K₁)).smul_mem
        (Algebra.subset_adjoin (Set.mem_singleton _)) _)
  have hgen : Algebra.adjoin ℚ (Set.range r) = ⊤ := by
    have hrange : Set.range r = ({ω} : Set K₁) := by
      ext z
      simp [r]
    rw [hrange]
    exact hgenω
  have hω_int : IsIntegral ℤ ω := by
    refine ⟨(X ^ 2 - C 3 : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [hω]
  let ω_int : 𝓞 K₁ := ⟨ω, hω_int⟩
  have hω_int_sq : ω_int ^ 2 = (3 : 𝓞 K₁) := Subtype.ext hω
  have hder : 2 * ω_int ∈ differentIdeal ℤ (𝓞 K₁) := by
    have h := derivative_mem_int ω_int hgenω (X ^ 2 - C 3) (by simp [hω_int_sq, map_ofNat])
    simpa [derivative_pow, map_ofNat] using h
  have hdvd : (differentIdeal ℤ (𝓞 K₁)).absNorm ∣ (Ideal.span {2 * ω_int}).absNorm :=
    Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hder)
  have hsq : (discr K₁).natAbs ^ 2 ≤ 12 ^ Module.finrank ℚ K₁ := by
    have hdvd2 := pow_dvd_pow_of_dvd hdvd 2
    have h12 : (2 * ω_int) ^ 2 = ((12 : ℕ) : 𝓞 K₁) := by
      calc (2 * ω_int) ^ 2 = 4 * ω_int ^ 2 := by ring
      _ = 4 * (3 : 𝓞 K₁) := by rw [hω_int_sq]
      _ = ((12 : ℕ) : 𝓞 K₁) := by rw [Nat.cast_ofNat]; norm_num
    have hnorm_sq : (Ideal.span {2 * ω_int}).absNorm ^ 2 = 12 ^ Module.finrank ℚ K₁ := by
      rw [← map_pow, Ideal.span_singleton_pow, h12, Ideal.absNorm_span_natCast,
        ← IsFractionRing.finrank_eq ℤ ℚ (𝓞 K₁) K₁]
    rw [hnorm_sq, NumberField.absNorm_differentIdeal K₁ (𝓞 K₁)] at hdvd2
    exact Nat.le_of_dvd (pow_pos (by decide) _) hdvd2
  refine ⟨K₁, inferInstance, inferInstance, inferInstance, r, hr, hgen, hsq, ?_⟩
  intro p hp P hP
  letI : P.IsPrime := hP.1
  letI : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  split_ifs with hcond
  · have hpInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hpInt.ne_zero).mpr hpInt
    exact ramificationIdx_le_two_int hdeg (Ideal.span {(p : ℤ)}) P
  · have hp2 : p ≠ 2 := fun h => hcond (Or.inl h)
    have hp3 : p ≠ 3 := fun h => hcond (Or.inr (by simp [h]))
    have hnotmem : 2 * ω_int ∉ P := by
      intro hmem
      have h12P : ((12 : ℤ) : 𝓞 K₁) ∈ P := by
        have h12eq : ((12 : ℤ) : 𝓞 K₁) = (2 * ω_int) ^ 2 := by
          calc ((12 : ℤ) : 𝓞 K₁) = 4 * (3 : 𝓞 K₁) := by norm_num
          _ = 4 * ω_int ^ 2 := by rw [hω_int_sq]
          _ = (2 * ω_int) ^ 2 := by ring
        rw [h12eq, pow_two]
        exact P.mul_mem_left _ hmem
      have hcomap : (12 : ℤ) ∈ P.under ℤ := h12P
      rw [← Ideal.over_def P (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton] at hcomap
      have hpdvd : p ∣ 12 := Int.ofNat_dvd.mp hcomap
      have : p = 2 ∨ p = 3 := by
        have hp_le : p ≤ 12 := Nat.le_of_dvd (by decide) hpdvd
        interval_cases p <;> simp_all <;> contradiction
      rcases this with rfl | rfl <;> contradiction
    have hndvd : ¬ P ∣ differentIdeal ℤ (𝓞 K₁) := by
      intro hd
      exact hnotmem ((Ideal.dvd_iff_le.mp hd) hder)
    have hunram : Algebra.IsUnramifiedAt ℤ P := not_dvd_differentIdeal_iff.mp hndvd
    exact le_of_eq (Ideal.ramificationIdx_eq_one P ℤ)

private lemma hasField_cons {L : List ℕ} {D q : ℕ}
    (h3 : 3 ∈ L) (hq : q.Prime) (hq2 : q ≠ 2) (hqL : q ∉ L)
    (h : HasField L D) : HasField (q :: L) (D * q) := by
  classical
  rcases h with ⟨K, _, _, _, r, hr, hgen, hD, hram⟩
  by_cases hsq : ∃ x : K, x ^ 2 = (q : K)
  · rcases hsq with ⟨x, hx⟩
    let r' : {n : ℕ // n ∈ q :: L} → K := fun n =>
      if hn : n.val = q then x
      else r ⟨n.val, (List.mem_cons.mp n.2).resolve_left hn⟩
    have hr' : ∀ n, (r' n) ^ 2 = (n.val : K) := by
      intro n
      by_cases hn : n.val = q
      · simp only [r', dif_pos hn, hn, hx]
      · simp only [r', dif_neg hn]
        exact hr ⟨n.val, (List.mem_cons.mp n.2).resolve_left hn⟩
    have hgen' : Algebra.adjoin ℚ (Set.range r') = ⊤ := by
      refine top_unique ?_
      rw [← hgen]
      refine Algebra.adjoin_mono ?_
      rintro _ ⟨p, rfl⟩
      have hpne : p.val ≠ q := fun he => hqL (he ▸ p.2)
      refine ⟨⟨p.val, List.mem_cons_of_mem q p.2⟩, ?_⟩
      simp only [r', dif_neg hpne]
    have hD' : (discr K).natAbs ^ 2 ≤ (D * q) ^ Module.finrank ℚ K :=
      hD.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right D hq.pos) _)
    refine ⟨K, inferInstance, inferInstance, inferInstance, r', hr', hgen', hD', ?_⟩
    intro p hp P hP
    have hbase := hram p hp P hP
    refine hbase.trans ?_
    split_ifs with h1 h2
    · exact le_rfl
    · simp_all
    · exact by decide
    · exact le_rfl
  · haveI : Fact (∀ x : K, x ^ 2 ≠ (q : K) + 0 * x) :=
      ⟨by simpa only [zero_mul, add_zero] using fun x hx => hsq ⟨x, hx⟩⟩
    let K' := QuadraticAlgebra K (q : K) 0
    letI : Field K' := inferInstanceAs (Field (QuadraticAlgebra K (q : K) 0))
    letI : NumberField K' := NumberField.of_module_finite K K'
    letI : IsTotallyReal K' := totallyReal_quadraticAlgebra K q
    have hdeg : Module.finrank K K' = 2 := QuadraticAlgebra.finrank_eq_two (q : K) 0
    let ω : K' := QuadraticAlgebra.omega
    have hω : ω ^ 2 = (q : K') := by
      change (QuadraticAlgebra.omega : QuadraticAlgebra K (q : K) 0) ^ 2 = (q : K')
      simp [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    have hqK'_ne : (q : K') ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hω_ne : ω ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide)] at hω
      exact hqK'_ne hω.symm
    let σ : K' ≃ₐ[K] K' :=
      { toFun := star
        invFun := star
        left_inv := star_involutive
        right_inv := star_involutive
        map_mul' := fun x y => by rw [star_mul, mul_comm]
        map_add' := star_add
        commutes' := fun t => by
          change star (⟨t, 0⟩ : QuadraticAlgebra K (q : K) 0) = ⟨t, 0⟩
          simp }
    have hσω : σ ω = -ω := by
      change star (QuadraticAlgebra.omega : QuadraticAlgebra K (q : K) 0) =
        -QuadraticAlgebra.omega
      apply QuadraticAlgebra.ext <;> simp
    let r' : {n : ℕ // n ∈ q :: L} → K' := fun n =>
      if hn : n.val = q then ω
      else algebraMap K K' (r ⟨n.val, (List.mem_cons.mp n.2).resolve_left hn⟩)
    have hr' : ∀ n, (r' n) ^ 2 = (n.val : K') := by
      intro n
      by_cases hn : n.val = q
      · simp only [r', dif_pos hn, hn, hω]
      · simp only [r', dif_neg hn, ← map_pow, hr, map_natCast]
    have hgen' : Algebra.adjoin ℚ (Set.range r') = ⊤ := by
      have hω_mem : ω ∈ Algebra.adjoin ℚ (Set.range r') := by
        have hreq : r' ⟨q, List.mem_cons_self⟩ = ω := dif_pos rfl
        exact hreq ▸ Algebra.subset_adjoin ⟨⟨q, List.mem_cons_self⟩, rfl⟩
      have hK_mem : ∀ z : K, algebraMap K K' z ∈ Algebra.adjoin ℚ (Set.range r') := by
        let S' : Subalgebra ℚ K :=
          (Algebra.adjoin ℚ (Set.range r')).comap (IsScalarTower.toAlgHom ℚ K K')
        have hsub : Algebra.adjoin ℚ (Set.range r) ≤ S' := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨p, rfl⟩
          change algebraMap K K' (r p) ∈ Algebra.adjoin ℚ (Set.range r')
          have hpne : p.val ≠ q := fun he => hqL (he ▸ p.2)
          have hreq : r' ⟨p.val, List.mem_cons_of_mem q p.2⟩ = algebraMap K K' (r p) := by
            simp only [r', dif_neg hpne]
          exact hreq ▸ Algebra.subset_adjoin ⟨⟨p.val, List.mem_cons_of_mem q p.2⟩, rfl⟩
        rw [hgen] at hsub
        intro z
        exact hsub trivial
      refine top_unique fun z _ => ?_
      rcases z with ⟨x, y⟩
      rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def]
      exact Subalgebra.add_mem _ (hK_mem x) (Subalgebra.mul_mem _ (hK_mem y) hω_mem)
    have hω_int_prop : IsIntegral ℤ ω := by
      refine ⟨(X ^ 2 - C (q : ℤ) : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
      simp [hω]
    let ω_int : 𝓞 K' := ⟨ω, hω_int_prop⟩
    have hω_int_sq : ω_int ^ 2 = (q : 𝓞 K') := Subtype.ext hω
    have hω_diff : ω_int ∈ differentIdeal (𝓞 K) (𝓞 K') := by
      have hmod : q % 4 = 1 ∨ q % 4 = 3 := by
        have := hq.eq_two_or_odd
        omega
      rcases hmod with hq1 | hq3
      · let k : ℕ := q / 4
        have hk : q = 4 * k + 1 := by omega
        let u : K' := (1 + ω) / 2
        have hu : u ^ 2 = u + (k : K') := by
          have hqK : (q : K') = 4 * (k : K') + 1 := by exact_mod_cast hk
          dsimp [u]
          linear_combination (hω + hqK) / 4
        have hu_int_prop : IsIntegral ℤ u := by
          refine ⟨(X ^ 2 - (X + C (k : ℤ)) : ℤ[X]), ?_, ?_⟩
          · refine monic_X_pow_sub ?_
            exact (degree_add_le _ _).trans_lt (max_lt (by simp) (degree_C_le.trans_lt (by norm_num)))
          · simp [hu]
        let u_int : 𝓞 K' := ⟨u, hu_int_prop⟩
        have hu_int_sq : u_int ^ 2 = u_int + (k : 𝓞 K') := Subtype.ext hu
        have hu_prim : Algebra.adjoin K {(u_int : K')} = ⊤ := by
          apply adjoin_of_not_fixed hdeg σ
          intro he
          apply hω_ne
          have he' : σ u = u := he
          dsimp [u] at he'
          simp only [map_div₀, map_add, map_one, hσω, map_ofNat] at he'
          linear_combination -he'
        have hder := derivative_mem (F := K) (K := K') u_int hu_prim
          (X ^ 2 - X - C (k : 𝓞 K)) (by simp [hu_int_sq])
        have hder' : 2 * u_int - 1 ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          simpa [derivative_pow, map_ofNat] using hder
        have hωeq : 2 * u_int - 1 = ω_int := by
          apply RingOfIntegers.ext
          simp only [map_sub, map_mul, map_ofNat, map_one]
          change 2 * u - 1 = ω
          dsimp [u]
          ring
        rwa [hωeq] at hder'
      · let k : ℕ := (3 * q) / 4
        have hk : 3 * q = 4 * k + 1 := by omega
        have hω_prim : Algebra.adjoin K {(ω_int : K')} = ⊤ := by
          apply adjoin_of_not_fixed hdeg σ
          intro he
          apply hω_ne
          have he' : σ ω = ω := he
          rw [hσω] at he'
          linear_combination -he' / 2
        have hderω : 2 * ω_int ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          have h := derivative_mem (F := K) (K := K') ω_int hω_prim
            (X ^ 2 - C (q : 𝓞 K)) (by simp [hω_int_sq])
          simpa [derivative_pow, map_ofNat] using h
        let a : K := r ⟨3, h3⟩
        have ha : a ^ 2 = (3 : K) := hr ⟨3, h3⟩
        let t : K' := algebraMap K K' a
        have ht : t ^ 2 = (3 : K') := by
          simpa only [t, map_pow, map_ofNat] using congrArg (algebraMap K K') ha
        have ht_ne : t ≠ 0 := by
          intro hz
          rw [hz] at ht
          norm_num at ht
        have ht_int_prop : IsIntegral ℤ t := by
          refine ⟨(X ^ 2 - C 3 : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
          simp [ht]
        let t_int : 𝓞 K' := ⟨t, ht_int_prop⟩
        have ht_int_sq : t_int ^ 2 = (3 : 𝓞 K') := Subtype.ext ht
        let u : K' := (1 + t * ω) / 2
        have htw2 : (t * ω) ^ 2 = 4 * (k : K') + 1 := by
          have h3q : (3 : K') * (q : K') = 4 * (k : K') + 1 := by exact_mod_cast hk
          calc (t * ω) ^ 2 = t ^ 2 * ω ^ 2 := by ring
          _ = 3 * (q : K') := by rw [ht, hω]
          _ = 4 * (k : K') + 1 := h3q
        have hu : u ^ 2 = u + (k : K') := by
          dsimp [u]
          linear_combination htw2 / 4
        have hu_int_prop : IsIntegral ℤ u := by
          refine ⟨(X ^ 2 - (X + C (k : ℤ)) : ℤ[X]), ?_, ?_⟩
          · refine monic_X_pow_sub ?_
            exact (degree_add_le _ _).trans_lt (max_lt (by simp) (degree_C_le.trans_lt (by norm_num)))
          · simp [hu]
        let u_int : 𝓞 K' := ⟨u, hu_int_prop⟩
        have hu_int_sq : u_int ^ 2 = u_int + (k : 𝓞 K') := Subtype.ext hu
        have hu_prim : Algebra.adjoin K {(u_int : K')} = ⊤ := by
          apply adjoin_of_not_fixed hdeg σ
          intro he
          apply mul_ne_zero ht_ne hω_ne
          have he' : σ u = u := he
          dsimp [u, t] at he' ⊢
          simp only [map_div₀, map_add, map_one, map_mul, hσω, AlgEquiv.commutes, map_ofNat] at he'
          linear_combination -he'
        have hderu : 2 * u_int - 1 ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          have h := derivative_mem (F := K) (K := K') u_int hu_prim
            (X ^ 2 - X - C (k : 𝓞 K)) (by simp [hu_int_sq])
          simpa [derivative_pow, map_ofNat] using h
        have htw_mem : t_int * ω_int ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          have heq : 2 * u_int - 1 = t_int * ω_int := by
            apply RingOfIntegers.ext
            simp only [map_sub, map_mul, map_ofNat, map_one]
            change 2 * u - 1 = t * ω
            dsimp [u]
            ring
          rwa [heq] at hderu
        have h3ω : 3 * ω_int ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          have hmul := (differentIdeal (𝓞 K) (𝓞 K')).mul_mem_left t_int htw_mem
          have heq : t_int * (t_int * ω_int) = 3 * ω_int := by
            calc t_int * (t_int * ω_int) = t_int ^ 2 * ω_int := by ring
            _ = 3 * ω_int := by rw [ht_int_sq]
          rwa [heq] at hmul
        have heq1 : 3 * ω_int - 2 * ω_int = ω_int := by ring
        rw [← heq1]
        exact (differentIdeal (𝓞 K) (𝓞 K')).sub_mem h3ω hderω
    have hdiff_bound : (differentIdeal (𝓞 K) (𝓞 K')).absNorm ^ 2 ≤ q ^ Module.finrank ℚ K' := by
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hω_diff)
      have hdvd2 := pow_dvd_pow_of_dvd hdvd 2
      have hnorm_sq : (Ideal.span {ω_int}).absNorm ^ 2 = q ^ Module.finrank ℚ K' := by
        rw [← map_pow, Ideal.span_singleton_pow, hω_int_sq, Ideal.absNorm_span_natCast,
          ← IsFractionRing.finrank_eq ℤ ℚ (𝓞 K') K']
      rw [hnorm_sq] at hdvd2
      exact Nat.le_of_dvd (pow_pos hq.pos _) hdvd2
    have hD' : (discr K').natAbs ^ 2 ≤ (D * q) ^ Module.finrank ℚ K' := by
      have hdisc := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) K' (𝓞 K')
      have hfin : Module.finrank ℚ K' = 2 * Module.finrank ℚ K := by
        rw [← Module.finrank_mul_finrank ℚ K K', hdeg, mul_comm]
      calc (discr K').natAbs ^ 2
          = (differentIdeal (𝓞 K) (𝓞 K')).absNorm ^ 2 * ((discr K).natAbs ^ 2) ^ 2 := by
            rw [hdisc, hdeg]; ring
      _ ≤ q ^ Module.finrank ℚ K' * (D ^ Module.finrank ℚ K) ^ 2 :=
            Nat.mul_le_mul hdiff_bound (Nat.pow_le_pow_left hD 2)
      _ = q ^ (2 * Module.finrank ℚ K) * D ^ (2 * Module.finrank ℚ K) := by
            rw [hfin, ← pow_mul, mul_comm (Module.finrank ℚ K) 2]
      _ = (D * q) ^ (2 * Module.finrank ℚ K) := by
            rw [mul_pow, mul_comm (q ^ _)]
      _ = (D * q) ^ Module.finrank ℚ K' := by rw [hfin]
    refine ⟨K', inferInstance, inferInstance, inferInstance, r', hr', hgen', hD', ?_⟩
    intro p hp P' hP'
    letI : P'.IsPrime := hP'.1
    letI : P'.LiesOver (Ideal.span {(p : ℤ)}) := hP'.2
    let P := P'.under (𝓞 K)
    letI : P.LiesOver (Ideal.span {(p : ℤ)}) :=
      Ideal.LiesOver.tower_bot P' P (Ideal.span {(p : ℤ)})
    haveI : P.IsPrime := Ideal.isPrime_of_liesOver P' P
    have hP_bound := hram p hp P ⟨inferInstance, inferInstance⟩
    have htower := Ideal.ramificationIdx_tower (R := ℤ) P P'
    by_cases hpq : p = q
    · have hpq2 : ¬ (p = 2 ∨ p ∈ L) := by
        rw [hpq]
        exact not_or.mpr ⟨hq2, hqL⟩
      rw [if_neg hpq2] at hP_bound
      have hloc : P'.ramificationIdx (𝓞 K) ≤ 2 :=
        ramificationIdx_le_two_tower hdeg P P'
      have hcond : p = 2 ∨ p ∈ q :: L := Or.inr (hpq ▸ List.mem_cons_self)
      rw [if_pos hcond, htower]
      nlinarith
    · have hnotmem : ω_int ∉ P' := by
        intro hmem
        have hqP : ((q : ℤ) : 𝓞 K') ∈ P' := by
          have hqeq : ((q : ℤ) : 𝓞 K') = ω_int ^ 2 := by
            simpa using hω_int_sq.symm
          rw [hqeq, pow_two]
          exact P'.mul_mem_left _ hmem
        have hcomap : (q : ℤ) ∈ P'.under ℤ := hqP
        rw [← Ideal.over_def P' (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton] at hcomap
        have hpdvd : p ∣ q := Int.ofNat_dvd.mp hcomap
        exact hpq ((Nat.dvd_prime hq).mp hpdvd |>.resolve_left hp.ne_one)
      have hndvd : ¬ P' ∣ differentIdeal (𝓞 K) (𝓞 K') := by
        intro hd
        exact hnotmem ((Ideal.dvd_iff_le.mp hd) hω_diff)
      have hunram : Algebra.IsUnramifiedAt (𝓞 K) P' := not_dvd_differentIdeal_iff.mp hndvd
      have he1 : P'.ramificationIdx (𝓞 K) = 1 := Ideal.ramificationIdx_eq_one P' (𝓞 K)
      rw [htower, he1, mul_one]
      refine hP_bound.trans ?_
      split_ifs with h1 h2
      · exact le_rfl
      · simp_all
      · exact by decide
      · exact le_rfl

private lemma hasField_append : ∀ (qs L : List ℕ) (D : ℕ),
    3 ∈ L → (∀ q ∈ qs, q.Prime ∧ q ≠ 2 ∧ q ∉ L) → qs.Nodup →
    HasField L D → HasField (qs ++ L) (D * qs.prod)
  | [], _, D, _, _, _, h => by simpa using h
  | q :: rest, L, D, h3, hprops, hnodup, h => by
    rw [List.nodup_cons] at hnodup
    have hrest : HasField (rest ++ L) (D * rest.prod) :=
      hasField_append rest L D h3
        (fun x hx => hprops x (List.mem_cons_of_mem q hx)) hnodup.2 h
    have hq_prop := hprops q List.mem_cons_self
    have h3' : 3 ∈ rest ++ L := List.mem_append_right rest h3
    have hq_not : q ∉ rest ++ L := by
      rw [List.mem_append]
      exact not_or.mpr ⟨hnodup.1, hq_prop.2.2⟩
    have hcons := hasField_cons h3' hq_prop.1 hq_prop.2.1 hq_not hrest
    simpa only [List.cons_append, List.prod_cons, show (D * rest.prod) * q = D * (q * rest.prod) by ring]
      using hcons

private lemma two_le_ramificationIdx_two {M : Type} [Field M] [NumberField M]
    (x : M) (hx : x ^ 2 = (3 : M)) (P : Ideal (𝓞 M)) [hP : P.IsPrime]
    [P.LiesOver (Ideal.span {(2 : ℤ)})] :
    2 ≤ P.ramificationIdx ℤ := by
  apply two_le_ramificationIdx_of_mem_sq Nat.prime_two P
  have hint : IsIntegral ℤ x := by
    refine ⟨(X ^ 2 - C 3 : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [hx]
  let α : 𝓞 M := ⟨x, hint⟩
  have hα : α ^ 2 = (3 : 𝓞 M) := Subtype.ext hx
  let π : 𝓞 M := α - 1
  have h2Z : (2 : ℤ) ∈ P.under ℤ := by
    rw [← Ideal.over_def P (Ideal.span {(2 : ℤ)})]
    exact Ideal.mem_span_singleton_self _
  have h2P : (2 : 𝓞 M) ∈ P := by
    convert Ideal.mem_comap.mp h2Z
    simp
  have hπ2 : π ^ 2 = (2 : 𝓞 M) * (2 - α) := by
    dsimp [π]
    linear_combination hα
  have hπ_sq_P : π ^ 2 ∈ P := by
    rw [hπ2]
    exact P.mul_mem_right _ h2P
  have hπP : π ∈ P := hP.mem_of_pow_mem 2 hπ_sq_P
  have h2eq : (2 : 𝓞 M) = π ^ 2 * (2 + α) := by
    dsimp [π]
    linear_combination -α * hα
  have hπ2P2 : π ^ 2 ∈ P * P := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hπP hπP
  rw [Nat.cast_ofNat, h2eq, pow_two (P : Ideal (𝓞 M))]
  exact (P * P).mul_mem_right _ hπ2P2

private lemma two_le_ramificationIdx_sq {M : Type} [Field M] [NumberField M]
    {p : ℕ} (hp : p.Prime) (x : M) (hx : x ^ 2 = (p : M))
    (P : Ideal (𝓞 M)) [hP : P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    2 ≤ P.ramificationIdx ℤ := by
  apply two_le_ramificationIdx_of_mem_sq hp P
  have hint : IsIntegral ℤ x := by
    refine ⟨(X ^ 2 - C (p : ℤ) : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [hx]
  let α : 𝓞 M := ⟨x, hint⟩
  have hα : α ^ 2 = (p : 𝓞 M) := Subtype.ext hx
  have hpZ : (p : ℤ) ∈ P.under ℤ := by
    rw [← Ideal.over_def P (Ideal.span {(p : ℤ)})]
    exact Ideal.mem_span_singleton_self _
  have hpP : (p : 𝓞 M) ∈ P := by
    convert Ideal.mem_comap.mp hpZ
    simp
  have hα_sq_P : α ^ 2 ∈ P := by rwa [hα]
  have hαP : α ∈ P := hP.mem_of_pow_mem 2 hα_sq_P
  rw [← hα, pow_two α, pow_two (P : Ideal (𝓞 M))]
  exact Ideal.mul_mem_mul hαP hαP

private lemma discr_bound_real (M : Type) [Field M] [NumberField M]
    (hD : (discr M).natAbs ^ 2 ≤ 26165522663340060 ^ Module.finrank ℚ M) :
    |(discr M : ℝ)| ≤ (Real.sqrt 26165522663340060) ^ Module.finrank ℚ M := by
  have hnat : ((discr M).natAbs : ℝ) ^ 2 ≤
      (26165522663340060 : ℝ) ^ Module.finrank ℚ M := by
    exact_mod_cast hD
  have hsq : |(discr M : ℝ)| ^ 2 ≤
      ((Real.sqrt 26165522663340060) ^ Module.finrank ℚ M) ^ 2 := by
    have h1 : |(discr M : ℝ)| = ((discr M).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have h2 : ((Real.sqrt 26165522663340060) ^ Module.finrank ℚ M) ^ 2 =
        (26165522663340060 : ℝ) ^ Module.finrank ℚ M := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [h1, h2]
    exact hnat
  exact le_of_pow_le_pow_left₀ (by decide) (pow_nonneg (Real.sqrt_nonneg _) _) hsq

private lemma sawin_qs_props :
    ∀ q ∈ ([5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ),
      q.Prime ∧ q ≠ 2 ∧ q ∉ ([3] : List ℕ) := by
  decide +kernel

private lemma sawin_qs_nodup :
    ([5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).Nodup := by
  decide

private lemma sawin_prod :
    12 * ([5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).prod = 26165522663340060 := by
  norm_num

private lemma sawin_T_sub :
    ∀ q ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ),
      q ∈ ([5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ) ++ [3] := by
  decide

private lemma sawin_qs_sub :
    ∀ q ∈ ([5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ) ++ [3],
      q ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ) := by
  decide

private lemma sawin_S_prime :
    ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179] : List ℕ),
      p.Prime := by
  decide +kernel

private lemma sawin_S_le29 :
    ∀ x ∈ ([2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179] : List ℕ),
      (x = 2 ∨ x ∈ ([5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ) ++ [3]) → x ≤ 29 := by
  decide

private lemma sawin_S_odd_T :
    ∀ x ∈ ([2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179] : List ℕ),
      x ≤ 29 → x ≠ 2 → x ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ) := by
  decide

private theorem solution_aux : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H2_R1_H1_R1.H1 := by
  have hfield := hasField_append [5,7,11,13,17,19,23,29,31,37,41,43] [3] 12 (by decide)
    sawin_qs_props sawin_qs_nodup hasField_base
  rcases hfield with ⟨M, fM, nM, rM, r0, hr0, hgen0, hD0, hram0⟩
  let T : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43]
  let S : List ℕ := [2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179]
  let r : {q : ℕ // q ∈ T} → M := fun q => r0 ⟨q.val, sawin_T_sub q.val q.2⟩
  have hr : ∀ q, (r q) ^ 2 = (q.val : M) := fun q => hr0 ⟨q.val, sawin_T_sub q.val q.2⟩
  have hrange : Set.range r = Set.range r0 := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨⟨q.val, sawin_T_sub q.val q.2⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨⟨q.val, sawin_qs_sub q.val q.2⟩, rfl⟩
  have hgen : Algebra.adjoin ℚ (Set.range r) = ⊤ := hrange ▸ hgen0
  rw [sawin_prod] at hD0
  refine ⟨M, fM, nM, rM, r, hr, hgen, discr_bound_real M hD0, ?_⟩
  intro p hp P hP
  letI : P.IsPrime := hP.1
  letI : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have hp_prime : p.Prime := sawin_S_prime p hp
  have hup := hram0 p hp_prime P hP
  by_cases hle29 : p ≤ 29
  · have hup2 : P.ramificationIdx ℤ ≤ 2 := hup.trans (by split_ifs <;> decide)
    rw [if_pos hle29]
    by_cases hp2 : p = 2
    · subst hp2
      exact le_antisymm hup2 (two_le_ramificationIdx_two (r ⟨3, by decide⟩) (hr ⟨3, by decide⟩) P)
    · have hpT : p ∈ T := sawin_S_odd_T p hp hle29 hp2
      exact le_antisymm hup2 (two_le_ramificationIdx_sq hp_prime (r ⟨p, hpT⟩) (hr ⟨p, hpT⟩) P)
  · have hup1 : P.ramificationIdx ℤ ≤ 1 := by
      split_ifs at hup with hcond
      · exact False.elim (hle29 (sawin_S_le29 p hp hcond))
      · exact hup
    rw [if_neg hle29]
    exact le_antisymm hup1 (Ideal.ramificationIdx_pos P ℤ)

end OMA.SawinH1

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H2_R1_H1_R1.H1 :=
  OMA.SawinH1.solution_aux
