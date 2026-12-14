import OMAStatements.S_mo_374075

-- Crux: For every complex C⋆-algebra A, every closed unital star subalgebra S,
-- every star projection p in A and every a in S with ‖a - p‖ < 1/32,
-- there is a star projection e in S with ‖e - p‖ < 1/2.

open scoped CStarAlgebra

private theorem roundProjection {A : Type*} [CStarAlgebra A]
    (S : StarSubalgebra ℂ A) (hS : IsClosed (S : Set A))
    (p a : A) (hp : IsStarProjection p) (ha : a ∈ S) (hap : ‖a - p‖ < 1 / 32) :
    ∃ e : A, e ∈ S ∧ IsStarProjection e ∧ ‖e - p‖ < 1 / 2 := by
  let h : A := (realPart a : selfAdjoint A)
  have hh : IsSelfAdjoint h := (realPart a).property
  have hmem : h ∈ S := by
    change (realPart a : A) ∈ S
    rw [realPart_apply_coe, ← Complex.coe_smul]
    exact S.smul_mem (S.add_mem ha (S.star_mem' ha)) _
  have hclose : ‖h - p‖ < 1 / 32 := by
    have hp' : realPart p = (⟨p, hp.isSelfAdjoint⟩ : selfAdjoint A) :=
      selfAdjoint.realPart_coe (x := ⟨p, hp.isSelfAdjoint⟩)
    have heq : (realPart (a - p) : A) = h - p := by
      rw [map_sub, hp']
      rfl
    have hbound : ‖(realPart (a - p) : A)‖ ≤ ‖a - p‖ := by
      rw [AddSubgroup.norm_coe]
      exact realPart.norm_le _
    rw [heq] at hbound
    exact hbound.trans_lt hap
  have hnorm : ‖h‖ ≤ 33 / 32 := by
    calc
      ‖h‖ = ‖(h - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖h - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ 33 / 32 := by linarith [hp.norm_le p]
  have hdef : ‖h * h - h‖ < 1 / 8 := by
    have hp' : p * p = p := hp.isIdempotentElem.eq
    have heq : h * h - h = (h - p) * h + p * (h - p) - (h - p) := by
      calc
        _ = (h - p) * h + p * (h - p) - (h - p) + (p * p - p) := by noncomm_ring
        _ = _ := by rw [hp', sub_self, add_zero]
    rw [heq]
    have hb : ‖(h - p) * h‖ ≤ ‖h - p‖ * (33 / 32) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
    have hc : ‖p * (h - p)‖ ≤ ‖h - p‖ := by
      simpa using (norm_mul_le p (h - p)).trans
        (mul_le_mul_of_nonneg_right (hp.norm_le p) (norm_nonneg _))
    linarith [norm_sub_le ((h - p) * h + p * (h - p)) (h - p),
      norm_add_le ((h - p) * h) (p * (h - p))]
  let f (x : ℝ) : ℝ := min 1 (max 0 (2 * x - 1 / 2))
  have hf : Continuous f := by unfold f; fun_prop
  have hpoint : ∀ x ∈ spectrum ℝ h,
      (f x = 0 ∧ |x| < 1 / 4) ∨ (f x = 1 ∧ |x - 1| < 1 / 4) := by
    intro x hx
    have hcalc : cfc (fun t : ℝ ↦ t * t - t) h = h * h - h := by
      rw [cfc_sub (fun t : ℝ ↦ t * t) (fun t : ℝ ↦ t) h (by fun_prop)
        (by fun_prop), cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) h
        (by fun_prop) (by fun_prop), cfc_id' ℝ (a := h) hh]
    have hb := (norm_apply_le_norm_cfc (fun t : ℝ ↦ t * t - t) h hx
      (by fun_prop) hh).trans_lt (hcalc.symm ▸ hdef)
    rw [Real.norm_eq_abs, show x * x - x = x * (x - 1) by ring, abs_mul] at hb
    by_cases hx' : x ≤ 1 / 2
    · have hz : (1 / 2 : ℝ) ≤ |x - 1| := by rw [abs_of_nonpos (by linarith)]; linarith
      have hl := mul_le_mul_of_nonneg_left hz (abs_nonneg x)
      have hxsmall : |x| < 1 / 4 := by linarith
      have hxupper := le_abs_self x
      refine Or.inl ⟨?_, hxsmall⟩
      change min 1 (max 0 (2 * x - 1 / 2)) = 0
      rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
    · have hz : (1 / 2 : ℝ) ≤ |x| := (le_of_not_ge hx').trans (le_abs_self x)
      have hl := mul_le_mul_of_nonneg_right hz (abs_nonneg (x - 1))
      have hxsmall : |x - 1| < 1 / 4 := by linarith
      have hxlower := neg_le_abs (x - 1)
      refine Or.inr ⟨?_, hxsmall⟩
      change min 1 (max 0 (2 * x - 1 / 2)) = 1
      exact min_eq_left ((show (1 : ℝ) ≤ 2 * x - 1 / 2 by linarith).trans (le_max_right _ _))
  let e : A := cfc f h
  have he : IsStarProjection e := by
    refine ⟨?_, cfc_predicate f h⟩
    change cfc f h * cfc f h = cfc f h
    rw [← cfc_mul f f h hf.continuousOn hf.continuousOn]
    exact cfc_congr fun x hx ↦ by
      rcases hpoint x hx with ⟨hz, _⟩ | ⟨hz, _⟩ <;> simp [hz]
  have hdist : ‖e - h‖ ≤ 1 / 4 := by
    have heq : cfc (fun x : ℝ ↦ f x - x) h = e - h := by
      rw [cfc_sub f (fun x : ℝ ↦ x) h hf.continuousOn continuous_id.continuousOn,
        cfc_id' ℝ (a := h) hh]
    rw [← heq]
    apply norm_cfc_le (by norm_num)
    intro x hx
    rw [Real.norm_eq_abs]
    rcases hpoint x hx with ⟨hz, hb⟩ | ⟨hz, hb⟩
    · simpa [hz] using hb.le
    · simpa [hz, abs_sub_comm] using hb.le
  refine ⟨e, cfc_mem (𝕜' := ℂ) (hs := hS) f hmem, he, ?_⟩
  have ht : ‖e - p‖ ≤ ‖e - h‖ + ‖h - p‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub e h p
  linarith

-- The polar unitary of the invertible intertwiner conjugates the projections.
private theorem closeProjectionUnitary {A : Type*} [CStarAlgebra A]
    {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hclose : ‖p - q‖ < 1 / 2) :
    ∃ u : unitary A, Unitary.conjStarAlgAut ℂ A u q = p := by
  letI := CStarAlgebra.spectralOrder A
  letI := CStarAlgebra.spectralOrderedRing A
  let s := p * q + (1 - p) * (1 - q)
  have hsclose : ‖1 - s‖ < 1 := by
    have heq : 1 - s = (p - q) * (1 - q) - (p - q) * q := by
      calc
        _ = (p - q) * (1 - q) - (p - q) * q - (q * q - q) - (q * q - q) := by
          dsimp [s]
          noncomm_ring
        _ = _ := by rw [hq.isIdempotentElem.eq, sub_self, sub_zero, sub_zero]
    have h₁ : ‖(p - q) * (1 - q)‖ ≤ ‖p - q‖ := by
      simpa using (norm_mul_le (p - q) (1 - q)).trans
        (mul_le_mul_of_nonneg_left (hq.one_sub.norm_le _) (norm_nonneg _))
    have h₂ : ‖(p - q) * q‖ ≤ ‖p - q‖ := by
      simpa using (norm_mul_le (p - q) q).trans
        (mul_le_mul_of_nonneg_left (hq.norm_le _) (norm_nonneg _))
    rw [heq]
    linarith [norm_sub_le ((p - q) * (1 - q)) ((p - q) * q)]
  have hsu : IsUnit s := by
    simpa using (isUnit_one_sub_of_norm_lt_one hsclose)
  have hsq : s * q = p * s := by
    dsimp [s]
    simp only [add_mul, mul_add, mul_assoc, hq.isIdempotentElem.eq, hp.mul_one_sub_self,
      hq.one_sub_mul_self, mul_zero, add_zero, ← mul_assoc p p q, hp.isIdempotentElem.eq]
    rw [← mul_assoc p (1 - p) (1 - q), hp.mul_one_sub_self, zero_mul, add_zero]
  have hqs : q * star s = star s * p := by
    simpa only [star_mul, hq.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq]
      using congrArg star hsq
  let b := star s * s
  have hb : 0 ≤ b := star_mul_self_nonneg s
  have hbc : Commute b q := by
    change (star s * s) * q = q * (star s * s)
    rw [mul_assoc, hsq, ← mul_assoc, ← hqs, mul_assoc]
  obtain ⟨r, hr⟩ := (CFC.isUnit_sqrt_iff b hb).2 (hsu.star.mul hsu)
  have hrstar : star r = r := by
    apply Units.ext
    rw [Units.coe_star, hr]
    exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg b)).star_eq
  have hri : star ((↑r⁻¹ : A)) = ↑r⁻¹ := by
    rw [← Units.coe_star_inv, hrstar]
  have hrcomm : Commute (↑r⁻¹ : A) q := by
    apply Commute.units_inv_left
    rw [hr, CFC.sqrt_eq_cfc]
    exact hbc.cfc_nnreal _
  have hrsq : (r : A) * r = b := by
    rw [hr, CFC.sqrt_mul_sqrt_self b hb]
  let w := s * (↑r⁻¹ : A)
  have hw : star w * w = 1 := by
    dsimp [w]
    rw [star_mul, hri, mul_assoc, ← mul_assoc (star s) s, ← show b = star s * s from rfl,
      ← hrsq, mul_assoc (r : A) (r : A), Units.mul_inv, mul_one, Units.inv_mul]
  let u : unitary A := ⟨w, ((hsu.mul r⁻¹.isUnit).mem_unitary_iff_star_mul_self).2 hw⟩
  refine ⟨u, ?_⟩
  have huw : w * q = p * w := by
    dsimp [w]
    rw [mul_assoc, hrcomm.eq, ← mul_assoc, hsq, mul_assoc]
  change w * q * star w = p
  rw [huw, mul_assoc]
  exact (congrArg (p * ·) (Unitary.coe_mul_star_self u)).trans (mul_one p)

open Matrix Unitary

private theorem orderedBinarySum {ι : Type*} [Fintype ι] [LinearOrder ι]
    {f g : ι → ℝ} (hf : Antitone f) (hg : Antitone g)
    (hf01 : ∀ i, f i = 0 ∨ f i = 1) (hg01 : ∀ i, g i = 0 ∨ g i = 1)
    (hsum : ∑ i, f i = ∑ i, g i) : f = g := by
  classical
  have hle {a b : ι → ℝ} (ha : Antitone a) (hb : Antitone b)
      (ha01 : ∀ i, a i = 0 ∨ a i = 1) (hb01 : ∀ i, b i = 0 ∨ b i = 1)
      (hs : ∑ i, a i = ∑ i, b i) (i : ι) : a i ≤ b i := by
    by_contra! hi
    have hai : a i = 1 := by rcases ha01 i with h | h <;> rcases hb01 i with h' | h' <;> linarith
    have hbi : b i = 0 := by rcases hb01 i with h | h <;> linarith
    have hba (j : ι) : b j ≤ a j := by
      rcases le_total j i with hj | hj
      · have h := ha hj
        rcases hb01 j with h' | h' <;> linarith
      · have h := hb hj
        rcases ha01 j with h' | h' <;> linarith
    have := Finset.sum_lt_sum (s := Finset.univ) (fun j _ ↦ hba j)
      ⟨i, Finset.mem_univ i, hi⟩
    exact (ne_of_lt this) hs.symm
  exact funext fun i ↦ le_antisymm (hle hf hg hf01 hg01 hsum i)
    (hle hg hf hg01 hf01 hsum.symm i)

-- The trace determines the number of eigenvalues equal to one.
private theorem matrixProjectionUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (T : Matrix ι ι ℂ →ₗ[ℂ] ℂ) (hT1 : T 1 = 1)
    (hT : ∀ x y, T (x * y) = T (y * x))
    {P Q : Matrix ι ι ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : T P = T Q) :
    ∃ u : unitary (Matrix ι ι ℂ), conjStarAlgAut ℂ _ u Q = P := by
  classical
  let i₀ : ι := Classical.choice ‹Nonempty ι›
  let c := T (single i₀ i₀ 1)
  have hc (i : ι) : T (single i i 1) = c := by
    simpa [c] using hT (single i i₀ 1) (single i₀ i 1)
  have hc_ne : c ≠ 0 := by
    intro hz
    have : T (1 : Matrix ι ι ℂ) = 0 := by
      rw [← sum_single_one, map_sum]
      simp only [hc, hz, Finset.sum_const_zero]
    exact one_ne_zero (hT1.symm.trans this)
  have hd (d : ι → ℂ) : T (diagonal d) = c * ∑ i, d i := by
    rw [← sum_single_eq_diagonal, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show single i i (d i) = d i • single i i (1 : ℂ) by simp [smul_single],
      map_smul, hc, smul_eq_mul, mul_comm]
  have hconj (u : unitary (Matrix ι ι ℂ)) (m : Matrix ι ι ℂ) :
      T (conjStarAlgAut ℂ _ u m) = T m := by
    rw [conjStarAlgAut_apply, hT, ← mul_assoc, coe_star_mul_self, one_mul]
  have hPH : P.IsHermitian := hP.isSelfAdjoint.star_eq
  have hQH : Q.IsHermitian := hQ.isSelfAdjoint.star_eq
  have heig {M : Matrix ι ι ℂ} (hM : IsStarProjection M) (hMH : M.IsHermitian) (i : ι) :
      hMH.eigenvalues i = 0 ∨ hMH.eigenvalues i = 1 := by
    have := hM.isIdempotentElem.spectrum_subset ℝ (hMH.eigenvalues_mem_spectrum_real i)
    simpa using this
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hsum {M : Matrix ι ι ℂ} (hMH : M.IsHermitian) :
      T M = c * ((∑ i, hMH.eigenvalues₀ i : ℝ) : ℂ) := by
    calc
      T M = T (conjStarAlgAut ℂ _ hMH.eigenvectorUnitary
          (diagonal (RCLike.ofReal ∘ hMH.eigenvalues))) := congrArg T hMH.spectral_theorem
      _ = c * ∑ i, (hMH.eigenvalues i : ℂ) := by rw [hconj, hd]; rfl
      _ = c * ((∑ i, hMH.eigenvalues₀ i : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        congr 1
        exact Equiv.sum_comp e.symm (fun i ↦ (hMH.eigenvalues₀ i : ℂ))
  have hs : ∑ i, hPH.eigenvalues₀ i = ∑ i, hQH.eigenvalues₀ i := by
    rw [hsum hPH, hsum hQH] at hPQ
    exact Complex.ofReal_injective (mul_left_cancel₀ hc_ne hPQ)
  have h₀ {M : Matrix ι ι ℂ} (hM : IsStarProjection M) (hMH : M.IsHermitian)
      (i : Fin (Fintype.card ι)) : hMH.eigenvalues₀ i = 0 ∨ hMH.eigenvalues₀ i = 1 := by
    simpa only [Matrix.IsHermitian.eigenvalues, show
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm = e.symm from rfl,
      Equiv.symm_apply_apply] using heig hM hMH (e i)
  have hvals : hPH.eigenvalues = hQH.eigenvalues := by
    have h := orderedBinarySum hPH.eigenvalues₀_antitone hQH.eigenvalues₀_antitone
      (h₀ hP hPH) (h₀ hQ hQH) hs
    exact congrArg (fun f : Fin (Fintype.card ι) → ℝ ↦ fun i : ι ↦ f (e.symm i)) h
  refine ⟨hPH.eigenvectorUnitary * star hQH.eigenvectorUnitary, ?_⟩
  rw [conjStarAlgAut_mul_apply, hQH.conjStarAlgAut_star_eigenvectorUnitary, ← hvals]
  exact hPH.spectral_theorem.symm

open OMA.S_mo_374075

theorem OMA.solution : type_of% @OMA.S_mo_374075.main := by
  classical
  intro A _ hA τ hτ _ p q hp hq ht
  rcases hA with ⟨B, hBmon, hBmat, hBdense⟩
  obtain ⟨a, ha, hap⟩ := hBdense.exists_dist_lt p (ε := 1 / 32) (by norm_num)
  obtain ⟨b, hb, hbq⟩ := hBdense.exists_dist_lt q (ε := 1 / 32) (by norm_num)
  obtain ⟨n, han⟩ := Set.mem_iUnion.mp ha
  obtain ⟨m, hbm⟩ := Set.mem_iUnion.mp hb
  let k := max n m
  obtain ⟨e⟩ := hBmat k
  letI : FiniteDimensional ℂ (B k) :=
    FiniteDimensional.of_surjective e.toAlgEquiv.toLinearEquiv.toLinearMap e.surjective
  have hclosed : IsClosed (B k : Set A) :=
    Submodule.closed_of_finiteDimensional (B k).toSubalgebra.toSubmodule
  obtain ⟨P, hPm, hP, hPp⟩ := roundProjection (B k) hclosed p a hp
    (hBmon (le_max_left n m) han) (by simpa only [dist_eq_norm, norm_sub_rev p a] using hap)
  obtain ⟨Q, hQm, hQ, hQq⟩ := roundProjection (B k) hclosed q b hq
    (hBmon (le_max_right n m) hbm) (by simpa only [dist_eq_norm, norm_sub_rev q b] using hbq)
  obtain ⟨up, hup⟩ := closeProjectionUnitary hp hP (by simpa only [norm_sub_rev P p] using hPp)
  obtain ⟨uq, huq⟩ := closeProjectionUnitary hq hQ (by simpa only [norm_sub_rev Q q] using hQq)
  have htrace (u : unitary A) (x : A) : τ (conjStarAlgAut ℂ A u x) = τ x := by
    rw [conjStarAlgAut_apply, hτ.2.2, ← mul_assoc, coe_star_mul_self, one_mul]
  have hPQ : τ P = τ Q := by
    calc
      τ P = τ p := by rw [← hup, htrace]
      _ = τ q := ht
      _ = τ Q := by rw [← huq, htrace]
  let ι := Fin (2 ^ k)
  letI : Nonempty ι := Fin.pos_iff_nonempty.mp (pow_pos (by norm_num) _)
  let φ : Matrix ι ι ℂ →⋆ₐ[ℂ] A := (B k).subtype.comp e.toStarAlgHom
  have hφ : Function.Injective φ := Subtype.val_injective.comp e.injective
  let P' : Matrix ι ι ℂ := e.symm ⟨P, hPm⟩
  let Q' : Matrix ι ι ℂ := e.symm ⟨Q, hQm⟩
  have hP' : φ P' = P := by simp [φ, P']
  have hQ' : φ Q' = Q := by simp [φ, Q']
  have liftProjection {x : Matrix ι ι ℂ} (hx : IsStarProjection (φ x)) : IsStarProjection x := by
    rw [isStarProjection_iff'] at hx ⊢
    exact ⟨hφ (by simpa only [map_mul] using hx.1), hφ (by simpa only [map_star] using hx.2)⟩
  let T := τ.toLinearMap.comp φ.toAlgHom.toLinearMap
  have hT1 : T 1 = 1 := by simpa [T] using hτ.1
  have hT (x y) : T (x * y) = T (y * x) := by
    simpa [T] using hτ.2.2 (φ x) (φ y)
  have hTproj : T P' = T Q' := by
    change τ (φ P') = τ (φ Q')
    rwa [hP', hQ']
  obtain ⟨w, hw⟩ := matrixProjectionUnitary T hT1 hT
    (liftProjection (hP'.symm ▸ hP)) (liftProjection (hQ'.symm ▸ hQ)) hTproj
  let ua : unitary A := ⟨φ w, Unitary.map_mem φ w.property⟩
  have hua : conjStarAlgAut ℂ A ua Q = P := by
    rw [← hQ', ← hP']
    change φ (w : Matrix ι ι ℂ) * φ Q' * star (φ (w : Matrix ι ι ℂ)) = φ P'
    simpa only [conjStarAlgAut_apply, map_mul, map_star] using congrArg φ hw
  have huq' : conjStarAlgAut ℂ A (star uq) q = Q := by
    rw [← conjStarAlgAut_symm]
    exact (conjStarAlgAut ℂ A uq).symm_apply_eq.mpr huq.symm
  let u := up * (ua * star uq)
  have hu : (u : A) * q * star (u : A) = p := by
    change conjStarAlgAut ℂ A (up * (ua * star uq)) q = p
    rw [conjStarAlgAut_mul_apply, conjStarAlgAut_mul_apply, huq', hua, hup]
  let v := (u : A) * q
  have hfinal : v * star v = p := by
    dsimp [v]
    rw [star_mul, hq.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc (u : A) q q,
      hq.isIdempotentElem.eq, hu]
  have hinitial : star v * v = q := by
    dsimp [v]
    rw [star_mul, hq.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (star (u : A)) (u : A) q,
      coe_star_mul_self, one_mul, hq.isIdempotentElem.eq]
  exact ⟨v, by rw [mul_assoc, hinitial, show v * q = v by
      dsimp [v]; rw [mul_assoc, hq.isIdempotentElem.eq]], hfinal, hinitial⟩
