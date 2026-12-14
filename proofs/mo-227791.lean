import OMAStatements.S_mo_227791

/-
Crux. For every n ≥ 3, T > 0, skew-Hermitian A and B in M n, and family
U : Controls T → ℝ → M n with U w 0 = 1, U w t unitary on [0,T], and
U w having derivative (A + w(t) • B) * U w t within [0,T] at every t there,
and for every p q : Controls T, set
L_p(v) = ∫ t in 0..T, v(t) • (star (U p t) * (B * U p t)).
Then the norm of U q T - U p T - U p T * L_p(q-p) is at most
(T * ‖B‖)^2 * ‖q-p‖^2. Here v(t) is extended off [0,T] by clamping t.
-/

open OMA.S_mo_227791
open MeasureTheory Set Filter Asymptotics
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

private def controlValue {T : ℝ} (hT : 0 ≤ T) (w : Controls T) (t : ℝ) : ℝ :=
  w (projIcc 0 T hT t)

private lemma controlValue_continuous {T : ℝ} (hT : 0 ≤ T) (w : Controls T) :
    Continuous (controlValue hT w) :=
  w.continuous.comp continuous_projIcc

private lemma unitary_norm {n : ℕ} [Nonempty (Fin n)] {Y : M n}
    (hy : Y ∈ Matrix.unitaryGroup (Fin n) ℂ) : ‖Y‖ = 1 := by
  have h := CStarRing.norm_star_mul_self (x := Y)
  rw [Matrix.mem_unitaryGroup_iff'.mp hy, norm_one] at h
  nlinarith [norm_nonneg Y]

private def kernel {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (V W : ℝ → M n)
    (B : M n) (v : Controls T) (t : ℝ) : M n :=
  controlValue hT v t • (star (V t) * (B * W t))

private lemma kernel_cont {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {V W : ℝ → M n}
    (hV : ContinuousOn V (Icc 0 T)) (hW : ContinuousOn W (Icc 0 T))
    (B : M n) (v : Controls T) :
    ContinuousOn (kernel hT V W B v) (Icc 0 T) :=
  (controlValue_continuous hT v).continuousOn.smul
    (hV.star.mul (continuousOn_const.mul hW))

private lemma kernel_bound {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (V W : ℝ → M n)
    (B : M n) (v : Controls T) (t : ℝ) :
    ‖kernel hT V W B v t‖ ≤ ‖v‖ * (‖V t‖ * (‖B‖ * ‖W t‖)) := by
  rw [kernel, norm_smul]
  exact mul_le_mul (ContinuousMap.norm_coe_le_norm _ _)
    ((norm_mul_le _ _).trans (by
      rw [norm_star]
      exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)))
    (norm_nonneg _) (norm_nonneg _)

private lemma relative_deriv {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {A B : M n}
    (hA : star A = -A) (hB : star B = -B) {U : Controls T → ℝ → M n}
    (hode : ∀ w t (ht : t ∈ Icc 0 T), HasDerivWithinAt (U w)
      ((A + w ⟨t, ht⟩ • B) * U w t) (Icc 0 T) t)
    (p q : Controls T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => star (U p s) * U q s)
      (kernel hT (U p) (U q) B (q - p) t) (Icc 0 T) t := by
  have hd := (hode p t ht).star.mul (hode q t ht)
  change HasDerivWithinAt (fun s => star (U p s) * U q s) _ _ _ at hd
  convert hd using 1
  rw [kernel, controlValue, projIcc_of_mem hT ht, ContinuousMap.sub_apply, sub_smul]
  simp only [star_mul, star_add, star_smul, star_trivial, hA, hB]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_neg, mul_neg,
    neg_mul, mul_assoc, sub_eq_add_neg]
  abel

private lemma endpoint_deriv {n : ℕ} [Nonempty (Fin n)] {T : ℝ} (hT : 0 < T)
    {A B : M n} (hA : star A = -A) (hB : star B = -B)
    (U : Controls T → ℝ → M n) (h0 : ∀ w, U w 0 = 1)
    (hu : ∀ w t, t ∈ Icc 0 T → U w t ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hode : ∀ w t (ht : t ∈ Icc 0 T), HasDerivWithinAt (U w)
      ((A + w ⟨t, ht⟩ • B) * U w t) (Icc 0 T) t)
    (p : Controls T) :
    ∃ D : Controls T →L[ℝ] M n,
      HasFDerivAt (fun w => U w T) D p ∧
      ∀ v, D v = U p T * (∫ t in 0..T, kernel hT.le (U p) (U p) B v t) := by
  have hcont (w : Controls T) : ContinuousOn (U w) (Icc 0 T) :=
    fun t ht => (hode w t ht).continuousWithinAt
  have hk (q : Controls T) (v : Controls T) :
      IntervalIntegrable (kernel hT.le (U p) (U q) B v) volume 0 T :=
    (kernel_cont hT.le (hcont p) (hcont q) B v).intervalIntegrable_of_Icc hT.le
  have hnorm (w : Controls T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖U w t‖ = 1 := unitary_norm (hu w t ht)
  have hbnd (q v : Controls T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖kernel hT.le (U p) (U q) B v t‖ ≤ ‖v‖ * ‖B‖ := by
    simpa [hnorm p t ht, hnorm q t ht] using
      kernel_bound hT.le (U p) (U q) B v t
  let L : Controls T →ₗ[ℝ] M n :=
    { toFun := fun v => ∫ t in 0..T, kernel hT.le (U p) (U p) B v t
      map_add' := by
        intro v w
        simp only [kernel, controlValue, ContinuousMap.add_apply, add_smul]
        exact intervalIntegral.integral_add (hk p v) (hk p w)
      map_smul' := by
        intro r v
        simp only [RingHom.id_apply, kernel, controlValue, ContinuousMap.smul_apply,
          smul_eq_mul, mul_smul]
        rw [intervalIntegral.integral_smul] }
  have hL (v : Controls T) : ‖L v‖ ≤ (‖B‖ * T) * ‖v‖ := by
    change ‖∫ t in 0..T, kernel hT.le (U p) (U p) B v t‖ ≤ _
    calc
      _ ≤ (‖v‖ * ‖B‖) * |T - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (by
          intro t ht
          rw [uIoc_of_le hT.le] at ht
          exact hbnd p v t ⟨ht.1.le, ht.2⟩)
      _ = _ := by rw [sub_zero, abs_of_pos hT]; ring
  let D : Controls T →L[ℝ] M n :=
    (ContinuousLinearMap.mul ℝ (M n) (U p T)).comp (L.mkContinuous _ hL)
  have hD (v : Controls T) :
      D v = U p T * (∫ t in 0..T, kernel hT.le (U p) (U p) B v t) := rfl
  refine ⟨D, hasFDerivAt_iff_isLittleO.mpr ?_, hD⟩
  have htT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hrel (q : Controls T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖U q t - U p t‖ ≤ (‖q - p‖ * ‖B‖) * T := by
    have hbound := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (relative_deriv hT.le hA hB hode p q) (hbnd q (q - p)) ht0 ht
    have heq : U q t - U p t = U p t * (star (U p t) * U q t - 1) := by
      rw [mul_sub, ← mul_assoc, Matrix.mem_unitaryGroup_iff.mp (hu p t ht), one_mul, mul_one]
    rw [heq]
    refine (norm_mul_le _ _).trans ?_
    rw [hnorm p t ht, one_mul]
    simp only [h0, star_one, one_mul, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hident (q : Controls T) :
      (∫ t in 0..T, kernel hT.le (U p) (U q) B (q - p) t) =
        star (U p T) * U q T - 1 := by
    simpa only [Pi.mul_apply, h0, star_one, one_mul] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
        ((hcont p).star.mul (hcont q))
        (fun t ht => (relative_deriv hT.le hA hB hode p q t ⟨ht.1.le, ht.2.le⟩).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2))
        (hk q (q - p))
  have herror (q : Controls T) :
      ‖U q T - U p T - D (q - p)‖ ≤ (T * ‖B‖)^2 * ‖q - p‖^2 := by
    have heq : U q T - U p T - D (q - p) =
        U p T * (∫ t in 0..T, kernel hT.le (U p) (U q) B (q - p) t -
          kernel hT.le (U p) (U p) B (q - p) t) := by
      rw [intervalIntegral.integral_sub (hk q _) (hk p _), hident q, hD, mul_sub, mul_sub,
        ← mul_assoc, Matrix.mem_unitaryGroup_iff.mp (hu p T htT), one_mul, mul_one]
    rw [heq]
    refine (norm_mul_le _ _).trans ?_
    rw [hnorm p T htT, one_mul]
    calc
      _ ≤ (‖q - p‖ * (‖B‖ * ((‖q - p‖ * ‖B‖) * T))) * |T - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (by
          intro t ht
          rw [uIoc_of_le hT.le] at ht
          have htt : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
          have he : kernel hT.le (U p) (U q) B (q - p) t -
              kernel hT.le (U p) (U p) B (q - p) t =
              kernel hT.le (U p) (fun s => U q s - U p s) B (q - p) t := by
            simp only [kernel, mul_sub, smul_sub]
          rw [he]
          refine (kernel_bound hT.le _ _ _ _ _).trans ?_
          rw [hnorm p t htt, one_mul]
          gcongr
          exact hrel q t htt)
      _ = _ := by rw [sub_zero, abs_of_pos hT]; ring
  have hn0 : Tendsto (fun q : Controls T => ‖q - p‖) (𝓝 p) (𝓝 0) := by
    have hc : Continuous (fun q : Controls T => ‖q - p‖) :=
      (continuous_id.sub continuous_const).norm
    simpa using hc.tendsto p
  have hsmall : (fun x : ℝ => x ^ 2) =o[𝓝 0] (fun x : ℝ => x) :=
    isLittleO_pow_id (by decide)
  apply IsLittleO.of_norm_right
  have hbig : (fun q => U q T - U p T - D (q - p)) =O[𝓝 p]
      (fun q => ‖q - p‖ ^ 2) := by
    refine IsBigO.of_bound ((T * ‖B‖)^2) (Eventually.of_forall (fun q => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖q - p‖ : ℝ))]
    exact herror q
  exact hbig.trans_isLittleO (hsmall.comp_tendsto hn0)

private def tracePair {n : ℕ} (Y : M n) : M n →L[ℝ] ℝ :=
  Complex.reCLM.comp ((Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap.comp
    (ContinuousLinearMap.mul ℝ (M n) Y))

private lemma tracePair_apply {n : ℕ} (Y Z : M n) :
    tracePair Y Z = (Matrix.trace (Y * Z)).re := rfl

private lemma tracePair_self_ne_zero {n : ℕ} {X : M n} (hx : star X = -X)
    (hnz : X ≠ 0) : tracePair X X ≠ 0 := by
  intro he
  have htrace : (Matrix.trace (star X * X)).re =
      ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (X j i) := by
    have hz (z : ℂ) : (star z * z).re = Complex.normSq z := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    change Complex.reCLM (∑ i : Fin n, ∑ j : Fin n, star (X j i) * X j i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => hz (X j i))
  rw [hx, neg_mul, Matrix.trace_neg, Complex.neg_re, ← tracePair_apply, he, neg_zero] at htrace
  have hnon (i : Fin n) :
      0 ≤ ∑ j : Fin n, Complex.normSq (X j i) :=
    Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  apply hnz
  ext i j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnon k)).mp
    htrace.symm j (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
      hj i (Finset.mem_univ _))

private lemma choose_annihilator {n : ℕ} (hn : 3 ≤ n) (H B : M n)
    (hH : star H = -H) :
    ∃ X : M n, IsSu X ∧ X ≠ 0 ∧ H * X = X * H ∧ tracePair X B = 0 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hij : i ≠ j := fun he => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val he)
  have hik : i ≠ k := fun he => (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val he)
  have hjk : j ≠ k := fun he => (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val he)
  let K : M n := Complex.I • H
  have hK : K.IsHermitian := by
    change star (Complex.I • H) = Complex.I • H
    simp [star_smul, Complex.star_def, hH]
  let S := hK.eigenvectorUnitary
  let E := Unitary.conjStarAlgAut ℂ (M n) S
  let e (l m : Fin n) : ℂ := if m = l then Complex.I else 0
  let d (l : Fin n) : Fin n → ℂ := fun m => e l m - e k m
  let P := E (Matrix.diagonal (d i))
  let Q := E (Matrix.diagonal (d j))
  have hd (l : Fin n) : IsSu (Matrix.diagonal (d l)) := by
    constructor
    · ext a b
      by_cases hab : a = b
      · subst b
        simp only [Matrix.star_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq, d, e]
        split_ifs <;> simp [Complex.star_def]
      · simp [Matrix.star_apply, Matrix.diagonal_apply_ne, hab, Ne.symm hab]
    · rw [Matrix.trace_diagonal]
      simp [d, e, Finset.sum_sub_distrib]
  have hconj (Y : M n) (hy : IsSu Y) : IsSu (E Y) := by
    constructor
    · rw [← map_star, hy.1, map_neg]
    · change Matrix.trace ((S : M n) * Y * star (S : M n)) = 0
      rw [Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp S.property, one_mul, hy.2]
  have hcomm (f : Fin n → ℂ) : H * E (Matrix.diagonal f) = E (Matrix.diagonal f) * H := by
    have hke : K = E (Matrix.diagonal (fun a => (hK.eigenvalues a : ℂ))) :=
      hK.spectral_theorem
    have hHK : H = (-Complex.I) • K := by
      change H = (-Complex.I) • (Complex.I • H)
      rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    rw [hHK, smul_mul_assoc, mul_smul_comm, hke, ← map_mul, ← map_mul]
    congr 2
    simp only [Matrix.diagonal_mul_diagonal]
    congr 1
    ext a
    exact mul_comm _ _
  have hsmul (r : ℝ) (Y : M n) : E (r • Y) = r • E Y := by
    change (S : M n) * (r • Y) * star (S : M n) = r • ((S : M n) * Y * star (S : M n))
    rw [mul_smul_comm, smul_mul_assoc]
  have hp : IsSu P := hconj _ (hd i)
  have hq : IsSu Q := hconj _ (hd j)
  have hpn : P ≠ 0 := by
    intro hh
    have hh' : Matrix.diagonal (d i) = 0 := E.injective (by simpa [P] using hh)
    have he := congrArg (fun Y : M n => Y i i) hh'
    simpa [d, e, hik] using he
  have hqn (r s : ℝ) (hs : s ≠ 0) : r • P - s • Q ≠ 0 := by
    intro hh
    have hh' : r • Matrix.diagonal (d i) - s • Matrix.diagonal (d j) = 0 :=
      E.injective (calc
        E (r • Matrix.diagonal (d i) - s • Matrix.diagonal (d j)) =
            E (r • Matrix.diagonal (d i)) - E (s • Matrix.diagonal (d j)) := map_sub E _ _
        _ = r • P - s • Q := by rw [hsmul, hsmul]
        _ = E 0 := by rw [hh, map_zero])
    have he := congrArg (fun Y : M n => Y j j) hh'
    simpa [d, e, Ne.symm hij, hjk, hs] using he
  suffices hx : ∃ X : M n, IsSu X ∧ X ≠ 0 ∧ H * X = X * H ∧ tracePair B X = 0 by
    obtain ⟨X, hX, hnX, hcX, htX⟩ := hx
    refine ⟨X, hX, hnX, hcX, ?_⟩
    simpa only [tracePair_apply, Matrix.trace_mul_comm X B] using htX
  by_cases h : tracePair B P = 0
  · exact ⟨P, hp, hpn, hcomm (d i), h⟩
  · let r := tracePair B Q
    let s := tracePair B P
    refine ⟨r • P - s • Q, ⟨?_, ?_⟩, hqn r s h, ?_, ?_⟩
    · simp only [star_sub, star_smul, star_trivial, hp.1, hq.1, smul_neg]
      abel
    · simp [Matrix.trace_sub, Matrix.trace_smul, hp.2, hq.2]
    · simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
        show H * P = P * H from hcomm (d i), show H * Q = Q * H from hcomm (d j)]
    · simp only [map_sub, map_smul, smul_eq_mul, r, s]
      ring

private lemma const_singular {n : ℕ} (hn : 3 ≤ n) {T : ℝ} (hT : 0 < T)
    {A B : M n} (hA : IsSu A) (hB : IsSu B)
    (U : Controls T → ℝ → M n) (h0 : ∀ w, U w 0 = 1)
    (hu : ∀ w t, t ∈ Icc 0 T → U w t ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hode : ∀ w t (ht : t ∈ Icc 0 T), HasDerivWithinAt (U w)
      ((A + w ⟨t, ht⟩ • B) * U w t) (Icc 0 T) t)
    (c : ℝ) :
    DifferentiableAt ℝ (fun w => U w T) (ContinuousMap.const _ c) ∧
    Singular (fun w => U w T) (ContinuousMap.const _ c) := by
  let p : Controls T := ContinuousMap.const _ c
  let H : M n := A + c • B
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hH : star H = -H := by
    simp only [H, star_add, star_smul, star_trivial, hA.1, hB.1, smul_neg, neg_add]
  obtain ⟨X, hX, hnX, hHX, hXB⟩ := choose_annihilator hn H B hH
  obtain ⟨D, hFd, hD⟩ := endpoint_deriv hT hA.1 hB.1 U h0 hu hode p
  refine ⟨hFd.differentiableAt, X, hX, ?_⟩
  have hzero (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun z => star (U p z) * (X * U p z)) 0 (Icc 0 T) t := by
    have hp : HasDerivWithinAt (U p) (H * U p t) (Icc 0 T) t := hode p t ht
    have hd := hp.star.mul (hp.const_mul X)
    change HasDerivWithinAt (fun z => star (U p z) * (X * U p z)) _ _ _ at hd
    convert hd using 1
    simp only [star_mul, hH, mul_neg, neg_mul, mul_assoc]
    rw [← mul_assoc X H, ← hHX, mul_assoc H X, neg_add_cancel]
  have hCC (t : ℝ) (ht : t ∈ Icc 0 T) : U p t * X = X * U p t := by
    have hc := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hzero (fun _ _ => (norm_zero (E := M n)).le) (show 0 ∈ Icc 0 T from ⟨le_rfl, hT.le⟩) ht
    have hc' : star (U p t) * (X * U p t) = X := by
      simpa only [h0, star_one, one_mul, mul_one, zero_mul, norm_le_zero_iff, sub_eq_zero] using hc
    simpa only [← mul_assoc, Matrix.mem_unitaryGroup_iff.mp (hu p t ht), one_mul] using
      congrArg (fun Z : M n => U p t * Z) hc'.symm
  have hcont : ContinuousOn (U p) (Icc 0 T) :=
    fun t ht => (hode p t ht).continuousWithinAt
  change ∀ v : Controls T, fderiv ℝ (fun q => U q T) p v ≠ U p T * X
  intro v hv
  have hint := (kernel_cont hT.le hcont hcont B v).intervalIntegrable_of_Icc
    (μ := volume) hT.le
  have hann : tracePair X (∫ t in 0..T, kernel hT.le (U p) (U p) B v t) = 0 := by
    rw [← (tracePair X).intervalIntegral_comp_comm hint]
    calc
      _ = ∫ _ in 0..T, (0 : ℝ) := intervalIntegral.integral_congr (by
        intro t ht
        rw [uIcc_of_le hT.le] at ht
        change tracePair X (controlValue hT.le v t • (star (U p t) * (B * U p t))) = 0
        have he : Matrix.trace (X * (star (U p t) * (B * U p t))) =
            Matrix.trace (X * B) := by
          calc
            _ = Matrix.trace ((X * star (U p t) * B) * U p t) := by simp only [mul_assoc]
            _ = Matrix.trace (U p t * (X * star (U p t) * B)) := Matrix.trace_mul_comm _ _
            _ = _ := by
              rw [← mul_assoc, ← mul_assoc, hCC t ht, mul_assoc X,
                Matrix.mem_unitaryGroup_iff.mp (hu p t ht), mul_one]
        rw [map_smul, tracePair_apply, he, ← tracePair_apply, hXB, smul_zero])
      _ = 0 := by simp
  rw [hFd.fderiv, hD] at hv
  have he := congrArg (fun Z : M n => star (U p T) * Z) hv
  simp only [← mul_assoc, Matrix.mem_unitaryGroup_iff'.mp (hu p T ⟨hT.le, le_rfl⟩), one_mul] at he
  rw [he] at hann
  exact tracePair_self_ne_zero hX.1 hnX hann

theorem OMA.solution : type_of% @OMA.S_mo_227791.main := by
  intro n hn T hT A B hA hB _ U h0 hu hode _ c
  have huu (w : Controls T) (t : ℝ) (ht : t ∈ Icc 0 T) :=
    Matrix.specialUnitaryGroup_le_unitaryGroup (hu w t ht)
  refine ⟨(const_singular hn hT hA hB U h0 huu hode c).1,
    (const_singular hn hT hA hB U h0 huu hode c).2, ?_⟩
  intro ε hε
  let c' := c + ε / 2
  let w : Controls T := ContinuousMap.const _ c'
  haveI : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  have hs : w - ContinuousMap.const _ c = ContinuousMap.const _ (ε / 2) := by
    ext t
    change c + ε / 2 - c = ε / 2
    ring
  have hd : dist w (ContinuousMap.const _ c) = ε / 2 := by
    rw [dist_eq_norm, hs]
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (by positivity)).mpr (fun _ => by
        simp [Real.norm_eq_abs, abs_of_pos hε])
    · simpa [Real.norm_eq_abs, abs_of_pos hε] using
        ContinuousMap.norm_coe_le_norm (ContinuousMap.const (Icc (0 : ℝ) T) (ε / 2))
          ⟨0, le_rfl, hT.le⟩
  exact ⟨w, by rw [hd]; positivity, by rw [hd]; linarith,
    (const_singular hn hT hA hB U h0 huu hode c').2⟩
