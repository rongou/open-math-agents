import OMAStatements.S_wp_lyapunov_function_lyapunov_s_second_method_for_stability

open Matrix Filter
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Topology

namespace LyapunovProof

open OMA.S_wp_lyapunov_function_lyapunov_s_second_method_for_stability

variable {n : ℕ}

private noncomputable abbrev lift (A : Matrix (Fin n) (Fin n) ℝ) :=
  A.map (algebraMap ℝ ℂ)

private theorem spectrum_eigen (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ Module.End.HasEigenvalue A.toLin' z := by
  rw [← Matrix.spectrum_toLin', Module.End.hasEigenvalue_iff_mem_spectrum]

private theorem small_step (A : Matrix (Fin n) (Fin n) ℝ) (hA : HurwitzStable A) :
    ∃ t : ℝ, 0 < t ∧ ∀ w ∈ spectrum ℂ (1 + t • lift A), ‖w‖ < 1 := by
  have he : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0,
      ∀ z ∈ spectrum ℂ (lift A), 2 * z.re + t * Complex.normSq z < 0 := by
    apply (Matrix.finite_spectrum (lift A)).eventually_all.mpr
    intro z hz
    have hz' := hA z ((spectrum_eigen _ _).mp hz)
    have hc : Continuous (fun t : ℝ => 2 * z.re + t * Complex.normSq z) := by
      fun_prop
    have hh : (fun t : ℝ => 2 * z.re + t * Complex.normSq z) 0 < 0 := by
      simp
      linarith
    exact (hc.continuousAt.eventually_lt continuousAt_const hh).filter_mono nhdsWithin_le_nhds
  have hm : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, t ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t, ht, h⟩ := (hm.and he).exists
  have ht' : 0 < t := ht
  refine ⟨t, ht', ?_⟩
  intro w hw
  obtain ⟨v, hv⟩ := ((spectrum_eigen _ _).mp hw).exists_hasEigenvector
  obtain ⟨hv, hv0⟩ := Module.End.hasEigenvector_iff.mp hv
  have hv' := Module.End.mem_eigenspace_iff.mp hv
  rw [Matrix.toLin'_apply, add_mulVec, one_mulVec, smul_mulVec] at hv'
  let z : ℂ := (w - 1) / (t : ℂ)
  have hz : w = 1 + (t : ℂ) * z := by
    dsimp [z]
    field_simp [show (t : ℂ) ≠ 0 by exact_mod_cast ht'.ne']
    ring
  have hvz : (lift A) *ᵥ v = z • v := by
    funext i
    have hi := congrFun hv' i
    rw [hz] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul] at hi ⊢
    apply mul_left_cancel₀ (show (t : ℂ) ≠ 0 by exact_mod_cast ht'.ne')
    linear_combination hi
  have hze : z ∈ spectrum ℂ (lift A) :=
    (spectrum_eigen _ _).mpr
      (Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr
          (by simpa only [Matrix.toLin'_apply] using hvz), hv0⟩))
  have hs : ‖w‖ ^ 2 = 1 + t * (2 * z.re + t * Complex.normSq z) := by
    rw [Complex.sq_norm, hz]
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  nlinarith [mul_neg_of_pos_of_neg ht' (h z hze), norm_nonneg w]

private theorem contracting_power (B : Matrix (Fin n) (Fin n) ℂ)
    [Nonempty (Fin n)] (hB : ∀ w ∈ spectrum ℂ B, ‖w‖ < 1) :
    ∃ k : ℕ, 0 < k ∧ ‖B ^ k‖ < 1 := by
  have hr : spectralRadius ℂ B < 1 := by
    simpa using spectrum.spectralRadius_lt_of_forall_lt B
      (r := 1) (fun w hw => hB w hw)
  have he := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius B).eventually
    (eventually_lt_nhds hr)
  obtain ⟨k, hk, h⟩ := (eventually_gt_atTop (0 : ℕ)).and he |>.exists
  have h' : ‖B ^ k‖ ^ (1 / (k : ℝ)) < 1 := by
    exact ENNReal.ofReal_lt_one.mp h
  refine ⟨k, hk, (Real.rpow_lt_rpow_iff (norm_nonneg _) zero_le_one (z := 1 / (k : ℝ)) ?_).mp ?_⟩
  · positivity
  · simpa only [Real.one_rpow] using h'

private theorem contraction_definite (C : Matrix (Fin n) (Fin n) ℂ) (hC : ‖C‖ < 1) :
    (1 - Cᴴ * C).PosDef := by
  let r := ‖C‖ ^ 2
  have hle : Cᴴ * C ≤ r • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simpa only [Algebra.algebraMap_eq_smul_one, star_eq_conjTranspose] using
      (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := C))
  have hs : (r • (1 : Matrix (Fin n) (Fin n) ℂ) - Cᴴ * C).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)
  have hp : (0 : ℝ) < 1 - r := by
    dsimp [r]
    nlinarith [norm_nonneg C]
  have h := (Matrix.PosDef.one (n := Fin n) (R := ℂ)).smul hp |>.add_posSemidef hs
  rw [← add_sub_assoc, ← add_smul, sub_add_cancel] at h
  simpa using h

private theorem posDef_real_part {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosDef) :
    (C.map Complex.re).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i j).re) hC.isHermitian
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using hij
  · let v : Fin n → ℂ := fun i => (x i : ℂ)
    have hv : v ≠ 0 := by
      intro he
      apply hx
      funext i
      simpa [v] using congrArg Complex.re (congrFun he i)
    have hp := (Complex.pos_iff.mp (hC.dotProduct_mulVec_pos hv)).1
    simpa [v, dotProduct, mulVec, Complex.re_sum, Complex.mul_re, Complex.star_def]
      using hp

private theorem re_quadratic (P : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℂ) :
    (star v ⬝ᵥ (lift P *ᵥ v)).re =
      (fun i => (v i).re) ⬝ᵥ (P *ᵥ fun i => (v i).re) +
      (fun i => (v i).im) ⬝ᵥ (P *ᵥ fun i => (v i).im) := by
  simp only [dotProduct, mulVec, Complex.re_sum, Complex.im_sum, Complex.mul_re,
    Complex.mul_im, Matrix.map_apply, (show ⇑(algebraMap ℝ ℂ) = Complex.ofReal from rfl),
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Pi.star_apply,
    Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add,
    Finset.sum_add_distrib, add_zero]

private theorem re_quadratic_pos {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {v : Fin n → ℂ} (hv : v ≠ 0) : 0 < (star v ⬝ᵥ (lift P *ᵥ v)).re := by
  rw [re_quadratic]
  let a : Fin n → ℝ := fun i => (v i).re
  let b : Fin n → ℝ := fun i => (v i).im
  change 0 < a ⬝ᵥ (P *ᵥ a) + b ⬝ᵥ (P *ᵥ b)
  have hpos (x : Fin n → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (P *ᵥ x) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_pos hx
  have hn (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hpos x hx).le
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      apply hv
      funext i
      exact Complex.ext (congrFun ha i) (congrFun hb i)
    exact add_pos_of_nonneg_of_pos (hn a) (hpos b hb)
  · exact add_pos_of_pos_of_nonneg (hpos a ha) (hn b)

private theorem lift_transpose (B : Matrix (Fin n) (Fin n) ℝ) :
    lift Bᵀ = (lift B)ᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply,
    (show ⇑(algebraMap ℝ ℂ) = Complex.ofReal from rfl)]

private theorem lift_step (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    lift (1 + t • A) = 1 + t • lift A := by
  change (algebraMap ℝ ℂ).mapMatrix (1 + t • A) = _
  rw [map_add, map_one]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, Complex.real_smul, smul_eq_mul,
    (show ⇑(algebraMap ℝ ℂ) = Complex.ofReal from rfl)]

private theorem real_contraction (B : Matrix (Fin n) (Fin n) ℝ) {k : ℕ}
    (h : ‖(lift B) ^ k‖ < 1) : (1 - (B ^ k)ᵀ * B ^ k).PosDef := by
  have he : lift (1 - (B ^ k)ᵀ * B ^ k) = 1 - ((lift B) ^ k)ᴴ * (lift B) ^ k := by
    change (algebraMap ℝ ℂ).mapMatrix (1 - (B ^ k)ᵀ * B ^ k) = _
    rw [map_sub, map_one, map_mul]
    change 1 - lift (B ^ k)ᵀ * (algebraMap ℝ ℂ).mapMatrix (B ^ k) = _
    rw [lift_transpose]
    change 1 - ((algebraMap ℝ ℂ).mapMatrix (B ^ k))ᴴ *
      (algebraMap ℝ ℂ).mapMatrix (B ^ k) = _
    rw [map_pow]
    rfl
  have hp := posDef_real_part (he ▸ (contraction_definite ((lift B) ^ k) h) :
    (lift (1 - (B ^ k)ᵀ * B ^ k)).PosDef)
  convert hp using 1
  ext i j
  rfl

private theorem discrete_sum (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosSemidef ∧ (0 < k → P.PosDef) ∧
      P - Bᵀ * P * B = 1 - (B ^ k)ᵀ * B ^ k := by
  induction k with
  | zero =>
    exact ⟨0, Matrix.PosSemidef.zero, fun h => (Nat.lt_irrefl _ h).elim, by simp⟩
  | succ k ih =>
    obtain ⟨P, hP, _, hE⟩ := ih
    have hs : (Bᵀ * P * B).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        hP.conjTranspose_mul_mul_same B
    have hp := (Matrix.PosDef.one (R := ℝ)).add_posSemidef hs
    refine ⟨1 + Bᵀ * P * B, hp.posSemidef, fun _ => hp, ?_⟩
    calc
      _ = 1 - Bᵀ * (1 - (P - Bᵀ * P * B)) * B := by noncomm_ring
      _ = _ := by
        rw [hE, sub_sub_cancel, pow_succ B k, transpose_mul]
        noncomm_ring

private theorem forward (A : Matrix (Fin n) (Fin n) ℝ) (hA : HurwitzStable A) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ (-(Aᵀ * P + P * A)).PosDef := by
  classical
  by_cases hn : Nonempty (Fin n)
  · haveI := hn
    obtain ⟨t, ht, hB⟩ := small_step A hA
    let B : Matrix (Fin n) (Fin n) ℝ := 1 + t • A
    have he : lift B = 1 + t • lift A := lift_step A t
    obtain ⟨k, hk, hc⟩ := contracting_power (lift B) (he ▸ hB)
    obtain ⟨P, _, hP, hE⟩ := discrete_sum B k
    have hpd := hP hk
    have hd : (P - Bᵀ * P * B).PosDef := hE ▸ real_contraction B hc
    have hs : (Aᵀ * P * A).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        hpd.posSemidef.conjTranspose_mul_mul_same A
    have hp := hd.add_posSemidef (hs.smul (sq_nonneg t))
    have hidentity :
        P - Bᵀ * P * B + t ^ 2 • (Aᵀ * P * A) = t • -(Aᵀ * P + P * A) := by
      dsimp [B]
      simp only [transpose_add, transpose_one, transpose_smul, add_mul, mul_add, one_mul,
        mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg, pow_two, mul_smul]
      abel
    rw [hidentity] at hp
    refine ⟨P, hpd, ?_⟩
    simpa [smul_smul, ht.ne'] using hp.smul (inv_pos.mpr ht)
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    have he : (-(Aᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) + 1 * A)) = 1 :=
      Subsingleton.elim _ _
    refine ⟨1, Matrix.PosDef.one, ?_⟩
    rw [he]
    exact Matrix.PosDef.one

private theorem backward (A : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef) (hQ : (-(Aᵀ * P + P * A)).PosDef) :
    HurwitzStable A := by
  intro z hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  obtain ⟨hv, hv0⟩ := Module.End.hasEigenvector_iff.mp hv
  have he : lift A *ᵥ v = z • v := Module.End.mem_eigenspace_iff.mp hv
  have hp := re_quadratic_pos hP hv0
  have hq := re_quadratic_pos hQ hv0
  have hmap : lift (-(Aᵀ * P + P * A)) = -((lift A)ᴴ * lift P + lift P * lift A) := by
    change (algebraMap ℝ ℂ).mapMatrix (-(Aᵀ * P + P * A)) = _
    rw [map_neg, map_add, map_mul, map_mul]
    change -(lift Aᵀ * lift P + lift P * lift A) = _
    rw [lift_transpose]
  rw [hmap, neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add,
    ← mulVec_mulVec, dotProduct_mulVec (star v) (lift A)ᴴ,
    ← star_mulVec, ← mulVec_mulVec, he, star_smul, smul_dotProduct, mulVec_smul,
    dotProduct_smul] at hq
  let q := star v ⬝ᵥ (lift P *ᵥ v)
  change 0 < (-(star z * q + z * q)).re at hq
  change 0 < q.re at hp
  simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im] at hq
  by_contra! h
  nlinarith [mul_nonneg h hp.le]

end LyapunovProof

theorem OMA.solution :
    type_of% @OMA.S_wp_lyapunov_function_lyapunov_s_second_method_for_stability.main := by
  intro n A
  constructor
  · exact LyapunovProof.forward A
  · rintro ⟨P, hP, hQ⟩
    exact LyapunovProof.backward A P hP hQ
