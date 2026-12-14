import OMAStatements.S_mo_237668
import Mathlib.Analysis.InnerProductSpace.TensorProduct

open OMA.S_mo_237668
open scoped TensorProduct InnerProductSpace

namespace OMA.P_mo_237668

lemma solveRec {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    (L : A →L[ℂ] A) (h : ‖L‖ < 1) (b : A) : ∃ x, x - L x = b := by
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one h
  refine ⟨(↑u⁻¹ : A →L[ℂ] A) b, ?_⟩
  have he := congrArg (fun f : A →L[ℂ] A => f b) u.mul_inv
  rw [hu] at he
  simpa [mul_apply_eq_comp] using he

end OMA.P_mo_237668

open OMA.P_mo_237668

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_237668.main := by
  classical
  intro A B _ _ j hs e he T ht _
  obtain ⟨_, _, H, K, hH, iH, cH, hK, iK, cK, π, σ, v, hπ, hσ, hv, hip, hac⟩ := hs
  let V := v.isometryOfInner (𝕜 := ℂ) (by
    intro p q
    induction p using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      induction q using TensorProduct.induction_on with
      | zero => simp
      | tmul z w => simpa using hip x y z w
      | add p q hp hq => simp [inner_add_right, hp, hq]
    | add p q hp hq => simp [inner_add_left, hp, hq])
  let F : A →ₗ[ℂ] A →ₗ[ℂ] A := TensorProduct.curry
    ((LinearMapClass.linearMap e).comp (LinearMapClass.linearMap j))
  have hf (a b : A) : F a b = e (j (a ⊗ₜ[ℂ] b)) := rfl
  have ht' (a b : A) : T (F a b) = F (T a) (T b) := ht a b
  have hn (a b : A) : ‖F a b‖ ≤ ‖a‖ * ‖b‖ := by
    rw [hf, NonUnitalStarAlgHom.norm_map e he.1,
      ← NonUnitalStarAlgHom.norm_map σ hσ]
    have eqv (p : H ⊗[ℂ] H) :
        σ (j (a ⊗ₜ[ℂ] b)) (v p) = v (TensorProduct.mapL (π a) (π b) p) := by
      induction p using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => exact hac a b x y
      | add x y hx hy => simp [hx, hy]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    refine hv.induction_on (p := fun z : K => ‖σ (j (a ⊗ₜ[ℂ] b)) z‖ ≤ (‖a‖ * ‖b‖) * ‖z‖) z ?_ ?_
    · exact isClosed_le ((σ (j (a ⊗ₜ[ℂ] b))).continuous.norm) (continuous_const.mul continuous_norm)
    · intro p
      rw [eqv p]
      change ‖V (TensorProduct.mapL (π a) (π b) p)‖ ≤ _ * ‖V p‖
      rw [V.norm_map, V.norm_map]
      calc
        _ ≤ ‖TensorProduct.mapL (π a) (π b)‖ * ‖p‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := by
          gcongr
          simpa [NonUnitalStarAlgHom.norm_map π hπ] using TensorProduct.norm_mapL_le (π a) (π b)
  let L (a : A) := (F a).mkContinuous ‖a‖ (hn a)
  have hl (a : A) : ‖L a‖ ≤ ‖a‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  refine ⟨1, by norm_num, fun a => ?_⟩
  by_contra! hh
  rw [one_mul] at hh
  let r : ℝ := (‖a‖ + ‖T a‖) / 2
  have hr : 0 < r := by dsimp [r]; linarith [norm_nonneg a]
  let q : ℂ := (r⁻¹ : ℝ)
  have hq : ‖q‖ = r⁻¹ := by
    change ‖((r⁻¹ : ℝ) : ℂ)‖ = _
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hr.le]
  let s : A := q • a
  have hs1 : ‖s‖ < 1 := by
    dsimp [s]
    rw [norm_smul q a, hq, inv_mul_eq_div]
    exact (div_lt_one hr).2 (by dsimp [r]; linarith)
  have hs2 : 1 < ‖T s‖ := by
    dsimp [s]
    rw [T.map_smul q a, norm_smul q (T a), hq, inv_mul_eq_div]
    exact (one_lt_div hr).2 (by dsimp [r]; linarith)
  obtain ⟨u, hu⟩ : ∃ u : H, ‖u‖ < ‖π (T s) u‖ := by
    by_contra! hc
    have hb := ContinuousLinearMap.opNorm_le_bound (π (T s)) zero_le_one (fun x => by simpa using hc x)
    rw [NonUnitalStarAlgHom.norm_map π hπ] at hb
    linarith
  let w := π (T s) u
  let φ (b : A) : ℂ := ⟪w, π b u⟫_ℂ
  let D := ‖w‖ * ‖u‖
  have hw : 0 < ‖w‖ := lt_of_le_of_lt (norm_nonneg _) hu
  have hbig : D < ‖φ (T s)‖ := by
    change ‖w‖ * ‖u‖ < ‖⟪w, w⟫_ℂ‖
    rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm]
    exact mul_lt_mul_of_pos_left hu hw
  have hφ : φ (T s) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hbig
    exact (not_lt_of_ge (by dsimp [D]; positivity)) hbig
  let W (x : H) : H →L[ℂ] K :=
    ((v.comp (TensorProduct.mk ℂ H H x))).mkContinuous ‖x‖ (fun y => by
      change ‖V (x ⊗ₜ[ℂ] y)‖ ≤ _
      rw [V.norm_map, TensorProduct.norm_tmul])
  have hW (x : H) : ‖W x‖ ≤ ‖x‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  have hslice (a b c d : A) :
      ‖φ a • b + φ c • d‖ ≤ D * ‖F a b + F c d‖ := by
    let Q := σ (j (a ⊗ₜ[ℂ] b) + j (c ⊗ₜ[ℂ] d))
    have eqQ : (W w).adjoint ∘L Q ∘L W u = π (φ a • b + φ c • d) := by
      ext y
      apply ext_inner_left ℂ
      intro z
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      change ⟪v (w ⊗ₜ[ℂ] z), Q (v (u ⊗ₜ[ℂ] y))⟫_ℂ = _
      dsimp [Q]
      simp only [map_add, ContinuousLinearMap.add_apply, hac, inner_add_right, hip,
        map_smul, smul_apply, inner_smul_right, φ]
    rw [← NonUnitalStarAlgHom.norm_map π hπ, ← eqQ]
    have hq : ‖Q‖ = ‖F a b + F c d‖ := by
      dsimp [Q]
      rw [NonUnitalStarAlgHom.norm_map σ hσ, ← NonUnitalStarAlgHom.norm_map e he.1, map_add, hf, hf]
    calc
      _ ≤ ‖(W w).adjoint‖ * (‖Q‖ * ‖W u‖) := by
        grw [ContinuousLinearMap.opNorm_comp_le, ContinuousLinearMap.opNorm_comp_le]
      _ ≤ _ := by
        rw [LinearIsometryEquiv.norm_map, hq]
        dsimp [D]
        calc
          _ ≤ ‖w‖ * (‖F a b + F c d‖ * ‖u‖) := by gcongr <;> apply hW
          _ = _ := by ring
  by_cases hk : ∃ d : A, φ (T d) = 0 ∧ T d ≠ 0
  · obtain ⟨d, hd, hd'⟩ := hk
    obtain ⟨x, hx⟩ := solveRec (L s) (lt_of_le_of_lt (hl s) hs1) (F d s)
    have hx' := congrArg T hx
    change T (x - F s x) = T (F d s) at hx'
    rw [map_sub, ht', ht'] at hx'
    have heq : F (T s) (T x) + F (T d) (T s) = T x := by rw [add_comm]; exact (sub_eq_iff_eq_add.mp hx').symm
    have h := hslice (T s) (T x) (T d) (T s)
    rw [heq, hd, zero_smul, add_zero, norm_smul] at h
    have hzero : T x = 0 := by
      by_contra hz
      exact (not_le_of_gt (mul_lt_mul_of_pos_right hbig (norm_pos_iff.mpr hz))) h
    have hfzero : F (T d) (T s) = 0 := by simpa [hzero] using heq
    have hact := hac (T d) (T s)
    have hdop : π (T d) ≠ 0 := fun h => hd' (hπ (by simpa using h))
    obtain ⟨p, hp⟩ : ∃ p : H, π (T d) p ≠ 0 := by
      by_contra! h
      exact hdop (by ext p; simp [h])
    have hzz := hact p u
    have hjzero : j (T d ⊗ₜ[ℂ] T s) = 0 := he.1 (by simpa [hf] using hfzero)
    rw [hjzero, map_zero, ContinuousLinearMap.zero_apply] at hzz
    have hnz := congrArg norm hzz
    change ‖(0 : K)‖ = ‖V (π (T d) p ⊗ₜ[ℂ] w)‖ at hnz
    rw [norm_zero, V.norm_map, TensorProduct.norm_tmul] at hnz
    exact (ne_of_gt (mul_pos (norm_pos_iff.mpr hp) hw)) hnz.symm
  · push_neg at hk
    have hrange (b : A) : T b = (φ (T b) / φ (T s)) • T s := by
      let t := φ (T b) / φ (T s)
      have hzero : φ (T (b - t • s)) = 0 := by
        simp only [map_sub, map_smul, φ, ContinuousLinearMap.sub_apply, smul_apply,
          inner_sub_right, inner_smul_right]
        change φ (T b) - t * φ (T s) = 0
        dsimp only [t]
        field_simp [hφ] <;> ring
      have hh := hk _ hzero
      simpa [map_sub, map_smul, t, sub_eq_zero] using hh
    let k := φ (T (F s s)) / φ (T s)
    have hks : F (T s) (T s) = k • T s := by rw [← ht']; exact hrange _
    have hk1 : 1 < ‖k‖ := by
      have h := hslice (T s) (T s) 0 0
      simp only [map_zero, smul_zero, add_zero, norm_smul, hks] at h
      have hpos : 0 < ‖T s‖ := by linarith
      by_contra! hle
      have hle' : D * (‖k‖ * ‖T s‖) ≤ D * ‖T s‖ := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hle (norm_nonneg (T s))
      exact (not_le_of_gt (mul_lt_mul_of_pos_right hbig hpos)) (h.trans hle')
    have hk0 : k ≠ 0 := by intro h; norm_num [h] at hk1
    have hsmall : ‖k⁻¹ • L s‖ < 1 := by
      rw [norm_smul, norm_inv]
      exact (mul_lt_mul_of_pos_left (lt_of_le_of_lt (hl s) (hs1.trans hk1)) (inv_pos.mpr (by linarith))).trans_eq (inv_mul_cancel₀ (by positivity))
    obtain ⟨x, hx⟩ := solveRec (k⁻¹ • L s) hsmall s
    have htx := congrArg T hx
    change T (x - k⁻¹ • F s x) = T s at htx
    let t := φ (T x) / φ (T s)
    have hrep : T x = t • T s := hrange x
    rw [map_sub, T.map_smul, ht', hrep, (F (T s)).map_smul, hks,
      smul_smul t k, smul_smul k⁻¹ (t * k)] at htx
    have hh' : k⁻¹ * (t * k) = t := by field_simp
    rw [hh', sub_self] at htx
    rw [← htx, norm_zero] at hs2
    norm_num at hs2
