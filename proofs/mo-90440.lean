import OMAStatements.S_mo_90440
import Mathlib.Analysis.InnerProductSpace.NormPow

namespace OMA.Mo90440

private lemma hasDerivAt_abs_rpow' {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ => |s| ^ p) (p * |t| ^ (p - 2) * t) t := by
  have h := (hasFDerivAt_norm_rpow (E := ℝ) t hp).hasDerivAt
  simpa [Real.norm_eq_abs, smul_eq_mul, mul_assoc] using h

private lemma hasDerivAt_abs_rpow_mul {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ => |s| ^ (p - 2) * s) ((p - 1) * |t| ^ (p - 2)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h_ev : (fun s : ℝ => |s| ^ (p - 2) * s) =ᶠ[nhds t] (fun s => - ((-s) ^ (p - 1))) := by
      filter_upwards [eventually_lt_nhds ht] with s hs
      have hs0 : 0 < -s := neg_pos.mpr hs
      rw [abs_of_neg hs]
      have hadd : (-s) ^ (p - 1) = (-s) ^ (p - 2) * (-s) := by
        rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hs0, Real.rpow_one]
      linarith
    have h1 := ((hasDerivAt_id t).neg).rpow_const (p := p - 1) (Or.inl (neg_pos.mpr ht).ne')
    have hd : HasDerivAt (fun s : ℝ => - ((-s) ^ (p - 1))) ((p - 1) * |t| ^ (p - 2)) t := by
      refine h1.neg.congr_deriv ?_
      dsimp only [Pi.neg_apply, id_eq]
      rw [abs_of_neg ht, show p - 1 - 1 = p - 2 by ring]
      ring
    exact hd.congr_of_eventuallyEq h_ev
  · rw [abs_zero, Real.zero_rpow (by linarith), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, abs_zero, Real.zero_rpow (by linarith : p - 2 ≠ 0),
      zero_mul, sub_zero, smul_eq_mul]
    have hc : Filter.Tendsto (fun s : ℝ => |s| ^ (p - 2)) (nhdsWithin 0 {0}ᶜ) (nhds (|0| ^ (p - 2))) :=
      (continuous_abs.rpow_const fun _ => Or.inr (by linarith)).continuousWithinAt
    rw [abs_zero, Real.zero_rpow (by linarith)] at hc
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    field_simp [hs']
  · have h_ev : (fun s : ℝ => |s| ^ (p - 2) * s) =ᶠ[nhds t] (fun s => s ^ (p - 1)) := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      rw [abs_of_pos hs, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hs, Real.rpow_one]
    have h1 := (hasDerivAt_id t).rpow_const (p := p - 1) (Or.inl ht.ne')
    have hd : HasDerivAt (fun s : ℝ => s ^ (p - 1)) ((p - 1) * |t| ^ (p - 2)) t := by
      refine h1.congr_deriv ?_
      dsimp only [id_eq]
      rw [abs_of_pos ht, show p - 1 - 1 = p - 2 by ring]
      ring
    exact hd.congr_of_eventuallyEq h_ev

private lemma contDiff_two_abs_rpow {p : ℝ} (hp : 2 ≤ p) :
    ContDiff ℝ 2 (fun t : ℝ => |t| ^ p) := by
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · have h_eq : (fun t : ℝ => |t| ^ (2 : ℝ)) = fun t : ℝ => t ^ 2 := by
      ext t
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [h_eq]
    exact contDiff_id.pow 2
  · have hp1 : 1 < p := by linarith
    have h_deriv_eq : deriv (fun t : ℝ => |t| ^ p) = fun t : ℝ => p * (|t| ^ (p - 2) * t) := by
      ext t
      rw [(hasDerivAt_abs_rpow' hp1 t).deriv, mul_assoc]
    have h_cont1 : ContDiff ℝ 1 (fun t : ℝ => p * (|t| ^ (p - 2) * t)) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
      refine ⟨fun t => ((hasDerivAt_abs_rpow_mul hp_lt t).const_mul p).differentiableAt,
        by simp, ?_⟩
      rw [contDiff_zero]
      have h_deriv2 : deriv (fun t : ℝ => p * (|t| ^ (p - 2) * t)) =
          fun t : ℝ => p * ((p - 1) * |t| ^ (p - 2)) := by
        ext t
        exact ((hasDerivAt_abs_rpow_mul hp_lt t).const_mul p).deriv
      rw [h_deriv2]
      exact continuous_const.mul (continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr (by linarith)))
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_abs_rpow' hp1 t).differentiableAt, by simp, ?_⟩
    rwa [h_deriv_eq]

private lemma part1 :
    ∀ p : ℝ, 2 ≤ p →
      ContDiff ℝ 2 (fun t : ℝ => |t| ^ p) ∧
      ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin n)),
        (∑ i : Fin n, |x i| ^ p) = 1 →
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ∑ i : Fin n, |y i| ^ p)
          (∑ i : Fin n, (p * |x i| ^ (p - 2) * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x ∧
        (∑ i : Fin n, (p * |x i| ^ (p - 2) * x i) * x i) = p := by
  intro p hp
  refine ⟨contDiff_two_abs_rpow hp, ?_⟩
  intro n x hx
  have hp1 : 1 < p := by linarith
  refine ⟨?_, ?_⟩
  · refine HasFDerivAt.fun_sum fun i _ => ?_
    exact (hasDerivAt_abs_rpow' hp1 (x i)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  · have hterm : ∀ i : Fin n, (p * |x i| ^ (p - 2) * x i) * x i = p * |x i| ^ p := by
      intro i
      by_cases hxi : x i = 0
      · simp [hxi, Real.zero_rpow (by linarith : p ≠ 0)]
      · have hpos : 0 < |x i| := abs_pos.mpr hxi
        have hsq : x i * x i = |x i| ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, sq]
        calc
          (p * |x i| ^ (p - 2) * x i) * x i
              = p * (|x i| ^ (p - 2) * (x i * x i)) := by ring
          _ = p * (|x i| ^ (p - 2) * |x i| ^ (2 : ℝ)) := by rw [hsq]
          _ = p * |x i| ^ ((p - 2) + 2) := by rw [← Real.rpow_add hpos]
          _ = p * |x i| ^ p := by ring_nf
    simp_rw [hterm, ← Finset.mul_sum, hx, mul_one]

private lemma part2 :
    ∀ (n : ℕ) (b v : EuclideanSpace ℝ (Fin n)),
      ‖b‖ = 1 → inner ℝ b v = 0 →
      let expMap (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
        if ‖w‖ = 0 then b
        else Real.cos (‖w‖ * t) • b + (Real.sin (‖w‖ * t) / ‖w‖) • w
      (∀ t : ℝ, ‖expMap v t‖ = 1) ∧
      expMap v 0 = b ∧
      HasDerivAt (expMap v) v 0 ∧
      (∀ t : ℝ, HasDerivAt (fun s => deriv (expMap v) s) (-(‖v‖ ^ 2) • expMap v t) t) := by
  intro n b v hb hbv
  dsimp only
  by_cases hv0 : ‖v‖ = 0
  · have hv : v = 0 := norm_eq_zero.mp hv0
    simp only [↓reduceIte, hv, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, neg_zero, zero_smul]
    refine ⟨fun _ => hb, trivial, hasDerivAt_const 0 b, fun t => ?_⟩
    have hconst : (fun s : ℝ => deriv (fun _ : ℝ => b) s) = fun _ => 0 :=
      funext fun s => deriv_const s b
    rw [hconst]
    exact hasDerivAt_const t 0
  · simp only [hv0, ↓reduceIte]
    have hderiv_all : ∀ t : ℝ,
        HasDerivAt (fun s => Real.cos (‖v‖ * s) • b + (Real.sin (‖v‖ * s) / ‖v‖) • v)
          ((-‖v‖ * Real.sin (‖v‖ * t)) • b + Real.cos (‖v‖ * t) • v) t := by
      intro t
      have h_mul : HasDerivAt (fun s : ℝ => ‖v‖ * s) ‖v‖ t := by
        simpa using (hasDerivAt_id t).const_mul ‖v‖
      have h_cos : HasDerivAt (fun s : ℝ => Real.cos (‖v‖ * s)) (-‖v‖ * Real.sin (‖v‖ * t)) t :=
        ((Real.hasDerivAt_cos (‖v‖ * t)).comp t h_mul).congr_deriv (by ring)
      have h_sin : HasDerivAt (fun s : ℝ => Real.sin (‖v‖ * s) / ‖v‖) (Real.cos (‖v‖ * t)) t := by
        refine (((Real.hasDerivAt_sin (‖v‖ * t)).comp t h_mul).div_const ‖v‖).congr_deriv ?_
        field_simp [hv0]
      exact (h_cos.smul_const b).add (h_sin.smul_const v)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t
      have hsq : ‖Real.cos (‖v‖ * t) • b + (Real.sin (‖v‖ * t) / ‖v‖) • v‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, inner_smul_left, inner_smul_right, hbv, mul_zero, mul_zero,
          mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          hb, mul_one, mul_pow, sq_abs, sq_abs]
        have h1 : (Real.sin (‖v‖ * t) / ‖v‖) ^ 2 * ‖v‖ ^ 2 = Real.sin (‖v‖ * t) ^ 2 := by
          field_simp [hv0]
        rw [h1, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (Real.cos (‖v‖ * t) • b + (Real.sin (‖v‖ * t) / ‖v‖) • v)]
    · simp
    · simpa using hderiv_all 0
    · intro t
      have h_eq : (fun s => deriv (fun s => Real.cos (‖v‖ * s) • b + (Real.sin (‖v‖ * s) / ‖v‖) • v) s) =
          fun s => (-‖v‖ * Real.sin (‖v‖ * s)) • b + Real.cos (‖v‖ * s) • v :=
        funext fun s => (hderiv_all s).deriv
      rw [h_eq]
      have h_mul : HasDerivAt (fun s : ℝ => ‖v‖ * s) ‖v‖ t := by
        simpa using (hasDerivAt_id t).const_mul ‖v‖
      have h1 : HasDerivAt (fun s : ℝ => -‖v‖ * Real.sin (‖v‖ * s))
          (-(‖v‖ ^ 2) * Real.cos (‖v‖ * t)) t := by
        refine (((Real.hasDerivAt_sin (‖v‖ * t)).comp t h_mul).const_mul (-‖v‖)).congr_deriv ?_
        ring
      have h2 : HasDerivAt (fun s : ℝ => Real.cos (‖v‖ * s))
          (-(‖v‖ ^ 2) * (Real.sin (‖v‖ * t) / ‖v‖)) t := by
        refine ((Real.hasDerivAt_cos (‖v‖ * t)).comp t h_mul).congr_deriv ?_
        field_simp [hv0]
      have h3 := (h1.smul_const b).add (h2.smul_const v)
      have h_target : (-(‖v‖ ^ 2) * Real.cos (‖v‖ * t)) • b + (-(‖v‖ ^ 2) * (Real.sin (‖v‖ * t) / ‖v‖)) • v =
          -(‖v‖ ^ 2) • (Real.cos (‖v‖ * t) • b + (Real.sin (‖v‖ * t) / ‖v‖) • v) := by
        simp only [smul_add, smul_smul]
      rwa [h_target] at h3

private lemma part3 :
    ∀ (n : ℕ) (a b : EuclideanSpace ℝ (Fin n)),
      ‖a‖ = 1 → ‖b‖ = 1 → -1 < inner ℝ a b →
      ∃ v : EuclideanSpace ℝ (Fin n),
        inner ℝ b v = 0 ∧
        (if ‖-v‖ = 0 then b
         else Real.cos ‖-v‖ • b + (Real.sin ‖-v‖ / ‖-v‖) • (-v)) = a ∧
        let c : EuclideanSpace ℝ (Fin n) :=
          if ‖v‖ = 0 then b
          else Real.cos ‖v‖ • b + (Real.sin ‖v‖ / ‖v‖) • v
        c = (2 * inner ℝ a b) • b - a ∧ ‖c‖ = 1 ∧ inner ℝ c b = inner ℝ a b := by
  intro n a b ha hb hip_gt
  have hip_le : inner ℝ a b ≤ 1 := by
    calc inner ℝ a b ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
    _ = 1 := by rw [ha, hb, mul_one]
  rcases eq_or_lt_of_le hip_le with hip_eq | hip_lt
  · have hab : a = b := by
      have hsq : ‖a - b‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, ha, hb, hip_eq]
        ring
      have h0 : ‖a - b‖ = 0 := by nlinarith [norm_nonneg (a - b)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    refine ⟨0, inner_zero_right b, ?_, ?_⟩
    · simp [hab]
    · dsimp only
      simp only [norm_zero, ↓reduceIte]
      refine ⟨?_, hb, ?_⟩
      · rw [hip_eq, hab]
        module
      · rw [real_inner_self_eq_norm_sq, hb, hip_eq]
        norm_num
  · set θ := Real.arccos (inner ℝ a b)
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr hip_lt
    have hsin_pos : 0 < Real.sin θ := by
      rw [Real.sin_arccos]
      exact Real.sqrt_pos.mpr (by nlinarith)
    have hcos : Real.cos θ = inner ℝ a b := Real.cos_arccos (by linarith) (by linarith)
    let u : EuclideanSpace ℝ (Fin n) := a - inner ℝ a b • b
    have hbu : inner ℝ b u = 0 := by
      simp only [u, inner_sub_right, inner_smul_right, real_inner_comm b a,
        real_inner_self_eq_norm_sq, hb, one_pow, mul_one, sub_self]
    have hu_sq : ‖u‖ ^ 2 = Real.sin θ ^ 2 := by
      simp only [u, norm_sub_sq_real, ha, one_pow, inner_smul_right, hb, mul_one,
        norm_smul, Real.norm_eq_abs, sq_abs]
      rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith)]
      ring
    have hu_norm : ‖u‖ = Real.sin θ := by
      nlinarith [norm_nonneg u, hsin_pos]
    let v : EuclideanSpace ℝ (Fin n) := (-(θ / Real.sin θ)) • u
    have hv_norm : ‖v‖ = θ := by
      simp only [v, norm_smul, Real.norm_eq_abs, abs_neg, hu_norm]
      rw [abs_of_pos (div_pos hθ_pos hsin_pos)]
      field_simp [hsin_pos.ne']
    have hnv_norm : ‖-v‖ = θ := by rw [norm_neg, hv_norm]
    have hv_ne : ‖v‖ ≠ 0 := by rw [hv_norm]; exact hθ_pos.ne'
    have hnv_ne : ‖-v‖ ≠ 0 := by rw [hnv_norm]; exact hθ_pos.ne'
    refine ⟨v, ?_, ?_, ?_⟩
    · simp only [v, inner_smul_right, hbu, mul_zero]
    · rw [if_neg hnv_ne, hnv_norm, hcos]
      have h_neg_v : -v = (θ / Real.sin θ) • u := by simp [v, neg_smul]
      rw [h_neg_v, smul_smul]
      have h_coeff : Real.sin θ / θ * (θ / Real.sin θ) = 1 := by
        field_simp [hθ_pos.ne', hsin_pos.ne']
      rw [h_coeff, one_smul]
      simp [u]
    · dsimp only
      rw [if_neg hv_ne, hv_norm, hcos]
      have hc_eq : inner ℝ a b • b + (Real.sin θ / θ) • v = (2 * inner ℝ a b) • b - a := by
        simp only [v, smul_smul]
        have h_coeff : Real.sin θ / θ * -(θ / Real.sin θ) = -1 := by
          field_simp [hθ_pos.ne', hsin_pos.ne']
        rw [h_coeff, neg_one_smul]
        simp only [u]
        module
      refine ⟨hc_eq, ?_, ?_⟩
      · rw [hc_eq]
        have hsq : ‖(2 * inner ℝ a b) • b - a‖ ^ 2 = 1 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hb, mul_one, sq_abs,
            inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm b a, ha, one_pow]
          ring
        nlinarith [norm_nonneg ((2 * inner ℝ a b) • b - a)]
      · rw [hc_eq, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
          real_inner_self_eq_norm_sq, hb]
        ring

end OMA.Mo90440

theorem OMA.solution : type_of% @OMA.S_mo_90440.main :=
  ⟨OMA.Mo90440.part1, OMA.Mo90440.part2, OMA.Mo90440.part3⟩
