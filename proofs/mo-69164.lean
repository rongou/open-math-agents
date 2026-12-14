import OMAStatements.S_mo_69164

open OMA.S_mo_69164
open Set Filter Topology
open scoped RealInnerProductSpace

namespace OMA.P_mo_69164

lemma second_nonpos (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hm : ∀ t, f t ≤ f 0) : iteratedDeriv 2 f 0 ≤ 0 := by
  have hmax : IsLocalMax f 0 := Filter.Eventually.of_forall hm
  by_contra! h
  have h' : 0 < deriv (deriv f) 0 := by
    simpa only [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using h
  have hmin := isLocalMin_of_deriv_deriv_pos h' hmax.deriv_eq_zero hf.continuous.continuousAt
  have heq : f =ᶠ[𝓝 0] (fun _ => f 0) := by
    filter_upwards [hmax, hmin] with t ht ht'
    exact le_antisymm ht ht'
  have hz := heq.iteratedDeriv_eq 2
  simp [iteratedDeriv_const] at hz
  linarith

lemma second_square (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    iteratedDeriv 2 (fun t => f t ^ 2) 0 =
      2 * f 0 * iteratedDeriv 2 f 0 + 2 * (deriv f 0)^2 := by
  rw [show (fun t => f t ^ 2) = (fun t => f t * f t) by funext t; ring,
    iteratedDeriv_fun_mul hf.contDiffAt hf.contDiffAt]
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one]
  <;> ring

lemma second_quad (a b : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => a + b * t + t^2) 0 = 2 := by
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  rw [iteratedDeriv_const_add (by decide) a]
  rw [iteratedDeriv_const_mul_field b (fun t : ℝ => t)]
  norm_num [iteratedDeriv_fun_id, iteratedDeriv_fun_pow_zero]

lemma axis_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) (t : ℝ) :
    ‖v + t • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 =
      ‖v‖^2 + (2 * inner ℝ v (EuclideanSpace.single j (1 : ℝ))) * t + t^2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul]
  simp [Real.norm_eq_abs, EuclideanSpace.norm_single]
  <;> ring

end OMA.P_mo_69164

open OMA.P_mo_69164

theorem OMA.solution : type_of% @OMA.S_mo_69164.main := by
  classical
  intro n d g hg hb he i x
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ∑ k, g k y ^ 2
  have hF : ContDiff ℝ 2 F := by
    exact ContDiff.sum fun k _ => (hg k).pow 2
  have hFnon (y) : 0 ≤ F y := by
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hFbound (y) : F y ≤ (n : ℝ) := by
    calc
      F y ≤ ∑ k : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        have h := hb k y
        simpa only [one_pow] using (sq_le_sq₀ h.1 zero_le_one).2 h.2
      _ = n := by simp
  by_contra hne
  have hx : 0 < F x := by
    have hle : g i x ^ 2 ≤ F x := Finset.single_le_sum (fun k _ => sq_nonneg (g k x)) (Finset.mem_univ i)
    exact (sq_pos_of_ne_zero hne).trans_le hle
  let ε : ℝ := F x / ((d : ℝ) + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεd : ε * d < F x := by
    have hden : (d : ℝ) + 1 ≠ 0 := by positivity
    have hh : ε * ((d : ℝ) + 1) = F x := by dsimp [ε]; exact div_mul_cancel₀ _ hden
    linarith
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun y => F y - ε * ‖y - x‖^2
  have hG : Continuous G := by
    dsimp [G]
    exact hF.continuous.sub (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  have hGx : G x = F x := by simp [G]
  let R : ℝ := Real.sqrt (((n : ℝ) + 1) / ε)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R^2 = ((n : ℝ) + 1) / ε := Real.sq_sqrt (by positivity)
  have hxball : x ∈ Metric.closedBall x R := by simpa using hR
  obtain ⟨y, hyball, hymax⟩ := (isCompact_closedBall x R).exists_isMaxOn ⟨x, hxball⟩ hG.continuousOn
  have hxy : F x ≤ G y := by rw [← hGx]; exact (isMaxOn_iff.mp hymax) x hxball
  have hym : ∀ z, G z ≤ G y := by
    intro z
    by_cases hz : z ∈ Metric.closedBall x R
    · exact (isMaxOn_iff.mp hymax) z hz
    · have hdist : R < ‖z - x‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hh : R^2 ≤ ‖z - x‖^2 :=
        (sq_le_sq₀ hR (norm_nonneg _)).2 hdist.le
      rw [hRsq, div_le_iff₀ hε] at hh
      have hbz := hFbound z
      change F z - ε * ‖z-x‖^2 ≤ G y
      linarith
  have hyF : F x ≤ F y := by
    calc
      F x ≤ G y := hxy
      _ ≤ F y := sub_le_self _ (by positivity)
  have hj (j : Fin d) :
      (∑ k, 2 * g k y * iteratedDeriv 2
        (fun t : ℝ => g k (y + t • EuclideanSpace.single j (1 : ℝ))) 0) ≤ 2 * ε := by
    let p : ℝ → EuclideanSpace ℝ (Fin d) := fun t => y + t • EuclideanSpace.single j (1 : ℝ)
    let f : Fin n → ℝ → ℝ := fun k t => g k (p t)
    have hp : ContDiff ℝ 2 p := by dsimp [p]; fun_prop
    have hf (k) : ContDiff ℝ 2 (f k) := (hg k).comp hp
    let A : ℝ → ℝ := fun t => ∑ k, f k t ^ 2
    have hA : ContDiff ℝ 2 A := ContDiff.sum fun k _ => (hf k).pow 2
    let q : ℝ → ℝ := fun t =>
      ‖y-x‖^2 + (2 * inner ℝ (y-x) (EuclideanSpace.single j (1 : ℝ))) * t + t^2
    have hq : ContDiff ℝ 2 q := by dsimp [q]; fun_prop
    have heq (t) : G (p t) = A t - ε * q t := by
      change F (p t) - ε * ‖p t - x‖^2 = _
      have hh : p t - x = (y-x) + t • EuclideanSpace.single j (1 : ℝ) := by dsimp [p]; abel
      rw [hh, axis_norm]
    have hp0 : p 0 = y := by simp [p]
    have hder := second_nonpos (fun t => A t - ε * q t)
      (hA.sub (contDiff_const.mul hq)) (fun t => by rw [← heq, ← heq, hp0]; exact hym (p t))
    rw [iteratedDeriv_fun_sub hA.contDiffAt (contDiff_const.mul hq).contDiffAt,
      iteratedDeriv_const_mul_field] at hder
    have hq' : iteratedDeriv 2 q 0 = 2 := second_quad _ _
    rw [hq'] at hder
    change iteratedDeriv 2 (fun t => ∑ k, f k t ^ 2) 0 - ε * 2 ≤ 0 at hder
    rw [iteratedDeriv_fun_sum (fun k _ => ((hf k).pow 2).contDiffAt)] at hder
    simp_rw [second_square _ (hf _)] at hder
    have hh : (∑ k, 2 * f k 0 * iteratedDeriv 2 (f k) 0) ≤ 2 * ε := by
      calc
        _ ≤ ∑ k, (2 * f k 0 * iteratedDeriv 2 (f k) 0 + 2 * (deriv (f k) 0)^2) :=
          Finset.sum_le_sum fun k _ => le_add_of_nonneg_right (by positivity)
        _ ≤ _ := by linarith
    simpa only [f, hp0] using hh
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hj j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [Finset.sum_comm] at hsum
  simp_rw [← Finset.mul_sum] at hsum
  have hEq : (∑ k, 2 * g k y * lap (g k) y) = 2 * F y := by
    change (∑ k, 2 * g k y * lap (g k) y) = 2 * ∑ k, g k y ^ 2
    rw [← he y, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  change (∑ k, 2 * g k y * lap (g k) y) ≤ (d : ℝ) * (2 * ε) at hsum
  rw [hEq] at hsum
  nlinarith
