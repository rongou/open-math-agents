import OMAStatements.S_mo_54265
import Mathlib.Analysis.SpecialFunctions.Sqrt

open OMA.S_mo_54265
open Set Filter

namespace OMA.P_mo_54265

lemma const_on {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, HasDerivAt f 0 t) : f b = f a := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (f' := fun _ => (0 : ℝ)) (by rwa [uIcc_of_le hab]) (continuous_const.intervalIntegrable a b)
  exact sub_eq_zero.mp (by simpa using hi.symm)

lemma exp_neg_half (u : ℝ) : Real.exp (-(1 / 2 : ℝ) * u) = (Real.sqrt (Real.exp u))⁻¹ := by
  rw [show -(1 / 2 : ℝ) * u = -(u / 2) by ring, Real.exp_neg, Real.exp_half]

lemma norm_deriv {n : ℕ} (x : Fin n → ℝ) (hx : 0 < euclidNorm x) (i : Fin n) :
    HasDerivAt (fun s => euclidNorm (Function.update x i s)) (x i / euclidNorm x) (x i) := by
  classical
  have hn : ∑ j, x j ^ 2 ≠ 0 := by
    intro hz
    simp [euclidNorm, hz] at hx
  have hd : HasDerivAt (fun s : ℝ => (∑ j ∈ Finset.univ.erase i, x j ^ 2) + s ^ 2)
      (2 * x i) (x i) := by
    simpa using ((hasDerivAt_id (x i)).pow 2).const_add (∑ j ∈ Finset.univ.erase i, x j ^ 2)
  have he (s : ℝ) : (∑ j, Function.update x i s j ^ 2) =
      (∑ j ∈ Finset.univ.erase i, x j ^ 2) + s ^ 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hs := hd.sqrt (by simpa [← he] using hn)
  simp only [← he] at hs
  unfold euclidNorm
  apply hs.congr_deriv
  rw [Function.update_eq_self]
  change 2 * x i / (2 * euclidNorm x) = x i / euclidNorm x
  ring

end OMA.P_mo_54265

open OMA.P_mo_54265

theorem OMA.solution : type_of% @OMA.S_mo_54265.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H w hc
    have hi (t : ℝ) := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hZ (t : ℝ) : HasDerivAt (transportSol H w) (-(1 / 2 : ℝ) * H t * transportSol H w t) t := by
      unfold transportSol
      apply (((hi t).const_mul (-(1 / 2 : ℝ))).exp.const_mul w).congr_deriv
      ring
    refine ⟨by simp [transportSol], hZ, ?_, ?_⟩
    · intro T z z' hT hz hd hp t ht
      have he (s : ℝ) := ((hi s).const_mul (1 / 2 : ℝ)).exp
      have h := const_on ht.1 (f := fun s => z s * Real.exp ((1 / 2 : ℝ) * ∫ u in 0..s, H u))
        fun s hs => ((hd s ⟨hs.1, hs.2.trans ht.2⟩).mul (he s)).congr_deriv (by
          have hh := hp s ⟨hs.1, hs.2.trans ht.2⟩
          linear_combination (Real.exp ((1 / 2 : ℝ) * ∫ u in 0..s, H u) / 2) * hh)
      simp only [hz, intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one] at h
      rw [transportSol, neg_mul, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_ne_zero _)]
      exact h
    · intro t H' hd
      apply ((hd.const_mul (-(1 / 2 : ℝ))).mul (hZ t)).congr_deriv
      ring
  · intro H J w T hT hc hJ hj hd t ht
    have he : (∫ s in 0..t, H s) = Real.log (J t) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => Real.log (J s)) ?_ (hc.intervalIntegrable 0 t), hJ, Real.log_one, sub_zero]
      rw [uIcc_of_le ht.1]
      intro s hs
      have hmem : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      exact ((hd s hmem).log (hj s hmem).ne').congr_deriv (mul_div_cancel_right₀ _ (hj s hmem).ne')
    have h : transportSol H w t = w / Real.sqrt (J t) := by
      rw [transportSol, he, exp_neg_half, Real.exp_log (hj t ht), div_eq_mul_inv]
    refine ⟨h, ?_⟩
    rw [h, div_pow, Real.sq_sqrt (hj t ht).le]
    field_simp [(hj t ht).ne']
  · intro n hn R hR x hx w g hg hrad
    let r := euclidNorm x
    let k := n - 1
    let q := R / r
    have hr : 0 < r := hx
    have hq : 0 < q := div_pos hR hr
    have hk : 0 < k := by dsimp [k]; omega
    have hcast : (k : ℝ) = (n - 1 : ℝ) := by
      change ((n - 1 : ℕ) : ℝ) = _
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    have hsq : r ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hd i := norm_deriv x hx i
    have hne (i : Fin n) : euclidNorm (Function.update x i (x i)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact hr.ne'
    refine ⟨fun h => by simp [exteriorBallSol, h, hR.ne'], fun i => (hd i).sub_const R, ?_, ?_, ?_⟩
    · intro i
      simp only [Function.update_self]
      apply ((hasDerivAt_id (x i)).fun_div (hd i) (hne i)).congr_deriv
      rw [Function.update_eq_self]
      change (1 * r - x i * (x i / r)) / r ^ 2 = (r ^ 2 - x i ^ 2) / r ^ 3
      field_simp [hr.ne'] <;> ring
    · change (∑ i, (r ^ 2 - x i ^ 2) / r ^ 3) = _
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← hsq]
      simp [Finset.sum_const, nsmul_eq_mul]
      field_simp [hr.ne'] <;> ring
    · dsimp only
      constructor
      · intro i
        have hqp : 0 < q ^ k := pow_pos hq _
        have hdiv : HasDerivAt (fun s => R / euclidNorm (Function.update x i s))
            (-q * (x i / r ^ 2)) (x i) := by
          apply ((hasDerivAt_const (x i) R).fun_div (hd i) (hne i)).congr_deriv
          simp only [Function.update_eq_self, zero_mul, zero_sub]
          dsimp [q, r]
          ring
        have hs := ((hdiv.fun_pow k).sqrt (by simpa only [Function.update_eq_self] using hqp.ne')).congr_deriv
          (g' := -(k : ℝ) / 2 * Real.sqrt (q ^ k) * (x i / r ^ 2)) (by
            simp only [Function.update_eq_self]
            change ((k : ℝ) * q ^ (k - 1) * (-q * (x i / r ^ 2))) /
              (2 * Real.sqrt (q ^ k)) = _
            have hh : q ^ (k - 1) * q = q ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
            calc
              _ = (-(k : ℝ) * (q ^ (k - 1) * q) * (x i / r ^ 2)) /
                  (2 * Real.sqrt (q ^ k)) := by ring
              _ = _ := by
                rw [hh]
                nth_rw 1 [← Real.sq_sqrt hqp.le]
                field_simp [(Real.sqrt_pos.2 hqp).ne', hr.ne'] <;> ring)
        apply ((hg i).mul hs).congr_deriv
        simp only [Function.update_eq_self]
        change g i * Real.sqrt (q ^ k) + w x *
          (-(k : ℝ) / 2 * Real.sqrt (q ^ k) * (x i / r ^ 2)) =
          g i * Real.sqrt (q ^ k) - ((n - 1 : ℝ) / 2) * (w x * Real.sqrt (q ^ k)) * (x i / r ^ 2)
        rw [hcast]
        ring
      · let Z := exteriorBallSol R w x
        let S := Real.sqrt (q ^ k)
        change Z * ((n - 1 : ℝ) / r) + 2 * ∑ i, (x i / r) *
          (g i * S - ((n - 1 : ℝ) / 2) * Z * (x i / r ^ 2)) = 0
        have hh (i : Fin n) : (x i / r) * (g i * S - ((n - 1 : ℝ) / 2) * Z * (x i / r ^ 2)) =
            (x i * g i) * (S / r) - x i ^ 2 * (((n - 1 : ℝ) / 2) * Z / r ^ 3) := by ring
        simp only [hh, Finset.sum_sub_distrib, ← Finset.sum_mul, hrad, ← hsq]
        field_simp [hr.ne'] <;> ring
  · intro n hn R w hR
    let k := n - 1
    have hk : 0 < k := by dsimp [k]; omega
    have hcast : (k : ℝ) = (n - 1 : ℝ) := by
      change ((n - 1 : ℕ) : ℝ) = _
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    have hb (t : ℝ) (ht : t < R) : 0 < 1 - t / R := by
      rw [sub_pos, div_lt_one hR]
      exact ht
    have hf (t : ℝ) (ht : 0 ≤ t) (ht' : t < R) :
        transportSol (inwardSphereMeanCurv n R) w t = w / Real.sqrt ((1 - t / R) ^ k) := by
      have hd (s : ℝ) (hs : s < R) : HasDerivAt (fun y => (k : ℝ) * Real.log (1 - y / R))
          (inwardSphereMeanCurv n R s) s := by
        apply ((((hasDerivAt_id s).div_const R).const_sub 1).log (hb s hs).ne').const_mul _ |>.congr_deriv
        simp only [inwardSphereMeanCurv, id_eq, hcast]
        have hr : R - s ≠ 0 := sub_ne_zero.mpr hs.ne'
        field_simp [hR.ne', (hb s hs).ne', hr] <;> ring
      have hc : ContinuousOn (inwardSphereMeanCurv n R) (uIcc 0 t) := by
        rw [uIcc_of_le ht]
        refine (continuousOn_const.div (continuousOn_const.sub continuousOn_id) ?_).neg
        exact fun s hs => sub_ne_zero.mpr (hs.2.trans_lt ht').ne'
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hd s ((show s ∈ Icc 0 t from uIcc_of_le ht ▸ hs).2.trans_lt ht'))
        (hc.intervalIntegrable)
      simp only [zero_div, sub_zero, Real.log_one, mul_zero] at hi
      rw [transportSol, hi, exp_neg_half, Real.exp_nat_mul, Real.exp_log (hb t ht')]
      simp only [div_eq_mul_inv]
    refine ⟨hf, ?_⟩
    intro hw M
    let m := max M 0 + 1
    have hm : 0 < m := by dsimp [m]; linarith [le_max_right M 0]
    have hM : M < m := by dsimp [m]; linarith [le_max_left M 0]
    let a := |w| / m
    have ha : 0 < a := div_pos (abs_pos.mpr hw) hm
    refine ⟨R * a ^ 2, by positivity, ?_⟩
    intro t ht hnear ht'
    have hbase : 1 - t / R < a ^ 2 := by
      rw [← div_self hR.ne', ← sub_div, div_lt_iff₀ hR]
      linarith
    have hp := pow_le_of_le_one (hb t ht').le (by linarith [div_nonneg ht hR.le]) hk.ne'
    have hs : Real.sqrt ((1 - t / R) ^ k) < a := by
      rw [← Real.sqrt_sq ha.le]
      exact Real.sqrt_lt_sqrt (pow_nonneg (hb t ht').le _) (hp.trans_lt hbase)
    rw [hf t ht ht', abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine hM.trans ((lt_div_iff₀ (Real.sqrt_pos.2 (pow_pos (hb t ht') _))).2 ?_)
    calc
      m * Real.sqrt ((1 - t / R) ^ k) < m * a := mul_lt_mul_of_pos_left hs hm
      _ = |w| := by dsimp [a]; field_simp
  · intro L w₀ w₁ hL hne
    refine ⟨?_, ?_, ?_⟩
    · intro x _ hx
      apply (hasDerivAt_id x).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hx] with y hy
      exact min_eq_left (by linarith)
    · intro x hx _
      apply ((hasDerivAt_id x).const_sub (2 * L)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hx] with y hy
      exact min_eq_right (by linarith)
    · intro Z h₀ h₁ hd₀ hd₁
      have hl x (hx : 0 ≤ x) (hx' : x < L) : Z x = w₀ :=
        (const_on hx fun y hy => hd₀ y hy.1 (hy.2.trans_lt hx')).trans h₀
      have hr x (hx : L < x) (hx' : x ≤ 2 * L) : Z x = w₁ :=
        (const_on hx' fun y hy => hd₁ y (hx.trans_le hy.1) hy.2).symm.trans h₁
      refine ⟨hl, hr, fun hc => hne ?_⟩
      have he {a b w : ℝ} (hab : a < b) (hL' : L ∈ Icc a b)
          (h : ∀ y ∈ Ioo a b, Z y = w) : Z L = w := by
        have hcl : L ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
        simpa [isClosed_singleton.closure_eq] using
          hc.continuousWithinAt.mem_closure (t := {w}) hcl (fun y hy => h y hy)
      have h2 : L < 2 * L := by linarith
      exact (he hL ⟨hL.le, le_rfl⟩ fun y hy => hl y hy.1.le hy.2).symm.trans
        (he h2 ⟨le_rfl, h2.le⟩ fun y hy => hr y hy.1 hy.2.le)
