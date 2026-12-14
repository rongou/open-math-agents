import OMAStatements.S_arxiv_2412_16883

open MeasureTheory Filter
open scoped Topology

namespace OMA.S_arxiv_2412_16883

private lemma q0 {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ‖Real.exp (-(r ^ 2) / 2) - Real.exp (-(s ^ 2) / 2)‖ ≤ ‖r - s‖ := by
  have hderiv (x : ℝ) :
      HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / 2))
        (Real.exp (-(x ^ 2) / 2) * (-x)) x := by
    convert (((hasDerivAt_id x).pow 2).neg.div_const 2).exp using 1 <;> simp
    ring
  have hbound (x : ℝ) (hx : x ∈ Set.Ici (0 : ℝ)) :
      ‖Real.exp (-(x ^ 2) / 2) * (-x)‖ ≤ 1 := by
    have hx' : 0 ≤ x := hx
    rw [norm_mul, Real.norm_eq_abs, Real.abs_exp, norm_neg, Real.norm_of_nonneg hx',
      neg_div, Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _), one_mul]
    exact (show x ≤ x ^ 2 / 2 + 1 by nlinarith [sq_nonneg (x - 1)]).trans
      (Real.add_one_le_exp _)
  simpa only [one_mul] using
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hderiv x).hasDerivWithinAt) hbound hs hr

private lemma q1 {X : Type} {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (G H : X → EuclideanSpace ℝ (Fin d)) (w : X) :
    ‖likelihood y G w - likelihood y H w‖ ≤ ‖H w - G w‖ := by
  unfold likelihood
  refine (q0 (norm_nonneg _) (norm_nonneg _)).trans ?_
  rw [Real.norm_eq_abs]
  calc
    |‖y - G w‖ - ‖y - H w‖| ≤ ‖(y - G w) - (y - H w)‖ := abs_norm_sub_norm_le _ _
    _ = ‖H w - G w‖ := by rw [show (y - G w) - (y - H w) = H w - G w by abel]

private lemma q2 {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    {G : X → EuclideanSpace ℝ (Fin d)} (hG : Measurable G) :
    Integrable (likelihood y G) μ := by
  have hL : Measurable (likelihood y G) := by
    unfold likelihood
    fun_prop
  refine (integrable_const (1 : ℝ)).mono' hL.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [likelihood, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)

private lemma q3 {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    {G H : X → EuclideanSpace ℝ (Fin d)} (hG : Measurable G) (hH : Measurable H)
    {ε : ℝ} (hε : 0 ≤ ε) (herr : eLpNorm (H - G) 2 μ ≤ ENNReal.ofReal ε) :
    (∫ w, ‖likelihood y G w - likelihood y H w‖ ∂μ) ≤ ε := by
  have hi : Integrable (likelihood y G - likelihood y H) μ :=
    (q2 y hG).sub (q2 y hH)
  apply (ENNReal.ofReal_le_ofReal_iff hε).mp
  change ENNReal.ofReal (∫ w, ‖(likelihood y G - likelihood y H) w‖ ∂μ) ≤ ENNReal.ofReal ε
  rw [ofReal_integral_norm_eq_lintegral_enorm hi, ← eLpNorm_one_eq_lintegral_enorm]
  exact (eLpNorm_mono (q1 y G H)).trans
    ((eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (hH.sub hG).aestronglyMeasurable).trans herr)

private lemma q4 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Real.sqrt u - Real.sqrt v) ^ 2 ≤ |u - v| := by
  have hsum : 0 ≤ Real.sqrt u + Real.sqrt v := by positivity
  have hdiff : |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt u + Real.sqrt v :=
    abs_le.mpr ⟨by linarith [Real.sqrt_nonneg u], by linarith [Real.sqrt_nonneg v]⟩
  calc
    (Real.sqrt u - Real.sqrt v) ^ 2 = |Real.sqrt u - Real.sqrt v| * |Real.sqrt u - Real.sqrt v| := by
      rw [← abs_mul, ← sq, abs_of_nonneg (sq_nonneg _)]
    _ ≤ |Real.sqrt u - Real.sqrt v| * (Real.sqrt u + Real.sqrt v) :=
      mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    _ = |u - v| := by
      rw [← abs_of_nonneg hsum, ← abs_mul]
      congr 1
      calc
        (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) =
            Real.sqrt u ^ 2 - Real.sqrt v ^ 2 := by ring
        _ = u - v := by rw [Real.sq_sqrt hu, Real.sq_sqrt hv]

private lemma q5 {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hF : 0 < ∫ x, f x ∂μ) (hG : 0 < ∫ x, g x ∂μ) :
    (∫ x, (Real.sqrt (f x / (∫ w, f w ∂μ)) - Real.sqrt (g x / (∫ w, g w ∂μ))) ^ 2 ∂μ)
      ≤ 2 * (∫ x, ‖f x - g x‖ ∂μ) / (∫ x, f x ∂μ) := by
  let F := ∫ x, f x ∂μ
  let G := ∫ x, g x ∂μ
  let e := ∫ x, ‖f x - g x‖ ∂μ
  change 0 < F at hF
  change 0 < G at hG
  change (∫ x, (Real.sqrt (f x / F) - Real.sqrt (g x / G)) ^ 2 ∂μ) ≤ 2 * e / F
  have hEvidence : |G - F| ≤ e := by
    rw [abs_sub_comm, ← Real.norm_eq_abs]
    change ‖(∫ x, f x ∂μ) - (∫ x, g x ∂μ)‖ ≤ e
    rw [← integral_sub hf hg]
    exact norm_integral_le_integral_norm _
  have hError : Integrable (fun x => ‖f x - g x‖) μ := (hf.sub hg).norm
  have hCorrection : Integrable (fun x => |G - F| * (g x / G)) μ :=
    (hg.div_const G).const_mul _
  have hMajorant : Integrable (fun x => (‖f x - g x‖ + |G - F| * (g x / G)) / F) μ :=
    (hError.add hCorrection).div_const _
  have hPointwise (x : X) :
      (Real.sqrt (f x / F) - Real.sqrt (g x / G)) ^ 2 ≤
        (‖f x - g x‖ + |G - F| * (g x / G)) / F := by
    have hfg : 0 ≤ g x / G := div_nonneg (hg₀ x) hG.le
    refine (q4 (div_nonneg (hf₀ x) hF.le) hfg).trans ?_
    have hsplit : f x / F - g x / G = ((f x - g x) + (G - F) * (g x / G)) / F := by
      field_simp [hF.ne', hG.ne']
      ring
    rw [hsplit, abs_div, abs_of_pos hF]
    apply div_le_div_of_nonneg_right _ hF.le
    simpa only [abs_mul, abs_of_nonneg hfg, Real.norm_eq_abs] using
      abs_add_le (f x - g x) ((G - F) * (g x / G))
  have hSquare : Integrable (fun x => (Real.sqrt (f x / F) - Real.sqrt (g x / G)) ^ 2) μ := by
    refine hMajorant.mono' ?_ (ae_of_all _ fun x => ?_)
    · exact (((hf.div_const F).aemeasurable.sqrt.sub
        (hg.div_const G).aemeasurable.sqrt).pow_const (2 : ℕ)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hPointwise x
  have hNormalized : (∫ x, g x / G ∂μ) = 1 := by
    rw [integral_div]
    exact div_self hG.ne'
  calc
    _ ≤ ∫ x, (‖f x - g x‖ + |G - F| * (g x / G)) / F ∂μ :=
      integral_mono hSquare hMajorant hPointwise
    _ = (e + |G - F|) / F := by
      rw [integral_div, integral_add hError hCorrection, integral_const_mul, hNormalized, mul_one]
    _ ≤ 2 * e / F := by
      exact div_le_div_of_nonneg_right (by linarith) hF.le

end OMA.S_arxiv_2412_16883

open OMA.S_arxiv_2412_16883

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16883.main := by
  intro X _ μ _ d y G Gε hG hGε herr
  have hi := q2 (μ := μ) y hG
  have hiε (ε : ℝ) := q2 (μ := μ) y (hGε ε)
  have hZ : 0 < evidence μ y G := integral_exp_pos hi
  have hZε (ε : ℝ) : 0 < evidence μ y (Gε ε) := integral_exp_pos (hiε ε)
  have hbound (ε : ℝ) (hε : 0 < ε) :
      hellinger μ y G (Gε ε) ≤ Real.sqrt (ε / evidence μ y G) := by
    have hL := q3 y hG (hGε ε) hε.le (herr ε hε)
    have hS := q5 hi (hiε ε)
      (fun w => (Real.exp_pos _).le) (fun w => (Real.exp_pos _).le) hZ (hZε ε)
    unfold hellinger
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ (2 * (∫ w, ‖likelihood y G w - likelihood y (Gε ε) w‖ ∂μ) / evidence μ y G) / 2 :=
        div_le_div_of_nonneg_right hS (by norm_num)
      _ = (∫ w, ‖likelihood y G w - likelihood y (Gε ε) w‖ ∂μ) / evidence μ y G := by ring
      _ ≤ ε / evidence μ y G := div_le_div_of_nonneg_right hL hZ.le
  have hId : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hLimit : Tendsto (fun ε : ℝ => Real.sqrt (ε / evidence μ y G)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_div, Real.sqrt_zero] using (hId.div_const (evidence μ y G)).sqrt
  refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ hLimit
  exact (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).mono fun ε hε => hbound ε hε
