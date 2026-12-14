import OMAStatements.S_mo_448357
import Mathlib

namespace OMA.S_mo_448357

open MeasureTheory

private noncomputable def stepPos (p : ℝ × ℝ) (α : ℝ) : ℝ × ℝ :=
  let c := Real.cos α
  let s := Real.sin α
  let sgn : ℝ := if p.1 * c + p.2 * s ≤ 0 then 1 else -1
  (p.1 + sgn * c, p.2 + sgn * s)

private noncomputable def greedyPos : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ
  | 0, _ => (0, 0)
  | n + 1, θ => stepPos (greedyPos n (fun i => θ i.castSucc)) (θ (Fin.last n))

private lemma measurable_stepPos : Measurable (fun q : (ℝ × ℝ) × ℝ => stepPos q.1 q.2) := by
  unfold stepPos
  have h1 : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.1) := measurable_fst.comp measurable_fst
  have h2 : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.2) := measurable_snd.comp measurable_fst
  have hc : Measurable (fun q : (ℝ × ℝ) × ℝ => Real.cos q.2) :=
    Real.continuous_cos.measurable.comp measurable_snd
  have hs : Measurable (fun q : (ℝ × ℝ) × ℝ => Real.sin q.2) :=
    Real.continuous_sin.measurable.comp measurable_snd
  have hdot : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2) :=
    (h1.mul hc).add (h2.mul hs)
  have hsgn : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      if q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2 ≤ 0 then (1 : ℝ) else -1) :=
    Measurable.ite (measurableSet_le hdot measurable_const) measurable_const measurable_const
  exact (h1.add (hsgn.mul hc)).prodMk (h2.add (hsgn.mul hs))

private lemma measurable_greedyPos : ∀ n : ℕ, Measurable (greedyPos n)
  | 0 => measurable_const
  | n + 1 => by
    have hprev : Measurable (fun θ : Fin (n + 1) → ℝ => greedyPos n (fun i => θ i.castSucc)) :=
      (measurable_greedyPos n).comp (measurable_pi_lambda _ fun i => measurable_pi_apply i.castSucc)
    have hlast : Measurable (fun θ : Fin (n + 1) → ℝ => θ (Fin.last n)) :=
      measurable_pi_apply (Fin.last n)
    exact measurable_stepPos.comp (hprev.prodMk hlast)

private noncomputable def greedyStrategy : Strategy where
  choice n θ :=
    let p := greedyPos n (fun i => θ i.castSucc)
    decide (p.1 * Real.cos (θ (Fin.last n)) + p.2 * Real.sin (θ (Fin.last n)) ≤ 0)
  meas n := by
    have hp : Measurable (fun θ : Fin (n + 1) → ℝ => greedyPos n (fun i => θ i.castSucc)) :=
      (measurable_greedyPos n).comp (measurable_pi_lambda _ fun i => measurable_pi_apply i.castSucc)
    have hlast : Measurable (fun θ : Fin (n + 1) → ℝ => θ (Fin.last n)) :=
      measurable_pi_apply (Fin.last n)
    have hdot : Measurable (fun θ : Fin (n + 1) → ℝ =>
        (greedyPos n (fun i => θ i.castSucc)).1 * Real.cos (θ (Fin.last n)) +
        (greedyPos n (fun i => θ i.castSucc)).2 * Real.sin (θ (Fin.last n))) :=
      ((measurable_fst.comp hp).mul (Real.continuous_cos.measurable.comp hlast)).add
        ((measurable_snd.comp hp).mul (Real.continuous_sin.measurable.comp hlast))
    have heq : (fun θ : Fin (n + 1) → ℝ =>
        decide ((greedyPos n (fun i => θ i.castSucc)).1 * Real.cos (θ (Fin.last n)) +
          (greedyPos n (fun i => θ i.castSucc)).2 * Real.sin (θ (Fin.last n)) ≤ 0)) =
        (fun θ => if (greedyPos n (fun i => θ i.castSucc)).1 * Real.cos (θ (Fin.last n)) +
          (greedyPos n (fun i => θ i.castSucc)).2 * Real.sin (θ (Fin.last n)) ≤ 0
          then true else false) := by
      ext θ
      by_cases h : (greedyPos n (fun i => θ i.castSucc)).1 * Real.cos (θ (Fin.last n)) +
          (greedyPos n (fun i => θ i.castSucc)).2 * Real.sin (θ (Fin.last n)) ≤ 0 <;>
        simp [h]
    rw [heq]
    exact Measurable.ite (measurableSet_le hdot measurable_const) measurable_const measurable_const

private lemma pos_greedyStrategy (θ : ℕ → ℝ) :
    ∀ k : ℕ, pos greedyStrategy θ k = greedyPos k (fun i => θ i.val)
  | 0 => rfl
  | k + 1 => by
    rw [pos, pos_greedyStrategy θ k]
    simp only [greedyPos, greedyStrategy, stepPos, decide_eq_true_eq, Fin.val_last,
      Fin.val_castSucc]

private def normSq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

private lemma normSq_nonneg (p : ℝ × ℝ) : 0 ≤ normSq p := by
  unfold normSq; positivity

private lemma normSq_stepPos (p : ℝ × ℝ) (α : ℝ) :
    normSq (stepPos p α) = normSq p + 1 - 2 * |p.1 * Real.cos α + p.2 * Real.sin α| := by
  unfold stepPos normSq
  dsimp only
  have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  by_cases h : p.1 * Real.cos α + p.2 * Real.sin α ≤ 0
  · rw [if_pos h, abs_of_nonpos h]
    linear_combination hcs
  · rw [if_neg h, abs_of_pos (lt_of_not_ge h)]
    linear_combination hcs

private lemma unifAngle_univ : unifAngle Set.univ = 1 := by
  unfold unifAngle
  rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [one_div_mul_cancel hpi, ENNReal.ofReal_one]

private instance : IsProbabilityMeasure unifAngle := ⟨unifAngle_univ⟩

private lemma abs_cos_ge_linear {u c : ℝ} (habs : |u - c| ≤ Real.pi / 2)
    (hcos : |Real.cos u| = |Real.sin (u - c)|) :
    2 / Real.pi * |u - c| ≤ |Real.cos u| := by
  rw [hcos]
  have h0 : 0 ≤ |u - c| := abs_nonneg _
  have hsin_nn : 0 ≤ Real.sin |u - c| :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (le_trans habs (by linarith [Real.pi_pos]))
  have hsin_eq : |Real.sin (u - c)| = Real.sin |u - c| := by
    rcases le_total 0 (u - c) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by rwa [abs_of_nonneg h] at hsin_nn)]
    · rw [abs_of_nonpos h] at hsin_nn ⊢
      rw [← abs_neg, ← Real.sin_neg, abs_of_nonneg hsin_nn]
  rw [hsin_eq]
  exact Real.mul_le_sin h0 habs

private lemma unifAngle_abs_cos_sub_le (φ ε : ℝ) (hε : 0 ≤ ε) :
    unifAngle {α : ℝ | |Real.cos (α - φ)| ≤ ε} ≤ ENNReal.ofReal (2 * ε) := by
  let k : ℤ := Int.floor (φ / (2 * Real.pi))
  let ψ : ℝ := φ - (k : ℝ) * (2 * Real.pi)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hψ0 : 0 ≤ ψ := by
    dsimp only [ψ, k]
    have hfl := Int.floor_le (φ / (2 * Real.pi))
    have := (mul_le_mul_iff_left₀ h2pi).mpr hfl
    rw [div_mul_cancel₀ _ (ne_of_gt h2pi)] at this
    linarith
  have hψ1 : ψ < 2 * Real.pi := by
    dsimp only [ψ, k]
    have hfl := Int.lt_floor_add_one (φ / (2 * Real.pi))
    have := (mul_lt_mul_iff_left₀ h2pi).mpr hfl
    rw [div_mul_cancel₀ _ (ne_of_gt h2pi)] at this
    linarith
  have hcos_eq : ∀ α : ℝ, Real.cos (α - φ) = Real.cos (α - ψ) := by
    intro α
    have hdiff : α - ψ = (α - φ) + (k : ℝ) * (2 * Real.pi) := by dsimp only [ψ]; ring
    rw [hdiff, Real.cos_add_int_mul_two_pi]
  have hset : {α : ℝ | |Real.cos (α - φ)| ≤ ε} ∩ Set.Ico 0 (2 * Real.pi) ⊆
      Set.Icc (ψ - 3 * Real.pi / 2 - Real.pi / 2 * ε) (ψ - 3 * Real.pi / 2 + Real.pi / 2 * ε) ∪
      Set.Icc (ψ - Real.pi / 2 - Real.pi / 2 * ε) (ψ - Real.pi / 2 + Real.pi / 2 * ε) ∪
      Set.Icc (ψ + Real.pi / 2 - Real.pi / 2 * ε) (ψ + Real.pi / 2 + Real.pi / 2 * ε) ∪
      Set.Icc (ψ + 3 * Real.pi / 2 - Real.pi / 2 * ε) (ψ + 3 * Real.pi / 2 + Real.pi / 2 * ε) := by
    intro α ⟨hα, hα0, hα1⟩
    change |Real.cos (α - φ)| ≤ ε at hα
    rw [hcos_eq] at hα
    set u := α - ψ
    have hu_lo : -2 * Real.pi ≤ u := by linarith
    have hu_hi : u ≤ 2 * Real.pi := by linarith
    have hstep : ∀ c : ℝ, |u - c| ≤ Real.pi / 2 → |Real.cos u| = |Real.sin (u - c)| →
        α ∈ Set.Icc (ψ + c - Real.pi / 2 * ε) (ψ + c + Real.pi / 2 * ε) := by
      intro c habs hcs
      have hlin := abs_cos_ge_linear habs hcs
      have hle : 2 / Real.pi * |u - c| ≤ ε := le_trans hlin hα
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have habs_le : |u - c| ≤ Real.pi / 2 * ε := by
        have := mul_le_mul_of_nonneg_left hle (le_of_lt (half_pos hpi))
        have hcancel : Real.pi / 2 * (2 / Real.pi * |u - c|) = |u - c| := by
          field_simp
        linarith
      rw [abs_le] at habs_le
      constructor <;> linarith
    by_cases h1 : u ≤ -Real.pi
    · left; left; left
      have hcs : |Real.cos u| = |Real.sin (u - (-3 * Real.pi / 2))| := by
        have heq : u - (-3 * Real.pi / 2) = (u - Real.pi / 2) + 2 * Real.pi := by ring
        rw [heq, Real.sin_add_two_pi, Real.sin_sub_pi_div_two, abs_neg]
      rcases hstep (-3 * Real.pi / 2) (abs_le.mpr ⟨by linarith, by linarith⟩) hcs with ⟨ha, hb⟩
      exact ⟨by linarith, by linarith⟩
    · by_cases h2 : u ≤ 0
      · left; left; right
        have hcs : |Real.cos u| = |Real.sin (u - (-Real.pi / 2))| := by
          have heq : u - (-Real.pi / 2) = u + Real.pi / 2 := by ring
          rw [heq, Real.sin_add_pi_div_two]
        rcases hstep (-Real.pi / 2) (abs_le.mpr ⟨by linarith, by linarith⟩) hcs with ⟨ha, hb⟩
        exact ⟨by linarith, by linarith⟩
      · by_cases h3 : u ≤ Real.pi
        · left; right
          have hcs : |Real.cos u| = |Real.sin (u - Real.pi / 2)| := by
            rw [Real.sin_sub_pi_div_two, abs_neg]
          exact hstep (Real.pi / 2) (abs_le.mpr ⟨by linarith, by linarith⟩) hcs
        · right
          have hcs : |Real.cos u| = |Real.sin (u - 3 * Real.pi / 2)| := by
            have heq : u - 3 * Real.pi / 2 = (u + Real.pi / 2) - 2 * Real.pi := by ring
            rw [heq, Real.sin_sub_two_pi, Real.sin_add_pi_div_two]
          exact hstep (3 * Real.pi / 2) (abs_le.mpr ⟨by linarith, by linarith⟩) hcs
  have hIcc : ∀ a : ℝ, volume (Set.Icc (a - Real.pi / 2 * ε) (a + Real.pi / 2 * ε)) =
      ENNReal.ofReal (Real.pi * ε) := by
    intro a
    rw [Real.volume_Icc]
    congr 1
    ring
  unfold unifAngle
  rw [Measure.smul_apply, Measure.restrict_apply' measurableSet_Ico, smul_eq_mul]
  have hvol : volume ({α : ℝ | |Real.cos (α - φ)| ≤ ε} ∩ Set.Ico 0 (2 * Real.pi)) ≤
      ENNReal.ofReal (4 * Real.pi * ε) := by
    let I1 := Set.Icc (ψ - 3 * Real.pi / 2 - Real.pi / 2 * ε) (ψ - 3 * Real.pi / 2 + Real.pi / 2 * ε)
    let I2 := Set.Icc (ψ - Real.pi / 2 - Real.pi / 2 * ε) (ψ - Real.pi / 2 + Real.pi / 2 * ε)
    let I3 := Set.Icc (ψ + Real.pi / 2 - Real.pi / 2 * ε) (ψ + Real.pi / 2 + Real.pi / 2 * ε)
    let I4 := Set.Icc (ψ + 3 * Real.pi / 2 - Real.pi / 2 * ε) (ψ + 3 * Real.pi / 2 + Real.pi / 2 * ε)
    calc volume ({α : ℝ | |Real.cos (α - φ)| ≤ ε} ∩ Set.Ico 0 (2 * Real.pi))
        ≤ volume (((I1 ∪ I2) ∪ I3) ∪ I4) := measure_mono hset
      _ ≤ volume ((I1 ∪ I2) ∪ I3) + volume I4 := measure_union_le _ _
      _ ≤ (volume (I1 ∪ I2) + volume I3) + volume I4 :=
          add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ((volume I1 + volume I2) + volume I3) + volume I4 :=
          add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
      _ = ENNReal.ofReal (Real.pi * ε) + ENNReal.ofReal (Real.pi * ε) +
            ENNReal.ofReal (Real.pi * ε) + ENNReal.ofReal (Real.pi * ε) := by
          simp only [I1, I2, I3, I4, hIcc]
      _ = ENNReal.ofReal (4 * Real.pi * ε) := by
          have hnn : 0 ≤ Real.pi * ε := by positivity
          rw [← ENNReal.ofReal_add hnn hnn, ← ENNReal.ofReal_add (by linarith) hnn,
            ← ENNReal.ofReal_add (by linarith) hnn]
          congr 1; ring
  calc ENNReal.ofReal (1 / (2 * Real.pi)) *
        volume ({α : ℝ | |Real.cos (α - φ)| ≤ ε} ∩ Set.Ico 0 (2 * Real.pi))
      ≤ ENNReal.ofReal (1 / (2 * Real.pi)) * ENNReal.ofReal (4 * Real.pi * ε) := by gcongr
    _ = ENNReal.ofReal (1 / (2 * Real.pi) * (4 * Real.pi * ε)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (2 * ε) := by
        congr 1
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
        ring

private lemma unifAngle_dot_le (p : ℝ × ℝ) (hp : 0 < normSq p) (ε : ℝ) (hε : 0 ≤ ε) :
    unifAngle {α : ℝ | |p.1 * Real.cos α + p.2 * Real.sin α| ≤ Real.sqrt (normSq p) * ε} ≤
      ENNReal.ofReal (2 * ε) := by
  set R := Real.sqrt (normSq p)
  have hR : 0 < R := Real.sqrt_pos.mpr hp
  have hR2 : R ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (le_of_lt hp)
  have hx_le : |p.1 / R| ≤ 1 := by
    rw [abs_div, abs_of_pos hR, div_le_one hR]
    have h1 : |p.1| ^ 2 ≤ R ^ 2 := by rw [sq_abs, hR2]; nlinarith
    nlinarith [abs_nonneg p.1]
  have hx1 : -1 ≤ p.1 / R := (abs_le.mp hx_le).1
  have hx2 : p.1 / R ≤ 1 := (abs_le.mp hx_le).2
  let θ0 := Real.arccos (p.1 / R)
  let φ := if 0 ≤ p.2 then θ0 else -θ0
  have hcosφ : Real.cos φ = p.1 / R := by
    dsimp only [φ, θ0]
    split_ifs
    · exact Real.cos_arccos hx1 hx2
    · rw [Real.cos_neg, Real.cos_arccos hx1 hx2]
  have hsinφ : Real.sin φ = p.2 / R := by
    have hsin0 : Real.sin θ0 = Real.sqrt (1 - (p.1 / R) ^ 2) := Real.sin_arccos (p.1 / R)
    have hsub : 1 - (p.1 / R) ^ 2 = (p.2 / R) ^ 2 := by
      have hRne : R ≠ 0 := ne_of_gt hR
      field_simp
      linarith
    dsimp only [φ]
    split_ifs with hy
    · rw [hsin0, hsub, Real.sqrt_sq (div_nonneg hy (le_of_lt hR))]
    · rw [Real.sin_neg, hsin0, hsub, Real.sqrt_sq_eq_abs,
        abs_of_neg (div_neg_of_neg_of_pos (lt_of_not_ge hy) hR), neg_neg]
  have hdot : ∀ α : ℝ, p.1 * Real.cos α + p.2 * Real.sin α = R * Real.cos (α - φ) := by
    intro α
    rw [Real.cos_sub]
    have hp1 : p.1 = R * Real.cos φ := by rw [hcosφ]; field_simp [ne_of_gt hR]
    have hp2 : p.2 = R * Real.sin φ := by rw [hsinφ]; field_simp [ne_of_gt hR]
    rw [hp1, hp2]
    ring
  have hset : {α : ℝ | |p.1 * Real.cos α + p.2 * Real.sin α| ≤ R * ε} =
      {α : ℝ | |Real.cos (α - φ)| ≤ ε} := by
    ext α
    simp only [Set.mem_ofPred_eq, hdot, abs_mul, abs_of_pos hR]
    exact mul_le_mul_iff_right₀ hR
  rw [hset]
  exact unifAngle_abs_cos_sub_le φ ε hε

private noncomputable def Phi (x : ℝ) : ℝ :=
  Real.exp ((1 / 4 : ℝ) * x * Real.log (x + 10))

private lemma Phi_pos (x : ℝ) : 0 < Phi x := Real.exp_pos _

private lemma Phi_zero : Phi 0 = 1 := by simp [Phi]

private lemma Phi_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : Phi x ≤ Phi y := by
  unfold Phi
  apply Real.exp_le_exp.mpr
  have hlog1 : 0 ≤ Real.log (x + 10) := Real.log_nonneg (by linarith)
  have hlog2 : Real.log (x + 10) ≤ Real.log (y + 10) :=
    Real.log_le_log (by linarith) (by linarith)
  nlinarith

private lemma Phi_step_ineq {x : ℝ} (hx : 10000 ≤ x) :
    Phi (x + 1) * (2 / Real.sqrt x) + Phi (x - 1) ≤ Phi x := by
  have hx0 : 0 < x := by linarith
  have hterm1 : Phi (x + 1) * (2 / Real.sqrt x) ≤ (1 / 2) * Phi x := by
    have hsqrt : 2 / Real.sqrt x = 2 * Real.exp (-(1 / 2 : ℝ) * Real.log x) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]
      rw [div_eq_mul_inv, ← Real.exp_neg]
      congr 2
      ring
    rw [hsqrt]
    unfold Phi
    rw [mul_comm (2 : ℝ), ← mul_assoc]
    have hhalf : (1 / 2 : ℝ) * Real.exp ((1 / 4 : ℝ) * x * Real.log (x + 10)) =
        Real.exp ((1 / 4 : ℝ) * x * Real.log (x + 10) - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      ring
    have h2exp : Real.exp ((1 / 4 : ℝ) * (x + 1) * Real.log (x + 1 + 10)) *
          Real.exp (-(1 / 2 : ℝ) * Real.log x) * 2 =
        Real.exp ((1 / 4 : ℝ) * (x + 1) * Real.log (x + 11) -
          (1 / 2 : ℝ) * Real.log x + Real.log 2) := by
      calc Real.exp ((1 / 4 : ℝ) * (x + 1) * Real.log (x + 1 + 10)) *
              Real.exp (-(1 / 2 : ℝ) * Real.log x) * 2
          = Real.exp ((1 / 4 : ℝ) * (x + 1) * Real.log (x + 1 + 10)) *
              Real.exp (-(1 / 2 : ℝ) * Real.log x) * Real.exp (Real.log 2) := by
            rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        _ = Real.exp ((1 / 4 : ℝ) * (x + 1) * Real.log (x + 1 + 10) +
              -(1 / 2 : ℝ) * Real.log x + Real.log 2) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ = Real.exp ((1 / 4 : ℝ) * (x + 1) * Real.log (x + 11) -
              (1 / 2 : ℝ) * Real.log x + Real.log 2) := by
            congr 1; ring_nf
    rw [h2exp, hhalf]
    apply Real.exp_le_exp.mpr
    have hlog_diff : (x + 1) * Real.log (x + 11) - x * Real.log (x + 10) ≤
        Real.log (x + 11) + 1 := by
      have hdiv : Real.log (x + 11) - Real.log (x + 10) = Real.log ((x + 11) / (x + 10)) := by
        rw [Real.log_div (by linarith) (by linarith)]
      have hle1 : Real.log ((x + 11) / (x + 10)) ≤ (x + 11) / (x + 10) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hle2 : x * ((x + 11) / (x + 10) - 1) ≤ 1 := by
        have h10 : (0 : ℝ) < x + 10 := by linarith
        have heq : (x + 11) / (x + 10) - 1 = 1 / (x + 10) := by field_simp; ring
        rw [heq, mul_one_div, div_le_one h10]
        linarith
      have hmul : x * (Real.log (x + 11) - Real.log (x + 10)) ≤ 1 := by
        rw [hdiv]
        exact le_trans (mul_le_mul_of_nonneg_left hle1 (le_of_lt hx0)) hle2
      linarith
    have hlog_x11 : Real.log (x + 11) ≤ Real.log (2 * x) :=
      Real.log_le_log (by linarith) (by linarith)
    have h1_le_log3 : (1 : ℝ) ≤ Real.log 3 := by
      have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) he3
    have hlog_2x3 : Real.log (2 * x) + Real.log 3 = Real.log (6 * x) := by
      rw [← Real.log_mul (by linarith) (by norm_num)]
      congr 1; ring
    have hlog_6 : Real.log (6 * x) - 2 * Real.log x + 8 * Real.log 2 ≤ 0 := by
      have h2x : 2 * Real.log x = Real.log (x ^ 2) := by
        rw [Real.log_pow]; norm_num
      have h82 : 8 * Real.log 2 = Real.log (256 : ℝ) := by
        have : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
        rw [this, Real.log_pow]; norm_num
      rw [h2x, h82]
      have hmul : Real.log (6 * x) + Real.log 256 = Real.log (1536 * x) := by
        rw [← Real.log_mul (by linarith) (by norm_num)]
        congr 1; ring
      have hle : Real.log (1536 * x) ≤ Real.log (x ^ 2) :=
        Real.log_le_log (by linarith) (by nlinarith)
      linarith
    linarith
  have hterm2 : Phi (x - 1) ≤ (1 / 2) * Phi x := by
    unfold Phi
    have hhalf : (1 / 2 : ℝ) * Real.exp ((1 / 4 : ℝ) * x * Real.log (x + 10)) =
        Real.exp ((1 / 4 : ℝ) * x * Real.log (x + 10) - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [hhalf]
    apply Real.exp_le_exp.mpr
    have hlog_le : Real.log (x - 1 + 10) ≤ Real.log (x + 10) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog_16 : 4 * Real.log 2 ≤ Real.log (x + 10) := by
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      have : 4 * Real.log 2 = Real.log 16 := by rw [h16, Real.log_pow]; norm_num
      rw [this]
      exact Real.log_le_log (by norm_num) (by linarith)
    nlinarith
  linarith

private lemma lintegral_stepPos_Phi (p : ℝ × ℝ) :
    ∫⁻ α : ℝ, ENNReal.ofReal (Phi (normSq (stepPos p α))) ∂unifAngle ≤
      ENNReal.ofReal (Phi (normSq p)) + ENNReal.ofReal (Phi 10001) := by
  set x := normSq p
  by_cases hx : x < 10000
  · have hpt : ∀ α : ℝ, ENNReal.ofReal (Phi (normSq (stepPos p α))) ≤
        ENNReal.ofReal (Phi 10001) := by
      intro α
      apply ENNReal.ofReal_le_ofReal
      apply Phi_mono (normSq_nonneg _)
      rw [normSq_stepPos]
      have habs : 0 ≤ |p.1 * Real.cos α + p.2 * Real.sin α| := abs_nonneg _
      linarith
    calc ∫⁻ α, ENNReal.ofReal (Phi (normSq (stepPos p α))) ∂unifAngle
        ≤ ∫⁻ _α, ENNReal.ofReal (Phi 10001) ∂unifAngle := lintegral_mono hpt
      _ = ENNReal.ofReal (Phi 10001) := by simp
      _ ≤ ENNReal.ofReal (Phi x) + ENNReal.ofReal (Phi 10001) := le_add_self
  · push Not at hx
    have hxpos : 0 < x := by linarith
    set R := Real.sqrt x
    have hR : 0 < R := Real.sqrt_pos.mpr hxpos
    set E : Set ℝ := {α : ℝ | |p.1 * Real.cos α + p.2 * Real.sin α| ≤ R * (1 / R)}
    have hEmeas : MeasurableSet E := by
      have hdot : Measurable (fun α : ℝ => |p.1 * Real.cos α + p.2 * Real.sin α|) :=
        (((measurable_const.mul Real.continuous_cos.measurable).add
          (measurable_const.mul Real.continuous_sin.measurable)).abs)
      exact measurableSet_le hdot measurable_const
    have hpt : ∀ α : ℝ, ENNReal.ofReal (Phi (normSq (stepPos p α))) ≤
        E.indicator (fun _ => ENNReal.ofReal (Phi (x + 1))) α +
          ENNReal.ofReal (Phi (x - 1)) := by
      intro α
      by_cases hα : α ∈ E
      · rw [Set.indicator_of_mem hα]
        have hle : Phi (normSq (stepPos p α)) ≤ Phi (x + 1) := by
          apply Phi_mono (normSq_nonneg _)
          rw [normSq_stepPos]
          linarith [abs_nonneg (p.1 * Real.cos α + p.2 * Real.sin α)]
        exact le_trans (ENNReal.ofReal_le_ofReal hle) le_self_add
      · rw [Set.indicator_of_notMem hα, zero_add]
        have hgt : 1 < |p.1 * Real.cos α + p.2 * Real.sin α| := by
          have hnot : ¬ (|p.1 * Real.cos α + p.2 * Real.sin α| ≤ R * (1 / R)) := hα
          rw [mul_one_div_cancel (ne_of_gt hR)] at hnot
          exact lt_of_not_ge hnot
        have hle : Phi (normSq (stepPos p α)) ≤ Phi (x - 1) := by
          apply Phi_mono (normSq_nonneg _)
          rw [normSq_stepPos]
          linarith
        exact ENNReal.ofReal_le_ofReal hle
    have hEbd : unifAngle E ≤ ENNReal.ofReal (2 * (1 / R)) :=
      unifAngle_dot_le p hxpos (1 / R) (by positivity)
    calc ∫⁻ α, ENNReal.ofReal (Phi (normSq (stepPos p α))) ∂unifAngle
        ≤ ∫⁻ α, (E.indicator (fun _ => ENNReal.ofReal (Phi (x + 1))) α +
            ENNReal.ofReal (Phi (x - 1))) ∂unifAngle := lintegral_mono hpt
      _ = (∫⁻ α, E.indicator (fun _ => ENNReal.ofReal (Phi (x + 1))) α ∂unifAngle) +
            ∫⁻ _α, ENNReal.ofReal (Phi (x - 1)) ∂unifAngle :=
          lintegral_add_right _ measurable_const
      _ = ENNReal.ofReal (Phi (x + 1)) * unifAngle E + ENNReal.ofReal (Phi (x - 1)) := by
          rw [lintegral_indicator_const hEmeas, lintegral_const, unifAngle_univ, mul_one]
      _ ≤ ENNReal.ofReal (Phi (x + 1)) * ENNReal.ofReal (2 * (1 / R)) +
            ENNReal.ofReal (Phi (x - 1)) := by gcongr
      _ = ENNReal.ofReal (Phi (x + 1) * (2 / R) + Phi (x - 1)) := by
          have hnn : 0 ≤ Phi (x + 1) * (2 * (1 / R)) :=
            mul_nonneg (le_of_lt (Phi_pos _)) (by positivity)
          rw [← ENNReal.ofReal_mul (le_of_lt (Phi_pos _)),
            ← ENNReal.ofReal_add hnn (le_of_lt (Phi_pos _))]
          congr 1; ring
      _ ≤ ENNReal.ofReal (Phi x) := ENNReal.ofReal_le_ofReal (Phi_step_ineq hx)
      _ ≤ ENNReal.ofReal (Phi x) + ENNReal.ofReal (Phi 10001) := le_self_add

private noncomputable def mu (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => unifAngle)

private instance (n : ℕ) : IsProbabilityMeasure (mu n) := by
  unfold mu
  infer_instance

private lemma piFinSuccAbove_last_apply (n : ℕ) (θ : Fin (n + 1) → ℝ) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n) θ =
      (θ (Fin.last n), fun i : Fin n => θ i.castSucc) := by
  apply Prod.ext
  · rfl
  · ext i
    simp [MeasurableEquiv.piFinSuccAbove_apply]
    rfl

private lemma lintegral_greedyPos_Phi :
    ∀ n : ℕ, ∫⁻ θ : Fin n → ℝ, ENNReal.ofReal (Phi (normSq (greedyPos n θ))) ∂(mu n) ≤
      ENNReal.ofReal (1 + (n : ℝ) * Phi 10001)
  | 0 => by
    have h0 : ∀ θ : Fin 0 → ℝ, ENNReal.ofReal (Phi (normSq (greedyPos 0 θ))) = 1 := by
      intro θ
      simp [greedyPos, normSq, Phi_zero]
    simp_rw [h0]
    simp
  | n + 1 => by
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => unifAngle) (Fin.last n)
    have hmeas : Measurable (fun q : ℝ × (Fin n → ℝ) =>
        ENNReal.ofReal (Phi (normSq (stepPos (greedyPos n q.2) q.1)))) := by
      have hpos : Measurable (fun q : ℝ × (Fin n → ℝ) => stepPos (greedyPos n q.2) q.1) :=
        measurable_stepPos.comp (((measurable_greedyPos n).comp measurable_snd).prodMk measurable_fst)
      have hns : Measurable (fun q : ℝ × (Fin n → ℝ) => normSq (stepPos (greedyPos n q.2) q.1)) :=
        ((measurable_fst.comp hpos).pow_const 2).add ((measurable_snd.comp hpos).pow_const 2)
      have hphi : Measurable (fun q : ℝ × (Fin n → ℝ) =>
          Phi (normSq (stepPos (greedyPos n q.2) q.1))) :=
        Real.continuous_exp.measurable.comp
          ((measurable_const.mul hns).mul
            (Real.measurable_log.comp (hns.add measurable_const)))
      exact ENNReal.measurable_ofReal.comp hphi
    have hcomp : ∫⁻ θ : Fin (n + 1) → ℝ,
          ENNReal.ofReal (Phi (normSq (greedyPos (n + 1) θ))) ∂(mu (n + 1)) =
        ∫⁻ q : ℝ × (Fin n → ℝ),
          ENNReal.ofReal (Phi (normSq (stepPos (greedyPos n q.2) q.1))) ∂(unifAngle.prod (mu n)) := by
      have heq : (fun θ : Fin (n + 1) → ℝ =>
            ENNReal.ofReal (Phi (normSq (greedyPos (n + 1) θ)))) =
          fun θ =>
            (fun q : ℝ × (Fin n → ℝ) =>
              ENNReal.ofReal (Phi (normSq (stepPos (greedyPos n q.2) q.1))))
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n) θ) := by
        ext θ
        rw [piFinSuccAbove_last_apply]
        rfl
      rw [heq]
      unfold mu
      exact hmp.lintegral_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).measurableEmbedding
        (fun q : ℝ × (Fin n → ℝ) =>
          ENNReal.ofReal (Phi (normSq (stepPos (greedyPos n q.2) q.1))))
    rw [hcomp, lintegral_prod_symm _ hmeas.aemeasurable]
    have hnn : 0 ≤ 1 + (n : ℝ) * Phi 10001 :=
      add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Phi_pos _)))
    calc ∫⁻ θ' : Fin n → ℝ,
          (∫⁻ α : ℝ, ENNReal.ofReal (Phi (normSq (stepPos (greedyPos n θ') α))) ∂unifAngle)
          ∂(mu n)
        ≤ ∫⁻ θ' : Fin n → ℝ,
          (ENNReal.ofReal (Phi (normSq (greedyPos n θ'))) + ENNReal.ofReal (Phi 10001)) ∂(mu n) :=
          lintegral_mono fun θ' => lintegral_stepPos_Phi (greedyPos n θ')
      _ = (∫⁻ θ' : Fin n → ℝ, ENNReal.ofReal (Phi (normSq (greedyPos n θ'))) ∂(mu n)) +
            ENNReal.ofReal (Phi 10001) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (1 + (n : ℝ) * Phi 10001) + ENNReal.ofReal (Phi 10001) :=
          add_le_add (lintegral_greedyPos_Phi n) le_rfl
      _ = ENNReal.ofReal (1 + ((n + 1 : ℕ) : ℝ) * Phi 10001) := by
          rw [← ENNReal.ofReal_add hnn (le_of_lt (Phi_pos _))]
          congr 1; push_cast; ring

private lemma mu_proj_eq {k t : ℕ} (hkt : k ≤ t) (S : Set (Fin k → ℝ)) (hS : MeasurableSet S) :
    mu t {θ : Fin t → ℝ | (fun i : Fin k => θ ⟨i.val, lt_of_lt_of_le i.isLt hkt⟩) ∈ S} =
      mu k S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkt
  induction m with
  | zero =>
    simp only [Nat.add_zero]
    have heq : {θ : Fin k → ℝ |
        (fun i : Fin k => θ ⟨i.val, lt_of_lt_of_le i.isLt le_rfl⟩) ∈ S} = S := by
      ext θ; simp
    rw [heq]
  | succ m ih =>
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + m + 1) => unifAngle) (Fin.last (k + m))
    let A : Set (Fin (k + m) → ℝ) :=
      {θ' | (fun i : Fin k => θ' ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right k m)⟩) ∈ S}
    have hAmeas : MeasurableSet A :=
      hS.preimage (measurable_pi_lambda _ fun i => measurable_pi_apply _)
    have hpre : {θ : Fin (k + (m + 1)) → ℝ |
        (fun i : Fin k => θ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right k (m + 1))⟩) ∈ S} =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + m + 1) => ℝ) (Fin.last (k + m))) ⁻¹'
          (Set.univ ×ˢ A) := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, A]
      rw [piFinSuccAbove_last_apply]
      rfl
    rw [hpre]
    have hstep : mu (k + (m + 1))
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + m + 1) => ℝ) (Fin.last (k + m))) ⁻¹'
          (Set.univ ×ˢ A)) = mu (k + m) A := by
      unfold mu
      exact (hmp.measure_preimage (MeasurableSet.univ.prod hAmeas).nullMeasurableSet).trans
        (by rw [Measure.prod_prod, unifAngle_univ, one_mul])
    rw [hstep]
    exact ih (Nat.le_add_right k m)

private lemma survive_prob_lower (r : ℝ) (t : ℕ)
    (hbd : ((t + 1 : ℝ) * (1 + (t : ℝ) * Phi 10001)) / Phi (r ^ 2) ≤ 1 / 2) :
    ENNReal.ofReal (1 / 2) ≤ mu t {θ | Survives greedyStrategy r t θ} := by
  let B : Fin (t + 1) → Set (Fin t → ℝ) := fun k =>
    {θ : Fin t → ℝ | r ^ 2 ≤ normSq (greedyPos k.val
      (fun i : Fin k.val => θ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp k.isLt)⟩))}
  have hbad_le : mu t ({θ | Survives greedyStrategy r t θ}ᶜ) ≤ ENNReal.ofReal (1 / 2) := by
    have hsub : {θ | Survives greedyStrategy r t θ}ᶜ ⊆ ⋃ k : Fin (t + 1), B k := by
      intro θ hθ
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Survives, not_forall, not_lt] at hθ
      rcases hθ with ⟨k, hkt, hkge⟩
      refine Set.mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_of_le hkt⟩, ?_⟩
      change r ^ 2 ≤ normSq (greedyPos k
        (fun i : Fin k => θ ⟨i.val, lt_of_lt_of_le i.isLt hkt⟩))
      have hpos_eq : pos greedyStrategy (fun j => if h : j < t then θ ⟨j, h⟩ else 0) k =
          greedyPos k (fun i : Fin k => θ ⟨i.val, lt_of_lt_of_le i.isLt hkt⟩) := by
        rw [pos_greedyStrategy]
        congr 1
        ext i
        have hi : i.val < t := lt_of_lt_of_le i.isLt hkt
        simp [hi]
      change r ^ 2 ≤ normSq (pos greedyStrategy (fun j => if h : j < t then θ ⟨j, h⟩ else 0) k)
        at hkge
      rwa [hpos_eq] at hkge
    have hterm : ∀ k : Fin (t + 1),
        mu t (B k) ≤ ENNReal.ofReal ((1 + (t : ℝ) * Phi 10001) / Phi (r ^ 2)) := by
      intro k
      have hkt : k.val ≤ t := Nat.lt_succ_iff.mp k.isLt
      let Sk : Set (Fin k.val → ℝ) := {θ' | r ^ 2 ≤ normSq (greedyPos k.val θ')}
      have hns_meas : Measurable (fun θ' : Fin k.val → ℝ => normSq (greedyPos k.val θ')) :=
        ((measurable_fst.comp (measurable_greedyPos k.val)).pow_const 2).add
          ((measurable_snd.comp (measurable_greedyPos k.val)).pow_const 2)
      have hSk_meas : MeasurableSet Sk := measurableSet_le measurable_const hns_meas
      have hBk : mu t (B k) = mu k.val Sk := mu_proj_eq hkt Sk hSk_meas
      rw [hBk]
      have hsub_phi : Sk ⊆ {θ' : Fin k.val → ℝ |
          ENNReal.ofReal (Phi (r ^ 2)) ≤ ENNReal.ofReal (Phi (normSq (greedyPos k.val θ')))} := by
        intro θ' hθ'
        exact ENNReal.ofReal_le_ofReal (Phi_mono (sq_nonneg r) hθ')
      have hphi_meas : Measurable (fun θ' : Fin k.val → ℝ =>
          ENNReal.ofReal (Phi (normSq (greedyPos k.val θ')))) :=
        ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp
            ((measurable_const.mul hns_meas).mul
              (Real.measurable_log.comp (hns_meas.add measurable_const))))
      have hmarkov : ENNReal.ofReal (Phi (r ^ 2)) * mu k.val Sk ≤
          ENNReal.ofReal (1 + (k.val : ℝ) * Phi 10001) := by
        calc ENNReal.ofReal (Phi (r ^ 2)) * mu k.val Sk
            ≤ ENNReal.ofReal (Phi (r ^ 2)) *
                mu k.val {θ' | ENNReal.ofReal (Phi (r ^ 2)) ≤
                  ENNReal.ofReal (Phi (normSq (greedyPos k.val θ')))} := by
              gcongr
          _ ≤ ∫⁻ θ', ENNReal.ofReal (Phi (normSq (greedyPos k.val θ'))) ∂(mu k.val) :=
              mul_meas_ge_le_lintegral₀ hphi_meas.aemeasurable _
          _ ≤ ENNReal.ofReal (1 + (k.val : ℝ) * Phi 10001) := lintegral_greedyPos_Phi k.val
      have hphi_pos : 0 < Phi (r ^ 2) := Phi_pos (r ^ 2)
      have hphi_ne0 : ENNReal.ofReal (Phi (r ^ 2)) ≠ 0 := by
        simp [ENNReal.ofReal_eq_zero, not_le.mpr hphi_pos]
      have hphi_netop : ENNReal.ofReal (Phi (r ^ 2)) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hdiv : mu k.val Sk ≤
          ENNReal.ofReal (1 + (k.val : ℝ) * Phi 10001) / ENNReal.ofReal (Phi (r ^ 2)) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hphi_ne0) (Or.inl hphi_netop)).mpr
          (by rwa [mul_comm])
      rw [← ENNReal.ofReal_div_of_pos hphi_pos] at hdiv
      refine le_trans hdiv (ENNReal.ofReal_le_ofReal ?_)
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hphi_pos)
      have hktR : (k.val : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hkt
      nlinarith [Phi_pos 10001]
    calc mu t ({θ | Survives greedyStrategy r t θ}ᶜ)
        ≤ mu t (⋃ k : Fin (t + 1), B k) := measure_mono hsub
      _ ≤ ∑ k : Fin (t + 1), mu t (B k) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _k : Fin (t + 1),
            ENNReal.ofReal ((1 + (t : ℝ) * Phi 10001) / Phi (r ^ 2)) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = ((t + 1 : ℕ) : ENNReal) * ENNReal.ofReal ((1 + (t : ℝ) * Phi 10001) / Phi (r ^ 2)) := by
          simp
      _ = ENNReal.ofReal (((t + 1 : ℝ) * (1 + (t : ℝ) * Phi 10001)) / Phi (r ^ 2)) := by
          rw [← ENNReal.ofReal_natCast (t + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; push_cast; ring
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hbd
  have hunion : (1 : ENNReal) ≤
      mu t {θ | Survives greedyStrategy r t θ} + mu t ({θ | Survives greedyStrategy r t θ}ᶜ) := by
    calc (1 : ENNReal) = mu t Set.univ := (measure_univ).symm
      _ = mu t ({θ | Survives greedyStrategy r t θ} ∪ {θ | Survives greedyStrategy r t θ}ᶜ) := by
          rw [Set.union_compl_self]
      _ ≤ mu t {θ | Survives greedyStrategy r t θ} + mu t ({θ | Survives greedyStrategy r t θ}ᶜ) :=
          measure_union_le _ _
  have h1 : (1 : ENNReal) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hle : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) ≤
      mu t {θ | Survives greedyStrategy r t θ} + ENNReal.ofReal (1 / 2) :=
    le_trans (h1 ▸ hunion) (add_le_add le_rfl hbad_le)
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hle

private lemma disproof_main : ¬ (type_of% @OMA.S_mo_448357.main) := by
  rintro ⟨c, C, R, hc, hC, hR, hmain⟩
  let K : ℝ := Phi 10001
  have hK : 1 ≤ K := by
    dsimp only [K]
    rw [← Phi_zero]
    exact Phi_mono le_rfl (by norm_num)
  let r : ℝ := max (max R 10) (Real.exp (12 * C + 2 * K + 10))
  have hrR : R < r + 1 := lt_of_le_of_lt (le_trans (le_max_left R 10) (le_max_left _ _)) (by linarith)
  set r0 := r + 1
  have hr0_ge10 : 10 ≤ r0 := by
    have : 10 ≤ r := le_trans (le_max_right R 10) (le_max_left _ _)
    linarith
  have hr0_ge_exp : Real.exp (12 * C + 2 * K + 10) ≤ r0 := by
    have : Real.exp (12 * C + 2 * K + 10) ≤ r := le_max_right _ _
    linarith
  obtain ⟨hlo, hhi⟩ := hmain r0 hrR
  by_cases htop : (⨆ σ : Strategy, expectedExit σ r0) = ⊤
  · have hopt0 : optTime r0 = 0 := by simp [optTime, htop]
    rw [hopt0, Real.log_zero] at hlo
    have hpos : 0 < c * r0 ^ 2 := by positivity
    linarith
  · set E : ℝ := Real.exp ((1 / 12 : ℝ) * r0 ^ 2 * Real.log (r0 ^ 2 + 10))
    have hE_pos : 0 < E := Real.exp_pos _
    have hlog_r0 : 12 * C + 2 * K + 10 ≤ Real.log r0 := by
      calc 12 * C + 2 * K + 10 = Real.log (Real.exp (12 * C + 2 * K + 10)) :=
            (Real.log_exp _).symm
        _ ≤ Real.log r0 := Real.log_le_log (Real.exp_pos _) hr0_ge_exp
    have hlog_sq : 2 * (12 * C + 2 * K + 10) ≤ Real.log (r0 ^ 2 + 10) := by
      have h1 : 2 * Real.log r0 = Real.log (r0 ^ 2) := by rw [Real.log_pow]; norm_num
      have h2 : Real.log (r0 ^ 2) ≤ Real.log (r0 ^ 2 + 10) :=
        Real.log_le_log (by positivity) (by linarith)
      linarith
    have hE_ge_8K : 8 * K ≤ E := by
      have hexp_ge : 8 * K ≤ (1 / 12 : ℝ) * r0 ^ 2 * Real.log (r0 ^ 2 + 10) := by
        have h1 : 100 ≤ r0 ^ 2 := by nlinarith
        nlinarith
      have hadd := Real.add_one_le_exp ((1 / 12 : ℝ) * r0 ^ 2 * Real.log (r0 ^ 2 + 10))
      linarith
    have hE_ge_2 : 2 ≤ E := by linarith
    let T : ℕ := Nat.floor E
    have hT_le : (T : ℝ) ≤ E := Nat.floor_le (le_of_lt hE_pos)
    have hT_gt : E - 1 < (T : ℝ) := Nat.sub_one_lt_floor E
    have hPhi_eq : Phi (r0 ^ 2) = E ^ 3 := by
      unfold Phi
      dsimp only [E]
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have hsurv : ∀ t ≤ T, ENNReal.ofReal (1 / 2) ≤
        mu t {θ | Survives greedyStrategy r0 t θ} := by
      intro t ht
      apply survive_prob_lower r0 t
      rw [hPhi_eq]
      have htR : (t : ℝ) ≤ E := le_trans (Nat.cast_le.mpr ht) hT_le
      have hnum : (t + 1 : ℝ) * (1 + (t : ℝ) * K) ≤ 4 * K * E ^ 2 := by
        have h1 : (t + 1 : ℝ) ≤ 2 * E := by linarith
        have h2 : 1 + (t : ℝ) * K ≤ 2 * K * E := by nlinarith
        have h1nn : 0 ≤ (t + 1 : ℝ) := by positivity
        have h2nn : 0 ≤ 1 + (t : ℝ) * K := by positivity
        nlinarith
      have hE3 : 0 < E ^ 3 := by positivity
      rw [div_le_iff₀ hE3]
      nlinarith
    have hexp_ge : ENNReal.ofReal (E / 2) ≤ expectedExit greedyStrategy r0 := by
      unfold expectedExit
      calc ENNReal.ofReal (E / 2)
          ≤ ENNReal.ofReal (((T + 1 : ℕ) : ℝ) * (1 / 2)) := by
            apply ENNReal.ofReal_le_ofReal
            push_cast
            linarith
        _ = ∑ _t ∈ Finset.range (T + 1), ENNReal.ofReal (1 / 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast (T + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ∑ t ∈ Finset.range (T + 1), mu t {θ | Survives greedyStrategy r0 t θ} :=
            Finset.sum_le_sum fun t ht => hsurv t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
        _ ≤ ∑' t : ℕ, mu t {θ | Survives greedyStrategy r0 t θ} :=
            ENNReal.sum_le_tsum (Finset.range (T + 1))
    have hsup_ge : ENNReal.ofReal (E / 2) ≤ ⨆ σ : Strategy, expectedExit σ r0 :=
      le_trans hexp_ge (le_iSup (fun σ : Strategy => expectedExit σ r0) greedyStrategy)
    have hopt_ge : E / 2 ≤ optTime r0 := by
      unfold optTime
      have := ENNReal.toReal_mono htop hsup_ge
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hlog_ge : (1 / 12 : ℝ) * r0 ^ 2 * Real.log (r0 ^ 2 + 10) - Real.log 2 ≤
        Real.log (optTime r0) := by
      have h1 : Real.log (E / 2) ≤ Real.log (optTime r0) :=
        Real.log_le_log (by positivity) hopt_ge
      rw [Real.log_div (ne_of_gt hE_pos) (by norm_num)] at h1
      dsimp only [E] at h1
      rwa [Real.log_exp] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h1 : 100 ≤ r0 ^ 2 := by nlinarith
    nlinarith

end OMA.S_mo_448357

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448357.main) :=
  OMA.S_mo_448357.disproof_main
