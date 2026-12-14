import OMAStatements.S_mo_377724
import Mathlib

-- Credit: @pankajarm

open scoped Pointwise
open MeasureTheory ProbabilityTheory

namespace OMA.Pf377724

lemma fderiv' (y : ℝ) : deriv OMA.S_mo_377724.f y = y ^ 3 := by
  have h : HasDerivAt OMA.S_mo_377724.f (y ^ 3) y := by
    have := (hasDerivAt_pow 4 y).div_const 4
    exact this.congr_deriv (by norm_num)
  exact h.deriv

lemma Yderiv (x t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => x / Real.sqrt (1 + 2 * s * x ^ 2))
      (-(x / Real.sqrt (1 + 2 * t * x ^ 2)) ^ 3) t := by
  have hg : HasDerivAt (fun s : ℝ => 1 + 2 * s * x ^ 2) (2 * x ^ 2) t := by
    have := (((hasDerivAt_id' t).const_mul 2).mul_const (x ^ 2)).const_add 1
    simpa using this
  have hpos : 0 < 1 + 2 * t * x ^ 2 := by positivity
  have hs := hg.sqrt hpos.ne'
  have hspos : 0 < Real.sqrt (1 + 2 * t * x ^ 2) := Real.sqrt_pos.mpr hpos
  have hd := (hasDerivAt_const t x).div hs hspos.ne'
  have hsq : Real.sqrt (1 + 2 * t * x ^ 2) ^ 2 = 1 + 2 * t * x ^ 2 := Real.sq_sqrt hpos.le
  refine hd.congr_deriv ?_
  field_simp
  ring

lemma flow (X : ℝ → ℝ → ℝ) (h0 : ∀ x, X 0 x = x)
    (hd : ∀ x, ∀ t : ℝ, 0 < t → HasDerivAt (fun s => X s x) (-deriv OMA.S_mo_377724.f (X t x)) t)
    (hd0 : ∀ x, HasDerivWithinAt (fun s => X s x) (-deriv OMA.S_mo_377724.f x) (Set.Ici 0) 0)
    (x : ℝ) : X (1 / 2) x = x / Real.sqrt (1 + x ^ 2) := by
  set Y : ℝ → ℝ := fun s => x / Real.sqrt (1 + 2 * s * x ^ 2) with hY
  set w : ℝ → ℝ := fun s => (X s x - Y s) ^ 2 with hw
  have hwd : ∀ t : ℝ, 0 < t → HasDerivAt w (2 * (X t x - Y t) * (-(X t x) ^ 3 + (Y t) ^ 3)) t := by
    intro t ht
    have h1 := hd x t ht
    rw [fderiv'] at h1
    have h2 := Yderiv x t ht.le
    have := (h1.sub h2).pow 2
    exact this.congr_deriv (by simp [Y])
  have hcont : ContinuousOn w (Set.Ici 0) := by
    intro t ht
    rcases (Set.mem_Ici.mp ht).lt_or_eq with h | h
    · exact (hwd t h).continuousAt.continuousWithinAt
    · subst h
      have c1 := (hd0 x).continuousWithinAt
      have c2 := (Yderiv x 0 le_rfl).continuousAt.continuousWithinAt (s := Set.Ici 0)
      exact (c1.sub c2).pow 2
  have hanti : AntitoneOn w (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
    · rw [interior_Ici]; intro t ht; exact (hwd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; intro t ht
      rw [(hwd t ht).deriv]
      have e : 2 * (X t x - Y t) * (-(X t x) ^ 3 + (Y t) ^ 3)
          = -2 * (X t x - Y t) ^ 2 * ((X t x + Y t / 2) ^ 2 + 3 / 4 * (Y t) ^ 2) := by ring
      rw [e]
      have : 0 ≤ (X t x - Y t) ^ 2 * ((X t x + Y t / 2) ^ 2 + 3 / 4 * (Y t) ^ 2) := by positivity
      nlinarith
  have hle := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by norm_num : (0:ℝ) ≤ 1 / 2))
    (by norm_num : (0:ℝ) ≤ 1 / 2)
  have hw0 : w 0 = 0 := by simp [w, Y, h0]
  rw [hw0] at hle
  have : w (1 / 2) = 0 := le_antisymm hle (by positivity)
  have : X (1 / 2) x = Y (1 / 2) := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  rw [this]; simp only [Y]; congr 2; ring


noncomputable def hh (x : ℝ) : ℝ := x / Real.sqrt (1 + x ^ 2)

lemma hh_cont : Continuous hh := by
  unfold hh
  exact continuous_id.div (by fun_prop) (fun x => (Real.sqrt_pos.mpr (by positivity)).ne')

lemma sq_aux (x : ℝ) : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
lemma pos_aux (x : ℝ) : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)

lemma preA : Set.Icc (5 / 12 : ℝ) (3 / 4) ⊆ hh ⁻¹' Set.Icc (5 / 13) (3 / 5) := by
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  have hs := sq_aux x
  have hp := pos_aux x
  simp only [Set.mem_preimage, Set.mem_Icc, hh]
  constructor
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

lemma preB : Set.Icc (-3 / 4 : ℝ) (-5 / 12) ⊆ hh ⁻¹' Set.Icc (-3 / 5) (-5 / 13) := by
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  have hs := sq_aux x
  have hp := pos_aux x
  simp only [Set.mem_preimage, Set.mem_Icc, hh]
  constructor
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

lemma preC : hh ⁻¹' Set.Icc (-7 / 65 : ℝ) (7 / 65) ⊆ Set.Icc (-11 / 100) (11 / 100) := by
  intro x hx
  have hs := sq_aux x
  have hp := pos_aux x
  simp only [Set.mem_preimage, Set.mem_Icc, hh] at hx
  obtain ⟨h1, h2⟩ := hx
  rw [le_div_iff₀ hp] at h1
  rw [div_le_iff₀ hp] at h2
  constructor
  · by_contra h; have h := lt_of_not_ge h; nlinarith
  · by_contra h; have h := lt_of_not_ge h; nlinarith

lemma sumset : (1 / 2 : ℝ) • Set.Icc (5 / 13 : ℝ) (3 / 5) + (1 - 1 / 2 : ℝ) • Set.Icc (-3 / 5 : ℝ) (-5 / 13)
    ⊆ Set.Icc (-7 / 65) (7 / 65) := by
  rintro _ ⟨_, ⟨a, ⟨ha1, ha2⟩, rfl⟩, _, ⟨b, ⟨hb1, hb2⟩, rfl⟩, rfl⟩
  simp only [smul_eq_mul, Set.mem_Icc]
  constructor <;> linarith

lemma gauss_lower :
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(9 / 32)) * (1 / 3))
      ≤ gaussianReal 0 1 (Set.Icc (5 / 12 : ℝ) (3 / 4)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  have hc : ∀ x ∈ Set.Icc (5 / 12 : ℝ) (3 / 4),
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(9 / 32))) ≤ gaussianPDF 0 1 x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hx
    rw [gaussianPDF]
    apply ENNReal.ofReal_le_ofReal
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    gcongr
    nlinarith
  calc ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(9 / 32)) * (1 / 3))
      = ∫⁻ _ in Set.Icc (5 / 12 : ℝ) (3 / 4),
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(9 / 32))) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        norm_num
    _ ≤ _ := setLIntegral_mono (measurable_gaussianPDF 0 1) hc

lemma gauss_upper :
    gaussianReal 0 1 (Set.Icc (-11 / 100 : ℝ) (11 / 100))
      ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (22 / 100)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  have hc : ∀ x ∈ Set.Icc (-11 / 100 : ℝ) (11 / 100),
      gaussianPDF 0 1 x ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) := by
    intro x hx
    rw [gaussianPDF]
    apply ENNReal.ofReal_le_ofReal
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    nlinarith
  calc _ ≤ ∫⁻ _ in Set.Icc (-11 / 100 : ℝ) (11 / 100),
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) := setLIntegral_mono measurable_const hc
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        norm_num

theorem final (X : ℝ → ℝ → ℝ) (h0 : ∀ x, X 0 x = x)
    (hd : ∀ x, ∀ t : ℝ, 0 < t → HasDerivAt (fun s => X s x) (-deriv OMA.S_mo_377724.f (X t x)) t)
    (hd0 : ∀ x, HasDerivWithinAt (fun s => X s x) (-deriv OMA.S_mo_377724.f x) (Set.Ici 0) 0) :
    ¬ OMA.S_mo_377724.IsLogConcave
        (MeasureTheory.Measure.map (X (1 / 2)) (ProbabilityTheory.gaussianReal 0 1)) := by
  have hX : X (1 / 2) = hh := funext (flow X h0 hd hd0)
  rw [hX]
  intro hlc
  have hm := hh_cont.measurable
  have key := hlc (Set.Icc (5 / 13) (3 / 5)) (Set.Icc (-3 / 5) (-5 / 13)) measurableSet_Icc
    measurableSet_Icc (1 / 2) (by norm_num) (by norm_num)
  set L := ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(9 / 32)) * (1 / 3)) with hL
  have hA : L ≤ Measure.map hh (gaussianReal 0 1) (Set.Icc (5 / 13) (3 / 5)) := by
    rw [Measure.map_apply hm measurableSet_Icc]
    exact gauss_lower.trans (measure_mono preA)
  have hB : L ≤ Measure.map hh (gaussianReal 0 1) (Set.Icc (-3 / 5) (-5 / 13)) := by
    rw [Measure.map_apply hm measurableSet_Icc]
    refine gauss_lower.trans ?_
    have hsymm : gaussianReal 0 1 (Set.Icc (5 / 12 : ℝ) (3 / 4))
        = gaussianReal 0 1 (Set.Icc (-3 / 4 : ℝ) (-5 / 12)) := by
      have := gaussianReal_map_neg (μ := 0) (v := 1)
      simp only [neg_zero] at this
      conv_rhs => rw [← this]
      rw [Measure.map_apply measurable_neg measurableSet_Icc]
      congr 1
      ext y; simp only [Set.mem_Icc, Set.mem_preimage]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [hsymm]
    exact measure_mono preB
  have hC : Measure.map hh (gaussianReal 0 1)
      ((1 / 2 : ℝ) • Set.Icc (5 / 13 : ℝ) (3 / 5) + (1 - 1 / 2 : ℝ) • Set.Icc (-3 / 5 : ℝ) (-5 / 13))
      ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (22 / 100)) := by
    refine (measure_mono sumset).trans ?_
    rw [Measure.map_apply hm measurableSet_Icc]
    exact (measure_mono preC).trans gauss_upper
  have hLpos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(9 / 32)) * (1 / 3) := by positivity
  have hL0 : L ≠ 0 := by rw [hL]; exact (ENNReal.ofReal_pos.mpr hLpos).ne'
  have hLt : L ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 : L ≤ Measure.map hh (gaussianReal 0 1) (Set.Icc (5 / 13) (3 / 5)) ^ (1 / 2 : ℝ) *
      Measure.map hh (gaussianReal 0 1) (Set.Icc (-3 / 5) (-5 / 13)) ^ (1 - 1 / 2 : ℝ) := by
    calc L = L ^ (1 / 2 : ℝ) * L ^ (1 - 1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_add _ _ hL0 hLt]; norm_num
      _ ≤ _ := by
          gcongr
  have h2 := (h1.trans key).trans hC
  rw [hL, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have he : 1 - 9 / 32 ≤ Real.exp (-(9 / 32)) := by
    have := Real.add_one_le_exp (-(9 / 32)); linarith
  have hk : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  nlinarith

end OMA.Pf377724

theorem OMA.solution : type_of% @OMA.S_mo_377724.main := OMA.Pf377724.final
