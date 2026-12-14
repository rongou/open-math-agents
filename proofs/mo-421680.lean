import OMAStatements.S_mo_421680
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace OMA.S_mo_421680.Proof

private lemma polyDeriv (a b c d e x : ℝ) :
    HasDerivAt (fun z : ℝ => a + b * z + c * z ^ 2 + d * z ^ 3 + e * z ^ 4)
      (b + 2 * c * x + 3 * d * x ^ 2 + 4 * e * x ^ 3) x := by
  have hx := hasDerivAt_id x
  convert ((((hx.const_mul b).const_add a).add ((hx.pow 2).const_mul c)).add
    ((hx.pow 3).const_mul d)).add ((hx.pow 4).const_mul e) using 1 <;>
    first | rfl | (simp [id] <;> ring)

private lemma part1 (κ₁ κ₂ f f₁ f₂ : ℝ) :
    (∀ s : ℝ, normalDeformMetricDet κ₁ κ₂ f f₁ f₂ s =
      (1 - s * f * κ₁) ^ 2 * (1 - s * f * κ₂) ^ 2 +
      s ^ 2 * f₁ ^ 2 * (1 - s * f * κ₂) ^ 2 +
      s ^ 2 * f₂ ^ 2 * (1 - s * f * κ₁) ^ 2) ∧
    HasDerivAt (normalAreaElement κ₁ κ₂ f f₁ f₂) (-(f * (κ₁ + κ₂))) 0 ∧
    ∃ (J' : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      (∀ s : ℝ, |s| < δ → HasDerivAt (normalAreaElement κ₁ κ₂ f f₁ f₂) (J' s) s) ∧
      HasDerivAt J' (f₁ ^ 2 + f₂ ^ 2 + 2 * κ₁ * κ₂ * f ^ 2) 0 := by
  let D := normalDeformMetricDet κ₁ κ₂ f f₁ f₂
  let J := normalAreaElement κ₁ κ₂ f f₁ f₂
  let a := -2 * f * (κ₁ + κ₂)
  let b := f ^ 2 * (κ₁ ^ 2 + 4 * κ₁ * κ₂ + κ₂ ^ 2) + f₁ ^ 2 + f₂ ^ 2
  let c := -2 * f * (κ₁ * (f * κ₂) ^ 2 + κ₂ * (f * κ₁) ^ 2 + κ₂ * f₁ ^ 2 + κ₁ * f₂ ^ 2)
  let d := (f * κ₁) ^ 2 * (f * κ₂) ^ 2 + f₁ ^ 2 * (f * κ₂) ^ 2 + f₂ ^ 2 * (f * κ₁) ^ 2
  let D' : ℝ → ℝ := fun s => a + 2 * b * s + 3 * c * s ^ 2 + 4 * d * s ^ 3
  have hpoly : D = fun s => 1 + a * s + b * s ^ 2 + c * s ^ 3 + d * s ^ 4 := by
    funext s
    dsimp [D, normalDeformMetricDet, a, b, c, d]
    ring
  have hD (s : ℝ) : HasDerivAt D (D' s) s := by
    rw [hpoly]
    exact polyDeriv 1 a b c d s
  have hD' : HasDerivAt D' (2 * b) 0 := by
    simpa [D'] using polyDeriv a (2 * b) (3 * c) (4 * d) 0 0
  have hD0 : D 0 = 1 := by simp [D, normalDeformMetricDet]
  have hJ0 : J 0 = 1 := by
    change Real.sqrt (D 0) = 1
    rw [hD0, Real.sqrt_one]
  have hpos : {s : ℝ | D s ∈ Set.Ioi (0 : ℝ)} ∈ nhds (0 : ℝ) :=
    (hD 0).continuousAt (Ioi_mem_nhds (by rw [hD0]; exact zero_lt_one))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpos
  let J' : ℝ → ℝ := fun s => D' s / (2 * J s)
  have hJ (s : ℝ) (hs : |s| < δ) : HasDerivAt J (J' s) s := by
    have hDs : 0 < D s := hball (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
    exact (hD s).sqrt hDs.ne'
  have hfirst : HasDerivAt J (-(f * (κ₁ + κ₂))) 0 := by
    convert hJ 0 (by simpa using hδ) using 1
    simp [J', D', hJ0, a]
    ring
  refine ⟨?_, hfirst, J', δ, hδ, hJ, ?_⟩
  · intro s
    unfold normalDeformMetricDet
    ring
  · have hden : 2 * J 0 ≠ 0 := by simp [hJ0]
    convert hD'.div (hfirst.const_mul 2) hden using 1 <;> try rfl
    simp [D', hJ0, a, b]
    ring

private lemma part2 (A A' : ℝ → ℝ) (c : ℝ)
    (hA : ∀ s : ℝ, HasDerivAt A (A' s) s)
    (hA0 : A' 0 = 0) (hc : c ≠ 0) (hA' : HasDerivAt A' c 0) :
    ∃ η : ℝ, 0 < η ∧
      (∀ s : ℝ, |s| < η → s ≠ 0 → A s ≠ A 0) ∧
      (∀ (β : ℝ → ℝ) (t : ℝ), |t * β t| < η → A (t * β t) = A 0 → t ≠ 0 → β t = 0) := by
  have hprod : Filter.Tendsto (fun s : ℝ => c * slope A' 0 s) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (c * c)) :=
    Filter.Tendsto.const_mul c (hasDerivAt_iff_tendsto_slope.mp hA')
  have hmem : {s : ℝ | 0 < c * slope A' 0 s} ∈ nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ :=
    hprod (Ioi_mem_nhds (mul_self_pos.mpr hc))
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  have hsign (s : ℝ) (hs : |s| < η) (hne : s ≠ 0) : 0 < c * (A' s / s) := by
    have hm : s ∈ Metric.ball (0 : ℝ) η ∩ {(0 : ℝ)}ᶜ := by
      simp [Metric.mem_ball, hs, hne]
    simpa [slope_def_field, hA0] using hball hm
  have hcont : Continuous A := continuous_iff_continuousAt.mpr fun x => (hA x).continuousAt
  have hneq (s : ℝ) (hs : |s| < η) (hne : s ≠ 0) (heq : A s = A 0) : False := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨x, ⟨hx₁, hx₂⟩, hx⟩ :=
        exists_hasDerivAt_eq_zero hlt hcont.continuousOn heq (fun x _ => hA x)
      have hxabs : |x| < η := by
        rw [abs_lt] at hs ⊢
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simpa [hx] using hsign x hxabs hx₂.ne
    · obtain ⟨x, ⟨hx₁, hx₂⟩, hx⟩ :=
        exists_hasDerivAt_eq_zero hgt hcont.continuousOn heq.symm (fun x _ => hA x)
      have hxabs : |x| < η := by
        rw [abs_lt] at hs ⊢
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simpa [hx] using hsign x hxabs hx₁.ne'
  refine ⟨η, hη, hneq, ?_⟩
  intro β t ht heq htn
  by_contra hβ
  exact hneq (t * β t) ht (mul_ne_zero htn hβ) heq

private lemma gram (a b c p q : ℝ) (hpq : p ^ 2 + q ^ 2 = 1) :
    vecDot3 ![a * q, a * p, b] ![a * q, a * p, b] *
      vecDot3 ![-(c * p), c * q, 0] ![-(c * p), c * q, 0] -
      vecDot3 ![a * q, a * p, b] ![-(c * p), c * q, 0] ^ 2 =
        (a ^ 2 + b ^ 2) * c ^ 2 := by
  simp [vecDot3]
  calc
    _ = (a ^ 2 * (p ^ 2 + q ^ 2) + b ^ 2) * (c ^ 2 * (p ^ 2 + q ^ 2)) := by ring
    _ = _ := by simp [hpq]

private lemma part3 :
    (∫ θ in (0 : ℝ)..Real.pi, 2 * Real.cos θ * Real.sin θ) = 0 ∧
      ∀ (s θ φ : ℝ),
        (∀ i : Fin 3, HasDerivAt (fun θ' => sphereDeform s θ' φ i) (sphereDeformDθ s θ φ i) θ) ∧
        (∀ i : Fin 3, HasDerivAt (fun φ' => sphereDeform s θ φ' i) (sphereDeformDφ s θ φ i) φ) ∧
        vecDot3 (sphereDeformDθ s θ φ) (sphereDeformDθ s θ φ) *
          vecDot3 (sphereDeformDφ s θ φ) (sphereDeformDφ s θ φ) -
          vecDot3 (sphereDeformDθ s θ φ) (sphereDeformDφ s θ φ) ^ 2 =
          (1 + s * Real.cos θ) ^ 2 * (1 + 2 * s * Real.cos θ + s ^ 2) * Real.sin θ ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hd (θ : ℝ) (_ : θ ∈ Set.uIcc (0 : ℝ) Real.pi) :
        HasDerivAt (fun x => Real.sin x ^ 2) (2 * Real.cos θ * Real.sin θ) θ := by
      convert (Real.hasDerivAt_sin θ).pow 2 using 1 <;> first | rfl | ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)]
    simp [Real.sin_pi]
  · intro s θ φ
    have hr : HasDerivAt (fun x => 1 + s * Real.cos x) (-(s * Real.sin θ)) θ := by
      simpa only [mul_neg] using ((Real.hasDerivAt_cos θ).const_mul s).const_add 1
    have hsin : HasDerivAt (fun x => (1 + s * Real.cos x) * Real.sin x)
        ((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) θ := by
      convert hr.mul (Real.hasDerivAt_sin θ) using 1 <;> first | rfl | ring
    have hcos : HasDerivAt (fun x => (1 + s * Real.cos x) * Real.cos x)
        (-(1 + 2 * s * Real.cos θ) * Real.sin θ) θ := by
      convert hr.mul (Real.hasDerivAt_cos θ) using 1 <;> first | rfl | ring
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · simpa [sphereDeform, sphereDeformDθ] using hsin.mul_const (Real.cos φ)
      · simpa [sphereDeform, sphereDeformDθ] using hsin.mul_const (Real.sin φ)
      · simpa [sphereDeform, sphereDeformDθ] using hcos
    · intro i
      fin_cases i
      · simpa [sphereDeform, sphereDeformDφ, mul_neg] using
          (Real.hasDerivAt_cos φ).const_mul ((1 + s * Real.cos θ) * Real.sin θ)
      · simpa [sphereDeform, sphereDeformDφ] using
          (Real.hasDerivAt_sin φ).const_mul ((1 + s * Real.cos θ) * Real.sin θ)
      · simpa [sphereDeform, sphereDeformDφ] using
          hasDerivAt_const φ ((1 + s * Real.cos θ) * Real.cos θ)
    · let r := 1 + s * Real.cos θ
      have hθ := Real.sin_sq_add_cos_sq θ
      have he :
          (r * Real.cos θ - s * Real.sin θ ^ 2) ^ 2 +
            (-(1 + 2 * s * Real.cos θ) * Real.sin θ) ^ 2 =
              1 + 2 * s * Real.cos θ + s ^ 2 := by
        calc
          _ = (r ^ 2 + s ^ 2 * Real.sin θ ^ 2) *
                (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by dsimp [r]; ring
          _ = _ := by
            rw [hθ, mul_one]
            dsimp [r]
            linear_combination s ^ 2 * hθ
      calc
        _ = ((r * Real.cos θ - s * Real.sin θ ^ 2) ^ 2 +
              (-(1 + 2 * s * Real.cos θ) * Real.sin θ) ^ 2) *
              (r * Real.sin θ) ^ 2 := gram _ _ _ _ _ (Real.sin_sq_add_cos_sq φ)
        _ = _ := by rw [he]; dsimp [r]; ring

private lemma area (s : ℝ) (hs : |s| < 1) :
    sphereDeformArea s = 4 * Real.pi * (1 + (2 / 3) * s ^ 2 - (1 / 15) * s ^ 4) := by
  by_cases hs0 : s = 0
  · subst s
    simp [sphereDeformArea, integral_sin, Real.cos_pi]
    ring
  · let w : ℝ → ℝ := fun θ => 1 + 2 * s * Real.cos θ + s ^ 2
    let r : ℝ → ℝ := fun θ => Real.sqrt (w θ)
    have hwpos (θ : ℝ) : 0 < w θ := by
      have hc : |s * Real.cos θ| ≤ |s| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg s) (Real.abs_cos_le_one θ)
      have hl := (abs_le.mp hc).1
      have hp : 0 < (1 - |s|) ^ 2 := by positivity
      have he := sq_abs s
      dsimp [w]
      nlinarith
    let F : ℝ → ℝ := fun θ =>
      -(r θ ^ 5 / (10 * s) + (1 - s ^ 2) * r θ ^ 3 / (6 * s))
    have hd (θ : ℝ) (_ : θ ∈ Set.uIcc (0 : ℝ) Real.pi) :
        HasDerivAt F ((1 + s * Real.cos θ) * r θ * Real.sin θ) θ := by
      have hw : HasDerivAt w (-(2 * s * Real.sin θ)) θ := by
        simpa only [mul_neg] using
          ((((Real.hasDerivAt_cos θ).const_mul (2 * s)).const_add 1).add_const (s ^ 2))
      have hr : HasDerivAt r (-(s * Real.sin θ) / r θ) θ := by
        convert hw.sqrt (hwpos θ).ne' using 1 <;> try rfl
        change -(s * Real.sin θ) / r θ = -(2 * s * Real.sin θ) / (2 * r θ)
        ring
      have hrne : r θ ≠ 0 := (Real.sqrt_pos.mpr (hwpos θ)).ne'
      have hrsq : r θ ^ 2 = w θ := Real.sq_sqrt (hwpos θ).le
      have h₅ : HasDerivAt (fun x => r x ^ 5 / (10 * s))
          (-(r θ ^ 3 * Real.sin θ) / 2) θ := by
        convert (hr.pow 5).div_const (10 * s) using 1 <;> try rfl
        norm_num <;> field_simp [hs0, hrne] <;> ring
      have h₃ : HasDerivAt (fun x => (1 - s ^ 2) * r x ^ 3 / (6 * s))
          (-((1 - s ^ 2) * r θ * Real.sin θ) / 2) θ := by
        convert ((hr.pow 3).const_mul (1 - s ^ 2)).div_const (6 * s) using 1 <;> try rfl
        norm_num <;> field_simp [hs0, hrne] <;> ring
      convert (h₅.add h₃).neg using 1 <;> try rfl
      change (1 + s * Real.cos θ) * r θ * Real.sin θ =
        - (-(r θ ^ 3 * Real.sin θ) / 2 + -((1 - s ^ 2) * r θ * Real.sin θ) / 2)
      rw [show r θ ^ 3 = r θ ^ 2 * r θ by ring, hrsq]
      dsimp only [w]
      ring
    have hint : IntervalIntegrable (fun θ => (1 + s * Real.cos θ) * r θ * Real.sin θ)
        MeasureTheory.volume 0 Real.pi := by
      apply Continuous.intervalIntegrable
      dsimp only [r, w]
      fun_prop
    rw [sphereDeformArea, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have hslt := abs_lt.mp hs
    have hrpi : r Real.pi = 1 - s := by
      change Real.sqrt (w Real.pi) = _
      rw [show w Real.pi = (1 - s) ^ 2 by simp [w, Real.cos_pi]; ring,
        Real.sqrt_sq (by linarith [hslt.2])]
    have hr0 : r 0 = 1 + s := by
      change Real.sqrt (w 0) = _
      rw [show w 0 = (1 + s) ^ 2 by simp [w]; ring,
        Real.sqrt_sq (by linarith [hslt.1])]
    dsimp only [F]
    rw [hrpi, hr0]
    field_simp [hs0]
    <;> ring

private lemma part4 :
    (∀ s : ℝ, |s| < 1 →
        sphereDeformArea s = 4 * Real.pi * (1 + (2 / 3) * s ^ 2 - (1 / 15) * s ^ 4)) ∧
      (∀ s : ℝ, |s| < 1 → s ≠ 0 → sphereDeformArea 0 < sphereDeformArea s) ∧
      (∀ (β : ℝ → ℝ) (t : ℝ), |t * β t| < 1 →
        sphereDeformArea (t * β t) = sphereDeformArea 0 → t ≠ 0 → β t = 0) := by
  have hgt (s : ℝ) (hs : |s| < 1) (hne : s ≠ 0) :
      sphereDeformArea 0 < sphereDeformArea s := by
    rw [area s hs, area 0 (by norm_num)]
    have hs2pos : 0 < s ^ 2 := sq_pos_of_ne_zero hne
    have hs2lt : s ^ 2 < 1 := by
      nlinarith [abs_lt.mp hs]
    have hpoly : 1 < 1 + (2 / 3) * s ^ 2 - (1 / 15) * s ^ 4 := by
      nlinarith [mul_pos hs2pos (sub_pos.mpr hs2lt)]
    have hpi : 0 < 4 * Real.pi := by positivity
    simpa using mul_lt_mul_of_pos_left hpoly hpi
  refine ⟨area, hgt, ?_⟩
  intro β t ht heq htn
  by_contra hβ
  exact (hgt (t * β t) ht (mul_ne_zero htn hβ)).ne heq.symm

end OMA.S_mo_421680.Proof

theorem OMA.solution : type_of% @OMA.S_mo_421680.main :=
  ⟨OMA.S_mo_421680.Proof.part1, OMA.S_mo_421680.Proof.part2,
    OMA.S_mo_421680.Proof.part3, OMA.S_mo_421680.Proof.part4⟩
