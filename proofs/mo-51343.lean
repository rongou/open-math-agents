import OMAStatements.S_mo_51343
import Mathlib

/-!
With `C = cosh x`, `s = a + b`, `d = a - b`, the kernel is
`((C-1)² sinh² s - (C+1)² sinh² d) / (((C-1) cosh s + (C+1) cosh d)² - 4)`.
For `|s| ≤ 1` and `d ≥ 24` this is `≤ -1/2`, uniformly in `x`. Every strip contains infinitely
many disjoint squares of fixed size in that region, so both integrals are infinite.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_51343.main := by
  intro x
  have hk : ∀ a b : ℝ, -1 ≤ a + b → a + b ≤ 1 → 24 ≤ a - b →
      ENNReal.ofReal (1/2) ≤ ENNReal.ofReal (-OMA.S_mo_51343.kernel x (a, b)) := by
    intro a b h1 h2 h3
    apply ENNReal.ofReal_le_ofReal
    have hC : 1 ≤ Real.cosh x := Real.one_le_cosh x
    have hCo1 : 1 ≤ Real.cosh (a + b) := Real.one_le_cosh _
    have hCo2 : Real.cosh (a + b) ≤ 2 := by
      have e1 : Real.cosh (a + b) ≤ Real.cosh 1 :=
        Real.cosh_le_cosh.mpr (by rw [abs_one]; exact abs_le.mpr ⟨h1, h2⟩)
      have e2 : Real.cosh 1 ≤ 2 := by
        rw [Real.cosh_eq]
        have := Real.exp_one_lt_d9
        have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        linarith
      linarith
    have hCd : 7 ≤ Real.cosh (a - b) := by
      rw [Real.cosh_eq]
      have := Real.add_one_le_exp (a - b)
      have := Real.exp_pos (-(a - b))
      linarith
    have hS : Real.sinh (a + b) ^ 2 = Real.cosh (a + b) ^ 2 - 1 := by
      rw [Real.cosh_sq]
      ring
    have hSd : Real.sinh (a - b) ^ 2 = Real.cosh (a - b) ^ 2 - 1 := by
      rw [Real.cosh_sq]
      ring
    have hN : 4 * ((Real.cosh x * Real.sinh a * Real.cosh b - Real.cosh a * Real.sinh b) *
        (Real.cosh x * Real.cosh a * Real.sinh b - Real.sinh a * Real.cosh b)) =
        (Real.cosh x - 1) ^ 2 * Real.sinh (a + b) ^ 2 -
          (Real.cosh x + 1) ^ 2 * Real.sinh (a - b) ^ 2 := by
      rw [Real.sinh_add, Real.sinh_sub]
      ring
    have hB : 2 * (Real.cosh x * Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b) =
        (Real.cosh x - 1) * Real.cosh (a + b) + (Real.cosh x + 1) * Real.cosh (a - b) := by
      rw [Real.cosh_add, Real.cosh_sub]
      ring
    have hE : 2 * (4 * ((Real.cosh x * Real.sinh a * Real.cosh b - Real.cosh a * Real.sinh b) *
        (Real.cosh x * Real.cosh a * Real.sinh b - Real.sinh a * Real.cosh b))) +
        (2 * (Real.cosh x * Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b)) ^ 2 - 4 ≤ 0 := by
      rw [hN, hB, hS, hSd]
      have hP : 0 ≤ Real.cosh x - 1 := by linarith
      have hQ : 0 ≤ Real.cosh x + 1 := by linarith
      nlinarith [mul_nonneg (sq_nonneg (Real.cosh x - 1))
          (by nlinarith : (0:ℝ) ≤ 4 - Real.cosh (a + b) ^ 2),
        mul_nonneg (mul_nonneg (mul_nonneg hP hQ) (by linarith : (0:ℝ) ≤ Real.cosh (a - b)))
          (by linarith : (0:ℝ) ≤ 2 - Real.cosh (a + b)),
        mul_nonneg hQ (by linarith : (0:ℝ) ≤ Real.cosh (a - b)),
        mul_nonneg (sq_nonneg (Real.cosh x + 1))
          (mul_nonneg (by linarith : (0:ℝ) ≤ Real.cosh (a - b) - 6)
            (by linarith : (0:ℝ) ≤ Real.cosh (a - b) + 2))]
    have hB7 : 7 ≤ Real.cosh x * Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b := by
      have q1 : 0 ≤ (Real.cosh x - 1) * Real.cosh (a + b) :=
        mul_nonneg (by linarith) (by linarith)
      have q2 : 14 ≤ (Real.cosh x + 1) * Real.cosh (a - b) := by nlinarith
      linarith
    have hD : 0 < (Real.cosh x * Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b) ^ 2 - 1 := by
      nlinarith
    simp only [OMA.S_mo_51343.kernel]
    rw [← neg_div, le_div_iff₀ hD]
    linarith
  have hlow : ∀ (μ : Measure (ℝ × ℝ)) (R : Set (ℝ × ℝ)), MeasurableSet R →
      (∀ p ∈ R, ENNReal.ofReal (1/2) ≤ ENNReal.ofReal (-OMA.S_mo_51343.kernel x p)) →
      ENNReal.ofReal (1/2) * μ R ≤ ∫⁻ p, ENNReal.ofReal (-OMA.S_mo_51343.kernel x p) ∂μ := by
    intro μ R hR hf
    rw [← lintegral_indicator_const hR]
    apply lintegral_mono
    intro p
    by_cases hp : p ∈ R
    · rw [indicator_of_mem hp]
      exact hf p hp
    · rw [indicator_of_notMem hp]
      exact zero_le
  have hbig : ∀ y : ℝ, 0 < y → ∃ R : Set (ℝ × ℝ), MeasurableSet R ∧
      R ⊆ OMA.S_mo_51343.strip y ∧ volume R = ⊤ ∧
      ∀ p ∈ R, ENNReal.ofReal (1/2) ≤ ENNReal.ofReal (-OMA.S_mo_51343.kernel x p) := by
    intro y hy
    have hw0 : 0 < min y 1 / 2 := by
      have := lt_min hy one_pos
      linarith
    have hwy : min y 1 / 2 ≤ y / 2 := by
      have := min_le_left y 1
      linarith
    have hw1 : min y 1 / 2 ≤ 1 / 2 := by
      have := min_le_right y 1
      linarith
    let box : ℕ → Set (ℝ × ℝ) := fun k =>
      Icc (24 + (k:ℝ)) (24 + k + min y 1 / 2) ×ˢ Icc (-(24 + (k:ℝ)) - min y 1 / 2) (-(24 + k))
    have hmeas : ∀ k, MeasurableSet (box k) := fun k => measurableSet_Icc.prod measurableSet_Icc
    have hmem : ∀ k a b, (a, b) ∈ box k → (24 + (k:ℝ) ≤ a ∧ a ≤ 24 + k + min y 1 / 2) ∧
        (-(24 + (k:ℝ)) - min y 1 / 2 ≤ b ∧ b ≤ -(24 + k)) := by
      intro k a b h
      exact Set.mem_prod.mp h
    have hdisj : Pairwise (Function.onFun Disjoint box) := by
      intro i j hij
      refine Set.disjoint_left.mpr ?_
      rintro ⟨a, b⟩ hi hj
      have hi1 := (hmem i a b hi).1
      have hj1 := (hmem j a b hj).1
      apply hij
      have c1 : (i:ℝ) < j + 1 := by linarith [hi1.1, hj1.2]
      have c2 : (j:ℝ) < i + 1 := by linarith [hj1.1, hi1.2]
      have d1 : i < j + 1 := by exact_mod_cast c1
      have d2 : j < i + 1 := by exact_mod_cast c2
      omega
    have hvol : ∀ k, volume (box k) = ENNReal.ofReal (min y 1 / 2) * ENNReal.ofReal (min y 1 / 2) := by
      intro k
      show volume (Icc (24 + (k:ℝ)) (24 + k + min y 1 / 2) ×ˢ
        Icc (-(24 + (k:ℝ)) - min y 1 / 2) (-(24 + k))) = _
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      congr 2 <;> ring
    refine ⟨⋃ k, box k, MeasurableSet.iUnion hmeas, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨k, hk'⟩ := mem_iUnion.mp hp
      obtain ⟨a, b⟩ := p
      have h := hmem k a b hk'
      show -y ≤ b + a ∧ b + a ≤ y
      constructor <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
    · rw [measure_iUnion hdisj hmeas, tsum_congr hvol]
      have hc : ENNReal.ofReal (min y 1 / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hw0).ne'
      exact ENNReal.tsum_const_eq_top_of_ne_zero (mul_ne_zero hc hc)
    · intro p hp
      obtain ⟨k, hk'⟩ := mem_iUnion.mp hp
      obtain ⟨a, b⟩ := p
      have h := hmem k a b hk'
      exact hk a b (by linarith [h.1.1, h.1.2, h.2.1, h.2.2])
        (by linarith [h.1.1, h.1.2, h.2.1, h.2.2]) (by linarith [h.1.1, h.2.2])
  have hhalf : ENNReal.ofReal (1/2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨R, hRm, hRs, hRv, hRf⟩ := hbig y hy
    have := hlow (volume.restrict (OMA.S_mo_51343.strip y)) R hRm hRf
    rw [Measure.restrict_apply hRm, Set.inter_eq_left.mpr hRs, hRv, ENNReal.mul_top hhalf] at this
    exact top_le_iff.mp this
  · obtain ⟨R, hRm, -, hRv, hRf⟩ := hbig 1 one_pos
    have := hlow volume R hRm hRf
    rw [hRv, ENNReal.mul_top hhalf] at this
    exact top_le_iff.mp this
