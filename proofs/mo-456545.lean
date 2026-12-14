import OMAStatements.S_mo_456545
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith

open OMA.S_mo_456545 Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_456545.main := by
  refine ⟨?_, ?_⟩
  · intro μ lam R hlam
    set S : Set ℝ := {r : ℝ | 0 < r ∧ ∃ k : ℕ, μ k / r ^ 2 = lam}
    have hS_sub : S ⊆ ⋃ k : ℕ, {Real.sqrt (μ k / lam)} := by
      intro r hr
      rcases hr with ⟨hr0, k, hk⟩
      refine Set.mem_iUnion.mpr ⟨k, Set.mem_singleton_iff.mpr ?_⟩
      have hr2 : r ^ 2 = μ k / lam := by
        have hμ : μ k = lam * r ^ 2 := by
          rw [← hk, div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hr0))]
        rw [hμ, mul_div_cancel_left₀ _ (ne_of_gt hlam)]
      rw [← hr2, Real.sqrt_sq (le_of_lt hr0)]
    have hS_cnt : S.Countable :=
      (Set.countable_iUnion fun k => Set.countable_singleton _).mono hS_sub
    refine ⟨hS_cnt, ?_⟩
    set a : ℝ := max R 0
    have h_not_sub : ¬ (Set.Ioi a ⊆ S) := by
      intro hsub
      have hcnt : (Set.Ioi a).Countable := hS_cnt.mono hsub
      have hle : #(Set.Ioi a) ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hcnt
      rw [Cardinal.mk_Ioi_real a] at hle
      exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
    obtain ⟨r, hr_mem, hr_not⟩ := Set.not_subset.mp h_not_sub
    have hRa : R ≤ a := le_max_left R 0
    have h0a : (0 : ℝ) ≤ a := le_max_right R 0
    have hrR : R < r := lt_of_le_of_lt hRa hr_mem
    have hr0 : 0 < r := lt_of_le_of_lt h0a hr_mem
    refine ⟨r, hrR, hr0, fun k hk => hr_not ⟨hr0, k, hk⟩⟩
  · intro lam R hlam
    set ω : ℝ := Real.sqrt lam
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr hlam
    have hω_ne : ω ≠ 0 := ne_of_gt hω_pos
    have hω_sq : ω ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    set N : ℕ := Nat.floor (max R 0 * ω / (2 * Real.pi)) + 1
    set r : ℝ := (Real.pi / 2 + (N : ℝ) * (2 * Real.pi)) / ω
    have hN_gt : max R 0 * ω / (2 * Real.pi) < (N : ℝ) := by
      simpa [N] using Nat.lt_floor_add_one (max R 0 * ω / (2 * Real.pi))
    have hωr_eq : ω * r = Real.pi / 2 + (N : ℝ) * (2 * Real.pi) :=
      mul_div_cancel₀ _ hω_ne
    have h_max_lt : max R 0 * ω < ω * r := by
      have h1 : max R 0 * ω < (N : ℝ) * (2 * Real.pi) :=
        (div_lt_iff₀ (by positivity)).mp hN_gt
      linarith
    have hrR : R < r := by
      have h1 : max R 0 < r := by
        nlinarith [h_max_lt, hω_pos]
      exact lt_of_le_of_lt (le_max_left R 0) h1
    have hr0 : 0 < r := by
      have h1 : (0 : ℝ) < ω * r := by positivity
      nlinarith [h1, hω_pos]
    have hsin_r : Real.sin (ω * r) = 1 := by
      rw [hωr_eq, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    refine ⟨r, hrR, hr0, fun u hu hu' hode hu'0 hu'r => ?_⟩
    let f : ℝ → ℝ := fun x => u x * Real.cos (ω * x) - (deriv u x / ω) * Real.sin (ω * x)
    let g : ℝ → ℝ := fun x => u x * Real.sin (ω * x) + (deriv u x / ω) * Real.cos (ω * x)
    have hf_deriv : ∀ x : ℝ, HasDerivAt f 0 x := by
      intro x
      have h1 : HasDerivAt u (deriv u x) x := (hu x).hasDerivAt
      have h2 : HasDerivAt (deriv u) (-lam * u x) x := by
        rw [← hode x]
        exact (hu' x).hasDerivAt
      have hωx : HasDerivAt (fun t : ℝ => ω * t) ω x := by
        simpa using (hasDerivAt_id x).const_mul ω
      have hcos : HasDerivAt (fun t : ℝ => Real.cos (ω * t)) (-Real.sin (ω * x) * ω) x :=
        (Real.hasDerivAt_cos (ω * x)).comp x hωx
      have hsin : HasDerivAt (fun t : ℝ => Real.sin (ω * t)) (Real.cos (ω * x) * ω) x :=
        (Real.hasDerivAt_sin (ω * x)).comp x hωx
      have hdiv : HasDerivAt (fun t : ℝ => deriv u t / ω) (-lam * u x / ω) x :=
        h2.div_const ω
      have hsub := (h1.mul hcos).sub (hdiv.mul hsin)
      have hval :
          deriv u x * Real.cos (ω * x) + u x * (-Real.sin (ω * x) * ω) -
            (-lam * u x / ω * Real.sin (ω * x) + deriv u x / ω * (Real.cos (ω * x) * ω)) = 0 := by
        have hlam_eq : lam = ω * ω := by rw [← sq, hω_sq]
        rw [hlam_eq]
        field_simp [hω_ne]
        ring
      rw [← hval]
      exact hsub
    have hg_deriv : ∀ x : ℝ, HasDerivAt g 0 x := by
      intro x
      have h1 : HasDerivAt u (deriv u x) x := (hu x).hasDerivAt
      have h2 : HasDerivAt (deriv u) (-lam * u x) x := by
        rw [← hode x]
        exact (hu' x).hasDerivAt
      have hωx : HasDerivAt (fun t : ℝ => ω * t) ω x := by
        simpa using (hasDerivAt_id x).const_mul ω
      have hcos : HasDerivAt (fun t : ℝ => Real.cos (ω * t)) (-Real.sin (ω * x) * ω) x :=
        (Real.hasDerivAt_cos (ω * x)).comp x hωx
      have hsin : HasDerivAt (fun t : ℝ => Real.sin (ω * t)) (Real.cos (ω * x) * ω) x :=
        (Real.hasDerivAt_sin (ω * x)).comp x hωx
      have hdiv : HasDerivAt (fun t : ℝ => deriv u t / ω) (-lam * u x / ω) x :=
        h2.div_const ω
      have hadd := (h1.mul hsin).add (hdiv.mul hcos)
      have hval :
          deriv u x * Real.sin (ω * x) + u x * (Real.cos (ω * x) * ω) +
            (-lam * u x / ω * Real.cos (ω * x) + deriv u x / ω * (-Real.sin (ω * x) * ω)) = 0 := by
        have hlam_eq : lam = ω * ω := by rw [← sq, hω_sq]
        rw [hlam_eq]
        field_simp [hω_ne]
        ring
      rw [← hval]
      exact hadd
    have hf_const : ∀ x : ℝ, f x = f 0 := fun x =>
      is_const_of_deriv_eq_zero (fun t => (hf_deriv t).differentiableAt)
        (fun t => (hf_deriv t).deriv) x 0
    have hg_const : ∀ x : ℝ, g x = g 0 := fun x =>
      is_const_of_deriv_eq_zero (fun t => (hg_deriv t).differentiableAt)
        (fun t => (hg_deriv t).deriv) x 0
    have hf0 : f 0 = u 0 := by simp [f]
    have hg0 : g 0 = 0 := by simp [g, hu'0]
    have hu0 : u 0 = 0 := by
      have hfr : f r = u 0 := (hf_const r).trans hf0
      have hgr : g r = 0 := (hg_const r).trans hg0
      have hcomb : g r * Real.cos (ω * r) - f r * Real.sin (ω * r) = deriv u r / ω := by
        have hsc : Real.sin (ω * r) ^ 2 + Real.cos (ω * r) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
        dsimp [f, g]
        linear_combination (deriv u r / ω) * hsc
      rw [hgr, hfr, hsin_r, hu'r, zero_div] at hcomb
      linarith
    intro x
    have hfx : f x = 0 := by rw [hf_const x, hf0, hu0]
    have hgx : g x = 0 := by rw [hg_const x, hg0]
    have hsc : Real.sin (ω * x) ^ 2 + Real.cos (ω * x) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hcomb : f x * Real.cos (ω * x) + g x * Real.sin (ω * x) = u x := by
      dsimp [f, g]
      linear_combination u x * hsc
    rw [hfx, hgx] at hcomb
    linarith
