import OMAStatements.S_mo_441816

/- Credit: @bigdegenenergy. -/

open MeasureTheory Complex Metric Filter
open OMA.S_mo_441816 (kernel leading time originalFailure)

namespace OMA.R_mo_441816_R1

/-- At equal times the kernel is the Fourier integral of the annular multiplier.
One integration by parts gives inverse-distance decay, with the factor N
coming from the L¹ size of one derivative in dimension two. -/
def H1 : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
    (∀ r, φ r ≠ 0 → r ∈ Set.Icc (1 / 2 : ℝ) 2) →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 0 < N → ∀ z : ℂ, z ≠ 0 →
      ‖kernel φ N z 0‖ ≤ C * N / ‖z‖

/-- A lower bound along the small-displacement, small-time scaling ray.
The phase in rescaled coordinates depends on a, not on N. No leading
profile, choice of dyadic exponent, or desired error constant enters here. -/
def H2 : Prop :=
  ∀ φ : ℝ → ℝ, Continuous φ →
    (∀ r, φ r ≠ 0 → r ∈ Set.Icc (1 / 2 : ℝ) 2) →
    (∃ r, φ r ≠ 0) →
    ∃ a ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ b : ℝ, 0 < b ∧
      ∀ N : ℝ, 0 < N →
        b * N ^ 2 ≤ ‖kernel φ N (↑(a / N) : ℂ) ((a / N) ^ 2 / 2)‖

/-- The complementary upper estimate when the quadratic phase is present;
the constant must be uniform even as the nonzero time difference tends to zero. -/
def H3 : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
    (∀ r, φ r ≠ 0 → r ∈ Set.Icc (1 / 2 : ℝ) 2) →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 0 < N → ∀ z : ℂ, z ≠ 0 →
      ∀ τ : ℝ, τ ≠ 0 → ‖kernel φ N z τ‖ ≤ C * N / ‖z‖

open scoped ComplexConjugate

private theorem counterexample_of_ray (h : H2) : originalFailure := by
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx' : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
    have hsq : ‖x‖ ^ 2 < 1 := by
      nlinarith [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hx'.le)]
    constructor
    · unfold time
      positivity
    · unfold time
      linarith
  · intro φ hφ hs hne ψ hψ C hC k₀
    obtain ⟨a, ⟨ha, ha'⟩, b, hb, hray⟩ := h φ hφ hs hne
    have hab : 0 < a * b := mul_pos ha hb
    have htend : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have he := (eventually_ge_atTop k₀).and
      ((htend.eventually_ge_atTop 1).and (htend.eventually_gt_atTop ((C / (a * b)) ^ 2)))
    obtain ⟨k, hk, hk₁, hk₂⟩ := he.exists
    let N : ℝ := 2 ^ k
    change 1 ≤ N at hk₁
    change (C / (a * b)) ^ 2 < N at hk₂
    have hN : 0 < N := by linarith
    let x : ℂ := ↑(a / N)
    have hax : 0 < a / N := div_pos ha hN
    have hxn : ‖x‖ = a / N := by
      rw [show x = (↑(a / N) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hax]
    have hx : x ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, hxn, div_lt_iff₀ hN]
      linarith
    have hx0 : x ≠ 0 := norm_pos_iff.mp (hxn.symm ▸ hax)
    have hτ : time x - time 0 = (a / N) ^ 2 / 2 := by
      simp [time, hxn]
    have hτpos : time 0 < time x := by
      apply sub_pos.mp
      rw [hτ]
      positivity
    have harg : (a / N) / (2 * ((a / N) ^ 2 / 2)) / N = 1 / a := by
      field_simp [ha.ne', hN.ne']
    have hout : 2 < 1 / a := (lt_div_iff₀ ha).2 (by linarith)
    have hlead : leading ψ N (a / N) ((a / N) ^ 2 / 2) = 0 := by
      rw [leading, harg, hψ _ hout, Complex.ofReal_zero, mul_zero, zero_mul, zero_div]
    have hCs : C < a * b * Real.sqrt N := by
      simpa only [mul_comm (Real.sqrt N) (a * b)] using
        (div_lt_iff₀ hab).mp (Real.lt_sqrt_of_sq_lt hk₂)
    have hCN : C * Real.sqrt N < a * b * N := by
      simpa only [mul_assoc, ← sq, Real.sq_sqrt hN.le] using
        mul_lt_mul_of_pos_right hCs (Real.sqrt_pos.2 hN)
    have herror : C * Real.sqrt N / (a / N) < b * N ^ 2 := by
      rw [div_div_eq_mul_div, div_lt_iff₀ ha]
      calc
        C * Real.sqrt N * N < (a * b * N) * N := mul_lt_mul_of_pos_right hCN hN
        _ = b * N ^ 2 * a := by ring
    refine ⟨k, hk, x, hx, 0, mem_ball_self zero_lt_one, hx0, hτpos, ?_⟩
    change C * Real.sqrt N / ‖x - 0‖ < ‖kernel φ N (x - 0) (time x - time 0) -
      leading ψ N ‖x - 0‖ (time x - time 0)‖
    rw [sub_zero x, hxn, hτ, hlead, sub_zero]
    exact herror.trans_le (hray N hN)

private theorem leading_bound {ψ : ℝ → ℝ} {M N r τ : ℝ}
    (hM : 0 ≤ M) (hb : ∀ s, |ψ s| ≤ M) (hs : ∀ s, 2 < |s| → ψ s = 0)
    (hN : 0 < N) (hr : 0 < r) (hτ : τ ≠ 0) :
    ‖leading ψ N r τ‖ ≤ (2 * M) * N / r := by
  let s := r / (2 * τ) / N
  by_cases hz : ψ s = 0
  · have hzero : leading ψ N r τ = 0 := by
      unfold leading
      change (Real.sqrt N : ℂ) * ψ s * _ / _ = 0
      rw [hz, Complex.ofReal_zero, mul_zero, zero_mul, zero_div]
    rw [hzero, norm_zero]
    positivity
  · have hτ' : 0 < |τ| := abs_pos.mpr hτ
    have harg : |s| ≤ 2 := le_of_not_gt (fun hh => hz (hs s hh))
    have hscale : r ≤ 4 * (N * |τ|) := by
      simp only [s, abs_div, abs_mul, abs_of_pos hr, abs_of_pos hN,
        show |(2 : ℝ)| = 2 by norm_num] at harg
      have hh := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hτ')).mp
        ((div_le_iff₀ hN).mp harg)
      calc
        r ≤ 2 * N * (2 * |τ|) := hh
        _ = _ := by ring
    have hroot : Real.sqrt r ≤ 2 * Real.sqrt N * Real.sqrt |τ| := by
      calc
        _ ≤ Real.sqrt (4 * (N * |τ|)) := Real.sqrt_le_sqrt hscale
        _ = _ := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul hN.le,
            show Real.sqrt 4 = 2 by norm_num]
          ring
    have hr' : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
    have hτ'' : 0 < Real.sqrt |τ| := Real.sqrt_pos.2 hτ'
    simp only [leading, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp_ofReal_mul_I, mul_one]
    change Real.sqrt N * |ψ s| / (Real.sqrt r * Real.sqrt |τ|) ≤ _
    rw [div_le_div_iff₀ (mul_pos hr' hτ'') hr]
    calc
      Real.sqrt N * |ψ s| * r = (Real.sqrt N * |ψ s| * Real.sqrt r) * Real.sqrt r := by
        rw [mul_assoc (Real.sqrt N * |ψ s|), ← sq, Real.sq_sqrt hr.le]
      _ ≤ (Real.sqrt N * M * (2 * Real.sqrt N * Real.sqrt |τ|)) * Real.sqrt r := by
        gcongr
        exact hb s
      _ = _ := by
        calc
          _ = Real.sqrt N ^ 2 * (2 * M * (Real.sqrt r * Real.sqrt |τ|)) := by ring
          _ = _ := by rw [Real.sq_sqrt hN.le]; ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_441816.main := by
  intro h₁ h₂ h₃
  refine ⟨counterexample_of_ray h₂, ?_⟩
  intro φ hφ hs ψ hψ hψs
  obtain ⟨A, hA, hzero⟩ := h₁ φ hφ hs
  obtain ⟨B, hB, hnonzero⟩ := h₃ φ hφ hs
  obtain ⟨D, hD⟩ := (isCompact_Icc (α := ℝ) (a := -2) (b := 2)).exists_bound_of_continuousOn
    (f := ψ) hψ.continuousOn
  let M : ℝ := max 0 D
  have hM : 0 ≤ M := le_max_left _ _
  have hb : ∀ s, |ψ s| ≤ M := by
    intro s
    by_cases h : 2 < |s|
    · simpa [hψs s h] using hM
    · have hs' : s ∈ Set.Icc (-2 : ℝ) 2 := abs_le.mp (le_of_not_gt h)
      have hh : |ψ s| ≤ D := by simpa only [Real.norm_eq_abs] using hD s hs'
      exact hh.trans (le_max_right 0 D)
  refine ⟨A + B + 2 * M, by linarith, ?_⟩
  intro N hN z hz τ
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hfactor : 0 ≤ N / ‖z‖ := by positivity
  have enlarge : ∀ T : ℝ, T ≤ A + B + 2 * M →
      T * N / ‖z‖ ≤ (A + B + 2 * M) * N / ‖z‖ := by
    intro T hT
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hT hfactor
  constructor
  · by_cases ht : τ = 0
    · subst τ
      exact (hzero N hN z hz).trans (enlarge A (by linarith))
    · exact (hnonzero N hN z hz τ ht).trans (enlarge B (by linarith))
  · intro ht
    calc
      _ ≤ ‖kernel φ N z τ‖ + ‖leading ψ N ‖z‖ τ‖ := norm_sub_le _ _
      _ ≤ B * N / ‖z‖ + (2 * M) * N / ‖z‖ :=
        add_le_add (hnonzero N hN z hz τ ht) (leading_bound hM hb hψs hN hr ht)
      _ = (B + 2 * M) * N / ‖z‖ := by ring
      _ ≤ _ := enlarge _ (by linarith)

end OMA.R_mo_441816_R1
