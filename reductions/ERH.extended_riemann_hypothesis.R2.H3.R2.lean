import OMAReductions.R_ERH_extended_riemann_hypothesis_R2
import Mathlib

/-!
# Reciprocal Continuation Across the Critical Line via Entire Regularization and Zero-Free Bridge

Reduces `ERH.extended_riemann_hypothesis.R2.H3` (existence of a holomorphic reciprocal `F` of
`dedekindZeta K` on a connected open domain `U ⊆ {1}ᶜ` joining `2` to any off-line critical-strip
point `s`) to two canonical analytic properties of the regularized Dedekind zeta function
`(z - 1) * ζ_K(z)` for non-cyclotomic number fields of degree `> 2`:

- `H1` (Entire continuation): there exists an entire function `Φ : ℂ → ℂ` agreeing with
  `(z - 1) * NumberField.dedekindZeta K z` on `{z | 1 < z.re}`.
- `H2` (Off-line non-vanishing and critical-line bridge): `Φ z ≠ 0` for all `z` with `0 < z.re`
  and `z.re ≠ 1 / 2`, and `Φ` does not vanish identically on the critical line `Re(z) = 1 / 2`.

In `main`, we pick `t₀ : ℝ` with `Φ (1 / 2 + t₀ * I) ≠ 0` and an open ball `B` around
`1 / 2 + t₀ * I` of radius `δ ∈ (0, 1 / 4)` where `Φ ≠ 0`. We build an explicit open connected
domain `U = U_R ∪ B ∪ U_L ⊆ {1}ᶜ` bridging the punctured right half-plane `U_R = {1/2 < Re} \ {1}`
and the left half-strip `U_L = {0 < Re < 1/2}` through `B`, and set `F z := (z - 1) / Φ z`.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R2

open NumberField Complex Metric Filter Set Topology

private lemma convex_comb_gt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : c < x) (hy : c < y) : c < a * x + b * y := by
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    subst ha0 hb1; simpa using hy
  · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * c < a * x := mul_lt_mul_of_pos_left hx hpos
    have h2 : b * c ≤ b * y := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : (a + b) * c = c := by rw [hab, one_mul]
    linarith

private lemma convex_comb_lt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    subst ha0 hb1; simpa using hy
  · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * x < a * c := mul_lt_mul_of_pos_left hx hpos
    have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : (a + b) * c = c := by rw [hab, one_mul]
    linarith

private lemma isPreconnected_right_punctured :
    IsPreconnected {z : ℂ | (1 / 2 : ℝ) < z.re ∧ z ≠ 1} := by
  let S₁ : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < z.re ∧ z.re < 1}
  let S₂ : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < z.re ∧ 0 < z.im}
  let S₃ : Set ℂ := {z : ℂ | 1 < z.re}
  let S₄ : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < z.re ∧ z.im < 0}
  have hS₁ : Convex ℝ S₁ := by
    intro x hx y hy a b ha hb hab
    simp only [S₁, mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    exact ⟨convex_comb_gt ha hb hab hx.1 hy.1, convex_comb_lt ha hb hab hx.2 hy.2⟩
  have hS₂ : Convex ℝ S₂ := by
    intro x hx y hy a b ha hb hab
    simp only [S₂, mem_ofPred_eq, add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im,
      zero_mul, sub_zero, add_zero] at hx hy ⊢
    exact ⟨convex_comb_gt ha hb hab hx.1 hy.1, convex_comb_gt ha hb hab hx.2 hy.2⟩
  have hS₃ : Convex ℝ S₃ := by
    intro x hx y hy a b ha hb hab
    simp only [S₃, mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    exact convex_comb_gt ha hb hab hx hy
  have hS₄ : Convex ℝ S₄ := by
    intro x hx y hy a b ha hb hab
    simp only [S₄, mem_ofPred_eq, add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im,
      zero_mul, sub_zero, add_zero] at hx hy ⊢
    exact ⟨convex_comb_gt ha hb hab hx.1 hy.1, convex_comb_lt ha hb hab hx.2 hy.2⟩
  have h12 : IsPreconnected (S₁ ∪ S₂) :=
    hS₁.isPreconnected.union ((3 / 4 : ℂ) + I)
      (by simp [S₁]; norm_num) (by simp [S₂]; norm_num) hS₂.isPreconnected
  have h123 : IsPreconnected ((S₁ ∪ S₂) ∪ S₃) :=
    h12.union ((2 : ℂ) + I)
      (Or.inr (by simp [S₂]; norm_num)) (by simp [S₃]) hS₃.isPreconnected
  have h1234 : IsPreconnected (((S₁ ∪ S₂) ∪ S₃) ∪ S₄) :=
    h123.union ((2 : ℂ) - I)
      (Or.inr (by simp [S₃])) (by simp [S₄]; norm_num) hS₄.isPreconnected
  have heq : (((S₁ ∪ S₂) ∪ S₃) ∪ S₄) = {z : ℂ | (1 / 2 : ℝ) < z.re ∧ z ≠ 1} := by
    ext z
    simp only [S₁, S₂, S₃, S₄, mem_union, mem_ofPred_eq]
    constructor
    · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | h1) | ⟨h1, h2⟩)
      · refine ⟨h1, fun h => ?_⟩; rw [h] at h2; norm_num at h2
      · refine ⟨h1, fun h => ?_⟩; rw [h] at h2; simp at h2
      · refine ⟨by linarith, fun h => ?_⟩; rw [h] at h1; norm_num at h1
      · refine ⟨h1, fun h => ?_⟩; rw [h] at h2; simp at h2
    · rintro ⟨hre, hne⟩
      rcases lt_trichotomy z.re 1 with hlt | hre1 | hgt
      · exact Or.inl (Or.inl (Or.inl ⟨hre, hlt⟩))
      · rcases lt_trichotomy z.im 0 with him_lt | him0 | him_gt
        · exact Or.inr ⟨hre, him_lt⟩
        · exfalso
          apply hne
          exact Complex.ext hre1 him0
        · exact Or.inl (Or.inl (Or.inr ⟨hre, him_gt⟩))
      · exact Or.inl (Or.inr hgt)
  rwa [← heq]

/-- H1: Entire continuation of the regularized Dedekind zeta function `(z - 1) * ζ_K(z)`
for non-cyclotomic number fields of degree `> 2`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 < Module.finrank ℚ K →
    (∀ n : ℕ, 0 < n → ¬ IsCyclotomicExtension {n} ℚ K) →
    ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧
      ∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * NumberField.dedekindZeta K z

/-- H2: Off-line non-vanishing on `{z | 0 < z.re ∧ z.re ≠ 1 / 2}` and existence of a
non-vanishing bridge point on the critical line `Re(z) = 1 / 2`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 < Module.finrank ℚ K →
    (∀ n : ℕ, 0 < n → ¬ IsCyclotomicExtension {n} ℚ K) →
    ∀ Φ : ℂ → ℂ, Differentiable ℂ Φ →
      (∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * NumberField.dedekindZeta K z) →
      (∀ z : ℂ, 0 < z.re → z.re ≠ 1 / 2 → Φ z ≠ 0) ∧
      ∃ t₀ : ℝ, Φ ((1 / 2 : ℂ) + (t₀ : ℂ) * I) ≠ 0

theorem main :
    H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2.H3 := by
  intro h1 h2 K _ _ hdeg hncyc s hs0 hs1 hs_half
  obtain ⟨Φ, hΦ_diff, hΦ_eq⟩ := h1 K hdeg hncyc
  obtain ⟨hΦ_off, t₀, hΦ_bridge⟩ := h2 K hdeg hncyc Φ hΦ_diff hΦ_eq
  set c : ℂ := (1 / 2 : ℂ) + (t₀ : ℂ) * I
  have hopen_nz : IsOpen {z : ℂ | Φ z ≠ 0} :=
    isOpen_ne_fun hΦ_diff.continuous continuous_const
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_nz c hΦ_bridge
  set δ : ℝ := min r (1 / 4 : ℝ)
  have hδ_pos : 0 < δ := lt_min hr_pos (by norm_num)
  have hδ_le_r : δ ≤ r := min_le_left _ _
  have hδ_le_q : δ ≤ 1 / 4 := min_le_right _ _
  set U_R : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < z.re ∧ z ≠ 1}
  set U_L : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < (1 / 2 : ℝ)}
  set B : Set ℂ := Metric.ball c δ
  set U : Set ℂ := (U_R ∪ B) ∪ U_L
  set F : ℂ → ℂ := fun z => (z - 1) / Φ z
  have hU_open : IsOpen U := by
    have hR : IsOpen U_R :=
      (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
    have hL : IsOpen U_L :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    exact (hR.union Metric.isOpen_ball).union hL
  have hUL_conn : IsPreconnected U_L := by
    have hconv : Convex ℝ U_L := by
      intro x hx y hy a b ha hb hab
      simp only [U_L, mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hx hy ⊢
      exact ⟨convex_comb_gt ha hb hab hx.1 hy.1, convex_comb_lt ha hb hab hx.2 hy.2⟩
    exact hconv.isPreconnected
  have hB_conn : IsPreconnected B := (convex_ball c δ).isPreconnected
  have hU_conn : IsPreconnected U := by
    set wR : ℂ := c + ((δ / 2 : ℝ) : ℂ)
    set wL : ℂ := c - ((δ / 2 : ℝ) : ℂ)
    have hwR_B : wR ∈ B := by
      simp only [B, Metric.mem_ball, dist_eq_norm, wR, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith : 0 < δ / 2)]
      linarith
    have hwR_R : wR ∈ U_R := by
      refine ⟨by simp [wR, c]; linarith, fun h => ?_⟩
      have hre := congrArg Complex.re h
      simp [wR, c] at hre
      linarith
    have hwL_B : wL ∈ B := by
      simp only [B, Metric.mem_ball, dist_eq_norm, wL, sub_sub_cancel_left, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < δ / 2)]
      linarith
    have hwL_L : wL ∈ U_L := by
      simp only [U_L, mem_ofPred_eq, wL, c]
      constructor <;> simp <;> linarith
    have hRB : IsPreconnected (U_R ∪ B) :=
      isPreconnected_right_punctured.union wR hwR_R hwR_B hB_conn
    exact hRB.union wL (Or.inr hwL_B) hwL_L hUL_conn
  have hU_sub : U ⊆ ({1}ᶜ : Set ℂ) := by
    intro z hz h1z
    rw [mem_singleton_iff] at h1z
    subst h1z
    rcases hz with (hR | hB) | hL
    · exact hR.2 rfl
    · rw [Metric.mem_ball, dist_eq_norm] at hB
      have hre : |(1 - c).re| ≤ ‖(1 : ℂ) - c‖ := Complex.abs_re_le_norm (1 - c)
      have hval : (1 - c).re = 1 / 2 := by simp [c]; norm_num
      rw [hval] at hre
      have habs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      linarith
    · simp only [U_L, mem_ofPred_eq, one_re] at hL
      linarith
  have h2_mem : (2 : ℂ) ∈ U := Or.inl (Or.inl ⟨by norm_num, by norm_num⟩)
  have hs_mem : s ∈ U := by
    rcases lt_or_gt_of_ne hs_half with hlt | hgt
    · exact Or.inr ⟨hs0, hlt⟩
    · refine Or.inl (Or.inl ⟨hgt, fun h => ?_⟩)
      rw [h] at hs1
      norm_num at hs1
  have hΦ_nz_U : ∀ z ∈ U, Φ z ≠ 0 := by
    intro z hz
    rcases hz with (hR | hB) | hL
    · exact hΦ_off z (by linarith [hR.1]) (by linarith [hR.1])
    · exact hr_sub (Metric.ball_subset_ball hδ_le_r hB)
    · exact hΦ_off z hL.1 (by linarith [hL.2])
  have hF_diff : DifferentiableOn ℂ F U := fun z hz =>
    ((differentiableAt_id.sub (differentiableAt_const 1)).div (hΦ_diff z) (hΦ_nz_U z hz)).differentiableWithinAt
  have hprod : ∀ᶠ w in 𝓝 (2 : ℂ), NumberField.dedekindZeta K w * F w = 1 := by
    have hnhds : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hnhds] with w hw
    have hw_nz : Φ w ≠ 0 := hΦ_off w (by linarith) (by linarith)
    have heq := hΦ_eq w hw
    change NumberField.dedekindZeta K w * ((w - 1) / Φ w) = 1
    rw [mul_div_assoc', mul_comm (NumberField.dedekindZeta K w) (w - 1), ← heq, div_self hw_nz]
  exact ⟨U, F, hU_open, hU_conn, hU_sub, h2_mem, hs_mem, hF_diff, hprod⟩

end OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R2
