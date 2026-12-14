import OMAStatements.S_mo_390702

/-!
# Proof of OMA.S_mo_390702.main

We construct explicit enumerations and coefficients for both parts:
1. Q1: We place pairs `(q_m, r_m)` inside `(0, 1/2)` with `r_m - q_m = 2^(-(2m+4))` and
   coefficients `± 1/(m+1)` at indices `3m, 3m+1`, and enumerate all remaining positive
   rationals at `3m+2` with rapidly decaying coefficients `((m+2)^⌈q⌉ * 2^m)⁻¹`.
2. Q2: In block `m`, we place `M_m = 3^(2m+3) * 2^(m+1)` pairs `(q_{m,j}, q_{m,j}+1)`
   with `q_{m,j} ∈ (2m+2, 2m+2 + 2^(-(m+2)))` and coefficients `1/M_m` and `-1/(3 M_m)`,
   followed by one remaining positive rational with coefficient `((m+3)^⌈q⌉ * 2^m)⁻¹`.
-/

open Filter Topology Finset MeasureTheory
open OMA.S_mo_390702

namespace MO390702Proof

noncomputable section

-- ============================================================================
-- General helpers: enumerations and complex power bounds
-- ============================================================================

noncomputable def equivNatOfCountableInfinite (α : Type) [Countable α] [Infinite α] : ℕ ≃ α := by
  have h1 : Cardinal.mk ℕ = Cardinal.aleph0 := Cardinal.mk_nat
  have h2 : Cardinal.mk α = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 α
  exact (Cardinal.eq.mp (h1.trans h2.symm)).some

lemma slitPlane_ne_zero {z : ℂ} (hz : z ∈ Complex.slitPlane) : z ≠ 0 := by
  intro h
  subst h
  simp [Complex.slitPlane] at hz

lemma norm_cpow_real {z : ℂ} (hz : z ≠ 0) (r : ℝ) :
    ‖z ^ (r : ℂ)‖ = ‖z‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
  congr 1
  simp [Complex.log_re, mul_comm]

lemma norm_exp_sub_one_le (w : ℂ) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  let g : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * w)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (Complex.exp ((t : ℂ) * w) * w) (Set.Icc 0 1) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    exact ((Complex.hasDerivAt_exp ((t : ℂ) * w)).comp t h1).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖Complex.exp ((t : ℂ) * w) * w‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : ((t : ℂ) * w).re ≤ ‖w‖ := by
      calc ((t : ℂ) * w).re
          ≤ ‖(t : ℂ) * w‖ := Complex.re_le_norm _
        _ = |t| * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ = t * ‖w‖ := by rw [abs_of_nonneg ht.1]
        _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (le_of_lt ht.2) (norm_nonneg w)
        _ = ‖w‖ := one_mul _
    rw [mul_comm (Real.exp ((t : ℂ) * w).re) ‖w‖]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg w)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1 (by norm_num)
  simpa [g] using hmv

lemma norm_cpow_real_sub_one_le {z : ℂ} (hz : z ≠ 0) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ‖z ^ (δ : ℂ) - 1‖ ≤ (‖Complex.log z‖ * Real.exp ‖Complex.log z‖) * δ := by
  rw [Complex.cpow_def_of_ne_zero hz]
  calc ‖Complex.exp (Complex.log z * (δ : ℂ)) - 1‖
      ≤ ‖Complex.log z * (δ : ℂ)‖ * Real.exp ‖Complex.log z * (δ : ℂ)‖ :=
        norm_exp_sub_one_le _
    _ = (‖Complex.log z‖ * δ) * Real.exp (‖Complex.log z‖ * δ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ0]
    _ ≤ (‖Complex.log z‖ * δ) * Real.exp (‖Complex.log z‖ * 1) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (mul_nonneg (norm_nonneg _) hδ0)
        exact mul_le_mul_of_nonneg_left hδ1 (norm_nonneg _)
    _ = (‖Complex.log z‖ * Real.exp ‖Complex.log z‖) * δ := by
        rw [mul_one]; ring

lemma rpow_le_max_one {r : ℝ} (hr0 : 0 < r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    r ^ q ≤ max 1 r := by
  rcases le_or_gt r 1 with hr1 | hr1
  · exact (Real.rpow_le_one hr0.le hr1 hq0).trans (le_max_left 1 r)
  · calc r ^ q ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1.le hq1
      _ = r := Real.rpow_one r
      _ ≤ max 1 r := le_max_right 1 r

lemma min_one_le_rpow {r : ℝ} (hr0 : 0 < r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    min 1 r ≤ r ^ q := by
  rcases le_or_gt r 1 with hr1 | hr1
  · calc min 1 r ≤ r := min_le_right 1 r
      _ = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      _ ≤ r ^ q := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hq1
  · exact (min_le_left 1 r).trans (Real.one_le_rpow hr1.le hq0)

lemma inv_ceil_pow_mul_rpow_le {r : ℝ} (hr0 : 0 < r) {m : ℕ} (hm : r ≤ (m + 2 : ℝ))
    {q : ℚ} (hq0 : 0 < q) :
    ((m + 2 : ℝ) ^ (Nat.ceil (q : ℝ)) * (2 : ℝ) ^ m)⁻¹ * r ^ (q : ℝ) ≤ (2⁻¹ : ℝ) ^ m := by
  have hm2 : (1 : ℝ) ≤ (m + 2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
  have hceil : (q : ℝ) ≤ (Nat.ceil (q : ℝ) : ℝ) := Nat.le_ceil _
  have hr_pow : r ^ (q : ℝ) ≤ (m + 2 : ℝ) ^ (Nat.ceil (q : ℝ)) := by
    rcases le_or_gt r 1 with hr1 | hr1
    · calc r ^ (q : ℝ) ≤ 1 := Real.rpow_le_one hr0.le hr1 (by exact_mod_cast hq0.le)
        _ ≤ (m + 2 : ℝ) ^ (Nat.ceil (q : ℝ)) := one_le_pow₀ hm2
    · calc r ^ (q : ℝ) ≤ r ^ (Nat.ceil (q : ℝ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hr1.le hceil
        _ = r ^ (Nat.ceil (q : ℝ)) := Real.rpow_natCast r _
        _ ≤ (m + 2 : ℝ) ^ (Nat.ceil (q : ℝ)) :=
            pow_le_pow_left₀ hr0.le hm _
  have hden_pos : 0 < (m + 2 : ℝ) ^ (Nat.ceil (q : ℝ)) := pow_pos (by positivity) _
  rw [mul_inv, mul_comm ((m + 2 : ℝ) ^ (Nat.ceil (q : ℝ)))⁻¹ _, mul_assoc]
  calc ((2 : ℝ) ^ m)⁻¹ * (((m + 2 : ℝ) ^ (Nat.ceil (q : ℝ)))⁻¹ * r ^ (q : ℝ))
      ≤ ((2 : ℝ) ^ m)⁻¹ * (((m + 2 : ℝ) ^ (Nat.ceil (q : ℝ)))⁻¹ * (m + 2 : ℝ) ^ (Nat.ceil (q : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_pow (inv_nonneg.mpr hden_pos.le)) ?_
        positivity
    _ = ((2 : ℝ) ^ m)⁻¹ * 1 := by rw [inv_mul_cancel₀ hden_pos.ne']
    _ = (2⁻¹ : ℝ) ^ m := by rw [mul_one, inv_pow]

-- ============================================================================
-- Part 1 (Q1)
-- ============================================================================

def q1_q (m : ℕ) : PositiveRat :=
  ⟨1 / (2 : ℚ) ^ (m + 2), by positivity⟩

def q1_r (m : ℕ) : PositiveRat :=
  ⟨1 / (2 : ℚ) ^ (m + 2) + 1 / (2 : ℚ) ^ (2 * m + 4), by positivity⟩

lemma q1_q_lt_r (m : ℕ) : (q1_q m).1 < (q1_r m).1 := by
  simp only [q1_q, q1_r]
  have : (0 : ℚ) < 1 / (2 : ℚ) ^ (2 * m + 4) := by positivity
  linarith

lemma q1_r_succ_lt_q (m : ℕ) : (q1_r (m + 1)).1 < (q1_q m).1 := by
  simp only [q1_q, q1_r]
  have hpow1 : (2 : ℚ) ^ (m + 4) ≤ (2 : ℚ) ^ (2 * (m + 1) + 4) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : 1 / (2 : ℚ) ^ (2 * (m + 1) + 4) ≤ 1 / (2 : ℚ) ^ (m + 4) :=
    one_div_le_one_div_of_le (by positivity) hpow1
  have h2 : (2 : ℚ) ^ ((m + 1) + 2) = 2 * (2 : ℚ) ^ (m + 2) := by
    rw [show (m + 1) + 2 = (m + 2) + 1 by omega, pow_succ']
  have h3 : (2 : ℚ) ^ (m + 4) = 4 * (2 : ℚ) ^ (m + 2) := by
    rw [show m + 4 = (m + 2) + 2 by omega, pow_add]
    ring
  have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ (m + 2) := by positivity
  have h4 : 1 / (2 : ℚ) ^ ((m + 1) + 2) = (1 / 2) * (1 / (2 : ℚ) ^ (m + 2)) := by
    rw [h2]; ring
  have h5 : 1 / (2 : ℚ) ^ (m + 4) = (1 / 4) * (1 / (2 : ℚ) ^ (m + 2)) := by
    rw [h3]; ring
  linarith

lemma q1_r_lt_half (m : ℕ) : (q1_r m).1 < 1 / 2 := by
  induction m with
  | zero =>
    simp only [q1_r]
    norm_num
  | succ m ih =>
    have hq : (q1_q m).1 < (q1_r m).1 := q1_q_lt_r m
    have hr : (q1_r (m + 1)).1 < (q1_q m).1 := q1_r_succ_lt_q m
    linarith

lemma q1_q_le_one (m : ℕ) : ((q1_q m).1 : ℝ) ≤ 1 := by
  have hq : (q1_q m).1 < (q1_r m).1 := q1_q_lt_r m
  have hr : (q1_r m).1 < 1 / 2 := q1_r_lt_half m
  have : (q1_q m).1 ≤ 1 := by linarith
  exact_mod_cast this

lemma q1_r_sub_q (m : ℕ) : ((q1_r m).1 : ℝ) - ((q1_q m).1 : ℝ) = (4⁻¹ : ℝ) ^ (m + 2) := by
  simp only [q1_q, q1_r]
  push_cast
  have h : (2 : ℝ) ^ (2 * m + 4) = (4 : ℝ) ^ (m + 2) := by
    have : (2 * m + 4) = 2 * (m + 2) := by omega
    rw [this, pow_mul]
    norm_num
  rw [h, add_sub_cancel_left, one_div, inv_pow]

lemma q1_strictAnti_q : StrictAnti (fun m => (q1_q m).1) := by
  refine strictAnti_nat_of_succ_lt ?_
  intro m
  exact (q1_q_lt_r (m + 1)).trans (q1_r_succ_lt_q m)

lemma q1_strictAnti_r : StrictAnti (fun m => (q1_r m).1) := by
  refine strictAnti_nat_of_succ_lt ?_
  intro m
  exact (q1_r_succ_lt_q m).trans (q1_q_lt_r m)

lemma q1_q_ne_r (m₁ m₂ : ℕ) : q1_q m₁ ≠ q1_r m₂ := by
  intro h
  have hval : (q1_q m₁).1 = (q1_r m₂).1 := congrArg Subtype.val h
  rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · have hstep : (q1_r m₂).1 < (q1_q m₁).1 := by
      have h1 : (q1_r m₂).1 ≤ (q1_r (m₁ + 1)).1 :=
        q1_strictAnti_r.antitone (by omega)
      exact lt_of_le_of_lt h1 (q1_r_succ_lt_q m₁)
    linarith
  · subst heq
    exact absurd hval (ne_of_lt (q1_q_lt_r m₁))
  · have h1 : (q1_q m₁).1 < (q1_q m₂).1 := q1_strictAnti_q hgt
    have h2 : (q1_q m₂).1 < (q1_r m₂).1 := q1_q_lt_r m₂
    linarith

def q1_Used : Set PositiveRat :=
  {x | ∃ m : ℕ, x = q1_q m ∨ x = q1_r m}

instance q1_infinite_compl : Infinite {x : PositiveRat // x ∉ q1_Used} := by
  let emb : ℕ → {x : PositiveRat // x ∉ q1_Used} := fun n =>
    ⟨⟨(n + 1 : ℚ), by positivity⟩, by
      rintro ⟨m, hm | hm⟩
      · have hval : (n + 1 : ℚ) = (q1_q m).1 := congrArg Subtype.val hm
        have h1 : (q1_q m).1 < (q1_r m).1 := q1_q_lt_r m
        have h2 : (q1_r m).1 < 1 / 2 := q1_r_lt_half m
        have h3 : (1 : ℚ) ≤ (n + 1 : ℚ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
        linarith
      · have hval : (n + 1 : ℚ) = (q1_r m).1 := congrArg Subtype.val hm
        have h2 : (q1_r m).1 < 1 / 2 := q1_r_lt_half m
        have h3 : (1 : ℚ) ≤ (n + 1 : ℚ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
        linarith⟩
  refine Infinite.of_injective emb ?_
  intro a b hab
  have hval : (a + 1 : ℚ) = (b + 1 : ℚ) := congrArg (fun x => x.1.1) hab
  have hq : (a : ℚ) = (b : ℚ) := by linarith
  exact_mod_cast hq

noncomputable def q1_rem : ℕ ≃ {x : PositiveRat // x ∉ q1_Used} :=
  equivNatOfCountableInfinite _

noncomputable def q1_fFun (n : ℕ) : PositiveRat :=
  if n % 3 = 0 then q1_q (n / 3)
  else if n % 3 = 1 then q1_r (n / 3)
  else (q1_rem (n / 3)).1

lemma q1_fFun_bijective : Function.Bijective q1_fFun := by
  constructor
  · intro a b hab
    have hqa : ∀ m, q1_q m ∈ q1_Used := fun m => ⟨m, Or.inl rfl⟩
    have hra : ∀ m, q1_r m ∈ q1_Used := fun m => ⟨m, Or.inr rfl⟩
    by_cases ha0 : a % 3 = 0 <;> by_cases hb0 : b % 3 = 0
    · simp only [q1_fFun, ha0, hb0, ↓reduceIte] at hab
      have hm : a / 3 = b / 3 := q1_strictAnti_q.injective (congrArg Subtype.val hab)
      omega
    · by_cases hb1 : b % 3 = 1
      · simp only [q1_fFun, ha0, hb1, ↓reduceIte] at hab
        exact False.elim (q1_q_ne_r (a / 3) (b / 3) hab)
      · simp only [q1_fFun, ha0, hb0, hb1, ↓reduceIte] at hab
        exact False.elim ((q1_rem (b / 3)).2 (hab ▸ hqa (a / 3)))
    · by_cases ha1 : a % 3 = 1
      · simp only [q1_fFun, ha1, hb0, ↓reduceIte] at hab
        exact False.elim (q1_q_ne_r (b / 3) (a / 3) hab.symm)
      · simp only [q1_fFun, ha0, ha1, hb0, ↓reduceIte] at hab
        exact False.elim ((q1_rem (a / 3)).2 (hab.symm ▸ hqa (b / 3)))
    · by_cases ha1 : a % 3 = 1 <;> by_cases hb1 : b % 3 = 1
      · simp only [q1_fFun, ha1, hb1, ↓reduceIte] at hab
        have hm : a / 3 = b / 3 := q1_strictAnti_r.injective (congrArg Subtype.val hab)
        omega
      · simp only [q1_fFun, ha1, hb0, hb1, ↓reduceIte] at hab
        exact False.elim ((q1_rem (b / 3)).2 (hab ▸ hra (a / 3)))
      · simp only [q1_fFun, ha0, ha1, hb1, ↓reduceIte] at hab
        exact False.elim ((q1_rem (a / 3)).2 (hab.symm ▸ hra (b / 3)))
      · simp only [q1_fFun, ha0, ha1, hb0, hb1, ↓reduceIte] at hab
        have hm : a / 3 = b / 3 := q1_rem.injective (Subtype.ext hab)
        omega
  · intro y
    by_cases hy : y ∈ q1_Used
    · rcases hy with ⟨m, rfl | rfl⟩
      · refine ⟨3 * m, ?_⟩
        simp [q1_fFun]
      · refine ⟨3 * m + 1, ?_⟩
        simp only [q1_fFun]
        have hmod : (3 * m + 1) % 3 = 1 := by omega
        have hdiv : (3 * m + 1) / 3 = m := by omega
        simp [hmod, hdiv]
    · obtain ⟨m, hm⟩ := q1_rem.surjective ⟨y, hy⟩
      refine ⟨3 * m + 2, ?_⟩
      simp only [q1_fFun]
      have hmod : (3 * m + 2) % 3 = 2 := by omega
      have hdiv : (3 * m + 2) / 3 = m := by omega
      simp [hmod, hdiv, hm]

noncomputable def q1_f : ℕ ≃ PositiveRat :=
  Equiv.ofBijective q1_fFun q1_fFun_bijective

lemma q1_f_0 (m : ℕ) : q1_f (3 * m) = q1_q m := by
  simp [q1_f, q1_fFun]

lemma q1_f_1 (m : ℕ) : q1_f (3 * m + 1) = q1_r m := by
  simp only [q1_f, Equiv.ofBijective_apply, q1_fFun]
  have hmod : (3 * m + 1) % 3 = 1 := by omega
  have hdiv : (3 * m + 1) / 3 = m := by omega
  simp [hmod, hdiv]

lemma q1_f_2 (m : ℕ) : q1_f (3 * m + 2) = (q1_rem m).1 := by
  simp only [q1_f, Equiv.ofBijective_apply, q1_fFun]
  have hmod : (3 * m + 2) % 3 = 2 := by omega
  have hdiv : (3 * m + 2) / 3 = m := by omega
  simp [hmod, hdiv]

noncomputable def q1_c (n : ℕ) : ℂ :=
  let m := n / 3
  if n % 3 = 0 then ((1 / (m + 1 : ℝ) : ℝ) : ℂ)
  else if n % 3 = 1 then ((- (1 / (m + 1 : ℝ)) : ℝ) : ℂ)
  else (((((m + 2 : ℝ) ^ (Nat.ceil ((q1_rem m).1.1 : ℝ)) * (2 : ℝ) ^ m)⁻¹ : ℝ)) : ℂ)

lemma sum_range_three_mul (g : ℕ → ℂ) (K : ℕ) :
    ∑ n ∈ range (3 * K), g n = ∑ m ∈ range K, (g (3 * m) + g (3 * m + 1) + g (3 * m + 2)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

lemma q1_converges (z : ℂ) (hz : z ∈ Complex.slitPlane) :
    ∃ L : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ range N, term q1_f q1_c z n) atTop (𝓝 L) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  let g : ℕ → ℂ := term q1_f q1_c z
  let pair : ℕ → ℂ := fun m => g (3 * m) + g (3 * m + 1)
  let remt : ℕ → ℂ := fun m => g (3 * m + 2)
  have hpair_sum : Summable pair := by
    let C := max 1 ‖z‖ * (‖Complex.log z‖ * Real.exp ‖Complex.log z‖)
    refine Summable.of_norm_bounded (g := fun m : ℕ => C * (4⁻¹ : ℝ) ^ (m + 2)) ?_ ?_
    · refine Summable.mul_left C ?_
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (fun a b h => by omega)
    · intro m
      have h0 : g (3 * m) = ((1 / (m + 1 : ℝ) : ℝ) : ℂ) * z ^ (((q1_q m).1 : ℝ) : ℂ) := by
        simp [g, term, q1_f_0, q1_c]
      have h1 : g (3 * m + 1) = ((- (1 / (m + 1 : ℝ)) : ℝ) : ℂ) * z ^ (((q1_r m).1 : ℝ) : ℂ) := by
        have hm1 : (3 * m + 1) % 3 = 1 := by omega
        have hd1 : (3 * m + 1) / 3 = m := by omega
        simp [g, term, q1_f_1, q1_c, hm1, hd1]
      have hdiff : pair m = ((- (1 / (m + 1 : ℝ)) : ℝ) : ℂ) * z ^ (((q1_q m).1 : ℝ) : ℂ) *
          (z ^ ((((q1_r m).1 : ℝ) - ((q1_q m).1 : ℝ) : ℝ) : ℂ) - 1) := by
        simp only [pair, h0, h1]
        have hadd : z ^ (((q1_r m).1 : ℝ) : ℂ) =
            z ^ (((q1_q m).1 : ℝ) : ℂ) * z ^ ((((q1_r m).1 : ℝ) - ((q1_q m).1 : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.cpow_add _ _ hz0]
          congr 1
          norm_cast
          ring
        rw [hadd]
        push_cast
        ring
      rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by positivity)]
      have hqnorm : ‖z ^ (((q1_q m).1 : ℝ) : ℂ)‖ ≤ max 1 ‖z‖ := by
        rw [norm_cpow_real hz0]
        exact rpow_le_max_one (norm_pos_iff.mpr hz0) (by exact_mod_cast (q1_q m).2.le) (q1_q_le_one m)
      have hsub_eq : ((q1_r m).1 : ℝ) - ((q1_q m).1 : ℝ) = (4⁻¹ : ℝ) ^ (m + 2) := q1_r_sub_q m
      have hd0 : 0 ≤ (4⁻¹ : ℝ) ^ (m + 2) := by positivity
      have hd1 : (4⁻¹ : ℝ) ^ (m + 2) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      have hdnorm : ‖z ^ ((((q1_r m).1 : ℝ) - ((q1_q m).1 : ℝ) : ℝ) : ℂ) - 1‖ ≤
          (‖Complex.log z‖ * Real.exp ‖Complex.log z‖) * (4⁻¹ : ℝ) ^ (m + 2) := by
        rw [hsub_eq]
        exact norm_cpow_real_sub_one_le hz0 hd0 hd1
      have h1m : (1 / (m + 1 : ℝ)) ≤ 1 := by
        rw [one_div]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m + 1))
      calc (1 / (m + 1 : ℝ)) * ‖z ^ (((q1_q m).1 : ℝ) : ℂ)‖ *
              ‖z ^ ((((q1_r m).1 : ℝ) - ((q1_q m).1 : ℝ) : ℝ) : ℂ) - 1‖
          ≤ 1 * max 1 ‖z‖ * ((‖Complex.log z‖ * Real.exp ‖Complex.log z‖) * (4⁻¹ : ℝ) ^ (m + 2)) := by
            refine mul_le_mul (mul_le_mul h1m hqnorm (norm_nonneg _) (by positivity))
              hdnorm (norm_nonneg _) (by positivity)
        _ = C * (4⁻¹ : ℝ) ^ (m + 2) := by simp [C]; ring
  have hrem_sum : Summable remt := by
    let N0 := Nat.ceil ‖z‖
    refine (summable_nat_add_iff N0).mp ?_
    refine Summable.of_norm_bounded (g := fun m : ℕ => (2⁻¹ : ℝ) ^ (m + N0)) ?_ ?_
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (fun a b h => by omega)
    · intro k
      let m := k + N0
      have hd2 : (3 * m + 2) / 3 = m := by omega
      have hterm : remt m =
          (((((m + 2 : ℝ) ^ (Nat.ceil ((q1_rem m).1.1 : ℝ)) * (2 : ℝ) ^ m)⁻¹ : ℝ)) : ℂ) *
            z ^ (((q1_rem m).1.1 : ℝ) : ℂ) := by
        simp [remt, g, term, q1_f_2, q1_c, hd2]
      rw [hterm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        norm_cpow_real hz0]
      have hz_le : ‖z‖ ≤ (m + 2 : ℝ) := by
        have h1 : ‖z‖ ≤ (N0 : ℝ) := Nat.le_ceil _
        have h2 : (N0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N0 ≤ m + 2)
        push_cast at h2
        exact h1.trans h2
      exact inv_ceil_pow_mul_rpow_le (norm_pos_iff.mpr hz0) hz_le (q1_rem m).1.2
  have hblock_sum : Summable (fun m => pair m + remt m) := hpair_sum.add hrem_sum
  have hblock_tend : Tendsto (fun K : ℕ => ∑ m ∈ range K, (pair m + remt m))
      atTop (𝓝 (∑' m, (pair m + remt m))) := hblock_sum.hasSum.tendsto_sum_nat
  have hdiv_tend : Tendsto (fun N : ℕ => N / 3) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨3 * K, fun n hn => ?_⟩
    exact Nat.le_div_iff_mul_le (by decide) |>.mpr (by linarith)
  have hmain_tend : Tendsto (fun N : ℕ => ∑ m ∈ range (N / 3), (pair m + remt m))
      atTop (𝓝 (∑' m, (pair m + remt m))) := hblock_tend.comp hdiv_tend
  have h0_tend : Tendsto (fun K : ℕ => g (3 * K)) atTop (𝓝 0) := by
    have hb : ∀ K : ℕ, ‖g (3 * K)‖ ≤ max 1 ‖z‖ * (1 / (K + 1 : ℝ)) := by
      intro K
      have h0 : g (3 * K) = ((1 / (K + 1 : ℝ) : ℝ) : ℂ) * z ^ (((q1_q K).1 : ℝ) : ℂ) := by
        simp [g, term, q1_f_0, q1_c]
      rw [h0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        norm_cpow_real hz0, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (rpow_le_max_one (norm_pos_iff.mpr hz0) (by exact_mod_cast (q1_q K).2.le) (q1_q_le_one K))
        (by positivity)
    have hinv : Tendsto (fun K : ℕ => max 1 ‖z‖ * (1 / (K + 1 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (max 1 ‖z‖)
    exact squeeze_zero_norm hb hinv
  have h1_tend : Tendsto (fun K : ℕ => g (3 * K + 1)) atTop (𝓝 0) := by
    have hb : ∀ K : ℕ, ‖g (3 * K + 1)‖ ≤ max 1 ‖z‖ * (1 / (K + 1 : ℝ)) := by
      intro K
      have hm1 : (3 * K + 1) % 3 = 1 := by omega
      have hd1 : (3 * K + 1) / 3 = K := by omega
      have h1 : g (3 * K + 1) = ((- (1 / (K + 1 : ℝ)) : ℝ) : ℂ) * z ^ (((q1_r K).1 : ℝ) : ℂ) := by
        simp [g, term, q1_f_1, q1_c, hm1, hd1]
      rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by positivity), norm_cpow_real hz0, mul_comm]
      have hr1 : ((q1_r K).1 : ℝ) ≤ 1 := by
        have : (q1_r K).1 < 1 / 2 := q1_r_lt_half K
        have : (q1_r K).1 ≤ 1 := by linarith
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right
        (rpow_le_max_one (norm_pos_iff.mpr hz0) (by exact_mod_cast (q1_r K).2.le) hr1)
        (by positivity)
    have hinv : Tendsto (fun K : ℕ => max 1 ‖z‖ * (1 / (K + 1 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (max 1 ‖z‖)
    exact squeeze_zero_norm hb hinv
  let tail : ℕ → ℂ := fun N =>
    if N % 3 = 0 then 0 else if N % 3 = 1 then g (3 * (N / 3))
    else g (3 * (N / 3)) + g (3 * (N / 3) + 1)
  have htail_tend : Tendsto tail atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0n : Tendsto (fun N => ‖g (3 * (N / 3))‖) atTop (𝓝 0) :=
      (h0_tend.comp hdiv_tend).norm.trans (by simp)
    have h1n : Tendsto (fun N => ‖g (3 * (N / 3) + 1)‖) atTop (𝓝 0) :=
      (h1_tend.comp hdiv_tend).norm.trans (by simp)
    have hsum_n : Tendsto (fun N => ‖g (3 * (N / 3))‖ + ‖g (3 * (N / 3) + 1)‖) atTop (𝓝 0) := by
      simpa using h0n.add h1n
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hsum_n
    dsimp only [tail]
    by_cases h0 : N % 3 = 0
    · rw [if_pos h0, norm_zero]
      positivity
    · rw [if_neg h0]
      by_cases h1 : N % 3 = 1
      · rw [if_pos h1]
        linarith [norm_nonneg (g (3 * (N / 3) + 1))]
      · rw [if_neg h1]
        exact norm_add_le _ _
  refine ⟨∑' m, (pair m + remt m), ?_⟩
  have hsplit : (fun N => ∑ n ∈ range N, g n) =
      (fun N => (∑ m ∈ range (N / 3), (pair m + remt m)) + tail N) := by
    ext N
    have hdiv : N = 3 * (N / 3) + N % 3 := (Nat.div_add_mod N 3).symm
    have hblock : ∑ n ∈ range (3 * (N / 3)), g n =
        ∑ m ∈ range (N / 3), (pair m + remt m) :=
      sum_range_three_mul g (N / 3)
    rcases (by omega : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2) with h0 | h1 | h2
    · conv_lhs => rw [hdiv, h0, add_zero]
      rw [hblock]
      simp [tail, h0]
    · conv_lhs => rw [hdiv, h1]
      rw [sum_range_succ, hblock]
      simp [tail, h1]
    · conv_lhs => rw [hdiv, h2]
      rw [sum_range_succ, sum_range_succ, hblock]
      dsimp only [tail]
      rw [if_neg (by omega), if_neg (by omega)]
      ring
  rw [hsplit]
  simpa using hmain_tend.add htail_tend

lemma q1_not_abs_summable (z : ℂ) (hz : z ∈ Complex.slitPlane) :
    ¬ Summable (fun n ↦ ‖term q1_f q1_c z n‖) := by
  intro hsum
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hsub : Summable (fun m : ℕ => ‖term q1_f q1_c z (3 * m)‖) :=
    hsum.comp_injective (fun a b h => by omega)
  have hmin_pos : 0 < min 1 ‖z‖ := lt_min zero_lt_one (norm_pos_iff.mpr hz0)
  have hharm : Summable (fun m : ℕ => (1 / (m + 1 : ℝ)) * min 1 ‖z‖) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hsub
    have h0 : term q1_f q1_c z (3 * m) =
        ((1 / (m + 1 : ℝ) : ℝ) : ℂ) * z ^ (((q1_q m).1 : ℝ) : ℂ) := by
      simp [term, q1_f_0, q1_c]
    rw [h0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      norm_cpow_real hz0]
    exact mul_le_mul_of_nonneg_left
      (min_one_le_rpow (norm_pos_iff.mpr hz0) (by exact_mod_cast (q1_q m).2.le) (q1_q_le_one m))
      (by positivity)
  have hharm' : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) := by
    have := hharm.mul_right (min 1 ‖z‖)⁻¹
    simpa [mul_assoc, hmin_pos.ne'] using this
  have hharm'' : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one] using hharm'
  exact Real.not_summable_one_div_natCast hharm''

theorem q1_proof :
    ∃ (f : ℕ ≃ PositiveRat) (c : ℕ → ℂ),
      convergenceSet f c = Complex.slitPlane ∧
      (∀ z ∈ Complex.slitPlane, ¬ Summable (fun n ↦ ‖term f c z n‖)) ∧
      0 < volume {z | z ∈ convergenceSet f c ∧ ¬ Summable (fun n ↦ ‖term f c z n‖)} := by
  refine ⟨q1_f, q1_c, ?_, q1_not_abs_summable, ?_⟩
  · ext z
    simp only [convergenceSet, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    exact q1_converges z
  · have hset : {z | z ∈ convergenceSet q1_f q1_c ∧ ¬ Summable (fun n ↦ ‖term q1_f q1_c z n‖)} =
        Complex.slitPlane := by
      ext z
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hz, _⟩, _⟩; exact hz
      · intro hz; exact ⟨⟨hz, q1_converges z hz⟩, q1_not_abs_summable z hz⟩
    rw [hset]
    have hball : Metric.ball (1 : ℂ) (1 / 2) ⊆ Complex.slitPlane := by
      intro z hz
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have hre : 0 < z.re := by
        have h2 : |(z - 1).re| < 1 / 2 := by
          calc |(z - 1).re| ≤ ‖z - 1‖ := Complex.abs_re_le_norm _
            _ < 1 / 2 := hz
        have h3 : z.re - 1 > -(1 / 2) := by
          have := (abs_lt.mp h2).1
          simpa using this
        linarith
      exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume (1 : ℂ) (by norm_num))
      (measure_mono hball)

-- ============================================================================
-- Part 2 (Q2)
-- ============================================================================

def q2_M (m : ℕ) : ℕ := 3 ^ (2 * m + 3) * 2 ^ (m + 1)

lemma q2_M_pos (m : ℕ) : 0 < q2_M m := by
  simp only [q2_M]
  positivity

def q2_B (m : ℕ) : ℕ := 2 * q2_M m + 1

lemma q2_B_pos (m : ℕ) : 0 < q2_B m := by
  simp [q2_B]

def q2_S (m : ℕ) : ℕ := ∑ i ∈ range m, q2_B i

lemma q2_S_zero : q2_S 0 = 0 := by simp [q2_S]

lemma q2_S_succ (m : ℕ) : q2_S (m + 1) = q2_S m + q2_B m := by
  simp [q2_S, sum_range_succ]

lemma q2_le_S (m : ℕ) : m ≤ q2_S m := by
  induction m with
  | zero => simp [q2_S]
  | succ m ih =>
    rw [q2_S_succ]
    have := q2_B_pos m
    omega

lemma q2_S_mono : Monotone q2_S := by
  refine monotone_nat_of_le_succ ?_
  intro m
  rw [q2_S_succ]
  omega

lemma q2_S_strictMono : StrictMono q2_S := by
  refine strictMono_nat_of_lt_succ ?_
  intro m
  rw [q2_S_succ]
  have := q2_B_pos m
  omega

lemma q2_exists_block (n : ℕ) : ∃ m, n < q2_S (m + 1) :=
  ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (q2_le_S (n + 1))⟩

def q2_blockIdx (n : ℕ) : ℕ :=
  Nat.find (q2_exists_block n)

lemma q2_S_le_of_blockIdx (n : ℕ) : q2_S (q2_blockIdx n) ≤ n := by
  by_cases h0 : q2_blockIdx n = 0
  · rw [h0, q2_S_zero]
    exact Nat.zero_le n
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hlt : m < q2_blockIdx n := by omega
    have hnot := Nat.find_min (q2_exists_block n) hlt
    rw [hm]
    exact le_of_not_gt hnot

lemma q2_lt_S_succ_blockIdx (n : ℕ) : n < q2_S (q2_blockIdx n + 1) :=
  Nat.find_spec (q2_exists_block n)

lemma q2_offset_lt_B (n : ℕ) : n - q2_S (q2_blockIdx n) < q2_B (q2_blockIdx n) := by
  have h1 := q2_S_le_of_blockIdx n
  have h2 := q2_lt_S_succ_blockIdx n
  rw [q2_S_succ] at h2
  omega

lemma q2_blockIdx_eq_of_bounds {n m : ℕ} (h1 : q2_S m ≤ n) (h2 : n < q2_S (m + 1)) :
    q2_blockIdx n = m := by
  have hle : q2_blockIdx n ≤ m := Nat.find_le h2
  have hge : m ≤ q2_blockIdx n := by
    by_contra hlt
    push Not at hlt
    have hlt' : q2_blockIdx n + 1 ≤ m := hlt
    have hs1 : n < q2_S (q2_blockIdx n + 1) := q2_lt_S_succ_blockIdx n
    have hs2 : q2_S (q2_blockIdx n + 1) ≤ q2_S m := q2_S_mono hlt'
    omega
  omega

def q2_eta (m j : ℕ) : ℚ :=
  (j + 1 : ℚ) / (2 * (q2_M m : ℚ) * (2 : ℚ) ^ (m + 1))

lemma q2_eta_pos (m j : ℕ) : 0 < q2_eta m j := by
  simp only [q2_eta]
  have := q2_M_pos m
  positivity

lemma q2_eta_le (m : ℕ) {j : ℕ} (hj : j < q2_M m) :
    q2_eta m j ≤ 1 / (2 : ℚ) ^ (m + 2) := by
  simp only [q2_eta]
  have hM : (0 : ℚ) < q2_M m := by exact_mod_cast q2_M_pos m
  have hj1 : (j + 1 : ℚ) ≤ q2_M m := by exact_mod_cast (by omega : j + 1 ≤ q2_M m)
  calc (j + 1 : ℚ) / (2 * (q2_M m : ℚ) * (2 : ℚ) ^ (m + 1))
      ≤ (q2_M m : ℚ) / (2 * (q2_M m : ℚ) * (2 : ℚ) ^ (m + 1)) :=
        div_le_div_of_nonneg_right hj1 (by positivity)
    _ = 1 / (2 * (2 : ℚ) ^ (m + 1)) := by
        field_simp [hM.ne']
    _ = 1 / (2 : ℚ) ^ (m + 2) := by
        rw [← pow_succ']

lemma q2_eta_lt_half (m : ℕ) {j : ℕ} (hj : j < q2_M m) : q2_eta m j < 1 / 2 := by
  have h1 := q2_eta_le m hj
  have h2 : (4 : ℚ) ≤ (2 : ℚ) ^ (m + 2) := by
    have : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ (m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have h3 : 1 / (2 : ℚ) ^ (m + 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h2
  linarith

def q2_q (m : ℕ) (j : Fin (q2_M m)) : PositiveRat :=
  ⟨2 * (m + 1 : ℚ) + q2_eta m j.1, by
    have := q2_eta_pos m j.1
    positivity⟩

def q2_r (m : ℕ) (j : Fin (q2_M m)) : PositiveRat :=
  ⟨(q2_q m j).1 + 1, by
    have := (q2_q m j).2
    positivity⟩

lemma q2_q_bounds (m : ℕ) (j : Fin (q2_M m)) :
    2 * (m + 1 : ℚ) < (q2_q m j).1 ∧ (q2_q m j).1 < 2 * (m + 1 : ℚ) + 1 / 2 := by
  simp only [q2_q]
  exact ⟨by linarith [q2_eta_pos m j.1], by linarith [q2_eta_lt_half m j.2]⟩

lemma q2_r_bounds (m : ℕ) (j : Fin (q2_M m)) :
    2 * (m + 1 : ℚ) + 1 < (q2_r m j).1 ∧ (q2_r m j).1 < 2 * (m + 1 : ℚ) + 3 / 2 := by
  simp only [q2_r]
  have hq := q2_q_bounds m j
  exact ⟨by linarith, by linarith⟩

lemma q2_q_ne_r (m₁ m₂ : ℕ) (j₁ : Fin (q2_M m₁)) (j₂ : Fin (q2_M m₂)) :
    q2_q m₁ j₁ ≠ q2_r m₂ j₂ := by
  intro h
  have hval : (q2_q m₁ j₁).1 = (q2_r m₂ j₂).1 := congrArg Subtype.val h
  have h1 := q2_q_bounds m₁ j₁
  have h2 := q2_r_bounds m₂ j₂
  rcases le_or_gt m₁ m₂ with hle | hgt
  · have hq : (m₁ : ℚ) ≤ (m₂ : ℚ) := by exact_mod_cast hle
    linarith
  · have hq : (m₂ + 1 : ℚ) ≤ (m₁ : ℚ) := by exact_mod_cast hgt
    linarith

lemma q2_q_inj {m₁ m₂ : ℕ} {j₁ : Fin (q2_M m₁)} {j₂ : Fin (q2_M m₂)}
    (h : q2_q m₁ j₁ = q2_q m₂ j₂) : m₁ = m₂ ∧ HEq j₁ j₂ := by
  have hval : (q2_q m₁ j₁).1 = (q2_q m₂ j₂).1 := congrArg Subtype.val h
  have h1 := q2_q_bounds m₁ j₁
  have h2 := q2_q_bounds m₂ j₂
  have hm : m₁ = m₂ := by
    have hi1 : m₁ ≤ m₂ := by
      by_contra hlt
      push Not at hlt
      have : (m₂ + 1 : ℚ) ≤ (m₁ : ℚ) := by exact_mod_cast hlt
      linarith
    have hi2 : m₂ ≤ m₁ := by
      by_contra hlt
      push Not at hlt
      have : (m₁ + 1 : ℚ) ≤ (m₂ : ℚ) := by exact_mod_cast hlt
      linarith
    omega
  subst hm
  have heta : q2_eta m₁ j₁.1 = q2_eta m₁ j₂.1 := by
    simp only [q2_q, Subtype.mk.injEq] at h
    linarith
  simp only [q2_eta] at heta
  have hden : (2 * (q2_M m₁ : ℚ) * (2 : ℚ) ^ (m₁ + 1)) ≠ 0 := by
    have := q2_M_pos m₁
    positivity
  have hj : (j₁.1 + 1 : ℚ) = (j₂.1 + 1 : ℚ) := (div_left_inj' hden).mp heta
  have hjNat : j₁.1 = j₂.1 := by
    have hq : (j₁.1 : ℚ) = (j₂.1 : ℚ) := by linarith
    exact_mod_cast hq
  exact ⟨rfl, heq_of_eq (Fin.ext hjNat)⟩

lemma q2_r_inj {m₁ m₂ : ℕ} {j₁ : Fin (q2_M m₁)} {j₂ : Fin (q2_M m₂)}
    (h : q2_r m₁ j₁ = q2_r m₂ j₂) : m₁ = m₂ ∧ HEq j₁ j₂ := by
  have hq : q2_q m₁ j₁ = q2_q m₂ j₂ := by
    apply Subtype.ext
    have hval : (q2_r m₁ j₁).1 = (q2_r m₂ j₂).1 := congrArg Subtype.val h
    simp only [q2_r] at hval
    linarith
  exact q2_q_inj hq

lemma q2_q_congr {m₁ m₂ : ℕ} (hm : m₁ = m₂) {j₁ : Fin (q2_M m₁)} {j₂ : Fin (q2_M m₂)}
    (hj : j₁.1 = j₂.1) : q2_q m₁ j₁ = q2_q m₂ j₂ := by
  subst hm
  congr 1
  exact Fin.ext hj

lemma q2_r_congr {m₁ m₂ : ℕ} (hm : m₁ = m₂) {j₁ : Fin (q2_M m₁)} {j₂ : Fin (q2_M m₂)}
    (hj : j₁.1 = j₂.1) : q2_r m₁ j₁ = q2_r m₂ j₂ := by
  subst hm
  congr 1
  exact Fin.ext hj

def q2_Used : Set PositiveRat :=
  {x | ∃ (m : ℕ) (j : Fin (q2_M m)), x = q2_q m j ∨ x = q2_r m j}

instance q2_infinite_compl : Infinite {x : PositiveRat // x ∉ q2_Used} := by
  let emb : ℕ → {x : PositiveRat // x ∉ q2_Used} := fun n =>
    ⟨⟨1 / (n + 2 : ℚ), by positivity⟩, by
      rintro ⟨m, j, hm | hm⟩
      · have hval : 1 / (n + 2 : ℚ) = (q2_q m j).1 := congrArg Subtype.val hm
        have h1 := (q2_q_bounds m j).1
        have h2 : (1 / (n + 2 : ℚ)) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n + 2))
        have h3 : (2 : ℚ) ≤ 2 * (m + 1 : ℚ) := by exact_mod_cast (by omega : 2 ≤ 2 * (m + 1))
        linarith
      · have hval : 1 / (n + 2 : ℚ) = (q2_r m j).1 := congrArg Subtype.val hm
        have h1 := (q2_r_bounds m j).1
        have h2 : (1 / (n + 2 : ℚ)) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n + 2))
        have h3 : (3 : ℚ) ≤ 2 * (m + 1 : ℚ) + 1 := by exact_mod_cast (by omega : 3 ≤ 2 * (m + 1) + 1)
        linarith⟩
  refine Infinite.of_injective emb ?_
  intro a b hab
  have hval : 1 / (a + 2 : ℚ) = 1 / (b + 2 : ℚ) := congrArg (fun x => x.1.1) hab
  have ha : (a + 2 : ℚ) = (b + 2 : ℚ) := by
    have : (a + 2 : ℚ) ≠ 0 := by positivity
    have : (b + 2 : ℚ) ≠ 0 := by positivity
    field_simp at hval
    exact hval.symm
  have hq : (a : ℚ) = (b : ℚ) := by linarith
  exact_mod_cast hq

noncomputable def q2_rem : ℕ ≃ {x : PositiveRat // x ∉ q2_Used} :=
  equivNatOfCountableInfinite _

noncomputable def q2_fFun (n : ℕ) : PositiveRat :=
  let m := q2_blockIdx n
  let k := n - q2_S m
  if hk : k < 2 * q2_M m then
    let j : Fin (q2_M m) := ⟨k / 2, by omega⟩
    if k % 2 = 0 then q2_q m j else q2_r m j
  else (q2_rem m).1

lemma q2_fFun_block_even {m j : ℕ} (hj : j < q2_M m) :
    q2_fFun (q2_S m + 2 * j) = q2_q m ⟨j, hj⟩ := by
  have hm : q2_blockIdx (q2_S m + 2 * j) = m := by
    refine q2_blockIdx_eq_of_bounds (by omega) ?_
    rw [q2_S_succ, q2_B]
    omega
  dsimp only [q2_fFun]
  rw [dif_pos (by rw [hm]; omega), if_pos (by rw [hm]; omega)]
  refine q2_q_congr hm ?_
  dsimp only
  rw [hm]
  omega

lemma q2_fFun_block_odd {m j : ℕ} (hj : j < q2_M m) :
    q2_fFun (q2_S m + 2 * j + 1) = q2_r m ⟨j, hj⟩ := by
  have hm : q2_blockIdx (q2_S m + 2 * j + 1) = m := by
    refine q2_blockIdx_eq_of_bounds (by omega) ?_
    rw [q2_S_succ, q2_B]
    omega
  dsimp only [q2_fFun]
  rw [dif_pos (by rw [hm]; omega), if_neg (by rw [hm]; omega)]
  refine q2_r_congr hm ?_
  dsimp only
  rw [hm]
  omega

lemma q2_fFun_block_rem (m : ℕ) :
    q2_fFun (q2_S m + 2 * q2_M m) = (q2_rem m).1 := by
  have hm : q2_blockIdx (q2_S m + 2 * q2_M m) = m := by
    refine q2_blockIdx_eq_of_bounds (by omega) ?_
    rw [q2_S_succ, q2_B]
    omega
  dsimp only [q2_fFun]
  rw [dif_neg (by rw [hm]; omega), hm]

lemma q2_nat_cases (a : ℕ) :
    (∃ m, ∃ j, ∃ (hj : j < q2_M m), a = q2_S m + 2 * j ∧ q2_fFun a = q2_q m ⟨j, hj⟩) ∨
    (∃ m, ∃ j, ∃ (hj : j < q2_M m), a = q2_S m + 2 * j + 1 ∧ q2_fFun a = q2_r m ⟨j, hj⟩) ∨
    (∃ m, a = q2_S m + 2 * q2_M m ∧ q2_fFun a = (q2_rem m).1) := by
  let m := q2_blockIdx a
  let k := a - q2_S m
  have ha_eq : a = q2_S m + k := (Nat.add_sub_cancel' (q2_S_le_of_blockIdx a)).symm
  have hk_lt : k < 2 * q2_M m + 1 := q2_offset_lt_B a
  by_cases hlt : k < 2 * q2_M m
  · by_cases hmod : k % 2 = 0
    · have hk2 : a = q2_S m + 2 * (k / 2) := by omega
      exact Or.inl ⟨m, k / 2, by omega, hk2,
        (congrArg q2_fFun hk2).trans (q2_fFun_block_even (by omega))⟩
    · have hk2 : a = q2_S m + 2 * (k / 2) + 1 := by omega
      exact Or.inr (Or.inl ⟨m, k / 2, by omega, hk2,
        (congrArg q2_fFun hk2).trans (q2_fFun_block_odd (by omega))⟩)
  · have hk2 : a = q2_S m + 2 * q2_M m := by omega
    exact Or.inr (Or.inr ⟨m, hk2,
      (congrArg q2_fFun hk2).trans (q2_fFun_block_rem m)⟩)

lemma q2_fFun_bijective : Function.Bijective q2_fFun := by
  constructor
  · intro a b hab
    have hqu : ∀ m j, q2_q m j ∈ q2_Used := fun m j => ⟨m, j, Or.inl rfl⟩
    have hru : ∀ m j, q2_r m j ∈ q2_Used := fun m j => ⟨m, j, Or.inr rfl⟩
    rcases q2_nat_cases a with ⟨ma, ja, hja, rfl, hfa⟩ | ⟨ma, ja, hja, rfl, hfa⟩ | ⟨ma, rfl, hfa⟩ <;>
    rcases q2_nat_cases b with ⟨mb, jb, hjb, rfl, hfb⟩ | ⟨mb, jb, hjb, rfl, hfb⟩ | ⟨mb, rfl, hfb⟩
    · rw [hfa, hfb] at hab
      obtain ⟨hm, hj⟩ := q2_q_inj hab
      subst hm
      cases eq_of_heq hj
      rfl
    · rw [hfa, hfb] at hab
      exact False.elim (q2_q_ne_r ma mb _ _ hab)
    · rw [hfa, hfb] at hab
      exact False.elim ((q2_rem mb).2 (hab ▸ hqu ma _))
    · rw [hfa, hfb] at hab
      exact False.elim (q2_q_ne_r mb ma _ _ hab.symm)
    · rw [hfa, hfb] at hab
      obtain ⟨hm, hj⟩ := q2_r_inj hab
      subst hm
      cases eq_of_heq hj
      rfl
    · rw [hfa, hfb] at hab
      exact False.elim ((q2_rem mb).2 (hab ▸ hru ma _))
    · rw [hfa, hfb] at hab
      exact False.elim ((q2_rem ma).2 (hab.symm ▸ hqu mb _))
    · rw [hfa, hfb] at hab
      exact False.elim ((q2_rem ma).2 (hab.symm ▸ hru mb _))
    · rw [hfa, hfb] at hab
      have hm : ma = mb := q2_rem.injective (Subtype.ext hab)
      subst hm
      rfl
  · intro y
    by_cases hy : y ∈ q2_Used
    · rcases hy with ⟨m, ⟨j, hj⟩, rfl | rfl⟩
      · exact ⟨q2_S m + 2 * j, q2_fFun_block_even hj⟩
      · exact ⟨q2_S m + 2 * j + 1, q2_fFun_block_odd hj⟩
    · obtain ⟨m, hm⟩ := q2_rem.surjective ⟨y, hy⟩
      refine ⟨q2_S m + 2 * q2_M m, ?_⟩
      rw [q2_fFun_block_rem, hm]

noncomputable def q2_f : ℕ ≃ PositiveRat :=
  Equiv.ofBijective q2_fFun q2_fFun_bijective

lemma q2_f_even {m j : ℕ} (hj : j < q2_M m) :
    q2_f (q2_S m + 2 * j) = q2_q m ⟨j, hj⟩ :=
  q2_fFun_block_even hj

lemma q2_f_odd {m j : ℕ} (hj : j < q2_M m) :
    q2_f (q2_S m + 2 * j + 1) = q2_r m ⟨j, hj⟩ :=
  q2_fFun_block_odd hj

lemma q2_f_rem (m : ℕ) : q2_f (q2_S m + 2 * q2_M m) = (q2_rem m).1 :=
  q2_fFun_block_rem m

noncomputable def q2_c (n : ℕ) : ℂ :=
  let m := q2_blockIdx n
  let k := n - q2_S m
  if k < 2 * q2_M m then
    if k % 2 = 0 then ((1 / (q2_M m : ℝ) : ℝ) : ℂ)
    else ((- (1 / (3 * (q2_M m : ℝ))) : ℝ) : ℂ)
  else (((((m + 3 : ℝ) ^ (Nat.ceil ((q2_rem m).1.1 : ℝ)) * (2 : ℝ) ^ m)⁻¹ : ℝ)) : ℂ)

lemma q2_c_even {m j : ℕ} (hj : j < q2_M m) :
    q2_c (q2_S m + 2 * j) = ((1 / (q2_M m : ℝ) : ℝ) : ℂ) := by
  have hm : q2_blockIdx (q2_S m + 2 * j) = m :=
    q2_blockIdx_eq_of_bounds (by omega) (by rw [q2_S_succ, q2_B]; omega)
  have hdiff : q2_S m + 2 * j - q2_S m = 2 * j := by omega
  have hlt : 2 * j < 2 * q2_M m := by omega
  have hmod : (2 * j) % 2 = 0 := by omega
  simp [q2_c, hm, hdiff, hlt, hmod]

lemma q2_c_odd {m j : ℕ} (hj : j < q2_M m) :
    q2_c (q2_S m + 2 * j + 1) = ((- (1 / (3 * (q2_M m : ℝ))) : ℝ) : ℂ) := by
  have hm : q2_blockIdx (q2_S m + 2 * j + 1) = m :=
    q2_blockIdx_eq_of_bounds (by omega) (by rw [q2_S_succ, q2_B]; omega)
  have hdiff : q2_S m + 2 * j + 1 - q2_S m = 2 * j + 1 := by omega
  have hlt : 2 * j + 1 < 2 * q2_M m := by omega
  have hmod : (2 * j + 1) % 2 = 1 := by omega
  simp [q2_c, hm, hdiff, hlt, hmod]

lemma q2_c_rem (m : ℕ) :
    q2_c (q2_S m + 2 * q2_M m) =
      (((((m + 3 : ℝ) ^ (Nat.ceil ((q2_rem m).1.1 : ℝ)) * (2 : ℝ) ^ m)⁻¹ : ℝ)) : ℂ) := by
  have hm : q2_blockIdx (q2_S m + 2 * q2_M m) = m :=
    q2_blockIdx_eq_of_bounds (by omega) (by rw [q2_S_succ, q2_B]; omega)
  have hdiff : q2_S m + 2 * q2_M m - q2_S m = 2 * q2_M m := by omega
  simp [q2_c, hm, hdiff]

lemma sum_range_block (g : ℕ → ℂ) (m : ℕ) :
    ∑ n ∈ range (q2_S m), g n = ∑ i ∈ range m, ∑ k ∈ range (q2_B i), g (q2_S i + k) := by
  induction m with
  | zero => simp [q2_S_zero]
  | succ m ih =>
    rw [q2_S_succ, sum_range_add, ih, sum_range_succ]

lemma sum_range_two_mul (g : ℕ → ℂ) (M : ℕ) :
    ∑ k ∈ range (2 * M), g k = ∑ j ∈ range M, (g (2 * j) + g (2 * j + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

lemma q2_converges_three :
    ∃ L : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ range N, term q2_f q2_c 3 n) atTop (𝓝 L) := by
  let g : ℕ → ℂ := term q2_f q2_c (3 : ℂ)
  have h3_ne : (3 : ℂ) ≠ 0 := by norm_num
  have hpair_zero : ∀ m j (hj : j < q2_M m),
      g (q2_S m + 2 * j) + g (q2_S m + 2 * j + 1) = 0 := by
    intro m j hj
    have hev : g (q2_S m + 2 * j) =
        ((1 / (q2_M m : ℝ) : ℝ) : ℂ) * (3 : ℂ) ^ (((q2_q m ⟨j, hj⟩).1 : ℝ) : ℂ) := by
      simp [g, term, q2_f_even hj, q2_c_even hj]
    have hod : g (q2_S m + 2 * j + 1) =
        ((- (1 / (3 * (q2_M m : ℝ))) : ℝ) : ℂ) * (3 : ℂ) ^ (((q2_r m ⟨j, hj⟩).1 : ℝ) : ℂ) := by
      simp [g, term, q2_f_odd hj, q2_c_odd hj]
    have hrpow : (3 : ℂ) ^ (((q2_r m ⟨j, hj⟩).1 : ℝ) : ℂ) =
        (3 : ℂ) ^ (((q2_q m ⟨j, hj⟩).1 : ℝ) : ℂ) * 3 := by
      have hadd : (((q2_r m ⟨j, hj⟩).1 : ℝ) : ℂ) =
          (((q2_q m ⟨j, hj⟩).1 : ℝ) : ℂ) + 1 := by
        simp [q2_r]
      rw [hadd, Complex.cpow_add _ _ h3_ne, Complex.cpow_one]
    rw [hev, hod, hrpow]
    push_cast
    have hM : (q2_M m : ℂ) ≠ 0 := by exact_mod_cast (q2_M_pos m).ne'
    field_simp [hM]
    ring
  have hblock_eq : ∀ m, (∑ k ∈ range (q2_B m), g (q2_S m + k)) = g (q2_S m + 2 * q2_M m) := by
    intro m
    rw [q2_B, sum_range_succ, sum_range_two_mul]
    have hsum0 : ∑ j ∈ range (q2_M m), (g (q2_S m + 2 * j) + g (q2_S m + (2 * j + 1))) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [← add_assoc]
      exact hpair_zero m j (mem_range.mp hj)
    rw [hsum0, zero_add]
  let remt : ℕ → ℂ := fun m => g (q2_S m + 2 * q2_M m)
  have hrem_sum : Summable remt := by
    refine Summable.of_norm_bounded (g := fun m : ℕ => (2⁻¹ : ℝ) ^ m)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (fun m => ?_)
    have hterm : remt m =
        (((((m + 3 : ℝ) ^ (Nat.ceil ((q2_rem m).1.1 : ℝ)) * (2 : ℝ) ^ m)⁻¹ : ℝ)) : ℂ) *
          (3 : ℂ) ^ (((q2_rem m).1.1 : ℝ) : ℂ) := by
      simp [remt, g, term, q2_f_rem, q2_c_rem]
    rw [hterm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      norm_cpow_real h3_ne]
    have h3norm : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [h3norm]
    have hm3 : (3 : ℝ) ≤ (m + 3 : ℝ) := by exact_mod_cast (by omega : 3 ≤ m + 3)
    have hceil : ((q2_rem m).1.1 : ℝ) ≤ (Nat.ceil ((q2_rem m).1.1 : ℝ) : ℝ) := Nat.le_ceil _
    have h3pow : (3 : ℝ) ^ ((q2_rem m).1.1 : ℝ) ≤ (m + 3 : ℝ) ^ (Nat.ceil ((q2_rem m).1.1 : ℝ)) := by
      calc (3 : ℝ) ^ ((q2_rem m).1.1 : ℝ)
          ≤ (3 : ℝ) ^ (Nat.ceil ((q2_rem m).1.1 : ℝ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
        _ = (3 : ℝ) ^ (Nat.ceil ((q2_rem m).1.1 : ℝ)) := Real.rpow_natCast _ _
        _ ≤ (m + 3 : ℝ) ^ (Nat.ceil ((q2_rem m).1.1 : ℝ)) := pow_le_pow_left₀ (by norm_num) hm3 _
    have hden_pos : 0 < (m + 3 : ℝ) ^ (Nat.ceil ((q2_rem m).1.1 : ℝ)) := pow_pos (by positivity) _
    rw [mul_inv, mul_comm ((m + 3 : ℝ) ^ (Nat.ceil ((q2_rem m).1.1 : ℝ)))⁻¹ _, mul_assoc]
    calc ((2 : ℝ) ^ m)⁻¹ * (((m + 3 : ℝ) ^ (Nat.ceil ((q2_rem m).1.1 : ℝ)))⁻¹ * (3 : ℝ) ^ ((q2_rem m).1.1 : ℝ))
        ≤ ((2 : ℝ) ^ m)⁻¹ * (((m + 3 : ℝ) ^ (Nat.ceil ((q2_rem m).1.1 : ℝ)))⁻¹ *
            (m + 3 : ℝ) ^ (Nat.ceil ((q2_rem m).1.1 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3pow (inv_nonneg.mpr hden_pos.le)) ?_
          positivity
      _ = (2⁻¹ : ℝ) ^ m := by rw [inv_mul_cancel₀ hden_pos.ne', mul_one, inv_pow]
  have hprefix_tend : Tendsto (fun m : ℕ => ∑ i ∈ range m, remt i) atTop (𝓝 (∑' i, remt i)) :=
    hrem_sum.hasSum.tendsto_sum_nat
  have hidx_tend : Tendsto q2_blockIdx atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M0
    refine ⟨q2_S M0, fun N hN => ?_⟩
    have hlt := q2_lt_S_succ_blockIdx N
    have hS : q2_S M0 < q2_S (q2_blockIdx N + 1) := lt_of_le_of_lt hN hlt
    have hM : M0 < q2_blockIdx N + 1 := q2_S_strictMono.lt_iff_lt.mp hS
    omega
  have hmain_tend : Tendsto (fun N : ℕ => ∑ i ∈ range (q2_blockIdx N), remt i)
      atTop (𝓝 (∑' i, remt i)) := hprefix_tend.comp hidx_tend
  let tail : ℕ → ℂ := fun N => ∑ k ∈ range (N - q2_S (q2_blockIdx N)), g (q2_S (q2_blockIdx N) + k)
  have htail_bound : ∀ N : ℕ, ‖tail N‖ ≤ (2⁻¹ : ℝ) ^ (q2_blockIdx N + 1) := by
    intro N
    let m := q2_blockIdx N
    let k := N - q2_S m
    have hk_lt : k < q2_B m := q2_offset_lt_B N
    have hk_le : k ≤ 2 * q2_M m := by unfold q2_B at hk_lt; omega
    have hsum_tail : tail N = if k % 2 = 0 then 0 else g (q2_S m + (k - 1)) := by
      have hk_split : ∀ (t : ℕ), t ≤ 2 * q2_M m →
          (∑ u ∈ range t, g (q2_S m + u)) = if t % 2 = 0 then 0 else g (q2_S m + (t - 1)) := by
        intro t ht
        have heven : ∀ r, 2 * r ≤ 2 * q2_M m → (∑ u ∈ range (2 * r), g (q2_S m + u)) = 0 := by
          intro r hr
          rw [sum_range_two_mul]
          refine Finset.sum_eq_zero (fun j hj => ?_)
          have hj_lt : j < q2_M m := by
            have := mem_range.mp hj
            omega
          rw [← add_assoc]
          exact hpair_zero m j hj_lt
        by_cases hmod : t % 2 = 0
        · rw [if_pos hmod]
          have ht2 : t = 2 * (t / 2) := by omega
          rw [ht2]
          exact heven (t / 2) (by omega)
        · rw [if_neg hmod]
          have ht2 : t = 2 * (t / 2) + 1 := by omega
          rw [ht2, sum_range_succ, heven (t / 2) (by omega), zero_add]
          congr 2
      exact hk_split k hk_le
    rw [hsum_tail]
    split_ifs with hmod
    · simp
    · have hj_lt : (k - 1) / 2 < q2_M m := by omega
      have hkj : q2_S m + (k - 1) = q2_S m + 2 * ((k - 1) / 2) := by omega
      have hterm : g (q2_S m + (k - 1)) =
          ((1 / (q2_M m : ℝ) : ℝ) : ℂ) * (3 : ℂ) ^ (((q2_q m ⟨(k - 1) / 2, hj_lt⟩).1 : ℝ) : ℂ) := by
        rw [hkj]
        simp [g, term, q2_f_even hj_lt, q2_c_even hj_lt]
      rw [hterm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        norm_cpow_real h3_ne]
      have h3norm : ‖(3 : ℂ)‖ = 3 := by norm_num
      rw [h3norm]
      have hq_le : ((q2_q m ⟨(k - 1) / 2, hj_lt⟩).1 : ℝ) ≤ (2 * m + 3 : ℝ) := by
        have hq := (q2_q_bounds m ⟨(k - 1) / 2, hj_lt⟩).2
        have : (q2_q m ⟨(k - 1) / 2, hj_lt⟩).1 ≤ (2 * m + 3 : ℚ) := by linarith
        exact_mod_cast this
      have hpow : (3 : ℝ) ^ ((q2_q m ⟨(k - 1) / 2, hj_lt⟩).1 : ℝ) ≤ (3 : ℝ) ^ (2 * m + 3) := by
        calc (3 : ℝ) ^ ((q2_q m ⟨(k - 1) / 2, hj_lt⟩).1 : ℝ)
            ≤ (3 : ℝ) ^ ((2 * m + 3 : ℕ) : ℝ) := by
              push_cast
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_le
          _ = (3 : ℝ) ^ (2 * m + 3) := Real.rpow_natCast _ _
      have hM_val : (q2_M m : ℝ) = (3 : ℝ) ^ (2 * m + 3) * (2 : ℝ) ^ (m + 1) := by
        simp [q2_M]
      have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (2 * m + 3) := by positivity
      calc (1 / (q2_M m : ℝ)) * (3 : ℝ) ^ ((q2_q m ⟨(k - 1) / 2, hj_lt⟩).1 : ℝ)
          ≤ (1 / (q2_M m : ℝ)) * (3 : ℝ) ^ (2 * m + 3) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2⁻¹ : ℝ) ^ (m + 1) := by
            rw [hM_val, one_div, mul_inv, inv_pow]
            field_simp [h3_pos.ne']
  have htail_tend : Tendsto tail atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hgeom : Tendsto (fun N : ℕ => (2⁻¹ : ℝ) ^ (q2_blockIdx N + 1)) atTop (𝓝 0) := by
      have hg0 : Tendsto (fun m : ℕ => (2⁻¹ : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      exact hg0.comp hidx_tend
    exact squeeze_zero (fun N => norm_nonneg _) htail_bound hgeom
  refine ⟨∑' i, remt i, ?_⟩
  have hsplit : (fun N => ∑ n ∈ range N, g n) =
      (fun N => (∑ i ∈ range (q2_blockIdx N), remt i) + tail N) := by
    ext N
    have hN : N = q2_S (q2_blockIdx N) + (N - q2_S (q2_blockIdx N)) :=
      (Nat.add_sub_cancel' (q2_S_le_of_blockIdx N)).symm
    conv_lhs => rw [hN]
    rw [sum_range_add, sum_range_block]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact hblock_eq i
  rw [hsplit]
  simpa using hmain_tend.add htail_tend

lemma q2_converges_disk (z : ℂ) (hz : z ∈ Complex.slitPlane) (hnorm : ‖z‖ < 1) :
    ∃ L : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ range N, term q2_f q2_c z n) atTop (𝓝 L) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  let g : ℕ → ℂ := term q2_f q2_c z
  have hblock_bound : ∀ m : ℕ,
      (∑ k ∈ range (q2_B m), ‖g (q2_S m + k)‖) ≤ 2 * (‖z‖ ^ 2) ^ (m + 1) + (2⁻¹ : ℝ) ^ m := by
    intro m
    rw [q2_B, sum_range_succ]
    have hsum_two : ∀ (h : ℕ → ℝ) (M : ℕ),
        ∑ k ∈ range (2 * M), h k = ∑ j ∈ range M, (h (2 * j) + h (2 * j + 1)) := by
      intro h M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
        ring
    rw [hsum_two]
    have hpair_le : ∀ j ∈ range (q2_M m),
        ‖g (q2_S m + (2 * j))‖ + ‖g (q2_S m + (2 * j + 1))‖ ≤
          2 / (q2_M m : ℝ) * (‖z‖ ^ 2) ^ (m + 1) := by
      intro j hj
      have hj_lt := mem_range.mp hj
      have hev : ‖g (q2_S m + 2 * j)‖ = (1 / (q2_M m : ℝ)) * ‖z‖ ^ ((q2_q m ⟨j, hj_lt⟩).1 : ℝ) := by
        have h1 : g (q2_S m + 2 * j) =
            ((1 / (q2_M m : ℝ) : ℝ) : ℂ) * z ^ (((q2_q m ⟨j, hj_lt⟩).1 : ℝ) : ℂ) := by
          simp [g, term, q2_f_even hj_lt, q2_c_even hj_lt]
        rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          norm_cpow_real hz0]
      have hod : ‖g (q2_S m + (2 * j + 1))‖ =
          (1 / (3 * (q2_M m : ℝ))) * ‖z‖ ^ ((q2_r m ⟨j, hj_lt⟩).1 : ℝ) := by
        have h1 : g (q2_S m + (2 * j + 1)) =
            ((- (1 / (3 * (q2_M m : ℝ))) : ℝ) : ℂ) * z ^ (((q2_r m ⟨j, hj_lt⟩).1 : ℝ) : ℂ) := by
          rw [← add_assoc]
          simp [g, term, q2_f_odd hj_lt, q2_c_odd hj_lt]
        rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by positivity), norm_cpow_real hz0]
      have hq_ge : ((2 * (m + 1) : ℕ) : ℝ) ≤ ((q2_q m ⟨j, hj_lt⟩).1 : ℝ) := by
        have h1 := (q2_q_bounds m ⟨j, hj_lt⟩).1
        exact_mod_cast h1.le
      have hr_ge : ((2 * (m + 1) : ℕ) : ℝ) ≤ ((q2_r m ⟨j, hj_lt⟩).1 : ℝ) := by
        have h1 := (q2_r_bounds m ⟨j, hj_lt⟩).1
        have h2 : (2 * (m + 1 : ℚ) : ℚ) ≤ (q2_r m ⟨j, hj_lt⟩).1 := by linarith
        exact_mod_cast h2
      have hzq : ‖z‖ ^ ((q2_q m ⟨j, hj_lt⟩).1 : ℝ) ≤ (‖z‖ ^ 2) ^ (m + 1) := by
        calc ‖z‖ ^ ((q2_q m ⟨j, hj_lt⟩).1 : ℝ)
            ≤ ‖z‖ ^ ((2 * (m + 1) : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hz0) hnorm.le hq_ge
          _ = ‖z‖ ^ (2 * (m + 1)) := Real.rpow_natCast _ _
          _ = (‖z‖ ^ 2) ^ (m + 1) := by rw [pow_mul]
      have hzr : ‖z‖ ^ ((q2_r m ⟨j, hj_lt⟩).1 : ℝ) ≤ (‖z‖ ^ 2) ^ (m + 1) := by
        calc ‖z‖ ^ ((q2_r m ⟨j, hj_lt⟩).1 : ℝ)
            ≤ ‖z‖ ^ ((2 * (m + 1) : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hz0) hnorm.le hr_ge
          _ = ‖z‖ ^ (2 * (m + 1)) := Real.rpow_natCast _ _
          _ = (‖z‖ ^ 2) ^ (m + 1) := by rw [pow_mul]
      have hM_pos : (0 : ℝ) < q2_M m := by exact_mod_cast q2_M_pos m
      have h3M : 1 / (3 * (q2_M m : ℝ)) ≤ 1 / (q2_M m : ℝ) :=
        one_div_le_one_div_of_le hM_pos (by linarith)
      rw [hev, hod]
      calc (1 / (q2_M m : ℝ)) * ‖z‖ ^ ((q2_q m ⟨j, hj_lt⟩).1 : ℝ) +
              (1 / (3 * (q2_M m : ℝ))) * ‖z‖ ^ ((q2_r m ⟨j, hj_lt⟩).1 : ℝ)
          ≤ (1 / (q2_M m : ℝ)) * (‖z‖ ^ 2) ^ (m + 1) + (1 / (q2_M m : ℝ)) * (‖z‖ ^ 2) ^ (m + 1) := by
            refine add_le_add (mul_le_mul_of_nonneg_left hzq (by positivity))
              (mul_le_mul h3M hzr (by positivity) (by positivity))
        _ = 2 / (q2_M m : ℝ) * (‖z‖ ^ 2) ^ (m + 1) := by ring
    have hsum_pairs : (∑ j ∈ range (q2_M m), (‖g (q2_S m + (2 * j))‖ + ‖g (q2_S m + (2 * j + 1))‖)) ≤
        2 * (‖z‖ ^ 2) ^ (m + 1) := by
      have hcongr := Finset.sum_le_sum (fun j hj => hpair_le j hj)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hcongr
      have hM_ne : (q2_M m : ℝ) ≠ 0 := by exact_mod_cast (q2_M_pos m).ne'
      calc (∑ j ∈ range (q2_M m), (‖g (q2_S m + (2 * j))‖ + ‖g (q2_S m + (2 * j + 1))‖))
          ≤ (q2_M m : ℝ) * (2 / (q2_M m : ℝ) * (‖z‖ ^ 2) ^ (m + 1)) := hcongr
        _ = 2 * (‖z‖ ^ 2) ^ (m + 1) := by field_simp [hM_ne]
    have hrem_le : ‖g (q2_S m + 2 * q2_M m)‖ ≤ (2⁻¹ : ℝ) ^ m := by
      have hterm1 : g (q2_S m + 2 * q2_M m) =
          (((((m + 3 : ℝ) ^ (Nat.ceil ((q2_rem m).1.1 : ℝ)) * (2 : ℝ) ^ m)⁻¹ : ℝ)) : ℂ) *
            z ^ (((q2_rem m).1.1 : ℝ) : ℂ) := by
        simp [g, term, q2_f_rem, q2_c_rem]
      have hterm : ‖g (q2_S m + 2 * q2_M m)‖ =
          ((m + 3 : ℝ) ^ (Nat.ceil ((q2_rem m).1.1 : ℝ)) * (2 : ℝ) ^ m)⁻¹ *
            ‖z‖ ^ ((q2_rem m).1.1 : ℝ) := by
        rw [hterm1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          norm_cpow_real hz0]
      rw [hterm]
      have h1 : ‖z‖ ^ ((q2_rem m).1.1 : ℝ) ≤ 1 :=
        Real.rpow_le_one (norm_nonneg z) hnorm.le (by exact_mod_cast (q2_rem m).1.2.le)
      have hm1 : (1 : ℝ) ≤ (m + 3 : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 3)
      have hden1 : 1 ≤ (m + 3 : ℝ) ^ (Nat.ceil ((q2_rem m).1.1 : ℝ)) := one_le_pow₀ hm1
      rw [mul_inv, mul_comm ((m + 3 : ℝ) ^ (Nat.ceil ((q2_rem m).1.1 : ℝ)))⁻¹ _, mul_assoc]
      calc ((2 : ℝ) ^ m)⁻¹ * (((m + 3 : ℝ) ^ (Nat.ceil ((q2_rem m).1.1 : ℝ)))⁻¹ *
              ‖z‖ ^ ((q2_rem m).1.1 : ℝ))
          ≤ ((2 : ℝ) ^ m)⁻¹ * (1 * 1) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (inv_le_one_of_one_le₀ hden1) h1
              (by positivity) (by positivity)) (by positivity)
        _ = (2⁻¹ : ℝ) ^ m := by rw [mul_one, mul_one, inv_pow]
    exact add_le_add hsum_pairs hrem_le
  have hsum_major : Summable (fun m : ℕ => 2 * (‖z‖ ^ 2) ^ (m + 1) + (2⁻¹ : ℝ) ^ m) := by
    have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    have hs1 : Summable (fun m : ℕ => 2 * (‖z‖ ^ 2) ^ (m + 1)) :=
      ((summable_geometric_of_lt_one (by positivity) hz2).comp_injective
        (fun a b h => by omega)).mul_left 2
    have hs2 : Summable (fun m : ℕ => (2⁻¹ : ℝ) ^ m) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact hs1.add hs2
  have hsum_block_real : ∀ (h : ℕ → ℝ) (m : ℕ),
      ∑ n ∈ range (q2_S m), h n = ∑ i ∈ range m, ∑ k ∈ range (q2_B i), h (q2_S i + k) := by
    intro h m
    induction m with
    | zero => simp [q2_S_zero]
    | succ m ih =>
      rw [q2_S_succ, sum_range_add, ih, sum_range_succ]
  have hbound_prefix : ∀ N : ℕ,
      ∑ n ∈ range N, ‖g n‖ ≤ ∑' m : ℕ, (2 * (‖z‖ ^ 2) ^ (m + 1) + (2⁻¹ : ℝ) ^ m) := by
    intro N
    have hN_le : N ≤ q2_S (N + 1) := le_trans (Nat.le_succ N) (q2_le_S (N + 1))
    calc ∑ n ∈ range N, ‖g n‖
        ≤ ∑ n ∈ range (q2_S (N + 1)), ‖g n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le) (fun _ _ _ => norm_nonneg _)
      _ = ∑ i ∈ range (N + 1), ∑ k ∈ range (q2_B i), ‖g (q2_S i + k)‖ := hsum_block_real _ _
      _ ≤ ∑ i ∈ range (N + 1), (2 * (‖z‖ ^ 2) ^ (i + 1) + (2⁻¹ : ℝ) ^ i) :=
          Finset.sum_le_sum (fun i _ => hblock_bound i)
      _ ≤ ∑' m : ℕ, (2 * (‖z‖ ^ 2) ^ (m + 1) + (2⁻¹ : ℝ) ^ m) :=
          hsum_major.sum_le_tsum (range (N + 1)) (fun _ _ => by positivity)
  have hsum_norm : Summable (fun n => ‖g n‖) :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hbound_prefix
  have hsum : Summable g := hsum_norm.of_norm
  exact ⟨∑' n, g n, hsum.hasSum.tendsto_sum_nat⟩

lemma q2_diverges_outside (z : ℂ) (hz : z ∈ Complex.slitPlane) (hnorm : 1 ≤ ‖z‖) (hz3 : z ≠ 3) :
    ¬ ∃ L : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ range N, term q2_f q2_c z n) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  let g : ℕ → ℂ := term q2_f q2_c z
  have h1z : 1 - z / 3 ≠ 0 := by
    intro h
    apply hz3
    have : z / 3 = 1 := (sub_eq_zero.mp h).symm
    calc z = z / 3 * 3 := by ring
      _ = 1 * 3 := by rw [this]
      _ = 3 := one_mul 3
  have hdiff_tend : Tendsto (fun m : ℕ =>
      (∑ n ∈ range (q2_S m + 2 * q2_M m), g n) - ∑ n ∈ range (q2_S m), g n) atTop (𝓝 0) := by
    have hS1 : Tendsto q2_S atTop atTop := q2_S_strictMono.tendsto_atTop
    have hS2 : Tendsto (fun m => q2_S m + 2 * q2_M m) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M0
      obtain ⟨m0, hm0⟩ := (tendsto_atTop_atTop.mp hS1) M0
      exact ⟨m0, fun m hm => le_trans (hm0 m hm) (by omega)⟩
    simpa using (hL.comp hS2).sub (hL.comp hS1)
  have hdiff_eq : ∀ m : ℕ,
      (∑ n ∈ range (q2_S m + 2 * q2_M m), g n) - ∑ n ∈ range (q2_S m), g n =
        (1 - z / 3) * z ^ ((2 * (m + 1) : ℕ) : ℂ) *
          (((1 / (q2_M m : ℝ) : ℝ) : ℂ) * ∑ j ∈ range (q2_M m),
            z ^ ((q2_eta m j : ℝ) : ℂ)) := by
    intro m
    rw [sum_range_add, add_sub_cancel_left, sum_range_two_mul]
    have hterm_eq : ∀ j ∈ range (q2_M m),
        g (q2_S m + 2 * j) + g (q2_S m + 2 * j + 1) =
          (1 - z / 3) * z ^ ((2 * (m + 1) : ℕ) : ℂ) *
            (((1 / (q2_M m : ℝ) : ℝ) : ℂ) * z ^ ((q2_eta m j : ℝ) : ℂ)) := by
      intro j hj
      have hj_lt := mem_range.mp hj
      have hev : g (q2_S m + 2 * j) =
          ((1 / (q2_M m : ℝ) : ℝ) : ℂ) * z ^ (((q2_q m ⟨j, hj_lt⟩).1 : ℝ) : ℂ) := by
        simp [g, term, q2_f_even hj_lt, q2_c_even hj_lt]
      have hod : g (q2_S m + 2 * j + 1) =
          ((- (1 / (3 * (q2_M m : ℝ))) : ℝ) : ℂ) * z ^ (((q2_r m ⟨j, hj_lt⟩).1 : ℝ) : ℂ) := by
        simp [g, term, q2_f_odd hj_lt, q2_c_odd hj_lt]
      have hq_split : z ^ (((q2_q m ⟨j, hj_lt⟩).1 : ℝ) : ℂ) =
          z ^ ((2 * (m + 1) : ℕ) : ℂ) * z ^ ((q2_eta m j : ℝ) : ℂ) := by
        rw [← Complex.cpow_add _ _ hz0]
        congr 1
        simp [q2_q]
      have hr_split : z ^ (((q2_r m ⟨j, hj_lt⟩).1 : ℝ) : ℂ) =
          z ^ (((q2_q m ⟨j, hj_lt⟩).1 : ℝ) : ℂ) * z := by
        have hadd : (((q2_r m ⟨j, hj_lt⟩).1 : ℝ) : ℂ) =
            (((q2_q m ⟨j, hj_lt⟩).1 : ℝ) : ℂ) + 1 := by
          simp [q2_r]
        rw [hadd, Complex.cpow_add _ _ hz0, Complex.cpow_one]
      rw [hev, hod, hr_split, hq_split]
      push_cast
      ring
    have hsum_congr :
        (∑ j ∈ range (q2_M m), (g (q2_S m + (2 * j)) + g (q2_S m + (2 * j + 1)))) =
          ∑ j ∈ range (q2_M m), ((1 - z / 3) * z ^ ((2 * (m + 1) : ℕ) : ℂ) *
            (((1 / (q2_M m : ℝ) : ℝ) : ℂ) * z ^ ((q2_eta m j : ℝ) : ℂ))) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [← add_assoc]
      exact hterm_eq j hj
    rw [hsum_congr, ← Finset.mul_sum, ← Finset.mul_sum]
  let C := ‖Complex.log z‖ * Real.exp ‖Complex.log z‖
  have hC_nonneg : 0 ≤ C := by positivity
  have hlarge : ∃ m0 : ℕ, ∀ m ≥ m0, C * (2⁻¹ : ℝ) ^ (m + 2) ≤ 1 / 2 := by
    have ht : Tendsto (fun m : ℕ => C * (2⁻¹ : ℝ) ^ (m + 2)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 2)
      simpa using this.const_mul C
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨m0, hm0⟩ := ht (1 / 2) (by norm_num)
    refine ⟨m0, fun m hm => ?_⟩
    have := hm0 m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this.le
  obtain ⟨m0, hm0⟩ := hlarge
  have hlower : ∀ m ≥ m0,
      (1 / 2 : ℝ) * ‖1 - z / 3‖ ≤
        ‖(∑ n ∈ range (q2_S m + 2 * q2_M m), g n) - ∑ n ∈ range (q2_S m), g n‖ := by
    intro m hm
    rw [hdiff_eq m, norm_mul, norm_mul]
    have hzpow : 1 ≤ ‖z ^ ((2 * (m + 1) : ℕ) : ℂ)‖ := by
      rw [Complex.cpow_natCast, norm_pow]
      exact one_le_pow₀ hnorm
    have havg : (1 / 2 : ℝ) ≤
        ‖((1 / (q2_M m : ℝ) : ℝ) : ℂ) * ∑ j ∈ range (q2_M m), z ^ ((q2_eta m j : ℝ) : ℂ)‖ := by
      have hM_ne : (q2_M m : ℂ) ≠ 0 := by exact_mod_cast (q2_M_pos m).ne'
      have hone : (1 : ℂ) = ((1 / (q2_M m : ℝ) : ℝ) : ℂ) * ∑ j ∈ range (q2_M m), (1 : ℂ) := by
        simp [Finset.sum_const, Finset.card_range]
        field_simp [hM_ne]
      have hsub : ‖((1 / (q2_M m : ℝ) : ℝ) : ℂ) *
          (∑ j ∈ range (q2_M m), (z ^ ((q2_eta m j : ℝ) : ℂ) - 1))‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hsum_le : ‖∑ j ∈ range (q2_M m), (z ^ ((q2_eta m j : ℝ) : ℂ) - 1)‖ ≤
            (q2_M m : ℝ) * (1 / 2) := by
          calc ‖∑ j ∈ range (q2_M m), (z ^ ((q2_eta m j : ℝ) : ℂ) - 1)‖
              ≤ ∑ j ∈ range (q2_M m), ‖z ^ ((q2_eta m j : ℝ) : ℂ) - 1‖ := norm_sum_le _ _
            _ ≤ ∑ _j ∈ range (q2_M m), (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hj_lt := mem_range.mp hj
              have hd0 : 0 ≤ ((q2_eta m j : ℚ) : ℝ) := by exact_mod_cast (q2_eta_pos m j).le
              have hdle : ((q2_eta m j : ℚ) : ℝ) ≤ (2⁻¹ : ℝ) ^ (m + 2) := by
                have hq : ((q2_eta m j : ℚ) : ℝ) ≤ ((1 / (2 : ℚ) ^ (m + 2) : ℚ) : ℝ) := by
                  exact_mod_cast q2_eta_le m hj_lt
                simpa [one_div, inv_pow] using hq
              have hd1 : ((q2_eta m j : ℚ) : ℝ) ≤ 1 :=
                hdle.trans (pow_le_one₀ (by positivity) (by norm_num))
              calc ‖z ^ ((q2_eta m j : ℝ) : ℂ) - 1‖
                  ≤ C * ((q2_eta m j : ℚ) : ℝ) := norm_cpow_real_sub_one_le hz0 hd0 hd1
                _ ≤ C * (2⁻¹ : ℝ) ^ (m + 2) := mul_le_mul_of_nonneg_left hdle hC_nonneg
                _ ≤ 1 / 2 := hm0 m hm
            _ = (q2_M m : ℝ) * (1 / 2) := by
              simp [Finset.sum_const, Finset.card_range]
        have hM_neR : (q2_M m : ℝ) ≠ 0 := by exact_mod_cast (q2_M_pos m).ne'
        calc (1 / (q2_M m : ℝ)) * ‖∑ j ∈ range (q2_M m), (z ^ ((q2_eta m j : ℝ) : ℂ) - 1)‖
            ≤ (1 / (q2_M m : ℝ)) * ((q2_M m : ℝ) * (1 / 2)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 1 / 2 := by field_simp [hM_neR]
      have hdecomp : (1 : ℂ) - ((1 / (q2_M m : ℝ) : ℝ) : ℂ) *
          ∑ j ∈ range (q2_M m), z ^ ((q2_eta m j : ℝ) : ℂ) =
          - (((1 / (q2_M m : ℝ) : ℝ) : ℂ) *
            ∑ j ∈ range (q2_M m), (z ^ ((q2_eta m j : ℝ) : ℂ) - 1)) := by
        conv_lhs => rw [hone]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        rw [neg_mul_eq_mul_neg]
        congr 1
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      have htri : (1 : ℝ) ≤
          ‖((1 / (q2_M m : ℝ) : ℝ) : ℂ) * ∑ j ∈ range (q2_M m), z ^ ((q2_eta m j : ℝ) : ℂ)‖ +
          ‖(1 : ℂ) - ((1 / (q2_M m : ℝ) : ℝ) : ℂ) *
            ∑ j ∈ range (q2_M m), z ^ ((q2_eta m j : ℝ) : ℂ)‖ := by
        have := norm_add_le
          (((1 / (q2_M m : ℝ) : ℝ) : ℂ) * ∑ j ∈ range (q2_M m), z ^ ((q2_eta m j : ℝ) : ℂ))
          ((1 : ℂ) - ((1 / (q2_M m : ℝ) : ℝ) : ℂ) * ∑ j ∈ range (q2_M m), z ^ ((q2_eta m j : ℝ) : ℂ))
        simpa [add_sub_cancel, norm_one] using this
      rw [hdecomp, norm_neg] at htri
      linarith
    calc (1 / 2 : ℝ) * ‖1 - z / 3‖
        = ‖1 - z / 3‖ * 1 * (1 / 2 : ℝ) := by ring
      _ ≤ ‖1 - z / 3‖ * ‖z ^ ((2 * (m + 1) : ℕ) : ℂ)‖ *
            ‖((1 / (q2_M m : ℝ) : ℝ) : ℂ) * ∑ j ∈ range (q2_M m), z ^ ((q2_eta m j : ℝ) : ℂ)‖ := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hzpow (norm_nonneg _))
            havg (by norm_num) (by positivity)
  have hpos : 0 < (1 / 2 : ℝ) * ‖1 - z / 3‖ := by
    have : 0 < ‖1 - z / 3‖ := norm_pos_iff.mpr h1z
    linarith
  have hnorm_tend := hdiff_tend.norm
  rw [norm_zero, Metric.tendsto_atTop] at hnorm_tend
  obtain ⟨m1, hm1⟩ := hnorm_tend ((1 / 2 : ℝ) * ‖1 - z / 3‖) hpos
  let m := max m0 m1
  have hl := hlower m (le_max_left m0 m1)
  have hu := hm1 m (le_max_right m0 m1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hu
  linarith

theorem q2_proof :
    ∃ (f : ℕ ≃ PositiveRat) (c : ℕ → ℂ),
      convergenceSet f c = {z | z ∈ Complex.slitPlane ∧ (‖z‖ < 1 ∨ z = 3)} ∧
      (interior (convergenceSet f c)).Nonempty ∧ ¬ IsPathConnected (convergenceSet f c) := by
  have hconv_eq : convergenceSet q2_f q2_c = {z | z ∈ Complex.slitPlane ∧ (‖z‖ < 1 ∨ z = 3)} := by
    ext z
    simp only [convergenceSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hconv⟩
      refine ⟨hz, ?_⟩
      by_cases hn : ‖z‖ < 1
      · exact Or.inl hn
      · by_cases hz3 : z = 3
        · exact Or.inr hz3
        · exact False.elim (q2_diverges_outside z hz (not_lt.mp hn) hz3 hconv)
    · rintro ⟨hz, hnorm | rfl⟩
      · exact ⟨hz, q2_converges_disk z hz hnorm⟩
      · exact ⟨hz, q2_converges_three⟩
  refine ⟨q2_f, q2_c, hconv_eq, ?_, ?_⟩
  · rw [hconv_eq]
    refine ⟨(1 / 2 : ℂ), ?_⟩
    have hball : Metric.ball (1 / 2 : ℂ) (1 / 4) ⊆ {z | z ∈ Complex.slitPlane ∧ (‖z‖ < 1 ∨ z = 3)} := by
      intro z hz
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have hre : 0 < z.re := by
        have h2 : |(z - 1 / 2).re| ≤ ‖z - 1 / 2‖ := Complex.abs_re_le_norm _
        have h3 : z.re - 1 / 2 > -(1 / 4) := by
          have := (abs_lt.mp (lt_of_le_of_lt h2 hz)).1
          simpa using this
        linarith
      have hnorm : ‖z‖ < 1 := by
        calc ‖z‖ = ‖(z - 1 / 2) + 1 / 2‖ := by ring_nf
          _ ≤ ‖z - 1 / 2‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
          _ < 1 / 4 + 1 / 2 := by
            have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
            linarith
          _ < 1 := by norm_num
      exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inl hre), Or.inl hnorm⟩
    exact interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))
  · rw [hconv_eq]
    intro hpc
    have hmem1 : (1 / 2 : ℂ) ∈ {z | z ∈ Complex.slitPlane ∧ (‖z‖ < 1 ∨ z = 3)} := by
      refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num)), Or.inl (by norm_num)⟩
    have hmem3 : (3 : ℂ) ∈ {z | z ∈ Complex.slitPlane ∧ (‖z‖ < 1 ∨ z = 3)} := by
      refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num)), Or.inr rfl⟩
    obtain ⟨γ, hγ⟩ := hpc.joinedIn (1 / 2 : ℂ) hmem1 (3 : ℂ) hmem3
    have hfγ_cont : ContinuousOn (fun t : ℝ => ‖γ.extend t‖) (Set.Icc 0 1) :=
      (γ.continuous_extend.norm).continuousOn
    have h0 : ‖γ.extend 0‖ ≤ 2 := by
      rw [Path.extend_zero]
      norm_num
    have h1 : 2 ≤ ‖γ.extend 1‖ := by
      rw [Path.extend_one]
      norm_num
    obtain ⟨t, ht, htv⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hfγ_cont ⟨h0, h1⟩
    have hmem := hγ ⟨t, ht⟩
    dsimp only at htv
    rw [Path.extend_apply γ ht] at htv
    rcases hmem.2 with hlt | heq
    · linarith
    · rw [heq] at htv
      norm_num at htv

end

end MO390702Proof

theorem OMA.solution : type_of% @OMA.S_mo_390702.main :=
  ⟨MO390702Proof.q1_proof, MO390702Proof.q2_proof⟩
