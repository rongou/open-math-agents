import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Reduction of `Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H1.R1.H1` (Matomäki–Radziwiłł–Tao, Theorem A.1, for `10 ≤ h ≤ exp √(log X)`)

Following the proof in Appendix A of Matomäki–Radziwiłł–Tao, *An averaged form of Chowla's conjecture*
(arXiv:1503.05121), and Matomäki–Radziwiłł, *Multiplicative functions in short intervals* (arXiv:1501.04585),
we reduce Theorem A.1 to its three ingredients, applied with `η = 1/12`, `P₁ = (log h)^480`, `Q₁ = h`:
1. (`H1`) **MRT Theorem A.2**: the short-interval mean square restricted to the set `S` of `n ∈ [X, 2X]` with a
   prime factor in each `[P_j, Q_j]` (MRT Definition 2.1: `P_j = exp(j^(4j) (log Q₁)^(j-1) log P₁)`,
   `Q_j = exp(j^(4j+2) (log Q₁)^j)`, all `j` with `Q_j ≤ exp √(log X)`).
2. (`H2`) **Matomäki–Radziwiłł Theorem 3 for `f = 1`**: `S` is equidistributed in almost all short intervals.
3. (`H3`) **MRT Lemma 2.1** (fundamental lemma of sieve theory): `#{n ≤ X : n ∉ S} ≪ (log P₁ / log Q₁) X`.
`main` proves the decomposition `f = 1_S f + 1_{Sᶜ} f`, the bound for the exceptional part via `H2`
and `H3`, the measurability and integrability of the step functions involved, the choice of parameters, and
the trivial range of small `h`.
-/

open Finset

namespace OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-- MRT Theorem A.2 (arXiv:1503.05121, App. A) with `η = 1/12` and `X₀ = X`: the mean square of short
sums of a non-pretentious `f` over the numbers `n ∈ [X, 2X]` with a prime factor in each `[P_j, Q_j]`. -/
def H1 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X h P₁ Q₁ : ℝ, X₁ ≤ X → 3 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ h → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) →
    let S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))}
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∀ M : ℝ, 1 ≤ M →
    (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    (1 / X) * ∫ x in X..(2 * X),
        ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, S.indicator f n‖ ^ 2 ≤
      C * (Real.exp (-M) * M + Real.log h ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
        1 / Real.log X ^ (1 / 50 : ℝ))

/-- Matomäki–Radziwiłł Theorem 3 (arXiv:1501.04585) for `f = 1`, `η = 1/12`: the same set of numbers
with typical factorization is equidistributed in almost all short intervals. -/
def H2 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X h P₁ Q₁ : ℝ, X₁ ≤ X → 3 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ h → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) →
    let S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))}
    (1 / X) * ∫ x in X..(2 * X),
        |(1 / h) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, S.indicator (fun _ => (1 : ℝ)) n -
          (1 / X) * ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator (fun _ => (1 : ℝ)) n| ^ 2 ≤
      C * (Real.log h ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ))

/-- MRT Lemma 2.1 (fundamental lemma of sieve theory): few numbers lack a prime factor in some
`[P_j, Q_j]`. -/
def H3 : Prop :=
  ∃ C X₁ : ℝ, 0 < C ∧ ∀ X X₀ P₁ Q₁ : ℝ, X₁ ≤ X → Real.sqrt X ≤ X₀ → X₀ ≤ X → 10 < P₁ → P₁ < Q₁ →
    Q₁ ≤ Real.exp (Real.sqrt (Real.log X₀)) →
    let S : Set ℕ := {n | ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X₀)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))}
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, Sᶜ.indicator (fun _ => (1 : ℝ)) n ≤
      C * (Real.log P₁ / Real.log Q₁) * X

/-! ## Step functions of `x` through `⌈x⌉₊, ⌊x + h⌋₊` -/

lemma step_meas {E : Type*} [MeasurableSpace E] (F : ℕ → ℕ → E) (h : ℝ) :
    Measurable (fun x : ℝ => F ⌈x⌉₊ ⌊x + h⌋₊) := by
  have h1 : Measurable (fun x : ℝ => (⌈x⌉₊, ⌊x + h⌋₊)) :=
    Nat.measurable_ceil.prodMk (Nat.measurable_floor.comp (measurable_id.add_const h))
  exact (measurable_of_countable (fun p : ℕ × ℕ => F p.1 p.2)).comp h1

lemma step_ii (F : ℕ → ℕ → ℝ) (h B X : ℝ) (hX : X ≤ 2 * X)
    (hF : ∀ x ∈ Set.Ioc X (2 * X), |F ⌈x⌉₊ ⌊x + h⌋₊| ≤ B) :
    IntervalIntegrable (fun x : ℝ => F ⌈x⌉₊ ⌊x + h⌋₊) MeasureTheory.volume X (2 * X) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hX]
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc X (2 * X))) :=
    ⟨by simp⟩
  refine MeasureTheory.Integrable.of_bound (step_meas F h).aestronglyMeasurable B ?_
  exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall fun x hx => by rw [Real.norm_eq_abs]; exact hF x hx)

lemma integral_le_of_pointwise (u v w : ℝ → ℝ) (X a b c : ℝ) (hX : X ≤ 2 * X)
    (hu : IntervalIntegrable u MeasureTheory.volume X (2 * X))
    (hv : IntervalIntegrable v MeasureTheory.volume X (2 * X))
    (hw : IntervalIntegrable w MeasureTheory.volume X (2 * X))
    (hpt : ∀ x ∈ Set.Icc X (2 * X), u x ≤ a * v x + b * w x + c) :
    ∫ x in X..(2 * X), u x ≤
      a * (∫ x in X..(2 * X), v x) + b * (∫ x in X..(2 * X), w x) + c * X := by
  have h1 : ∫ x in X..(2 * X), u x ≤ ∫ x in X..(2 * X), (a * v x + b * w x + c) :=
    intervalIntegral.integral_mono_on hX hu (((hv.const_mul a).add (hw.const_mul b)).add
      intervalIntegrable_const) hpt
  refine h1.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add ((hv.const_mul a).add (hw.const_mul b)) intervalIntegrable_const,
    intervalIntegral.integral_add (hv.const_mul a) (hw.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-! ## Pointwise decomposition -/

lemma pointwise_split (S : Set ℕ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (I : Finset ℕ) (h D : ℝ)
    (hh : 0 < h) :
    ‖(1 / (h : ℂ)) * ∑ n ∈ I, f n‖ ^ 2 ≤
      2 * ‖(1 / (h : ℂ)) * ∑ n ∈ I, S.indicator f n‖ ^ 2 +
        6 * (((I.card : ℝ) / h - 1) ^ 2 + (1 - D) ^ 2 +
          |(1 / h) * ∑ n ∈ I, S.indicator (fun _ => (1 : ℝ)) n - D| ^ 2) := by
  have hnorm : ‖(1 / (h : ℂ))‖ = 1 / h := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  set cS := ∑ n ∈ I, S.indicator (fun _ => (1 : ℝ)) n with hcS
  have hsplit : ∑ n ∈ I, f n = ∑ n ∈ I, S.indicator f n + ∑ n ∈ I, Sᶜ.indicator f n := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => (congrFun (Set.indicator_self_add_compl S f) n).symm
  have hcomp : ‖∑ n ∈ I, Sᶜ.indicator f n‖ ≤ I.card - cS := by
    have e : (I.card : ℝ) - cS = ∑ n ∈ I, Sᶜ.indicator (fun _ => (1 : ℝ)) n := by
      rw [hcS, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hn : n ∈ S <;> simp [Set.indicator, hn]
    rw [e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    by_cases hn : n ∈ S
    · simp [Set.indicator, hn]
    · simp only [Set.indicator, Set.mem_compl_iff, hn, not_false_eq_true, if_true]; exact hf n
  set AS := (1 / (h : ℂ)) * ∑ n ∈ I, S.indicator f n
  set B := (1 / h) * ((I.card : ℝ) - cS) with hB
  have hB0 : 0 ≤ B := by
    rw [hB]; exact mul_nonneg (by positivity) (le_trans (norm_nonneg _) hcomp)
  have hA : ‖(1 / (h : ℂ)) * ∑ n ∈ I, f n‖ ≤ ‖AS‖ + B := by
    rw [hsplit, mul_add]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul, hnorm, hB]
    exact mul_le_mul_of_nonneg_left hcomp (by positivity)
  have hBe : B = ((I.card : ℝ) / h - 1) + (1 - D) + (D - (1 / h) * cS) := by rw [hB]; ring
  have hB2 : B ^ 2 ≤ 3 * (((I.card : ℝ) / h - 1) ^ 2 + (1 - D) ^ 2 + |(1 / h) * cS - D| ^ 2) := by
    rw [hBe, sq_abs]
    nlinarith [sq_nonneg (((I.card : ℝ) / h - 1) - (1 - D)), sq_nonneg ((1 - D) - (D - (1 / h) * cS)),
      sq_nonneg (((I.card : ℝ) / h - 1) - (D - (1 / h) * cS))]
  have h1 : ‖(1 / (h : ℂ)) * ∑ n ∈ I, f n‖ ^ 2 ≤ (‖AS‖ + B) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hA 2
  nlinarith [sq_nonneg (‖AS‖ - B)]

lemma card_window (x h : ℝ) (hx : 0 ≤ x) (hh : 1 ≤ h) :
    |(((Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊).card : ℕ) : ℝ) / h - 1| ≤ 1 / h := by
  have hh0 : 0 < h := by linarith
  have hc1 : (x : ℝ) ≤ ⌈x⌉₊ := Nat.le_ceil x
  have hc2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have hf1 : (⌊x + h⌋₊ : ℝ) ≤ x + h := Nat.floor_le (by linarith)
  have hf2 : x + h - 1 < (⌊x + h⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have hle : ⌈x⌉₊ ≤ ⌊x + h⌋₊ + 1 := by
    have : (⌈x⌉₊ : ℝ) < ⌊x + h⌋₊ + 1 + 1 := by linarith
    have h2 : ⌈x⌉₊ < ⌊x + h⌋₊ + 1 + 1 := by exact_mod_cast this
    have h3 : (⌈x⌉₊ : ℝ) ≤ ⌊x + h⌋₊ + 1 := by linarith
    exact_mod_cast h3
  rw [Nat.card_Icc]
  have hcast : (((⌊x + h⌋₊ + 1 - ⌈x⌉₊ : ℕ)) : ℝ) = ⌊x + h⌋₊ + 1 - ⌈x⌉₊ := by
    rw [Nat.cast_sub hle]; push_cast; ring
  rw [hcast, abs_le]
  constructor
  · rw [show -(1 / h) = (h - 1) / h - 1 by field_simp; ring]
    have : h - 1 ≤ (⌊x + h⌋₊ : ℝ) + 1 - ⌈x⌉₊ := by linarith
    have := div_le_div_of_nonneg_right this hh0.le
    linarith
  · rw [show 1 / h = (h + 1) / h - 1 by field_simp; ring]
    have : (⌊x + h⌋₊ : ℝ) + 1 - ⌈x⌉₊ ≤ h + 1 := by linarith
    have := div_le_div_of_nonneg_right this hh0.le
    linarith

lemma density_bound (c : ℕ → Prop) (X B : ℝ) (hX : 1 ≤ X)
    (hbad : ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, ({n | c n}ᶜ : Set ℕ).indicator (fun _ => (1 : ℝ)) n ≤ B) :
    |1 - (1 / X) * ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
      ({n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ c n} : Set ℕ).indicator (fun _ => (1 : ℝ)) n| ≤ 1 / X + B / X := by
  have hX0 : 0 < X := by linarith
  set I := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊ with hI
  have hcard := card_window X X (by linarith) hX
  rw [show X + X = 2 * X by ring] at hcard
  rw [← hI] at hcard
  have hc : (I.card : ℝ) / X - 1 ≥ -(1 / X) ∧ (I.card : ℝ) / X - 1 ≤ 1 / X := by
    rw [abs_le] at hcard; exact ⟨hcard.1, hcard.2⟩
  have hsplit : ∑ n ∈ I, ({n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ c n} : Set ℕ).indicator (fun _ => (1 : ℝ)) n =
      I.card - ∑ n ∈ I, ({n | c n}ᶜ : Set ℕ).indicator (fun _ => (1 : ℝ)) n := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hI, Finset.mem_Icc] at hn
    have h1 : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (by exact_mod_cast hn.1)
    have h2 : (n : ℝ) ≤ 2 * X := le_trans (by exact_mod_cast hn.2) (Nat.floor_le (by linarith))
    by_cases hcn : c n <;> simp [Set.indicator, hcn, h1, h2]
  have hsub : ∑ n ∈ I, ({n | c n}ᶜ : Set ℕ).indicator (fun _ => (1 : ℝ)) n ≤ B := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) hbad
    · intro n hn
      rw [hI, Finset.mem_Icc] at hn
      rw [Finset.mem_Icc]
      refine ⟨?_, hn.2⟩
      have : 1 ≤ ⌈X⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
      omega
    · intro n _ _
      by_cases hcn : c n <;> simp [Set.indicator, hcn]
  have hnn : 0 ≤ ∑ n ∈ I, ({n | c n}ᶜ : Set ℕ).indicator (fun _ => (1 : ℝ)) n :=
    Finset.sum_nonneg fun n _ => by by_cases hcn : c n <;> simp [Set.indicator, hcn]
  rw [hsplit, abs_le]
  have e : (1 / X) * ((I.card : ℝ) - ∑ n ∈ I, ({n | c n}ᶜ : Set ℕ).indicator (fun _ => (1 : ℝ)) n) =
      (I.card : ℝ) / X - (∑ n ∈ I, ({n | c n}ᶜ : Set ℕ).indicator (fun _ => (1 : ℝ)) n) / X := by
    field_simp
  rw [e]
  have h3 : (∑ n ∈ I, ({n | c n}ᶜ : Set ℕ).indicator (fun _ => (1 : ℝ)) n) / X ≤ B / X :=
    div_le_div_of_nonneg_right hsub hX0.le
  have h4 : 0 ≤ (∑ n ∈ I, ({n | c n}ᶜ : Set ℕ).indicator (fun _ => (1 : ℝ)) n) / X := by positivity
  constructor <;> linarith [hc.1, hc.2]

lemma eventually_log_pow_le_sqrt (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ k ≤ δ * Real.sqrt x := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound hδ
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), Real.rpow_natCast] at hx
  rw [Real.sqrt_eq_rpow]
  exact hx

lemma h_asymp (P₀ : ℝ) : ∃ h₀ : ℝ, 10 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h →
    P₀ ≤ Real.log h ^ (480 : ℕ) ∧ 11 ≤ Real.log h ^ (480 : ℕ) ∧ Real.log h ^ (480 : ℕ) < h ∧
    Real.log h ^ (1 / 3 : ℝ) / (Real.log h ^ (480 : ℕ)) ^ (1 / 12 : ℝ) ≤
      Real.log (Real.log h) ^ 2 / Real.log h ^ 2 ∧
    1 / h ^ 2 ≤ Real.log (Real.log h) ^ 2 / Real.log h ^ 2 ∧ 1 ≤ Real.log (Real.log h) := by
  have e1 : ∀ᶠ h : ℝ in Filter.atTop, max (max P₀ 11) (Real.exp 1) ≤ Real.log h :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop _)
  have e2 := eventually_log_pow_le_sqrt 480 1 one_pos
  have e3 := Filter.eventually_ge_atTop (2 : ℝ)
  obtain ⟨h₁, hh₁⟩ := Filter.eventually_atTop.1 (e1.and (e2.and e3))
  refine ⟨max h₁ 10, le_max_right _ _, fun h hh => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hh₁ h (le_trans (le_max_left _ _) hh)
  set y := Real.log h with hy
  have hy1 : Real.exp 1 ≤ y := le_trans (le_max_right _ _) a1
  have hyP : max P₀ 11 ≤ y := le_trans (le_max_left _ _) a1
  have hey : (1 : ℝ) < Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hy1' : 1 ≤ y := by linarith
  have hly : 1 ≤ Real.log y := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hy1
  have hpow : y ≤ y ^ (480 : ℕ) := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 480 := pow_le_pow_right₀ hy1' (by norm_num)
  have hh0 : 0 < h := by linarith
  have hsq : Real.sqrt h < h := by
    have : 1 < Real.sqrt h := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    nlinarith [Real.mul_self_sqrt hh0.le]
  have hyh : y ≤ h := by
    have := Real.log_le_sub_one_of_pos hh0; linarith
  refine ⟨le_trans (le_trans (le_max_left _ _) hyP) hpow, le_trans (le_trans (le_max_right _ _) hyP) hpow,
    by linarith, ?_, ?_, hly⟩
  · have e : (y ^ (480 : ℕ)) ^ (1 / 12 : ℝ) = y ^ (40 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast]; norm_num
    rw [e]
    have h13 : y ^ (1 / 3 : ℝ) ≤ y := by
      calc y ^ (1 / 3 : ℝ) ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1' (by norm_num)
        _ = y := Real.rpow_one y
    have hy40 : y ^ (3 : ℕ) ≤ y ^ (40 : ℕ) := pow_le_pow_right₀ hy1' (by norm_num)
    have hy0 : 0 < y := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc y ^ (1 / 3 : ℝ) * y ^ 2 ≤ y * y ^ 2 := by gcongr
      _ = y ^ (3 : ℕ) := by ring
      _ ≤ y ^ (40 : ℕ) := hy40
      _ = 1 * y ^ (40 : ℕ) := (one_mul _).symm
      _ ≤ Real.log y ^ 2 * y ^ (40 : ℕ) := by gcongr; nlinarith
  · have hy0 : 0 < y := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * y ^ 2 ≤ Real.log y ^ 2 * y ^ 2 := by gcongr; nlinarith
      _ ≤ Real.log y ^ 2 * h ^ 2 := by gcongr

lemma window_norm (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) (x h : ℝ) (hx : 0 ≤ x) (hh : 1 ≤ h) :
    ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, F n‖ ≤ 2 := by
  have hh0 : 0 < h := by linarith
  have hc := card_window x h hx hh
  rw [abs_le] at hc
  have hcard : (((Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊).card : ℕ) : ℝ) ≤ h + 1 := by
    have := hc.2
    rw [div_sub_one hh0.ne', div_le_div_iff_of_pos_right hh0] at this
    linarith
  rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
  have hs : ‖∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, F n‖ ≤ h + 1 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, ‖F n‖ ≤ ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => hF n
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ h + 1 := hcard
  calc 1 / h * ‖∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, F n‖ ≤ 1 / h * (h + 1) := by gcongr
    _ = 1 + 1 / h := by field_simp
    _ ≤ 2 := by
        have : 1 / h ≤ 1 := by rw [div_le_one hh0]; exact hh
        linarith

lemma small_h_case (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (X h : ℝ) (hX : 1 ≤ X) (hh : 1 ≤ h) :
    (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n‖ ^ 2 ≤ 4 := by
  have hX0 : 0 < X := by linarith
  have hint := step_ii (fun a b => ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc a b, f n‖ ^ 2) h 4 X (by linarith)
    (fun x hx => by
      have := window_norm f hf x h (by linarith [hx.1]) hh
      rw [abs_of_nonneg (by positivity)]
      nlinarith [norm_nonneg ((1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n)])
  have h1 : ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n‖ ^ 2 ≤
      ∫ x in X..(2 * X), (4 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const ?_
    intro x hx
    have := window_norm f hf x h (by linarith [hx.1]) hh
    nlinarith [norm_nonneg ((1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n)]
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  calc (1 / X) * _ ≤ (1 / X) * ((2 * X - X) * 4) := by gcongr
    _ = 4 := by field_simp; ring

lemma core (c : ℕ → Prop) (f : ℕ → ℂ) (hfb : ∀ n, ‖f n‖ ≤ 1) (X h : ℝ) (hX : 1 ≤ X) (hh : 1 ≤ h)
    (K1b K2b B : ℝ)
    (hk1 : (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊,
      ({n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ c n} : Set ℕ).indicator f n‖ ^ 2 ≤ K1b)
    (hk2 : (1 / X) * ∫ x in X..(2 * X),
        |(1 / h) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊,
          ({n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ c n} : Set ℕ).indicator (fun _ => (1 : ℝ)) n -
          (1 / X) * ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
            ({n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ c n} : Set ℕ).indicator (fun _ => (1 : ℝ)) n| ^ 2 ≤ K2b)
    (hk3 : ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, ({n | c n}ᶜ : Set ℕ).indicator (fun _ => (1 : ℝ)) n ≤ B) :
    (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n‖ ^ 2 ≤
      2 * K1b + 6 * K2b + 6 * (1 / h ^ 2 + (1 / X + B / X) ^ 2) := by
  have hX0 : 0 < X := by linarith
  have hh0 : 0 < h := by linarith
  set S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ c n} with hS
  set D := (1 / X) * ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator (fun _ => (1 : ℝ)) n with hD
  have hDb := density_bound c X B hX hk3
  rw [← hS, ← hD] at hDb
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun n _ => Set.indicator_nonneg (fun _ _ => zero_le_one) n) hk3
  have hind1 : ∀ n, ‖S.indicator f n‖ ≤ 1 := by
    intro n; by_cases hn : n ∈ S <;> simp [Set.indicator, hn, hfb n]
  -- real counting window bound
  have hcnt : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 / h) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, S.indicator (fun _ => (1 : ℝ)) n ∧
      (1 / h) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, S.indicator (fun _ => (1 : ℝ)) n ≤ 2 := by
    intro x hx
    have hw := window_norm (fun n => ((S.indicator (fun _ => (1 : ℝ)) n : ℝ) : ℂ))
      (fun n => by by_cases hn : n ∈ S <;> simp [Set.indicator, hn]) x h hx hh
    have hnn : 0 ≤ ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, S.indicator (fun _ => (1 : ℝ)) n :=
      Finset.sum_nonneg fun n _ => Set.indicator_nonneg (fun _ _ => zero_le_one) n
    refine ⟨by positivity, ?_⟩
    rw [← Complex.ofReal_sum, ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hw
    exact hw
  have hD0 : 0 ≤ D ∧ D ≤ 2 := by
    have := hcnt X hX0.le
    have hcd := card_window X X hX0.le hX
    rw [show X + X = 2 * X by ring] at hcd
    have hnn : 0 ≤ ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator (fun _ => (1 : ℝ)) n :=
      Finset.sum_nonneg fun n _ => Set.indicator_nonneg (fun _ _ => zero_le_one) n
    have hle : ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator (fun _ => (1 : ℝ)) n ≤
        ((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      exact Finset.sum_le_sum fun n _ => by by_cases hn : n ∈ S <;> simp [Set.indicator, hn]
    rw [abs_le] at hcd
    have hc2 : ((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).card : ℝ) ≤ 2 * X := by
      have := hcd.2
      rw [div_sub_one hX0.ne', div_le_div_iff_of_pos_right hX0] at this
      linarith
    refine ⟨by rw [hD]; positivity, ?_⟩
    rw [hD]
    calc (1 / X) * _ ≤ (1 / X) * (2 * X) := by gcongr; linarith
      _ = 2 := by field_simp
  -- integrability
  have hu := step_ii (fun a b => ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc a b, f n‖ ^ 2) h 4 X (by linarith)
    (fun x hx => by
      have := window_norm f hfb x h (by linarith [hx.1]) hh
      rw [abs_of_nonneg (by positivity)]
      nlinarith [norm_nonneg ((1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n)])
  have hv := step_ii (fun a b => ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc a b, S.indicator f n‖ ^ 2) h 4 X
    (by linarith) (fun x hx => by
      have := window_norm (S.indicator f) hind1 x h (by linarith [hx.1]) hh
      rw [abs_of_nonneg (by positivity)]
      nlinarith [norm_nonneg ((1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, S.indicator f n)])
  have hw := step_ii (fun a b => |(1 / h) * ∑ n ∈ Finset.Icc a b, S.indicator (fun _ => (1 : ℝ)) n - D| ^ 2)
    h 4 X (by linarith) (fun x hx => by
      obtain ⟨c1, c2⟩ := hcnt x (by linarith [hx.1])
      rw [abs_of_nonneg (by positivity), sq_abs]
      nlinarith [hD0.1, hD0.2])
  have hpt : ∀ x ∈ Set.Icc X (2 * X),
      ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n‖ ^ 2 ≤
        2 * ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, S.indicator f n‖ ^ 2 +
        6 * |(1 / h) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, S.indicator (fun _ => (1 : ℝ)) n - D| ^ 2 +
        6 * (1 / h ^ 2 + (1 / X + B / X) ^ 2) := by
    intro x hx
    have h1 := pointwise_split S f hfb (Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊) h D hh0
    have h2 := card_window x h (by linarith [hx.1]) hh
    have h3 : (((Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊).card : ℝ) / h - 1) ^ 2 ≤ 1 / h ^ 2 := by
      rw [← sq_abs, one_div, ← inv_pow, ← one_div]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h4 : (1 - D) ^ 2 ≤ (1 / X + B / X) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hDb 2
    linarith
  have hint := integral_le_of_pointwise _ _ _ X 2 6 (6 * (1 / h ^ 2 + (1 / X + B / X) ^ 2)) (by linarith)
    hu hv hw hpt
  have hk2' : (1 / X) * ∫ x in X..(2 * X),
      |(1 / h) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, S.indicator (fun _ => (1 : ℝ)) n - D| ^ 2 ≤ K2b := hk2
  calc (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n‖ ^ 2
      ≤ (1 / X) * (2 * (∫ x in X..(2 * X),
          ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, S.indicator f n‖ ^ 2) +
        6 * (∫ x in X..(2 * X),
          |(1 / h) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, S.indicator (fun _ => (1 : ℝ)) n - D| ^ 2) +
        6 * (1 / h ^ 2 + (1 / X + B / X) ^ 2) * X) := by gcongr
    _ = 2 * ((1 / X) * ∫ x in X..(2 * X),
          ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, S.indicator f n‖ ^ 2) +
        6 * ((1 / X) * ∫ x in X..(2 * X),
          |(1 / h) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, S.indicator (fun _ => (1 : ℝ)) n - D| ^ 2) +
        6 * (1 / h ^ 2 + (1 / X + B / X) ^ 2) := by field_simp
    _ ≤ 2 * K1b + 6 * K2b + 6 * (1 / h ^ 2 + (1 / X + B / X) ^ 2) := by
        have := hk1
        linarith

lemma final_num (C₁ C₂ C₃ C EM u Lx r X ρ hinv : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hEM : 0 ≤ EM)
    (hu : 0 ≤ u) (hLx : 0 ≤ Lx) (hr : r ≤ u) (hh : hinv ≤ u) (hXL : 1 / X ^ 2 ≤ Lx)
    (hρ : ρ ^ 2 = 480 ^ 2 * u) (hC : 2 * C₁ + 6 * C₂ + 18 + 48 * 480 ^ 2 * C₃ ^ 2 ≤ C) :
    2 * (C₁ * (EM + r + Lx)) + 6 * (C₂ * (r + Lx)) + 6 * (hinv + (1 / X + 2 * C₃ * ρ) ^ 2) ≤
      C * (EM + u + Lx) := by
  have h1 : (1 / X + 2 * C₃ * ρ) ^ 2 ≤ 2 * Lx + 8 * 480 ^ 2 * C₃ ^ 2 * u := by
    have : (1 / X + 2 * C₃ * ρ) ^ 2 ≤ 2 * (1 / X) ^ 2 + 2 * (2 * C₃ * ρ) ^ 2 := by
      nlinarith [sq_nonneg (1 / X - 2 * C₃ * ρ)]
    have e : (2 * C₃ * ρ) ^ 2 = 4 * C₃ ^ 2 * ρ ^ 2 := by ring
    rw [e, hρ, div_pow, one_pow] at this
    linarith
  have h2 : C₁ * r ≤ C₁ * u := mul_le_mul_of_nonneg_left hr hC₁
  have h3 : C₂ * r ≤ C₂ * u := mul_le_mul_of_nonneg_left hr hC₂
  have hC3 : 0 ≤ C₃ ^ 2 * u := by positivity
  have h4 : (2 * C₁ + 6 * C₂ + 18 + 48 * 480 ^ 2 * C₃ ^ 2) * (EM + u + Lx) ≤ C * (EM + u + Lx) :=
    mul_le_mul_of_nonneg_right hC (by positivity)
  nlinarith [mul_nonneg hC₁ hEM, mul_nonneg hC₂ hEM, mul_nonneg hC₂ hLx, mul_nonneg hC₁ hLx,
    mul_nonneg hC₁ hu, mul_nonneg (sq_nonneg C₃) hEM, mul_nonneg (sq_nonneg C₃) hLx]

lemma XL_bound (X : ℝ) (hX : 2 ≤ X) : 1 / X ^ 2 ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by
  have hX0 : 0 < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have hlX : Real.log X ≤ X := by have := Real.log_le_sub_one_of_pos hX0; linarith
  have h1 : Real.log X ^ (1 / 50 : ℝ) ≤ X ^ 2 := by
    rcases le_total (Real.log X) 1 with h | h
    · calc Real.log X ^ (1 / 50 : ℝ) ≤ 1 := Real.rpow_le_one hl.le h (by norm_num)
        _ ≤ X ^ 2 := by nlinarith
    · calc Real.log X ^ (1 / 50 : ℝ) ≤ Real.log X ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h (by norm_num)
        _ = Real.log X := Real.rpow_one _
        _ ≤ X := hlX
        _ ≤ X ^ 2 := by nlinarith
  exact one_div_le_one_div_of_le (by positivity) h1

theorem main : H1 → H2 → H3 → OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨C₁, P₀₁, X₁₁, hC₁, hK1⟩ ⟨C₂, P₀₂, X₁₂, hC₂, hK2⟩ ⟨C₃, X₁₃, hC₃, hK3⟩
  obtain ⟨h₀, hh₀10, hh₀⟩ := h_asymp (max P₀₁ P₀₂)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := 4 * Real.log h₀ ^ 2 / Real.log 2 ^ 2 + (2 * C₁ + 6 * C₂ + 18 + 48 * 480 ^ 2 * C₃ ^ 2)
    with hCdef
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, max (max X₁₁ X₁₂) (max X₁₃ 3),
    fun X h hX h10 hhX f hf1 hfm hfb M hM1 hMhyp => ?_⟩
  have hX3 : 3 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX2 : 2 ≤ X := by linarith
  have hX11 : X₁₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX12 : X₁₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX13 : X₁₃ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hLX : 0 < Real.log X := Real.log_pos (by linarith)
  have hEM : 0 ≤ Real.exp (-M) * M := by positivity
  have hLx0 : 0 ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by positivity
  have he2 : Real.exp 2 ≤ 10 := by
    have := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlh2 : 2 ≤ Real.log h := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) (by linarith)
  have hu0 : 0 ≤ Real.log (Real.log h) ^ 2 / Real.log h ^ 2 := by positivity
  rcases lt_or_ge h h₀ with hsmall | hbig
  · have hs := small_h_case f hfb X h (by linarith) (by linarith)
    have hll : Real.log 2 ≤ Real.log (Real.log h) := Real.log_le_log (by norm_num) hlh2
    have hlh0 : Real.log h ≤ Real.log h₀ := Real.log_le_log (by linarith) hsmall.le
    have hu : Real.log 2 ^ 2 / Real.log h₀ ^ 2 ≤ Real.log (Real.log h) ^ 2 / Real.log h ^ 2 := by
      gcongr
    have hlh0p : 0 < Real.log h₀ := by linarith
    have h4 : 4 ≤ C * (Real.log (Real.log h) ^ 2 / Real.log h ^ 2) := by
      have : 4 = 4 * Real.log h₀ ^ 2 / Real.log 2 ^ 2 * (Real.log 2 ^ 2 / Real.log h₀ ^ 2) := by
        field_simp
      rw [this]
      have hpos : 0 ≤ 2 * C₁ + 6 * C₂ + 18 + 48 * 480 ^ 2 * C₃ ^ 2 := by positivity
      calc 4 * Real.log h₀ ^ 2 / Real.log 2 ^ 2 * (Real.log 2 ^ 2 / Real.log h₀ ^ 2)
          ≤ 4 * Real.log h₀ ^ 2 / Real.log 2 ^ 2 * (Real.log (Real.log h) ^ 2 / Real.log h ^ 2) := by
            gcongr
        _ ≤ C * (Real.log (Real.log h) ^ 2 / Real.log h ^ 2) := by
            gcongr; rw [hCdef]; linarith
    have : C * (Real.log (Real.log h) ^ 2 / Real.log h ^ 2) ≤
        C * (Real.exp (-M) * M + Real.log (Real.log h) ^ 2 / Real.log h ^ 2 +
          1 / Real.log X ^ (1 / 50 : ℝ)) := by gcongr; linarith
    linarith
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hh₀ h hbig
    set P₁ := Real.log h ^ (480 : ℕ) with hP₁
    have k1 := hK1 X h P₁ h hX11 (by linarith) hhX (le_trans (le_max_left _ _) a1) le_rfl a3.le le_rfl hhX
    have k2 := hK2 X h P₁ h hX12 (by linarith) hhX (le_trans (le_max_right _ _) a1) le_rfl a3.le le_rfl hhX
    have hsq2 : Real.sqrt (2 * X) ≤ X := by
      calc Real.sqrt (2 * X) ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = X := Real.sqrt_sq (by linarith)
    have k3 := hK3 (2 * X) X P₁ h (by linarith) hsq2 (by linarith) (by linarith) a3 hhX
    dsimp only at k1 k2 k3
    have k1' := k1 f hf1 hfm hfb M hM1 hMhyp
    have hcore := core _ f hfb X h (by linarith) (by linarith) _ _ _ k1' k2 k3
    have hρ : Real.log P₁ / Real.log h = 480 * (Real.log (Real.log h) / Real.log h) := by
      rw [hP₁, Real.log_pow]; push_cast; ring
    have hBX : C₃ * (Real.log P₁ / Real.log h) * (2 * X) / X =
        2 * C₃ * (480 * (Real.log (Real.log h) / Real.log h)) := by
      rw [hρ]; field_simp
    rw [hBX] at hcore
    refine hcore.trans ?_
    have hfin := final_num C₁ C₂ C₃ C (Real.exp (-M) * M) (Real.log (Real.log h) ^ 2 / Real.log h ^ 2)
      (1 / Real.log X ^ (1 / 50 : ℝ)) (Real.log h ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) X
      (480 * (Real.log (Real.log h) / Real.log h)) (1 / h ^ 2) hC₁.le hC₂.le hEM hu0 hLx0 a4 a5
      (XL_bound X hX2) (by ring) (by
        rw [hCdef]
        have : 0 ≤ 4 * Real.log h₀ ^ 2 / Real.log 2 ^ 2 := by positivity
        linarith)
    linarith

end OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1
