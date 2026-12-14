import OMAReductions.R_wp_which_transcendental_numbers_are_exponential_periods_R1
import Mathlib

-- Reduction wp-which-transcendental-numbers-are-exponential-periods.R1.H1.R1

/-!
Structural Sub-Reduction of the Kontsevich-Zagier Conjecture for `1 / π`

Proves unconditionally:
1. Irrationality of Nonzero `ℚ`-Multiples of `1 / π` (`irrational_rat_div_pi`):
   for every `q : ℚ` with `q ≠ 0`, `Irrational ((q : ℝ) / Real.pi)` follows from `irrational_pi`.
2. Unconditional Elimination of `0`-Dimensional Period Integrals (`zero_dim_period_integral_rat`,
   `no_zero_dim_period_eq_irrational`): every rational function integral over any subset
   `D : Set (Fin 0 → ℝ)` evaluates to a rational number (`0` on `∅` and
   `constantCoeff A / constantCoeff B` on `Set.univ`), so no `0`-dimensional period integral can
   equal any irrational target such as `(q : ℝ) / Real.pi`.
3. `ℚ`-Semialgebraicity of `n`-Dimensional Rational Hyperrectangles (`isRatSemialgebraic_box`):
   for every `n : ℕ` and `a, b : Fin n → ℚ`, the closed box
   `Set.Icc (fun i : Fin n => (a i : ℝ)) (fun i : Fin n => (b i : ℝ))` satisfies
   `IsRatSemialgebraic n`.

Splits the remaining `1 ≤ n` Kontsevich-Zagier period integrals for `(q : ℝ) / Real.pi` into
three regimes:
* `H1`: Multivariate polynomial period integrals (`B = MvPolynomial.C b₀`, `b₀ ≠ 0`) over
  `n`-dimensional rational hyperrectangles across all dimensions `1 ≤ n`.
* `H2`: One-dimensional (`n = 1`) non-box-polynomial rational period integrals (logarithmic /
  Baker regime).
* `H3`: Higher-dimensional (`2 ≤ n`) non-box-polynomial rational period integrals (the open
  Kontsevich-Zagier core for `1 / π`).
-/

namespace OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1_H1_R1

open MeasureTheory Set OMA.S_wp_which_transcendental_numbers_are_exponential_periods

/-- Every nonzero rational multiple `(q : ℝ) / Real.pi` of `1 / π` is irrational. -/
lemma irrational_rat_div_pi (q : ℚ) (hq : q ≠ 0) :
    Irrational ((q : ℝ) / Real.pi) := by
  rintro ⟨r, hr⟩
  have hq' : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hr' : (r : ℝ) ≠ 0 := by
    rw [hr]
    exact div_ne_zero hq' hpi
  have hpi_eq : ((q / r : ℚ) : ℝ) = Real.pi := by
    rw [Rat.cast_div]
    have hmul : (r : ℝ) * Real.pi = (q : ℝ) := (eq_div_iff hpi).mp hr
    exact (div_eq_iff hr').mpr (by linarith)
  exact irrational_pi ⟨q / r, hpi_eq⟩

/-- On `Fin 0 → ℝ`, every `ℚ`-polynomial evaluates constantly to its constant coefficient. -/
private lemma aeval_fin0 (x : Fin 0 → ℝ) (P : MvPolynomial (Fin 0) ℚ) :
    (MvPolynomial.aeval x P : ℝ) = ((MvPolynomial.constantCoeff P : ℚ) : ℝ) := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    rw [MvPolynomial.aeval_C, MvPolynomial.constantCoeff_C]
    rfl
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, map_add, hp₁, hp₂, Rat.cast_add]
  | mul_X p₁ i _ =>
    exact Fin.elim0 i

/-- Every `0`-dimensional rational function integral over any domain `D : Set (Fin 0 → ℝ)`
evaluates to a rational number. -/
lemma zero_dim_period_integral_rat (D : Set (Fin 0 → ℝ)) (A B : MvPolynomial (Fin 0) ℚ) :
    ∃ r : ℚ, ∫ x in D, (MvPolynomial.aeval x A / MvPolynomial.aeval x B : ℝ) = (r : ℝ) := by
  by_cases h : (default : Fin 0 → ℝ) ∈ D
  · have hD : D = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      rw [Subsingleton.elim x default]
      exact h
    refine ⟨MvPolynomial.constantCoeff A / MvPolynomial.constantCoeff B, ?_⟩
    have hfn :
        (fun x : Fin 0 → ℝ => (MvPolynomial.aeval x A / MvPolynomial.aeval x B : ℝ)) =
        fun _ => ((MvPolynomial.constantCoeff A / MvPolynomial.constantCoeff B : ℚ) : ℝ) := by
      funext x
      rw [aeval_fin0 x A, aeval_fin0 x B, Rat.cast_div]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]
      simp
    rw [hD, hfn, MeasureTheory.setIntegral_const, Measure.real_def, hvol,
      ENNReal.toReal_one, one_smul]
  · have hD : D = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      rw [Subsingleton.elim x default]
      exact h
    refine ⟨0, ?_⟩
    rw [hD, MeasureTheory.setIntegral_empty, Rat.cast_zero]

/-- Unconditional elimination of `0`-dimensional period integrals: no `0`-dimensional rational
function integral can equal an irrational number. -/
lemma no_zero_dim_period_eq_irrational {α : ℝ} (hα : Irrational α)
    (D : Set (Fin 0 → ℝ)) (A B : MvPolynomial (Fin 0) ℚ) :
    ∫ x in D, (MvPolynomial.aeval x A / MvPolynomial.aeval x B : ℝ) ≠ α := by
  intro heq
  rcases zero_dim_period_integral_rat D A B with ⟨r, hr⟩
  exact hα ⟨r, hr.symm.trans heq⟩

/-- Every `n`-dimensional closed hyperrectangle with rational endpoints `a, b : Fin n → ℚ` is a
`ℚ`-semialgebraic subset of `Fin n → ℝ`. -/
lemma isRatSemialgebraic_box (n : ℕ) (a b : Fin n → ℚ) :
    IsRatSemialgebraic n
      (Set.Icc (fun i : Fin n => (a i : ℝ)) (fun i : Fin n => (b i : ℝ))) := by
  classical
  let S₁ : Finset (MvPolynomial (Fin n) ℚ) :=
    (Finset.univ.image fun i : Fin n => MvPolynomial.X i - MvPolynomial.C (a i)) ∪
      (Finset.univ.image fun i : Fin n => MvPolynomial.C (b i) - MvPolynomial.X i)
  refine ⟨{(S₁, ∅)}, ?_⟩
  ext x
  constructor
  · intro hx
    rw [Set.mem_Icc] at hx
    refine ⟨(S₁, ∅), Finset.mem_singleton_self _, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hp₁ | hp₂
      · rcases Finset.mem_image.mp hp₁ with ⟨i, -, rfl⟩
        have hval : (MvPolynomial.aeval x (MvPolynomial.X i - MvPolynomial.C (a i)) : ℝ) =
            x i - (a i : ℝ) := by
          rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
          rfl
        rw [hval]
        exact sub_nonneg.mpr (hx.1 i)
      · rcases Finset.mem_image.mp hp₂ with ⟨i, -, rfl⟩
        have hval : (MvPolynomial.aeval x (MvPolynomial.C (b i) - MvPolynomial.X i) : ℝ) =
            (b i : ℝ) - x i := by
          rw [map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
          rfl
        rw [hval]
        exact sub_nonneg.mpr (hx.2 i)
    · intro p hp
      exact absurd hp (Finset.notMem_empty p)
  · rintro ⟨S, hS, hle, -⟩
    rw [Finset.mem_singleton.mp hS] at hle
    rw [Set.mem_Icc]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hmem : MvPolynomial.X i - MvPolynomial.C (a i) ∈ S₁ :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have h0 := hle _ hmem
      have hval : (MvPolynomial.aeval x (MvPolynomial.X i - MvPolynomial.C (a i)) : ℝ) =
          x i - (a i : ℝ) := by
        rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
        rfl
      rw [hval] at h0
      exact sub_nonneg.mp h0
    · have hmem : MvPolynomial.C (b i) - MvPolynomial.X i ∈ S₁ :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have h0 := hle _ hmem
      have hval : (MvPolynomial.aeval x (MvPolynomial.C (b i) - MvPolynomial.X i) : ℝ) =
          (b i : ℝ) - x i := by
        rw [map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
        rfl
      rw [hval] at h0
      exact sub_nonneg.mp h0

/-- Multivariate polynomial period integrals (`B = MvPolynomial.C b₀`) over rational
hyperrectangles `Set.Icc (fun i => (a i : ℝ)) (fun i => (b i : ℝ))` across all dimensions
`1 ≤ n` never equal `(q : ℝ) / Real.pi`. -/
def H1 : Prop :=
  ∀ (q : ℚ), q ≠ 0 → Irrational ((q : ℝ) / Real.pi) →
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (a b : Fin n → ℚ) (A : MvPolynomial (Fin n) ℚ) (b₀ : ℚ), b₀ ≠ 0 →
      IntegrableOn (fun x : Fin n → ℝ => MvPolynomial.aeval x A / MvPolynomial.aeval x (MvPolynomial.C b₀))
        (Set.Icc (fun i : Fin n => (a i : ℝ)) (fun i : Fin n => (b i : ℝ))) volume →
      ∫ x in Set.Icc (fun i : Fin n => (a i : ℝ)) (fun i : Fin n => (b i : ℝ)),
        (MvPolynomial.aeval x A / MvPolynomial.aeval x (MvPolynomial.C b₀) : ℝ) ≠ (q : ℝ) / Real.pi

/-- One-dimensional non-box-polynomial rational period integrals (`n = 1`, logarithmic / Baker
period regime) never equal `(q : ℝ) / Real.pi`. -/
def H2 : Prop :=
  IsPeriod Real.pi → ∀ (q : ℚ), q ≠ 0 → Irrational ((q : ℝ) / Real.pi) →
    ∀ (D : Set (Fin 1 → ℝ)) (A B : MvPolynomial (Fin 1) ℚ),
      IsRatSemialgebraic 1 D → B ≠ 0 →
      ¬ (∃ (a b : Fin 1 → ℚ) (b₀ : ℚ), b₀ ≠ 0 ∧
          D = Set.Icc (fun i : Fin 1 => (a i : ℝ)) (fun i : Fin 1 => (b i : ℝ)) ∧
          B = MvPolynomial.C b₀) →
      IntegrableOn (fun x : Fin 1 → ℝ => MvPolynomial.aeval x A / MvPolynomial.aeval x B) D volume →
      ∫ x in D, (MvPolynomial.aeval x A / MvPolynomial.aeval x B : ℝ) ≠ (q : ℝ) / Real.pi

/-- Higher-dimensional non-box-polynomial rational period integrals (`2 ≤ n`, open
Kontsevich-Zagier core for `1 / π`) never equal `(q : ℝ) / Real.pi`. -/
def H3 : Prop :=
  IsPeriod Real.pi → ∀ (q : ℚ), q ≠ 0 → Irrational ((q : ℝ) / Real.pi) →
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (D : Set (Fin n → ℝ)) (A B : MvPolynomial (Fin n) ℚ),
      IsRatSemialgebraic n D → B ≠ 0 →
      ¬ (∃ (a b : Fin n → ℚ) (b₀ : ℚ), b₀ ≠ 0 ∧
          D = Set.Icc (fun i : Fin n => (a i : ℝ)) (fun i : Fin n => (b i : ℝ)) ∧
          B = MvPolynomial.C b₀) →
      IntegrableOn (fun x : Fin n → ℝ => MvPolynomial.aeval x A / MvPolynomial.aeval x B) D volume →
      ∫ x in D, (MvPolynomial.aeval x A / MvPolynomial.aeval x B : ℝ) ≠ (q : ℝ) / Real.pi

theorem main :
    H1 → H2 → H3 →
      OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1.H1 := by
  intro h1 h2 h3 hpi q hq hper
  have hirr : Irrational ((q : ℝ) / Real.pi) := irrational_rat_div_pi q hq
  rcases hper with ⟨_ | _ | n, D, A, B, hD, hB, hint, hval⟩
  · exact no_zero_dim_period_eq_irrational hirr D A B hval
  · by_cases hbox :
        ∃ (a b : Fin 1 → ℚ) (b₀ : ℚ), b₀ ≠ 0 ∧
          D = Set.Icc (fun i : Fin 1 => (a i : ℝ)) (fun i : Fin 1 => (b i : ℝ)) ∧
          B = MvPolynomial.C b₀
    · rcases hbox with ⟨a, b, b₀, hb₀, rfl, rfl⟩
      exact h1 q hq hirr 1 (le_refl 1) a b A b₀ hb₀ hint hval
    · exact h2 hpi q hq hirr D A B hD hB hbox hint hval
  · by_cases hbox :
        ∃ (a b : Fin (n + 2) → ℚ) (b₀ : ℚ), b₀ ≠ 0 ∧
          D = Set.Icc (fun i : Fin (n + 2) => (a i : ℝ)) (fun i : Fin (n + 2) => (b i : ℝ)) ∧
          B = MvPolynomial.C b₀
    · rcases hbox with ⟨a, b, b₀, hb₀, rfl, rfl⟩
      exact h1 q hq hirr (n + 2) (by omega) a b A b₀ hb₀ hint hval
    · exact h3 hpi q hq hirr (n + 2) (by omega) D A B hD hB hbox hint hval

end OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1_H1_R1
