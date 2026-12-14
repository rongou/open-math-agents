import OMAReductions.R_wp_which_transcendental_numbers_are_exponential_periods_R1
import Mathlib

-- Reduction wp-which-transcendental-numbers-are-exponential-periods.R1.H2.R1

/-!
Structural Sub-Reduction of the Kontsevich-Zagier Conjecture for Euler's Number `e`

Proves unconditionally:
1. Euler's 1737 Irrationality Theorem for `e = Real.exp 1` and Nonzero `ℚ`-Multiples
   (`irrational_exp_one`, `irrational_rat_mul_exp_one`): proves `Irrational (Real.exp 1)` from
   the truncated Taylor series bounds `Real.sum_le_exp_of_nonneg` and `Real.exp_bound`, and
   deduces `Irrational ((q : ℝ) * Real.exp 1)` for every `q : ℚ` with `q ≠ 0`.
2. Unconditional Elimination of `0`-Dimensional Period Integrals (`zero_dim_period_integral_rat`,
   `no_zero_dim_period_eq_irrational`): every rational function integral over any subset
   `D : Set (Fin 0 → ℝ)` evaluates to a rational number (`0` on `∅` and
   `constantCoeff A / constantCoeff B` on `Set.univ`), so no `0`-dimensional period integral can
   equal any irrational target such as `(q : ℝ) * Real.exp 1`.
3. `ℚ`-Semialgebraicity of `n`-Dimensional Rational Hyperrectangles (`isRatSemialgebraic_box`):
   for every `n : ℕ` and `a, b : Fin n → ℚ`, the closed box
   `Set.Icc (fun i : Fin n => (a i : ℝ)) (fun i : Fin n => (b i : ℝ))` satisfies
   `IsRatSemialgebraic n`.

Splits the remaining `1 ≤ n` Kontsevich-Zagier period integrals for `(q : ℝ) * Real.exp 1` into
three regimes:
* `H1`: Multivariate polynomial period integrals (`B = MvPolynomial.C b₀`, `b₀ ≠ 0`) over
  `n`-dimensional rational hyperrectangles across all dimensions `1 ≤ n`.
* `H2`: One-dimensional (`n = 1`) non-box-polynomial rational period integrals (logarithmic /
  Hermite-Lindemann-Baker regime).
* `H3`: Higher-dimensional (`2 ≤ n`) non-box-polynomial rational period integrals (the open
  Kontsevich-Zagier core for `e`).
-/

namespace OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1_H2_R1

open MeasureTheory Set OMA.S_wp_which_transcendental_numbers_are_exponential_periods

/-- Euler's 1737 Irrationality Theorem: `Real.exp 1` is irrational. -/
lemma irrational_exp_one : Irrational (Real.exp 1) := by
  rintro ⟨r, hr⟩
  let d : ℕ := r.den
  let N : ℕ := d + 3
  let F : ℕ := (N - 1).factorial
  let S : ℝ := ∑ m ∈ Finset.range N, (1 : ℝ) ^ m / (m.factorial : ℝ)
  have hd_pos : 0 < d := r.den_pos
  have hle := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) (N + 1)
  rw [Finset.sum_range_succ] at hle
  have hterm_pos : (0 : ℝ) < (1 : ℝ) ^ N / (N.factorial : ℝ) :=
    div_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos N))
  have hdiff_pos : 0 < Real.exp 1 - S := by linarith
  have hbnd := Real.exp_bound (by norm_num : |(1 : ℝ)| ≤ 1) (by omega : 0 < N)
  rw [abs_of_pos hdiff_pos, abs_one, one_pow, one_mul] at hbnd
  have hF_pos : (0 : ℝ) < (F : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (N - 1))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega : 0 < N)
  have hN_fac : N.factorial = N * F := (Nat.mul_factorial_pred (by omega : N ≠ 0)).symm
  have hmul_le :
      (F : ℝ) * (Real.exp 1 - S) ≤ (F : ℝ) * ((N.succ : ℝ) / ((N.factorial : ℝ) * (N : ℝ))) :=
    mul_le_mul_of_nonneg_left hbnd hF_pos.le
  have hrhs_eq :
      (F : ℝ) * ((N.succ : ℝ) / ((N.factorial : ℝ) * (N : ℝ))) =
        ((N : ℝ) + 1) / ((N : ℝ) * (N : ℝ)) := by
    have hfac_cast : (N.factorial : ℝ) * (N : ℝ) = (F : ℝ) * ((N : ℝ) * (N : ℝ)) := by
      rw [hN_fac]
      push_cast
      ring
    rw [hfac_cast, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, ← mul_div_assoc,
      mul_div_mul_left _ _ hF_pos.ne']
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
  have hrhs_lt : ((N : ℝ) + 1) / ((N : ℝ) * (N : ℝ)) < 1 :=
    (div_lt_one (mul_pos hN_pos hN_pos)).mpr (by nlinarith)
  have hgt_zero : 0 < (F : ℝ) * (Real.exp 1 - S) := mul_pos hF_pos hdiff_pos
  have hlt_one : (F : ℝ) * (Real.exp 1 - S) < 1 := by linarith
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hrd : Real.exp 1 * (d : ℝ) = (r.num : ℝ) := by
    rw [← hr, Rat.cast_def]
    exact div_mul_cancel₀ (r.num : ℝ) hd_ne
  rcases (Nat.dvd_factorial hd_pos (by omega : d ≤ N - 1) : d ∣ F) with ⟨k, hk⟩
  have hexp_int : (F : ℝ) * Real.exp 1 = ((r.num * (k : ℤ) : ℤ) : ℝ) := by
    calc (F : ℝ) * Real.exp 1
        = (k : ℝ) * (Real.exp 1 * (d : ℝ)) := by dsimp only [F]; rw [hk, Nat.cast_mul]; ring
      _ = (k : ℝ) * (r.num : ℝ) := by rw [hrd]
      _ = ((r.num * (k : ℤ) : ℤ) : ℝ) := by push_cast; ring
  have hS_nat : ∃ K : ℕ, (F : ℝ) * S = (K : ℝ) := by
    have hterm : ∀ m : ℕ,
        ∃ q : ℕ, m ∈ Finset.range N →
          (F : ℝ) * ((1 : ℝ) ^ m / (m.factorial : ℝ)) = (q : ℝ) := by
      intro m
      by_cases hm : m ∈ Finset.range N
      · have hm_le : m ≤ N - 1 := by
          have hm_lt : m < N := Finset.mem_range.mp hm
          omega
        rcases (Nat.factorial_dvd_factorial hm_le : m.factorial ∣ F) with ⟨q, hq⟩
        refine ⟨q, fun _ => ?_⟩
        have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
        dsimp only [F]
        rw [one_pow, hq, Nat.cast_mul, mul_comm (m.factorial : ℝ) (q : ℝ),
          ← mul_div_assoc, mul_one, mul_div_cancel_right₀ (q : ℝ) hm_ne]
      · exact ⟨0, fun h => absurd h hm⟩
    choose q hq using hterm
    refine ⟨∑ m ∈ Finset.range N, q m, ?_⟩
    rw [Finset.mul_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun m hm => hq m hm
  rcases hS_nat with ⟨K, hK⟩
  have hM_eq : ((r.num * (k : ℤ) - (K : ℤ) : ℤ) : ℝ) = (F : ℝ) * (Real.exp 1 - S) := by
    rw [mul_sub, hexp_int, hK, Int.cast_sub, Int.cast_natCast]
  have hM_pos : (0 : ℤ) < r.num * (k : ℤ) - (K : ℤ) := by
    exact_mod_cast (hM_eq.symm ▸ hgt_zero : (0 : ℝ) < ((r.num * (k : ℤ) - (K : ℤ) : ℤ) : ℝ))
  have hM_lt : r.num * (k : ℤ) - (K : ℤ) < 1 := by
    exact_mod_cast (hM_eq.symm ▸ hlt_one : ((r.num * (k : ℤ) - (K : ℤ) : ℤ) : ℝ) < (1 : ℝ))
  omega

/-- Every nonzero rational multiple `(q : ℝ) * Real.exp 1` of Euler's number `e` is irrational. -/
lemma irrational_rat_mul_exp_one (q : ℚ) (hq : q ≠ 0) :
    Irrational ((q : ℝ) * Real.exp 1) := by
  rintro ⟨r, hr⟩
  have hq' : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
  have hexp_eq : ((r / q : ℚ) : ℝ) = Real.exp 1 := by
    rw [Rat.cast_div]
    exact (div_eq_iff hq').mpr (by linarith)
  exact irrational_exp_one ⟨r / q, hexp_eq⟩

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
`1 ≤ n` never equal `(q : ℝ) * Real.exp 1`. -/
def H1 : Prop :=
  ∀ (q : ℚ), q ≠ 0 → Irrational ((q : ℝ) * Real.exp 1) →
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (a b : Fin n → ℚ) (A : MvPolynomial (Fin n) ℚ) (b₀ : ℚ), b₀ ≠ 0 →
      IntegrableOn (fun x : Fin n → ℝ => MvPolynomial.aeval x A / MvPolynomial.aeval x (MvPolynomial.C b₀))
        (Set.Icc (fun i : Fin n => (a i : ℝ)) (fun i : Fin n => (b i : ℝ))) volume →
      ∫ x in Set.Icc (fun i : Fin n => (a i : ℝ)) (fun i : Fin n => (b i : ℝ)),
        (MvPolynomial.aeval x A / MvPolynomial.aeval x (MvPolynomial.C b₀) : ℝ) ≠ (q : ℝ) * Real.exp 1

/-- One-dimensional non-box-polynomial rational period integrals (`n = 1`, logarithmic /
Hermite-Lindemann-Baker period regime) never equal `(q : ℝ) * Real.exp 1`. -/
def H2 : Prop :=
  (∀ r : ℚ, IsPeriod (r : ℝ)) → ∀ (q : ℚ), q ≠ 0 → Irrational ((q : ℝ) * Real.exp 1) →
    ∀ (D : Set (Fin 1 → ℝ)) (A B : MvPolynomial (Fin 1) ℚ),
      IsRatSemialgebraic 1 D → B ≠ 0 →
      ¬ (∃ (a b : Fin 1 → ℚ) (b₀ : ℚ), b₀ ≠ 0 ∧
          D = Set.Icc (fun i : Fin 1 => (a i : ℝ)) (fun i : Fin 1 => (b i : ℝ)) ∧
          B = MvPolynomial.C b₀) →
      IntegrableOn (fun x : Fin 1 → ℝ => MvPolynomial.aeval x A / MvPolynomial.aeval x B) D volume →
      ∫ x in D, (MvPolynomial.aeval x A / MvPolynomial.aeval x B : ℝ) ≠ (q : ℝ) * Real.exp 1

/-- Higher-dimensional non-box-polynomial rational period integrals (`2 ≤ n`, open
Kontsevich-Zagier core for Euler's number `e`) never equal `(q : ℝ) * Real.exp 1`. -/
def H3 : Prop :=
  (∀ r : ℚ, IsPeriod (r : ℝ)) → ∀ (q : ℚ), q ≠ 0 → Irrational ((q : ℝ) * Real.exp 1) →
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (D : Set (Fin n → ℝ)) (A B : MvPolynomial (Fin n) ℚ),
      IsRatSemialgebraic n D → B ≠ 0 →
      ¬ (∃ (a b : Fin n → ℚ) (b₀ : ℚ), b₀ ≠ 0 ∧
          D = Set.Icc (fun i : Fin n => (a i : ℝ)) (fun i : Fin n => (b i : ℝ)) ∧
          B = MvPolynomial.C b₀) →
      IntegrableOn (fun x : Fin n → ℝ => MvPolynomial.aeval x A / MvPolynomial.aeval x B) D volume →
      ∫ x in D, (MvPolynomial.aeval x A / MvPolynomial.aeval x B : ℝ) ≠ (q : ℝ) * Real.exp 1

theorem main :
    H1 → H2 → H3 →
      OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1.H2 := by
  intro h1 h2 h3 hrat q hq hper
  have hirr : Irrational ((q : ℝ) * Real.exp 1) := irrational_rat_mul_exp_one q hq
  rcases hper with ⟨_ | _ | n, D, A, B, hD, hB, hint, hval⟩
  · exact no_zero_dim_period_eq_irrational hirr D A B hval
  · by_cases hbox :
        ∃ (a b : Fin 1 → ℚ) (b₀ : ℚ), b₀ ≠ 0 ∧
          D = Set.Icc (fun i : Fin 1 => (a i : ℝ)) (fun i : Fin 1 => (b i : ℝ)) ∧
          B = MvPolynomial.C b₀
    · rcases hbox with ⟨a, b, b₀, hb₀, rfl, rfl⟩
      exact h1 q hq hirr 1 (le_refl 1) a b A b₀ hb₀ hint hval
    · exact h2 hrat q hq hirr D A B hD hB hbox hint hval
  · by_cases hbox :
        ∃ (a b : Fin (n + 2) → ℚ) (b₀ : ℚ), b₀ ≠ 0 ∧
          D = Set.Icc (fun i : Fin (n + 2) => (a i : ℝ)) (fun i : Fin (n + 2) => (b i : ℝ)) ∧
          B = MvPolynomial.C b₀
    · rcases hbox with ⟨a, b, b₀, hb₀, rfl, rfl⟩
      exact h1 q hq hirr (n + 2) (by omega) a b A b₀ hb₀ hint hval
    · exact h3 hrat q hq hirr (n + 2) (by omega) D A B hD hB hbox hint hval

end OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1_H2_R1
