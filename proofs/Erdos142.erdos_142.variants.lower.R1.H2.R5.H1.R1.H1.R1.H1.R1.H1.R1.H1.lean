import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R5_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/- Published progression mathematics by OpenAI. Registry port and source extraction
by Thomas Fredrickson with Codex. Registry reduction R3 by @mucoucah. -/

section
namespace OAI

section

open scoped BigOperators ComplexConjugate ENNReal Real

open Finset Function MeasureTheory Set

namespace Erdos3.CircleFourier

noncomputable section

abbrev Circle := UnitAddCircle

abbrev q6 : Measure Circle := AddCircle.haarAddCircle

def q18 (x : Circle) : ℝ := ‖x‖

theorem q96 (x : Circle) : 0 ≤ q18 x := norm_nonneg x

theorem q95 (x : Circle) : q18 x ≤ 1 / 2 := by
  simpa [q18] using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := x)

@[simp]
theorem q103 (x : ℝ) :
    q18 (x : Circle) = |x - round x| := by
  simp [q18, UnitAddCircle.norm_eq]

def character (x : Circle) : ℂ := AddCircle.toCircle x

@[simp]
theorem character_zero : character 0 = 1 := by
  simp [character]

@[simp]
theorem character_add (x y : Circle) : character (x + y) = character x * character y := by
  unfold character
  rw [AddCircle.toCircle_add]
  rfl

@[simp]
theorem character_neg (x : Circle) : character (-x) = star (character x) := by
  unfold character
  rw [AddCircle.toCircle_neg, _root_.Circle.coe_inv, Complex.inv_def,
    _root_.Circle.normSq_coe]
  simp

@[simp]
theorem q116 (n : ℕ) (x : Circle) : character (n • x) = character x ^ n := by
  unfold character
  rw [AddCircle.toCircle_nsmul]
  rfl

@[simp]
theorem character_zsmul (n : ℤ) (x : Circle) : character (n • x) = character x ^ n := by
  unfold character
  rw [AddCircle.toCircle_zsmul]
  rfl

@[simp]
theorem q48 (x : Circle) : ‖character x‖ = 1 := by
  exact Circle.norm_coe _

def q1 (N : ℕ) (x : Circle) : ℂ :=
  ∑ n ∈ range N, character (n • x)

theorem q82 (N : ℕ) (x : Circle) :
    q1 N x * (character x - 1) = character (N • x) - 1 := by
  simp only [q1, q116]
  exact geom_sum_mul (character x) N

theorem q72 (x : Circle) : ‖character x - 1‖ ≤ 2 := by
  calc
    ‖character x - 1‖ ≤ ‖character x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num

theorem q36 (x : Circle) :
    4 * q18 x ≤ ‖character x - 1‖ := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  let y : ℝ := r - round r
  have hyabs : |y| ≤ 1 / 2 := by
    simpa [y] using abs_sub_round r
  have hypi_abs : |π * y| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hsin : 2 * |y| ≤ |Real.sin (π * y)| := by
    have h := Real.mul_abs_le_abs_sin hypi_abs
    calc
      2 * |y| = (2 / π) * |π * y| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        field_simp [Real.pi_ne_zero]
      _ ≤ |Real.sin (π * y)| := h
  have hry : (r : Circle) = (y : Circle) := by
    simp [y, sub_eq_add_neg]
  have hcharacter :
      character (y : Circle) = Complex.exp (Complex.I * (2 * π * y : ℝ)) := by
    unfold character
    rw [AddCircle.toCircle, Function.Periodic.lift_coe, Circle.coe_exp]
    congr 1
    push_cast
    ring
  rw [q103]
  change 4 * |y| ≤ _
  rw [hry, hcharacter, Complex.norm_exp_I_mul_ofReal_sub_one]
  change 4 * |y| ≤ |2 * Real.sin ((2 * π * y) / 2)|
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    4 * |y| = 2 * (2 * |y|) := by ring
    _ ≤ 2 * |Real.sin (π * y)| :=
      mul_le_mul_of_nonneg_left hsin (by norm_num)
    _ = 2 * |Real.sin ((2 * π * y) / 2)| := by ring_nf

theorem q32
    (N : ℕ) (x : Circle) :
    2 * q18 x * ‖q1 N x‖ ≤ 1 := by
  have hprod :
      ‖q1 N x‖ * ‖character x - 1‖ ≤ 2 := by
    rw [← norm_mul, q82]
    exact q72 _
  have hden := q36 x
  have hnorm : 0 ≤ ‖q1 N x‖ := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hden hnorm]

theorem q61 (N : ℕ) (x : Circle) :
    q1 N x = ∑ n : Fin N, character ((n : ℕ) • x) := by
  rw [Finset.sum_fin_eq_sum_range]
  rw [q1]
  apply Finset.sum_congr rfl
  intro n hn
  simp [Finset.mem_range.mp hn]

end
end Erdos3.CircleFourier

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem q47 {X : Type*} [Fintype X] (f : X → ℝ) :
    (((𝔼 x, f x) : ℝ) : ℂ) = 𝔼 x, (f x : ℂ) := by
  simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast]

theorem q55 {X : Type*} [Fintype X]
    (f : X → ℝ) {epsilon : ℝ} (h : ‖(𝔼 x, (f x : ℂ)) - 1‖ ≤ epsilon) :
    (𝔼 x, f x) ≤ 1 + epsilon := by
  rw [← q47, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  linarith [(abs_le.mp h).2]

end Erdos3

end

end OAI
end

section
namespace OAI

section

open scoped BigOperators ComplexConjugate ENNReal Real
open Finset Function MeasureTheory Set

namespace Erdos3.CircleFourier

noncomputable section

def q4 {N : ℕ} (p : Fin N × Fin N) : ℤ :=
  (p.1.val : ℤ) - p.2.val

def q5 (N : ℕ) : Finset ℤ := by
  classical
  exact (Finset.univ : Finset (Fin N × Fin N)).image q4

def q7 (N : ℕ) (h : ℤ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun p : Fin N × Fin N =>
    q4 p = h).card : ℝ) / N

def q3 (N : ℕ) (x : Circle) : ℝ :=
  (∑ h ∈ q5 N,
    (q7 N h : ℂ) * character (h • x)).re

private lemma q117 (N : ℕ) (x : Circle) :
    ∑ h ∈ q5 N,
        (∑ p ∈ (Finset.univ.filter fun p : Fin N × Fin N =>
          q4 p = h), character (q4 p • x)) =
      ∑ p : Fin N × Fin N, character (q4 p • x) := by
  classical
  rw [Finset.sum_fiberwise_eq_sum_filter]
  rw [Finset.filter_eq_self.2]
  intro p hp
  simp only [q5, Finset.mem_image]
  exact ⟨p, Finset.mem_univ _, rfl⟩

private lemma q112 (N : ℕ) (x : Circle) :
    ∑ p : Fin N × Fin N, character (q4 p • x) =
      (∑ j : Fin N, character ((j.val : ℤ) • x)) *
        (∑ k : Fin N, character ((-(k.val : ℤ)) • x)) := by
  calc
    _ = ∑ j : Fin N, ∑ k : Fin N,
        character (q4 (j, k) • x) := by
      exact Fintype.sum_prod_type (γ := ℂ)
        (fun p : Fin N × Fin N => character (q4 p • x))
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [← character_add]
      congr 2
      simp only [q4, sub_eq_add_neg, add_smul]

private lemma q100 (N : ℕ) (x : Circle) :
    (∑ k : Fin N, character ((-(k.val : ℤ)) • x)) =
      star (∑ k : Fin N, character ((k.val : ℤ) • x)) := by
  change (∑ k : Fin N, character ((-(k.val : ℤ)) • x)) =
    (starRingEnd ℂ) (∑ k : Fin N, character ((k.val : ℤ) • x))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  change AddCircle.toCircle ((-(k.val : ℤ)) • x) =
    (starRingEnd ℂ) (AddCircle.toCircle ((k.val : ℤ) • x))
  rw [neg_smul, AddCircle.toCircle_neg]
  exact _root_.Circle.coe_inv_eq_conj _

private lemma q101 (N : ℕ) (x : Circle) :
    (∑ k : Fin N, character ((k.val : ℤ) • x)) =
      q1 N x := by
  rw [q61]
  apply Finset.sum_congr rfl
  intro k hk
  rw [natCast_zsmul]

private lemma q83 (N : ℕ) (x : Circle) :
    ∑ p : Fin N × Fin N, character (q4 p • x) =
      (‖q1 N x‖ ^ 2 : ℝ) := by
  rw [q112, q100, q101]
  change q1 N x *
    (starRingEnd ℂ) (q1 N x) = _
  rw [Complex.mul_conj]
  norm_cast
  exact Complex.sq_norm _ |>.symm

lemma q37 (N : ℕ) (x : Circle) :
    ∑ h ∈ q5 N,
        (q7 N h : ℂ) * character (h • x) =
      ((‖q1 N x‖ ^ 2 / N : ℝ) : ℂ) := by
  classical
  rw [Complex.ofReal_div]
  push_cast
  have hpair := q83 N x
  rw [← Complex.ofReal_pow, ← hpair, ← q117 N x, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h hh
  rw [q7, Complex.ofReal_div]
  push_cast
  rw [div_mul_eq_mul_div]
  congr 1
  calc
    (#{p : Fin N × Fin N | q4 p = h} : ℂ) *
        character (h • x) =
        ∑ p with q4 p = h, character (h • x) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ p with q4 p = h,
        character (q4 p • x) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]

lemma q28 (N : ℕ) (x : Circle) :
    q3 N x = ‖q1 N x‖ ^ 2 / N := by
  have h := congrArg Complex.re (q37 N x)
  simpa only [q3, Complex.ofReal_re] using h

lemma q13 (N : ℕ) (x : Circle) :
    0 ≤ q3 N x := by
  rw [q28]
  positivity

lemma q66 {N : ℕ} (hN : 0 < N)
    {η : ℝ} (hη : 0 < η) {x : Circle} (hx : η ≤ q18 x) :
    q3 N x ≤ 1 / (4 * N * η ^ 2) := by
  rw [q28]
  have hgeom :=
    q32 N x
  have hnorm := norm_nonneg (q1 N x)
  have hdist := q96 x
  have hbound : 2 * η * ‖q1 N x‖ ≤ 1 := by nlinarith
  have hsquare : 4 * η ^ 2 * ‖q1 N x‖ ^ 2 ≤ 1 := by
    have hs := mul_self_le_mul_self (mul_nonneg (by positivity) hnorm) hbound
    nlinarith
  have hn2 : ‖q1 N x‖ ^ 2 ≤ 1 / (4 * η ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * η ^ 2)]
    nlinarith
  calc
    ‖q1 N x‖ ^ 2 / (N : ℝ) ≤
        (1 / (4 * η ^ 2)) / N := by gcongr
    _ = 1 / (4 * N * η ^ 2) := by field_simp

private lemma q109 (h : ℤ) :
    ∫ x : Circle, character (h • x) ∂q6 = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0
  · subst h
    simp
  · simp only [hh, ↓reduceIte]
    exact integral_eq_zero_of_add_right_eq_neg (μ := q6)
      (fourier_add_half_inv_index hh (by norm_num))

lemma q27 {N : ℕ} (hN : 0 < N) :
    ∫ x : Circle, q3 N x ∂q6 = 1 := by
  simp_rw [q3]
  have hterm : ∀ h ∈ q5 N,
      Integrable (fun x : Circle =>
        (q7 N h : ℂ) * character (h • x)) q6 := by
    intro h hh
    apply Integrable.const_mul
    apply Integrable.of_bound (fourier h).continuous.aestronglyMeasurable 1
    exact ae_of_all _ fun x => (q48 (h • x)).le
  have hint : Integrable (fun x : Circle =>
      ∑ h ∈ q5 N,
        (q7 N h : ℂ) * character (h • x)) q6 := by
    have hi := integrable_finsetSum' (q5 N) hterm
    have heq : (∑ h ∈ q5 N,
        fun x : Circle => (q7 N h : ℂ) * character (h • x)) =
        fun x : Circle => ∑ h ∈ q5 N,
          (q7 N h : ℂ) * character (h • x) := by
      funext x
      exact Finset.sum_apply x (q5 N) _
    rw [← heq]
    exact hi
  calc
    (∫ x : Circle, (∑ h ∈ q5 N,
        (q7 N h : ℂ) * character (h • x)).re ∂q6) =
        (∫ x : Circle, ∑ h ∈ q5 N,
          (q7 N h : ℂ) * character (h • x) ∂q6).re :=
      integral_re hint
    _ = 1 := by
      rw [integral_finsetSum (q5 N) hterm]
      simp_rw [integral_const_mul, q109]
      rw [Finset.sum_eq_single 0]
      · rw [if_pos rfl, mul_one]
        unfold q7 q4
        have hdiag : (Finset.univ.filter fun p : Fin N × Fin N =>
            (p.1.val : ℤ) - p.2.val = 0).card = N := by
          rw [show (Finset.univ.filter fun p : Fin N × Fin N =>
              (p.1.val : ℤ) - p.2.val = 0) =
              Finset.univ.image (fun j : Fin N => (j, j)) by
            ext p
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_image]
            constructor
            · intro hp
              have : p.1 = p.2 := by
                apply Fin.ext
                omega
              exact ⟨p.1, by ext <;> simp [this]⟩
            · rintro ⟨j, -, rfl⟩
              simp]
          calc
            (Finset.univ.image (fun j : Fin N => (j, j))).card =
                (Finset.univ : Finset (Fin N)).card :=
              Finset.card_image_of_injective _ fun i j h => by
                simpa using congrArg Prod.fst h
            _ = N := by simp
        rw [hdiag, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))]
        norm_num
      · intro h hh hne
        rw [if_neg hne, mul_zero]
      · intro hz
        exfalso
        apply hz
        unfold q5
        apply Finset.mem_image.2
        exact ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _,
          by simp [q4]⟩

private lemma q104 (N : ℕ) (h : ℤ) :
    (Finset.univ.filter fun p : Fin N × Fin N =>
      q4 p = h).card ≤ N := by
  let s := Finset.univ.filter fun p : Fin N × Fin N => q4 p = h
  calc
    s.card ≤ (Finset.univ : Finset (Fin N)).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro p hp
        exact Finset.mem_univ _
      · intro p hp q hq hpq
        apply Prod.ext hpq
        apply Fin.ext
        have hpf := (Finset.mem_filter.mp hp).2
        have hqf := (Finset.mem_filter.mp hq).2
        unfold q4 at hpf hqf
        omega
    _ = N := by simp

lemma q42 (N : ℕ) (h : ℤ) :
    0 ≤ q7 N h := by
  unfold q7
  positivity

lemma q43 {N : ℕ} (hN : 0 < N) (h : ℤ) :
    q7 N h ≤ 1 := by
  unfold q7
  rw [div_le_one (Nat.cast_pos.mpr hN)]
  exact_mod_cast q104 N h

lemma q8 (N : ℕ) : Continuous (q3 N) := by
  rw [show q3 N = fun x =>
      ‖q1 N x‖ ^ 2 / N by
    funext x
    exact q28 N x]
  apply Continuous.div_const
  apply Continuous.pow
  apply Continuous.norm
  unfold q1
  apply continuous_finsetSum
  intro n hn
  unfold character
  exact continuous_subtype_val.comp
    (AddCircle.continuous_toCircle.comp (continuous_nsmul n))

end
end Erdos3.CircleFourier

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CircleFourier

open MeasureTheory
open scoped BigOperators

theorem q67 {N : ℕ} {h : ℤ} (hh : h ∈ q5 N) :
    |h| < (N : ℤ) := by
  classical
  obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hh
  unfold q4
  rw [abs_lt]
  constructor <;> omega

theorem q87 (N : ℕ) : (q5 N).card ≤ N ^ 2 := by
  classical
  exact (Finset.card_image_le).trans_eq (by simp [pow_two])

theorem q2 {E : Type*} [NormedAddCommGroup E]
    {f : Circle → E} (hf : Continuous f) : Integrable f q6 :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

noncomputable def q34 (N : ℕ) : ℝ :=
  ∫ x : Circle, ‖x‖ * q3 N x ∂q6

theorem q105 {N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η) :
    q34 N ≤ η + 1 / (8 * N * η ^ 2) := by
  have hpoint (x : Circle) : ‖x‖ * q3 N x ≤
      η * q3 N x + 1 / (8 * N * η ^ 2) := by
    by_cases hx : ‖x‖ < η
    · have h := mul_le_mul_of_nonneg_right hx.le (q13 N x)
      exact h.trans (le_add_of_nonneg_right (by positivity))
    · have htail := q66 hN hη (le_of_not_gt hx)
      have hnorm : ‖x‖ ≤ 1 / 2 := q95 x
      have hprod := mul_le_mul hnorm htail (q13 N x) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have heq : (1 / 2 : ℝ) * (1 / (4 * N * η ^ 2)) = 1 / (8 * N * η ^ 2) := by ring
      rw [heq] at hprod
      exact hprod.trans (le_add_of_nonneg_left (mul_nonneg hη.le (q13 N x)))
  have hi : Integrable (fun x : Circle => ‖x‖ * q3 N x) q6 :=
    q2 (continuous_norm.mul (q8 N))
  have hj : Integrable (fun x : Circle => η * q3 N x + 1 / (8 * N * η ^ 2)) q6 :=
    q2 ((continuous_const.mul (q8 N)).add continuous_const)
  calc
    q34 N ≤ ∫ x : Circle,
        η * q3 N x + 1 / (8 * N * η ^ 2) ∂q6 := integral_mono hi hj hpoint
    _ = η + 1 / (8 * N * η ^ 2) := by
      have hk : Integrable (fun x : Circle => η * q3 N x) q6 :=
        q2 (continuous_const.mul (q8 N))
      rw [integral_add hk (integrable_const _),
        integral_const_mul, q27 hN]
      simp

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def q12 (N : ℕ) (f : Circle → E) : E :=
  ∫ t : Circle, q3 N t • f t ∂q6

theorem q97 {N : ℕ} (hN : 0 < N) {f : Circle → E}
    (hf : Continuous f) (c : E) :
    q12 N f - c = q12 N (fun t => f t - c) := by
  unfold q12
  simp only [smul_sub]
  have hi : Integrable (fun t : Circle => q3 N t • f t) q6 :=
    q2 ((q8 N).smul hf)
  have hc : Integrable (fun t : Circle => q3 N t • c) q6 :=
    q2 ((q8 N).smul continuous_const)
  rw [integral_sub hi hc,
    integral_smul_const, q27 hN, one_smul]

theorem q88 {N : ℕ} (hN : 0 < N) {f : Circle → E}
    (hf : Continuous f) {L : ℝ} (_hL : 0 ≤ L)
    (hbound : ∀ t, ‖f t - f 0‖ ≤ L * ‖t‖) :
    ‖q12 N f - f 0‖ ≤ L * q34 N := by
  rw [q97 hN hf (f 0)]
  calc
    ‖q12 N (fun t => f t - f 0)‖ ≤
        ∫ t : Circle, ‖q3 N t • (f t - f 0)‖ ∂q6 :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t : Circle, L * (‖t‖ * q3 N t) ∂q6 := by
      apply integral_mono
      · exact q2
          (((q8 N).smul (hf.sub continuous_const)).norm)
      · exact q2
          (continuous_const.mul (continuous_norm.mul (q8 N)))
      · intro t
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (q13 N t)]
        nlinarith [mul_le_mul_of_nonneg_left (hbound t) (q13 N t)]
    _ = L * q34 N := integral_const_mul L _

theorem q59 {N : ℕ} (hN : 0 < N) {f : Circle → E}
    (hf : Continuous f) {L η : ℝ} (hL : 0 ≤ L) (hη : 0 < η)
    (hbound : ∀ t, ‖f t - f 0‖ ≤ L * ‖t‖) :
    ‖q12 N f - f 0‖ ≤ L * (η + 1 / (8 * N * η ^ 2)) :=
  (q88 hN hf hL hbound).trans
    (mul_le_mul_of_nonneg_left (q105 hN hη) hL)

end Erdos3.CircleFourier

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CircleFourier

open MeasureTheory
open scoped NNReal

variable {X : Type*} [AddAction Circle X]

noncomputable def q10 (n : ℤ) (f : X → ℂ) (x : X) : ℂ :=
  ∫ t : Circle, character ((-n) • t) * f (t +ᵥ x) ∂q6

theorem q76 (n : ℤ) (f : X → ℂ) (a : Circle) (x : X) :
    q10 n f (a +ᵥ x) = character (n • a) * q10 n f x := by
  unfold q10
  calc
    _ = ∫ t : Circle, character (n • a) *
        (character ((-n) • (t + a)) * f ((t + a) +ᵥ x)) ∂q6 := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [← add_vadd]
      have hchar : character ((-n) • t) = character (n • a) * character ((-n) • (t + a)) := by
        rw [← character_add]
        congr 1
        simp only [smul_add, neg_smul]
        abel
      rw [hchar, mul_assoc]
    _ = character (n • a) * ∫ t : Circle,
        character ((-n) • (t + a)) * f ((t + a) +ᵥ x) ∂q6 := integral_const_mul _ _
    _ = _ := by rw [integral_add_right_eq_self
      (fun t : Circle => character ((-n) • t) * f (t +ᵥ x)) a]

theorem q68 (n : ℤ) (f : X → ℂ) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (x : X) : ‖q10 n f x‖ ≤ B := by
  apply (norm_integral_le_integral_norm _).trans
  have h := integral_mono_of_nonneg
    (ae_of_all q6 (fun t : Circle => norm_nonneg (character ((-n) • t) * f (t +ᵥ x))))
    (integrable_const B) (ae_of_all q6 (fun t : Circle => by
      simpa only [norm_mul, q48, one_mul] using hB (t +ᵥ x)))
  simpa using h

variable [TopologicalSpace X] [ContinuousVAdd Circle X]

theorem q19 (n : ℤ) {f : X → ℂ} (hf : Continuous f) (x : X) :
    Integrable (fun t : Circle => character ((-n) • t) * f (t +ᵥ x)) q6 := by
  exact q2
    ((fourier (-n)).continuous.mul (hf.comp (continuous_id.vadd continuous_const)))

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open MeasureTheory
open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X] [AddAction Circle X] [ContinuousVAdd Circle X]

theorem q62 (n : ℤ) {f : X → ℂ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hact : ∀ t : Circle, Isometry (fun x : X => t +ᵥ x)) :
    LipschitzWith L (q10 n f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  unfold q10
  rw [← integral_sub (q19 n hf.continuous x)
    (q19 n hf.continuous y)]
  apply (norm_integral_le_integral_norm _).trans
  have hpoint (t : Circle) :
      ‖character ((-n) • t) * f (t +ᵥ x) - character ((-n) • t) * f (t +ᵥ y)‖ ≤
        (L : ℝ) * dist x y := by
    rw [← mul_sub, norm_mul, q48, one_mul, ← dist_eq_norm]
    exact (hf.dist_le_mul _ _).trans_eq (by rw [(hact t).dist_eq])
  have h := integral_mono_of_nonneg
    (ae_of_all q6 (fun t : Circle => norm_nonneg
      (character ((-n) • t) * f (t +ᵥ x) - character ((-n) • t) * f (t +ᵥ y))))
    (integrable_const ((L : ℝ) * dist x y)) (ae_of_all q6 hpoint)
  simpa using h

end Erdos3.CircleFourier

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CircleFourier

open MeasureTheory
open scoped BigOperators NNReal

theorem q84 (N : ℕ) (t : Circle) :
    (q3 N t : ℂ) =
      ∑ h ∈ q5 N, (q7 N h : ℂ) * character (h • t) := by
  rw [q28, q37]

theorem q106 (N : ℕ) {f : Circle → ℂ} (hf : Continuous f) :
    q12 N f = ∑ h ∈ q5 N,
      (q7 N h : ℂ) * ∫ t : Circle, character (h • t) * f t ∂q6 := by
  classical
  unfold q12
  simp_rw [Complex.real_smul, q84, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro h _
    exact q2
      (continuous_const.mul ((fourier h).continuous.mul hf))

variable {X : Type*} [TopologicalSpace X] [AddAction Circle X] [ContinuousVAdd Circle X]

noncomputable def q30 (N : ℕ) (f : X → ℂ) (x : X) : ℂ :=
  ∑ h ∈ q5 N, (q7 N h : ℂ) * q10 (-h) f x

theorem q25 (N : ℕ) {f : X → ℂ} (hf : Continuous f) (x : X) :
    q30 N f x = q12 N (fun t : Circle => f (t +ᵥ x)) := by
  have hc : Continuous (fun t : Circle => f (t +ᵥ x)) :=
    hf.comp (continuous_id.vadd continuous_const)
  rw [q106 N hc]
  simp only [q30, q10, neg_neg]

theorem q74 {N : ℕ} (hN : 0 < N) {f : X → ℂ} (hf : Continuous f)
    {L η : ℝ} (hL : 0 ≤ L) (hη : 0 < η)
    (horbit : ∀ (t : Circle) x, ‖f (t +ᵥ x) - f x‖ ≤ L * ‖t‖) (x : X) :
    ‖q30 N f x - f x‖ ≤ L * (η + 1 / (8 * N * η ^ 2)) := by
  rw [q25 N hf]
  have hc : Continuous (fun t : Circle => f (t +ᵥ x)) :=
    hf.comp (continuous_id.vadd continuous_const)
  have h := q59 hN hc hL hη
    (fun t : Circle => by simpa only [zero_vadd] using horbit t x)
  simpa only [zero_vadd] using h

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

theorem q89 {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    {N : ℕ} (hN : 0 < N) (hcut : (L + 1) ^ 3 / δ ^ 3 ≤ (N : ℝ)) :
    L * (δ / (2 * (L + 1)) + 1 / (8 * N * (δ / (2 * (L + 1))) ^ 2)) ≤ δ := by
  have hS : 0 < L + 1 := by linarith
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpow : (L + 1) ^ 3 ≤ (N : ℝ) * δ ^ 3 :=
    (div_le_iff₀ (pow_pos hδ 3)).mp hcut
  have hfirst : L * δ / (2 * (L + 1)) ≤ δ / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hsecond : L * (L + 1) ^ 2 / (2 * N * δ ^ 2) ≤ δ / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      L * (L + 1) ^ 2 ≤ (L + 1) ^ 3 := by nlinarith [sq_nonneg (L + 1)]
      _ ≤ (N : ℝ) * δ ^ 3 := hpow
      _ = δ / 2 * (2 * N * δ ^ 2) := by ring
  have heq : L * (δ / (2 * (L + 1)) + 1 / (8 * N * (δ / (2 * (L + 1))) ^ 2)) =
      L * δ / (2 * (L + 1)) + L * (L + 1) ^ 2 / (2 * N * δ ^ 2) := by
    field_simp [ne_of_gt hS, ne_of_gt hδ, ne_of_gt hNr]
    ring
  rw [heq]
  linarith

theorem q107 {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ (L + 1) ^ 3 / δ ^ 3 ≤ (N : ℝ) ∧
      (N : ℝ) ≤ (L + 1) ^ 3 / δ ^ 3 + 2 := by
  let R := (L + 1) ^ 3 / δ ^ 3
  refine ⟨⌈R⌉₊ + 1, by omega, ?_, ?_⟩
  · have h := Nat.le_ceil R
    push_cast
    linarith
  · have h := Nat.ceil_lt_add_one (show 0 ≤ R by dsimp [R]; positivity)
    push_cast
    linarith

theorem q110 {L δ p : ℝ} (hp : 0 ≤ p) (hL : 0 ≤ L)
    (hδ : 0 < δ) (hLp : L ≤ Real.exp p) (hδp : δ⁻¹ ≤ Real.exp p) :
    (L + 1) ^ 3 / δ ^ 3 + 2 ≤ Real.exp ((p + 2) ^ 4) := by
  have hexp : 1 ≤ Real.exp p := Real.one_le_exp hp
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hS : L + 1 ≤ Real.exp (p + 1) := by
    rw [Real.exp_add]
    nlinarith
  have hR : (L + 1) ^ 3 / δ ^ 3 ≤ Real.exp (6 * p + 3) := by
    calc
      _ = (L + 1) ^ 3 * (δ⁻¹) ^ 3 := by rw [div_eq_mul_inv, inv_pow]
      _ ≤ (Real.exp (p + 1)) ^ 3 * (Real.exp p) ^ 3 := by gcongr
      _ = Real.exp (6 * p + 3) := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hbase : 1 ≤ Real.exp (6 * p + 3) := Real.one_le_exp (by linarith)
  calc
    _ ≤ Real.exp (6 * p + 3) * Real.exp 2 := by nlinarith
    _ = Real.exp (6 * p + 5) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((p + 2) ^ 4) := by
      apply Real.exp_le_exp.mpr
      have hsq : 4 ≤ (p + 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg p, mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg (p + 2))]

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators NNReal

variable {X : Type*} [AddAction Circle X]

noncomputable def q14 (N : ℕ) (h : ℤ) (f : X → ℂ) (x : X) : ℂ :=
  (q7 N h : ℂ) * q10 (-h) f x

theorem q108 (N : ℕ) (h : ℤ) (f : X → ℂ) (a : Circle) (x : X) :
    q14 N h f (a +ᵥ x) = character ((-h) • a) * q14 N h f x := by
  unfold q14
  rw [q76]
  ring

theorem q98 {N : ℕ} (hN : 0 < N) (h : ℤ) {f : X → ℂ} {B : ℝ≥0}
    (hf : ∀ x, ‖f x‖ ≤ B) (x : X) : ‖q14 N h f x‖ ≤ B := by
  unfold q14
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (q42 N h)]
  exact (mul_le_mul (q43 hN h) (q68 (-h) f hf x)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

variable [PseudoMetricSpace X] [ContinuousVAdd Circle X]

theorem q90 {N : ℕ} (hN : 0 < N) (h : ℤ) {f : X → ℂ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hact : ∀ t : Circle, Isometry (fun x : X => t +ᵥ x)) :
    LipschitzWith L (q14 N h f) := by
  have hc := q62 (-h) hf hact
  apply LipschitzWith.of_dist_le_mul
  intro x y
  unfold q14
  rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (q42 N h), ← dist_eq_norm]
  exact (mul_le_mul (q43 hN h) (hc.dist_le_mul x y)
    dist_nonneg zero_le_one).trans_eq (one_mul _)

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open MeasureTheory
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem q102 {N : ℕ} (hN : 0 < N) (f : Circle → E) {B : ℝ}
    (hf : ∀ t, ‖f t‖ ≤ B) : ‖q12 N f‖ ≤ B := by
  apply (norm_integral_le_integral_norm _).trans
  have hi : Integrable (fun t : Circle => q3 N t * B) q6 :=
    q2 ((q8 N).mul continuous_const)
  have h := integral_mono_of_nonneg
    (ae_of_all q6 (fun t : Circle => norm_nonneg (q3 N t • f t))) hi
    (ae_of_all q6 (fun t : Circle => by
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (q13 N t)]
      exact mul_le_mul_of_nonneg_left (hf t) (q13 N t)))
  simpa only [integral_mul_const, q27 hN, one_mul] using h

theorem q115 (N : ℕ) {f g : Circle → E} (hf : Continuous f) (hg : Continuous g) :
    q12 N (fun t => f t - g t) = q12 N f - q12 N g := by
  unfold q12
  simp only [smul_sub]
  have hi : Integrable (fun t : Circle => q3 N t • f t) q6 :=
    q2 ((q8 N).smul hf)
  have hj : Integrable (fun t : Circle => q3 N t • g t) q6 :=
    q2 ((q8 N).smul hg)
  exact integral_sub hi hj

theorem q63 {N : ℕ} (hN : 0 < N) {f g : Circle → E}
    (hf : Continuous f) (hg : Continuous g) {B : ℝ} (hfg : ∀ t, ‖f t - g t‖ ≤ B) :
    ‖q12 N f - q12 N g‖ ≤ B := by
  rw [← q115 N hf hg]
  exact q102 hN _ hfg

variable {X : Type*} [PseudoMetricSpace X] [AddAction Circle X] [ContinuousVAdd Circle X]

theorem q91 {N : ℕ} (hN : 0 < N) {f : X → ℂ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hact : ∀ t : Circle, Isometry (fun x : X => t +ᵥ x)) :
    LipschitzWith L (q30 N f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, q25 N hf.continuous, q25 N hf.continuous]
  have hx : Continuous (fun t : Circle => f (t +ᵥ x)) :=
    hf.continuous.comp (continuous_id.vadd continuous_const)
  have hy : Continuous (fun t : Circle => f (t +ᵥ y)) :=
    hf.continuous.comp (continuous_id.vadd continuous_const)
  apply q63 hN hx hy
  intro t
  rw [← dist_eq_norm]
  exact (hf.dist_le_mul _ _).trans_eq (by rw [(hact t).dist_eq])

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open MeasureTheory
open scoped NNReal BigOperators

structure IsometricCircleAction (X : Type*) [PseudoMetricSpace X] where
  act : Circle → X → X
  zero_act : ∀ x, act 0 x = x
  add_act : ∀ t u x, act (t + u) x = act t (act u x)
  continuous_act : Continuous (fun p : Circle × X => act p.1 p.2)
  isometry_act : ∀ t, Isometry (act t)

namespace IsometricCircleAction

variable {X : Type*} [PseudoMetricSpace X]

abbrev toAddAction (A : IsometricCircleAction X) : AddAction Circle X where
  vadd := A.act
  zero_vadd := A.zero_act
  add_vadd := A.add_act

theorem toContinuousVAdd (A : IsometricCircleAction X) :
    letI := A.toAddAction
    ContinuousVAdd Circle X := by
  let := A.toAddAction
  exact ⟨A.continuous_act⟩

noncomputable def component (A : IsometricCircleAction X) (N : ℕ) (h : ℤ) (f : X → ℂ) : X → ℂ :=
  let := A.toAddAction
  q14 N h f

noncomputable def smooth (A : IsometricCircleAction X) (N : ℕ) (f : X → ℂ) : X → ℂ :=
  let := A.toAddAction
  q30 N f

theorem smooth_eq_sum (A : IsometricCircleAction X) (N : ℕ) (f : X → ℂ) (x : X) :
    A.smooth N f x = ∑ h ∈ q5 N, A.component N h f x := rfl

theorem component_character (A : IsometricCircleAction X) (N : ℕ) (h : ℤ) (f : X → ℂ)
    (t : Circle) (x : X) :
    A.component N h f (A.act t x) = character ((-h) • t) * A.component N h f x := by
  let := A.toAddAction
  exact q108 N h f t x

theorem component_lipschitz (A : IsometricCircleAction X) {N : ℕ} (hN : 0 < N)
    (h : ℤ) {f : X → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    LipschitzWith L (A.component N h f) := by
  let := A.toAddAction
  let := A.toContinuousVAdd
  exact q90 hN h hf A.isometry_act

theorem component_norm_le (A : IsometricCircleAction X) {N : ℕ} (hN : 0 < N)
    (h : ℤ) {f : X → ℂ} {B : ℝ≥0} (hf : ∀ x, ‖f x‖ ≤ B) (x : X) :
    ‖A.component N h f x‖ ≤ B := by
  let := A.toAddAction
  exact q98 hN h hf x

theorem smooth_lipschitz (A : IsometricCircleAction X) {N : ℕ} (hN : 0 < N)
    {f : X → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f) : LipschitzWith L (A.smooth N f) := by
  let := A.toAddAction
  let := A.toContinuousVAdd
  exact q91 hN hf A.isometry_act

theorem smooth_error (A : IsometricCircleAction X) {N : ℕ} (hN : 0 < N)
    {f : X → ℂ} (hf : Continuous f) {O η : ℝ} (hO : 0 ≤ O) (hη : 0 < η)
    (ho : ∀ t x, ‖f (A.act t x) - f x‖ ≤ O * ‖t‖) (x : X) :
    ‖A.smooth N f x - f x‖ ≤ O * (η + 1 / (8 * N * η ^ 2)) := by
  let := A.toAddAction
  let := A.toContinuousVAdd
  exact q74 hN hf hO hη ho x

end IsometricCircleAction
end Erdos3.CircleFourier

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CircleFourier.IsometricCircleAction

open MeasureTheory
open scoped BigOperators

variable {X : Type*} [PseudoMetricSpace X]

def Commutes (A B : IsometricCircleAction X) : Prop :=
  ∀ t u x, A.act t (B.act u x) = B.act u (A.act t x)

theorem component_equivariant (A : IsometricCircleAction X) (N : ℕ) (h : ℤ)
    {f : X → ℂ} (g : X → X) (z : ℂ)
    (hg : ∀ t x, A.act t (g x) = g (A.act t x))
    (hf : ∀ x, f (g x) = z * f x) (x : X) :
    A.component N h f (g x) = z * A.component N h f x := by
  unfold component q14 q10
  change (q7 N h : ℂ) *
      (∫ t : Circle, character ((-(-h)) • t) * f (A.act t (g x)) ∂q6) =
    z * ((q7 N h : ℂ) *
      (∫ t : Circle, character ((-(-h)) • t) * f (A.act t x) ∂q6))
  have heq : (∫ t : Circle, character ((-(-h)) • t) * f (A.act t (g x)) ∂q6) =
      z * (∫ t : Circle, character ((-(-h)) • t) * f (A.act t x) ∂q6) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [hg, hf]
    ring
  rw [heq]
  ring

theorem component_preserves_character (A B : IsometricCircleAction X) (hAB : A.Commutes B)
    (N : ℕ) (h n : ℤ) {f : X → ℂ}
    (hf : ∀ t x, f (B.act t x) = character (n • t) * f x) (t : Circle) (x : X) :
    A.component N h f (B.act t x) = character (n • t) * A.component N h f x :=
  A.component_equivariant N h (B.act t) (character (n • t)) (fun u x => hAB u t x) (hf t) x

theorem component_sum {ι : Type*} (A : IsometricCircleAction X) (N : ℕ) (h : ℤ)
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) (x : X) :
    A.component N h (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, A.component N h (f i) x := by
  let := A.toAddAction
  let := A.toContinuousVAdd
  unfold component q14 q10
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · exact Finset.mul_sum s _ _
  · intro i hi
    exact q19 (-h) (hf i hi) x

end Erdos3.CircleFourier.IsometricCircleAction

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace X]
  [AddAction (ι → Circle) X] [ContinuousVAdd (ι → Circle) X]

def torusCoordinateAction (hact : ∀ t : ι → Circle, Isometry (fun x : X => t +ᵥ x))
    (i : ι) : IsometricCircleAction X where
  act t x := (Pi.single i t : ι → Circle) +ᵥ x
  zero_act x := by simp
  add_act t u x := by simp only [Pi.single_add, add_vadd]
  continuous_act := by
    have hs : Continuous (fun p : Circle × X => (Pi.single i p.1 : ι → Circle)) := by
      apply continuous_pi
      intro j
      by_cases h : j = i
      · subst j
        simpa only [Pi.single_eq_same] using (continuous_fst : Continuous (fun p : Circle × X => p.1))
      · simpa only [Pi.single_eq_of_ne h] using
          (continuous_const : Continuous (fun _p : Circle × X => (0 : Circle)))
    exact hs.vadd continuous_snd
  isometry_act t := hact (Pi.single i t)

omit [Fintype ι] in
theorem torusCoordinateAction_commutes
    (hact : ∀ t : ι → Circle, Isometry (fun x : X => t +ᵥ x)) (i j : ι) :
    (torusCoordinateAction hact i).Commutes (torusCoordinateAction hact j) := by
  intro t u x
  change (Pi.single i t : ι → Circle) +ᵥ ((Pi.single j u : ι → Circle) +ᵥ x) =
    (Pi.single j u : ι → Circle) +ᵥ ((Pi.single i t : ι → Circle) +ᵥ x)
  rw [← add_vadd, ← add_vadd, add_comm]

omit [PseudoMetricSpace X] [ContinuousVAdd (ι → Circle) X] in

theorem torus_character_of_coordinate_characters (f : X → ℂ) (n : ι → ℤ)
    (hf : ∀ (i : ι) (t : Circle) x,
      f ((Pi.single i t : ι → Circle) +ᵥ x) = character (n i • t) * f x)
    (t : ι → Circle) (x : X) :
    f (t +ᵥ x) = (∏ i, character (n i • t i)) * f x := by
  have hs (s : Finset ι) : ∀ x, f ((∑ i ∈ s, Pi.single i (t i) : ι → Circle) +ᵥ x) =
      (∏ i ∈ s, character (n i • t i)) * f x := by
    induction s using Finset.induction_on with
    | empty => intro x; simp
    | @insert i s hi ih =>
      intro x
      rw [Finset.sum_insert hi, add_vadd, hf, ih, Finset.prod_insert hi, mul_assoc]
  simpa only [Finset.univ_sum_single] using hs Finset.univ x

end Erdos3.CircleFourier

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem q40 {x c δ : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hc : δ < c ∧ c < 1 - δ)
    (hdist : dist (x : UnitAddCircle) (c : UnitAddCircle) ≤ δ) :
    |x - c| ≤ δ := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq] at hdist
  have hxc : |x - c| < 1 - δ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hz : |(round (x - c) : ℝ)| ≤ |x - c - (round (x - c) : ℝ)| + |x - c| := by
    calc
      _ = |((round (x - c) : ℝ) - (x - c)) + (x - c)| := by ring_nf
      _ ≤ |(round (x - c) : ℝ) - (x - c)| + |x - c| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm (round (x - c) : ℝ) (x - c)]
  have hzlt : |(round (x - c) : ℝ)| < 1 := by linarith
  have hzlo : (-1 : ℤ) < round (x - c) := by exact_mod_cast (abs_lt.mp hzlt).1
  have hzhi : round (x - c) < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hzlt).2
  have hz0 : round (x - c) = 0 := by omega
  simpa only [hz0, Int.cast_zero, sub_zero] using hdist

theorem q56 {N : ℕ} [NeZero N] (x : ZMod N) :
    0 ≤ (x.val : ℝ) / N ∧ (x.val : ℝ) / N ≤ 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  exact ⟨by positivity, (div_le_one hN).mpr (by exact_mod_cast x.val_lt.le)⟩

theorem q23 {N : ℕ} [NeZero N]
    (x : ZMod N) {c δ : ℝ} (hc : δ < c ∧ c < 1 - δ)
    (hdist : dist (ZMod.toAddCircle x) (c : UnitAddCircle) ≤ δ) :
    |(x.val : ℝ) / N - c| ≤ δ := by
  rw [ZMod.toAddCircle_apply] at hdist
  exact q40 (q56 x) hc hdist

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def q24 {J : Type*} [Fintype J] (N : J → ℕ)
    (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) :
    (ZMod (∏ j, N j) × ZMod (∏ j, N j)) ≃+ ((t : J × Bool) → ZMod (N t.1)) where
  toFun z t := if t.2 then ZMod.prodEquivPi N hN z.2 t.1 else ZMod.prodEquivPi N hN z.1 t.1
  invFun w := ((ZMod.prodEquivPi N hN).symm (fun j => w (j, false)),
    (ZMod.prodEquivPi N hN).symm (fun j => w (j, true)))
  left_inv z := by
    apply Prod.ext
    · change (ZMod.prodEquivPi N hN).symm (ZMod.prodEquivPi N hN z.1) = z.1
      exact (ZMod.prodEquivPi N hN).symm_apply_apply z.1
    · change (ZMod.prodEquivPi N hN).symm (ZMod.prodEquivPi N hN z.2) = z.2
      exact (ZMod.prodEquivPi N hN).symm_apply_apply z.2
  right_inv w := by
    funext ⟨j, b⟩
    cases b
    · change ZMod.prodEquivPi N hN ((ZMod.prodEquivPi N hN).symm (fun j => w (j, false))) j = _
      exact congrFun ((ZMod.prodEquivPi N hN).apply_symm_apply _) j
    · change ZMod.prodEquivPi N hN ((ZMod.prodEquivPi N hN).symm (fun j => w (j, true))) j = _
      exact congrFun ((ZMod.prodEquivPi N hN).apply_symm_apply _) j
  map_add' z v := by
    funext ⟨j, b⟩
    cases b
    · change ZMod.prodEquivPi N hN (z.1 + v.1) j = _
      exact congrFun (map_add (ZMod.prodEquivPi N hN) z.1 v.1) j
    · change ZMod.prodEquivPi N hN (z.2 + v.2) j = _
      exact congrFun (map_add (ZMod.prodEquivPi N hN) z.2 v.2) j

noncomputable def q33 {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) :
    (ZMod (∏ j, N j) × ZMod (∏ j, N j)) →+ ((J × Bool) → UnitAddCircle) where
  toFun z t := ZMod.toAddCircle (q24 N hN z t)
  map_zero' := by ext t; simp
  map_add' z v := by ext t; simp

theorem q92 {J : Type*} [Fintype J] [DecidableEq J] (N : J → ℕ)
    [∀ j, NeZero (N j)] [NeZero (∏ j, N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))
    (f : ((t : J × Bool) → ZMod (N t.1)) → ℝ) :
    (𝔼 z : ZMod (∏ j, N j) × ZMod (∏ j, N j), f (q24 N hN z)) = 𝔼 w, f w :=
  Fintype.expect_equiv (q24 N hN).toEquiv _ _ (fun _ => rfl)

noncomputable def q39 {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) (frequency : J × Bool → ℤ) :
    AddChar (ZMod (∏ j, N j) × ZMod (∏ j, N j)) ℂ where
  toFun z := ∏ t, CircleFourier.character (frequency t • q33 N hN z t)
  map_zero_eq_one' := by simp
  map_add_eq_mul' z v := by
    simp only [map_add, Pi.add_apply, smul_add, CircleFourier.character_add, Finset.prod_mul_distrib]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem q51 {X : Type*} [Fintype X] [Nonempty X]
    (W H : X → ℂ) (F : X → ℝ) {eta B error : ℝ} (heta : 0 ≤ eta)
    (hF : ∀ x, 0 ≤ F x) (hmean : (𝔼 x, F x) ≤ B)
    (happrox : ∀ x, ‖W x - H x‖ ≤ eta)
    (hH : ‖(𝔼 x, H x * (F x : ℂ)) - (𝔼 x, H x)‖ ≤ error) :
    ‖(𝔼 x, W x * (F x : ℂ)) - (𝔼 x, W x)‖ ≤ error + eta * (B + 1) := by
  have herror : ‖𝔼 x, (W x - H x) * ((F x : ℂ) - 1)‖ ≤ eta * (B + 1) := by
    calc
      _ ≤ 𝔼 x, ‖(W x - H x) * ((F x : ℂ) - 1)‖ := RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 x, eta * (F x + 1) := by
        apply Finset.expect_le_expect
        intro x _
        have habs : |F x - 1| ≤ F x + 1 := abs_le.mpr ⟨by linarith [hF x], by linarith⟩
        have he : (F x : ℂ) - 1 = ((F x - 1 : ℝ) : ℂ) := by simp
        rw [norm_mul, he, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (happrox x) habs (abs_nonneg _) heta
      _ = eta * ((𝔼 x, F x) + 1) := by
        rw [← Finset.mul_expect, Finset.expect_add_distrib, Fintype.expect_const]
      _ ≤ eta * (B + 1) := mul_le_mul_of_nonneg_left (add_le_add hmean le_rfl) heta
  have heq : (𝔼 x, W x * (F x : ℂ)) - (𝔼 x, W x) =
      ((𝔼 x, H x * (F x : ℂ)) - (𝔼 x, H x)) +
        (𝔼 x, (W x - H x) * ((F x : ℂ) - 1)) := by
    calc
      _ = 𝔼 x, (W x * (F x : ℂ) - W x) := (Finset.expect_sub_distrib ..).symm
      _ = 𝔼 x, ((H x * (F x : ℂ) - H x) + (W x - H x) * ((F x : ℂ) - 1)) := by
        apply Finset.expect_congr rfl
        intro x _
        ring
      _ = _ := by rw [Finset.expect_add_distrib, Finset.expect_sub_distrib]
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hH herror)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem q49 {X : Type*} [Fintype X] [Nonempty X]
    (W F : X → ℝ) (H : X → ℂ) {beta eta B error : ℝ}
    (hbeta : 0 < beta) (hW : beta ≤ 𝔼 x, W x) (hF : ∀ x, 0 ≤ F x)
    (hmean : (𝔼 x, F x) ≤ B) (hvanish : ∀ x, W x * F x = 0)
    (heta : 0 ≤ eta) (happrox : ∀ x, ‖(W x : ℂ) - H x‖ ≤ eta)
    (hcount : ‖(𝔼 x, H x * (F x : ℂ)) - (𝔼 x, H x)‖ ≤ error)
    (hsmall : error + eta * (B + 1) < beta) : False := by
  have h := q51 (fun x => (W x : ℂ)) H F
    heta hF hmean happrox hcount
  have hv (x : X) : (W x : ℂ) * (F x : ℂ) = 0 := by
    rw [← Complex.ofReal_mul, hvanish, Complex.ofReal_zero]
  simp only [hv, Fintype.expect_const, zero_sub, norm_neg, ← q47,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hbeta.le.trans hW)] at h
  linarith

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CircleFourier

open scoped NNReal

variable {X α : Type*} [PseudoMetricSpace X]

noncomputable def q9 (N : ℕ) (A : α → IsometricCircleAction X) :
    List α → (X → ℂ) → X → ℂ
  | [], f => f
  | i :: is, f => (A i).smooth N (q9 N A is f)

theorem q69 {N : ℕ} (hN : 0 < N)
    (A : α → IsometricCircleAction X) (is : List α) {f : X → ℂ} {L : ℝ≥0}
    (hf : LipschitzWith L f) : LipschitzWith L (q9 N A is f) := by
  induction is with
  | nil => exact hf
  | cons i is ih => exact (A i).smooth_lipschitz hN ih

theorem q79 {N : ℕ} (hN : 0 < N)
    (A : α → IsometricCircleAction X) (is : List α) {f : X → ℂ} {L : ℝ≥0} {ε : ℝ}
    (hf : LipschitzWith L f)
    (hstep : ∀ i ∈ is, ∀ g : X → ℂ, LipschitzWith L g → ∀ x,
      ‖(A i).smooth N g x - g x‖ ≤ ε) (x : X) :
    ‖q9 N A is f x - f x‖ ≤ is.length * ε := by
  induction is with
  | nil => simp [q9]
  | cons i is ih =>
    have ht := ih (fun j hj => hstep j (List.mem_cons_of_mem i hj))
    have hs := hstep i (List.mem_cons_self) (q9 N A is f)
      (q69 hN A is hf) x
    change ‖(A i).smooth N (q9 N A is f) x - f x‖ ≤ _
    calc
      _ ≤ ‖(A i).smooth N (q9 N A is f) x - q9 N A is f x‖ +
          ‖q9 N A is f x - f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε + is.length * ε := add_le_add hs ht
      _ = (i :: is).length * ε := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped NNReal

variable {X α : Type*} [PseudoMetricSpace X]

noncomputable def q0 (N : ℕ) (A : α → IsometricCircleAction X) :
    (is : List α) → (Fin is.length → ℤ) → (X → ℂ) → X → ℂ
  | [], _, f => f
  | i :: is, k, f => (A i).component N (k 0)
      (q0 N A is (fun j => k j.succ) f)

theorem q29 {N : ℕ} (hN : 0 < N)
    (A : α → IsometricCircleAction X) (is : List α) (k : Fin is.length → ℤ)
    {f : X → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    LipschitzWith L (q0 N A is k f) := by
  induction is with
  | nil => exact hf
  | cons i is ih => exact (A i).component_lipschitz hN (k 0) (ih (fun j => k j.succ))

theorem q65 {N : ℕ} (hN : 0 < N)
    (A : α → IsometricCircleAction X) (is : List α) (k : Fin is.length → ℤ)
    {f : X → ℂ} {B : ℝ≥0} (hf : ∀ x, ‖f x‖ ≤ B) :
    ∀ x, ‖q0 N A is k f x‖ ≤ B := by
  induction is with
  | nil => exact hf
  | cons i is ih => exact (A i).component_norm_le hN (k 0) (ih (fun j => k j.succ))

theorem q60 (N : ℕ)
    (A : α → IsometricCircleAction X) (is : List α) (k : Fin is.length → ℤ)
    (hcomm : ∀ i ∈ is, ∀ j ∈ is, (A i).Commutes (A j)) (f : X → ℂ)
    (j : Fin is.length) : ∀ (t : Circle) x,
    q0 N A is k f ((A (is.get j)).act t x) =
      character ((-k j) • t) * q0 N A is k f x := by
  induction is with
  | nil => exact Fin.elim0 j
  | cons i is ih =>
    have ht : ∀ a ∈ is, ∀ b ∈ is, (A a).Commutes (A b) :=
      fun a ha b hb => hcomm a (List.mem_cons_of_mem i ha) b (List.mem_cons_of_mem i hb)
    refine Fin.cases ?_ (fun q => ?_) j
    · exact (A i).component_character N (k 0) (q0 N A is (fun q => k q.succ) f)
    · have hm : is.get q ∈ is := List.get_mem is q
      exact (A i).component_preserves_character (A (is.get q))
        (hcomm i (List.mem_cons_self) (is.get q) (List.mem_cons_of_mem i hm))
        N (k 0) (-(k q.succ)) (ih (fun r => k r.succ) ht q)

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators NNReal

abbrev q22 (N : ℕ) := ↥(q5 N)

theorem q111 {β : Type*} [Fintype β] (n : ℕ) (f : (Fin (n + 1) → β) → ℂ) :
    ∑ k, f k = ∑ b : β, ∑ k : Fin n → β, f (Fin.cons b k) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => β)).sum_comp f]
  exact Fintype.sum_prod_type _

variable {X α : Type*} [PseudoMetricSpace X]

theorem q77 {N : ℕ} (hN : 0 < N)
    (A : α → IsometricCircleAction X) (is : List α) {f : X → ℂ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (x : X) :
    q9 N A is f x =
      ∑ k : Fin is.length → q22 N,
        q0 N A is (fun j => (k j : ℤ)) f x := by
  classical
  induction is generalizing x with
  | nil => simp [q9, q0]
  | cons i is ih =>
    have ht : q9 N A is f = fun y =>
        ∑ k : Fin is.length → q22 N,
          q0 N A is (fun j => (k j : ℤ)) f y := funext ih
    change (A i).smooth N (q9 N A is f) x = _
    rw [ht, (A i).smooth_eq_sum]
    apply Eq.trans ?_ (q111 is.length (fun k : Fin (is.length + 1) → q22 N =>
      q0 N A (i :: is) (fun j => (k j : ℤ)) f x)).symm
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro b _
    rw [(A i).component_sum N (b : ℤ) Finset.univ
      (fun k : Fin is.length → q22 N =>
        q0 N A is (fun j => (k j : ℤ)) f)
      (fun k _ => (q29 hN A is (fun j => (k j : ℤ)) hf).continuous) x]
    apply Finset.sum_congr rfl
    intro k _
    rfl

theorem q113 (N d : ℕ) :
    Fintype.card (Fin d → q22 N) ≤ N ^ (2 * d) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  apply (Nat.pow_le_pow_left (q87 N) d).trans_eq
  rw [pow_mul]

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators NNReal

variable {X α : Type*} [PseudoMetricSpace X]

theorem q52 (N : ℕ) (A : α → IsometricCircleAction X)
    (is : List α) (k : Fin is.length → ℤ) (g : X → X) (z : ℂ)
    (hg : ∀ i ∈ is, ∀ t x, (A i).act t (g x) = g ((A i).act t x))
    {f : X → ℂ} (hf : ∀ x, f (g x) = z * f x) :
    ∀ x, q0 N A is k f (g x) = z * q0 N A is k f x := by
  induction is with
  | nil => exact hf
  | cons i is ih =>
    exact (A i).component_equivariant N (k 0) g z (hg i List.mem_cons_self)
      (ih (fun j => k j.succ) (fun a ha => hg a (List.mem_cons_of_mem i ha)))

theorem q41
    (A : α → IsometricCircleAction X) (is : List α)
    (hcomm : ∀ i ∈ is, ∀ j ∈ is, (A i).Commutes (A j))
    (f : X → ℂ) (L B D : ℝ≥0) (hf : LipschitzWith L f) (hb : ∀ x, ‖f x‖ ≤ B)
    (horbit : ∀ i ∈ is, ∀ (t : Circle) x, dist ((A i).act t x) x ≤ D * ‖t‖)
    (δ p : ℝ) (hδ : 0 < δ) (hp : 0 ≤ p) (hd : (is.length : ℝ) ≤ p)
    (hLp : (L : ℝ) ≤ Real.exp p) (hDp : (D : ℝ) ≤ Real.exp p) (hδp : δ⁻¹ ≤ Real.exp p) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ Real.exp ((2 * p + 2) ^ 4) ∧
      (Fintype.card (Fin is.length → q22 N) : ℝ) ≤ Real.exp (2 * p * (2 * p + 2) ^ 4) ∧
      (∀ k : Fin is.length → q22 N,
        (∀ j, (|(k j : ℤ)| : ℝ) ≤ Real.exp ((2 * p + 2) ^ 4)) ∧
        LipschitzWith L (q0 N A is (fun j => (k j : ℤ)) f) ∧
        (∀ x, ‖q0 N A is (fun j => (k j : ℤ)) f x‖ ≤ B) ∧
        ∀ (j : Fin is.length) (t : Circle) x,
          q0 N A is (fun r => (k r : ℤ)) f ((A (is.get j)).act t x) =
            character ((-(k j : ℤ)) • t) *
              q0 N A is (fun r => (k r : ℤ)) f x) ∧
      ∀ x, ‖(∑ k : Fin is.length → q22 N,
        q0 N A is (fun j => (k j : ℤ)) f x) - f x‖ ≤ δ := by
  let O : ℝ := (L : ℝ) * D
  have hO : 0 ≤ O := mul_nonneg L.coe_nonneg D.coe_nonneg
  let ε := δ / (is.length + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hOp : O ≤ Real.exp (2 * p) := by
    calc
      O ≤ Real.exp p * Real.exp p := mul_le_mul hLp hDp D.coe_nonneg (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hεp : ε⁻¹ ≤ Real.exp (2 * p) := by
    have hlen : (is.length : ℝ) + 1 ≤ Real.exp p :=
      (by linarith : (is.length : ℝ) + 1 ≤ p + 1).trans (Real.add_one_le_exp p)
    calc
      ε⁻¹ = ((is.length : ℝ) + 1) * δ⁻¹ := by dsimp [ε]; rw [inv_div, div_eq_mul_inv]
      _ ≤ Real.exp p * Real.exp p := mul_le_mul hlen hδp (inv_nonneg.mpr hδ.le) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨N, hN, hcut, hNb⟩ := q107 hO hε
  have hNe : (N : ℝ) ≤ Real.exp ((2 * p + 2) ^ 4) :=
    hNb.trans (q110 (by linarith : 0 ≤ 2 * p) hO hε hOp hεp)
  refine ⟨N, hN, hNe, ?_, ?_, ?_⟩
  · apply (Nat.cast_le.mpr (q113 N is.length)).trans
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg N) hNe _).trans
    rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity))
  · intro k
    refine ⟨?_, q29 hN A is _ hf,
      q65 hN A is _ hb, ?_⟩
    · intro j
      have hk : (|(k j : ℤ)| : ℝ) < N := by
        exact_mod_cast q67 (k j).property
      exact hk.le.trans hNe
    · exact fun j => q60 N A is _ hcomm f j
  · intro x
    rw [← q77 hN A is hf x]
    have hstep : ∀ i ∈ is, ∀ g : X → ℂ, LipschitzWith L g → ∀ y,
        ‖(A i).smooth N g y - g y‖ ≤ ε := by
      intro i hi g hg y
      have hη : 0 < ε / (2 * (O + 1)) := by positivity
      apply ((A i).smooth_error hN hg.continuous hO hη ?_ y).trans
        (q89 hO hε hN hcut)
      intro t z
      rw [← dist_eq_norm]
      exact (hg.dist_le_mul _ _).trans ((mul_le_mul_of_nonneg_left (horbit i hi t z) L.coe_nonneg).trans_eq
        (by dsimp [O]; ring))
    apply (q79 hN A is hf hstep x).trans
    change (is.length : ℝ) * (δ / (is.length + 1)) ≤ δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators NNReal

variable {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]

theorem exists_controlled_commuting_circle_decomposition
    (A : ι → IsometricCircleAction X) (hcomm : ∀ i j, (A i).Commutes (A j))
    (f : X → ℂ) (L B D : ℝ≥0) (hf : LipschitzWith L f) (hb : ∀ x, ‖f x‖ ≤ B)
    (horbit : ∀ i (t : Circle) x, dist ((A i).act t x) x ≤ D * ‖t‖)
    (δ p : ℝ) (hδ : 0 < δ) (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hLp : (L : ℝ) ≤ Real.exp p) (hDp : (D : ℝ) ≤ Real.exp p) (hδp : δ⁻¹ ≤ Real.exp p) :
    ∃ (J : Type) (inst : Fintype J), letI := inst
    ∃ (ν : J → ι → ℤ) (v : J → X → ℂ),
      (Fintype.card J : ℝ) ≤ Real.exp (2 * p * (2 * p + 2) ^ 4) ∧
      (∀ j i, (|ν j i| : ℝ) ≤ Real.exp ((2 * p + 2) ^ 4)) ∧
      (∀ j, LipschitzWith L (v j) ∧ (∀ x, ‖v j x‖ ≤ B)) ∧
      (∀ j i (t : Circle) x, v j ((A i).act t x) = character (ν j i • t) * v j x) ∧
      (∀ (g : X → X) (z : ℂ),
        (∀ i t x, (A i).act t (g x) = g ((A i).act t x)) →
        (∀ x, f (g x) = z * f x) → ∀ j x, v j (g x) = z * v j x) ∧
      ∀ x, ‖(∑ j, v j x) - f x‖ ≤ δ := by
  classical
  let is := (Finset.univ : Finset ι).toList
  have hd' : (is.length : ℝ) ≤ p := by simpa [is] using hd
  obtain ⟨N, _, _, hcard, hprops, herr⟩ := q41 A is
    (fun i _ j _ => hcomm i j) f L B D hf hb (fun i _ => horbit i)
    δ p hδ hp hd' hLp hDp hδp
  have hcover : ∀ i : ι, ∃ r : Fin is.length, is.get r = i := by
    intro i
    apply List.mem_iff_get.mp
    simp [is]
  choose index hindex using hcover
  let J := Fin is.length → q22 N
  let ν : J → ι → ℤ := fun k i => -(k (index i) : ℤ)
  let v : J → X → ℂ := fun k => q0 N A is (fun r => (k r : ℤ)) f
  refine ⟨J, inferInstance, ν, v, hcard, ?_, ?_, ?_, ?_, herr⟩
  · intro k i
    simpa only [ν, Int.cast_neg, abs_neg] using (hprops k).1 (index i)
  · intro k
    exact ⟨(hprops k).2.1, (hprops k).2.2.1⟩
  · intro k i t x
    have hi := (hprops k).2.2.2 (index i) t x
    rw [hindex i] at hi
    exact hi
  · intro g z hg hf k x
    exact q52 N A is (fun r => (k r : ℤ))
      g z (fun i _ => hg i) hf x

end Erdos3.CircleFourier

end

end OAI
end

section
/- Backport of Mathlib at d13f23b723b8, Algebra/Order/BigOperators/Group/Finset.lean
and GroupWithZero/Finset.lean. Released under the Apache License 2.0.
The registry uses the earlier prime-suffixed names for the ordered-monoid lemmas. -/
namespace Finset

variable {ι α N : Type*}

/-- The additive specialization of the port's backported finite-sum inequality. -/
theorem sum_le_sum_of_injOn [AddCommMonoid N] [Preorder N] [DecidableEq α] [AddLeftMono N]
    {f : ι → N} {g : α → N} {s : Finset ι} {t : Finset α} (e : ι → α)
    (he : Set.InjOn e s) (ht : image e s ⊆ t) (h : ∀ i ∈ s, f i ≤ g (e i))
    (hg : ∀ a ∈ t, a ∉ image e s → 0 ≤ g a) :
    ∑ i ∈ s, f i ≤ ∑ a ∈ t, g a := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht hg)
  rw [sum_image he]
  exact sum_le_sum h

end Finset
end

section
namespace OAI

section

namespace Erdos3

noncomputable def q17 (Q : ℕ) (hQ : 0 < Q) (x : ℝ) : Fin Q :=
  ⟨⌊(Q : ℝ) * Int.fract x⌋₊, by
    apply (Nat.floor_lt' hQ.ne').mpr
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hQR⟩

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem q70 {q : ℕ} (hq : 0 < q) (x : ℝ) :
    |((q17 q hq x).val : ℝ) / q - Int.fract x| ≤ 1 / (q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlo : ((q17 q hq x).val : ℝ) ≤ (q : ℝ) * Int.fract x :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg q) (Int.fract_nonneg x))
  have hhi : (q : ℝ) * Int.fract x < ((q17 q hq x).val : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hle : ((q17 q hq x).val : ℝ) / q ≤ Int.fract x :=
    (div_le_iff₀ hqR).mpr (by simpa only [mul_comm] using hlo)
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  apply (le_div_iff₀ hqR).mpr
  rw [sub_mul, div_mul_cancel₀ _ hqR.ne']
  nlinarith

end Erdos3

end

section

namespace Erdos3

open CircleFourier

theorem q114 {q : ℕ} (hq : 0 < q) (x : UnitAddCircle) :
    ∃ a : Fin q, dist x (((a.val : ℝ) / q : ℝ) : UnitAddCircle) ≤ 1 / (q : ℝ) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) x
  refine ⟨q17 q hq r, ?_⟩
  calc
    _ = ‖((Int.fract r - (q17 q hq r).val / (q : ℝ) : ℝ) : UnitAddCircle)‖ := by
      rw [dist_eq_norm, AddCircle.coe_sub, AddCircle.coe_fract]
      rfl
    _ ≤ |Int.fract r - (q17 q hq r).val / (q : ℝ)| := by
      exact QuotientAddGroup.norm_mk_le_norm
    _ ≤ 1 / (q : ℝ) := by
      simpa only [abs_sub_comm] using q70 hq r

end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped NNReal

noncomputable def q21 {J : Type*} [Fintype J] (q : ℕ) (x : J → UnitAddCircle) : ℝ :=
  max 0 (1 - (q : ℝ) / 4 * ‖x‖)

theorem q99 {J : Type*} [Fintype J] (q : ℕ) (x : J → UnitAddCircle) :
    0 ≤ q21 q x ∧ q21 q x ≤ 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  have h : 0 ≤ (q : ℝ) / 4 * ‖x‖ := by positivity
  linarith

theorem q93 {J : Type*} [Fintype J] {q : ℕ} (hq : 0 < q)
    (x : J → UnitAddCircle) (hx : ‖x‖ ≤ 2 / (q : ℝ)) : 1 / 2 ≤ q21 q x := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have he := (le_div_iff₀ hq').mp hx
  apply le_trans _ (le_max_right _ _)
  nlinarith

theorem q94 {J : Type*} [Fintype J] {q : ℕ} (hq : 0 < q)
    (x : J → UnitAddCircle) (hx : q21 q x ≠ 0) : ‖x‖ < 4 / (q : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have he : 0 < 1 - (q : ℝ) / 4 * ‖x‖ := by
    by_contra h
    exact hx (max_eq_left (by linarith))
  apply (lt_div_iff₀ hq').mpr
  nlinarith

theorem q80 {J : Type*} [Fintype J] (q : ℕ) :
    LipschitzWith ((q : ℝ≥0) / 4) (q21 (J := J) q) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |max 0 (1 - (q : ℝ) / 4 * ‖x‖) - max 0 (1 - (q : ℝ) / 4 * ‖y‖)| ≤ _
  calc
    _ ≤ |(1 - (q : ℝ) / 4 * ‖x‖) - (1 - (q : ℝ) / 4 * ‖y‖)| := by
      rw [max_comm 0 _, max_comm 0 _]
      exact abs_max_sub_max_le_abs _ _ _
    _ = (q : ℝ) / 4 * |‖x‖ - ‖y‖| := by
      rw [show (1 - (q : ℝ) / 4 * ‖x‖) - (1 - (q : ℝ) / 4 * ‖y‖) =
        -((q : ℝ) / 4) * (‖x‖ - ‖y‖) by ring, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) / 4)]
    _ ≤ _ := by
      simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat, dist_eq_norm] using
        mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by positivity : 0 ≤ (q : ℝ) / 4)

end Erdos3

end

section

namespace Erdos3

theorem q73 {N q : ℕ} (hq : 0 < q) (hN : q ≤ N) :
    N ≤ 2 * q * (N / q) := by
  have hpos : 1 ≤ N / q := Nat.le_div_iff_mul_le hq |>.mpr (by simpa using hN)
  have hlt := Nat.lt_mul_div_succ N hq
  nlinarith

theorem q44 {N q : ℕ} [NeZero N]
    (hq : 0 < q) (hN : q ≤ N) (c : UnitAddCircle) :
    ∃ e : Fin (N / q) ↪ ZMod N,
      ∀ a, dist (ZMod.toAddCircle (e a)) c ≤ 2 / (q : ℝ) := by
  obtain ⟨b, hb⟩ := q114 (NeZero.pos N) c
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hNR : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hqN : (q : ℝ) ≤ N := by exact_mod_cast hN
  have hdiv : N / q ≤ N := Nat.div_le_self N q
  let e : Fin (N / q) ↪ ZMod N :=
    ⟨fun a => (b.val : ZMod N) + a.val, by
      intro a a' h
      have hh : (a.val : ZMod N) = a'.val := add_left_cancel h
      have ha : a.val < N := a.isLt.trans_le hdiv
      have ha' : a'.val < N := a'.isLt.trans_le hdiv
      have hv := congrArg ZMod.val hh
      rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt ha'] at hv
      exact Fin.ext hv⟩
  refine ⟨e, fun a => ?_⟩
  have haq : (a.val : ℝ) * q ≤ N := by
    exact_mod_cast (Nat.mul_le_mul_right q a.isLt.le).trans (Nat.div_mul_le_self N q)
  have ha : (a.val : ℝ) / N ≤ 1 / q := by
    apply (div_le_div_iff₀ hNR hqR).mpr
    simpa only [one_mul] using haq
  have hd : dist (ZMod.toAddCircle (e a)) (ZMod.toAddCircle (b.val : ZMod N)) ≤
      (a.val : ℝ) / N := by
    change dist (ZMod.toAddCircle ((b.val : ZMod N) + (a.val : ZMod N))) _ ≤ _
    rw [map_add, dist_eq_norm, add_sub_cancel_left, ZMod.toAddCircle_natCast]
    calc
      _ ≤ ‖(a.val : ℝ) / N‖ := QuotientAddGroup.norm_mk_le_norm
      _ = _ := Real.norm_of_nonneg (by positivity)
  have hb' : dist (ZMod.toAddCircle (b.val : ZMod N)) c ≤ 1 / (N : ℝ) := by
    simpa only [ZMod.toAddCircle_natCast, dist_comm] using hb
  have hi : 1 / (N : ℝ) ≤ 1 / q := one_div_le_one_div_of_le hqR hqN
  exact (dist_triangle _ _ _).trans ((add_le_add (hd.trans ha) (hb'.trans hi)).trans
    (by ring_nf; exact le_rfl))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def q15 {J : Type*} [Fintype J] (q : ℕ)
    (c x : J → UnitAddCircle) : ℝ := q21 q (x - c)

theorem q45 {J : Type*} [Fintype J] (q : ℕ)
    (c x : J → UnitAddCircle) : 0 ≤ q15 q c x ∧ q15 q c x ≤ 1 :=
  q99 q (x - c)

theorem q78 {J : Type*} [Fintype J] (q : ℕ)
    (c : J → UnitAddCircle) : LipschitzWith ((q : ℝ≥0) / 4) (q15 q c) := by
  unfold q15
  simpa only [mul_one, Function.comp_def, sub_eq_add_neg] using
    (q80 (J := J) q).comp (isometry_add_right (-c)).lipschitz

theorem q26 {J : Type*} [Fintype J] {q : ℕ}
    (hq : 0 < q) (c x : J → UnitAddCircle) (h : q15 q c x ≠ 0) (j : J) :
    dist (x j) (c j) < 4 / (q : ℝ) := by
  have hnorm := q94 hq (x - c) h
  calc
    dist (x j) (c j) = ‖(x - c) j‖ := dist_eq_norm _ _
    _ ≤ ‖x - c‖ := norm_le_pi_norm (x - c) j
    _ < _ := hnorm

theorem q71 {J : Type*} [Fintype J] [DecidableEq J] (N : J → ℕ)
    [∀ j, NeZero (N j)] {q : ℕ} (hq : 0 < q) (hN : ∀ j, q ≤ N j)
    (c : J → UnitAddCircle) :
    1 / (2 * (2 * (q : ℝ)) ^ Fintype.card J) ≤
      𝔼 u : (j : J) → ZMod (N j), q15 q c (fun j => ZMod.toAddCircle (u j)) := by
  classical
  choose e he using fun j => q44 hq (hN j) (c j)
  let E : ((j : J) → Fin (N j / q)) → ((j : J) → ZMod (N j)) := fun a j => e j (a j)
  have hinj : Function.Injective E := by
    intro a b h
    funext j
    exact (e j).injective (congrFun h j)
  let W : ((j : J) → ZMod (N j)) → ℝ :=
    fun u => q15 q c (fun j => ZMod.toAddCircle (u j))
  have hhalf (a : (j : J) → Fin (N j / q)) : 1 / 2 ≤ W (E a) := by
    apply q93 hq
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    simpa only [Pi.sub_apply, ← dist_eq_norm] using he j (a j)
  have hsum : (Fintype.card ((j : J) → Fin (N j / q)) : ℝ) / 2 ≤ ∑ u, W u := by
    have h := Finset.sum_le_sum_of_injOn (s := Finset.univ) (t := Finset.univ)
      (f := fun _ : (j : J) → Fin (N j / q) => (1 / 2 : ℝ)) (g := W)
      E hinj.injOn (Finset.subset_univ _) (fun a _ => hhalf a)
      (fun u _ _ => (q45 q c _).1)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div] using h
  have hcard : (Fintype.card ((j : J) → ZMod (N j)) : ℝ) ≤
      (2 * (q : ℝ)) ^ Fintype.card J * (Fintype.card ((j : J) → Fin (N j / q)) : ℝ) := by
    simp only [Fintype.card_pi, ZMod.card, Fintype.card_fin, Nat.cast_prod]
    calc
      (∏ j, (N j : ℝ)) ≤ ∏ j, 2 * (q : ℝ) * (N j / q : ℕ) := by
        apply Finset.prod_le_prod
        · intro j _; positivity
        · intro j _; exact_mod_cast q73 hq (hN j)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  have hd : (0 : ℝ) < Fintype.card ((j : J) → ZMod (N j)) := by
    exact_mod_cast Fintype.card_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Fintype.expect_eq_sum_div_card]
  change 1 / (2 * (2 * (q : ℝ)) ^ Fintype.card J) ≤ (∑ u, W u) / _
  apply (le_div_iff₀ hd).mpr
  calc
    _ = (Fintype.card ((j : J) → ZMod (N j)) : ℝ) /
        (2 * (2 * (q : ℝ)) ^ Fintype.card J) := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * (2 * (q : ℝ)) ^ Fintype.card J)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hsum
        (by positivity : 0 ≤ 2 * (2 * (q : ℝ)) ^ Fintype.card J)]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem q31 {k : ℕ} (hk : 1 ≤ k) :
    0 < 1 / (16 * (k : ℝ)) ∧ 1 / (16 * (k : ℝ)) ≤ 1 / 16 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem q85 {N k : ℕ} [NeZero N] (hk : 1 ≤ k)
    (x : ZMod N)
    (hx : dist (ZMod.toAddCircle x) ((1 / 4 : ℝ) : UnitAddCircle) ≤ 1 / (16 * (k : ℝ))) :
    2 * x.val < N := by
  obtain ⟨_, hr⟩ := q31 hk
  have hc : 1 / (16 * (k : ℝ)) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 - 1 / (16 * (k : ℝ)) := by
    constructor <;> linarith
  have he := q23 x hc hx
  have hfrac : (x.val : ℝ) / N < 1 / 2 := by linarith [(abs_le.mp he).2]
  have hNR : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hmul : 2 * (x.val : ℝ) < N := by linarith [(div_lt_iff₀ hNR).mp hfrac]
  exact_mod_cast hmul

theorem q81 {N k : ℕ} [NeZero N] (hk : 1 ≤ k)
    (d : ZMod N)
    (hd : dist (ZMod.toAddCircle d) ((1 / (4 * (k : ℝ)) : ℝ) : UnitAddCircle) ≤
      1 / (16 * (k : ℝ))) :
    0 < d.val ∧ 2 * k * d.val < N := by
  obtain ⟨hr0, hr⟩ := q31 hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have heq : 1 / (4 * (k : ℝ)) = 4 * (1 / (16 * (k : ℝ))) := by ring
  have hc : 1 / (16 * (k : ℝ)) < 1 / (4 * (k : ℝ)) ∧
      1 / (4 * (k : ℝ)) < 1 - 1 / (16 * (k : ℝ)) := by
    rw [heq]
    constructor <;> linarith
  have he := q23 d hc hd
  have hf0 : 0 < (d.val : ℝ) / N := by rw [heq] at he; linarith [(abs_le.mp he).1]
  have heq' : 1 / (2 * (k : ℝ)) = 8 * (1 / (16 * (k : ℝ))) := by ring
  have hf1 : (d.val : ℝ) / N < 1 / (2 * (k : ℝ)) := by
    rw [heq] at he
    rw [heq']
    linarith [(abs_le.mp he).2]
  have hNR : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  constructor
  · have h := (lt_div_iff₀ hNR).mp hf0
    simpa only [zero_mul, Nat.cast_pos] using h
  · have h := (div_lt_div_iff₀ hNR (by positivity : 0 < 2 * (k : ℝ))).mp hf1
    have hh : 2 * (k : ℝ) * d.val < N := by nlinarith
    exact_mod_cast hh

theorem q57 {N k : ℕ} [NeZero N]
    (x d : ZMod N) (hx : 2 * x.val < N) (hd : 2 * k * d.val < N)
    {i : ℕ} (hi : i < k) :
    (x + (i : ZMod N) * d).val = x.val + i * d.val := by
  have hid : i * d.val ≤ k * d.val := Nat.mul_le_mul_right _ hi.le
  have hsum : x.val + i * d.val < N := by nlinarith
  have he : x + (i : ZMod N) * d = ((x.val + i * d.val : ℕ) : ZMod N) := by simp
  rw [he, ZMod.val_natCast_of_lt hsum]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def q16 {J : Type*} (k : ℕ) : J × Bool → UnitAddCircle :=
  fun t => if t.2 then ((1 / (4 * (k : ℝ)) : ℝ) : UnitAddCircle) else ((1 / 4 : ℝ) : UnitAddCircle)

noncomputable def q11 {J : Type*} [Fintype J] (k : ℕ)
    (w : J × Bool → UnitAddCircle) : ℝ :=
  q15 (64 * k) (q16 k) w

theorem q35 {J : Type*} [Fintype J] (k : ℕ)
    (w : J × Bool → UnitAddCircle) :
    0 ≤ q11 k w ∧ q11 k w ≤ 1 :=
  q45 _ _ _

theorem q64 {J : Type*} [Fintype J] (k : ℕ) :
    LipschitzWith (((64 * k : ℕ) : ℝ≥0) / 4) (q11 (J := J) k) :=
  q78 _ _

theorem q50 {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] {k : ℕ} (hk : 1 ≤ k)
    (u : (t : J × Bool) → ZMod (N t.1))
    (hu : q11 k (fun t => ZMod.toAddCircle (u t)) ≠ 0) (j : J) :
    2 * (u (j, false)).val < N j ∧
      0 < (u (j, true)).val ∧ 2 * k * (u (j, true)).val < N j := by
  have hk0 : 0 < 64 * k := by omega
  have hr : 4 / ((64 * k : ℕ) : ℝ) = 1 / (16 * (k : ℝ)) := by push_cast; ring
  have hx := q26 hk0 (q16 k)
    (fun t => ZMod.toAddCircle (u t)) hu (j, false)
  have hd := q26 hk0 (q16 k)
    (fun t => ZMod.toAddCircle (u t)) hu (j, true)
  rw [hr] at hx hd
  simp only [q16, Bool.false_eq_true, ↓reduceIte] at hx
  simp only [q16, ↓reduceIte] at hd
  exact ⟨q85 hk _ hx.le, q81 hk _ hd.le⟩

theorem q53 {J : Type*} [Fintype J] [DecidableEq J]
    (N : J → ℕ) [∀ j, NeZero (N j)] {k : ℕ} (hk : 1 ≤ k) (hN : ∀ j, 64 * k ≤ N j) :
    1 / (2 * (128 * (k : ℝ)) ^ (Fintype.card J * 2)) ≤
      𝔼 u : (t : J × Bool) → ZMod (N t.1),
        q11 k (fun t => ZMod.toAddCircle (u t)) := by
  have h := q71 (fun t : J × Bool => N t.1)
    (show 0 < 64 * k by omega) (fun t => hN t.1) (q16 k)
  simpa only [q11, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat, show (2 : ℝ) * (64 * (k : ℝ)) = 128 * k by ring] using h

noncomputable def q20 {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) (k : ℕ)
    (z : ZMod (∏ j, N j) × ZMod (∏ j, N j)) : ℝ :=
  q11 k (q33 N hN z)

theorem q86 {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] [NeZero (∏ j, N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))
    {k : ℕ} (hk : 1 ≤ k) (hsize : ∀ j, 64 * k ≤ N j) :
    1 / (2 * (128 * (k : ℝ)) ^ (Fintype.card J * 2)) ≤
      𝔼 z, q20 N hN k z := by
  classical
  have he := q92 N hN
    (fun u => q11 k (fun t => ZMod.toAddCircle (u t)))
  change (𝔼 z, q20 N hN k z) = _ at he
  rw [he]
  exact q53 N hk hsize

theorem q75 {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) {k : ℕ} (hk : 1 ≤ k)
    (x d : ZMod (∏ j, N j)) (h : q20 N hN k (x, d) ≠ 0) :
    (∀ j, 0 < (ZMod.prodEquivPi N hN d j).val) ∧
    ∀ i : ℕ, i < k → ∀ j,
      (ZMod.prodEquivPi N hN (x + (i : ZMod (∏ j, N j)) * d) j).val =
        (ZMod.prodEquivPi N hN x j).val + i * (ZMod.prodEquivPi N hN d j).val := by
  have hb (j : J) := q50 N hk
    (q24 N hN (x, d)) h j
  change ∀ j, 2 * (ZMod.prodEquivPi N hN x j).val < N j ∧
    0 < (ZMod.prodEquivPi N hN d j).val ∧
      2 * k * (ZMod.prodEquivPi N hN d j).val < N j at hb
  refine ⟨fun j => (hb j).2.1, fun i hi j => ?_⟩
  have hv := q57 (ZMod.prodEquivPi N hN x j)
    (ZMod.prodEquivPi N hN d j) (hb j).1 (hb j).2.2 hi
  simpa only [map_add, map_mul, map_natCast, Pi.add_apply, Pi.mul_apply, Pi.natCast_apply] using hv

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem q46 {J : Type*} [Fintype J]
    (f : (J → UnitAddCircle) → ℂ) (L B : ℝ≥0) (hf : LipschitzWith L f)
    (hB : ∀ x, ‖f x‖ ≤ B) {δ P : ℝ} (hδ : 0 < δ) (hP : 0 ≤ P)
    (hJ : (Fintype.card J : ℝ) ≤ P) (hL : (L : ℝ) ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P) :
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → J → ℤ) (c : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) ∧
      (∀ a j, |(frequency a j : ℝ)| ≤ Real.exp ((2 * P + 2) ^ 4)) ∧
      (∑ a, ‖c a‖) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) * B ∧
      ∀ x, ‖f x - ∑ a, c a * ∏ j, CircleFourier.character (frequency a j • x j)‖ ≤ δ := by
  classical
  have hact : ∀ t : J → UnitAddCircle, Isometry (fun x : J → UnitAddCircle => t +ᵥ x) :=
    fun t => isometry_add_left t
  let A := CircleFourier.torusCoordinateAction hact
  have horbit : ∀ i (t : UnitAddCircle) x, dist ((A i).act t x) x ≤ (1 : ℝ≥0) * ‖t‖ := by
    intro i t x
    change dist ((Pi.single i t : J → UnitAddCircle) + x) x ≤ (1 : ℝ) * ‖t‖
    rw [one_mul, dist_eq_norm, add_sub_cancel_right]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg t)).mpr
    intro j
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]
  obtain ⟨F, inst, frequency, v, hcard, hfrequency, hv, hchar, _, herr⟩ :=
    CircleFourier.exists_controlled_commuting_circle_decomposition A
      (CircleFourier.torusCoordinateAction_commutes hact) f L B 1 hf hB horbit δ P hδ hP hJ hL
      (by simpa using Real.one_le_exp hP) hδP
  let _ := inst
  have he (a : F) (x : J → UnitAddCircle) :
      v a x = (∏ j, CircleFourier.character (frequency a j • x j)) * v a 0 := by
    have hc : ∀ i (t : UnitAddCircle) z,
        v a ((Pi.single i t : J → UnitAddCircle) +ᵥ z) = CircleFourier.character (frequency a i • t) * v a z :=
      fun i t z => hchar a i t z
    have hh := CircleFourier.torus_character_of_coordinate_characters (v a) (frequency a) hc x 0
    change v a (x + 0) = _ at hh
    simpa only [add_zero] using hh
  refine ⟨F, inst, frequency, fun a => v a 0, hcard, hfrequency, ?_, ?_⟩
  · calc
      _ ≤ ∑ _a : F, (B : ℝ) := Finset.sum_le_sum (fun a _ => (hv a).2 0)
      _ = (Fintype.card F : ℝ) * B := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard B.coe_nonneg
  · intro x
    have hs : (∑ a, v a x) = ∑ a, v a 0 * ∏ j, CircleFourier.character (frequency a j • x j) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [he a x, mul_comm]
    simpa only [hs, norm_sub_rev] using herr x

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem q54 {J : Type*} [Fintype J]
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → J × Bool → ℤ) (c : F → ℂ),
      ∀ (N : J → ℕ) [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))
        (z : ZMod (∏ j, N j) × ZMod (∏ j, N j)),
        ‖(q20 N hN k z : ℂ) -
          ∑ a, c a * q39 N hN (frequency a) z‖ ≤ δ := by
  let L : ℝ≥0 := ((64 * k : ℕ) : ℝ≥0) / 4
  let f : ((J × Bool) → UnitAddCircle) → ℂ := fun w => (q11 k w : ℂ)
  have hf : LipschitzWith L f := by
    simpa only [one_mul, Function.comp_def] using
      Complex.isometry_ofReal.lipschitz.comp (q64 (J := J) k)
  have hB : ∀ w, ‖f w‖ ≤ (1 : ℝ≥0) := by
    intro w
    simpa only [f, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (q35 k w).1, NNReal.coe_one] using
      (q35 k w).2
  let P : ℝ := Fintype.card (J × Bool) + L + δ⁻¹
  have hi : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
  have hc : (0 : ℝ) ≤ Fintype.card (J × Bool) := Nat.cast_nonneg _
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hJ : (Fintype.card (J × Bool) : ℝ) ≤ P := by dsimp [P]; linarith [L.coe_nonneg]
  have hL : (L : ℝ) ≤ Real.exp P := by
    have he := Real.add_one_le_exp P
    dsimp [P] at he
    linarith
  have hδP : δ⁻¹ ≤ Real.exp P := by
    have he := Real.add_one_le_exp P
    dsimp [P] at he
    linarith [L.coe_nonneg]
  obtain ⟨F, inst, frequency, c, _, _, _, happ⟩ :=
    q46 f L 1 hf hB hδ hP hJ hL hδP
  refine ⟨F, inst, frequency, c, ?_⟩
  intro N _ hN z
  exact happ (q33 N hN z)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem q58 {J X : Type*} [Fintype J] [Fintype X]
    (c : J → ℂ) (H : J → X → ℂ) (f : X → ℂ) {error : ℝ}
    (h : ∀ j, ‖𝔼 x, H j x * f x‖ ≤ error) :
    ‖𝔼 x, (∑ j, c j * H j x) * f x‖ ≤ (∑ j, ‖c j‖) * error := by
  have he : (𝔼 x, (∑ j, c j * H j x) * f x) = ∑ j, c j * (𝔼 x, H j x * f x) := by
    simp only [Finset.sum_mul, Finset.expect_sum_comm, mul_assoc, ← Finset.mul_expect]
  rw [he]
  calc
    _ ≤ ∑ j, ‖c j * (𝔼 x, H j x * f x)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖c j‖ * error := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def q38 {R J : Type*} [AddMonoid R] [Fintype J]
    (c : J → ℂ) (Psi : J → AddChar (R × R) ℂ) (z : R × R) : ℂ :=
  ∑ j, c j * Psi j z

end Erdos3

end

end OAI
end

section
/-! A single Fourier character witnesses a prime-interval counting discrepancy.
This is the test-separation portion of OpenAI's absolute CRT counting contradiction.
Thomas Fredrickson with Codex adapted it to the registry. -/
namespace Erdos142Fourier
open OAI.Erdos3 Real
open scoped BigOperators

def Gap (k m : ℕ) [NeZero m] (μ : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∃ χ : AddChar (ZMod m × ZMod m) ℂ,
    ε < ‖𝔼 z, χ z * ((∏ j : Fin k, ((μ (z.1+(j.val:ZMod m)*z.2).val):ℂ))-1)‖

theorem detect : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R5_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro k hk
  let β : ℝ := min 1 (1/(2*(128*(k:ℝ))^(Fintype.card Unit*2)))
  have hkreal : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hβ : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ1 : β ≤ 1 := min_le_left _ _
  let η := β/8
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨F,inst,frequency,c,approx⟩ := q54 (J:=Unit) k hη
  let _ := inst
  let L : ℝ := ∑ i, ‖c i‖
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => norm_nonneg _
  let ε := β/(8*(L+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hL1 : L+1 ≠ 0 := by linarith
  have heq : (L+1)*ε = β/8 := by dsimp [ε]; field_simp [hL1]
  have hε1 : ε ≤ 1 := by nlinarith [mul_nonneg hL hε.le]
  have hsmall : L*ε+η*(2+1)<β := by dsimp [η]; nlinarith
  refine ⟨ε,hε,?_⟩
  intro N hp μ hN hμ hfree
  letI : NeZero N := ⟨hp.ne_zero⟩
  let sizes := fun _ : Unit => N
  let M := ∏ j, sizes j
  have he : M=N := by simp [M,sizes]
  letI : NeZero M := ⟨he ▸ hp.ne_zero⟩
  letI : NeZero (∏ j, sizes j) := ‹NeZero M›
  have move (m : ℕ) [NeZero m] (h : m=N) : Gap k m μ ε → Gap k N μ ε := by subst m; exact id
  apply move M he
  have cop : Pairwise (fun i j => (sizes i).Coprime (sizes j)) := fun i j h => (h (Subsingleton.elim i j)).elim
  let G := fun z : ZMod M × ZMod M => ∏ i : Fin k, μ (z.1+(i.val:ZMod M)*z.2).val
  have hG (z) : 0 ≤ G z := Finset.prod_nonneg fun i _ => hμ _ ((ZMod.val_lt _).trans_le he.le)
  let Ψ := fun j => q39 sizes cop (frequency j)
  let H := q38 c Ψ
  by_contra hnone
  have hper (χ : AddChar (ZMod M × ZMod M) ℂ) :
      ‖𝔼 z, χ z*((G z : ℂ)-1)‖ ≤ ε := by
    apply le_of_not_gt
    intro h
    apply hnone
    exact ⟨χ, by simpa only [G,Complex.ofReal_prod] using h⟩
  have hclose : ‖(𝔼 z, (G z:ℂ))-1‖ ≤ ε := by
    simpa only [AddChar.one_apply,one_mul,Finset.expect_sub_distrib,Fintype.expect_const] using hper 1
  have hm : (𝔼 z, G z) ≤ 2 := (q55 G hclose).trans (by linarith)
  have hH : ‖(𝔼 z, H z*(G z:ℂ))-(𝔼 z,H z)‖ ≤ L*ε := by
    have h := q58 c (fun j z => Ψ j z) (fun z => (G z:ℂ)-1) (fun j => hper (Ψ j))
    simpa only [H,q38,mul_sub,mul_one,Finset.expect_sub_distrib] using h
  apply q49 (q20 sizes cop k) G H hβ
    ((min_le_right _ _).trans (q86 sizes cop (by omega) (fun _ => hN)))
    hG hm _ hη.le (approx sizes cop) hH hsmall
  intro z
  have val (x : ZMod M) : ((ZMod.prodEquivPi sizes cop x) ()).val = x.val := by
    have h : (ZMod.prodEquivPi sizes cop x) () = (x.val:ZMod N) := by
      calc
        _ = (ZMod.prodEquivPi sizes cop (x.val : ZMod M)) () := by rw [ZMod.natCast_zmod_val]
        _ = _ := by rw [map_natCast]; rfl
    change ((ZMod.prodEquivPi sizes cop x) () : ZMod N).val = _
    rw [h,ZMod.val_natCast,Nat.mod_eq_of_lt ((ZMod.val_lt x).trans_le he.le)]
  by_contra hn
  obtain ⟨hw,hprod⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hd,hprog⟩ := q75 sizes cop (by omega : 1 ≤ k) z.1 z.2 hw
  apply hfree
  refine ⟨z.1.val,z.2.val,by simpa only [val] using hd (),?_⟩
  intro j hj
  have heq' : (z.1+(j:ZMod M)*z.2).val = z.1.val+j*z.2.val := by
    simpa only [val] using hprog j hj ()
  rw [← heq']
  exact ⟨(ZMod.val_lt _).trans_le he.le,(Finset.prod_ne_zero_iff.mp hprod) ⟨j,hj⟩ (Finset.mem_univ _)⟩
end Erdos142Fourier
end

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R5_H1_R1_H1_R1_H1_R1_H1_R1.H1 := Erdos142Fourier.detect
