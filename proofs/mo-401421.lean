import OMAStatements.S_mo_401421
import Mathlib

-- Credit: @pankajarm

open Polynomial

namespace OMA.X178C

open OMA.S_mo_401421

theorem hyp_add (p q : ℝ[X]) : hypPolyOp (p + q) = hypPolyOp p + hypPolyOp q := by
  unfold hypPolyOp
  rw [Polynomial.sum_add_index]
  · intro i; simp
  · intro a b1 b2; simp only [map_add]; ring

theorem hyp_monomial (n : ℕ) (a : ℝ) : hypPolyOp (monomial n a) =
    C a * (C (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) * X ^ n - C (4 * (n : ℝ) ^ 2) * X ^ (n + 1)) := by
  unfold hypPolyOp
  rw [Polynomial.sum_monomial_index]
  simp

theorem hyp_coeff (P : ℝ[X]) (k : ℕ) : (hypPolyOp P).coeff (k + 1) =
    P.coeff (k + 1) * (2 * ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) - 1)) -
      P.coeff k * (4 * (k : ℝ) ^ 2) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [hyp_add, coeff_add, hp, hq, coeff_add, coeff_add]; ring
  | monomial n a =>
    rw [hyp_monomial]
    simp only [coeff_C_mul, coeff_sub, coeff_X_pow, coeff_monomial]
    by_cases h1 : n = k + 1
    · subst h1; simp
    · by_cases h2 : n = k
      · subst h2; simp
      · have h3 : k + 1 ≠ n := fun h => h1 h.symm
        have h4 : k ≠ n := fun h => h2 h.symm
        have h5 : k + 1 ≠ n + 1 := by omega
        simp [h1, h2, h3, h4]

theorem hyp_coeff0 (P : ℝ[X]) : (hypPolyOp P).coeff 0 = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [hyp_add, coeff_add, hp, hq, add_zero]
  | monomial n a =>
    rw [hyp_monomial]
    rcases n with _ | n
    · simp
    · simp [coeff_X_pow]

theorem hyp_deg (P : ℝ[X]) (hP : 1 ≤ P.natDegree) :
    (hypPolyOp P).natDegree = P.natDegree + 1 := by
  set m := P.natDegree with hm
  have hP0 : P ≠ 0 := by rintro rfl; simp at hm; omega
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [hyp_coeff]
    rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
    ring
  · rw [hyp_coeff, coeff_eq_zero_of_natDegree_lt (by omega)]
    have hl : P.coeff m ≠ 0 := by
      have := leadingCoeff_ne_zero.mpr hP0; exact this
    have hm1 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    simp only [zero_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero hl (by positivity)

theorem iter_deg (s : ℕ) (hs : 1 ≤ s) (n : ℕ) :
    (hypPolyOp^[n] (X ^ s)).natDegree = s + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hyp_deg _ (by omega), ih]; ring

theorem evalPoly_coeff (s : ℕ) (hs : 1 ≤ s) (Q : ℝ[X]) (hQ : Q ≠ 0) :
    (evalPolyOnHypOp Q (X ^ s)).coeff (s + Q.natDegree) ≠ 0 := by
  unfold evalPolyOnHypOp
  rw [Polynomial.sum_def, finsetSum_coeff]
  rw [Finset.sum_eq_single Q.natDegree]
  · rw [coeff_C_mul]
    apply mul_ne_zero (leadingCoeff_ne_zero.mpr hQ)
    have h := iter_deg s hs Q.natDegree
    have hne : hypPolyOp^[Q.natDegree] (X ^ s) ≠ 0 := by
      intro h0; rw [h0] at h; simp at h; omega
    rw [← h]
    exact leadingCoeff_ne_zero.mpr hne
  · intro b hb hne
    rw [coeff_C_mul]
    have := le_natDegree_of_mem_supp b hb
    rw [coeff_eq_zero_of_natDegree_lt (p := hypPolyOp^[b] (X ^ s)) (by rw [iter_deg s hs]; omega)]
    ring
  · intro h; exact absurd (natDegree_mem_support_of_nonzero hQ) h

theorem hypCoord_pos (x : ℝ) : hypCoord x 1 = 1 / (x ^ 2 + 1) := by
  simp [hypCoord]

theorem exists_nonroot (R : ℝ[X]) (hR : R ≠ 0) : ∃ x y : ℝ, 0 < y ∧ R.eval (hypCoord x y) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hR
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => hypCoord (n : ℝ) 1)
  · intro a b hab
    simp only [hypCoord_pos] at hab
    have h1 : ((a : ℝ) ^ 2 + 1) = (b : ℝ) ^ 2 + 1 := by
      have ha : (0:ℝ) < (a:ℝ)^2 + 1 := by positivity
      have hb : (0:ℝ) < (b:ℝ)^2 + 1 := by positivity
      field_simp at hab; linarith
    have : (a : ℝ) ^ 2 = (b : ℝ) ^ 2 := by linarith
    have : (a : ℝ) = b := by
      have := (pow_left_inj₀ (Nat.cast_nonneg a) (Nat.cast_nonneg b) (by norm_num : 2 ≠ 0)).mp this
      exact this
    exact_mod_cast this
  · intro n
    exact hcon _ _ one_pos


theorem hyp_eval (P : ℝ[X]) (t : ℝ) : (hypPolyOp P).eval t =
    4 * t ^ 2 * (1 - t) * (derivative (derivative P)).eval t +
      2 * t * (1 - 2 * t) * (derivative P).eval t := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [hyp_add, eval_add, derivative_add, hp, hq]; ring
  | monomial n a =>
    rw [hyp_monomial]
    rcases n with _ | _ | k
    · simp
    · simp; ring
    · simp only [derivative_monomial, eval_monomial, eval_mul, eval_C, eval_sub, eval_pow, eval_X]
      push_cast
      ring

theorem eigen1 (s : ℕ) : HasHypLaplacian (hypEigen1 s)
    (fun x y => (s : ℝ) * ((s : ℝ) - 1) * hypEigen1 s x y) := by
  refine ⟨fun _ _ => 0, fun _ y => (s : ℝ) * y ^ (s - 1), fun _ _ => 0,
    fun _ y => (s : ℝ) * (((s - 1 : ℕ) : ℝ) * y ^ (s - 1 - 1)), fun x y hy => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [hypEigen1]; exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · simp only [hypEigen1]; exact hasDerivAt_pow s y
  · exact (hasDerivAt_pow (s - 1) y).const_mul _
  · simp only [hypEigen1]
    rcases s with _ | _ | k
    · simp
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring

/-- Derivative data for `w = y / (x^2 + y^2)`. -/
theorem w_dx (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => y / (t ^ 2 + y ^ 2)) (-2 * x * y / (x ^ 2 + y ^ 2) ^ 2) x := by
  have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have := (hasDerivAt_const x y).fun_div (((hasDerivAt_id' x).fun_pow 2).add_const (y ^ 2)) hr
  exact this.congr_deriv (by field_simp; ring)

theorem w_dy (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => t / (x ^ 2 + t ^ 2)) ((x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2) y := by
  have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have := (hasDerivAt_id' y).fun_div (((hasDerivAt_id' y).fun_pow 2).const_add (x ^ 2)) hr
  exact this.congr_deriv (by field_simp; ring)

theorem wx_dx (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => -2 * t * y / (t ^ 2 + y ^ 2) ^ 2)
      ((6 * x ^ 2 * y - 2 * y ^ 3) / (x ^ 2 + y ^ 2) ^ 3) x := by
  have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have := (((hasDerivAt_id' x).const_mul (-2)).mul_const y).fun_div
    ((((hasDerivAt_id' x).fun_pow 2).add_const (y ^ 2)).fun_pow 2) (pow_ne_zero 2 hr)
  exact this.congr_deriv (by field_simp; ring)

theorem v_dx (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => y ^ 2 / (t ^ 2 + y ^ 2)) (-2 * x * y ^ 2 / (x ^ 2 + y ^ 2) ^ 2) x := by
  have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have := (hasDerivAt_const x (y ^ 2)).fun_div (((hasDerivAt_id' x).fun_pow 2).add_const (y ^ 2)) hr
  exact this.congr_deriv (by field_simp; ring)

theorem v_dy (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => t ^ 2 / (x ^ 2 + t ^ 2)) (2 * x ^ 2 * y / (x ^ 2 + y ^ 2) ^ 2) y := by
  have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have := ((hasDerivAt_id' y).fun_pow 2).fun_div (((hasDerivAt_id' y).fun_pow 2).const_add (x ^ 2)) hr
  exact this.congr_deriv (by field_simp; ring)

theorem vx_dx (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => -2 * t * y ^ 2 / (t ^ 2 + y ^ 2) ^ 2)
      ((6 * x ^ 2 * y ^ 2 - 2 * y ^ 4) / (x ^ 2 + y ^ 2) ^ 3) x := by
  have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have := (((hasDerivAt_id' x).const_mul (-2)).mul_const (y ^ 2)).fun_div
    ((((hasDerivAt_id' x).fun_pow 2).add_const (y ^ 2)).fun_pow 2) (pow_ne_zero 2 hr)
  exact this.congr_deriv (by field_simp; ring)

theorem vy_dy (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => 2 * x ^ 2 * t / (x ^ 2 + t ^ 2) ^ 2)
      ((2 * x ^ 4 - 6 * x ^ 2 * y ^ 2) / (x ^ 2 + y ^ 2) ^ 3) y := by
  have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have := ((hasDerivAt_id' y).const_mul (2 * x ^ 2)).fun_div
    ((((hasDerivAt_id' y).fun_pow 2).const_add (x ^ 2)).fun_pow 2) (pow_ne_zero 2 hr)
  exact this.congr_deriv (by field_simp; ring)

theorem wy_dy (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => (x ^ 2 - t ^ 2) / (x ^ 2 + t ^ 2) ^ 2)
      ((2 * y ^ 3 - 6 * x ^ 2 * y) / (x ^ 2 + y ^ 2) ^ 3) y := by
  have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have := (((hasDerivAt_id' y).fun_pow 2).const_sub (x ^ 2)).fun_div
    ((((hasDerivAt_id' y).fun_pow 2).const_add (x ^ 2)).fun_pow 2) (pow_ne_zero 2 hr)
  exact this.congr_deriv (by field_simp; ring)

/-- Generic chain rule pattern. -/
theorem chain2 (g' g'' : ℝ → ℝ) (w w1 w2 : ℝ → ℝ) (a : ℝ)
    (hg' : HasDerivAt g' (g'' (w a)) (w a)) (hw : HasDerivAt w (w1 a) a)
    (hw1 : HasDerivAt w1 (w2 a) a) :
    HasDerivAt (fun t => g' (w t) * w1 t) (g'' (w a) * w1 a * w1 a + g' (w a) * w2 a) a := by
  have := (hg'.comp a hw).fun_mul hw1
  exact this

theorem lap_comp (g g' g'' : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, HasDerivAt g' (g'' t) t) (w wx wy wxx wyy : ℝ → ℝ → ℝ)
    (h1 : ∀ x y, 0 < y → HasDerivAt (fun s => w s y) (wx x y) x)
    (h2 : ∀ x y, 0 < y → HasDerivAt (fun s => wx s y) (wxx x y) x)
    (h3 : ∀ x y, 0 < y → HasDerivAt (fun s => w x s) (wy x y) y)
    (h4 : ∀ x y, 0 < y → HasDerivAt (fun s => wy x s) (wyy x y) y) :
    HasHypLaplacian (fun x y => g (w x y)) (fun x y => y ^ 2 *
      (g'' (w x y) * (wx x y ^ 2 + wy x y ^ 2) + g' (w x y) * (wxx x y + wyy x y))) := by
  refine ⟨fun x y => g' (w x y) * wx x y, fun x y => g' (w x y) * wy x y,
    fun x y => g'' (w x y) * wx x y * wx x y + g' (w x y) * wxx x y,
    fun x y => g'' (w x y) * wy x y * wy x y + g' (w x y) * wyy x y,
    fun x y hy => ⟨(hg _).comp x (h1 x y hy), ?_, (hg _).comp y (h3 x y hy), ?_, by ring⟩⟩
  · exact chain2 g' g'' (fun s => w s y) (fun s => wx s y) (fun s => wxx s y) x (hg' _)
      (h1 x y hy) (h2 x y hy)
  · exact chain2 g' g'' (fun s => w x s) (fun s => wy x s) (fun s => wyy x s) y (hg' _)
      (h3 x y hy) (h4 x y hy)

theorem hl_congr (u L L' : ℝ → ℝ → ℝ) (h : HasHypLaplacian u L)
    (e : ∀ x y, 0 < y → L x y = L' x y) : HasHypLaplacian u L' := by
  obtain ⟨a, b, c, d, hh⟩ := h
  exact ⟨a, b, c, d, fun x y hy => ⟨(hh x y hy).1, (hh x y hy).2.1, (hh x y hy).2.2.1,
    (hh x y hy).2.2.2.1, by rw [← e x y hy]; exact (hh x y hy).2.2.2.2⟩⟩

theorem eigen2 (s : ℕ) : HasHypLaplacian (hypEigen2 s)
    (fun x y => (s : ℝ) * ((s : ℝ) - 1) * hypEigen2 s x y) := by
  have := lap_comp (fun w => w ^ s) (fun w => (s : ℝ) * w ^ (s - 1))
    (fun w => (s : ℝ) * (((s - 1 : ℕ) : ℝ) * w ^ (s - 1 - 1)))
    (fun t => hasDerivAt_pow s t) (fun t => (hasDerivAt_pow (s - 1) t).const_mul _)
    (fun x y => y / (x ^ 2 + y ^ 2)) (fun x y => -2 * x * y / (x ^ 2 + y ^ 2) ^ 2)
    (fun x y => (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2)
    (fun x y => (6 * x ^ 2 * y - 2 * y ^ 3) / (x ^ 2 + y ^ 2) ^ 3)
    (fun x y => (2 * y ^ 3 - 6 * x ^ 2 * y) / (x ^ 2 + y ^ 2) ^ 3)
    (fun x y hy => w_dx x y hy) (fun x y hy => wx_dx x y hy) (fun x y hy => w_dy x y hy)
    (fun x y hy => wy_dy x y hy)
  apply hl_congr _ _ _ this
  intro x y hy
  have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have e1 : (6 * x ^ 2 * y - 2 * y ^ 3) / (x ^ 2 + y ^ 2) ^ 3 +
      (2 * y ^ 3 - 6 * x ^ 2 * y) / (x ^ 2 + y ^ 2) ^ 3 = 0 := by
    field_simp; ring
  have e2 : y ^ 2 * ((-2 * x * y / (x ^ 2 + y ^ 2) ^ 2) ^ 2 +
      ((x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2) ^ 2) = (y / (x ^ 2 + y ^ 2)) ^ 2 := by
    field_simp; ring
  simp only [hypEigen2]
  rw [e1]
  set w := y / (x ^ 2 + y ^ 2)
  rcases s with _ | _ | k
  · simp
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    rw [mul_zero, add_zero]
    have : y ^ 2 * ((((k + 1 + 1 : ℕ) : ℝ)) * ((k + 1 : ℝ) * w ^ k) *
      ((-2 * x * y / (x ^ 2 + y ^ 2) ^ 2) ^ 2 + ((x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2) ^ 2)) =
        ((k + 1 + 1 : ℕ) : ℝ) * ((k + 1 : ℝ) * w ^ k) * w ^ 2 := by
      rw [← e2]; ring
    push_cast at this
    rw [this]
    ring

theorem polyLap (P : ℝ[X]) : HasHypLaplacian (fun x y => P.eval (hypCoord x y))
    (fun x y => (hypPolyOp P).eval (hypCoord x y)) := by
  have := lap_comp (fun t => P.eval t) (fun t => (derivative P).eval t)
    (fun t => (derivative (derivative P)).eval t)
    (fun t => Polynomial.hasDerivAt P t) (fun t => Polynomial.hasDerivAt _ t)
    (fun x y => y ^ 2 / (x ^ 2 + y ^ 2)) (fun x y => -2 * x * y ^ 2 / (x ^ 2 + y ^ 2) ^ 2)
    (fun x y => 2 * x ^ 2 * y / (x ^ 2 + y ^ 2) ^ 2)
    (fun x y => (6 * x ^ 2 * y ^ 2 - 2 * y ^ 4) / (x ^ 2 + y ^ 2) ^ 3)
    (fun x y => (2 * x ^ 4 - 6 * x ^ 2 * y ^ 2) / (x ^ 2 + y ^ 2) ^ 3)
    (fun x y hy => v_dx x y hy) (fun x y hy => vx_dx x y hy) (fun x y hy => v_dy x y hy)
    (fun x y hy => vy_dy x y hy)
  apply hl_congr _ _ _ this
  intro x y hy
  have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  simp only [hypCoord]
  rw [hyp_eval]
  have e1 : y ^ 2 * ((6 * x ^ 2 * y ^ 2 - 2 * y ^ 4) / (x ^ 2 + y ^ 2) ^ 3 +
      (2 * x ^ 4 - 6 * x ^ 2 * y ^ 2) / (x ^ 2 + y ^ 2) ^ 3) =
        2 * (y ^ 2 / (x ^ 2 + y ^ 2)) * (1 - 2 * (y ^ 2 / (x ^ 2 + y ^ 2))) := by
    field_simp; ring
  have e2 : y ^ 2 * ((-2 * x * y ^ 2 / (x ^ 2 + y ^ 2) ^ 2) ^ 2 +
      (2 * x ^ 2 * y / (x ^ 2 + y ^ 2) ^ 2) ^ 2) =
        4 * (y ^ 2 / (x ^ 2 + y ^ 2)) ^ 2 * (1 - y ^ 2 / (x ^ 2 + y ^ 2)) := by
    field_simp; ring
  linear_combination ((derivative (derivative P)).eval (y ^ 2 / (x ^ 2 + y ^ 2))) * e2 +
    (derivative P).eval (y ^ 2 / (x ^ 2 + y ^ 2)) * e1


theorem lap_unique (u w Lu Lw : ℝ → ℝ → ℝ) (hu : HasHypLaplacian u Lu)
    (hw : HasHypLaplacian w Lw) (e : ∀ x y, 0 < y → u x y = w x y) :
    ∀ x y, 0 < y → Lu x y = Lw x y := by
  obtain ⟨ux, uy, uxx, uyy, hu⟩ := hu
  obtain ⟨wx, wy, wxx, wyy, hw⟩ := hw
  intro x y hy
  have ex : ∀ x', ux x' y = wx x' y := fun x' =>
    (hu x' y hy).1.unique ((hw x' y hy).1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => e s y hy))
  have exx : uxx x y = wxx x y := by
    have h1 := (hu x y hy).2.1
    have h2 := (hw x y hy).2.1
    have : (fun s => ux s y) = (fun s => wx s y) := funext ex
    rw [this] at h1
    exact h1.unique h2
  have ey : ∀ t, 0 < t → uy x t = wy x t := by
    intro t ht
    apply (hu x t ht).2.2.1.unique
    apply (hw x t ht).2.2.1.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact e x s hs
  have eyy : uyy x y = wyy x y := by
    apply (hu x y hy).2.2.2.1.unique
    apply (hw x y hy).2.2.2.1.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hy] with s hs
    exact ey s hs
  rw [(hu x y hy).2.2.2.2, (hw x y hy).2.2.2.2, exx, eyy]

theorem lap_sum (N : ℕ) (φ L : Fin N → ℝ → ℝ → ℝ) (a : Fin N → ℝ)
    (h : ∀ j, HasHypLaplacian (φ j) (L j)) :
    HasHypLaplacian (fun x y => ∑ j, a j * φ j x y) (fun x y => ∑ j, a j * L j x y) := by
  choose ux uy uxx uyy hh using h
  refine ⟨fun x y => ∑ j, a j * ux j x y, fun x y => ∑ j, a j * uy j x y,
    fun x y => ∑ j, a j * uxx j x y, fun x y => ∑ j, a j * uyy j x y,
    fun x y hy => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact HasDerivAt.fun_sum (fun j _ => (hh j x y hy).1.const_mul (a j))
  · exact HasDerivAt.fun_sum (fun j _ => (hh j x y hy).2.1.const_mul (a j))
  · exact HasDerivAt.fun_sum (fun j _ => (hh j x y hy).2.2.1.const_mul (a j))
  · exact HasDerivAt.fun_sum (fun j _ => (hh j x y hy).2.2.2.1.const_mul (a j))
  · calc ∑ j, a j * L j x y = ∑ j, y ^ 2 * (a j * uxx j x y + a j * uyy j x y) :=
          Finset.sum_congr rfl (fun j _ => by rw [(hh j x y hy).2.2.2.2]; ring)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]

theorem part5 (s : ℕ) (hs : 1 ≤ s) :
      ¬ ∃ (N : ℕ) (φ : Fin N → ℝ → ℝ → ℝ) (lam c : Fin N → ℝ),
        (∀ j : Fin N, HasHypLaplacian (φ j) (fun x y => lam j * φ j x y)) ∧
        (∀ x y : ℝ, 0 < y →
          hypEigen1 s x y * hypEigen2 s x y = ∑ j : Fin N, c j * φ j x y) := by
  rintro ⟨N, φ, lam, c, hφ, hsum⟩
  let G : ℕ → ℝ → ℝ → ℝ := fun k x y => ∑ j, (c j * lam j ^ k) * φ j x y
  have hG : ∀ k, HasHypLaplacian (G k) (G (k + 1)) := by
    intro k
    apply hl_congr _ _ _ (lap_sum N φ (fun j x y => lam j * φ j x y) (fun j => c j * lam j ^ k) hφ)
    intro x y _
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hP : ∀ k, HasHypLaplacian (fun x y => (hypPolyOp^[k] (X ^ s)).eval (hypCoord x y))
      (fun x y => (hypPolyOp^[k + 1] (X ^ s)).eval (hypCoord x y)) := by
    intro k
    rw [Function.iterate_succ_apply']
    exact polyLap _
  have all : ∀ k x y, 0 < y → G k x y = (hypPolyOp^[k] (X ^ s)).eval (hypCoord x y) := by
    intro k
    induction k with
    | zero =>
      intro x y hy
      simp only [G, pow_zero, mul_one, Function.iterate_zero, id, eval_pow, eval_X]
      rw [← hsum x y hy]
      simp only [hypEigen1, hypEigen2, hypCoord]
      rw [← mul_pow]
      congr 1
      have : x ^ 2 + y ^ 2 ≠ 0 := by positivity
      field_simp
    | succ k ih => exact lap_unique _ _ _ _ (hG k) (hP k) ih
  set Q : ℝ[X] := ∏ j, (X - C (lam j)) with hQdef
  have hQ : Q ≠ 0 := (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _).ne_zero
  have hne : evalPolyOnHypOp Q (X ^ s) ≠ 0 := by
    intro h0
    have := evalPoly_coeff s hs Q hQ
    rw [h0] at this; simp at this
  obtain ⟨x, y, hy, hx⟩ := exists_nonroot _ hne
  apply hx
  unfold evalPolyOnHypOp
  rw [Polynomial.sum_def, eval_finsetSum]
  simp only [eval_mul, eval_C]
  rw [Finset.sum_congr rfl (fun n _ => show Q.coeff n * (hypPolyOp^[n] (X ^ s)).eval
    (hypCoord x y) = Q.coeff n * G n x y by rw [all n x y hy])]
  simp only [G, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have hQj : Q.eval (lam j) = 0 := by
    rw [hQdef, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def] at hQj
  calc ∑ n ∈ Q.support, Q.coeff n * (c j * lam j ^ n * φ j x y)
      = c j * φ j x y * ∑ n ∈ Q.support, Q.coeff n * lam j ^ n := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun n _ => by ring)
    _ = 0 := by rw [hQj, mul_zero]

theorem torus6 (m n : ℤ) (x y : ℝ) :
      ∃ ux uy uxx uyy : ℝ → ℝ → ℝ,
        (∀ a b : ℝ,
          HasDerivAt (fun t => torusMode m n t b) (ux a b) a ∧
          HasDerivAt (fun t => ux t b) (uxx a b) a ∧
          HasDerivAt (fun t => torusMode m n a t) (uy a b) b ∧
          HasDerivAt (fun t => uy a t) (uyy a b) b) ∧
        -(uxx x y + uyy x y) =
          ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * torusMode m n x y := by
  refine ⟨fun a b => -(m : ℝ) * Real.sin ((m : ℝ) * a + (n : ℝ) * b),
    fun a b => -(n : ℝ) * Real.sin ((m : ℝ) * a + (n : ℝ) * b),
    fun a b => -(m : ℝ) ^ 2 * Real.cos ((m : ℝ) * a + (n : ℝ) * b),
    fun a b => -(n : ℝ) ^ 2 * Real.cos ((m : ℝ) * a + (n : ℝ) * b),
    fun a b => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (((hasDerivAt_id' a).const_mul (m : ℝ)).add_const ((n : ℝ) * b)).cos.congr_deriv
      (by ring)
  · exact ((((hasDerivAt_id' a).const_mul (m : ℝ)).add_const ((n : ℝ) * b)).sin.const_mul
      (-(m : ℝ))).congr_deriv (by ring)
  · exact (((hasDerivAt_id' b).const_mul (n : ℝ)).const_add ((m : ℝ) * a)).cos.congr_deriv
      (by ring)
  · exact ((((hasDerivAt_id' b).const_mul (n : ℝ)).const_add ((m : ℝ) * a)).sin.const_mul
      (-(n : ℝ))).congr_deriv (by ring)
  · simp only [torusMode]; ring

theorem torus7 (m₁ n₁ m₂ n₂ : ℤ) (x y : ℝ) :
      torusMode m₁ n₁ x y * torusMode m₂ n₂ x y =
        (1 / 2 : ℝ) * torusMode (m₁ + m₂) (n₁ + n₂) x y +
          (1 / 2 : ℝ) * torusMode (m₁ - m₂) (n₁ - n₂) x y := by
  have key : ∀ A B : ℝ, Real.cos A * Real.cos B =
      1 / 2 * Real.cos (A + B) + 1 / 2 * Real.cos (A - B) := by
    intro A B; rw [Real.cos_add, Real.cos_sub]; ring
  simp only [torusMode]
  push_cast
  rw [show ((m₁ : ℝ) + m₂) * x + ((n₁ : ℝ) + n₂) * y =
      ((m₁ : ℝ) * x + n₁ * y) + ((m₂ : ℝ) * x + n₂ * y) by ring,
    show ((m₁ : ℝ) - m₂) * x + ((n₁ : ℝ) - n₂) * y =
      ((m₁ : ℝ) * x + n₁ * y) - ((m₂ : ℝ) * x + n₂ * y) by ring]
  exact key _ _

theorem span_lemma (d : ℕ) (Pn : ℕ → ℝ[X]) (hP : ∀ l ≤ d, Pn l ≠ 0 ∧ (Pn l).natDegree = l) :
    ∀ N ≤ d, ∀ R : ℝ[X], R.natDegree ≤ N →
      ∃ c : ℕ → ℝ, R = ∑ l ∈ Finset.range (N + 1), C (c l) * Pn l := by
  intro N
  induction N with
  | zero =>
    intro _ R hR
    obtain ⟨h0, h1⟩ := hP 0 (Nat.zero_le _)
    have e0 := eq_C_of_natDegree_eq_zero h1
    have ea : (Pn 0).coeff 0 ≠ 0 := by
      intro h; rw [h, C_0] at e0; exact h0 e0
    refine ⟨fun _ => R.coeff 0 / (Pn 0).coeff 0, ?_⟩
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    rw [eq_C_of_natDegree_le_zero hR]
    conv_rhs => rw [e0]
    rw [← C_mul]; congr 1; simp only [coeff_C_zero]; field_simp
  | succ N ih =>
    intro hN R hR
    obtain ⟨h0, h1⟩ := hP (N + 1) hN
    set a := (Pn (N + 1)).leadingCoeff
    have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr h0
    set b := R.coeff (N + 1)
    have hR' : (R - C (b / a) * Pn (N + 1)).natDegree ≤ N := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      have hj' : N < j := by exact_mod_cast hj
      rw [coeff_sub, coeff_C_mul]
      rcases Nat.lt_or_ge (N + 1) j with h | h
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
        ring
      · have : j = N + 1 := by omega
        subst this
        have : (Pn (N + 1)).coeff (N + 1) = a := by
          simp only [a, leadingCoeff, h1]
        rw [this]; field_simp; ring
    obtain ⟨c, hc⟩ := ih (by omega) _ hR'
    refine ⟨fun l => if l = N + 1 then b / a else c l, ?_⟩
    rw [Finset.sum_range_succ]
    beta_reduce
    rw [if_pos rfl]
    rw [Finset.sum_congr rfl (fun l hl => by
      rw [if_neg (by simp at hl; omega)])]
    rw [← hc]; ring

theorem sphere8 (d : ℕ) (P : Fin (d + 1) → Polynomial ℝ) (l₁ l₂ : Fin (d + 1))
      (hP : ∀ l : Fin (d + 1), P l ≠ 0 ∧ (P l).natDegree = (l : ℕ))
      (hdeg : (l₁ : ℕ) + (l₂ : ℕ) ≤ d) :
      ∃ c : Fin ((l₁ : ℕ) + (l₂ : ℕ) + 1) → ℝ,
        P l₁ * P l₂ = ∑ l : Fin ((l₁ : ℕ) + (l₂ : ℕ) + 1),
          Polynomial.C (c l) * P ⟨(l : ℕ), by have hl := l.isLt; omega⟩ := by
  let Pn : ℕ → ℝ[X] := fun l => if h : l ≤ d then P ⟨l, by omega⟩ else 0
  have hPn : ∀ l ≤ d, Pn l ≠ 0 ∧ (Pn l).natDegree = l := by
    intro l hl
    simp only [Pn, dif_pos hl]
    exact hP _
  have hdm : (P l₁ * P l₂).natDegree ≤ (l₁ : ℕ) + l₂ := by
    calc (P l₁ * P l₂).natDegree ≤ (P l₁).natDegree + (P l₂).natDegree := natDegree_mul_le
      _ = _ := by rw [(hP l₁).2, (hP l₂).2]
  obtain ⟨c, hc⟩ := span_lemma d Pn hPn _ hdeg _ hdm
  refine ⟨fun l => c l, ?_⟩
  rw [hc, Finset.sum_range]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  have hl : (l : ℕ) ≤ d := by have := l.isLt; omega
  simp only [Pn, dif_pos hl]

theorem iter_eig {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) (N : ℕ) (φ : Fin N → V) (lam c : Fin N → ℝ)
    (hT : ∀ j : Fin N, T (φ j) = lam j • φ j) (n : ℕ) :
    T^[n] (∑ j : Fin N, c j • φ j) = ∑ j : Fin N, (c j * lam j ^ n) • φ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, hT, smul_smul]
    ring_nf

theorem generic9 {V : Type*} [AddCommGroup V] [Module ℝ V]
      (T : V →ₗ[ℝ] V) (N : ℕ) (φ : Fin N → V) (lam c : Fin N → ℝ)
      (hT : ∀ j : Fin N, T (φ j) = lam j • φ j) :
      ∃ Q : Polynomial ℝ, Q.Monic ∧ Q ≠ 0 ∧
        evalOpPoly Q T (∑ j : Fin N, c j • φ j) = 0 := by
  set Q : ℝ[X] := ∏ j, (X - C (lam j)) with hQdef
  have hm : Q.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  refine ⟨Q, hm, hm.ne_zero, ?_⟩
  unfold evalOpPoly
  rw [Polynomial.sum_def]
  simp only [iter_eig T N φ lam c hT, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have hQj : Q.eval (lam j) = 0 := by
    rw [hQdef, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def] at hQj
  rw [← Finset.sum_smul]
  have : ∑ n ∈ Q.support, Q.coeff n * (c j * lam j ^ n) = c j * ∑ n ∈ Q.support, Q.coeff n * lam j ^ n := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun n _ => by ring)
  rw [this, hQj, mul_zero, zero_smul]

end OMA.X178C

theorem OMA.solution : type_of% @OMA.S_mo_401421.main := by
  refine ⟨fun s => ⟨OMA.X178C.eigen1 s, OMA.X178C.eigen2 s⟩, OMA.X178C.polyLap,
    fun s hs n => OMA.X178C.iter_deg s hs n, ?_, OMA.X178C.part5, OMA.X178C.torus6,
    OMA.X178C.torus7, ?_, ?_⟩
  · intro s hs Q hQ
    apply OMA.X178C.exists_nonroot
    intro h0
    have := OMA.X178C.evalPoly_coeff s hs Q hQ
    rw [h0] at this; simp at this
  · intro d P l₁ l₂ hP _ hdeg
    exact OMA.X178C.sphere8 d P l₁ l₂ hP hdeg
  · intro V _ _ T N φ lam c hT
    exact OMA.X178C.generic9 T N φ lam c hT
