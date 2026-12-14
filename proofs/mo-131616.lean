import OMAStatements.S_mo_131616
import Mathlib

namespace OMA.W236

lemma exp_ge_sq {t : ℝ} (ht : 0 ≤ t) : 2 * t ^ 2 ≤ Real.exp (2 * t) := by
  have := Real.quadratic_le_exp_of_nonneg (x := 2 * t) (by linarith)
  nlinarith

lemma g_lower {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -(b ^ 2 / (4 * a)) ≤ a / 2 * Real.exp (2 * t) - b * t := by
  have hq : 0 ≤ b ^ 2 / (4 * a) := by positivity
  rcases le_or_gt 0 t with ht | ht
  · have h1 := exp_ge_sq ht
    have h2 : a * t ^ 2 ≤ a / 2 * Real.exp (2 * t) := by nlinarith
    have h3 : b ^ 2 / (4 * a) = (b / (2 * a)) ^ 2 * a := by field_simp; ring
    have h4 : 0 ≤ a * (t - b / (2 * a)) ^ 2 := by positivity
    have h5 : a * (t - b / (2 * a)) ^ 2 = a * t ^ 2 - b * t + b ^ 2 / (4 * a) := by
      field_simp; ring
    linarith
  · have : 0 < Real.exp (2 * t) := Real.exp_pos _
    have : 0 ≤ a / 2 * Real.exp (2 * t) := by positivity
    nlinarith

lemma g_large {a b t T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T)
    (ht : T / b + T / a + b / a + 1 ≤ |t|) : T ≤ a / 2 * Real.exp (2 * t) - b * t := by
  have e1 : 0 ≤ T / b := by positivity
  have e2 : 0 ≤ T / a := by positivity
  have e3 : 0 ≤ b / a := by positivity
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht
    have h1 := exp_ge_sq h0
    have h2 : a * t ^ 2 ≤ a / 2 * Real.exp (2 * t) := by nlinarith
    have h3 : a * (T / a + b / a + 1) = T + b + a := by field_simp
    have h4 : T + b + a ≤ a * t := by
      rw [← h3]; exact mul_le_mul_of_nonneg_left (by linarith) ha.le
    have ht1 : 1 ≤ t := by linarith
    nlinarith
  · rw [abs_of_neg h0] at ht
    have h3 : b * (T / b) = T := by field_simp
    have h4 : T ≤ b * (-t) := by
      rw [← h3]; exact mul_le_mul_of_nonneg_left (by linarith) hb.le
    have : 0 ≤ a / 2 * Real.exp (2 * t) := by positivity
    linarith

lemma hupd {n : ℕ} (y : Fin n → ℝ) (i j : Fin n) (s : ℝ) :
    HasDerivAt (fun s => Function.update y i s j) (if j = i then 1 else 0) s := by
  by_cases h : j = i
  · subst h; simpa using hasDerivAt_id' s
  · simpa [h] using hasDerivAt_const s (y j)

end OMA.W236

open Finset OMA.W236 in
theorem OMA.solution : type_of% @OMA.S_mo_131616.main := by
  intro n A b hA hS hb
  set E := OMA.S_mo_131616.energy A b with hE
  have cont : Continuous E := by
    rw [hE]; unfold OMA.S_mo_131616.energy; fun_prop
  have hlow : ∀ y : Fin n → ℝ,
      ∑ i, (A i i / 2 * Real.exp (2 * y i) - b i * y i) ≤ E y := by
    intro y
    rw [hE]; unfold OMA.S_mo_131616.energy
    rw [Finset.sum_sub_distrib]
    have : ∑ i, A i i / 2 * Real.exp (2 * y i) ≤ (∑ i, ∑ j, A i j * Real.exp (y i + y j)) / 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro i _
      have := Finset.single_le_sum (f := fun j => A i j * Real.exp (y i + y j))
        (fun j _ => (mul_pos (hA i j) (Real.exp_pos _)).le) (Finset.mem_univ i)
      rw [show y i + y i = 2 * y i by ring] at this
      linarith
    linarith
  set L : Fin n → ℝ := fun i => -(b i ^ 2 / (4 * A i i)) with hL
  have hLnp : ∀ i, L i ≤ 0 := fun i => by
    simp only [hL]; have : 0 ≤ b i ^ 2 / (4 * A i i) := by have := hA i i; positivity
    linarith
  set T : ℝ := max (E 0 - ∑ i, L i) 0 with hT
  have hT0 : 0 ≤ T := le_max_right _ _
  set rr : Fin n → ℝ := fun i => T / b i + T / A i i + b i / A i i + 1 with hrr
  have hrr0 : ∀ i, 0 ≤ rr i := fun i => by
    simp only [hrr]; have := hA i i; have := hb i; positivity
  set r : ℝ := ∑ i, rr i with hr
  have hr0 : 0 ≤ r := Finset.sum_nonneg (fun i _ => hrr0 i)
  have far : ∀ z : Fin n → ℝ, r < ‖z‖ → E 0 ≤ E z := by
    intro z hz
    obtain ⟨i, hi⟩ : ∃ i, r < |z i| := by
      by_contra hcon
      push Not at hcon
      have : ‖z‖ ≤ r := (pi_norm_le_iff_of_nonneg hr0).2 (fun i => by
        rw [Real.norm_eq_abs]; exact hcon i)
      linarith
    have hri : rr i ≤ r := Finset.single_le_sum (fun j _ => hrr0 j) (Finset.mem_univ i)
    have hg : T ≤ A i i / 2 * Real.exp (2 * z i) - b i * z i :=
      g_large (hA i i) (hb i) hT0 (by simp only [hrr] at hri; linarith)
    have hsum : ∑ j, (L j + if j = i then T else 0) ≤
        ∑ j, (A j j / 2 * Real.exp (2 * z j) - b j * z j) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j = i
      · subst hj; simp only [if_true]; have := hLnp j; linarith
      · simp only [hj, if_false, add_zero, hL]; exact g_lower (hA j j) (hb j)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i] at hsum
    simp only [Finset.mem_univ, if_true] at hsum
    have := hlow z
    have : E 0 - ∑ j, L j ≤ T := le_max_left _ _
    linarith
  obtain ⟨x, -, hxmin⟩ := (isCompact_closedBall (0 : Fin n → ℝ) r).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hr0⟩ cont.continuousOn
  have hmin : ∀ z, E x ≤ E z := by
    intro z
    have h0 : E x ≤ E 0 := hxmin (Metric.mem_closedBall_self hr0)
    by_cases hz : ‖z‖ ≤ r
    · exact hxmin (by rw [Metric.mem_closedBall, dist_zero_right]; exact hz)
    · exact h0.trans (far z (lt_of_not_ge hz))
  refine ⟨x, hmin, ?_⟩
  intro i
  -- derivative along coordinate i
  set u : ℝ → Fin n → ℝ := fun s => Function.update x i s with hu
  have hderiv : HasDerivAt (fun s => E (u s))
      ((∑ j, ∑ k, A j k * (Real.exp (u (x i) j + u (x i) k) *
          ((if j = i then 1 else 0) + (if k = i then 1 else 0)))) / 2 -
        ∑ j, b j * (if j = i then 1 else 0)) (x i) := by
    simp only [hE, hu]
    unfold OMA.S_mo_131616.energy
    apply HasDerivAt.sub
    · apply HasDerivAt.div_const
      apply HasDerivAt.fun_sum
      intro j _
      apply HasDerivAt.fun_sum
      intro k _
      apply HasDerivAt.const_mul
      exact ((hupd x i j (x i)).add (hupd x i k (x i))).exp
    · apply HasDerivAt.fun_sum
      intro j _
      exact (hupd x i j (x i)).const_mul (b j)
  have hloc : IsLocalMin (fun s => E (u s)) (x i) := by
    apply Filter.Eventually.of_forall
    intro s
    simp only [hu, Function.update_eq_self]
    exact hmin _
  have hz := hloc.hasDerivAt_eq_zero hderiv
  have hux : u (x i) = x := by simp [hu]
  rw [hux] at hz
  simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true] at hz
  have hsymm : ∑ j, A j i * Real.exp (x j + x i) = ∑ j, A i j * Real.exp (x i + x j) := by
    apply Finset.sum_congr rfl; intro j _; rw [hS j i, add_comm (x j)]
  have key : (∑ j, ∑ k, if j = i then A j k * Real.exp (x j + x k) else 0) =
      ∑ k, A i k * Real.exp (x i + x k) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [key, hsymm] at hz
  have : ∑ j, A i j * Real.exp (x i) * Real.exp (x j) = ∑ j, A i j * Real.exp (x i + x j) := by
    apply Finset.sum_congr rfl; intro j _; rw [Real.exp_add]; ring
  rw [this]
  linarith
