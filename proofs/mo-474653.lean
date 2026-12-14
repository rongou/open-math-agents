import OMAStatements.S_mo_474653

/-!
# Factorization of L^p(R^n) as L^1 * L^p

We prove that for every `n : ℕ`, `1 ≤ p < ∞`, and `f ∈ L^p(ℝ^n)`, there exist `g ∈ L^1(ℝ^n)`
and `h ∈ L^p(ℝ^n)` such that `f =ᵐ g ⋆ h`. The proof establishes Young's inequality for
`L^1 * L^p → L^p`, constructs an `L^1`-bounded approximate identity from normalized ball
indicators using `C_c(ℝ^n)` density, and applies the Cohen–Hewitt factorization theorem.
-/

open MeasureTheory
open scoped Convolution ENNReal NNReal

namespace Mo474653

section CohenHewitt

section NormProps

variable {A : Type*} [NormedAddCommGroup A]

private def uNorm (u : ℝ × A) : ℝ := |u.1| + ‖u.2‖

private lemma uNorm_nonneg (u : ℝ × A) : 0 ≤ uNorm u := by
  unfold uNorm; positivity

private lemma uNorm_smul [NormedSpace ℝ A] (c : ℝ) (u : ℝ × A) :
    uNorm (c • u) = |c| * uNorm u := by
  unfold uNorm
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, norm_smul, Real.norm_eq_abs]
  ring

private lemma prod_norm_le_uNorm (u : ℝ × A) : ‖u‖ ≤ uNorm u := by
  rw [Prod.norm_def, uNorm]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

private lemma uNorm_le_two_mul_norm (u : ℝ × A) : uNorm u ≤ 2 * ‖u‖ := by
  rw [Prod.norm_def, uNorm]
  have h1 : |u.1| ≤ max ‖u.1‖ ‖u.2‖ := by
    rw [← Real.norm_eq_abs]
    exact le_max_left _ _
  have h2 : ‖u.2‖ ≤ max ‖u.1‖ ‖u.2‖ := le_max_right _ _
  linarith

end NormProps

section AlgDefs

variable {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private def uOne : ℝ × A := (1, 0)

private def uMul (mul : A → A → A) (u v : ℝ × A) : ℝ × A :=
  (u.1 * v.1, u.1 • v.2 + v.1 • u.2 + mul u.2 v.2)

private def uAct (act : A → X → X) (u : ℝ × A) (x : X) : X :=
  u.1 • x + act u.2 x

private def uPow (mul : A → A → A) (z : ℝ × A) : ℕ → ℝ × A
  | 0 => uOne
  | k + 1 => uMul mul (uPow mul z k) z

private lemma uOne_uMul (mul : A → A → A) (hmul0_left : ∀ a : A, mul 0 a = 0)
    (u : ℝ × A) : uMul mul uOne u = u := by
  ext <;> simp [uMul, uOne, hmul0_left]

private lemma uMul_uOne (mul : A → A → A) (hmul0 : ∀ a : A, mul a 0 = 0)
    (u : ℝ × A) : uMul mul u uOne = u := by
  ext <;> simp [uMul, uOne, hmul0]

private lemma uMul_zero (mul : A → A → A) (hmul0 : ∀ a : A, mul a 0 = 0)
    (u : ℝ × A) : uMul mul u 0 = 0 := by
  ext <;> simp [uMul, hmul0]

private lemma zero_uMul (mul : A → A → A) (hmul0_left : ∀ a : A, mul 0 a = 0)
    (u : ℝ × A) : uMul mul 0 u = 0 := by
  ext <;> simp [uMul, hmul0_left]

omit [NormedSpace ℝ A] in
private lemma uAct_uOne {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (act : A → X → X) (hact0 : ∀ y : X, act 0 y = 0)
    (x : X) : uAct act uOne x = x := by
  simp [uAct, uOne, hact0]

private lemma uMul_assoc (mul : A → A → A)
    (hmul_assoc : ∀ a b c : A, mul (mul a b) c = mul a (mul b c))
    (hmul_add_left : ∀ a b c : A, mul (a + b) c = mul a c + mul b c)
    (hmul_add_right : ∀ a b c : A, mul a (b + c) = mul a b + mul a c)
    (hmul_smul_left : ∀ (c : ℝ) (a b : A), mul (c • a) b = c • mul a b)
    (hmul_smul_right : ∀ (c : ℝ) (a b : A), mul a (c • b) = c • mul a b)
    (u v w : ℝ × A) :
    uMul mul (uMul mul u v) w = uMul mul u (uMul mul v w) := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; rcases w with ⟨w1, w2⟩
  ext
  · simp [uMul]; ring
  · simp only [uMul, smul_add, smul_smul, hmul_add_left, hmul_add_right,
      hmul_smul_left, hmul_smul_right, hmul_assoc]
    rw [mul_comm w1 u1, mul_comm w1 v1]
    abel

private lemma uAct_uMul (mul : A → A → A) (act : A → X → X)
    (hact_assoc : ∀ a b : A, ∀ x : X, act (mul a b) x = act a (act b x))
    (hact_add_left : ∀ a b : A, ∀ x : X, act (a + b) x = act a x + act b x)
    (hact_add_right : ∀ a : A, ∀ x y : X, act a (x + y) = act a x + act a y)
    (hact_smul_left : ∀ (c : ℝ) (a : A) (x : X), act (c • a) x = c • act a x)
    (hact_smul_right : ∀ (c : ℝ) (a : A) (x : X), act a (c • x) = c • act a x)
    (u v : ℝ × A) (x : X) :
    uAct act (uMul mul u v) x = uAct act u (uAct act v x) := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  simp only [uAct, uMul, smul_add, smul_smul, hact_add_left, hact_add_right,
    hact_smul_left, hact_smul_right, hact_assoc]
  abel

private lemma uMul_add_left (mul : A → A → A)
    (hmul_add_left : ∀ a b c : A, mul (a + b) c = mul a c + mul b c)
    (u v w : ℝ × A) :
    uMul mul (u + v) w = uMul mul u w + uMul mul v w := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; rcases w with ⟨w1, w2⟩
  ext
  · simp [uMul]; ring
  · simp only [uMul, Prod.fst_add, Prod.snd_add, add_smul, smul_add, hmul_add_left]
    abel

private lemma uMul_add_right (mul : A → A → A)
    (hmul_add_right : ∀ a b c : A, mul a (b + c) = mul a b + mul a c)
    (u v w : ℝ × A) :
    uMul mul u (v + w) = uMul mul u v + uMul mul u w := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; rcases w with ⟨w1, w2⟩
  ext
  · simp [uMul]; ring
  · simp only [uMul, Prod.fst_add, Prod.snd_add, add_smul, smul_add, hmul_add_right]
    abel

private lemma uMul_smul_left (mul : A → A → A)
    (hmul_smul_left : ∀ (c : ℝ) (a b : A), mul (c • a) b = c • mul a b)
    (c : ℝ) (u v : ℝ × A) :
    uMul mul (c • u) v = c • uMul mul u v := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  ext
  · simp [uMul]; ring
  · simp only [uMul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, smul_smul,
      hmul_smul_left]
    rw [mul_comm v1 c]

private lemma uMul_smul_right (mul : A → A → A)
    (hmul_smul_right : ∀ (c : ℝ) (a b : A), mul a (c • b) = c • mul a b)
    (c : ℝ) (u v : ℝ × A) :
    uMul mul u (c • v) = c • uMul mul u v := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  ext
  · simp [uMul]; ring
  · simp only [uMul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, smul_smul,
      hmul_smul_right]
    rw [mul_comm u1 c]

private lemma uMul_sub_right (mul : A → A → A)
    (hmul_add_right : ∀ a b c : A, mul a (b + c) = mul a b + mul a c)
    (hmul_smul_right : ∀ (c : ℝ) (a b : A), mul a (c • b) = c • mul a b)
    (u v w : ℝ × A) :
    uMul mul u (v - w) = uMul mul u v - uMul mul u w := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ w,
    uMul_add_right mul hmul_add_right, uMul_smul_right mul hmul_smul_right, neg_one_smul]

private lemma uMul_sub_left (mul : A → A → A)
    (hmul_add_left : ∀ a b c : A, mul (a + b) c = mul a c + mul b c)
    (hmul_smul_left : ∀ (c : ℝ) (a b : A), mul (c • a) b = c • mul a b)
    (u v w : ℝ × A) :
    uMul mul (u - v) w = uMul mul u w - uMul mul v w := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ v,
    uMul_add_left mul hmul_add_left, uMul_smul_left mul hmul_smul_left, neg_one_smul]

omit [NormedSpace ℝ A] in
private lemma uAct_add_left (act : A → X → X)
    (hact_add_left : ∀ a b : A, ∀ x : X, act (a + b) x = act a x + act b x)
    (u v : ℝ × A) (x : X) :
    uAct act (u + v) x = uAct act u x + uAct act v x := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  simp only [uAct, Prod.fst_add, Prod.snd_add, add_smul, hact_add_left]
  abel

private lemma uAct_smul_left (act : A → X → X)
    (hact_smul_left : ∀ (c : ℝ) (a : A) (x : X), act (c • a) x = c • act a x)
    (c : ℝ) (u : ℝ × A) (x : X) :
    uAct act (c • u) x = c • uAct act u x := by
  rcases u with ⟨u1, u2⟩
  simp only [uAct, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, smul_smul, hact_smul_left]

private lemma uNorm_uMul_le (mul : A → A → A)
    (hmul_norm : ∀ a b : A, ‖mul a b‖ ≤ ‖a‖ * ‖b‖) (u v : ℝ × A) :
    uNorm (uMul mul u v) ≤ uNorm u * uNorm v := by
  unfold uNorm uMul
  calc |u.1 * v.1| + ‖u.1 • v.2 + v.1 • u.2 + mul u.2 v.2‖
      ≤ |u.1| * |v.1| + (‖u.1 • v.2 + v.1 • u.2‖ + ‖mul u.2 v.2‖) := by
        rw [abs_mul]; exact add_le_add le_rfl (norm_add_le _ _)
    _ ≤ |u.1| * |v.1| + ((‖u.1 • v.2‖ + ‖v.1 • u.2‖) + ‖u.2‖ * ‖v.2‖) := by
        exact add_le_add le_rfl (add_le_add (norm_add_le _ _) (hmul_norm u.2 v.2))
    _ = (|u.1| + ‖u.2‖) * (|v.1| + ‖v.2‖) := by
        simp only [norm_smul, Real.norm_eq_abs]; ring

omit [NormedSpace ℝ A] in
private lemma norm_uAct_le (act : A → X → X)
    (hact_norm : ∀ (a : A) (x : X), ‖act a x‖ ≤ ‖a‖ * ‖x‖)
    (u : ℝ × A) (x : X) :
    ‖uAct act u x‖ ≤ uNorm u * ‖x‖ := by
  unfold uAct uNorm
  calc ‖u.1 • x + act u.2 x‖
      ≤ ‖u.1 • x‖ + ‖act u.2 x‖ := norm_add_le _ _
    _ ≤ |u.1| * ‖x‖ + ‖u.2‖ * ‖x‖ := by
        refine add_le_add ?_ (hact_norm _ _)
        rw [norm_smul, Real.norm_eq_abs]
    _ = (|u.1| + ‖u.2‖) * ‖x‖ := by ring

private lemma continuous_uMul_left (mul : A → A → A)
    (hmul_add_left : ∀ a b c : A, mul (a + b) c = mul a c + mul b c)
    (hmul_smul_left : ∀ (c : ℝ) (a b : A), mul (c • a) b = c • mul a b)
    (hmul_norm : ∀ a b : A, ‖mul a b‖ ≤ ‖a‖ * ‖b‖) (v : ℝ × A) :
    Continuous (fun u : ℝ × A => uMul mul u v) := by
  refine continuous_iff_continuousAt.mpr fun u => Metric.continuousAt_iff.mpr fun ε hε => ?_
  have hMv : 0 ≤ uNorm v := uNorm_nonneg v
  refine ⟨ε / (2 * (uNorm v + 1)), by positivity, fun {w} hw => ?_⟩
  rw [dist_eq_norm, ← uMul_sub_left mul hmul_add_left hmul_smul_left]
  calc ‖uMul mul (w - u) v‖ ≤ uNorm (uMul mul (w - u) v) := prod_norm_le_uNorm _
    _ ≤ uNorm (w - u) * uNorm v := uNorm_uMul_le mul hmul_norm _ _
    _ ≤ (2 * ‖w - u‖) * uNorm v := by gcongr; exact uNorm_le_two_mul_norm _
    _ < (2 * (ε / (2 * (uNorm v + 1)))) * (uNorm v + 1) := by
        rw [dist_eq_norm] at hw
        nlinarith [norm_nonneg (w - u)]
    _ = ε := by field_simp

private lemma continuous_uMul_right (mul : A → A → A)
    (hmul_add_right : ∀ a b c : A, mul a (b + c) = mul a b + mul a c)
    (hmul_smul_right : ∀ (c : ℝ) (a b : A), mul a (c • b) = c • mul a b)
    (hmul_norm : ∀ a b : A, ‖mul a b‖ ≤ ‖a‖ * ‖b‖) (u : ℝ × A) :
    Continuous (fun v : ℝ × A => uMul mul u v) := by
  refine continuous_iff_continuousAt.mpr fun v => Metric.continuousAt_iff.mpr fun ε hε => ?_
  have hMu : 0 ≤ uNorm u := uNorm_nonneg u
  refine ⟨ε / (2 * (uNorm u + 1)), by positivity, fun {w} hw => ?_⟩
  rw [dist_eq_norm, ← uMul_sub_right mul hmul_add_right hmul_smul_right]
  calc ‖uMul mul u (w - v)‖ ≤ uNorm (uMul mul u (w - v)) := prod_norm_le_uNorm _
    _ ≤ uNorm u * uNorm (w - v) := uNorm_uMul_le mul hmul_norm _ _
    _ ≤ uNorm u * (2 * ‖w - v‖) := by gcongr; exact uNorm_le_two_mul_norm _
    _ < (uNorm u + 1) * (2 * (ε / (2 * (uNorm u + 1)))) := by
        rw [dist_eq_norm] at hw
        nlinarith [norm_nonneg (w - v)]
    _ = ε := by field_simp

private lemma uPow_comm (mul : A → A → A)
    (hmul_assoc : ∀ a b c : A, mul (mul a b) c = mul a (mul b c))
    (hmul_add_left : ∀ a b c : A, mul (a + b) c = mul a c + mul b c)
    (hmul_add_right : ∀ a b c : A, mul a (b + c) = mul a b + mul a c)
    (hmul_smul_left : ∀ (c : ℝ) (a b : A), mul (c • a) b = c • mul a b)
    (hmul_smul_right : ∀ (c : ℝ) (a b : A), mul a (c • b) = c • mul a b)
    (hmul0_left : ∀ a : A, mul 0 a = 0)
    (hmul0_right : ∀ a : A, mul a 0 = 0)
    (z : ℝ × A) : ∀ k : ℕ, uMul mul z (uPow mul z k) = uPow mul z (k + 1)
  | 0 => by simp [uPow, uOne_uMul mul hmul0_left, uMul_uOne mul hmul0_right]
  | k + 1 => by
    change uMul mul z (uMul mul (uPow mul z k) z) = uMul mul (uPow mul z (k + 1)) z
    rw [← uMul_assoc mul hmul_assoc hmul_add_left hmul_add_right hmul_smul_left hmul_smul_right,
      uPow_comm mul hmul_assoc hmul_add_left hmul_add_right hmul_smul_left hmul_smul_right
        hmul0_left hmul0_right z k]

private lemma uNorm_uPow_le (mul : A → A → A)
    (hmul_norm : ∀ a b : A, ‖mul a b‖ ≤ ‖a‖ * ‖b‖) (z : ℝ × A) :
    ∀ k : ℕ, uNorm (uPow mul z k) ≤ (uNorm z) ^ k
  | 0 => by simp [uPow, uNorm, uOne]
  | k + 1 => by
    rw [pow_succ]
    exact (uNorm_uMul_le mul hmul_norm _ _).trans
      (mul_le_mul_of_nonneg_right (uNorm_uPow_le mul hmul_norm z k) (uNorm_nonneg z))

end AlgDefs

private lemma inv_one_add
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (mul : A → A → A)
    (hmul_assoc : ∀ a b c : A, mul (mul a b) c = mul a (mul b c))
    (hmul_add_left : ∀ a b c : A, mul (a + b) c = mul a c + mul b c)
    (hmul_add_right : ∀ a b c : A, mul a (b + c) = mul a b + mul a c)
    (hmul_smul_left : ∀ (c : ℝ) (a b : A), mul (c • a) b = c • mul a b)
    (hmul_smul_right : ∀ (c : ℝ) (a b : A), mul a (c • b) = c • mul a b)
    (hmul_norm : ∀ a b : A, ‖mul a b‖ ≤ ‖a‖ * ‖b‖)
    (hmul0_left : ∀ a : A, mul 0 a = 0)
    (hmul0_right : ∀ a : A, mul a 0 = 0)
    (z : ℝ × A) (hz : uNorm z ≤ 1 / 2) :
    ∃ q : ℝ × A, uMul mul (uOne + z) q = uOne ∧ uMul mul q (uOne + z) = uOne ∧
      uNorm q ≤ 2 ∧ uNorm (q - uOne) ≤ 2 * uNorm z := by
  let f : ℕ → ℝ × A := fun k => (-1 : ℝ) ^ k • uPow mul z k
  have hf_uNorm : ∀ k : ℕ, uNorm (f k) ≤ (1 / 2 : ℝ) ^ k := fun k => by
    dsimp only [f]
    rw [uNorm_smul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact (uNorm_uPow_le mul hmul_norm z k).trans (pow_le_pow_left₀ (uNorm_nonneg z) hz k)
  have hf_norm : ∀ k : ℕ, ‖f k‖ ≤ (1 / 2 : ℝ) ^ k := fun k =>
    (prod_norm_le_uNorm _).trans (hf_uNorm k)
  have hs_geom : Summable (fun k => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable f := Summable.of_norm_bounded hs_geom hf_norm
  refine ⟨∑' k, f k, ?_, ?_, ?_, ?_⟩
  · -- Right inverse
    have hL : Filter.Tendsto
        (fun N => uMul mul (uOne + z) (∑ k ∈ Finset.range N, f k))
        Filter.atTop (nhds (uMul mul (uOne + z) (∑' k, f k))) :=
      (continuous_uMul_right mul hmul_add_right hmul_smul_right hmul_norm _).continuousAt.tendsto.comp
        hsum.hasSum.tendsto_sum_nat
    have hR_eq : ∀ N : ℕ, uMul mul (uOne + z) (∑ k ∈ Finset.range N, f k) = uOne - f N := by
      intro N
      induction N with
      | zero => simp [f, uPow, uMul_zero mul hmul0_right]
      | succ N ih =>
        rw [Finset.sum_range_succ, uMul_add_right mul hmul_add_right, ih]
        have hstep : uMul mul (uOne + z) (f N) = f N - f (N + 1) := by
          dsimp only [f]
          rw [uMul_smul_right mul hmul_smul_right, uMul_add_left mul hmul_add_left,
            uOne_uMul mul hmul0_left, uPow_comm mul hmul_assoc hmul_add_left hmul_add_right
              hmul_smul_left hmul_smul_right hmul0_left hmul0_right,
            pow_succ, mul_neg_one, neg_smul, smul_add, sub_eq_add_neg, neg_neg]
        rw [hstep]; abel
    have hR : Filter.Tendsto (fun N => uOne - f N) Filter.atTop (nhds uOne) := by
      simpa using tendsto_const_nhds.sub hsum.tendsto_atTop_zero
    simp_rw [hR_eq] at hL
    exact tendsto_nhds_unique hL hR
  · -- Left inverse
    have hL : Filter.Tendsto
        (fun N => uMul mul (∑ k ∈ Finset.range N, f k) (uOne + z))
        Filter.atTop (nhds (uMul mul (∑' k, f k) (uOne + z))) :=
      (continuous_uMul_left mul hmul_add_left hmul_smul_left hmul_norm _).continuousAt.tendsto.comp
        hsum.hasSum.tendsto_sum_nat
    have hR_eq : ∀ N : ℕ, uMul mul (∑ k ∈ Finset.range N, f k) (uOne + z) = uOne - f N := by
      intro N
      induction N with
      | zero => simp [f, uPow, zero_uMul mul hmul0_left]
      | succ N ih =>
        rw [Finset.sum_range_succ, uMul_add_left mul hmul_add_left, ih]
        have hstep : uMul mul (f N) (uOne + z) = f N - f (N + 1) := by
          dsimp only [f]
          rw [uMul_smul_left mul hmul_smul_left, uMul_add_right mul hmul_add_right,
            uMul_uOne mul hmul0_right]
          change (-1 : ℝ) ^ N • (uPow mul z N + uPow mul z (N + 1)) =
            (-1 : ℝ) ^ N • uPow mul z N - (-1 : ℝ) ^ (N + 1) • uPow mul z (N + 1)
          rw [pow_succ, mul_neg_one, neg_smul, smul_add, sub_eq_add_neg, neg_neg]
        rw [hstep]; abel
    have hR : Filter.Tendsto (fun N => uOne - f N) Filter.atTop (nhds uOne) := by
      simpa using tendsto_const_nhds.sub hsum.tendsto_atTop_zero
    simp_rw [hR_eq] at hL
    exact tendsto_nhds_unique hL hR
  · -- `uNorm (∑' k, f k) ≤ 2`
    have hsum_range : ∀ N : ℕ, uNorm (∑ k ∈ Finset.range N, f k) ≤ 2 := fun N => by
      have h1 : |(∑ k ∈ Finset.range N, f k).1| ≤ ∑ k ∈ Finset.range N, |(f k).1| := by
        rw [Prod.fst_sum]; exact Finset.abs_sum_le_sum_abs _ _
      have h2 : ‖(∑ k ∈ Finset.range N, f k).2‖ ≤ ∑ k ∈ Finset.range N, ‖(f k).2‖ := by
        rw [Prod.snd_sum]; exact norm_sum_le _ _
      calc uNorm (∑ k ∈ Finset.range N, f k)
          = |(∑ k ∈ Finset.range N, f k).1| + ‖(∑ k ∈ Finset.range N, f k).2‖ := rfl
        _ ≤ ∑ k ∈ Finset.range N, |(f k).1| + ∑ k ∈ Finset.range N, ‖(f k).2‖ := add_le_add h1 h2
        _ = ∑ k ∈ Finset.range N, uNorm (f k) := by rw [← Finset.sum_add_distrib]; rfl
        _ ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := Finset.sum_le_sum fun k _ => hf_uNorm k
        _ ≤ 2 := by
            have h := hs_geom.sum_le_tsum (Finset.range N) (fun k _ => by positivity)
            rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num),
              show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h
    have hcont : Continuous (fun u : ℝ × A => uNorm u) :=
      (continuous_abs.comp continuous_fst).add (continuous_norm.comp continuous_snd)
    exact le_of_tendsto (hcont.continuousAt.tendsto.comp hsum.hasSum.tendsto_sum_nat)
      (Filter.Eventually.of_forall hsum_range)
  · -- `uNorm (∑' k, f k - uOne) ≤ 2 * uNorm z`
    have hsplit : ∑' k, f k = f 0 + ∑' k, f (k + 1) := hsum.tsum_eq_zero_add
    have hf0_eq : f 0 = uOne := by simp [f, uPow]
    rw [hsplit, hf0_eq, add_sub_cancel_left]
    have hsum_shift : Summable (fun k => f (k + 1)) := (summable_nat_add_iff 1).mpr hsum
    have h_shift_bound : ∀ k : ℕ, uNorm (f (k + 1)) ≤ (1 / 2 : ℝ) ^ k * uNorm z := fun k => by
      dsimp only [f]
      rw [uNorm_smul, abs_pow, abs_neg, abs_one, one_pow, one_mul, uPow]
      exact (uNorm_uMul_le mul hmul_norm _ _).trans
        (mul_le_mul_of_nonneg_right
          ((uNorm_uPow_le mul hmul_norm z k).trans (pow_le_pow_left₀ (uNorm_nonneg z) hz k))
          (uNorm_nonneg z))
    have hsum_range : ∀ N : ℕ, uNorm (∑ k ∈ Finset.range N, f (k + 1)) ≤ 2 * uNorm z := fun N => by
      have h1 : |(∑ k ∈ Finset.range N, f (k + 1)).1| ≤ ∑ k ∈ Finset.range N, |(f (k + 1)).1| := by
        rw [Prod.fst_sum]; exact Finset.abs_sum_le_sum_abs _ _
      have h2 : ‖(∑ k ∈ Finset.range N, f (k + 1)).2‖ ≤ ∑ k ∈ Finset.range N, ‖(f (k + 1)).2‖ := by
        rw [Prod.snd_sum]; exact norm_sum_le _ _
      calc uNorm (∑ k ∈ Finset.range N, f (k + 1))
          = |(∑ k ∈ Finset.range N, f (k + 1)).1| + ‖(∑ k ∈ Finset.range N, f (k + 1)).2‖ := rfl
        _ ≤ ∑ k ∈ Finset.range N, |(f (k + 1)).1| + ∑ k ∈ Finset.range N, ‖(f (k + 1)).2‖ :=
            add_le_add h1 h2
        _ = ∑ k ∈ Finset.range N, uNorm (f (k + 1)) := by rw [← Finset.sum_add_distrib]; rfl
        _ ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * uNorm z :=
            Finset.sum_le_sum fun k _ => h_shift_bound k
        _ = (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k) * uNorm z := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 * uNorm z := by
            gcongr
            · exact uNorm_nonneg z
            · have h := hs_geom.sum_le_tsum (Finset.range N) (fun k _ => by positivity)
              rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num),
                show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h
    have hcont : Continuous (fun u : ℝ × A => uNorm u) :=
      (continuous_abs.comp continuous_fst).add (continuous_norm.comp continuous_snd)
    exact le_of_tendsto (hcont.continuousAt.tendsto.comp hsum_shift.hasSum.tendsto_sum_nat)
      (Filter.Eventually.of_forall hsum_range)

private lemma ch_step
    {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (mul : A → A → A)
    (hmul_assoc : ∀ a b c : A, mul (mul a b) c = mul a (mul b c))
    (hmul_add_left : ∀ a b c : A, mul (a + b) c = mul a c + mul b c)
    (hmul_add_right : ∀ a b c : A, mul a (b + c) = mul a b + mul a c)
    (hmul_smul_left : ∀ (c : ℝ) (a b : A), mul (c • a) b = c • mul a b)
    (hmul_smul_right : ∀ (c : ℝ) (a b : A), mul a (c • b) = c • mul a b)
    (hmul_norm : ∀ a b : A, ‖mul a b‖ ≤ ‖a‖ * ‖b‖)
    (act : A → X → X)
    (hact_assoc : ∀ a b : A, ∀ x : X, act (mul a b) x = act a (act b x))
    (hact_add_left : ∀ a b : A, ∀ x : X, act (a + b) x = act a x + act b x)
    (hact_add_right : ∀ a : A, ∀ x y : X, act a (x + y) = act a x + act a y)
    (hact_smul_left : ∀ (c : ℝ) (a : A) (x : X), act (c • a) x = c • act a x)
    (hact_smul_right : ∀ (c : ℝ) (a : A) (x : X), act a (c • x) = c • act a x)
    (hact_norm : ∀ (a : A) (x : X), ‖act a x‖ ≤ ‖a‖ * ‖x‖)
    (hbai : ∀ (a : A) (x : X) (ε : ℝ), 0 < ε →
      ∃ e : A, ‖e‖ ≤ 1 ∧ ‖mul a e - a‖ < ε ∧ ‖act e x - x‖ < ε)
    (hmul0_left : ∀ a : A, mul 0 a = 0)
    (hmul0_right : ∀ a : A, mul a 0 = 0)
    (hact0 : ∀ x : X, act 0 x = 0)
    (f : X) (k : ℕ) (a : A) (xInv : ℝ × A) (y : X)
    (hx1 : uMul mul ((2 / 3 : ℝ) ^ k, a) xInv = uOne)
    (hx2 : uMul mul xInv ((2 / 3 : ℝ) ^ k, a) = uOne)
    (hy : y = uAct act xInv f) :
    ∃ (a' : A) (xInv' : ℝ × A) (y' : X),
      uMul mul ((2 / 3 : ℝ) ^ (k + 1), a') xInv' = uOne ∧
      uMul mul xInv' ((2 / 3 : ℝ) ^ (k + 1), a') = uOne ∧
      y' = uAct act xInv' f ∧
      ‖a' - a‖ ≤ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ k ∧
      ‖y' - y‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  have hxnn : 0 ≤ uNorm xInv := uNorm_nonneg xInv
  have hynn : 0 ≤ ‖y‖ := norm_nonneg y
  let δ : ℝ := min (1 / (2 * (uNorm xInv + 1)))
    (min ((1 / 2 : ℝ) ^ (k + 2) / (6 * (uNorm xInv + 1) * (‖y‖ + 1))) ((1 / 2 : ℝ) ^ (k + 2)))
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨e, he_norm, he_mul, he_act⟩ := hbai a y δ hδ
  have he_mul1 : ‖mul a e - a‖ < 1 / (2 * (uNorm xInv + 1)) :=
    he_mul.trans_le (min_le_left _ _)
  have he_mul2 : ‖mul a e - a‖ < (1 / 2 : ℝ) ^ (k + 2) / (6 * (uNorm xInv + 1) * (‖y‖ + 1)) :=
    he_mul.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have he_act2 : ‖act e y - y‖ < (1 / 2 : ℝ) ^ (k + 2) :=
    he_act.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let z : ℝ × A := ((0 : ℝ), (1 / 2 : ℝ) • e)
  have hz : uNorm z ≤ 1 / 2 := by
    simp only [z, uNorm, abs_zero, zero_add, norm_smul, Real.norm_eq_abs]
    norm_num; linarith
  obtain ⟨v, hv1, hv2, hv_norm, _⟩ :=
    inv_one_add mul hmul_assoc hmul_add_left hmul_add_right hmul_smul_left hmul_smul_right
      hmul_norm hmul0_left hmul0_right z hz
  let u : ℝ × A := ((2 / 3 : ℝ), (1 / 3 : ℝ) • e)
  let uInv : ℝ × A := (3 / 2 : ℝ) • v
  have hu_eq : u = (2 / 3 : ℝ) • (uOne + z) := by
    ext <;> simp [u, uOne, z, smul_smul]; norm_num
  have hu1 : uMul mul u uInv = uOne := by
    rw [hu_eq, uMul_smul_left mul hmul_smul_left, uMul_smul_right mul hmul_smul_right,
      hv1, smul_smul]; norm_num
  have hu2 : uMul mul uInv u = uOne := by
    rw [hu_eq, uMul_smul_left mul hmul_smul_left, uMul_smul_right mul hmul_smul_right,
      hv2, smul_smul]; norm_num
  have huInv_norm : uNorm uInv ≤ 3 := by
    dsimp only [uInv]
    rw [uNorm_smul]
    norm_num
    linarith
  let a' : A := a + ((1 / 3 : ℝ) * (2 / 3 : ℝ) ^ k) • e
  let x : ℝ × A := ((2 / 3 : ℝ) ^ k, a)
  let x' : ℝ × A := ((2 / 3 : ℝ) ^ (k + 1), a')
  let Δ : ℝ × A := ((0 : ℝ), (1 / 3 : ℝ) • (a - mul a e))
  have hx'_eq : x' = uMul mul x u + Δ := by
    ext
    · simp [x', x, u, uMul, Δ, pow_succ]
    · simp only [x', x, u, uMul, Δ, Prod.snd_add, a', smul_smul, hmul_smul_right, smul_sub]
      have h1 : (2 / 3 : ℝ) • a + (1 / 3 : ℝ) • a = a := by
        rw [← add_smul]; norm_num
      calc a + ((1 / 3 : ℝ) * (2 / 3 : ℝ) ^ k) • e
          = ((2 / 3 : ℝ) ^ k * (1 / 3 : ℝ)) • e + ((2 / 3 : ℝ) • a + (1 / 3 : ℝ) • a) +
              ((1 / 3 : ℝ) • mul a e - (1 / 3 : ℝ) • mul a e) := by
                rw [mul_comm (1 / 3 : ℝ) ((2 / 3 : ℝ) ^ k), h1, sub_self, add_zero, add_comm a]
        _ = ((2 / 3 : ℝ) ^ k * (1 / 3 : ℝ)) • e + (2 / 3 : ℝ) • a + (1 / 3 : ℝ) • mul a e +
              ((1 / 3 : ℝ) • a - (1 / 3 : ℝ) • mul a e) := by abel
  let w : ℝ × A := uMul mul uInv (uMul mul xInv Δ)
  have hw_eq : x' = uMul mul (uMul mul x u) (uOne + w) := by
    rw [uMul_add_right mul hmul_add_right, uMul_uOne mul hmul0_right, hx'_eq]
    congr 1
    dsimp only [w]
    rw [uMul_assoc mul hmul_assoc hmul_add_left hmul_add_right hmul_smul_left hmul_smul_right,
      ← uMul_assoc mul hmul_assoc hmul_add_left hmul_add_right hmul_smul_left hmul_smul_right u uInv,
      hu1, uOne_uMul mul hmul0_left,
      ← uMul_assoc mul hmul_assoc hmul_add_left hmul_add_right hmul_smul_left hmul_smul_right x xInv,
      hx1, uOne_uMul mul hmul0_left]
  have hΔ_norm : uNorm Δ = (1 / 3 : ℝ) * ‖mul a e - a‖ := by
    simp only [Δ, uNorm, abs_zero, zero_add, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num), norm_sub_rev]
  have hw_norm_le : uNorm w ≤ uNorm xInv * ‖mul a e - a‖ := by
    calc uNorm w
        ≤ uNorm uInv * uNorm (uMul mul xInv Δ) := uNorm_uMul_le mul hmul_norm _ _
      _ ≤ uNorm uInv * (uNorm xInv * uNorm Δ) :=
          mul_le_mul_of_nonneg_left (uNorm_uMul_le mul hmul_norm _ _) (uNorm_nonneg _)
      _ ≤ 3 * (uNorm xInv * ((1 / 3 : ℝ) * ‖mul a e - a‖)) := by
          rw [hΔ_norm]
          gcongr
      _ = uNorm xInv * ‖mul a e - a‖ := by ring
  have hw_half : uNorm w ≤ 1 / 2 := by
    calc uNorm w ≤ uNorm xInv * ‖mul a e - a‖ := hw_norm_le
      _ ≤ (uNorm xInv + 1) * (1 / (2 * (uNorm xInv + 1))) := by
          gcongr; linarith
      _ = 1 / 2 := by field_simp
  obtain ⟨q, hq1, hq2, _, hq_sub⟩ :=
    inv_one_add mul hmul_assoc hmul_add_left hmul_add_right hmul_smul_left hmul_smul_right
      hmul_norm hmul0_left hmul0_right w hw_half
  let xInv' : ℝ × A := uMul mul q (uMul mul uInv xInv)
  let y' : X := uAct act xInv' f
  have hx'1 : uMul mul x' xInv' = uOne := by
    rw [hw_eq]
    calc uMul mul (uMul mul (uMul mul x u) (uOne + w)) (uMul mul q (uMul mul uInv xInv))
        = uMul mul (uMul mul x u) (uMul mul (uMul mul (uOne + w) q) (uMul mul uInv xInv)) := by
            simp only [uMul_assoc mul hmul_assoc hmul_add_left hmul_add_right
              hmul_smul_left hmul_smul_right]
      _ = uMul mul x (uMul mul (uMul mul u uInv) xInv) := by
            rw [hq1, uOne_uMul mul hmul0_left]
            simp only [uMul_assoc mul hmul_assoc hmul_add_left hmul_add_right
              hmul_smul_left hmul_smul_right]
      _ = uOne := by rw [hu1, uOne_uMul mul hmul0_left, hx1]
  have hx'2 : uMul mul xInv' x' = uOne := by
    rw [hw_eq]
    calc uMul mul (uMul mul q (uMul mul uInv xInv)) (uMul mul (uMul mul x u) (uOne + w))
        = uMul mul q (uMul mul (uMul mul uInv (uMul mul (uMul mul xInv x) u)) (uOne + w)) := by
            simp only [uMul_assoc mul hmul_assoc hmul_add_left hmul_add_right
              hmul_smul_left hmul_smul_right]
      _ = uOne := by rw [hx2, uOne_uMul mul hmul0_left, hu2, uOne_uMul mul hmul0_left, hq2]
  have ha'_dist : ‖a' - a‖ ≤ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ k := by
    simp only [a', add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) he_norm
  have huInv_sub : uInv - uOne = (1 / 3 : ℝ) • uMul mul uInv ((1 : ℝ), -e) := by
    have h1u : uOne - u = (1 / 3 : ℝ) • ((1 : ℝ), -e) := by
      ext
      · simp [uOne, u]; norm_num
      · simp [uOne, u]
    calc uInv - uOne = uMul mul uInv uOne - uMul mul uInv u := by
          rw [uMul_uOne mul hmul0_right, hu2]
      _ = uMul mul uInv (uOne - u) :=
          (uMul_sub_right mul hmul_add_right hmul_smul_right _ _ _).symm
      _ = (1 / 3 : ℝ) • uMul mul uInv ((1 : ℝ), -e) := by
          rw [h1u, uMul_smul_right mul hmul_smul_right]
  have hy'_sub : y' - y = uAct act (uMul mul (q - uOne) uInv) y + uAct act (uInv - uOne) y := by
    have hy'_eq : y' = uAct act (uMul mul q uInv) y := by
      dsimp only [y', xInv']
      rw [← uMul_assoc mul hmul_assoc hmul_add_left hmul_add_right
        hmul_smul_left hmul_smul_right,
        uAct_uMul mul act hact_assoc hact_add_left hact_add_right hact_smul_left hact_smul_right,
        ← hy]
    rw [hy'_eq, ← uAct_add_left act hact_add_left]
    have hq_decomp : uMul mul q uInv = uMul mul (q - uOne) uInv + (uInv - uOne) + uOne := by
      rw [uMul_sub_left mul hmul_add_left hmul_smul_left, uOne_uMul mul hmul0_left]
      abel
    rw [hq_decomp, uAct_add_left act hact_add_left, uAct_add_left act hact_add_left,
      uAct_uOne act hact0 y]
    abel
  have hy'_dist : ‖y' - y‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    rw [hy'_sub]
    have hterm1 : ‖uAct act (uMul mul (q - uOne) uInv) y‖ ≤ (1 / 2 : ℝ) ^ (k + 2) := by
      have h1 := norm_uAct_le act hact_norm (uMul mul (q - uOne) uInv) y
      have h2 := uNorm_uMul_le mul hmul_norm (q - uOne) uInv
      have h3 : uNorm (q - uOne) * uNorm uInv ≤ 6 * uNorm xInv * ‖mul a e - a‖ := by
        calc uNorm (q - uOne) * uNorm uInv
            ≤ (2 * uNorm w) * 3 :=
              mul_le_mul hq_sub huInv_norm (uNorm_nonneg _) (mul_nonneg (by norm_num) (uNorm_nonneg _))
          _ = 6 * uNorm w := by ring
          _ ≤ 6 * (uNorm xInv * ‖mul a e - a‖) := mul_le_mul_of_nonneg_left hw_norm_le (by norm_num)
          _ = 6 * uNorm xInv * ‖mul a e - a‖ := by ring
      calc ‖uAct act (uMul mul (q - uOne) uInv) y‖
          ≤ uNorm (uMul mul (q - uOne) uInv) * ‖y‖ := h1
        _ ≤ (uNorm (q - uOne) * uNorm uInv) * ‖y‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ ≤ (6 * uNorm xInv * ‖mul a e - a‖) * ‖y‖ :=
            mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        _ ≤ (6 * (uNorm xInv + 1) * (‖y‖ + 1)) * ‖mul a e - a‖ := by
            have henn := norm_nonneg (mul a e - a)
            nlinarith
        _ ≤ (6 * (uNorm xInv + 1) * (‖y‖ + 1)) *
              ((1 / 2 : ℝ) ^ (k + 2) / (6 * (uNorm xInv + 1) * (‖y‖ + 1))) := by
            gcongr
        _ = (1 / 2 : ℝ) ^ (k + 2) := by field_simp
    have hterm2 : ‖uAct act (uInv - uOne) y‖ ≤ (1 / 2 : ℝ) ^ (k + 2) := by
      rw [huInv_sub, uAct_smul_left act hact_smul_left,
        uAct_uMul mul act hact_assoc hact_add_left hact_add_right hact_smul_left hact_smul_right,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have hact_diff : ‖uAct act ((1 : ℝ), -e) y‖ = ‖act e y - y‖ := by
        simp only [uAct, one_smul]
        have hneg : act (-e) y = -act e y := by
          have := hact_smul_left (-1) e y
          simpa using this
        rw [hneg, ← sub_eq_add_neg, norm_sub_rev]
      calc (1 / 3 : ℝ) * ‖uAct act uInv (uAct act ((1 : ℝ), -e) y)‖
          ≤ (1 / 3 : ℝ) * (uNorm uInv * ‖uAct act ((1 : ℝ), -e) y‖) := by
              gcongr; exact norm_uAct_le act hact_norm _ _
        _ = (1 / 3 : ℝ) * (uNorm uInv * ‖act e y - y‖) := by rw [hact_diff]
        _ ≤ (1 / 3 : ℝ) * (3 * ‖act e y - y‖) := by gcongr
        _ = ‖act e y - y‖ := by ring
        _ ≤ (1 / 2 : ℝ) ^ (k + 2) := he_act2.le
    calc ‖uAct act (uMul mul (q - uOne) uInv) y + uAct act (uInv - uOne) y‖
        ≤ ‖uAct act (uMul mul (q - uOne) uInv) y‖ + ‖uAct act (uInv - uOne) y‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 2) := add_le_add hterm1 hterm2
      _ = (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  exact ⟨a', xInv', y', hx'1, hx'2, rfl, ha'_dist, hy'_dist⟩

private theorem cohen_hewitt_factorization
    {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (mul : A → A → A)
    (hmul_assoc : ∀ a b c : A, mul (mul a b) c = mul a (mul b c))
    (hmul_add_left : ∀ a b c : A, mul (a + b) c = mul a c + mul b c)
    (hmul_add_right : ∀ a b c : A, mul a (b + c) = mul a b + mul a c)
    (hmul_smul_left : ∀ (c : ℝ) (a b : A), mul (c • a) b = c • mul a b)
    (hmul_smul_right : ∀ (c : ℝ) (a b : A), mul a (c • b) = c • mul a b)
    (hmul_norm : ∀ a b : A, ‖mul a b‖ ≤ ‖a‖ * ‖b‖)
    (act : A → X → X)
    (hact_assoc : ∀ a b : A, ∀ x : X, act (mul a b) x = act a (act b x))
    (hact_add_left : ∀ a b : A, ∀ x : X, act (a + b) x = act a x + act b x)
    (hact_add_right : ∀ a : A, ∀ x y : X, act a (x + y) = act a x + act a y)
    (hact_smul_left : ∀ (c : ℝ) (a : A) (x : X), act (c • a) x = c • act a x)
    (hact_smul_right : ∀ (c : ℝ) (a : A) (x : X), act a (c • x) = c • act a x)
    (hact_norm : ∀ (a : A) (x : X), ‖act a x‖ ≤ ‖a‖ * ‖x‖)
    (hbai : ∀ (a : A) (x : X) (ε : ℝ), 0 < ε →
      ∃ e : A, ‖e‖ ≤ 1 ∧ ‖mul a e - a‖ < ε ∧ ‖act e x - x‖ < ε) :
    ∀ f : X, ∃ (g : A) (h : X), act g h = f := by
  have hmul0_left : ∀ a : A, mul 0 a = 0 := fun a => by
    have h := hmul_smul_left 0 0 a
    simpa using h
  have hmul0_right : ∀ a : A, mul a 0 = 0 := fun a => by
    have h := hmul_smul_right 0 a 0
    simpa using h
  have hact0 : ∀ x : X, act 0 x = 0 := fun x => by
    have h := hact_smul_left 0 0 x
    simpa using h
  intro f
  let State (k : ℕ) := { p : A × (ℝ × A) × X //
    uMul mul ((2 / 3 : ℝ) ^ k, p.1) p.2.1 = uOne ∧
    uMul mul p.2.1 ((2 / 3 : ℝ) ^ k, p.1) = uOne ∧
    p.2.2 = uAct act p.2.1 f }
  let stepFn : ∀ k : ℕ, State k → State (k + 1) := fun k s =>
    let h := ch_step mul hmul_assoc hmul_add_left hmul_add_right hmul_smul_left hmul_smul_right
      hmul_norm act hact_assoc hact_add_left hact_add_right hact_smul_left hact_smul_right
      hact_norm hbai hmul0_left hmul0_right hact0 f k s.1.1 s.1.2.1 s.1.2.2
      s.2.1 s.2.2.1 s.2.2.2
    ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h),
      Classical.choose (Classical.choose_spec (Classical.choose_spec h))),
      let hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
      ⟨hs.1, hs.2.1, hs.2.2.1⟩⟩
  let seq : ∀ k : ℕ, State k := fun k => Nat.recOn k
    ⟨(0, uOne, f), ⟨by rw [pow_zero]; exact uMul_uOne mul hmul0_right uOne,
      by rw [pow_zero]; exact uOne_uMul mul hmul0_left uOne,
      (uAct_uOne act hact0 f).symm⟩⟩
    stepFn
  let a : ℕ → A := fun k => (seq k).1.1
  let y : ℕ → X := fun k => (seq k).1.2.2
  have ha_step : ∀ k : ℕ, ‖a (k + 1) - a k‖ ≤ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ k := fun k =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (ch_step mul hmul_assoc hmul_add_left hmul_add_right hmul_smul_left hmul_smul_right
        hmul_norm act hact_assoc hact_add_left hact_add_right hact_smul_left hact_smul_right
        hact_norm hbai hmul0_left hmul0_right hact0 f k (seq k).1.1 (seq k).1.2.1 (seq k).1.2.2
        (seq k).2.1 (seq k).2.2.1 (seq k).2.2.2)))).2.2.2.1
  have hy_step : ∀ k : ℕ, ‖y (k + 1) - y k‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (ch_step mul hmul_assoc hmul_add_left hmul_add_right hmul_smul_left hmul_smul_right
        hmul_norm act hact_assoc hact_add_left hact_add_right hact_smul_left hact_smul_right
        hact_norm hbai hmul0_left hmul0_right hact0 f k (seq k).1.1 (seq k).1.2.1 (seq k).1.2.2
        (seq k).2.1 (seq k).2.2.1 (seq k).2.2.2)))).2.2.2.2
  have ha_cauchy : CauchySeq a :=
    cauchySeq_of_le_geometric (2 / 3) (1 / 3) (by norm_num) fun k => by
      have := ha_step k
      rwa [dist_eq_norm, norm_sub_rev]
  have hy_cauchy : CauchySeq y :=
    cauchySeq_of_le_geometric (1 / 2) (1 / 2) (by norm_num) fun k => by
      have := hy_step k
      rw [pow_succ'] at this
      rwa [dist_eq_norm, norm_sub_rev]
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete ha_cauchy
  obtain ⟨h, hh⟩ := cauchySeq_tendsto_of_complete hy_cauchy
  refine ⟨g, h, ?_⟩
  have h_eq : ∀ k : ℕ, ((2 / 3 : ℝ) ^ k) • y k + act (a k) (y k) = f := fun k => by
    change uAct act ((2 / 3 : ℝ) ^ k, (seq k).1.1) (seq k).1.2.2 = f
    rw [(seq k).2.2.2, ← uAct_uMul mul act hact_assoc hact_add_left hact_add_right
      hact_smul_left hact_smul_right, (seq k).2.1, uAct_uOne act hact0]
  have h1_lim : Filter.Tendsto (fun k : ℕ => ((2 / 3 : ℝ) ^ k) • y k) Filter.atTop (nhds (0 : X)) := by
    have hp : Filter.Tendsto (fun k : ℕ => (2 / 3 : ℝ) ^ k) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using hp.smul hh
  have h2_lim : Filter.Tendsto (fun k : ℕ => act (a k) (y k)) Filter.atTop (nhds (act g h)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    have hM_a : ∃ Ca > 0, ∀ k, ‖a k‖ ≤ Ca := by
      have hbdd : Bornology.IsBounded (Set.range a) := ha_cauchy.totallyBounded_range.isBounded
      obtain ⟨C, hC⟩ := hbdd.exists_norm_le
      refine ⟨max C 1, by positivity, fun k => (hC (a k) ⟨k, rfl⟩).trans (le_max_left _ _)⟩
    obtain ⟨Ca, hCa, ha_le⟩ := hM_a
    have hδ1 : 0 < ε / (2 * (‖h‖ + 1)) := by positivity
    have hδ2 : 0 < ε / (2 * Ca) := by positivity
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hg _ hδ1
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hh _ hδ2
    refine ⟨max N1 N2, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have hdecomp : act (a k) (y k) - act g h =
        act (a k) (y k - h) + act (a k - g) h := by
      have h1 : act (a k) (y k - h) = act (a k) (y k) - act (a k) h := by
        rw [sub_eq_add_neg, hact_add_right, ← neg_one_smul ℝ h, hact_smul_right,
          neg_one_smul, ← sub_eq_add_neg]
      have h2 : act (a k - g) h = act (a k) h - act g h := by
        rw [sub_eq_add_neg, hact_add_left, ← neg_one_smul ℝ g, hact_smul_left,
          neg_one_smul, ← sub_eq_add_neg]
      rw [h1, h2]; abel
    rw [hdecomp]
    have hk1 := hN1 k (le_trans (le_max_left _ _) hk)
    have hk2 := hN2 k (le_trans (le_max_right _ _) hk)
    rw [dist_eq_norm] at hk1 hk2
    calc ‖act (a k) (y k - h) + act (a k - g) h‖
        ≤ ‖act (a k) (y k - h)‖ + ‖act (a k - g) h‖ := norm_add_le _ _
      _ ≤ ‖a k‖ * ‖y k - h‖ + ‖a k - g‖ * ‖h‖ :=
          add_le_add (hact_norm _ _) (hact_norm _ _)
      _ < Ca * (ε / (2 * Ca)) + (ε / (2 * (‖h‖ + 1))) * (‖h‖ + 1) := by
          have h1 : ‖a k‖ * ‖y k - h‖ < Ca * (ε / (2 * Ca)) :=
            mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (ha_le k) hk2 (norm_nonneg _) hCa
          have h2 : ‖a k - g‖ * ‖h‖ < (ε / (2 * (‖h‖ + 1))) * (‖h‖ + 1) := by
            nlinarith [norm_nonneg (a k - g), norm_nonneg h]
          exact add_lt_add h1 h2
      _ = ε := by
          have hhpos : 0 < ‖h‖ + 1 := by positivity
          field_simp
          ring
  have hsum_lim : Filter.Tendsto (fun k : ℕ => ((2 / 3 : ℝ) ^ k) • y k + act (a k) (y k))
      Filter.atTop (nhds (0 + act g h)) := h1_lim.add h2_lim
  have hconst : Filter.Tendsto (fun _ : ℕ => f) Filter.atTop (nhds (act g h)) := by
    rw [zero_add] at hsum_lim
    exact hsum_lim.congr h_eq
  exact tendsto_nhds_unique hconst tendsto_const_nhds

end CohenHewitt

section YoungConvolution

private lemma aestronglyMeasurable_conv_integrand {n : ℕ}
    {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : AEStronglyMeasurable g volume) (hh : AEStronglyMeasurable h volume) :
    AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      g z.2 * h (z.1 - z.2)) (volume.prod volume) := by
  have h1 : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => g z.2)
      (volume.prod volume) := hg.comp_snd
  have h2 : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => h (z.1 - z.2))
      (volume.prod volume) := by
    refine hh.comp_quasiMeasurePreserving ?_
    have hmp := (measurePreserving_sub_prod
      (volume : Measure (EuclideanSpace ℝ (Fin n))) volume).quasiMeasurePreserving
    exact Measure.quasiMeasurePreserving_fst.comp hmp
  exact h1.mul h2

private lemma young_lintegral_le {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : AEStronglyMeasurable g volume) (hh : AEStronglyMeasurable h volume) :
    (∫⁻ x, (∫⁻ t, ‖g t‖ₑ * ‖h (x - t)‖ₑ) ^ p.toReal) ^ (1 / p.toReal) ≤
      eLpNorm g 1 volume * eLpNorm h p volume := by
  have hF_meas : AEMeasurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        ‖g z.2‖ₑ * ‖h (z.1 - z.2)‖ₑ) (volume.prod volume) := by
    simpa [enorm_mul] using (aestronglyMeasurable_conv_integrand hg hh).aemeasurable.enorm
  have hF_uncurry : AEMeasurable
      (Function.uncurry fun x t : EuclideanSpace ℝ (Fin n) => ‖g t‖ₑ * ‖h (x - t)‖ₑ)
      (volume.prod volume) := hF_meas
  have h_sub_right : ∀ t : EuclideanSpace ℝ (Fin n),
      AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) => ‖h (x - t)‖ₑ) volume := fun t =>
    hh.aemeasurable.enorm.comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume t).quasiMeasurePreserving
  have h_sub_left : ∀ x : EuclideanSpace ℝ (Fin n),
      AEMeasurable (fun t : EuclideanSpace ℝ (Fin n) => ‖h (x - t)‖ₑ) volume := fun x =>
    hh.aemeasurable.enorm.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left_of_right_invariant volume x)
  by_cases hp_eq : p = 1
  · subst hp_eq
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, one_div_one, eLpNorm_one_eq_lintegral_enorm]
    rw [lintegral_lintegral_swap hF_uncurry]
    have h_inner : ∀ t : EuclideanSpace ℝ (Fin n),
        (∫⁻ x : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ * ‖h (x - t)‖ₑ) =
          ‖g t‖ₑ * ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖h x‖ₑ := fun t => by
      rw [lintegral_const_mul'' _ (h_sub_right t), lintegral_sub_right_eq_self (fun x => ‖h x‖ₑ) t]
    simp_rw [h_inner]
    rw [lintegral_mul_const'' _ hg.aemeasurable.enorm]
  · have hp_lt : (1 : ℝ≥0∞) < p := lt_of_le_of_ne hp1 (Ne.symm hp_eq)
    have hpr1 : (1 : ℝ) < p.toReal := by
      have := (ENNReal.toReal_lt_toReal (by simp) hptop).mpr hp_lt
      simpa using this
    let pr : ℝ := p.toReal
    let qr : ℝ := pr.conjExponent
    have hpq : pr.HolderConjugate qr := Real.HolderConjugate.conjExponent hpr1
    have hpr_pos : 0 < pr := by linarith
    have hqr_pos : 0 < qr := hpq.symm.pos
    have h_pointwise : ∀ x : EuclideanSpace ℝ (Fin n),
        (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ * ‖h (x - t)‖ₑ) ^ pr ≤
          (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ * ‖h (x - t)‖ₑ ^ pr) *
            (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ) ^ (pr / qr) := by
      intro x
      let f₁ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun t => ‖g t‖ₑ ^ (1 / pr) * ‖h (x - t)‖ₑ
      let f₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun t => ‖g t‖ₑ ^ (1 / qr)
      have hf₁ : AEMeasurable f₁ volume :=
        (hg.aemeasurable.enorm.pow_const _).mul (h_sub_left x)
      have hf₂ : AEMeasurable f₂ volume := hg.aemeasurable.enorm.pow_const _
      have hprod : ∀ t : EuclideanSpace ℝ (Fin n),
          (f₁ * f₂) t = ‖g t‖ₑ * ‖h (x - t)‖ₑ := fun t => by
        dsimp only [Pi.mul_apply, f₁, f₂]
        rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
        simp only [one_div]
        rw [hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
      have hf₁_pow : ∀ t : EuclideanSpace ℝ (Fin n),
          f₁ t ^ pr = ‖g t‖ₑ * ‖h (x - t)‖ₑ ^ pr := fun t => by
        dsimp only [f₁]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hpr_pos.ne', ENNReal.rpow_one]
      have hf₂_pow : ∀ t : EuclideanSpace ℝ (Fin n), f₂ t ^ qr = ‖g t‖ₑ := fun t => by
        dsimp only [f₂]
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hqr_pos.ne', ENNReal.rpow_one]
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf₁ hf₂
      simp_rw [hprod, hf₁_pow, hf₂_pow] at hholder
      calc (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ * ‖h (x - t)‖ₑ) ^ pr
          ≤ ((∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ * ‖h (x - t)‖ₑ ^ pr) ^ (1 / pr) *
              (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ) ^ (1 / qr)) ^ pr :=
            ENNReal.rpow_le_rpow hholder hpr_pos.le
        _ = (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ * ‖h (x - t)‖ₑ ^ pr) *
              (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ) ^ (pr / qr) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hpr_pos.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul,
              one_div_mul_eq_div]
    have hF_pow_meas : AEMeasurable
        (Function.uncurry fun x t : EuclideanSpace ℝ (Fin n) => ‖g t‖ₑ * ‖h (x - t)‖ₑ ^ pr)
        (volume.prod volume) := by
      exact (hg.aemeasurable.enorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        ((hh.aemeasurable.enorm.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst.comp
            (measurePreserving_sub_prod volume volume).quasiMeasurePreserving)).pow_const _)
    have h_outer_meas : AEMeasurable
        (fun x : EuclideanSpace ℝ (Fin n) => ∫⁻ t : EuclideanSpace ℝ (Fin n),
          ‖g t‖ₑ * ‖h (x - t)‖ₑ ^ pr) volume :=
      hF_pow_meas.lintegral_prod_right'
    have h_int_x : ∫⁻ x : EuclideanSpace ℝ (Fin n),
        (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ * ‖h (x - t)‖ₑ) ^ pr ≤
        (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ) ^ pr *
          (∫⁻ x : EuclideanSpace ℝ (Fin n), ‖h x‖ₑ ^ pr) := by
      calc ∫⁻ x : EuclideanSpace ℝ (Fin n),
            (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ * ‖h (x - t)‖ₑ) ^ pr
          ≤ ∫⁻ x : EuclideanSpace ℝ (Fin n),
              (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ * ‖h (x - t)‖ₑ ^ pr) *
                (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ) ^ (pr / qr) :=
            lintegral_mono h_pointwise
        _ = (∫⁻ x : EuclideanSpace ℝ (Fin n),
              ∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ * ‖h (x - t)‖ₑ ^ pr) *
                (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ) ^ (pr / qr) :=
            lintegral_mul_const'' _ h_outer_meas
        _ = (∫⁻ t : EuclideanSpace ℝ (Fin n),
              ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ * ‖h (x - t)‖ₑ ^ pr) *
                (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ) ^ (pr / qr) := by
            rw [lintegral_lintegral_swap hF_pow_meas]
        _ = ((∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ) *
              (∫⁻ x : EuclideanSpace ℝ (Fin n), ‖h x‖ₑ ^ pr)) *
                (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ) ^ (pr / qr) := by
            congr 1
            have h_in : ∀ t : EuclideanSpace ℝ (Fin n),
                (∫⁻ x : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ * ‖h (x - t)‖ₑ ^ pr) =
                  ‖g t‖ₑ * ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖h x‖ₑ ^ pr := fun t => by
              rw [lintegral_const_mul'' _ ((h_sub_right t).pow_const _),
                lintegral_sub_right_eq_self (fun x => ‖h x‖ₑ ^ pr) t]
            simp_rw [h_in]
            rw [lintegral_mul_const'' _ hg.aemeasurable.enorm]
        _ = ((∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ) ^ (1 : ℝ) *
              (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ) ^ (pr / qr)) *
              (∫⁻ x : EuclideanSpace ℝ (Fin n), ‖h x‖ₑ ^ pr) := by
            rw [ENNReal.rpow_one]; ring
        _ = (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ) ^ pr *
              (∫⁻ x : EuclideanSpace ℝ (Fin n), ‖h x‖ₑ ^ pr) := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity)]
            have hexp : (1 : ℝ) + pr / qr = pr := by
              have hinv := hpq.inv_add_inv_eq_one
              field_simp [hpr_pos.ne', hqr_pos.ne'] at hinv ⊢
              linarith
            rw [hexp]
    have hp_ne_zero : p ≠ 0 := (lt_trans zero_lt_one hp_lt).ne'
    rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hptop]
    calc (∫⁻ x : EuclideanSpace ℝ (Fin n),
            (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ * ‖h (x - t)‖ₑ) ^ pr) ^ (1 / pr)
        ≤ ((∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ) ^ pr *
            (∫⁻ x : EuclideanSpace ℝ (Fin n), ‖h x‖ₑ ^ pr)) ^ (1 / pr) :=
          ENNReal.rpow_le_rpow h_int_x (by positivity)
      _ = (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ) *
            (∫⁻ x : EuclideanSpace ℝ (Fin n), ‖h x‖ₑ ^ pr) ^ (1 / pr) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hpr_pos.ne', ENNReal.rpow_one]

private lemma young_ae_convolutionExistsAt {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    {g h : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g 1 volume) (hh : MemLp h p volume) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n),
      ConvolutionExistsAt g h x (ContinuousLinearMap.mul ℝ ℝ) volume := by
  let I : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun x => ∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ * ‖h (x - t)‖ₑ
  have hF_meas : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => g z.2 * h (z.1 - z.2))
      (volume.prod volume) := aestronglyMeasurable_conv_integrand hg.1 hh.1
  have hI_meas : AEMeasurable I volume := by
    have hF' : AEMeasurable
        (Function.uncurry fun x t : EuclideanSpace ℝ (Fin n) => ‖g t‖ₑ * ‖h (x - t)‖ₑ)
        (volume.prod volume) := by
      change AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        ‖g z.2‖ₑ * ‖h (z.1 - z.2)‖ₑ) (volume.prod volume)
      simpa [enorm_mul] using hF_meas.aemeasurable.enorm
    exact hF'.lintegral_prod_right'
  have hpr_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp1).ne' hptop
  have hbound : ∫⁻ x : EuclideanSpace ℝ (Fin n), I x ^ p.toReal < ∞ := by
    have h1 := young_lintegral_le hp1 hptop hg.1 hh.1
    have hfin : eLpNorm g 1 volume * eLpNorm h p volume < ∞ := ENNReal.mul_lt_top hg.2 hh.2
    have hpow := ENNReal.rpow_le_rpow h1 hpr_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr_pos.ne', ENNReal.rpow_one] at hpow
    exact lt_of_le_of_lt hpow (ENNReal.rpow_lt_top_of_nonneg hpr_pos.le hfin.ne)
  have hI_pow_lt : ∀ᵐ x : EuclideanSpace ℝ (Fin n), I x ^ p.toReal < ∞ :=
    ae_lt_top' (hI_meas.pow_const _) hbound.ne
  have hI_lt : ∀ᵐ x : EuclideanSpace ℝ (Fin n), I x < ∞ := by
    filter_upwards [hI_pow_lt] with x (hx : I x ^ p.toReal < ∞)
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hpr_pos] at hx
    exact hx.false
  have hprod_meas := hF_meas.prodMk_left
  filter_upwards [hI_lt, hprod_meas] with x
    (hx_fin : I x < ∞) (hx_meas : AEStronglyMeasurable (fun y => g y * h (x - y)) volume)
  refine ⟨?_, ?_⟩
  · simpa [ContinuousLinearMap.mul_apply'] using hx_meas
  · rw [hasFiniteIntegral_iff_enorm]
    simpa [ContinuousLinearMap.mul_apply', enorm_mul] using hx_fin

private lemma young_memLp_and_eLpNorm_le {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    {g h : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g 1 volume) (hh : MemLp h p volume) :
    MemLp (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h) p volume ∧
      eLpNorm (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h) p volume ≤
        eLpNorm g 1 volume * eLpNorm h p volume := by
  have hF_meas : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => g z.2 * h (z.1 - z.2))
      (volume.prod volume) := aestronglyMeasurable_conv_integrand hg.1 hh.1
  have h_conv_meas : AEStronglyMeasurable (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h) volume := by
    have h_int : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin n) =>
          ∫ y : EuclideanSpace ℝ (Fin n), g y * h (x - y)) volume :=
      hF_meas.integral_prod_right'
    convert h_int using 1
    ext x
    simp [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
  have hp_ne_zero : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hptop
  have heLp_le : eLpNorm (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h) p volume ≤
      eLpNorm g 1 volume * eLpNorm h p volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hptop]
    have h_mono : ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ‖(g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h) x‖ₑ ^ p.toReal ≤
        ∫⁻ x : EuclideanSpace ℝ (Fin n),
          (∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ * ‖h (x - t)‖ₑ) ^ p.toReal := by
      refine lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hpr_pos.le
      calc ‖(g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h) x‖ₑ
          = ‖∫ t : EuclideanSpace ℝ (Fin n), g t * h (x - t)‖ₑ := by
              simp [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
        _ ≤ ∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t * h (x - t)‖ₑ :=
            enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ t : EuclideanSpace ℝ (Fin n), ‖g t‖ₑ * ‖h (x - t)‖ₑ := by simp_rw [enorm_mul]
    exact (ENNReal.rpow_le_rpow h_mono (by positivity)).trans (young_lintegral_le hp1 hptop hg.1 hh.1)
  exact ⟨⟨h_conv_meas, lt_of_le_of_lt heLp_le (ENNReal.mul_lt_top hg.2 hh.2)⟩, heLp_le⟩

private lemma conv_congr_ae {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    {g₁ g₂ h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁ : MemLp g₁ 1 volume) (hg₂ : MemLp g₂ 1 volume)
    (hh₁ : MemLp h₁ p volume) (hh₂ : MemLp h₂ p volume)
    (hg_eq : g₁ =ᵐ[volume] g₂) (hh_eq : h₁ =ᵐ[volume] h₂) :
    (g₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h₁) =ᵐ[volume]
      (g₂ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h₂) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have h1 := young_ae_convolutionExistsAt hp1 hptop hg₁ hh₁
  have h2 := young_ae_convolutionExistsAt hp1 hptop hg₂ hh₂
  have h12 := young_ae_convolutionExistsAt hp1 hptop hg₂ hh₁
  have hdiff1 : ((g₁ - g₂) ⋆[L, volume] h₁) =ᵐ[volume] 0 := by
    have hmem := (young_memLp_and_eLpNorm_le hp1 hptop (hg₁.sub hg₂) hh₁)
    have h0 : eLpNorm (g₁ - g₂) 1 volume = 0 := by
      have hsub0 : g₁ - g₂ =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
        filter_upwards [hg_eq] with x hx
        simp [hx]
      rw [eLpNorm_congr_ae hsub0, eLpNorm_zero]
    have hzero : eLpNorm ((g₁ - g₂) ⋆[L, volume] h₁) p volume = 0 := by
      have := hmem.2
      rw [h0, zero_mul, nonpos_iff_eq_zero] at this
      exact this
    exact (eLpNorm_eq_zero_iff hmem.1.1 (lt_of_lt_of_le zero_lt_one hp1).ne').mp hzero
  have hdiff2 : (g₂ ⋆[L, volume] (h₁ - h₂)) =ᵐ[volume] 0 := by
    have hmem := (young_memLp_and_eLpNorm_le hp1 hptop hg₂ (hh₁.sub hh₂))
    have h0 : eLpNorm (h₁ - h₂) p volume = 0 := by
      have hsub0 : h₁ - h₂ =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
        filter_upwards [hh_eq] with x hx
        simp [hx]
      rw [eLpNorm_congr_ae hsub0, eLpNorm_zero]
    have hzero : eLpNorm (g₂ ⋆[L, volume] (h₁ - h₂)) p volume = 0 := by
      have := hmem.2
      rw [h0, mul_zero, nonpos_iff_eq_zero] at this
      exact this
    exact (eLpNorm_eq_zero_iff hmem.1.1 (lt_of_lt_of_le zero_lt_one hp1).ne').mp hzero
  have hd1 := young_ae_convolutionExistsAt hp1 hptop (hg₁.sub hg₂) hh₁
  have hd2 := young_ae_convolutionExistsAt hp1 hptop hg₂ (hh₁.sub hh₂)
  filter_upwards [h1, h2, h12, hd1, hd2, hdiff1, hdiff2] with x hx1 hx2 hx12 hxd1 hxd2 hz1 hz2
  have hs1 : ((g₁ - g₂) ⋆[L, volume] h₁) x = (g₁ ⋆[L, volume] h₁) x - (g₂ ⋆[L, volume] h₁) x := by
    simp only [L, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply', Pi.sub_apply]
    simp_rw [sub_mul]
    exact integral_sub hx1 hx12
  have hs2 : (g₂ ⋆[L, volume] (h₁ - h₂)) x = (g₂ ⋆[L, volume] h₁) x - (g₂ ⋆[L, volume] h₂) x := by
    simp only [L, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply', Pi.sub_apply]
    simp_rw [mul_sub]
    exact integral_sub hx12 hx2
  simp only [Pi.zero_apply] at hz1 hz2
  linarith

private lemma conv_assoc_ae {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    {g₁ g₂ h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁ : MemLp g₁ 1 volume) (hg₂ : MemLp g₂ 1 volume) (hh : MemLp h p volume) :
    ((g₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g₂) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h)
      =ᵐ[volume]
      (g₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (g₂ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h)) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have h12 : ∀ᵐ y, ConvolutionExistsAt g₁ g₂ y L volume :=
    young_ae_convolutionExistsAt le_rfl (by simp) hg₁ hg₂
  have h2h : ∀ᵐ x, ConvolutionExistsAt (fun t => ‖g₂ t‖) (fun t => ‖h t‖) x L volume :=
    young_ae_convolutionExistsAt hp1 hptop hg₂.norm hh.norm
  have hmem_2h : MemLp ((fun t => ‖g₂ t‖) ⋆[L, volume] (fun t => ‖h t‖)) p volume :=
    (young_memLp_and_eLpNorm_le hp1 hptop hg₂.norm hh.norm).1
  have h12h : ∀ᵐ x₀, ConvolutionExistsAt (fun t => ‖g₁ t‖)
      ((fun t => ‖g₂ t‖) ⋆[L, volume] (fun t => ‖h t‖)) x₀ L volume :=
    young_ae_convolutionExistsAt hp1 hptop hg₁.norm hmem_2h
  filter_upwards [h12h] with x₀ hx₀
  exact MeasureTheory.convolution_assoc L L L L (fun a b c => mul_assoc a b c)
    hg₁.1 hg₂.1 hh.1 h12 h2h hx₀

private noncomputable def convLp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    (a : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (x : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (young_memLp_and_eLpNorm_le (Fact.out : 1 ≤ p) hptop (Lp.memLp a) (Lp.memLp x)).1.toLp _

private lemma convLp_coeFn_ae {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    (a : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (x : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (convLp hptop a x : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      ((a : EuclideanSpace ℝ (Fin n) → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (x : EuclideanSpace ℝ (Fin n) → ℝ)) :=
  MemLp.coeFn_toLp _

private lemma norm_convLp_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    (a : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (x : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖convLp hptop a x‖ ≤ ‖a‖ * ‖x‖ := by
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def]
  have h1 : eLpNorm (convLp hptop a x : EuclideanSpace ℝ (Fin n) → ℝ) p volume ≤
      eLpNorm (a : EuclideanSpace ℝ (Fin n) → ℝ) 1 volume *
        eLpNorm (x : EuclideanSpace ℝ (Fin n) → ℝ) p volume := by
    rw [eLpNorm_congr_ae (convLp_coeFn_ae hptop a x)]
    exact (young_memLp_and_eLpNorm_le (Fact.out : 1 ≤ p) hptop (Lp.memLp a) (Lp.memLp x)).2
  have ha_ne : eLpNorm (a : EuclideanSpace ℝ (Fin n) → ℝ) 1 volume ≠ ∞ := Lp.eLpNorm_ne_top a
  have hx_ne : eLpNorm (x : EuclideanSpace ℝ (Fin n) → ℝ) p volume ≠ ∞ := Lp.eLpNorm_ne_top x
  calc (eLpNorm (convLp hptop a x : EuclideanSpace ℝ (Fin n) → ℝ) p volume).toReal
      ≤ (eLpNorm (a : EuclideanSpace ℝ (Fin n) → ℝ) 1 volume *
          eLpNorm (x : EuclideanSpace ℝ (Fin n) → ℝ) p volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ha_ne hx_ne) h1
    _ = (eLpNorm (a : EuclideanSpace ℝ (Fin n) → ℝ) 1 volume).toReal *
          (eLpNorm (x : EuclideanSpace ℝ (Fin n) → ℝ) p volume).toReal := ENNReal.toReal_mul

private lemma convLp_add_left {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    (a b : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (x : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    convLp hptop (a + b) x = convLp hptop a x + convLp hptop b x := by
  ext1
  have hadd := Lp.coeFn_add a b
  have hc_add := Lp.coeFn_add (convLp hptop a x) (convLp hptop b x)
  have h_congr := conv_congr_ae (Fact.out : 1 ≤ p) hptop
    (Lp.memLp (a + b)) ((Lp.memLp a).add (Lp.memLp b)) (Lp.memLp x) (Lp.memLp x)
    hadd Filter.EventuallyEq.rfl
  have ha1 := young_ae_convolutionExistsAt (Fact.out : 1 ≤ p) hptop (Lp.memLp a) (Lp.memLp x)
  have hb1 := young_ae_convolutionExistsAt (Fact.out : 1 ≤ p) hptop (Lp.memLp b) (Lp.memLp x)
  filter_upwards [convLp_coeFn_ae hptop (a + b) x, h_congr, hc_add,
    convLp_coeFn_ae hptop a x, convLp_coeFn_ae hptop b x, ha1, hb1] with
    t ht1 ht2 ht3 hta htb hxa hxb
  rw [ht1, ht2, ht3, Pi.add_apply, hta, htb]
  change (((a : EuclideanSpace ℝ (Fin n) → ℝ) + (b : EuclideanSpace ℝ (Fin n) → ℝ))
    ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (x : EuclideanSpace ℝ (Fin n) → ℝ)) t =
    ((a : EuclideanSpace ℝ (Fin n) → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      (x : EuclideanSpace ℝ (Fin n) → ℝ)) t +
    ((b : EuclideanSpace ℝ (Fin n) → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      (x : EuclideanSpace ℝ (Fin n) → ℝ)) t
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply', Pi.add_apply]
  simp_rw [add_mul]
  exact integral_add hxa hxb

private lemma convLp_add_right {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    (a : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (x y : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    convLp hptop a (x + y) = convLp hptop a x + convLp hptop a y := by
  ext1
  have hadd := Lp.coeFn_add x y
  have hc_add := Lp.coeFn_add (convLp hptop a x) (convLp hptop a y)
  have h_congr := conv_congr_ae (Fact.out : 1 ≤ p) hptop
    (Lp.memLp a) (Lp.memLp a) (Lp.memLp (x + y)) ((Lp.memLp x).add (Lp.memLp y))
    Filter.EventuallyEq.rfl hadd
  have hx1 := young_ae_convolutionExistsAt (Fact.out : 1 ≤ p) hptop (Lp.memLp a) (Lp.memLp x)
  have hy1 := young_ae_convolutionExistsAt (Fact.out : 1 ≤ p) hptop (Lp.memLp a) (Lp.memLp y)
  filter_upwards [convLp_coeFn_ae hptop a (x + y), h_congr, hc_add,
    convLp_coeFn_ae hptop a x, convLp_coeFn_ae hptop a y, hx1, hy1] with
    t ht1 ht2 ht3 htx hty hax hay
  rw [ht1, ht2, ht3, Pi.add_apply, htx, hty]
  change ((a : EuclideanSpace ℝ (Fin n) → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
    ((x : EuclideanSpace ℝ (Fin n) → ℝ) + (y : EuclideanSpace ℝ (Fin n) → ℝ))) t =
    ((a : EuclideanSpace ℝ (Fin n) → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      (x : EuclideanSpace ℝ (Fin n) → ℝ)) t +
    ((a : EuclideanSpace ℝ (Fin n) → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      (y : EuclideanSpace ℝ (Fin n) → ℝ)) t
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply', Pi.add_apply]
  simp_rw [mul_add]
  exact integral_add hax hay

private lemma convLp_smul_left {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    (c : ℝ) (a : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (x : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    convLp hptop (c • a) x = c • convLp hptop a x := by
  ext1
  have hsm := Lp.coeFn_smul c a
  have hc_sm := Lp.coeFn_smul c (convLp hptop a x)
  have h_congr := conv_congr_ae (Fact.out : 1 ≤ p) hptop
    (Lp.memLp (c • a)) ((Lp.memLp a).const_smul c) (Lp.memLp x) (Lp.memLp x)
    hsm Filter.EventuallyEq.rfl
  filter_upwards [convLp_coeFn_ae hptop (c • a) x, h_congr, hc_sm,
    convLp_coeFn_ae hptop a x] with t ht1 ht2 ht3 hta
  rw [ht1, ht2, ht3, Pi.smul_apply, hta]
  change ((c • (a : EuclideanSpace ℝ (Fin n) → ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
    (x : EuclideanSpace ℝ (Fin n) → ℝ)) t =
    c • ((a : EuclideanSpace ℝ (Fin n) → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      (x : EuclideanSpace ℝ (Fin n) → ℝ)) t
  rw [MeasureTheory.smul_convolution]
  rfl

private lemma convLp_smul_right {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    (c : ℝ) (a : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (x : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    convLp hptop a (c • x) = c • convLp hptop a x := by
  ext1
  have hsm := Lp.coeFn_smul c x
  have hc_sm := Lp.coeFn_smul c (convLp hptop a x)
  have h_congr := conv_congr_ae (Fact.out : 1 ≤ p) hptop
    (Lp.memLp a) (Lp.memLp a) (Lp.memLp (c • x)) ((Lp.memLp x).const_smul c)
    Filter.EventuallyEq.rfl hsm
  filter_upwards [convLp_coeFn_ae hptop a (c • x), h_congr, hc_sm,
    convLp_coeFn_ae hptop a x] with t ht1 ht2 ht3 hta
  rw [ht1, ht2, ht3, Pi.smul_apply, hta]
  change ((a : EuclideanSpace ℝ (Fin n) → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
    (c • (x : EuclideanSpace ℝ (Fin n) → ℝ))) t =
    c • ((a : EuclideanSpace ℝ (Fin n) → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      (x : EuclideanSpace ℝ (Fin n) → ℝ)) t
  rw [MeasureTheory.convolution_smul]
  rfl

private lemma convLp_assoc {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    (a b : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (x : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    convLp hptop (convLp (by simp) a b) x = convLp hptop a (convLp hptop b x) := by
  ext1
  have hc1 := conv_congr_ae (Fact.out : 1 ≤ p) hptop
    (Lp.memLp (convLp (by simp) a b))
    (young_memLp_and_eLpNorm_le le_rfl (by simp) (Lp.memLp a) (Lp.memLp b)).1
    (Lp.memLp x) (Lp.memLp x)
    (convLp_coeFn_ae (by simp) a b) Filter.EventuallyEq.rfl
  have hc2 := conv_congr_ae (Fact.out : 1 ≤ p) hptop
    (Lp.memLp a) (Lp.memLp a)
    (Lp.memLp (convLp hptop b x))
    (young_memLp_and_eLpNorm_le (Fact.out : 1 ≤ p) hptop (Lp.memLp b) (Lp.memLp x)).1
    Filter.EventuallyEq.rfl (convLp_coeFn_ae hptop b x)
  have hass := conv_assoc_ae (Fact.out : 1 ≤ p) hptop (Lp.memLp a) (Lp.memLp b) (Lp.memLp x)
  exact (convLp_coeFn_ae hptop _ x).trans <| hc1.trans <| hass.trans <| hc2.symm.trans
    (convLp_coeFn_ae hptop a _).symm

private lemma convL1_comm {n : ℕ}
    (a b : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    convLp (p := 1) (by simp) a b = convLp (p := 1) (by simp) b a := by
  ext1
  have hswap : ((a : EuclideanSpace ℝ (Fin n) → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      (b : EuclideanSpace ℝ (Fin n) → ℝ)) =ᵐ[volume]
      ((b : EuclideanSpace ℝ (Fin n) → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      (a : EuclideanSpace ℝ (Fin n) → ℝ)) := by
    refine ae_of_all volume fun t => ?_
    rw [MeasureTheory.convolution_mul_swap]
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
    simp_rw [mul_comm]
  exact (convLp_coeFn_ae (p := 1) (by simp) a b).trans <|
    hswap.trans (convLp_coeFn_ae (p := 1) (by simp) b a).symm

end YoungConvolution

section ApproximateIdentity

open scoped Pointwise
open Classical

private noncomputable def approxId (n : ℕ) (r : ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
    (fun _ => (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal⁻¹)

private lemma approxId_nonneg (n : ℕ) (r : ℝ) (t : EuclideanSpace ℝ (Fin n)) :
    0 ≤ approxId n r t := by
  unfold approxId Set.indicator
  split_ifs
  · exact inv_nonneg.mpr ENNReal.toReal_nonneg
  · exact le_rfl

private lemma volume_ball_pos (n : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal := by
  refine ENNReal.toReal_pos ?_ measure_ball_lt_top.ne
  exact (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hr⟩).ne'

private lemma approxId_eLpNorm_one (n : ℕ) {r : ℝ} (hr : 0 < r) :
    eLpNorm (approxId n r) 1 volume = 1 := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  have hc : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal :=
    volume_ball_pos n hr
  have h_ind : (fun t : EuclideanSpace ℝ (Fin n) => ‖approxId n r t‖ₑ) =
      Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
        (fun _ => ENNReal.ofReal
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal⁻¹) := by
    ext t
    unfold approxId
    by_cases ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Real.enorm_eq_ofReal_abs,
        abs_of_nonneg (inv_nonneg.mpr hc.le)]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, enorm_zero]
  rw [h_ind, lintegral_indicator measurableSet_ball, setLIntegral_const,
    ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  exact ENNReal.inv_mul_cancel
    (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hr⟩).ne'
    measure_ball_lt_top.ne

private lemma approxId_memLp_one (n : ℕ) {r : ℝ} (hr : 0 < r) :
    MemLp (approxId n r) 1 volume := by
  refine ⟨?_, ?_⟩
  · exact (stronglyMeasurable_const.indicator measurableSet_ball).aestronglyMeasurable
  · rw [approxId_eLpNorm_one n hr]
    exact ENNReal.one_lt_top

private lemma approxId_integrable (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable (approxId n r) volume :=
  memLp_one_iff_integrable.mp (approxId_memLp_one n hr)

private lemma integral_approxId (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ t : EuclideanSpace ℝ (Fin n), approxId n r t = 1 := by
  have hc : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal :=
    volume_ball_pos n hr
  unfold approxId
  rw [MeasureTheory.integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
    Measure.real_def, mul_inv_cancel₀ hc.ne']

private lemma norm_approxIdLp_le_one (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ‖(approxId_memLp_one n hr).toLp (approxId n r)‖ ≤ 1 := by
  rw [Lp.norm_def, eLpNorm_congr_ae ((approxId_memLp_one n hr).coeFn_toLp),
    approxId_eLpNorm_one n hr, ENNReal.toReal_one]

private lemma approxId_conv_sub_le_of_continuous_hasCompactSupport
    {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      eLpNorm ((approxId n r ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) - φ) p volume ≤
        ENNReal.ofReal (ε / 2) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    tsupport φ + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  have hS_compact : IsCompact S := hφ_supp.isCompact.add (isCompact_closedBall 0 1)
  have hS_meas : MeasurableSet S := hS_compact.isClosed.measurableSet
  have hS_lt_top : volume S < ∞ := hS_compact.measure_lt_top
  have hp_ne_zero : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hptop
  let M : ℝ := max ((volume S).toReal ^ (1 / p.toReal)) 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := by positivity
  have huc : UniformContinuous φ := hφ_supp.uniformContinuous_of_continuous hφ_cont
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.uniformContinuous_iff.mp huc δ hδ_pos
  have hφ_bdd : ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ‖φ x‖ ≤ C := by
    obtain ⟨C, hC⟩ := (hφ_supp.isCompact.image hφ_cont.norm).bddAbove
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ tsupport φ
    · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  obtain ⟨C, hC⟩ := hφ_bdd
  refine ⟨min r₁ 1, lt_min hr₁_pos zero_lt_one, fun r hr_pos hr_le => ?_⟩
  have hr_r₁ : r ≤ r₁ := hr_le.trans (min_le_left _ _)
  have hr_one : r ≤ 1 := hr_le.trans (min_le_right _ _)
  have hpt_bound : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖((approxId n r ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) - φ) x‖ ≤
        if x ∈ S then δ else 0 := by
    intro x
    rw [Pi.sub_apply]
    by_cases hxS : x ∈ S
    · rw [if_pos hxS]
      have hint1 : Integrable (fun t : EuclideanSpace ℝ (Fin n) => approxId n r t * φ (x - t))
          volume := by
        refine Integrable.mono' ((approxId_integrable n hr_pos).mul_const C) ?_ ?_
        · exact ((approxId_integrable n hr_pos).aestronglyMeasurable.mul
            (hφ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        · refine ae_of_all volume fun t => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (approxId_nonneg n r t)]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC (x - t))
            (approxId_nonneg n r t)
      have hint2 : Integrable (fun t : EuclideanSpace ℝ (Fin n) => approxId n r t * φ x) volume :=
        (approxId_integrable n hr_pos).mul_const (φ x)
      have hconv_sub : (approxId n r ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) x - φ x =
          ∫ t : EuclideanSpace ℝ (Fin n), approxId n r t * (φ (x - t) - φ x) := by
        have h1 : (approxId n r ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) x =
            ∫ t : EuclideanSpace ℝ (Fin n), approxId n r t * φ (x - t) := by
          simp [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
        have h2 : φ x = ∫ t : EuclideanSpace ℝ (Fin n), approxId n r t * φ x := by
          rw [integral_mul_const, integral_approxId n hr_pos, one_mul]
        rw [h1]
        conv_lhs => rw [h2]
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (ae_of_all volume fun t => ?_)
        ring
      rw [hconv_sub]
      have hint_sub : Integrable
          (fun t : EuclideanSpace ℝ (Fin n) => approxId n r t * (φ (x - t) - φ x)) volume := by
        convert hint1.sub hint2 using 1
        ext t; simp [mul_sub]
      have hint3 : Integrable (fun t : EuclideanSpace ℝ (Fin n) => approxId n r t * δ) volume :=
        (approxId_integrable n hr_pos).mul_const δ
      calc ‖∫ t : EuclideanSpace ℝ (Fin n), approxId n r t * (φ (x - t) - φ x)‖
          ≤ ∫ t : EuclideanSpace ℝ (Fin n), ‖approxId n r t * (φ (x - t) - φ x)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t : EuclideanSpace ℝ (Fin n), approxId n r t * δ := by
            refine integral_mono hint_sub.norm hint3 fun t => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (approxId_nonneg n r t)]
            by_cases ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
            · have hdist : dist (x - t) x < r₁ := by
                rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, ← dist_zero_right t]
                exact (Metric.mem_ball.mp ht).trans_le hr_r₁
              exact mul_le_mul_of_nonneg_left (hr₁ hdist).le (approxId_nonneg n r t)
            · have hz : approxId n r t = 0 := Set.indicator_of_notMem ht _
              simp [hz]
        _ = δ := by
            rw [integral_mul_const, integral_approxId n hr_pos, one_mul]
    · rw [if_neg hxS]
      have hx_not : x ∉ tsupport φ := fun hx =>
        hxS ⟨x, hx, 0, Metric.mem_closedBall_self zero_le_one, add_zero x⟩
      have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hx_not
      have h_int_zero : ∀ t : EuclideanSpace ℝ (Fin n), approxId n r t * φ (x - t) = 0 := by
        intro t
        by_cases ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
        · have ht1 : t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
            rw [Metric.mem_closedBall]
            exact (Metric.mem_ball.mp ht).le.trans hr_one
          have hxt : x - t ∉ tsupport φ := fun hxt =>
            hxS ⟨x - t, hxt, t, ht1, sub_add_cancel x t⟩
          rw [image_eq_zero_of_notMem_tsupport hxt, mul_zero]
        · rw [show approxId n r t = 0 from Set.indicator_of_notMem ht _, zero_mul]
      have hconv0 : (approxId n r ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) x = 0 := by
        simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply', h_int_zero,
          integral_zero]
      rw [hconv0, hφx, sub_zero, norm_zero]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hptop]
  have hmono : ∫⁻ x : EuclideanSpace ℝ (Fin n),
      ‖((approxId n r ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) - φ) x‖ₑ ^ p.toReal ≤
      ENNReal.ofReal δ ^ p.toReal * volume S := by
    calc ∫⁻ x : EuclideanSpace ℝ (Fin n),
          ‖((approxId n r ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) - φ) x‖ₑ ^ p.toReal
        ≤ ∫⁻ x : EuclideanSpace ℝ (Fin n),
            Set.indicator S (fun _ => ENNReal.ofReal δ ^ p.toReal) x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ S
          · rw [Set.indicator_of_mem hx]
            refine ENNReal.rpow_le_rpow ?_ hpr_pos.le
            have hbx := hpt_bound x
            rw [if_pos hx] at hbx
            rw [Real.enorm_eq_ofReal_abs, ← Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal hbx
          · rw [Set.indicator_of_notMem hx]
            have hbx := hpt_bound x
            rw [if_neg hx, norm_le_zero_iff] at hbx
            simp [hbx, ENNReal.zero_rpow_of_pos hpr_pos]
      _ = ENNReal.ofReal δ ^ p.toReal * volume S := by
          rw [lintegral_indicator hS_meas, setLIntegral_const]
  calc (∫⁻ x : EuclideanSpace ℝ (Fin n),
          ‖((approxId n r ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) - φ) x‖ₑ ^ p.toReal) ^
        (1 / p.toReal)
      ≤ (ENNReal.ofReal δ ^ p.toReal * volume S) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hmono (by positivity)
    _ = ENNReal.ofReal δ * (volume S) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hpr_pos.ne', ENNReal.rpow_one]
    _ = ENNReal.ofReal (δ * (volume S).toReal ^ (1 / p.toReal)) := by
        rw [ENNReal.ofReal_mul hδ_pos.le,
          ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
          ENNReal.ofReal_toReal hS_lt_top.ne]
    _ ≤ ENNReal.ofReal (ε / 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (volume S).toReal ^ (1 / p.toReal) ≤ M := le_max_left _ _
        calc δ * (volume S).toReal ^ (1 / p.toReal)
            ≤ δ * M := mul_le_mul_of_nonneg_left h1 hδ_pos.le
          _ = ε / 2 := by dsimp only [δ]; field_simp

private lemma exists_approxId_simultaneous {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    (a : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (x : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖e‖ ≤ 1 ∧ ‖convLp (by simp) a e - a‖ < ε ∧ ‖convLp hptop e x - x‖ < ε := by
  have hε6_ne : ENNReal.ofReal (ε / 6) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨φa, hφa_supp, hφa_dist, hφa_cont, hφa_mem⟩ :=
    (Lp.memLp a).exists_hasCompactSupport_eLpNorm_sub_le (by simp) hε6_ne
  obtain ⟨φx, hφx_supp, hφx_dist, hφx_cont, hφx_mem⟩ :=
    (Lp.memLp x).exists_hasCompactSupport_eLpNorm_sub_le hptop hε6_ne
  obtain ⟨ra, hra_pos, hra⟩ :=
    approxId_conv_sub_le_of_continuous_hasCompactSupport le_rfl (by simp) hφa_cont hφa_supp
      (by positivity : 0 < ε / 3)
  obtain ⟨rx, hrx_pos, hrx⟩ :=
    approxId_conv_sub_le_of_continuous_hasCompactSupport (Fact.out : 1 ≤ p) hptop hφx_cont hφx_supp
      (by positivity : 0 < ε / 3)
  let r : ℝ := min ra rx
  have hr_pos : 0 < r := lt_min hra_pos hrx_pos
  let e : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (approxId_memLp_one n hr_pos).toLp (approxId n r)
  have he_norm : ‖e‖ ≤ 1 := norm_approxIdLp_le_one n hr_pos
  let φaLp : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))) := hφa_mem.toLp φa
  let φxLp : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n))) := hφx_mem.toLp φx
  have ha_sub : ‖a - φaLp‖ ≤ ε / 6 := by
    rw [Lp.norm_def]
    have hsub_eq : ((a - φaLp : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] (a : EuclideanSpace ℝ (Fin n) → ℝ) - φa :=
      (Lp.coeFn_sub a φaLp).trans (Filter.EventuallyEq.rfl.sub hφa_mem.coeFn_toLp)
    rw [eLpNorm_congr_ae hsub_eq]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hφa_dist
  have hx_sub : ‖x - φxLp‖ ≤ ε / 6 := by
    rw [Lp.norm_def]
    have hsub_eq : ((x - φxLp : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] (x : EuclideanSpace ℝ (Fin n) → ℝ) - φx :=
      (Lp.coeFn_sub x φxLp).trans (Filter.EventuallyEq.rfl.sub hφx_mem.coeFn_toLp)
    rw [eLpNorm_congr_ae hsub_eq]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hφx_dist
  have hea : ‖convLp (by simp) e φaLp - φaLp‖ ≤ ε / 6 := by
    rw [Lp.norm_def]
    have hcongr := conv_congr_ae le_rfl (by simp) (Lp.memLp e) (approxId_memLp_one n hr_pos)
      (Lp.memLp φaLp) hφa_mem (approxId_memLp_one n hr_pos).coeFn_toLp hφa_mem.coeFn_toLp
    have hsub_eq : ((convLp (by simp) e φaLp - φaLp :
        Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        (approxId n r ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φa) - φa :=
      (Lp.coeFn_sub _ _).trans ((convLp_coeFn_ae (by simp) e φaLp |>.trans hcongr).sub
        hφa_mem.coeFn_toLp)
    rw [eLpNorm_congr_ae hsub_eq]
    have hbd := hra r hr_pos (min_le_left _ _)
    have hbd' : eLpNorm ((approxId n r ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φa) - φa) 1 volume ≤
        ENNReal.ofReal (ε / 6) := by
      convert hbd using 2; ring
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbd'
  have hex : ‖convLp hptop e φxLp - φxLp‖ ≤ ε / 6 := by
    rw [Lp.norm_def]
    have hcongr := conv_congr_ae (Fact.out : 1 ≤ p) hptop (Lp.memLp e) (approxId_memLp_one n hr_pos)
      (Lp.memLp φxLp) hφx_mem (approxId_memLp_one n hr_pos).coeFn_toLp hφx_mem.coeFn_toLp
    have hsub_eq : ((convLp hptop e φxLp - φxLp :
        Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        (approxId n r ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φx) - φx :=
      (Lp.coeFn_sub _ _).trans ((convLp_coeFn_ae hptop e φxLp |>.trans hcongr).sub
        hφx_mem.coeFn_toLp)
    rw [eLpNorm_congr_ae hsub_eq]
    have hbd := hrx r hr_pos (min_le_right _ _)
    have hbd' : eLpNorm ((approxId n r ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φx) - φx) p volume ≤
        ENNReal.ofReal (ε / 6) := by
      convert hbd using 2; ring
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbd'
  refine ⟨e, he_norm, ?_, ?_⟩
  · rw [convL1_comm]
    have hdecomp : convLp (by simp) e a - a =
        convLp (by simp) e (a - φaLp) + (convLp (by simp) e φaLp - φaLp) + (φaLp - a) := by
      rw [show a - φaLp = a + (-1 : ℝ) • φaLp by rw [neg_one_smul, ← sub_eq_add_neg],
        convLp_add_right, convLp_smul_right, neg_one_smul, ← sub_eq_add_neg]
      abel
    rw [hdecomp]
    calc ‖convLp (by simp) e (a - φaLp) + (convLp (by simp) e φaLp - φaLp) + (φaLp - a)‖
        ≤ ‖convLp (by simp) e (a - φaLp)‖ + ‖convLp (by simp) e φaLp - φaLp‖ + ‖φaLp - a‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖e‖ * ‖a - φaLp‖ + ε / 6 + ε / 6 :=
          add_le_add (add_le_add (norm_convLp_le (by simp) e (a - φaLp)) hea)
            (by simpa [norm_sub_rev] using ha_sub)
      _ ≤ 1 * (ε / 6) + ε / 6 + ε / 6 := by
          gcongr
      _ < ε := by linarith
  · have hdecomp : convLp hptop e x - x =
        convLp hptop e (x - φxLp) + (convLp hptop e φxLp - φxLp) + (φxLp - x) := by
      rw [show x - φxLp = x + (-1 : ℝ) • φxLp by rw [neg_one_smul, ← sub_eq_add_neg],
        convLp_add_right, convLp_smul_right, neg_one_smul, ← sub_eq_add_neg]
      abel
    rw [hdecomp]
    calc ‖convLp hptop e (x - φxLp) + (convLp hptop e φxLp - φxLp) + (φxLp - x)‖
        ≤ ‖convLp hptop e (x - φxLp)‖ + ‖convLp hptop e φxLp - φxLp‖ + ‖φxLp - x‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖e‖ * ‖x - φxLp‖ + ε / 6 + ε / 6 :=
          add_le_add (add_le_add (norm_convLp_le hptop e (x - φxLp)) hex)
            (by simpa [norm_sub_rev] using hx_sub)
      _ ≤ 1 * (ε / 6) + ε / 6 + ε / 6 := by
          gcongr
      _ < ε := by linarith

end ApproximateIdentity

end Mo474653

theorem OMA.solution : type_of% @OMA.S_mo_474653.main := by
  intro n p hp1 hptop f hf
  have hfact : Fact (1 ≤ p) := ⟨hp1⟩
  obtain ⟨gLp, hLp, hconv⟩ := Mo474653.cohen_hewitt_factorization
    (A := Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (X := Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (Mo474653.convLp (p := 1) (by simp))
    (Mo474653.convLp_assoc (p := 1) (by simp))
    (Mo474653.convLp_add_left (p := 1) (by simp))
    (Mo474653.convLp_add_right (p := 1) (by simp))
    (Mo474653.convLp_smul_left (p := 1) (by simp))
    (Mo474653.convLp_smul_right (p := 1) (by simp))
    (Mo474653.norm_convLp_le (p := 1) (by simp))
    (Mo474653.convLp hptop)
    (Mo474653.convLp_assoc hptop)
    (Mo474653.convLp_add_left hptop)
    (Mo474653.convLp_add_right hptop)
    (Mo474653.convLp_smul_left hptop)
    (Mo474653.convLp_smul_right hptop)
    (Mo474653.norm_convLp_le hptop)
    (fun a x ε hε => Mo474653.exists_approxId_simultaneous hptop a x hε)
    (hf.toLp f)
  refine ⟨gLp, hLp, Lp.memLp gLp, Lp.memLp hLp, ?_⟩
  have h1 : f =ᵐ[volume] (hf.toLp f : EuclideanSpace ℝ (Fin n) → ℝ) := hf.coeFn_toLp.symm
  have h2 : (hf.toLp f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      (Mo474653.convLp hptop gLp hLp : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [hconv]
  exact h1.trans <| h2.trans (Mo474653.convLp_coeFn_ae hptop gLp hLp)
