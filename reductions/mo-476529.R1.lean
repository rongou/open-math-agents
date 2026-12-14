import OMAStatements.S_mo_476529

open MeasureTheory

namespace OMA.R_mo_476529_R1

-- Credit: @bigdegenenergy.

/-- Two centered nondegenerate Gaussians: convolution gives the Gaussian with
precision parameter `a * b / (a + b)`. -/
def H1 : Prop :=
  let G := fun (a x : ℝ) => Real.sqrt (a / Real.pi) * Real.exp (-a * x ^ 2)
  ∀ a b : ℝ, 0 < a → 0 < b →
    (fun x => ∫ y, G a y * G b (x - y)) = G (a * b / (a + b))

/-- The mixed case: exactly one input is a centered nondegenerate Gaussian. -/
def H2 : Prop :=
  let G := fun (a x : ℝ) => Real.sqrt (a / Real.pi) * Real.exp (-a * x ^ 2)
  let C := fun p : ℝ → ℝ =>
    Integrable p ∧ (∫ x, p x) = 1 ∧ (∀ x, 0 < p x) ∧
      Function.Even p ∧ ConvexOn ℝ (Set.Ici 0) (fun x => Real.log (p (Real.sqrt x)))
  ∀ p q : ℝ → ℝ,
    (((∃ a > 0, p = G a) ∧ ¬ (∃ b > 0, q = G b)) ∨
     ((∃ b > 0, q = G b) ∧ ¬ (∃ a > 0, p = G a))) →
    C p → C q → C (fun x => ∫ y, p y * q (x - y))

/-- The case in which neither input is a centered nondegenerate Gaussian. -/
def H3 : Prop :=
  let G := fun (a x : ℝ) => Real.sqrt (a / Real.pi) * Real.exp (-a * x ^ 2)
  let C := fun p : ℝ → ℝ =>
    Integrable p ∧ (∫ x, p x) = 1 ∧ (∀ x, 0 < p x) ∧
      Function.Even p ∧ ConvexOn ℝ (Set.Ici 0) (fun x => Real.log (p (Real.sqrt x)))
  ∀ p q : ℝ → ℝ, ¬ (∃ a > 0, p = G a) → ¬ (∃ b > 0, q = G b) →
    C p → C q → C (fun x => ∫ y, p y * q (x - y))

lemma gaussian_convolution : H1 := by
  intro a b ha hb
  funext x
  dsimp only
  let c := a * b / (a + b)
  let m := b * x / (a + b)
  have hab : 0 < a + b := add_pos ha hb
  have hsq (y : ℝ) :
      -a * y ^ 2 + -b * (x - y) ^ 2 = -c * x ^ 2 + -(a + b) * (y - m) ^ 2 := by
    dsimp [c, m]
    field_simp [hab.ne'] <;> ring
  have hnorm : Real.sqrt (a / Real.pi) * Real.sqrt (b / Real.pi) *
      Real.sqrt (Real.pi / (a + b)) = Real.sqrt (c / Real.pi) := by
    rw [← Real.sqrt_mul (show 0 ≤ a / Real.pi by positivity),
      ← Real.sqrt_mul (show 0 ≤ a / Real.pi * (b / Real.pi) by positivity)]
    congr 1
    dsimp [c]
    field_simp [hab.ne', Real.pi_ne_zero] <;> ring
  calc
    _ = ∫ y : ℝ, (Real.sqrt (a / Real.pi) * Real.sqrt (b / Real.pi) *
          Real.exp (-c * x ^ 2)) * Real.exp (-(a + b) * (y - m) ^ 2) := by
      apply integral_congr_ae
      filter_upwards with y
      calc
        _ = (Real.sqrt (a / Real.pi) * Real.sqrt (b / Real.pi)) *
              (Real.exp (-a * y ^ 2) * Real.exp (-b * (x - y) ^ 2)) := by ring
        _ = _ := by rw [← Real.exp_add, hsq, Real.exp_add]; ring
    _ = (Real.sqrt (a / Real.pi) * Real.sqrt (b / Real.pi) *
          Real.exp (-c * x ^ 2)) * Real.sqrt (Real.pi / (a + b)) := by
      rw [integral_const_mul,
        integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(a + b) * y ^ 2)) m,
        integral_gaussian]
    _ = Real.sqrt (c / Real.pi) * Real.exp (-c * x ^ 2) := by
      rw [mul_right_comm, hnorm]

private lemma gaussian_in_class (c : ℝ) (hc : 0 < c) :
    let p := fun x : ℝ => Real.sqrt (c / Real.pi) * Real.exp (-c * x ^ 2)
    Integrable p ∧ (∫ x, p x) = 1 ∧ (∀ x, 0 < p x) ∧
      Function.Even p ∧ ConvexOn ℝ (Set.Ici 0) (fun x => Real.log (p (Real.sqrt x))) := by
  dsimp only
  have hk : 0 < Real.sqrt (c / Real.pi) := Real.sqrt_pos.2 (div_pos hc Real.pi_pos)
  refine ⟨(integrable_exp_neg_mul_sq hc).const_mul _, ?_, ?_, ?_, ?_⟩
  · rw [integral_const_mul, integral_gaussian, ← Real.sqrt_mul (div_nonneg hc.le Real.pi_pos.le)]
    have he : c / Real.pi * (Real.pi / c) = 1 := by
      field_simp [hc.ne', Real.pi_ne_zero]
    rw [he, Real.sqrt_one]
  · intro x
    exact mul_pos hk (Real.exp_pos _)
  · intro x
    simp only [neg_sq]
  · have hlog (z : ℝ) (hz : 0 ≤ z) :
        Real.log (Real.sqrt (c / Real.pi) * Real.exp (-c * (Real.sqrt z) ^ 2)) =
          Real.log (Real.sqrt (c / Real.pi)) - c * z := by
      rw [Real.log_mul hk.ne' (Real.exp_ne_zero _), Real.log_exp, Real.sq_sqrt hz]
      ring
    refine ⟨convex_Ici _, ?_⟩
    intro x hx y hy s t hs ht hst
    have hx' : 0 ≤ x := hx
    have hy' : 0 ≤ y := hy
    simp only [smul_eq_mul]
    rw [hlog _ (add_nonneg (mul_nonneg hs hx') (mul_nonneg ht hy')), hlog _ hx', hlog _ hy']
    apply le_of_eq
    linear_combination -Real.log (Real.sqrt (c / Real.pi)) * hst

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_476529.main := by
  classical
  intro h1 h2 h3 p q hp hq
  let G := fun (a x : ℝ) => Real.sqrt (a / Real.pi) * Real.exp (-a * x ^ 2)
  let C := fun p : ℝ → ℝ =>
    Integrable p ∧ (∫ x, p x) = 1 ∧ (∀ x, 0 < p x) ∧
      Function.Even p ∧ ConvexOn ℝ (Set.Ici 0) (fun x => Real.log (p (Real.sqrt x)))
  change C p at hp
  change C q at hq
  change C (fun x => ∫ y, p y * q (x - y))
  by_cases hpG : ∃ a > 0, p = G a
  · by_cases hqG : ∃ b > 0, q = G b
    · obtain ⟨a, ha, rfl⟩ := hpG
      obtain ⟨b, hb, rfl⟩ := hqG
      have he : (fun x => ∫ y, G a y * G b (x - y)) = G (a * b / (a + b)) := h1 a b ha hb
      rw [he]
      exact gaussian_in_class _ (div_pos (mul_pos ha hb) (add_pos ha hb))
    · exact h2 p q (Or.inl ⟨hpG, hqG⟩) hp hq
  · by_cases hqG : ∃ b > 0, q = G b
    · exact h2 p q (Or.inr ⟨hqG, hpG⟩) hp hq
    · exact h3 p q hpG hqG hp hq

end OMA.R_mo_476529_R1
