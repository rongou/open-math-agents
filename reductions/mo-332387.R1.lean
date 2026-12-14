import OMAStatements.S_mo_332387

/-!
Credit: @bigdegenenergy

The area example can be evaluated independently of the general results about
fiber integration and periods. Its vertical slice has length 1 for 0 < x ≤ t
and t / x for t ≤ x ≤ 1. Splitting at t isolates the logarithmic term, and the
value assigned to the integrand at x = 0 does not affect the integral.
-/

namespace OMA.R_mo_332387_R1

open MeasureTheory
open OMA.S_mo_332387

def H1 : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 →
    (∫ x in (0 : ℝ)..1, min 1 (t / x)) = t * (1 - Real.log t)

def H2 : Prop :=
  (∀ (n m : ℕ) (f : (Fin n ⊕ Fin m → ℝ) → ℝ) (g : Vec n → ℝ),
    Constructible f → FiberIntegral f g → Constructible g) ∧
  (∀ (n : ℕ) (g : Vec n → ℝ), Constructible g ↔
    ∃ (m : ℕ) (f : (Fin n ⊕ Fin m → ℝ) → ℝ), HasGraph true f ∧ FiberIntegral f g)

def H3 : Prop :=
  integratedNumbers.Countable ∧ realPeriods ⊆ integratedNumbers

def H4 : Prop :=
  (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x / ((1 + x^2) * (1 + x*y))) =
    Real.pi * Real.log 2 / 8

/-- Compute the two slices using the integral of a constant and of the reciprocal. -/
theorem area_identity : H1 := by
  intro t ht ht1
  have hleft : Set.EqOn (fun x : ℝ => min 1 (t / x)) (fun _ => 1) (Set.uIoo 0 t) := by
    rw [Set.uIoo_of_le ht.le]
    intro x hx
    exact min_eq_left ((le_div_iff₀ hx.1).2 (by simpa using hx.2.le))
  have hright : Set.EqOn (fun x : ℝ => min 1 (t / x)) (fun x => t / x) (Set.uIoo t 1) := by
    rw [Set.uIoo_of_le ht1]
    intro x hx
    exact min_eq_right ((div_le_iff₀ (ht.trans hx.1)).2 (by simpa using hx.1.le))
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 t :=
    intervalIntegrable_const
  have hdiv : IntervalIntegrable (fun x : ℝ => t / x) volume t 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht1
    exact continuousOn_const.div continuousOn_id (fun _ hx => (ht.trans_le hx.1).ne')
  calc
    (∫ x in (0 : ℝ)..1, min 1 (t / x)) =
        (∫ x in (0 : ℝ)..t, min 1 (t / x)) + ∫ x in t..1, min 1 (t / x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hconst.congr_uIoo hleft.symm) (hdiv.congr_uIoo hright.symm)).symm
    _ = (∫ _ in (0 : ℝ)..t, (1 : ℝ)) + ∫ x in t..1, t / x :=
      congrArg₂ (· + ·) (intervalIntegral.integral_congr_uIoo hleft)
        (intervalIntegral.integral_congr_uIoo hright)
    _ = t + t * Real.log (1 / t) := by
      simp [div_eq_mul_inv, intervalIntegral.integral_const_mul,
        integral_inv_of_pos ht zero_lt_one]
    _ = t * (1 - Real.log t) := by
      rw [one_div, Real.log_inv]
      ring

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_332387.main := by
  intro hArea hFiber hPeriods hRational
  rcases hFiber with ⟨hStable, hCharacterization⟩
  rcases hPeriods with ⟨hCountable, hInclusion⟩
  exact ⟨hStable, hCharacterization, hCountable, hInclusion, hArea, hRational⟩

end OMA.R_mo_332387_R1
