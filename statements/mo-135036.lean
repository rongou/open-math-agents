import Mathlib

namespace OMA.S_mo_135036

theorem main :
    let u : ℝ × ℝ → ℝ := fun p => 10 + (1 - p.2) * Real.arctan p.1;
    let f : ℝ × ℝ → ℝ := fun p => -Real.arctan p.1;
    let c : ℝ × ℝ → ℝ := fun p =>
      (-2 * Real.arctan p.1 + 2 * p.1 * (1 - p.2) / (1 + p.1 ^ 2) ^ 2) /
        (10 + (1 - p.2) * Real.arctan p.1);
    (∀ x t, 0 < t → t < 3 →
      deriv (deriv (fun y => u (y, t))) x + c (x, t) * u (x, t)
        - deriv (fun s => u (x, s)) t = f (x, t)) ∧
    Monotone (fun x => u (x, 0)) ∧
    (∀ t, 0 < t → t < 3 → Antitone (fun x => f (x, t))) ∧
    ¬ Monotone (fun x => u (x, 2)) := by
  sorry

end OMA.S_mo_135036
