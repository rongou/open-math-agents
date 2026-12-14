import Mathlib

/-! # Random walk on Z_d with Jacobi theta transition probabilities
https://mathoverflow.net/questions/322356
-/
namespace OMA.S_mo_322356

/-- Real theta₃(z,it). -/
noncomputable def theta (z t : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-Real.pi*t*(n:ℝ)^2) * Real.cos (2*Real.pi*n*z)

noncomputable def P (d : ℕ) (ξ : ℝ) : Matrix (Fin d) (Fin d) ℝ := fun k l =>
  Real.sqrt (ξ^2 / d) / theta 0 (1 / (d * ξ^2)) * theta (((l.val : ℝ) - k.val) / d) (ξ^2 / d)

/-- Joint endpoint and parity probabilities; true denotes odd. -/
noncomputable def law {d : ℕ} (ξ : ℝ) (a : Fin d) : ℕ → Fin d → Bool → ℝ
  | 0, l, b => if l = a ∧ b = false then 1 else 0
  | m+1, l, b => ∑ k : Fin d, law ξ a m k (if l.val = (d-1)/2 then !b else b) * P d ξ k l

/-- Scalar renewal algorithm: only unrestricted transition powers are needed.
The recursive calls all start at the single target site. -/
noncomputable def renewal {d : ℕ} (ξ : ℝ) (q : Fin d) (m : ℕ) (a : Fin d) : ℝ :=
  (∑ l, (P d ξ ^ m) a l) - 2 * ∑ j : Fin m,
    (P d ξ ^ (m-j.val)) a q * renewal ξ q j.val q
termination_by m

theorem main : ∀ (d : ℕ), Odd d → 1 < d → ∀ (ξ : ℝ), 0 < ξ → ∀ (a q : Fin d),
  q.val = (d-1)/2 → ∀ M : ℕ,
  (∑ l, law ξ a M l false) - (∑ l, law ξ a M l true) = renewal ξ q M a := by sorry

end OMA.S_mo_322356
