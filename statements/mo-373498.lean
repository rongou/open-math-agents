import Mathlib

namespace OMA.S_mo_373498

/-- A Möbius transformation on the Riemann sphere `OnePoint ℂ`. -/
noncomputable def mobius (a b c d : ℂ) : OnePoint ℂ → OnePoint ℂ
  | OnePoint.infty => if c = 0 then OnePoint.infty else OnePoint.some (a / c)
  | OnePoint.some z =>
      if c * z + d = 0 then OnePoint.infty else OnePoint.some ((a * z + b) / (c * z + d))

/-- On the Riemann sphere `OnePoint ℂ`, the group of holomorphic diffeomorphisms
(Möbius transformations) is closed under pointwise convergence inside the group of
homeomorphisms `Homeomorph (OnePoint ℂ) (OnePoint ℂ)`. -/
theorem main :
    ∀ (f : Homeomorph (OnePoint ℂ) (OnePoint ℂ))
      (fn : ℕ → OnePoint ℂ → OnePoint ℂ),
      (∀ n, ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ fn n = mobius a b c d) →
      (∀ x : OnePoint ℂ, Filter.Tendsto (fun n => fn n x) Filter.atTop (nhds (f x))) →
      ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ (f : OnePoint ℂ → OnePoint ℂ) = mobius a b c d := by
  sorry

end OMA.S_mo_373498
