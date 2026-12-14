import Mathlib

/-! # Is there Hodge isomorphism between Dolbeault and Harmonic on noncompact manifold?
Source: https://mathoverflow.net/questions/359939

Counterexample test on the Euclidean complex line in bidegree (0,1).
Coefficients represent forms h d(z-bar). All such forms are closed; exact
forms have coefficient db u. Harmonicity is the coefficientwise flat
Laplacian equation (its nonzero normalization does not affect the kernel).
There are no (0,2) forms and hence no coexact summand in this degree.
-/
namespace OMA.S_mo_359939
noncomputable section
abbrev Coeff := ℝ × ℝ → ℂ
def Smooth (u : Coeff) := ContDiff ℝ ⊤ u
def dx (u : Coeff) : Coeff := fun p => deriv (fun t => u (t,p.2)) p.1
def dy (u : Coeff) : Coeff := fun p => deriv (fun t => u (p.1,t)) p.2
def db (u : Coeff) : Coeff := fun p => (dx u p + Complex.I * dy u p) / 2
def Harm (h : Coeff) := Smooth h ∧ ∀ p, dx (dx h) p + dy (dy h) p = 0
def ExactForm (h : Coeff) := ∃ u, Smooth u ∧ db u = h
/-- Either direct-sum Hodge decomposition or unique harmonic representatives
for Dolbeault cohomology on the complex line. Disproving this disjunction
answers both proposed generalizations negatively. -/
theorem main :
  (∀ a : Coeff, Smooth a → ∃! eh : Coeff × Coeff,
    ExactForm eh.1 ∧ Harm eh.2 ∧ a = eh.1 + eh.2) ∨
  (∀ a : Coeff, Smooth a → ∃! h : Coeff, Harm h ∧ ExactForm (a-h)) := by sorry
end
end OMA.S_mo_359939
