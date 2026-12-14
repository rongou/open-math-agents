import Mathlib

/-! # Bounds on the entropy of the 2D Ising model
Source: https://mathoverflow.net/questions/406613 -/
namespace OMA.S_mo_406613

abbrev Site (m n : ℕ) := Fin (m+1) × Fin (n+1)

def edges (m n : ℕ) : Finset (Site m n × Site m n) :=
  Finset.univ.filter fun (u,v) =>
    (u.1.val + 1 = v.1.val ∧ u.2 = v.2) ∨
    (u.1 = v.1 ∧ u.2.val + 1 = v.2.val)

def spin (b : Bool) : ℝ := if b then 1 else -1

noncomputable def score {m n : ℕ} (β : ℝ) (J : Site m n → Site m n → ℝ)
    (x : Site m n → Bool) : ℝ :=
  β * ∑ e ∈ edges m n, J e.1 e.2 * spin (x e.1) * spin (x e.2)

noncomputable def gibbs {m n : ℕ} (β : ℝ) (J : Site m n → Site m n → ℝ)
    (x : Site m n → Bool) : ℝ :=
  Real.exp (score β J x) / ∑ y : Site m n → Bool, Real.exp (score β J y)

/-- A computable parameter-only lower bound for arbitrary finite rectangular grids,
real inverse temperatures and real nearest-neighbor couplings. -/
theorem main : ∀ (m n : ℕ) (β : ℝ) (J : Site m n → Site m n → ℝ),
    let H := -∑ x : Site m n → Bool, gibbs β J x * (Real.log (gibbs β J x) / Real.log 2)
    max 0 ((m+1 : ℕ) * (n+1 : ℕ) - |β| * (∑ e ∈ edges m n, |J e.1 e.2|) / Real.log 2) ≤ H := by
  sorry

end OMA.S_mo_406613
