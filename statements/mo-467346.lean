import Mathlib

namespace OMA.S_mo_467346

/-- Modal Galerkin convergence for the hyperbolic PDE `u_tt = -L u` in an eigenbasis
of the elliptic operator `L` with positive eigenvalues `lam i > 0`.
For each mode `i`, `c i t` is the modal solution with initial position `a i` and
initial velocity `b i`. Assuming finite initial energy
`Summable (fun i => lam i * (a i) ^ 2 + (b i) ^ 2)`, each mode satisfies the ODE
`c_i'' + lam_i * c_i = 0` and the Galerkin truncation error in the `H^1` energy norm
converges uniformly in `t` to `0` as the truncation order `n → ∞`. -/
theorem main :
    ∀ (lam a b : ℕ → ℝ),
      (∀ i, 0 < lam i) →
      Summable (fun i => lam i * (a i) ^ 2 + (b i) ^ 2) →
      let c : ℕ → ℝ → ℝ := fun i t =>
        a i * Real.cos (Real.sqrt (lam i) * t) +
        (b i / Real.sqrt (lam i)) * Real.sin (Real.sqrt (lam i) * t)
      let c' : ℕ → ℝ → ℝ := fun i t =>
        -(a i * Real.sqrt (lam i)) * Real.sin (Real.sqrt (lam i) * t) +
        b i * Real.cos (Real.sqrt (lam i) * t)
      (∀ i t, HasDerivAt (c i) (c' i t) t) ∧
      (∀ i t, HasDerivAt (c' i) (-(lam i) * c i t) t) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ,
        (∑' i : ℕ, if i < n then 0 else lam i * (c i t) ^ 2 + (c' i t) ^ 2) < ε) := by
  sorry

end OMA.S_mo_467346
