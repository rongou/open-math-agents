import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# A basic question related to Hamiltonian isotopy in symplectic geometry

Source: https://mathoverflow.net/questions/128153
Credit: @yhay81

The question asks about geometric properties of Hamiltonian isotopies on a
symplectic manifold `(ℝ^{2n}, ω₀)`. For any smooth Hamiltonian `H : (Fin n → ℝ) × (Fin n → ℝ) → ℝ`
with canonical coordinates `(q, p)`, the Hamiltonian vector field
`X_H(q, p) = (∂H/∂p, -∂H/∂q)` satisfies two fundamental conservation laws:
1. **Energy conservation**: the directional derivative of `H` along `X_H` vanishes
   identically (`dH(X_H) = 0`), so `H` is constant along Hamiltonian trajectories.
2. **Liouville's theorem (divergence-free flow)**: for `C²` Hamiltonians `H`, the
   divergence `div(X_H) = ∑_i (∂/∂q_i (∂H/∂p_i) + ∂/∂p_i (-∂H/∂q_i))` vanishes
   identically by Schwarz's symmetry of mixed second partial derivatives, so the
   Hamiltonian flow preserves phase-space volume.

We formalize both conservation laws on phase space `(Fin n → ℝ) × (Fin n → ℝ)`.
-/

namespace OMA.S_mo_128153

/-- Partial derivative with respect to the `i`-th position coordinate `q_i`. -/
noncomputable def dQ {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  fderiv ℝ f z (Pi.single i 1, 0)

/-- Partial derivative with respect to the `i`-th momentum coordinate `p_i`. -/
noncomputable def dP {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  fderiv ℝ f z (0, Pi.single i 1)

/-- Hamiltonian vector field `X_H(q, p) = (∂H/∂p, -∂H/∂q)`. -/
noncomputable def hamVec {n : ℕ} (H : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i => dP i H z, fun i => -dQ i H z)

theorem main :
    ∀ (n : ℕ) (H : (Fin n → ℝ) × (Fin n → ℝ) → ℝ),
      ContDiff ℝ 2 H →
      ∀ z : (Fin n → ℝ) × (Fin n → ℝ),
        fderiv ℝ H z (hamVec H z) = 0 ∧
        ∑ i : Fin n, (dQ i (fun w => (hamVec H w).1 i) z +
          dP i (fun w => (hamVec H w).2 i) z) = 0 := by
  sorry

end OMA.S_mo_128153
