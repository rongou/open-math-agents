import Mathlib

namespace OMA.S_mo_450655

/-- Mechanical Hamiltonian `H(q, p) = (1/2) ‖p‖² + U(q)` on `Q × E`. -/
noncomputable def mechHam {Q E : Type*} [NormedAddCommGroup E] (U : Q → ℝ) (qp : Q × E) : ℝ :=
  (1 / 2 : ℝ) * ‖qp.2‖ ^ 2 + U qp.1

/-- Energy hypersurface `Σ_k = H⁻¹(k)`. -/
def energyLevel {Q E : Type*} [NormedAddCommGroup E] (U : Q → ℝ) (k : ℝ) : Set (Q × E) :=
  {qp | mechHam U qp = k}

/-- Fiberwise shift `(q, p) ↦ (q, p + t • v q)` along a covector field `v : Q → E`. -/
def fiberShift {Q E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Q → E) (t : ℝ) (qp : Q × E) : Q × E :=
  (qp.1, qp.2 + t • v qp.1)

/-- Below the Mané critical value (`k < U q₀`), the energy level `Σ_k` misses the fiber
over `q₀`. Moreover, if `U` is bounded below and there is a covector field `v` with
uniformly positive norm on `{q | U q ≤ k}`, then `Σ_k` is displaced from itself by a
fiberwise shift `fiberShift v t` for some `t > 0`. -/
theorem main :
    ∀ {Q E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (U : Q → ℝ) (k : ℝ) (q₀ : Q),
      k < U q₀ →
      (∀ p : E, (q₀, p) ∉ energyLevel U k) ∧
      (∀ (m δ : ℝ) (v : Q → E),
        0 < δ →
        (∀ q : Q, m ≤ U q) →
        (∀ q : Q, U q ≤ k → δ ≤ ‖v q‖) →
        ∃ t : ℝ, 0 < t ∧
          Disjoint (fiberShift v t '' energyLevel U k) (energyLevel U k)) := by
  sorry

end OMA.S_mo_450655
