import Mathlib

/-!
# An expectation of a complex Gaussian outer product

Source: https://mathoverflow.net/questions/332393 (fengbiqian).
Credit: @nickpon

The question permits every fixed complex matrix Q. In that generality the
ordinary expectation need not exist. The second part gives its entries when
Q is diagonal with nonnegative eigenvalues, i.e. in the natural eigenbasis
in the positive-semidefinite case. The Gaussian convention is E|Z_i|² = 1.
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_332393

/-- The circular complex Gaussian CN(0,1). -/
noncomputable def standardCN : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))

/-- Independent components of the standard circular complex Gaussian vector. -/
noncomputable def vectorCN (n : ℕ) : Measure (Fin n → ℂ) :=
  Measure.pi fun _ => standardCN

/-- The `(i,j)` entry of `zzᴴ / (1 + zᴴQz)`. -/
noncomputable def entry {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n)
    (z : Fin n → ℂ) : ℂ :=
  z i * star (z j) / (1 + ∑ k, star (z k) * ∑ l, Q k l * z l)

theorem main :
    (¬ ∀ (n : ℕ) (_ : 0 < n) (Q : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n),
      Integrable (entry Q i j) (vectorCN n)) ∧
    (∀ (n : ℕ) (lam : Fin n → ℝ), (∀ k, 0 ≤ lam k) → ∀ i j : Fin n,
      let Q := Matrix.diagonal (fun k => (lam k : ℂ))
      Integrable (entry Q i j) (vectorCN n) ∧
      (∫ z, entry Q i j z ∂vectorCN n) = if i = j then
        ((∫ t in Ioi 0, Real.exp (-t) * ((1+t*lam i)⁻¹ * ∏ k, (1+t*lam k)⁻¹) : ℝ) : ℂ)
      else 0) := by
  sorry

end OMA.S_mo_332393
