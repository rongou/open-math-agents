import Mathlib

/-!
# The cyclic Jacobi elliptic integral for the SO(2N+1) Fermi gas

Source: https://mathoverflow.net/questions/310401

The real elliptic nome is `q = t²`, with `0 < t < 1`. The Jacobi function at
the scaled argument in the question is represented by its classical convergent
Fourier expansion. The theorem connects the integral on `[0, π]^n` to the
four-index sum and reduces that sum to closed walks in one integer frequency per
site, with an explicit one-dimensional transition sum.
-/

open MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_310401

noncomputable section

/-- The Fourier weight with the half-integer powers absorbed into the nome. -/
def weight (t : ℝ) (a : ℤ) : ℝ :=
  (t ^ (2 * a - 1 : ℤ) - t ^ (1 - 2 * a : ℤ))⁻¹

abbrev Quad := ℤ × ℤ × ℤ × ℤ

/-- The Jacobi theta constant `θ₂(0,q)` for `q = t²`. -/
def thetaTwo (t : ℝ) : ℝ :=
  2 * Real.sqrt t * ∑' j : ℕ, t ^ (2 * j * (j + 1))

/-- One half-integral Fourier mode. -/
def halfMode (a : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((((a : ℝ) - 1 / 2) * x : ℝ) * Complex.I)

/-- The bilateral Fourier expansion without its common scalar. -/
def snModes (t x : ℝ) : ℂ :=
  ∑' a : ℤ, (weight t a : ℂ) * halfMode a x

/-- The Jacobi function `sn(θ₃(0,q)^2 x / 2, θ₂(0,q)^2 / θ₃(0,q)^2)`,
represented by the real-nome Fourier expansion used in the question. -/
def jacobiSnScaled (t x : ℝ) : ℂ :=
  (2 * Complex.I / (thetaTwo t : ℂ) ^ 2) * snModes t x

/-- The kernel of the original cyclic integral. -/
def rho (t x y : ℝ) : ℂ :=
  jacobiSnScaled t x ^ 2 * jacobiSnScaled t (x + y) * jacobiSnScaled t (x - y)

/-- Product Lebesgue measure on the box. The omitted left endpoints are null. -/
def boxMeasure (n : ℕ) (b : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => volume.restrict (Set.Ioc 0 b)

/-- The original cyclic integral, with an explicit upper endpoint. -/
def cyclicIntegral (t : ℝ) (n : ℕ) (b : ℝ) : ℂ :=
  ∫ x, ∏ i : Fin (n + 1), rho t (x i) (x (i + 1)) ∂boxMeasure (n + 1) b

/-- The scalar from the Fourier coefficients and the interval lengths. -/
def normalization (t : ℝ) (n : ℕ) : ℂ :=
  (Real.pi : ℂ) ^ n * (2 / (thetaTwo t : ℂ) ^ 2) ^ (4 * n)

/-- The cyclic Fourier constraints in the question. -/
def constrained {n : ℕ} (p : Fin n → Fin n) (x : Fin n → Quad) : Prop :=
  ∀ i, (x i).1 + (x i).2.1 + (x i).2.2.1 + (x i).2.2.2 =
    (x (p i)).2.2.1 - (x (p i)).2.2.2 + 2

open Classical in
/-- One term of the normalized sum in the question, including all Kronecker deltas. -/
def fourierTerm {n : ℕ} (t : ℝ) (p : Fin n → Fin n) (x : Fin n → Quad) : ℝ :=
  if constrained p x then
    ∏ i, weight t (x i).1 * weight t (x i).2.1 *
      weight t (x i).2.2.1 * weight t (x i).2.2.2
  else 0

/-- The exceptional zero-frequency coefficient. -/
def zeroCoefficient (t : ℝ) : ℝ := -(∑' a : ℤ, weight t a ^ 2)

/-- The elementary bilateral convolution coefficient at frequency `m`. -/
def coefficient (t : ℝ) (m : ℤ) : ℝ :=
  if m = 0 then zeroCoefficient t else (m : ℝ) * t ^ (2 * m : ℤ) / (1 - t ^ (4 * m : ℤ))

/-- Transfer from an incoming frequency `r` to the outgoing difference `s`. -/
def transition (t : ℝ) (r s : ℤ) : ℝ :=
  ∑' d : ℤ, coefficient t (r - 2 * d - s + 1) * weight t (d + s) * weight t d

/-- Reflection, Fourier integration, and evaluation of the original cyclic integral. -/
theorem main :
    ∀ (t : ℝ), 0 < t → t < 1 → ∀ (n : ℕ),
      let p : Fin (n + 1) → Fin (n + 1) := fun i => i - 1
      cyclicIntegral t n (2 * Real.pi) = (2 : ℂ) ^ (n + 1) * cyclicIntegral t n Real.pi ∧
      cyclicIntegral t n Real.pi =
        normalization t (n + 1) * (∑' x, fourierTerm t p x : ℝ) ∧
      (Summable fun x => ‖fourierTerm t p x‖) ∧
      (∀ r s : ℤ, Summable fun d =>
        ‖coefficient t (r - 2 * d - s + 1) * weight t (d + s) * weight t d‖) ∧
      (Summable fun m : Fin (n + 1) → ℤ => ‖∏ i, transition t (m (p i)) (m i)‖) ∧
      (∑' x, fourierTerm t p x) =
        (∑' m : Fin (n + 1) → ℤ, ∏ i, transition t (m (p i)) (m i)) ∧
      cyclicIntegral t n Real.pi =
        normalization t (n + 1) *
          (∑' m : Fin (n + 1) → ℤ, ∏ i, transition t (m (p i)) (m i) : ℝ) := by sorry

end
end OMA.S_mo_310401
