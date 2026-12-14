import Mathlib

namespace OMA.S_mo_277384

open Set MeasureTheory

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev MatrixMap (d m : ℕ) := E m →L[ℝ] E d

def IsHolderPath {n : ℕ} (L α : ℝ) (f : ℝ → E n) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
    ‖f t - f s‖ ≤ C * |t - s| ^ α

def Admissible {d m : ℕ} (L ν K : ℝ) (b : ℝ → E d → E d)
    (σ : ℝ → E d → MatrixMap d m) : Prop :=
  Measurable (fun p : Icc (0 : ℝ) L × E d => b p.1 p.2) ∧
  Measurable (fun p : Icc (0 : ℝ) L × E d => σ p.1 p.2) ∧
  (∃ M : ℝ, ∀ t ∈ Icc 0 L, ∀ x, ‖b t x‖ ≤ M ∧ ‖σ t x‖ ≤ M) ∧
  (∀ t ∈ Icc 0 L, ∀ x y, ‖b t x - b t y‖ ≤ K * ‖x - y‖) ∧
  (∀ t ∈ Icc 0 L, ∀ x y, ‖σ t x - σ t y‖ ≤ K * ‖x - y‖) ∧
  (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, ∀ x, ‖σ t x - σ s x‖ ≤ K * |t - s| ^ ν)

def HasYoungIntegral {d m : ℕ} (F : ℝ → MatrixMap d m) (W : ℝ → E m)
    (t : ℝ) (v : E d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (p : ℕ → ℝ), p 0 = 0 → p n = t →
      (∀ i < n, p i < p (i + 1) ∧ p (i + 1) - p i < δ) →
      ‖(∑ i ∈ Finset.range n, F (p i) (W (p (i + 1)) - W (p i))) - v‖ < ε

def IsSolution {d m : ℕ} (L lam : ℝ) (ξ : E d) (b : ℝ → E d → E d)
    (σ : ℝ → E d → MatrixMap d m) (W : ℝ → E m) (x : ℝ → E d) : Prop :=
  IsHolderPath L lam x ∧
  ∃ J z y : ℝ → E d, ∀ t ∈ Icc 0 L,
    HasYoungIntegral (fun s => σ s (x s)) W t (J t) ∧
    z t = ξ + (∫ s in (0 : ℝ)..t, b s (x s)) + J t ∧
    (∀ i : Fin d, IsLUB ((fun s => max 0 (-(z s i))) '' Icc 0 t) (y t i)) ∧
    x t = z t + y t

/--
Joe, Uniqueness of a SDE with positivity constraint
https://mathoverflow.net/questions/277384

For the same initial point, coefficients and fixed driver, must two λ-Hölder
solutions of the reflected Young equation agree throughout [0,L]?

* Joe specifies an *arbitrary fixed trajectory of this FBM*, W = W(ω).
  On the canonical space of continuous paths starting at zero, each sample
  is itself such a path. We quantify over these paths with the additional
  condition W ∈ C^γ stated in the preceding sentence. The law plays no role
  in this fixed-sample assertion. The almost sure qualifier occurs in the
  existence result, and we make no claim of almost sure γ-Hölder regularity
  at the Hurst exponent.
* The phrases *two λ-solutions of the SDE on [0,L]* and *0 ≤ T ≤ L* with
  T later required positive give the solution class and a positive horizon.
  Only values on [0,L] matter, including for equality. For the defined C^λ
  and C^γ norms a finite increment bound also gives a finite supremum norm
  on this interval.
* The d-dimensional equation and the sphere in the definition of the matrix
  norm use positive dimensions d,m. With the stated Euclidean norms a d by m
  matrix is a continuous linear map whose norm is the supremum over unit
  vectors. We read *measurable and bounded functions* as jointly Borel
  measurable and uniformly bounded on [0,L] × ℝ^d. The three coefficient
  inequalities use a common K₀.
* Joe defines ℝ₊^d for ξ by strict positivity of all coordinates. In the
  displayed formula y(t) = sup_{0 ≤ s ≤ t} (z(s))⁻, both negative part and
  supremum act coordinatewise, so x = z + y can touch zero. The ds term in
  z is a Lebesgue integral. For *the stochastic integral is a Young integral*
  we use the limit of left sums over all partitions as the mesh tends to
  zero, with the empty sum at zero. Here λ + γ > 1.

Not stated here: the bounds on H near zero are a proposed route to uniqueness.
Existence is given as background.

Numerical controls on [0,1] with ξ = (1,1). For b = 0, σ = (-1,2) as a
column and W(t) = 4 min(t,1-t), left sums and running maxima on 4, 8 and 16
equal steps gave z(1) = (1,1), y(1) = (1,0), x(1) = (2,1), matching the
piecewise linear solution.

For a second check take (λ,γ,ν) = (3/5,2/3,3/4), b = (0,-2), a = 1/t²,
W = t²(cos a,sin a), and first row of σ equal to
2 max(0,min(x₁-1,t⁴)) (sin a,-cos a), with second row zero and W and σ zero
at t = 0. For candidate first coordinates 1 and 1+t⁴ the maximum grid errors
of the first component of the left sums against 0 and t⁴ respectively were
0 and about 0.0286 at 64 steps, 0 and about 0.0000212 at 65536 steps. The
reflected second coordinate matched max(0,1-2t) in both cases. On 256 equal
steps the largest sampled Hölder quotients for W and the two candidate paths
were about 2.09, 1.52 and 1.57 respectively.
-/
theorem main :
    ∀ d m : ℕ, 0 < d → 0 < m →
    ∀ L lam γ ν K₀ : ℝ, 0 < L → 1 / 2 < lam → lam < γ → γ ≤ ν → ν ≤ 1 → 0 < K₀ →
    ∀ ξ : E d, (∀ i : Fin d, 0 < ξ i) →
    ∀ (b : ℝ → E d → E d) (σ : ℝ → E d → MatrixMap d m),
    Admissible L ν K₀ b σ →
    ∀ W : ℝ → E m, W 0 = 0 → IsHolderPath L γ W →
    ∀ x₁ x₂ : ℝ → E d,
    IsSolution L lam ξ b σ W x₁ → IsSolution L lam ξ b σ W x₂ →
    EqOn x₁ x₂ (Icc 0 L) := by
  sorry

end OMA.S_mo_277384

