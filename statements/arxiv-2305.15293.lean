import Mathlib

/-!
# Cancellation in prime sums and the orthogonal n-level density

Source: https://arxiv.org/abs/2305.15293, Annika Mauro, Jack B. Miller, and
Steven J. Miller, Conjecture 4.1, equations (4.1)–(4.2), and Definition 1.4.
Credit: @gearashi

This states the conditional conjecture in the linked arXiv text. The published
version of Conjecture 4.1 assumes the cancellation estimates at every order
through n. Formula (4.2) gives a minimum; retaining its cap also recovers
Theorem 1.6 at n = 1.
-/

namespace OMA.S_arxiv_2305_15293

open Filter MeasureTheory Set UpperHalfPlane MatrixGroups
open scoped BigOperators Topology Classical
noncomputable section

/-- All prime tuples in the box contribute, including repeated primes. A real
cutoff can be replaced by its floor, since the bounding powers are increasing. -/
def cancellation (n : ℕ) (α A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ c : ℕ, 0 < c →
    ∀ (a : Fin n → ZMod c) (X : Fin n → ℕ), (∀ i, 2 ≤ X i) →
    let box : Finset (Fin n → ℕ) := Fintype.piFinset fun i =>
      (Finset.range (X i + 1)).filter fun p : ℕ => p.Prime ∧ (p : ZMod c) = a i
    ‖∑ p ∈ box, Complex.exp (2 * Real.pi * Complex.I *
      (2 * Real.sqrt (∏ i, (p i : ℝ)) / (c : ℝ) : ℝ))‖ ≤
      C * (c : ℝ) ^ A * (∏ i, (X i : ℝ)) ^ (α + ε)

abbrev Form (k : ℕ) := CuspForm 𝒮ℒ (k : ℤ)

def coeff {k : ℕ} (f : Form k) (n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff n

/-- At level one, the Fourier coefficient relations characterize the normalized
simultaneous Hecke eigenforms. There are no oldforms to remove. -/
def Eigenform (k : ℕ) := {f : Form k // coeff f 1 = 1 ∧ ∀ m n : ℕ, 0 < m → 0 < n →
  coeff f m * coeff f n = ∑ d ∈ (m.gcd n).divisors,
    (d : ℂ) ^ (k-1) * coeff f (m*n/d^2)}

/-- The Mellin integral is the completed L-function in central-point-1/2
normalization. Its gamma factor has no zeros or poles in the critical strip. -/
def completed {k : ℕ} (f : Eigenform k) (s : ℂ) : ℂ :=
  ∫ y : ℝ in Ioi 0,
    (if hy : 0 < y then f.val ⟨(y : ℂ)*Complex.I, by simpa using hy⟩ else 0) *
    (y : ℂ) ^ (s + ((k : ℂ)-1)/2 - 1)

/-- Rankin–Selberg's identity expresses L(1,sym² f) as ζ(2) times the
residue at one of the squared, normalized Fourier coefficient series. -/
def symSquareOne {k : ℕ} (f : Eigenform k) : ℝ :=
  (Real.pi^2 / 6) * limUnder (𝓝[>] (1 : ℝ)) (fun s =>
    (s-1) * ∑' j : ℕ, ‖coeff f.val (j+1)‖^2 /
      ((j : ℝ)+1) ^ (s + (k : ℝ)-1))

def grh : Prop :=
  (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) ∧
  (∀ (k : ℕ) (f : Eigenform k) (s : ℂ), 0 < s.re → s.re < 1 →
    completed f s = 0 → s.re = 1/2)

def multiplicity {k : ℕ} (f : Eigenform k) (t : ℝ) : ℕ :=
  analyticOrderNatAt (completed f) (1/2 + Complex.I * (t : ℂ))

/-- A zero counted with multiplicity. At opposite nonzero heights the copy
indices match. At height zero the order is reversed, leaving the middle
copy fixed when the vanishing order is odd. -/
abbrev ZeroCopy {k : ℕ} (f : Eigenform k) := (t : ℝ) × Fin (multiplicity f t)

def opposite {k : ℕ} {f : Eigenform k} (u v : ZeroCopy f) : Prop :=
  v.1 = -u.1 ∧ (if u.1 = 0 then u.2.val + v.2.val + 1 = multiplicity f 0
    else u.2.val = v.2.val)

def level {k n : ℕ} (f : Eigenform k) (φ : SchwartzMap ℝ ℝ) : ℝ :=
  ∑' z : {z : Fin n → ZeroCopy f // ∀ i j, i ≠ j →
    z i ≠ z j ∧ ¬ opposite (z i) (z j)},
    ∏ i, φ ((Real.log (k : ℝ) / Real.pi) * (z.val i).1)

/-- The continuous determinant term for the even (+) and odd (−)
orthogonal ensembles. The sinc function takes its limiting value at zero. -/
def determinantTerm (n : ℕ) (sign : ℝ) (φ : SchwartzMap ℝ ℝ) : ℝ :=
  ∫ x : Fin n → ℝ, (∏ i, φ (x i)) * Matrix.det (Matrix.of fun i j : Fin n =>
    Real.sinc (Real.pi*(x i-x j)) + sign * Real.sinc (Real.pi*(x i+x j)))

/-- The delta masses in the odd ensemble give n identical integrals after
one coordinate is set to zero, since the test function is a tensor power. -/
def orthogonal (n : ℕ) (φ : SchwartzMap ℝ ℝ) : ℝ :=
  (determinantTerm n 1 φ + determinantTerm n (-1) φ +
    n * φ 0 * determinantTerm (n-1) (-1) φ) / 2

def agrees (n : ℕ) (φ : SchwartzMap ℝ ℝ) : Prop :=
  Tendsto (fun K : ℕ => (∑ k ∈ Finset.Icc 2 K,
    (4 * Real.pi^2 / ((k : ℝ)-1)) *
    ∑' f : Eigenform k, level (n := n) f φ / symSquareOne f) / (K : ℝ))
    atTop (𝓝 (orthogonal n φ))

def fourier (φ : SchwartzMap ℝ ℝ) (u : ℝ) : ℂ :=
  ∫ t : ℝ, (φ t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (t*u : ℝ))

theorem main : grh → ∀ (n : ℕ), 0 < n → ∀ α A : ℝ,
    1/2 ≤ α → α ≤ 3/4 → 0 ≤ A → cancellation n α A →
    ∀ φ : SchwartzMap ℝ ℝ, (∀ x, φ (-x) = φ x) →
    let σ := min (5/2) (2 + (6-8*α)/(2*(n : ℝ)-1+2*A+4*α)) / n
    tsupport (fourier φ) ⊆ Ioo (-σ) σ → agrees n φ := by
  sorry

end
end OMA.S_arxiv_2305_15293
