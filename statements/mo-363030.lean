import Mathlib
/-! # Bounds for associated Legendre polynomials
Source: https://mathoverflow.net/questions/363030
-/
namespace OMA.S_mo_363030
noncomputable section
/-- Unsigned monomial coefficient after differentiating the Rodrigues expansion `q` times. -/
def c (n q j : ℕ) : ℝ := (Nat.factorial (2*n-2*j) : ℝ) / ((2:ℝ)^n * (Nat.factorial j : ℝ) * (Nat.factorial (n-j) : ℝ) * (Nat.factorial (n-q-2*j) : ℝ))

def normFactor (n q : ℕ) : ℝ := Real.sqrt ((Nat.factorial (n-q) : ℝ) / (Nat.factorial (n+q) : ℝ))

/-- Normalized Ferrers function in finite monomial form. For negative order the factorial ratio in the order reversal formula combines with the reversed normalization, cancelling the Condon–Shortley sign. -/
def L (n : ℕ) (m : ℤ) (x : ℝ) : ℝ :=
  let q := m.natAbs
  (if m < 0 then 1 else (-1:ℝ)^q) * (normFactor n q * Real.sqrt ((1-x^2)^q)) *
    ∑ j ∈ Finset.range ((n-q)/2+1), (-1:ℝ)^j * c n q j * x^(n-q-2*j)

theorem main : ∀ (n : ℕ) (m : ℤ) (x : ℝ), m.natAbs ≤ n → 0 ≤ x → x ≤ 1 →
  |L n m x| ≤ normFactor n m.natAbs * Real.sqrt ((1-x^2)^m.natAbs) *
    ∑ j ∈ Finset.range ((n-m.natAbs)/2+1), c n m.natAbs j := by sorry
end
end OMA.S_mo_363030
