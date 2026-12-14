import Mathlib

/-! # Parallel frame for marginally trapped bi-harmonic surfaces in ℝ⁴₂
https://mathoverflow.net/questions/292826

Local null coordinates: the induced metric is 2 m dx dy, so the scalar
Laplacian is (2/m) ∂x∂y and flatness is m m_xy = m_x m_y.
The ambient pairing is written in split (Witt) coordinates.
-/
namespace OMA.S_mo_292826
abbrev P := ℝ × ℝ
abbrev V := Fin 4 → ℝ
def pair (a b : V) : ℝ := a 0*b 2 + a 1*b 3 + a 2*b 0 + a 3*b 1
noncomputable def X (f : P → ℝ) (p : P) := deriv (fun x => f (x,p.2)) p.1
noncomputable def Y (f : P → ℝ) (p : P) := deriv (fun y => f (p.1,y)) p.2
noncomputable def fx (F : P → V) (p : P) : V := fun i => X (fun q => F q i) p
noncomputable def fy (F : P → V) (p : P) : V := fun i => Y (fun q => F q i) p
noncomputable def m (F : P → V) (p : P) := pair (fx F p) (fy F p)
noncomputable def H (F : P → V) (p : P) : V := fun i => X (Y (fun q => F q i)) p / m F p

theorem main : ∀ (U : Set P) (F : P → V), IsOpen U → ContDiffOn ℝ ⊤ F U →
  (∀ p ∈ U, pair (fx F p) (fx F p) = 0 ∧ pair (fy F p) (fy F p) = 0 ∧ m F p ≠ 0) →
  (∀ p ∈ U, H F p ≠ 0 ∧ pair (H F p) (H F p) = 0) →
  (∀ p ∈ U, ∀ i, X (Y (fun q => H F q i)) p = 0) →
  ∀ p ∈ U, m F p * X (Y (m F)) p = X (m F) p * Y (m F) p := by sorry
end OMA.S_mo_292826
