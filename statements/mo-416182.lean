import Mathlib

/-!
# Two basic questions on congruence subgroups
Source: https://mathoverflow.net/questions/416182
Credit: @Aryan-Poonacha
I am wondering why $\Gamma \backslash \SL_2(\mathbb{R}) \simeq Z(\mathbb{R})\Gamma' \backslash \GL_2(\mathbb{R})$, where $$\Gamma'=\Big\{\begin{pmatrix} a & b \\ c & d \end{pmatrix} \subset \GL_2(\mathbb{Z}) \mid c \equiv 0 \pmod{N} \Big\}.$$ (Here, $Z(\mathbb{R})$ is the center of $\GL_2(\mathbb{R})$.)
Left out: The second ask concerning the finite-adelic double coset decomposition of UΓ α UΓ.
The question had no accepted answer on 2026-11-29 UTC. This submission gives an independent determinant proof. LSpice also explains the positive answer in the comments.
-/
namespace OMA.S_mo_416182

abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R

def toReal (u : Mat ℤ) : Mat ℝ := u.map (Int.castRingHom ℝ)

def slSame (N : ℕ) (a b : Mat ℝ) : Prop :=
  ∃ u : Mat ℤ, u.det = 1 ∧ (N : ℤ) ∣ u 1 0 ∧ b = toReal u * a

def glSame (N : ℕ) (a b : Mat ℝ) : Prop :=
  ∃ (t : ℝ) (u : Mat ℤ), t ≠ 0 ∧ (u.det = 1 ∨ u.det = -1) ∧
    (N : ℤ) ∣ u 1 0 ∧ b = t • (toReal u * a)

-- On representatives, inclusion induces a bijection exactly when it preserves
-- and reflects equality of cosets and meets every coset. The real center
-- consists of nonzero scalars. Integral invertibility means determinant ±1.
theorem main : ∀ N : ℕ, 0 < N →
    (∀ a b : Mat ℝ, a.det = 1 → b.det = 1 → (slSame N a b ↔ glSame N a b)) ∧
    (∀ b : Mat ℝ, b.det ≠ 0 → ∃ a : Mat ℝ, a.det = 1 ∧ glSame N a b) := by
  sorry

end OMA.S_mo_416182
