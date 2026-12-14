import Mathlib

/-! # Tropical abelian variety as a limit
https://mathoverflow.net/questions/362581

Use a basis of the integral structure, so that it is the coordinate integer
lattice. In additive complex coordinates (real part, imaginary part), the
periods are the real tropical periods together with imaginary periods scaled
by ε. Rotation is multiplication by i. We exhibit the Riemann form and give
a uniform quotient-distance estimate in the coordinate maximum norm, stated
using representatives (so no choice of fundamental domain is needed).
-/
namespace OMA.S_mo_362581

abbrev V (g : ℕ) := Fin g → ℝ
abbrev CSpace (g : ℕ) := V g × V g

def integral {g : ℕ} (z : Fin g → ℤ) : V g := fun i => z i

def periods {g : ℕ} (b : Module.Basis (Fin g) ℝ (V g)) (ε : ℝ) : Set (CSpace g) :=
  {p | ∃ m n : Fin g → ℤ, p = (∑ i, (m i : ℝ) • b i, ε • integral n)}

def rot {g : ℕ} (p : CSpace g) : CSpace g := (-p.2, p.1)

noncomputable def riemann {g : ℕ} (Q : V g →ₗ[ℝ] V g →ₗ[ℝ] ℝ) (ε : ℝ) (p q : CSpace g) : ℝ :=
  (Q p.1 q.2 - Q q.1 p.2) / ε

theorem main : ∀ (g : ℕ), 0 < g → ∀ (b : Module.Basis (Fin g) ℝ (V g))
    (Q : V g →ₗ[ℝ] V g →ₗ[ℝ] ℝ),
    (∀ x y, Q x y = Q y x) → (∀ x ≠ 0, 0 < Q x x) →
    (∀ (m n : Fin g → ℤ), ∃ k : ℤ, Q (∑ i, (m i : ℝ) • b i) (integral n) = k) →
    ∀ ε : ℝ, 0 < ε →
    (∀ p ∈ periods b ε, ∀ q ∈ periods b ε, ∃ k : ℤ, riemann Q ε p q = k) ∧
    (∀ p q, riemann Q ε (rot p) (rot q) = riemann Q ε p q) ∧
    (∀ p : CSpace g, p ≠ 0 → 0 < riemann Q ε p (rot p)) ∧
    (∀ p q : CSpace g, ∀ r : ℝ,
      ( (∃ l ∈ periods b ε, ‖p - q - l‖ ≤ r) →
        ∃ m : Fin g → ℤ, ‖p.1 - q.1 - ∑ i, (m i : ℝ) • b i‖ ≤ r ) ∧
      ( (∃ m : Fin g → ℤ, ‖p.1 - q.1 - ∑ i, (m i : ℝ) • b i‖ ≤ r) →
        ∃ l ∈ periods b ε, ‖p - q - l‖ ≤ max r ε )) := by sorry
end OMA.S_mo_362581
