import Mathlib

/-!
# Log canonical centers of toric varieties

MathOverflow 352924, asked by Flyingpanda.
https://mathoverflow.net/questions/352924

Q1 asks whether each log canonical center of a toric variety with its toric
boundary is an irreducible component of an intersection of boundary divisors.

In the sentence ‘Let (X,B) be a toric variety’, B denotes the reduced complement
of the dense torus, as in the definition of a toric local model in Section 1 of
Kawamata, cited in Q2. The reference works over the complex numbers.
https://arxiv.org/abs/1008.1489

The fan describes the toric variety in a basis of its cocharacter lattice.
For the full toric boundary the log discrepancy of every toric prime divisor
over X is zero. In the toric resolution mentioned in Q1, the log canonical
centers are precisely the closures of the images of such divisors. Indeed, on a
smooth toric resolution the crepant boundary is the full simple normal crossings
boundary. Its log canonical centers are the closed strata, and further toric
subdivisions realize these strata as centers of toric prime divisors.
Equivalently, a center is represented by a nonzero lattice point in a cone
outside all its proper faces. The ray of the point can be inserted in a
subdivision, and the primitive point on that ray determines the same center.
See also Fujino, Proposition 5.1.
https://arxiv.org/abs/0707.3178

In ‘an irreducible component of an intersection locus’, the intersection is
set-theoretic. Orbit-closure inclusion reverses cone inclusion, so components of
an intersection of boundary divisors are indexed by the minimal fan cones
containing their rays. A nonempty collection of divisors suffices since each
center is proper.
https://arxiv.org/abs/2611.16068 (Appendix A)

Numerical checks used the first quadrant and the nonsimplicial cone
z ≥ |x| + |y| with the fans of their faces. The check enumerated active facet
inequalities at nonzero lattice points in the box from −4 to 4 in each
coordinate and compared the minimal containing cones for each nonempty ray
subset with the expected faces. The divisor intersections recovered all three
and all nine nonzero faces, respectively.

Not stated here: Q2(1) concerns toroidal varieties and Q2(2) asks for a comparison
between quasi-smoothness and divisorial log terminal singularities.
-/

namespace OMA.S_mo_352924

abbrev Cone (n : ℕ) := PointedCone ℝ (Fin n → ℝ)

def latticeVector {n : ℕ} (v : Fin n → ℤ) : Fin n → ℝ :=
  fun i => (v i : ℝ)

structure ToricFan (n : ℕ) where
  cones : Finset (Cone n)
  zero_mem : ⊥ ∈ cones
  integral_generators : ∀ σ ∈ cones, ∃ generators : Finset (Fin n → ℤ),
    σ = PointedCone.hull ℝ (latticeVector '' (generators : Set (Fin n → ℤ)))
  strongly_convex : ∀ σ ∈ cones, ∀ v ∈ σ, -v ∈ σ → v = 0
  faces_mem : ∀ {τ σ}, σ ∈ cones → PointedCone.IsFaceOf τ σ → τ ∈ cones
  common_face : ∀ {σ τ}, σ ∈ cones → τ ∈ cones → PointedCone.IsFaceOf (σ ⊓ τ) σ

/-- The orbit closure indexed by this cone is the center of a toric divisor
of log discrepancy zero for the full boundary. -/
def IsLogCanonicalCenter {n : ℕ} (fan : ToricFan n) (σ : Cone n) : Prop :=
  σ ∈ fan.cones ∧
    ∃ v : Fin n → ℤ, v ≠ 0 ∧ latticeVector v ∈ σ ∧
      ∀ τ ∈ fan.cones, τ < σ → latticeVector v ∉ τ

/-- A fan ray indexes a prime divisor in the reduced toric boundary. -/
def IsBoundaryDivisor {n : ℕ} (fan : ToricFan n) (ρ : Cone n) : Prop :=
  ρ ∈ fan.cones ∧ ∃ v : Fin n → ℝ, v ≠ 0 ∧ ρ = PointedCone.hull ℝ {v}

/-- The orbit closure of σ is an irreducible component of the corresponding
intersection of boundary divisors. -/
def IsIntersectionComponent {n : ℕ} (fan : ToricFan n)
    (divisors : Finset (Cone n)) (σ : Cone n) : Prop :=
  σ ∈ fan.cones ∧
    (∀ ρ ∈ divisors, ρ ≤ σ) ∧
      ∀ τ ∈ fan.cones, τ ≤ σ → (∀ ρ ∈ divisors, ρ ≤ τ) → τ = σ

theorem main : ∀ (n : ℕ) (fan : ToricFan n) (σ : Cone n),
    IsLogCanonicalCenter fan σ →
    ∃ divisors : Finset (Cone n), divisors.Nonempty ∧
      (∀ ρ ∈ divisors, IsBoundaryDivisor fan ρ) ∧
      IsIntersectionComponent fan divisors σ := by
  sorry

end OMA.S_mo_352924
