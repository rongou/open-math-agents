import Mathlib

/-!
# The formula for the transverse slice at the zero matrix in type A

Source: https://mathoverflow.net/questions/83841
Mirković–Vybornov, arXiv:0712.4160, Sections 4.4.3–4.4.4 and equation (33).

For the partitions (1,1) and (2,0), the base lattice is
(t^{-1} mathbb C[[t]]^2). Its quotient by the standard lattice is identified
with (mathbb C^2) by the coefficient of (t^{-1}). The operator inside the
power in (33) is induced on this quotient. Its (t) part vanishes there. Thus
the graph representative over (t^{-1}u) is (t^{-1}u+t^{-2}Au), and the
resulting lattice is the image of the base lattice under (I+t^{-1}A).
We also check the literal ambient interpretation that led to the question.
-/

namespace OMA.S_mo_83841

abbrev V := Fin 2 → ℂ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev K := LaurentSeries ℂ
abbrev W := Fin 2 → K

def coeffVec (x : W) (n : ℤ) : V := fun i => (x i).coeff n

noncomputable def monomial (n : ℤ) (u : V) : W := fun i => HahnSeries.single n (u i)

noncomputable def shift (n : ℤ) (x : W) : W :=
  fun i => HahnSeries.single n 1 * x i

/-- A constant complex matrix acting on the ambient Laurent vectors. -/
noncomputable def act (A : Mat) (x : W) : W :=
  (A.map (HahnSeries.C : ℂ →+* K)).mulVec x

/-- The negative polynomial loop with constant term the identity. -/
noncomputable def loop (A : Mat) (x : W) : W :=
  x + shift (-1) (act A x)

def standardLattice : Set W := {x | ∀ n : ℤ, n < 0 → coeffVec x n = 0}

/-- The base lattice for the partition (1,1). -/
def baseLattice : Set W := {x | ∀ n : ℤ, n < -1 → coeffVec x n = 0}

/-- The sum of the standard lattice and the lifted representatives of the graph. -/
def graphLattice (A : Mat) : Set W :=
  {x | ∃ (u : V) (w : W), w ∈ standardLattice ∧
    x = w + monomial (-1) u + monomial (-2) (A.mulVec u)}

/-- Multiplication by (t) on the quotient, in the (t^{-1}) coordinates. -/
noncomputable def quotientT (u : V) : V :=
  coeffVec (shift 1 (monomial (-1) u)) (-1)

/-- The (k+1)-st graph term of (33), using the operator on the quotient. -/
noncomputable def graphTerm (A : Mat) (k : ℕ) (u : V) : W :=
  monomial (-(k : ℤ) - 2) ((A * A ^ k).mulVec u)

/-- The power of (t+A) used by the literal ambient interpretation. -/
noncomputable def ambientPower (A : Mat) (x : W) : ℕ → W
  | 0 => x
  | k + 1 => shift 1 (ambientPower A x k) + act A (ambientPower A x k)

/-- The (k+1)-st term if the operator in (33) is evaluated on ambient Laurent vectors. -/
noncomputable def ambientTerm (A : Mat) (k : ℕ) (x : W) : W :=
  shift (-(k : ℤ) - 1) (act A (ambientPower A x k))

theorem main :
    standardLattice = Set.range (fun y : Fin 2 → PowerSeries ℂ => fun i => (y i : K)) ∧
    baseLattice = Set.range
      (fun y : Fin 2 → PowerSeries ℂ => shift (-1) (fun i => (y i : K))) ∧
    (∀ x ∈ baseLattice, ∀ u : V,
      x - monomial (-1) u ∈ standardLattice ↔ coeffVec x (-1) = u) ∧
    (∀ u : V, monomial (-1) u ∈ baseLattice ∧ coeffVec (monomial (-1) u) (-1) = u) ∧
    (∀ x ∈ baseLattice, shift 1 x ∈ standardLattice) ∧
    (∀ u, quotientT u = 0) ∧
    (∀ A : Mat, IsNilpotent A →
      graphLattice A = loop A '' baseLattice ∧
      (∀ x, loop A x =
        ((1 : Matrix (Fin 2) (Fin 2) K) +
          (HahnSeries.single (-1) 1 : K) • (A.map (HahnSeries.C : ℂ →+* K))).mulVec x) ∧
      (∀ x, loop (-A) (loop A x) = x ∧ loop A (loop (-A) x) = x) ∧
      (∀ x, x ∈ graphLattice A ↔
        (∀ n : ℤ, n < -2 → coeffVec x n = 0) ∧
          coeffVec x (-2) = A.mulVec (coeffVec x (-1))) ∧
      (∀ x ∈ graphLattice A,
        shift 1 x ∈ graphLattice A ∧
          coeffVec (shift 1 x) (-1) = A.mulVec (coeffVec x (-1))) ∧
      (∀ u, graphTerm A 0 u = monomial (-2) (A.mulVec u) ∧
        ∀ k : ℕ, graphTerm A (k + 1) u = 0) ∧
      (∀ k x, ambientTerm A k x = shift (-1) (act A x)) ∧
      (∀ (u : V) (i : Fin 2), A.mulVec u i ≠ 0 →
        ¬ Summable (fun k : ℕ => (ambientTerm A k (monomial 0 u) i).coeff (-1)))) :=
  by sorry

end OMA.S_mo_83841
