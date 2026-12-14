import Mathlib

namespace OMA.S_mo_441695

open scoped BigOperators

abbrev Ambient (n : ℕ) := Fin n → ℝ

abbrev Character (n : ℕ) := Fin n → ℤ

def pairing {n : ℕ} (a x : Ambient n) : ℝ :=
  ∑ j, a j * x j

def IsRationalCone {n : ℕ} (C : Set (Ambient n)) : Prop :=
  ∃ G : Finset (Character n),
    C = {x | ∃ w : Character n → ℝ, (∀ g ∈ G, 0 ≤ w g) ∧
      x = ∑ g ∈ G, w g • (fun j => (g j : ℝ))}

def IsFace {n : ℕ} (C D : Set (Ambient n)) : Prop :=
  ∃ a : Ambient n, (∀ x ∈ C, 0 ≤ pairing a x) ∧
    D = {x ∈ C | pairing a x = 0}

structure Subdivision (n : ℕ) where
  size : ℕ
  cone : Fin size → Set (Ambient n)
  distinct : Function.Injective cone
  rational : ∀ i, IsRationalCone (cone i)
  faces : ∀ i D, IsFace (cone i) D → ∃ j, cone j = D
  intersections : ∀ i j, IsFace (cone i) (cone i ∩ cone j)
  support : (⋃ i, cone i) = {x | ∀ j, 0 ≤ x j}

def Refines {n : ℕ} (T S : Subdivision n) : Prop :=
  ∀ i, ∃ j, T.cone i ⊆ S.cone j

def commonCone {n : ℕ} (S : Subdivision n) (s : Finset (Fin S.size)) :
    Set (Ambient n) :=
  {x | ∀ a ∈ s, x ∈ S.cone a}

def inDual {n : ℕ} (m : Character n) (C : Set (Ambient n)) : Prop :=
  ∀ x ∈ C, 0 ≤ pairing (fun j => (m j : ℝ)) x

def coordinate {n : ℕ} (i : Fin n) : Character n :=
  fun j => if j = i then 1 else 0

def survives {n : ℕ} (m : Character n) (C : Set (Ambient n)) : Prop :=
  inDual m C ∧ ∀ i, ¬ inDual (m - coordinate i) C

def IsCochain {n : ℕ} {k : Type*} [Field k] (S : Subdivision n)
    (m : Character n) (q : ℕ) (c : Finset (Fin S.size) → k) : Prop :=
  ∀ s, ¬ (s.card = q + 1 ∧ survives m (commonCone S s)) → c s = 0

noncomputable def coboundary {n : ℕ} {k : Type*} [Field k] (S : Subdivision n)
    (m : Character n) (q : ℕ) (c : Finset (Fin S.size) → k) :
    Finset (Fin S.size) → k := by
  classical
  exact fun s =>
    if s.card = q + 2 ∧ survives m (commonCone S s) then
      ∑ a ∈ s, (-1 : k) ^ (s.filter (fun b => b < a)).card * c (s.erase a)
    else 0

def HigherCohomologyVanishes {n : ℕ} (k : Type*) [Field k] (S : Subdivision n) :
    Prop :=
  ∀ (m : Character n) (q : ℕ) (c : Finset (Fin S.size) → k),
    IsCochain S m (q + 1) c →
    coboundary S m (q + 1) c = 0 →
    ∃ b : Finset (Fin S.size) → k, IsCochain S m q b ∧ coboundary S m q b = c

/--
Leo Herr, https://mathoverflow.net/questions/441695

Every subdivision of the fan of affine n-space admits a refinement for which
the scheme-theoretic fiber over the origin has vanishing higher structure-sheaf
cohomology. The existential quantifier is from the sentence saying that the
asker only needs vanishing after refining the subdivision.

The first paragraph supplies the standard orthant in the lattice ℤⁿ. Its
subdivisions are finite rational polyhedral fans with this support, and
refinements use cone containment in the same lattice. We use an arbitrary
base field for affine space and allow all natural dimensions. The sentence
that the components may be nonreduced calls for the scheme-theoretic fiber.
On the affine chart of a cone C its ring is the dual-monoid algebra over the
base field modulo the coordinate monomials. This quotient keeps the weight m
exactly when m lies in the dual monoid and no m minus a coordinate character
lies in it.

The affine charts of all cones form a finite cover with affine intersections
given by common cones. The Čech complex of this cover computes structure-sheaf
cohomology and splits as a direct sum over character weights. The code uses
these weight spaces, with zero entries for weights missing on an intersection
and the alternating restriction map ordered by the chart indices. The
question's higher degrees are represented by q + 1.

As numerical controls, we computed the ranks of the weightwise Čech
differentials over 𝔽₂ and 𝔽₃ for character coordinates from −4 through 4.
The fans tested were the orthants in dimensions zero, one, and two, the
ordinary blowup in dimension two, and its refinement with successive rays
(1,0), (1,1), (2,3), (1,2), (0,1). The computed cohomology dimensions
agreed with those of a point for the orthants and with those of the
projective line for the ordinary blowup. All higher groups tested also
vanished for the last refinement.
On the ray (2,3) the weight (−1,1) survived and its square weight (−2,2)
was killed, checking that the quotient retains nilpotents.

Not stated here: vanishing on a prescribed unrefined fan is outside the
refinement version. The observations on global sections and other closed
subschemes are background to the higher-cohomology question.

The refinement version follows from Theorem A.1 of
https://doi.org/10.1112/blms.70204 by taking a common refinement with the
fan of the blowup of the origin.
-/
theorem main :
    ∀ (k : Type*) [Field k] (n : ℕ) (S : Subdivision n),
      ∃ T : Subdivision n, Refines T S ∧ HigherCohomologyVanishes k T := by
  sorry

end OMA.S_mo_441695
