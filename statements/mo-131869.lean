import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# MathOverflow 131869: Global sections of structure sheaf on the toric Calabi-Yau

Source: https://mathoverflow.net/questions/131869
Title: global sections of structure sheaf on the toric Calabi-Yau

Let P be a lattice polytope lying in N x {1} subseteq Z^d x Z, let sigma = Cone(P),
and let X_sigma = Spec k[sigma^v cap M] be the corresponding affine Gorenstein toric variety.
Following the answer, computing a generators-and-relations presentation of the ring of global
sections Gamma(X_sigma, O_{X_sigma}) = k[sigma^v cap M] reduces to:
1. Finding a Hilbert basis H = {h_1, ..., h_m} of the dual cone lattice semigroup
   S_sigma = sigma^v cap M (an AddSubmonoid of M = Z^(d+1)).
2. Forming the surjective ring homomorphism
      phi_H : k[x_1, ..., x_m] -> k[sigma^v cap M],  x_i |-> x^{h_i}
   whose kernel is the toric binomial ideal
      I_H = (x^u - x^v | u, v in N^m, H * (u - v) = 0),
   yielding the presentation k[x_1, ..., x_m] / I_H ~= k[sigma^v cap M].

We formalize:
- The lattice polytope in N x {1}, its dual cone lattice semigroup as a Mathlib AddSubmonoid,
  and the ring of global sections as AddMonoidAlgebra k (dualConeSubmonoid P).
- The monomial evaluation homomorphism toricPresentationHom from MvPolynomial (Fin m) k
  to AddMonoidAlgebra k (dualConeSubmonoid P) and the binomial toricIdeal k H.
- The general theorem for any commutative ring k, any lattice polytope P, and any generating
  set H: phi_H sends X_i to single (H i) 1, phi_H is surjective, ker(phi_H) = toricIdeal k H,
  and MvPolynomial (Fin m) k / toricIdeal k H is ring-isomorphic to k[sigma^v cap M].
- The concrete toric Calabi-Yau 3-fold witness (the conifold, cone over the unit square
  {(0,0,1), (1,0,1), (0,1,1), (1,1,1)} in Z^2 x {1}): its 4-element minimal Hilbert basis
  {(1,0,0), (0,1,0), (-1,0,1), (0,-1,1)}, proof of generation and irreducibility, exact
  identification of toricIdeal k conifoldHilbert = Ideal.span {X 0 * X 2 - X 1 * X 3},
  and the resulting quotient ring presentation of its global sections.
-/

namespace OMA.S_mo_131869

/-- Standard integer pairing <m, v> on Z^(d + 1). -/
def dotProd {d : ℕ} (m v : Fin (d + 1) → ℤ) : ℤ :=
  ∑ i : Fin (d + 1), m i * v i

/-- A lattice polytope P lying in the affine hyperplane N x {1} subseteq Z^d x Z,
    specified by a nonempty finite list of lattice vertices whose last coordinate is 1. -/
structure LatticePolytope (d : ℕ) where
  verts : List (Fin (d + 1) → ℤ)
  nonempty : verts ≠ []
  height_one : ∀ v ∈ verts, v (Fin.last d) = 1

/-- The dual cone lattice semigroup S_sigma = sigma^v cap M as an additive submonoid of
    the dual lattice M = Z^(d + 1). -/
def dualConeSubmonoid {d : ℕ} (P : LatticePolytope d) : AddSubmonoid (Fin (d + 1) → ℤ) where
  carrier := { m | ∀ v ∈ P.verts, 0 ≤ dotProd m v }
  zero_mem' := by
    intro v _
    simp [dotProd]
  add_mem' := by
    intro a b ha hb v hv
    have hadd : dotProd (a + b) v = dotProd a v + dotProd b v := by
      simp [dotProd, add_mul, Finset.sum_add_distrib]
    rw [hadd]
    exact add_nonneg (ha v hv) (hb v hv)

/-- The additive monoid homomorphism N^m -> S_sigma sending an exponent vector u to
    the nonnegative integer linear combination sum_i u_i * H_i. -/
def hilbertMap {d m : ℕ} {P : LatticePolytope d}
    (H : Fin m → dualConeSubmonoid P) : (Fin m →₀ ℕ) →+ dualConeSubmonoid P where
  toFun := fun u => ∑ i : Fin m, u i • H i
  map_zero' := by simp
  map_add' := fun u v => by
    simp [add_smul, Finset.sum_add_distrib]

/-- H is a generating set of the dual cone semigroup S_sigma if hilbertMap H is surjective. -/
def IsGeneratingSet {d m : ℕ} {P : LatticePolytope d}
    (H : Fin m → dualConeSubmonoid P) : Prop :=
  Function.Surjective (hilbertMap H)

/-- An element s of a semigroup is irreducible if it is nonzero and cannot be written
    as a sum of two nonzero elements. -/
def IsIrreducible {d : ℕ} {P : LatticePolytope d} (s : dualConeSubmonoid P) : Prop :=
  s ≠ 0 ∧ ∀ a b : dualConeSubmonoid P, a + b = s → a = 0 ∨ b = 0

/-- H is a minimal Hilbert basis of S_sigma if it generates S_sigma and every element
    of H is irreducible in S_sigma. -/
def IsHilbertBasis {d m : ℕ} (P : LatticePolytope d)
    (H : Fin m → dualConeSubmonoid P) : Prop :=
  IsGeneratingSet H ∧ ∀ i : Fin m, IsIrreducible (H i)

/-- The ring homomorphism k[x_1, ..., x_m] -> k[sigma^v cap M] sending x_i to x^{H_i}. -/
noncomputable def toricPresentationHom (k : Type) [CommRing k] {d m : ℕ} {P : LatticePolytope d}
    (H : Fin m → dualConeSubmonoid P) :
    MvPolynomial (Fin m) k →+* AddMonoidAlgebra k (dualConeSubmonoid P) :=
  AddMonoidAlgebra.mapDomainRingHom k (hilbertMap H)

/-- The toric binomial ideal I_H = (x^u - x^v | u, v in N^m, H(u) = H(v)) in k[x_1, ..., x_m]. -/
noncomputable def toricIdeal (k : Type) [CommRing k] {d m : ℕ} {P : LatticePolytope d}
    (H : Fin m → dualConeSubmonoid P) : Ideal (MvPolynomial (Fin m) k) :=
  Ideal.span { p | ∃ u v : Fin m →₀ ℕ,
    hilbertMap H u = hilbertMap H v ∧
    p = MvPolynomial.monomial u (1 : k) - MvPolynomial.monomial v (1 : k) }

/-- Helper vector constructor in Z^3. -/
def vec3 (a b c : ℤ) : Fin 3 → ℤ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- The unit square lattice polytope in Z^2 x {1}, whose cone is the affine toric
    Calabi-Yau 3-fold (the conifold). -/
def conifoldPolytope : LatticePolytope 2 where
  verts := [vec3 0 0 1, vec3 1 0 1, vec3 0 1 1, vec3 1 1 1]
  nonempty := by simp
  height_one := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> rfl

/-- The 4-element minimal Hilbert basis of the conifold dual cone semigroup:
    h_0 = (1, 0, 0), h_1 = (0, 1, 0), h_2 = (-1, 0, 1), h_3 = (0, -1, 1). -/
def conifoldHilbert : Fin 4 → dualConeSubmonoid conifoldPolytope
  | ⟨0, _⟩ => ⟨vec3 1 0 0, by
      intro v hv
      simp only [conifoldPolytope, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> decide⟩
  | ⟨1, _⟩ => ⟨vec3 0 1 0, by
      intro v hv
      simp only [conifoldPolytope, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> decide⟩
  | ⟨2, _⟩ => ⟨vec3 (-1) 0 1, by
      intro v hv
      simp only [conifoldPolytope, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> decide⟩
  | ⟨3, _⟩ => ⟨vec3 0 (-1) 1, by
      intro v hv
      simp only [conifoldPolytope, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> decide⟩

/-- Main theorem (MO 131869):
    (1) General presentation theorem: for any commutative ring k, any lattice polytope
        P subseteq Z^d x {1}, and any family H : Fin m -> dualConeSubmonoid P:
        (a) toricPresentationHom k H sends MvPolynomial.X i to AddMonoidAlgebra.single (H i) 1;
        (b) RingHom.ker (toricPresentationHom k H) = toricIdeal k H;
        (c) if H is a generating set of dualConeSubmonoid P, then toricPresentationHom k H is
            surjective and induces a ring isomorphism
            MvPolynomial (Fin m) k / toricIdeal k H ~= AddMonoidAlgebra k (dualConeSubmonoid P).
    (2) Concrete toric Calabi-Yau 3-fold witness (the conifold):
        (a) conifoldHilbert is a minimal Hilbert basis of dualConeSubmonoid conifoldPolytope;
        (b) for every commutative ring k,
            toricIdeal k conifoldHilbert = Ideal.span {X 0 * X 2 - X 1 * X 3};
        (c) consequently, the ring of global sections k[sigma^v cap M] of the conifold is
            ring-isomorphic to k[x_0, x_1, x_2, x_3] / (x_0 * x_2 - x_1 * x_3). -/
theorem main :
    (∀ (k : Type) [CommRing k] (d m : ℕ) (P : LatticePolytope d)
        (H : Fin m → dualConeSubmonoid P),
      (∀ i : Fin m,
        toricPresentationHom k H (MvPolynomial.X i) = AddMonoidAlgebra.single (H i) (1 : k)) ∧
      RingHom.ker (toricPresentationHom k H) = toricIdeal k H ∧
      (IsGeneratingSet H →
        Function.Surjective (toricPresentationHom k H) ∧
        Nonempty (MvPolynomial (Fin m) k ⧸ toricIdeal k H ≃+*
          AddMonoidAlgebra k (dualConeSubmonoid P)))) ∧
    (IsHilbertBasis conifoldPolytope conifoldHilbert ∧
      ∀ (k : Type) [CommRing k],
        toricIdeal k conifoldHilbert =
          Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 2 -
            MvPolynomial.X 1 * MvPolynomial.X 3} : Set (MvPolynomial (Fin 4) k)) ∧
        Nonempty (MvPolynomial (Fin 4) k ⧸
          Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 2 -
            MvPolynomial.X 1 * MvPolynomial.X 3} : Set (MvPolynomial (Fin 4) k)) ≃+*
          AddMonoidAlgebra k (dualConeSubmonoid conifoldPolytope))) := by
  sorry

end OMA.S_mo_131869
