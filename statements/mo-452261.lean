import Mathlib

/-!
# How to describe a concrete generator of the reduced K₀ of ℤ[C₂₃]

Source: https://mathoverflow.net/questions/452261
Credit: @bufoproover

For prime p, Milnor identifies the K₀ of the integral group ring of the cyclic
group Cₚ with the K₀ of ℤ[ζₚ], where ζₚ is a primitive p-th root of unity. The
reduced group is identified with the cyclotomic ideal class group. The first
prime with a nontrivial class group is 23, where the class group is ℤ/3.
The source asks for a concrete idempotent matrix over ℤ[C₂₃] representing a
generator of that summand, and for a general way to turn computed cyclotomic
ideal classes into corresponding idempotent matrices.

Fix a generator t of Cₚ and use ℤ[X]/(X^p − 1) for its group ring, with X
representing t. Use ℤ[X]/(Φₚ) for ℤ[ζₚ]. Specialization sends the class of
each polynomial in the first quotient to its class in the second. Matrices
act on column vectors and an idempotent represents the reduced class of its
image. Two such classes agree exactly when their images become isomorphic
after adding finite free modules, with independent free ranks on the two
sides. Rectangular matrices that restrict to inverse maps certify this
isomorphism. In the stated ℤ/3-summand, a generator is a nonzero class whose
threefold sum is zero.

The concrete matrix below has rows and columns indexed by 0 and 1. Its
exponents for N range from 0 through 22. Those for W and V are respectively
the nonzero quadratic residues and nonresidues modulo 23, represented in
1 through 22, with a separate constant 1 in each sum.

For the general construction, take a computed class in the form of a nonzero
integral ideal given by a finite list of generators a indexed by Fin m.
A certificate uses a common nonzero denominator d and numerators b for a
dual family. The equations ∑ aᵢbᵢ = d and d Qᵢⱼ = bᵢaⱼ make Q a projector
with image isomorphic to the given ideal. The output is a finite square
matrix of integer polynomials, taken modulo X^p − 1. It must be idempotent,
and its specialization must have the same reduced class as Q. This gives
a uniform search: enumerate the matrix sizes, free ranks, and polynomial
representatives of the certificate entries in increasing bounds on sizes,
degrees, and absolute coefficients. Check the equations by reduction
modulo the two monic polynomials and return the first certified matrix.
The general clause asserts that this search succeeds for every prime p and
every such ideal input.
-/

namespace OMA.S_mo_452261

open scoped BigOperators

noncomputable def cyclicRelation (p : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ p - 1

abbrev CyclicRing (p : ℕ) :=
  AdjoinRoot (cyclicRelation p)

abbrev CyclotomicRing (p : ℕ) :=
  AdjoinRoot (Polynomial.cyclotomic p ℤ)

def SameReducedClass {R : Type} [CommRing R]
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : Matrix ι ι R) (Q : Matrix κ κ R) : Prop :=
  ∃ r s : ℕ,
    let P₁ := Matrix.fromBlocks P (0 : Matrix ι (Fin r) R) 0 1
    let Q₁ := Matrix.fromBlocks Q (0 : Matrix κ (Fin s) R) 0 1
    ∃ (U : Matrix (ι ⊕ Fin r) (κ ⊕ Fin s) R)
      (V : Matrix (κ ⊕ Fin s) (ι ⊕ Fin r) R),
      U * V = P₁ ∧ V * U = Q₁ ∧ P₁ * U = U ∧ Q₁ * V = V

noncomputable def generatorMatrix : Matrix (Fin 2) (Fin 2) (CyclicRing 23) :=
  let t : CyclicRing 23 := AdjoinRoot.root (cyclicRelation 23)
  let N := ∑ i ∈ Finset.range 23, t ^ i
  let W := 1 + (∑ i ∈ ({1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18} : Finset ℕ), t ^ i)
  let V := 1 + (∑ i ∈ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℕ), t ^ i)
  Matrix.of fun i j =>
    if i = 0 then
      if j = 0 then 4 else 2 * W - N
    else
      if j = 0 then -V else -3

theorem main :
    (generatorMatrix * generatorMatrix = generatorMatrix ∧
      ¬ SameReducedClass generatorMatrix
        (0 : Matrix (Fin 0) (Fin 0) (CyclicRing 23)) ∧
      SameReducedClass (Matrix.blockDiagonal (fun _ : Fin 3 => generatorMatrix))
        (0 : Matrix (Fin 0) (Fin 0) (CyclicRing 23))) ∧
    (∀ (p : ℕ), p.Prime →
      ∀ (m : ℕ) (a : Fin m → CyclotomicRing p),
        Ideal.span (Set.range a) ≠ ⊥ →
        ∃ (d : CyclotomicRing p) (b : Fin m → CyclotomicRing p)
          (Q : Matrix (Fin m) (Fin m) (CyclotomicRing p))
          (n : ℕ) (M : Matrix (Fin n) (Fin n) (Polynomial ℤ)),
          let E := M.map (AdjoinRoot.mk (cyclicRelation p))
          let Eζ := M.map (AdjoinRoot.mk (Polynomial.cyclotomic p ℤ))
          d ≠ 0 ∧ (∑ i, a i * b i) = d ∧
            (∀ i j, d * Q i j = b i * a j) ∧
            Q * Q = Q ∧ E * E = E ∧ SameReducedClass Eζ Q) := by
  sorry

end OMA.S_mo_452261
