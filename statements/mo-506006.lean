import Mathlib

/-!
# Deformation of abelian scheme

Source: https://mathoverflow.net/questions/506006
Asker: HCheng

Every smooth scheme over the length-two Witt vectors of a perfect field of
positive characteristic whose special fiber is isomorphic to an abelian variety
over the field admits the structure of an abelian scheme over the Witt vectors.

The opening sentence supplies the perfect field of prime characteristic and the
abelian variety, expressed as an abelian scheme over the field. The notation
`W₂(k)` in the next sentence denotes the length-two p-typical Witt vectors.
The displayed base-change isomorphism there and the phrase lifting A/k in the
second paragraph give the special fiber along the first Witt coordinate and the
isomorphism in the category of schemes over k. The second paragraph supplies
smoothness over the Witt vectors and asks for an abelian scheme structure.
An abelian scheme is a smooth proper commutative group scheme with geometrically
connected fibers, expressed using group objects in the category of schemes over
the base. The special-fiber isomorphism and conclusion are stated at the level
of underlying schemes and existence of group structure, respectively.

Not stated here: unobstructedness and the dimension of the deformation space
are background for the question. Formal smoothness is a proposed proof method.

Controls: for k = 𝔽₂, 𝔽₃, and 𝔽₅, enumerated both Witt coordinates and checked
addition and multiplication against arithmetic modulo p² under the map
(a, b) ↦ aᵖ + pb, using integer representatives. The first coordinate matched
reduction modulo p for every vector.
-/

namespace OMA.S_mo_506006

open AlgebraicGeometry CategoryTheory

noncomputable def wittResidue (p : ℕ) (k : Type*) [CommRing k] [Fact p.Prime] :
    TruncatedWittVector p 2 k →+* k where
  toFun x := x.coeff 0
  map_zero' := TruncatedWittVector.coeff_zero p 2 k 0
  map_one' := by
    rw [← (WittVector.truncate (p := p) (R := k) 2).map_one, WittVector.coeff_truncate]
    exact (WittVector.constantCoeff (p := p) (R := k)).map_one
  map_add' x y := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 2 k x
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 k y
    rw [← map_add]
    simp only [WittVector.coeff_truncate]
    exact (WittVector.constantCoeff (p := p) (R := k)).map_add x y
  map_mul' x y := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 2 k x
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 k y
    rw [← map_mul]
    simp only [WittVector.coeff_truncate]
    exact (WittVector.constantCoeff (p := p) (R := k)).map_mul x y

def IsAbelianScheme {S : Scheme} (X : Over S) : Prop :=
  Smooth X.hom ∧ IsProper X.hom ∧ GeometricallyConnected X.hom ∧
    ∃ group : GrpObj X, letI := group; IsCommMonObj X

universe u

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectField k]
      (A : Over (Spec (.of k))) (X : Over (Spec (.of (TruncatedWittVector p 2 k)))),
      IsAbelianScheme A → Smooth X.hom →
      Nonempty ((Over.pullback (Spec.map (CommRingCat.ofHom (wittResidue p k)))).obj X ≅ A) →
      IsAbelianScheme X := by
  sorry

end OMA.S_mo_506006
