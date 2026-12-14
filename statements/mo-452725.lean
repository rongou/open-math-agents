import Mathlib

/-!
# Irreducible representations of UHFₙ

Source: https://mathoverflow.net/questions/452725
Asked by Lau. Credit: @evnsnclr.

Does every irreducible representation of the indicated infinite tensor product of
copies of Mₙ come, up to unitary equivalence, from a sequence of unit vectors in ℂⁿ?

The opening sentence specifies the tensor factors Mₙ, so n is a positive matrix size.
The scalar case n = 1 is included. The tensor sites are indexed from zero in Lean.
The sentence describing the finite initial tensor products gives the matrix stages:
stage k acts on the first k sites, with the next stage adjoining one identity
factor on the right. Stage zero consists of scalars.

The opening asks about representations of the C*-algebra on a Hilbert space.
A representation is encoded by its compatible unital *-representations on the
finite matrix stages. A nonzero irreducible representation of a unital algebra
is unital. The restrictions determine a representation of the C*-completion
because each finite-stage *-homomorphism is contractive in operator norm.
Irreducibility means that every nonzero vector is cyclic, using the dense union
of the matrix stages. The Hilbert space is nonzero, as in the question's
formulation with a nonzero product vector.

The first bullet identifies the target representation as the GNS representation
of the product of the one-site vector states. Accordingly, the conclusion asks
for a unit vector in the given representation whose vector state has those
product expectations on every matrix stage. In an irreducible representation
this vector is cyclic, so its vector state characterizes the representation up
to unitary equivalence. The inner product is written in Lean's convention,
conjugate-linear in the first argument.

Numerical controls for n = 1, 2, 3 and k = 0, 1, 2, 3 compared the product
coordinates with successive Kronecker products, checked unit norms, compared
expectations before and after adjoining an identity, and compared simple-tensor
expectations with products of one-site expectations. All agreed to within 10⁻¹².
For n = 2, the trailing Bell-pair projection gave expectation 1 on a vector
with a modified first pair and an unchanged trailing Bell pair. The largest
expectation on 16 sampled two-site unit product vectors was 1/2.

Janssens and Neeb, Example 4.15, give the negative answer in the literature.
https://dspace.library.uu.nl/bitstream/handle/1874/302497/rnu231.pdf#page=36

Not stated here: the equivalent pure-state and increasing-factor questions as
separate claims, the separate question about quasi-equivalence of the von
Neumann tensor product to the universal representation, or the extension to
arbitrary UHF algebras. The theorem addresses the fixed matrix-size question
in the title.
-/

namespace OMA.S_mo_452725

open scoped BigOperators InnerProductSpace

abbrev StageIndex (n k : ℕ) := Fin k → Fin n

abbrev Stage (n k : ℕ) := Matrix (StageIndex n k) (StageIndex n k) ℂ

/-- Tensor a matrix with the identity at the new final site. -/
def nextStage {n k : ℕ} (a : Stage n k) : Stage n (k + 1) :=
  Matrix.of fun i j =>
    if i (Fin.last k) = j (Fin.last k) then
      a (fun s => i s.castSucc) (fun s => j s.castSucc)
    else 0

/-- A representation specified by its restrictions to the finite matrix stages. -/
structure UHFRepresentation (n : ℕ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  stage : (k : ℕ) → Stage n k →⋆ₐ[ℂ] (H →L[ℂ] H)
  compatible : ∀ (k : ℕ) (a : Stage n k), stage (k + 1) (nextStage a) = stage k a

/-- The coordinates of the product of the first k one-site vectors. -/
noncomputable def productVector {n : ℕ} (ξ : ℕ → EuclideanSpace ℂ (Fin n)) (k : ℕ) :
    EuclideanSpace ℂ (StageIndex n k) :=
  WithLp.toLp 2 fun i => ∏ s : Fin k, (ξ s.val) (i s)

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (H : Type*) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
      (π : UHFRepresentation n H),
    (∀ v : H, v ≠ 0 →
      Dense {w : H | ∃ (k : ℕ) (a : Stage n k), π.stage k a v = w}) →
    ∃ (ξ : ℕ → EuclideanSpace ℂ (Fin n)) (v : H), (∀ j, ‖ξ j‖ = 1) ∧ ‖v‖ = 1 ∧
      ∀ (k : ℕ) (a : Stage n k),
        ⟪v, π.stage k a v⟫_ℂ =
          ⟪productVector ξ k, a.toEuclideanLin (productVector ξ k)⟫_ℂ := by
  sorry

end OMA.S_mo_452725
