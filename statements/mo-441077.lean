import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-!
# Cohn's universal localization for rings with enough idempotents

Source: https://mathoverflow.net/questions/441077

A non-unital associative ring `R` has enough idempotents indexed by `I` if there is a family
of pairwise orthogonal idempotents `{e i : i in I}` such that every element `r : R` is fixed
on both sides by a finite sum of idempotents from the family. A finitely generated projective
unitary right `R`-module corresponds to an idempotent matrix over a finite direct sum of
modules `e i * R`, and a morphism between two such modules is given by a matrix between the
corresponding corner spaces compatible with the source and target idempotents.

We formalize the affirmative answer to MathOverflow 441077: for any ring `R` with enough
idempotents and any family `Sigma_fam` of morphisms between finitely generated projective
unitary right `R`-modules, there exists a universal localization `Rloc` (again a ring with
enough idempotents indexed by `I`) together with an idempotent-preserving non-unital ring
homomorphism `lam : R ->+*n Rloc` inverting every morphism in `Sigma_fam` and satisfying
the Cohn universal property.
-/

namespace OMA.S_mo_441077

universe u

/-- A family of pairwise orthogonal idempotents `{e i}` in a non-unital ring `R` such that
every element of `R` is absorbed on both sides by some finite sum of the idempotents. -/
structure EnoughIdempotents (R : Type u) [NonUnitalRing R] (I : Type u) : Type u where
  e : I → R
  idem : ∀ i : I, e i * e i = e i
  orth : ∀ i j : I, i ≠ j → e i * e j = 0
  enough : ∀ r : R, ∃ F : Finset I, (∑ i ∈ F, e i) * r = r ∧ r * (∑ i ∈ F, e i) = r

/-- A morphism between finitely generated projective unitary right `R`-modules represented
in matrix form as a map between the images of idempotent matrices `srcIdem` and `tgtIdem`
on finite direct sums of the projective modules `e i * R`. -/
structure FGProjMorphism {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) : Type u where
  m : ℕ
  n : ℕ
  srcIdx : Fin m → I
  tgtIdx : Fin n → I
  srcIdem : Fin m → Fin m → R
  tgtIdem : Fin n → Fin n → R
  mat : Fin n → Fin m → R
  srcIdem_corner : ∀ a a' : Fin m,
    E.e (srcIdx a) * srcIdem a a' = srcIdem a a' ∧
    srcIdem a a' * E.e (srcIdx a') = srcIdem a a'
  tgtIdem_corner : ∀ b b' : Fin n,
    E.e (tgtIdx b) * tgtIdem b b' = tgtIdem b b' ∧
    tgtIdem b b' * E.e (tgtIdx b') = tgtIdem b b'
  srcIdem_sq : ∀ a a' : Fin m, ∑ c : Fin m, srcIdem a c * srcIdem c a' = srcIdem a a'
  tgtIdem_sq : ∀ b b' : Fin n, ∑ d : Fin n, tgtIdem b d * tgtIdem d b' = tgtIdem b b'
  mat_corner : ∀ (b : Fin n) (a : Fin m),
    E.e (tgtIdx b) * mat b a = mat b a ∧ mat b a * E.e (srcIdx a) = mat b a
  mat_left : ∀ (b : Fin n) (a : Fin m), ∑ d : Fin n, tgtIdem b d * mat d a = mat b a
  mat_right : ∀ (b : Fin n) (a : Fin m), ∑ c : Fin m, mat b c * srcIdem c a = mat b a

/-- A morphism `M` between finitely generated projective unitary right `R`-modules is inverted
by a non-unital ring homomorphism `phi : R ->+*n S` if the image matrix `phi (M.mat)` admits
a two-sided inverse between the images of `phi (M.srcIdem)` and `phi (M.tgtIdem)`. -/
def IsInvertedBy {R S : Type u} [NonUnitalRing R] [NonUnitalRing S] {I : Type u}
    {E : EnoughIdempotents R I} (φ : R →ₙ+* S) (M : FGProjMorphism E) : Prop :=
  ∃ N : Fin M.m → Fin M.n → S,
    (∀ (a : Fin M.m) (b : Fin M.n), ∑ a' : Fin M.m, φ (M.srcIdem a a') * N a' b = N a b) ∧
    (∀ (a : Fin M.m) (b : Fin M.n), ∑ b' : Fin M.n, N a b' * φ (M.tgtIdem b' b) = N a b) ∧
    (∀ b b' : Fin M.n, ∑ a : Fin M.m, φ (M.mat b a) * N a b' = φ (M.tgtIdem b b')) ∧
    (∀ a a' : Fin M.m, ∑ b : Fin M.n, N a b * φ (M.mat b a') = φ (M.srcIdem a a'))

/-- Non-unital analog of Cohn's universal localization: for every ring `R` with enough
idempotents indexed by `I` and every family `Sigma_fam` of morphisms between finitely generated
projective unitary right `R`-modules, there exists a universal ring `Rloc` with enough
idempotents indexed by `I` and an idempotent-preserving homomorphism `lam : R ->+*n Rloc`
inverting every morphism in `Sigma_fam`. -/
theorem main :
    ∀ {R : Type u} [NonUnitalRing R] {I : Type u}
      (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E),
      ∃ (Rloc : Type u) (_ : NonUnitalRing Rloc) (Eloc : EnoughIdempotents Rloc I)
        (lam : R →ₙ+* Rloc),
        (∀ i : I, lam (E.e i) = Eloc.e i) ∧
        (∀ α : ι, IsInvertedBy lam (Sigma_fam α)) ∧
        (∀ (S : Type u) [NonUnitalRing S] (ES : EnoughIdempotents S I)
          (φ : R →ₙ+* S),
          (∀ i : I, φ (E.e i) = ES.e i) →
          (∀ α : ι, IsInvertedBy φ (Sigma_fam α)) →
          ∃! φbar : Rloc →ₙ+* S, ∀ r : R, φbar (lam r) = φ r) := by
  sorry

end OMA.S_mo_441077
