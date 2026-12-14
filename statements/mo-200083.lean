import Mathlib

/-!
# Another point of the p-adic period scheme

Source: https://mathoverflow.net/questions/200083 (Will Sawin)
Credit: @Eloitor

The question asks for an explicit other point, with no restriction on its residue
field. We use the given de Rham comparison c as coordinates over an extension K
of B_dR. Composition by c identifies Aut(H_et ⊗ K) with Isom(H_et ⊗ K, H_dR ⊗ K)
for the Weil structures. In these coordinates the original point is the identity
and g represents c ∘ g. This uses the comparison supplied in the question.

We use the Tate twist convention of Stacks, Tag 0FHA. The line Q_p(1) has
degree -2 and is dual to H² of the projective line. For a nontrivial compatible
system ε of p-power roots of unity, the de Rham invariant basis is ε/t with
t = log [ε]. Thus the original étale-to-de Rham comparison has coefficient t
on this line. For t see Lukas Brantner, The p-adic Hodge Theory of
Semistable Galois Representations, pp. 21–22.

The proposed point multiplies degree i by r ^ i where r² = t. Its Tate coordinate
is t r⁻² = 1. The equation T - 1 = 0 on that coordinate is defined over Q_p,
so it separates even the underlying scheme points. The post imposes no
filtration condition and does not ask to leave a particular closed subscheme.
-/

namespace OMA.S_mo_200083

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable (p : ℕ) [Fact p.Prime]

/-- A projective embedding over the ground field, using the usual polynomial grading. -/
noncomputable def ProjectiveOver {X : Scheme.{0}} (f : X ⟶ Spec (.of ℚ_[p])) : Prop :=
  ∃ n : ℕ,
    letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := ℚ_[p])
    let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℚ_[p]
    ∃ j : X ⟶ Proj A, IsClosedImmersion j ∧
      j ≫ Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ_[p] (A 0))) = f

structure Variety where
  X : Scheme.{0}
  f : X ⟶ Spec (.of ℚ_[p])
  smooth : Smooth f
  projective : ProjectiveOver p f

/-- Integral geometric p-adic étale cohomology, via the pro-étale site. -/
noncomputable abbrev Integral (V : Variety p) (i : ℕ) :=
  (pullback V.f (Spec.map (CommRingCat.ofHom
    (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))))).EllAdicCohomology p i

variable (K : Type) [Field K] [Algebra ℤ_[p] K]

/-- Extension to K via the dual lattice. For a finitely generated Z_p-module M every
additive map to Z_p is Z_p-linear by reduction modulo all powers of p.
Dualizing again into K gives M ⊗ K, killing precisely the torsion. -/
noncomputable abbrev H (V : Variety p) (i : ℕ) :=
  (Integral p V i →+ ℤ_[p]) →ₗ[ℤ_[p]] K

/-- A certificate for the proposed scalar formula. In comparison coordinates
each Weil operation is the same on both sides. We check the squares for
arbitrary entries of the indicated types, hence in particular for every
geometric pullback, cup product, trace and cycle class. For this formula
the squares depend only on the degrees. The factor w ^ d on H^(2d)(d)
comes from the d-th tensor power of the relative map on the Tate line. -/
def WeilSquares (w : K) (g : ∀ (V : Variety p) (i : ℕ), H p K V i ≃ₗ[K] H p K V i) :
    Prop :=
  w ≠ 0 ∧
  (∀ (X Y : Variety p) (i : ℕ) (pull : H p K Y i →ₗ[K] H p K X i) (x : H p K Y i),
    g X i (pull x) = pull (g Y i x)) ∧
  (∀ (X : Variety p) (i j : ℕ)
    (cup : H p K X i →ₗ[K] H p K X j →ₗ[K] H p K X (i + j))
    (x : H p K X i) (y : H p K X j),
    g X (i + j) (cup x y) = cup (g X i x) (g X j y)) ∧
  (∀ (X : Variety p) (d : ℕ) (tr : H p K X (2 * d) →ₗ[K] K) (x : H p K X (2 * d)),
    w ^ d * tr (g X (2 * d) x) = tr x) ∧
  (∀ (X : Variety p) (d : ℕ) (z : H p K X (2 * d)), w ^ d • g X (2 * d) z = z)

section Period

variable [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))]
  [IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p]]

noncomputable abbrev Ainf := WittVector p (PreTilt 𝓞_ℂ_[p] p)
noncomputable abbrev Bplus := BDeRhamPlus 𝓞_ℂ_[p] p
/-- B_dR is the fraction field of the complete discrete valuation ring B_dR⁺. -/
noncomputable abbrev B := FractionRing (Bplus p)

/-- The canonical inclusions through A_inf[1/p] and its completion. -/
noncomputable def toPlus : Ainf p →+* Bplus p :=
  let I := RingHom.ker (fontaineThetaInvertP 𝓞_ℂ_[p] p)
  (algebraMap (Localization.Away (p : Ainf p)) (AdicCompletion I _)).comp
    (algebraMap (Ainf p) (Localization.Away (p : Ainf p)))

noncomputable def coefficients : ℤ_[p] →+* B p :=
  (algebraMap (Bplus p) (B p)).comp ((toPlus p).comp
    ((WittVector.map (ZMod.castHom (dvd_refl p) (PreTilt 𝓞_ℂ_[p] p))).comp
      (WittVector.fromPadicInt p)))

/-- Fontaine's t, specifying the logarithm by all of its adic truncations.
A nontrivial ε with ε♯ = 1 gives a basis of the rational Tate line. -/
def TatePeriod (t : Bplus p) : Prop :=
  ∃ ε : PreTilt 𝓞_ℂ_[p] p, ε ≠ 1 ∧ PreTilt.untilt ε = 1 ∧
    ∃ a : ℕ → Bplus p,
      (∀ j : ℕ, ((j : Bplus p) + 1) * a j = (1 - toPlus p (WittVector.teichmuller p ε)) ^ (j + 1)) ∧
      ∀ n : ℕ, AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP 𝓞_ℂ_[p] p)) n
        (t + ∑ j ∈ Finset.range n, a j) = 0

/-- The explicit point on every smooth projective variety over Q_p. -/
def OtherPoint (ι : B p →+* K) (t : Bplus p) : Prop :=
  let b := ι (algebraMap (Bplus p) (B p) t)
  ∃ r : K, r ^ 2 = b ∧
    ∃ g : ∀ (X : Variety p) (i : ℕ), H p K X i ≃ₗ[K] H p K X i,
      (∀ X i x, g X i x = r ^ i • x) ∧
      WeilSquares p K (r ^ 2)⁻¹ g ∧
      b * (r ^ 2)⁻¹ = 1 ∧ b ≠ 1

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      ∃ (_ : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])))
        (_ : IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p]),
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : B p →+* K),
        Function.Injective ι ∧
        ∃ t : Bplus p, TatePeriod p t ∧
          letI := (ι.comp (coefficients p)).toAlgebra
          OtherPoint p K ι t := by
  sorry

end Period

end OMA.S_mo_200083
