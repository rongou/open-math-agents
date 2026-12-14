import Mathlib

/-!
# Hilbert scheme of curves in a degree $d$ surface in $\mathbb{P}^3$

Naga Venkata, https://mathoverflow.net/questions/107489

Fix the Hilbert polynomial of a reduced, pure one-dimensional non-plane curve of degree
`e` in projective three-space. For a general such curve with this polynomial and a general
smooth degree `d` surface containing it, the complete linear system has dimension zero if
`5 ≤ d` and `e + 2 ≤ d`.

Projective three-space and generality are interpreted over an algebraically closed field
of arbitrary characteristic. In *a reduced scheme of pure dimension 1*, reducedness is
radicality and purity means that every irreducible component of the affine cone has
dimension two. These ideals are saturated with respect to the irrelevant ideal.
The phrase *a Hilbert polynomial of a non-plane curve* gives the nonempty locus of
curves with no linear equations. The polynomial is written `P(t) = e*t + b`, with `e`
the degree in the question.

For *a general curve ... and a general smooth ... surface ... containing C*, each
generality quantifier uses a dense Zariski open subset of the corresponding locus.
The curve locus carries the topology induced from the Hilbert scheme of polynomial `P`.
Its Gotzmann embedding sends an ideal to its degree `r` part, where the Gotzmann number
of `P` is `r = b + choose(e, 2)`. The ordered bases of those subspaces give the quotient
presentation of the Grassmannian topology.
[Haiman and Sturmfels, Section 4](https://arxiv.org/abs/math/0201271)

For each curve, the surface parameters are
its smooth homogeneous equations of degree `d`, with smoothness tested by the projective
Jacobian criterion. Equation vectors give the same genericity condition as their
projective classes, since projectivization is an open quotient and the predicate is
invariant under nonzero scalar multiples. The second dense open is taken in this locus
of smooth containing surfaces.

The question identifies the linear system dimension as `h^0(ℰ) - 1` for the line bundle
`ℰ = 𝒪_X(C)`. For a surface equation `f` and curve ideal `I`, the sections are the
degree-zero maps from `I/(f)` to the homogeneous coordinate ring `S/(f)`. This uses
the dual of the Cartier ideal of `C` on `X`, and the identification of each nonnegative
graded piece of `S/(f)` with the global sections of the corresponding twist of `𝒪_X`.

Controls used two skew lines and a noncoplanar chain of three lines on the Fermat
quintic over the algebraic closure of the field with 11 elements. The ranks of the
degree 3 through 6 restriction matrices agreed with `2*t + 2` and `3*t + 1`, respectively,
and gave the expected values in the Gotzmann degrees 3 and 4. In both examples, row
reduction on quartic coefficients gave dimension one for the space of quadratic
numerators `w` satisfying `p*w ∈ (g)` for a pair of curve quadrics `p,g`. This agrees
with the line spanned by `g`, the numerator of the canonical section in this
presentation. Ranks over the field with 11 elements are preserved under extension
to its algebraic closure.
-/

namespace OMA.S_mo_107489

universe u

abbrev Coord (K : Type u) [Field K] := MvPolynomial (Fin 4) K

abbrev Forms (K : Type u) [Field K] (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin 4) K n

noncomputable def idealPart {K : Type u} [Field K] (I : Ideal (Coord K)) (n : ℕ) :
    Submodule K (Forms K n) :=
  (I.restrictScalars K).comap (Forms K n).subtype

def IsCurve {K : Type u} [Field K] (e : ℕ) (b : ℤ) (I : Ideal (Coord K)) : Prop :=
  I ≠ ⊤ ∧ I.IsRadical ∧
  (∀ p ∈ I, ∀ n, MvPolynomial.homogeneousComponent n p ∈ I) ∧
  (∀ P ∈ I.minimalPrimes, ringKrullDim (Coord K ⧸ P) = 2) ∧
  idealPart I 1 = ⊥ ∧
  ∀ᶠ n : ℕ in Filter.atTop,
    (Module.finrank K ((Forms K n) ⧸ idealPart I n) : ℤ) = (e : ℤ) * n + b

abbrev Curve (K : Type u) [Field K] (e : ℕ) (b : ℤ) :=
  {I : Ideal (Coord K) // IsCurve e b I}

abbrev zariski (K : Type u) [Field K] (ι : Type) : TopologicalSpace (ι → K) :=
  TopologicalSpace.generateFrom
    (Set.range fun p : MvPolynomial ι K => {x | MvPolynomial.eval x p ≠ 0})

abbrev FormIndex (n : ℕ) := Fin 4 → Fin (n + 1)

noncomputable def coefficients {K : Type u} [Field K] {n : ℕ}
    (f : Forms K n) (a : FormIndex n) : K :=
  f.val.coeff (Finsupp.equivFunOnFinite.symm fun i => (a i).val)

noncomputable abbrev grassmannTopology (K : Type u) [Field K] (n q : ℕ) :
    TopologicalSpace (Submodule K (Forms K n)) :=
  TopologicalSpace.coinduced
    (fun v : {v : Fin q → Forms K n // LinearIndependent K v} =>
      Submodule.span K (Set.range v.val))
    (TopologicalSpace.induced
      (fun (v : {v : Fin q → Forms K n // LinearIndependent K v}) (j : Fin q × FormIndex n) =>
        coefficients (v.val j.1) j.2)
      (zariski K (Fin q × FormIndex n)))

noncomputable abbrev curveTopology (K : Type u) [Field K] (e : ℕ) (b : ℤ) :
    TopologicalSpace (Curve K e b) :=
  let r := (b + (e.choose 2 : ℤ)).toNat
  let q := (r + 3).choose 3 - ((e : ℤ) * r + b).toNat
  TopologicalSpace.induced (fun I : Curve K e b => idealPart I.val r)
    (grassmannTopology K r q)

def IsSmoothEquation {K : Type u} [Field K] {d : ℕ} (f : Forms K d) : Prop :=
  f.val ≠ 0 ∧ ∀ x : Fin 4 → K, x ≠ 0 → MvPolynomial.eval x f.val = 0 →
    ∃ i : Fin 4, MvPolynomial.eval x (MvPolynomial.pderiv i f.val) ≠ 0

abbrev SurfaceEquation {K : Type u} [Field K] (I : Ideal (Coord K)) (d : ℕ) :=
  {f : Forms K d // f.val ∈ I ∧ IsSmoothEquation f}

noncomputable abbrev surfaceTopology {K : Type u} [Field K] (I : Ideal (Coord K)) (d : ℕ) :
    TopologicalSpace (SurfaceEquation I d) :=
  TopologicalSpace.induced (fun f : SurfaceEquation I d => coefficients f.val)
    (zariski K (FormIndex d))

abbrev SurfaceRing {K : Type u} [Field K] (f : Coord K) :=
  Coord K ⧸ Ideal.span {f}

noncomputable def surfacePart {K : Type u} [Field K] (f : Coord K) (n : ℕ) :
    Submodule K (SurfaceRing f) :=
  (Forms K n).map (Ideal.Quotient.mkₐ K (Ideal.span {f})).toLinearMap

noncomputable def divisorSections {K : Type u} [Field K] {I : Ideal (Coord K)} {d : ℕ}
    (f : SurfaceEquation I d) : Submodule K (I →ₗ[Coord K] SurfaceRing f.val.val) where
  carrier := {s | s ⟨f.val.val, f.property.1⟩ = 0 ∧
    ∀ n (p : I), (p.val).IsHomogeneous n → s p ∈ surfacePart f.val.val n}
  zero_mem' := ⟨rfl, fun n _ _ => (surfacePart f.val.val n).zero_mem⟩
  add_mem' := fun hs ht =>
    ⟨by simp [hs.1, ht.1], fun n p hp => (surfacePart f.val.val n).add_mem
      (hs.2 n p hp) (ht.2 n p hp)⟩
  smul_mem' := fun a _ hs =>
    ⟨by simp [hs.1], fun n p hp => (surfacePart f.val.val n).smul_mem a (hs.2 n p hp)⟩

def ForGeneral {T : Type u} (t : TopologicalSpace T) (P : T → Prop) : Prop :=
  ∃ U : Set T, @IsOpen T t U ∧ @Dense T t U ∧ ∀ x ∈ U, P x

theorem main :
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (e d : ℕ) (b : ℤ),
      Nonempty (Curve K e b) → 5 ≤ d → e + 2 ≤ d →
      ForGeneral (curveTopology K e b) (fun C =>
        ForGeneral (surfaceTopology C.val d) (fun f =>
          Module.finrank K (divisorSections f) = 1)) := by
  sorry

end OMA.S_mo_107489

