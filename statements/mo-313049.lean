import Mathlib

/-!
# Which pairs of lattices occur under the topological Chern character?

Source: Oliver Nash, https://mathoverflow.net/questions/313049
Credit: @Eloitor

The question explicitly forgets the grading. We give a proposed full criterion
for the triple up to rational linear isomorphism, allowing arbitrary finite CW
complexes. For nonempty X, restriction to a point is integral on both
lattices and sends the character of the trivial line to 1 (team note
#2220750). This gives a common summand. The converse is our proposed
answer, allowing torsion in integral cohomology.

Here is the construction motivating sufficiency. Remove the common copy of ℤ
and apply Smith normal form after clearing denominators. Each remaining pair
of rank one has the form ℤ and (a/b)ℤ. To obtain the multiplier p for a prime p,
let M be the mod p Moore spectrum with bottom cell in degree 0 and put
q = 2p - 2 for odd p and q = 8 for p = 2. Take the
cofiber of Σ^(q-1) M → S⁰ obtained by desuspending the composite of the Adams
self-map Σ^q M → M with the pinch M → S¹. See Mahowald and Ravenel, *Toward
a Global Understanding of the Homotopy Groups of Spheres*, §3, Lemma 2,
https://www.sas.rochester.edu/mth/sites/doug-ravenel/mypapers/global.pdf#page=4.
Restriction to S⁰ identifies free integral cohomology with ℤ in degree zero.
In complex K-theory the map out of K⁰(S⁰) is reduction onto ℤ/p up to a unit,
so the cofiber has K⁰ restricting to pℤ and K¹ zero. The Spanier–Whitehead
dual gives 1/p since the evaluation pairings on the free parts are perfect
and ch respects them. Smash products multiply these ratios by Künneth
(the K-groups are free and the integral cohomology sequence splits).
After sufficiently many
even suspensions these finite spectra are realized by connected finite CW
complexes. Wedge them to obtain the reduced pair and restore the common
summand. The point and the empty complex cover the two degenerate cases.

We encode both parities at once on Y = X × S¹. External product with the
circle generator identifies H*(X) with H^even(Y) over both ℤ and ℚ, using
the unit for even classes and the degree-one generator for odd classes.
The corresponding Künneth splitting identifies K*(X) with K⁰(Y), compatibly
with ch since the K¹ generator of the circle maps to an integral generator.
-/

namespace OMA.S_mo_313049

open Topology

abbrev Simplex (Y : Type) [TopologicalSpace Y] (d : ℕ) :=
  C(stdSimplex ℝ (Fin (d + 1)), Y)

abbrev Cochain (Y : Type) [TopologicalSpace Y] (R : Type) (d : ℕ) :=
  Simplex Y d → R

variable {Y : Type} [TopologicalSpace Y]
variable {R : Type} [CommRing R] {d : ℕ}

/-- Precomposition by the affine simplex map on the indicated vertices. -/
noncomputable def restrictSimplex {m : ℕ} (s : Simplex Y d)
    (f : Fin (m + 1) → Fin (d + 1)) : Simplex Y m :=
  s.comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩

/-- Ordinary singular coboundary. -/
noncomputable def coboundary (c : Cochain Y R d) : Cochain Y R (d + 1) :=
  fun s => ∑ i : Fin (d + 2), (-1 : R) ^ i.val * c (restrictSimplex s i.succAbove)

/-- Equality of classes of cocycles, including unreduced degree zero. -/
def Cohomologous : ∀ {k : ℕ}, Cochain Y R k → Cochain Y R k → Prop
  | 0, a, b => a = b
  | k + 1, a, b => ∃ c : Cochain Y R k, a - b = coboundary c

abbrev EvenCochains (Y : Type) [TopologicalSpace Y] :=
  (k : ℕ) → Cochain Y ℚ (2 * k)

def IsCocycle (c : EvenCochains Y) : Prop :=
  ∀ k, coboundary (c k) = 0

/-- Classes coming from integral cohomology. Torsion dies under this map. -/
def IsIntegralClass (c : EvenCochains Y) : Prop :=
  ∀ k, ∃ a : Cochain Y ℤ (2 * k), coboundary a = 0 ∧
    Cohomologous (c k) (fun s => (a s : ℚ))

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def IsProjection {n : ℕ} (p : Mat n) : Prop :=
  p.conjTranspose = p ∧ p * p = p

/-- Complex projective space via the orthogonal projection onto each line. -/
abbrev Line (n : ℕ) := {p : Mat n // IsProjection p ∧ p.trace = 1}

/-- Choose a generator of H² of projective space. Either sign works since
changing it replaces a bundle by its dual. In zero H² the generator is zero. -/
def GeneratesH2 (a : Cochain Y ℤ 2) : Prop :=
  coboundary a = 0 ∧ ∀ b : Cochain Y ℤ 2, coboundary b = 0 →
    ∃ m : ℤ, Cohomologous b (m • a)

/-- The degree 2k term of exp(c₁) by the Alexander–Whitney cup product.
For k = 0 the empty product gives the rank of a line. -/
noncomputable def lineTerm (a : Cochain Y ℤ 2) (k : ℕ) : Cochain Y ℚ (2 * k) :=
  fun s => (∏ i : Fin k, (a (restrictSimplex s
    (fun j : Fin 3 => ⟨2 * i.val + j.val, by omega⟩)) : ℚ)) / (k.factorial : ℚ)

/-- On a compact Hausdorff base every complex bundle is the image of a
continuous family of orthogonal projections. Test on every pullback where
the projection splits into line projections, in particular on the complete
flag bundle of each rank stratum. Pullback there is injective on rational
cohomology by the splitting principle (Karoubi, *K-Theory*, p. 280). -/
def IsBundleCharacter (c : EvenCochains Y) : Prop :=
  IsCocycle c ∧ ∃ (n : ℕ) (P : C(Y, Mat n)) (a : Cochain (Line n) ℤ 2),
    (∀ y, IsProjection (P y)) ∧ GeneratesH2 a ∧
    ∀ (Z : Type) [TopologicalSpace Z] (f : C(Z, Y)) (r : ℕ) (L : Fin r → C(Z, Line n)),
      (∀ z, ∑ i, (L i z).val = P (f z)) →
      ∀ k : ℕ, Cohomologous (Y := Z) (k := 2 * k)
        (fun s => c k (f.comp s))
        (fun s => ∑ i, lineTerm a k ((L i).comp s))

variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- A rational linear choice of cocycle representatives identifies V with
even rational cohomology. For a finite CW complex only finitely many degrees
contribute. The integral span of bundle characters accounts for all
virtual complex bundles by taking differences. -/
def PresentsPair (Y : Type) [TopologicalSpace Y] (H K : Submodule ℤ V) : Prop :=
  ∃ e : V →ₗ[ℚ] EvenCochains Y,
    (∀ v, IsCocycle (e v)) ∧
    (∀ c : EvenCochains Y, IsCocycle c → ∃! v : V,
      ∀ k, Cohomologous (c k) (e v k)) ∧
    (∀ v, v ∈ H ↔ IsIntegralClass (e v)) ∧
    K = Submodule.span ℤ {v : V | IsBundleCharacter (e v)}

def Realizable (H K : Submodule ℤ V) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
    (_ : CWComplex (Set.univ : Set X)) (_ : CWComplex.Finite (Set.univ : Set X)),
    PresentsPair (X × Circle) H K

def FullLattice (L : Submodule ℤ V) : Prop :=
  L.FG ∧ Submodule.span ℚ (L : Set V) = ⊤

/-- The same vector splits both lattices with the same rational complement. -/
def CommonSummand (H K : Submodule ℤ V) : Prop :=
  ∃ (u : V) (f : V →ₗ[ℚ] ℚ), u ∈ H ∧ u ∈ K ∧ f u = 1 ∧
    ∀ v, v ∈ H ∨ v ∈ K → ∃ z : ℤ, f v = z

theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (H K : Submodule ℤ V), FullLattice H → FullLattice K →
      (Realizable H K ↔ Subsingleton V ∨ CommonSummand H K) := by
  sorry

end OMA.S_mo_313049
