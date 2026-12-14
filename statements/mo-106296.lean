import Mathlib

/-!
# On the structure of commutative group schemes

Source: https://mathoverflow.net/questions/106296, asked by Pooya.
-/

namespace OMA.S_mo_106296

open AlgebraicGeometry CategoryTheory Limits
open scoped MonObj

universe u

abbrev GroupScheme (X : Scheme.{u}) := Grp (Over X)

noncomputable abbrev schemeHom {X : Scheme.{u}} {G H : GroupScheme X} (f : G ⟶ H) :
    G.X.left ⟶ H.X.left := f.hom.hom.left

noncomputable abbrev baseChange {X Y : Scheme.{u}} (f : Y ⟶ X) :
    GroupScheme X ⥤ GroupScheme Y := (Over.pullback f).mapGrp

/-- The functor of points of the additive group, written multiplicatively. -/
def IsAdditiveGroup {X : Scheme.{u}} (G : GroupScheme X) : Prop :=
  ∃ e : ∀ Y : Over X, (Y ⟶ G.X) ≃* Multiplicative (Γ(Y.left, ⊤)),
    ∀ (Y Z : Over X) (f : Y ⟶ Z) (p : Z ⟶ G.X),
      e Y (f ≫ p) = Multiplicative.ofAdd (f.left.appTop (e Z p).toAdd)

/-- The functor of points of a finite product of multiplicative groups. -/
def IsSplitTorus {X : Scheme.{u}} (T : GroupScheme X) : Prop :=
  ∃ (r : ℕ) (e : ∀ Y : Over X, (Y ⟶ T.X) ≃* (Fin r → (Γ(Y.left, ⊤))ˣ)),
    ∀ (Y Z : Over X) (f : Y ⟶ Z) (p : Z ⟶ T.X) (j : Fin r),
      e Y (f ≫ p) j = Units.map f.left.appTop.hom (e Z p j)

def IsTorus {X : Scheme.{u}} (T : GroupScheme X) : Prop :=
  ∃ S : Sieve X, S ∈ Scheme.fpqcTopology X ∧
    ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ X), S f → IsSplitTorus ((baseChange f).obj T)

noncomputable abbrev geometricPoint {X : Scheme.{u}} (x : X) :
    Spec (.of (AlgebraicClosure (X.residueField x))) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) _)) ≫ X.fromSpecResidueField x

def IsMaximalTorus {X : Scheme.{u}} {T G : GroupScheme X} (i : T ⟶ G) : Prop :=
  Mono (schemeHom i) ∧ IsTorus T ∧
    ∀ x : X, let F := baseChange (geometricPoint x)
      ∀ (S : GroupScheme (Spec (.of (AlgebraicClosure (X.residueField x)))))
        (j : S ⟶ F.obj G) (k : F.obj T ⟶ S),
        IsSplitTorus S → Mono (schemeHom j) → k ≫ j = F.map i → IsIso k

/-- A represented fppf quotient, expressed by local surjectivity and the scheme-theoretic kernel. -/
def IsQuotient {X : Scheme.{u}} {A B Q : GroupScheme X} (i : A ⟶ B) (q : B ⟶ Q) : Prop :=
  Flat (schemeHom q) ∧ Surjective (schemeHom q) ∧ LocallyOfFinitePresentation (schemeHom q) ∧
    IsPullback (schemeHom i) A.X.hom (schemeHom q) η[Q.X].left

/-- A finite normal series from the trivial group with successive additive quotients. -/
inductive HasAdditiveSeries {X : Scheme.{u}} : GroupScheme X → Prop
  | trivial {G : GroupScheme X} :
      Nonempty (G ≅ Grp.trivial (Over X)) → HasAdditiveSeries G
  | step {A B Q : GroupScheme X} (i : A ⟶ B) (q : B ⟶ Q) :
      HasAdditiveSeries A → IsQuotient i q → IsAdditiveGroup Q → HasAdditiveSeries B

/--
Pooya asks whether, for a smooth commutative group scheme G of finite type over
an integral complex scheme X with maximal torus T, some nonempty Zariski open
U in X has a quotient G|U / T|U with a finite normal series with additive factors.
Source: https://mathoverflow.net/questions/106296

The explicit question gives the hypotheses on G and X. Finite type is expressed
by local finite type and quasi-compactness, and ULift places the complex field
in the scheme universe. The discussion about spreading out over a dense open
fixes the nonempty-open convention, since X is integral.
https://mathoverflow.net/questions/106296#comment273941_106296

Pooya specifies that T is a subgroup which is fpqc locally a power of the
multiplicative group and maximal on the fiber over an algebraic closure of
each residue field. Subgroup inclusions are monomorphisms. Geometric maximality
says that every split torus containing the given fiber torus equals it as
a subgroup. The split tori and the additive group are encoded by their
functorial group-valued points, using global units and global functions.
https://mathoverflow.net/questions/106296#comment273802_106296
https://grothendiecksga.com/read/sga3/en/XII-1.html

The question defines unipotence using a normal series with additive factors.
The series starts at the trivial group and includes the empty series for the
trivial group. Quotients are represented fppf sheaf quotients, characterized
here by a flat, surjective, locally finitely presented quotient map and its
scheme-theoretic kernel. The projection is a torsor under the kernel for the
torus quotient and for each step of the series.
https://stacks.math.columbia.edu/tag/04UV

Controls. Quotienting a split torus by itself gives the length-zero case.
The additive group with the trivial torus gives the length-one case.
Over the complex affine plane, take the product of a rank-two split torus,
two additive groups, and the two-element group of roots of unity.
The split torus factor is maximal because a split torus over an algebraically
closed field has only trivial homomorphisms to the other factors. On each
geometric fiber the quotient retains an element of order two. The group of
field-valued points of any group with an additive series has trivial
2-torsion in characteristic zero. An exact rational calculation compared
doubling in the additive square with squaring in its product with the sign
group, on 882 tuples with additive coordinates
chosen as n/d for -3 ≤ n ≤ 3 and 1 ≤ d ≤ 3. The only tuples mapping to the
identity were (0, 0, 1) and (0, 0, -1).

Not stated here: the general request for references and comments, which
does not assert a mathematical proposition.
-/
theorem main :
    ∀ (X : Scheme.{u}) [IsIntegral X], (X ⟶ Spec (.of (ULift.{u} ℂ))) →
      ∀ (G T : GroupScheme X) [IsCommMonObj G.X] [Smooth G.X.hom]
        [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom] (i : T ⟶ G),
        IsMaximalTorus i →
          ∃ U : X.Opens, U ≠ ⊥ ∧
            ∃ (Q : GroupScheme U.toScheme) (q : (baseChange U.ι).obj G ⟶ Q),
              IsQuotient ((baseChange U.ι).map i) q ∧ HasAdditiveSeries Q := by
  sorry

end OMA.S_mo_106296
