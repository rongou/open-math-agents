import Mathlib

namespace OMA.S_mo_159396

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators

universe u w

variable {X : Scheme.{u}} {Λ : Type w} {n p : ℕ}

def Coherent (F : X.Modules) : Prop :=
  SheafOfModules.IsFiniteType (R := X.ringCatSheaf) F ∧
    ∀ (V : X.Opens) (m : ℕ)
      (f : (SheafOfModules.free (R := (↑V : Scheme).ringCatSheaf) (ULift.{u} (Fin m))
        : (↑V : Scheme).Modules) ⟶ F.restrict V.ι),
      SheafOfModules.IsFiniteType (R := (↑V : Scheme).ringCatSheaf)
        (show SheafOfModules (↑V : Scheme).ringCatSheaf from kernel f)

noncomputable def abelianSheaf (F : X.Modules) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  ⟨F.presheaf, F.isSheaf⟩

abbrev Sections (P : TopCat.Presheaf AddCommGrpCat.{u} X) (V : X.Opens) :=
  (P.obj (op V) : Type u)

noncomputable def restrictSections (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    {V W : X.Opens} (h : V ≤ W) (a : Sections P W) : Sections P V :=
  P.map (homOfLE h).op a

noncomputable def intersection (U : Λ → X.Opens) (t : Fin (p + 1) ↪ Λ) : X.Opens :=
  ⨅ j, U (t j)

def OrderedTuple (L : Fin n ≃ Λ) (p : ℕ) :=
  {t : Fin (p + 1) ↪ Λ // StrictMono (L.symm ∘ t)}

def deleteVertex {L : Fin n ≃ Λ} (t : OrderedTuple L (p + 1)) (j : Fin (p + 2)) :
    OrderedTuple L p :=
  ⟨(Fin.succAboveEmb j).trans t.val, t.property.comp (Fin.succAboveOrderEmb j).strictMono⟩

abbrev CechCochain (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : Λ → X.Opens) (L : Fin n ≃ Λ) (p : ℕ) :=
  ∀ t : OrderedTuple L p, Sections P (intersection U t.val)

noncomputable def cechD {P : TopCat.Presheaf AddCommGrpCat.{u} X}
    {U : Λ → X.Opens} {L : Fin n ≃ Λ} (a : CechCochain P U L p) :
    CechCochain P U L (p + 1) :=
  fun t ↦ ∑ j : Fin (p + 2), (-1 : ℤ) ^ j.val •
    restrictSections P (le_iInf fun k ↦ iInf_le (fun l ↦ U (t.val l)) (j.succAbove k))
      (a (deleteVertex t j))

/-- The permutation that puts an injective tuple in the order specified by a labeling. -/
noncomputable def sortingPermutation (L : Fin n ≃ Λ) (t : Fin (p + 1) ↪ Λ) :
    {σ : Equiv.Perm (Fin (p + 1)) // StrictMono (L.symm ∘ t ∘ σ)} := by
  let rank : ULift.{0} (Fin (p + 1)) → Fin n := fun j ↦ L.symm (t j.down)
  letI : LinearOrder (ULift.{0} (Fin (p + 1))) :=
    LinearOrder.lift' rank (L.symm.injective.comp (t.injective.comp ULift.down_injective))
  let e := Fintype.orderIsoFinOfCardEq (ULift.{0} (Fin (p + 1))) (k := p + 1) (by simp)
  refine ⟨e.toEquiv.trans Equiv.ulift, ?_⟩
  intro i j hij
  change rank (e i) < rank (e j)
  have reflects : rank (e j) ≤ rank (e i) ↔ j ≤ i :=
    e.map_rel_iff' (a := j) (b := i)
  exact lt_of_not_ge fun h ↦ (not_le_of_gt hij) (reflects.mp h)

/-- Signed change of labeling, with restriction along the equality of tuple intersections. -/
noncomputable def relabel {P : TopCat.Presheaf AddCommGrpCat.{u} X}
    {U : Λ → X.Opens} {L L' : Fin n ≃ Λ} (a : CechCochain P U L p) :
    CechCochain P U L' p :=
  fun t ↦
    let σ := sortingPermutation L t.val
    let s : OrderedTuple L p := ⟨σ.val.toEmbedding.trans t.val, σ.property⟩
    (↑(Equiv.Perm.sign σ.val) : ℤ) •
      restrictSections P (le_iInf fun k ↦ iInf_le (fun l ↦ U (t.val l)) (σ.val k)) (a s)

abbrev Resolution (F : X.Modules) := InjectiveResolution (abelianSheaf F)

abbrev resolutionPresheaf {F : X.Modules} (I : Resolution F) (q : ℕ) :=
  (I.cocomplex.X q).obj

noncomputable def verticalD {F : X.Modules} (I : Resolution F)
    (q : ℕ) (V : X.Opens) (a : Sections (resolutionPresheaf I q) V) :
    Sections (resolutionPresheaf I (q + 1)) V :=
  (I.cocomplex.d q (q + 1)).hom.app (op V) a

noncomputable def includeF {F : X.Modules} (I : Resolution F) (V : X.Opens)
    (a : Sections F.presheaf V) : Sections (resolutionPresheaf I 0) V :=
  ((I.ι.f 0).hom.app (op V)) a

abbrev PrecedingTotalCochain {F : X.Modules} (I : Resolution F)
    (U : Λ → X.Opens) (L : Fin n ≃ Λ) (d : ℕ) :=
  ∀ p q : ℕ, p + q + 1 = d → CechCochain (resolutionPresheaf I q) U L p

noncomputable def horizontalPart {F : X.Modules} {I : Resolution F}
    {U : Λ → X.Opens} {L : Fin n ≃ Λ} {d : ℕ} (b : PrecedingTotalCochain I U L d)
    (p q : ℕ) (h : p + q = d) : CechCochain (resolutionPresheaf I q) U L p := by
  cases p with
  | zero => exact 0
  | succ r => exact cechD (b r q (by omega))

noncomputable def verticalPart {F : X.Modules} {I : Resolution F}
    {U : Λ → X.Opens} {L : Fin n ≃ Λ} {d : ℕ} (b : PrecedingTotalCochain I U L d)
    (p q : ℕ) (h : p + q = d) : CechCochain (resolutionPresheaf I q) U L p := by
  cases q with
  | zero => exact 0
  | succ s => exact fun t ↦ (-1 : ℤ) ^ p • verticalD I s _ (b p s (by omega) t)

noncomputable def fromCech {F : X.Modules} (I : Resolution F)
    {U : Λ → X.Opens} {L : Fin n ≃ Λ} {d : ℕ} (a : CechCochain F.presheaf U L d)
    (p q : ℕ) (h : p + q = d) : CechCochain (resolutionPresheaf I q) U L p := by
  cases q with
  | zero =>
    simp only [Nat.add_zero] at h
    subst d
    exact fun t ↦ includeF I _ (a t)
  | succ _ => exact 0

noncomputable def fromGlobal {F : X.Modules} (I : Resolution F)
    {U : Λ → X.Opens} {L : Fin n ≃ Λ} {d : ℕ}
    (z : Sections (resolutionPresheaf I d) ⊤) (p q : ℕ) (h : p + q = d) :
    CechCochain (resolutionPresheaf I q) U L p := by
  cases p with
  | zero =>
    simp only [Nat.zero_add] at h
    subst d
    exact fun _ ↦ restrictSections (resolutionPresheaf I q) le_top z
  | succ _ => exact 0

/-- The graph of the comparison on representatives, given by the two maps into total cohomology. -/
def IsComparisonImage {F : X.Modules} (I : Resolution F)
    {U : Λ → X.Opens} {L : Fin n ≃ Λ} {d : ℕ}
    (a : CechCochain F.presheaf U L d) (z : Sections (resolutionPresheaf I d) ⊤) : Prop :=
  ∃ b : PrecedingTotalCochain I U L d, ∀ (p q : ℕ) (h : p + q = d),
    fromCech I a p q h - fromGlobal (U := U) (L := L) I z p q h =
      horizontalPart b p q h + verticalPart b p q h

/--
Pierre MATSUMI asks whether the comparison from Čech cohomology to Zariski
cohomology for a finite affine open cover is independent of the labeling.
Source https://mathoverflow.net/questions/159396

The opening sentences specify a scheme, a coherent sheaf and a finite affine
open cover, and the comparison sentence specifies quasi-coherence. Coherence
uses finite type and finite-type kernels of maps from finite free modules
on open subschemes. The labeling bijection uses the zero-based Fin n.
Degree d uses d + 1 vertices, so degree zero consists of sections on the
individual cover opens. This is the usual cohomological indexing of the
increasing tuples in the double-complex paragraph. Finite products of
section groups realize the direct sums in that paragraph.

Following Joe Berner's comment, the same Čech class is transported by
signed reordering.
https://mathoverflow.net/questions/159396#comment420569_159396

The definition relabel reorders each tuple into the source labeling and
multiplies by the sign of that permutation. The source representative a is
a cocycle. The global cocycle z represents a test class in Zariski cohomology,
computed by global sections of one injective resolution.
The graph formula expresses that the two cocycles have equal images in the
total cohomology, using the inclusions of the bottom row and the augmented
left column in the double-complex paragraph. The total differential is
horizontal plus (-1)^p times vertical in column p. The augmented left
column induces an isomorphism on cohomology for an injective resolution,
so equality on all global representatives expresses equality of the
comparison images. The canonical comparison is defined for arbitrary
finite affine covers. Bijectivity of that comparison uses acyclicity on
the intersections in the question's double-complex argument.

Controls. For every permutation of zero through five labels, integer
basis-cochain checks with identity restrictions compared relabeling after
the Čech differential with the differential after relabeling. The same
checks covered inverse transport and preservation of the global
augmentation. On the two standard charts of the projective line over ℚ,
the H¹ coordinate for O(-2) is the Laurent coefficient of t⁻¹ modulo the
coboundaries spanned by the other monomials. The computation takes
coordinate 1 to -1 under the label swap and back to 1 under inverse
transport.
-/
theorem main : ∀ (X : Scheme.{u}) (F : X.Modules) (_ : Coherent F)
    (_ : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F)
    {Λ : Type w} {n : ℕ} (U : Λ → X.Opens) (_ : ∀ i, IsAffineOpen (U i))
    (_ : (⨆ i, U i) = ⊤) (L L' : Fin n ≃ Λ)
    (I : Resolution F) (d : ℕ)
    (a : CechCochain F.presheaf U L d) (_ : cechD a = 0)
    (z : Sections (resolutionPresheaf I d) ⊤) (_ : verticalD I d ⊤ z = 0),
    IsComparisonImage I a z ↔ IsComparisonImage I (relabel (L' := L') a) z := by
  sorry

end OMA.S_mo_159396
