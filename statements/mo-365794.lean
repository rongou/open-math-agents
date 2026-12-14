import Mathlib

namespace OMA.S_mo_365794

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

abbrev PolynomialRing (n : ℕ) := MvPolynomial (Fin n) ℂ

abbrev ComplexPoints {n : ℕ} (I : Ideal (PolynomialRing n)) :=
  { x : Fin n → ℂ // ∀ p ∈ I, MvPolynomial.eval x p = 0 }

def ambientExtension {n : ℕ} (I : Ideal (PolynomialRing n)) :
    TopCat.PrelocalPredicate (X := TopCat.of (ComplexPoints I)) (fun _ ↦ ℂ) where
  pred {U} f := ∃ g : (Fin n → ℂ) → ℂ,
    (∀ x : U, AnalyticAt ℂ g x.val.val) ∧ ∀ x : U, g x.val.val = f x
  res i _ := by
    rintro ⟨g, hg, heq⟩
    exact ⟨g, fun x ↦ hg ⟨x.val, i.le x.property⟩,
      fun x ↦ heq ⟨x.val, i.le x.property⟩⟩

def holomorphicSections {n : ℕ} (I : Ideal (PolynomialRing n))
    (U : Opens (ComplexPoints I)) : Subring (U → ℂ) where
  carrier := { f | (ambientExtension I).sheafify.pred f }
  zero_mem' := (ambientExtension I).sheafifyOf ⟨0, fun _ ↦ analyticAt_const, fun _ ↦ rfl⟩
  one_mem' := (ambientExtension I).sheafifyOf ⟨1, fun _ ↦ analyticAt_const, fun _ ↦ rfl⟩
  neg_mem' := by
    intro f hf
    refine (ambientExtension I).sheafify_inductionOn' (fun a ↦ -a) ?_ hf
    rintro V a ⟨g, hg, heq⟩
    exact ⟨-g, fun x ↦ (hg x).neg, fun x ↦ congrArg Neg.neg (heq x)⟩
  add_mem' := by
    intro f g hf hg
    refine (ambientExtension I).sheafify_inductionOn₂' (ambientExtension I)
      (ambientExtension I) (fun a b ↦ a + b) ?_ hf hg
    rintro V W a b ⟨fa, ha, ea⟩ ⟨fb, hb, eb⟩
    exact ⟨fa + fb, fun x ↦ (ha ⟨x, x.2.1⟩).add (hb ⟨x, x.2.2⟩),
      fun x ↦ congrArg₂ HAdd.hAdd (ea ⟨x, x.2.1⟩) (eb ⟨x, x.2.2⟩)⟩
  mul_mem' := by
    intro f g hf hg
    refine (ambientExtension I).sheafify_inductionOn₂' (ambientExtension I)
      (ambientExtension I) (fun a b ↦ a * b) ?_ hf hg
    rintro V W a b ⟨fa, ha, ea⟩ ⟨fb, hb, eb⟩
    exact ⟨fa * fb, fun x ↦ (ha ⟨x, x.2.1⟩).mul (hb ⟨x, x.2.2⟩),
      fun x ↦ congrArg₂ HMul.hMul (ea ⟨x, x.2.1⟩) (eb ⟨x, x.2.2⟩)⟩

noncomputable def analyticRingPresheaf {n : ℕ} (I : Ideal (PolynomialRing n)) :
    (TopCat.of (ComplexPoints I)).Presheaf CommRingCat where
  obj U := CommRingCat.of (holomorphicSections I U.unop)
  map i := CommRingCat.ofHom {
    toFun := fun f ↦ ⟨fun x ↦ f.val ⟨x.val, i.unop.le x.property⟩,
      (ambientExtension I).sheafify.res i.unop _ f.2⟩
    map_one' := rfl
    map_zero' := rfl
    map_mul' _ _ := rfl
    map_add' _ _ := rfl }
  map_id _ := CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  map_comp _ _ := CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)

noncomputable def analyticStructureSheaf {n : ℕ} (I : Ideal (PolynomialRing n)) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoints I))) RingCat.{0} :=
  (sheafCompose _ (forget₂ CommRingCat RingCat)).obj
    ⟨analyticRingPresheaf I,
      (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) _).mpr
        (TopCat.subpresheafToTypes.isSheaf (ambientExtension I).sheafify)⟩

noncomputable def polynomialSection {n : ℕ} (I : Ideal (PolynomialRing n))
    (p : PolynomialRing n) : (SheafOfModules.unit (analyticStructureSheaf I)).sections :=
  PresheafOfModules.sectionsMk
    (fun U ↦ ⟨fun x ↦ MvPolynomial.eval x.val.val p,
      (ambientExtension I).sheafifyOf
        ⟨fun x ↦ MvPolynomial.eval x p,
          fun x ↦ AnalyticOnNhd.eval_mvPolynomial p x.val.val (Set.mem_univ _),
          fun _ ↦ rfl⟩⟩)
    (by intros; rfl)

noncomputable def algebraicModule {n m r : ℕ} (I : Ideal (PolynomialRing n))
    (A : Matrix (Fin m) (Fin r) (PolynomialRing n)) : ModuleCat (PolynomialRing n ⧸ I) :=
  ModuleCat.of _ ((Fin m → PolynomialRing n ⧸ I) ⧸
    LinearMap.range (A.map (Ideal.Quotient.mk I)).mulVecLin)

noncomputable def analyticModule {n m r : ℕ} (I : Ideal (PolynomialRing n))
    (A : Matrix (Fin m) (Fin r) (PolynomialRing n)) :
    SheafOfModules (analyticStructureSheaf I) := by
  let R := analyticStructureSheaf I
  let entry (i : Fin m) (j : Fin r) : SheafOfModules.unit R ⟶ SheafOfModules.unit R :=
    (SheafOfModules.unitHomEquiv _).symm (polynomialSection I (A i j))
  let col (j : Fin r) : SheafOfModules.unit R ⟶ SheafOfModules.free (Fin m) :=
    ∑ i, entry i j ≫ SheafOfModules.ιFree i
  exact cokernel ((SheafOfModules.free (R := R) (Fin m)).freeHomEquiv.symm
    (fun j : Fin r ↦ (SheafOfModules.unitHomEquiv _).toFun (col j)))

/--
MathOverflow 365794 by user45397.
https://mathoverflow.net/questions/365794

Does analytification preserve indecomposability of a coherent sheaf on an affine complex variety?

The phrase affine (algebraic) complex variety is used in the classical irreducible
sense, represented by a prime ideal in a polynomial ring in finitely many variables over ℂ.
The question says given any coherent sheaf, so the algebraic object ranges over
cokernels of all finite presentation matrices over that coordinate ring.
On the analytic side the same matrix is evaluated in the sheaf of functions
which locally extend holomorphically to the ambient complex affine space.
The sheaf cokernel gives the analytification, including for singular varieties.
In both categories indecomposability excludes the zero object and means that
every direct sum decomposition has a zero summand. Direct summands of coherent
sheaves are coherent, so this test applies in the ambient module categories.

Not stated here: the question about the individual indecomposable summands of a
finite pushforward is the follow-up special case.

For a point, both structure rings are ℂ. On three integer 2-by-2 matrices of
ranks zero, one, and two, the algebraic cokernel and the analytic stalk
cokernel both had dimensions two, one, and zero, respectively.
-/
theorem main :
    ∀ (n m r : ℕ) (I : Ideal (PolynomialRing n))
      (A : Matrix (Fin m) (Fin r) (PolynomialRing n)),
      I.IsPrime → Indecomposable (algebraicModule I A) →
        Indecomposable (analyticModule I A) := by
  sorry

end OMA.S_mo_365794
