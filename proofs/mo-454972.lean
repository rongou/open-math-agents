import OMAStatements.S_mo_454972

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_454972

universe u

namespace OMA

abbrev recoveryTestField := CommRingCat.of (ULift.{u} ℝ)
abbrev recoveryTestZero := CommRingCat.of PUnit.{u + 1}

lemma recoveryTestCountable (A : FpRing.{u}) : Countable A.obj := by
  have : Algebra.FinitePresentation ℤ A.obj := A.property
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℤ A.obj)
  have : Countable (Fin n →₀ ℕ) := Finsupp.equivFunOnFinite.injective.countable
  have : Countable ((Fin n →₀ ℕ) →₀ ℤ) := (Finsupp.graph_injective _ _).countable
  have : Countable (MvPolynomial (Fin n) ℤ) :=
    (AddMonoidAlgebra.coeff_injective (R := ℤ) (M := Fin n →₀ ℕ)).countable
  exact hf.countable

lemma recoveryTestTrivial (A : FpRing.{u}) (f : recoveryTestField.{u} ⟶ A.obj) :
    Subsingleton A.obj := by
  rcases subsingleton_or_nontrivial A.obj with h | h
  · exact h
  · have : Countable A.obj := recoveryTestCountable A
    have hi : Function.Injective f.hom := f.hom.injective
    have h' : Countable (ULift.{u} ℝ) := hi.countable
    exact (not_countable h').elim

lemma recoveryTestZeroTarget (A : FpRing.{u}) (f : recoveryTestZero.{u} ⟶ A.obj) :
    Subsingleton A.obj := by
  have h : (0 : A.obj) = 1 := by
    rw [← f.hom.map_zero, ← f.hom.map_one]
  exact subsingleton_of_zero_eq_one h

def recoveryTestConst (R S : CommRingCat.{u}) (h : Subsingleton S) : R ⟶ S :=
  CommRingCat.ofHom { toFun := fun _ => 0
                      map_zero' := rfl
                      map_one' := h.elim _ _
                      map_mul' := fun _ _ => h.elim _ _
                      map_add' := fun _ _ => h.elim _ _ }

lemma recoveryTestHomEq (R S : CommRingCat.{u}) (h : Subsingleton S) (f g : R ⟶ S) : f = g := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact h.elim _ _

lemma recoveryTestIso : Nonempty (restrictedSpec (recoveryTestZero.{u}) ≅
    restrictedSpec (recoveryTestField.{u})) := by
  refine ⟨NatIso.ofComponents (fun A => Equiv.toIso ?_) ?_⟩
  · change (recoveryTestZero.{u} ⟶ A.obj) ≃ (recoveryTestField.{u} ⟶ A.obj)
    exact { toFun := fun f => recoveryTestConst _ _ (recoveryTestZeroTarget A f)
            invFun := fun f => recoveryTestConst _ _ (recoveryTestTrivial A f)
            left_inv := fun f => recoveryTestHomEq _ _ (recoveryTestZeroTarget A f) _ _
            right_inv := fun f => recoveryTestHomEq _ _ (recoveryTestTrivial A f) _ _ }
  · intro A B k
    apply TypeCat.homEquiv.injective
    funext f
    exact recoveryTestHomEq _ _ (recoveryTestZeroTarget B (f ≫ k.hom)) _ _

lemma recoveryTestEmpty {X : TopCat.{u}} [IsEmpty X] (F G : TopCat.Sheaf (Type u) X) :
    Subsingleton (F ⟶ G) := by
  constructor
  intro f g
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  have h : U.unop = ⊥ := by
    ext x
    exact isEmptyElim x
  exact (TopCat.Sheaf.isTerminalOfEqEmpty G h).hom_ext _ _

lemma recoveryTestNotThin {X : TopCat.{u}} (x : X) :
    ∃ F : TopCat.Sheaf (Type u) X, ¬ Subsingleton (F ⟶ F) := by
  let F : TopCat.Sheaf (Type u) X := TopCat.sheafToType X (ULift.{u} Bool)
  let m : F ⟶ F := ⟨{
    app := fun _ => TypeCat.ofHom (fun _ _ => ULift.up true)
    naturality := by intros; rfl }⟩
  refine ⟨F, fun h => ?_⟩
  have hm : m = 𝟙 F := h.elim _ _
  have hh := congrArg (fun a : F ⟶ F => a.hom.app (Opposite.op ⊤) (fun _ => ULift.up false)
    ⟨x, Set.mem_univ x⟩) hm
  change ULift.up true = ULift.up false at hh
  exact Bool.noConfusion (congrArg ULift.down hh)

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454972.main) := by
  rintro ⟨recover, hIso, hRecover⟩
  obtain ⟨ez⟩ := hRecover OMA.recoveryTestZero
  obtain ⟨er⟩ := hRecover OMA.recoveryTestField
  obtain ⟨e⟩ := hIso _ _ OMA.recoveryTestIso
  let E := (er.symm.trans e.symm).trans ez
  have : IsEmpty (PrimeSpectrum OMA.recoveryTestZero) := ⟨fun p => p.isPrime.ne_top
    ((Ideal.eq_top_iff_one _).mpr (by
      rw [show (1 : OMA.recoveryTestZero) = 0 from Subsingleton.elim _ _]
      exact p.asIdeal.zero_mem))⟩
  obtain ⟨F, hF⟩ := OMA.recoveryTestNotThin
    (X := TopCat.of (PrimeSpectrum OMA.recoveryTestField)) ⟨⊥, inferInstance⟩
  apply hF
  constructor
  intro f g
  exact E.functor.map_injective ((OMA.recoveryTestEmpty _ _).elim _ _)
