import Mathlib

namespace OMA.S_mo_294964

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable def padicBase (p : ℕ) [Fact p.Prime] : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} ℤ_[p]))

noncomputable def reduction (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Spec (CommRingCat.of (ULift.{u} (ZMod (p ^ n)))) ⟶ padicBase p :=
  Spec.map (CommRingCat.ofHom (PadicInt.toZModPow (p := p) n).ulift)

noncomputable def residueInclusion (p : ℕ) [Fact p.Prime] :
    Spec (CommRingCat.of (ULift.{u} (ZMod p))) ⟶ padicBase p :=
  Spec.map (CommRingCat.ofHom (PadicInt.toZMod (p := p)).ulift)

noncomputable def specialFiber {p : ℕ} [Fact p.Prime] {X : Scheme.{u}}
    (f : X ⟶ padicBase p) : Scheme.{u} :=
  pullback f (residueInclusion p)

def FlatCompletion {p : ℕ} [Fact p.Prime] {X : Scheme.{u}}
    (f : X ⟶ padicBase p) : Prop :=
  ∀ n : ℕ, Flat (pullback.snd f (reduction p (n + 1)))

noncomputable def structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

def IsLineBundle {X : Scheme.{u}} (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (L.restrict U.ι ≅ structureModule U.toScheme)

noncomputable def tensorPower {X : Scheme.{u}} (L : X.Modules) : ℕ → X.Modules
  | 0 => structureModule X
  | n + 1 =>
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
        ((Scheme.Modules.toPresheafOfModules X).obj (tensorPower L n))
        ((Scheme.Modules.toPresheafOfModules X).obj L))

def GeneratesAt {X : Scheme.{u}} {M : X.Modules}
    (s : structureModule X ⟶ M) (x : X) : Prop :=
  ∃ V : X.Opens, x ∈ V ∧ IsIso ((Scheme.Modules.restrictFunctor V.ι).map s)

def HasAmpleLineBundle (X : Scheme.{u}) : Prop :=
  CompactSpace X ∧ ∃ L : X.Modules, IsLineBundle L ∧
    ∀ x : X, ∃ (n : ℕ) (_ : 0 < n) (s : structureModule X ⟶ tensorPower L n)
        (U : X.Opens), IsAffineOpen U ∧ x ∈ U ∧ ∀ y : X, y ∈ U ↔ GeneratesAt s y

noncomputable def completionOnEtale {p : ℕ} [Fact p.Prime] {X : Scheme.{u}}
    (f : X ⟶ padicBase p) : X.Etale ⥤ (specialFiber f).Etale := by
  let i : specialFiber f ⟶ X := pullback.fst f (residueInclusion p)
  letI : MorphismProperty.HasPullbacksAlong @Etale i := ⟨fun _ _ => inferInstance⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong @Etale i :=
    ⟨fun square h => Etale.etale_isStableUnderBaseChange.of_isPullback square h⟩
  exact MorphismProperty.Over.pullback @Etale ⊤ i

/--
MathOverflow question 294964, asked by user92332.
https://mathoverflow.net/questions/294964

Does p-adic completion induce an equivalence of small étale sites from the
algebraization X to its formal completion?

The sentence granting an algebraic ℤₚ-scheme X with the given completion
lets us index the statement by X over Spec ℤₚ. Algebraic is interpreted as
finite type. The flatness condition from the opening sentence is expressed
by flatness over ℤ/pⁿ at every positive level, using the adic local flatness
criterion in Proposition 3.3. https://arxiv.org/abs/math/0605115

The ample line bundle in the opening sentence is locally free of rank one.
Ampleness means that the special fiber is quasi-compact and is covered by
affine nonvanishing loci of sections of positive tensor powers.
https://stacks.math.columbia.edu/tag/01PS

The question about étale sites uses the small site of adic étale morphisms
on the formal side. Reduction identifies it with the small étale site of
the special fiber, as in Achinger's comment and Theorem 3.4.6. Under this
identification the completion functor is pullback to the special fiber.
Site equivalence means categorical equivalence and preservation and
reflection of covering sieves.
https://arxiv.org/abs/math/0504256
https://mathoverflow.net/questions/294964#comment732623_294964

For p = 2 and p = 3, enumeration of nonzero pairs modulo scalar multiplication
gives 3 and 4 rational points on the special fiber of the projective line.
In both residue fields, enumeration also gives zero solutions to p times
a = 1. In fact p is zero over the entire special fiber, so inverting it
makes the pullback of the generic open empty. The generic open has the
rational point [1:0] over the fraction field in each case. Its empty sieve
becomes covering after pullback even though it fails to cover the generic open.

Not stated here: the finite étale site comparison and the ℓ-adic cohomology
comparison with Tate twists are the other parts of the question.
-/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) (f : X ⟶ padicBase p)
      [LocallyOfFiniteType f] [QuasiCompact f],
    FlatCompletion f → HasAmpleLineBundle (specialFiber f) →
    (completionOnEtale f).IsEquivalence ∧
      ∀ (U : X.Etale) (S : Sieve U),
        S ∈ X.smallEtaleTopology U ↔
          S.functorPushforward (completionOnEtale f) ∈
            (specialFiber f).smallEtaleTopology ((completionOnEtale f).obj U) := by
  sorry

end OMA.S_mo_294964
