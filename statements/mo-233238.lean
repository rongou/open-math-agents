import Mathlib

/-!
# Reflexive sheaf and flatness

MathOverflow question by Ron, https://mathoverflow.net/questions/233238
Credit: @evnsnclr

Let f be a proper flat morphism of noetherian schemes and let F be a coherent
sheaf of modules on its source. If the pullback of F to every fiber of f is a
nonzero sheaf, is the double dual of F flat over the target?

In the sentence 'Let F be a coherent sheaf on X non-zero on every fibers of f',
coherence means local finite presentation as an O_X-module, which is
equivalent to coherence on a noetherian scheme. Nonzero on every fiber means
that the pullback to each scheme-theoretic fiber is not a zero object.

In 'Is it true that F double dual is going to be flat over Y?', the dual is
the sheaf Hom into O_X. Duals of coherent sheaves on a noetherian scheme are
coherent, and their stalks are the module duals over the source local rings
because localization commutes with Hom out of a finitely presented module.
Thus two module duals compute the stalks of the sheaf double dual. Flatness
over Y means flatness at every source stalk after restricting scalars along
the corresponding local ring map from Y.

Mohan's comment gives the identity morphism of a smooth scheme as the
counterexample setup.
https://mathoverflow.net/questions/233238#comment-576971
As a control, take affine 3-space over the field of two elements and the
sheaf associated to the kernel of the row (x, y, z) on the polynomial ring.
This kernel is reflexive since it is a kernel between finite free modules
over a domain. Its rank is two and its stalk at the origin needs three
generators. The kernel has full support, so the sheaf is nonzero on every
fiber of the identity by Nakayama's lemma. Enumerating triples of linear
forms over the field of two elements gave a three-dimensional space of
linear syzygies, and evaluating the row at every nonzero rational point gave
kernel dimension two.

Not stated here: The request for conditions on f is open-ended. Ron's later
comment describes a separate question about the double dual of a top exterior
power of a pure sheaf that is already flat over the base.
-/

namespace OMA.S_mo_233238

open CategoryTheory AlgebraicGeometry

universe u

/-- Flatness of a coherent sheaf's double-dual stalk over the base local ring. -/
def doubleDualStalkFlat {X Y : Scheme.{u}} (f : X ⟶ Y) (F : X.Modules) (x : X) : Prop :=
  let R := X.presheaf.stalk x
  letI : Module R (F.presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  let M := Module.Dual R (Module.Dual R (F.presheaf.stalk x))
  letI := Module.compHom M (f.stalkMap x).hom
  Module.Flat (Y.presheaf.stalk (f x)) M

theorem main : ∀ {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [IsProper f] [AlgebraicGeometry.Flat f]
    (F : X.Modules) [SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) F]
    (_hF : ∀ y : Y, ¬ Limits.IsZero ((Scheme.Modules.pullback (f.fiberι y)).obj F)),
    ∀ x : X, doubleDualStalkFlat f F x := by
  sorry

end OMA.S_mo_233238
