import Mathlib.Topology.Sheaves.Stalks

/-!
# Injectivity of the canonical map from global sections of a sheaf to the product of stalks

Source: https://mathoverflow.net/questions/93298, first comment on the question ("the
canonical morphism $F(X) \to \prod_{x \in X} F(x)$ is injective").

In Mathlib, a sheaf of types on a topological space `X : TopCat.{0}` is
`F : TopCat.Sheaf (Type 0) X`, its global sections are `F.val.obj (Opposite.op ⊤)`, and the
germ of a global section `s` at `x : X` is `F.presheaf.germ ⊤ x trivial s : F.presheaf.stalk x`.
We state that the canonical map `s ↦ (fun x => F.presheaf.germ ⊤ x trivial s)` from global
sections to the product of all stalks is injective.

Credit: @yhay81

Not stated here: naming the Grothendieck pretopologies on schemes in the question body or
sheafification with respect to those topologies.
-/

namespace OMA.S_mo_93298

open CategoryTheory Opposite TopCat

theorem main :
    ∀ (X : TopCat.{0}) (F : TopCat.Sheaf (Type 0) X),
      Function.Injective (fun (s : F.val.obj (op ⊤)) =>
        fun x : X => F.presheaf.germ ⊤ x trivial s) := by
  sorry

end OMA.S_mo_93298
