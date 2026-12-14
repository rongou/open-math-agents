import Mathlib
/-! # Non-invertible map between locally trivial principal bundles
https://mathoverflow.net/questions/448365

On the site of types we write the pullbacks and the regular bundle as types of pairs. A single covering arrow suffices for the counterexample.
-/
namespace OMA.S_mo_448365
open CategoryTheory

def FiberProd {P U X : Type} (p : P → X) (j : U → X) := {w : U × P // j w.1 = p w.2}

def TrivialOn {P U X G : Type} [Group G] [MulAction G P] (p : P → X) (j : U → X) : Prop :=
  ∃ e : FiberProd p j ≃ U × G, (∀ w, (e w).1 = w.val.1) ∧
    ∀ (g : G) (w v : FiberProd p j), v.val = (w.val.1, g • w.val.2) → e v = ((e w).1, g * (e w).2)

theorem main : ∀ (J : GrothendieckTopology Type) (X U G P Q : Type) [Group G] [MulAction G P] [MulAction G Q]
    (j : U → X) (p : P → X) (q : Q → X) (f : P → Q),
    Sieve.generate (Presieve.singleton (↾j)) ∈ J X →
    (∀ (g : G) (x : P), p (g • x) = p x) → (∀ (g : G) (y : Q), q (g • y) = q y) →
    TrivialOn (G := G) p j → TrivialOn (G := G) q j →
    (∀ x, q (f x) = p x) → (∀ (g : G) (x : P), f (g • x) = g • f x) → Function.Bijective f := by sorry
end OMA.S_mo_448365
