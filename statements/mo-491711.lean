import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# The Rudin–Keisler preorder on ultrafilters

Source: https://mathoverflow.net/questions/491711 (question body, opening paragraph).
Credit: @yhay81

The question introduces the Rudin–Keisler preorder on pairs $(X, \mathcal{U})$ of a set $X$
and an ultrafilter $\mathcal{U}$ on $X$: $(X, \mathcal{U}) \le_{\mathrm{RK}} (Y, \mathcal{V})$
iff there exists a function $f : Y \to X$ with $f(\mathcal{V}) = \mathcal{U}$. Here we state
that $\le_{\mathrm{RK}}$ is reflexive and transitive (a preorder), that every principal
ultrafilter `pure x` lies below every ultrafilter `(Y, V)`, and that every ultrafilter below
a principal ultrafilter is principal.

Not stated here: the analogous pushforward preorder on sheaves asked about in the question.
-/

namespace OMA.S_mo_491711

def RK {X Y : Type} (U : Ultrafilter X) (V : Ultrafilter Y) : Prop :=
  ∃ f : Y → X, V.map f = U

theorem main :
    (∀ (X : Type) (U : Ultrafilter X), RK U U) ∧
    (∀ (X Y Z : Type) (U : Ultrafilter X) (V : Ultrafilter Y) (W : Ultrafilter Z),
      RK U V → RK V W → RK U W) ∧
    (∀ (X Y : Type) (x : X) (V : Ultrafilter Y), RK (pure x) V) ∧
    (∀ (X Y : Type) (U : Ultrafilter X) (y : Y), RK U (pure y) → ∃ x : X, U = pure x) := by
  sorry

end OMA.S_mo_491711
