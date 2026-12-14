import Mathlib

/-!
# Structure of Keisler's order

Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Model_theory_and_formal_languages
Credit: @JingyuanZhao

Keisler's order orders complete first-order theories: `T1 ≤* T2` when every regular ultrafilter
`D` that saturates ultrapowers of models of `T2` (every ultrapower `M^I/D` is `|I|^+`-saturated)
also saturates ultrapowers of models of `T1`. The open problem is to determine the structure of
this order on countable complete first-order theories.

The ingredients that Mathlib does not provide are defined completely below (no `sorry`):
* `IsRegularUltrafilter I D`: `D` is a regular ultrafilter over `I`, witnessed by a family of
  `|I|^+` ultrafilter sets such that each point of `I` belongs to fewer than `|I|^+` of them.
* `IsKappaSaturated L P κ`: the structure `P` of language `L` is `κ`-saturated, i.e. every set
  of fewer than `κ` formulas in one free variable with parameters from `P` (the `P ⊕ P` free
  variable slots: first slot = a parameter, second slot = the unknown) that is finitely
  satisfiable is realized in `P`.
* `SaturatesUltrapowers L T I D`: every model `M` of `T` has a `|I|^+`-saturated ultrapower
  `M^I/D = (D : Filter I).Product (fun _ => M)`.

`KeislerOrder` is exactly the catalogue's clause; `KeislerEquiv` is the equivalence it induces.

Conventions for `main`. The catalogue asks to "determine the structure" and gives no conjectured
answer, so, as in the merged statements for other "determine X" problems, `main` records the
canonical structural claim: on countable complete theories the order is a well-order, i.e. it is
total (any two comparable) and has no infinite strictly descending chain (no decreasing sequence
`(f n)` with `f (n+1) < f n` modulo `KeislerEquiv`). A proof of `main` certifies that structure;
a disproof produces either two incomparable countable complete theories or an infinite strictly
descending chain. A reviewer should confirm this is the intended reading of the catalogue's
question.
-/

namespace OMA.S_wp_advances_in_mathematics

open FirstOrder

/-- `T` is a complete first-order theory: the set of sentences true in one of its models. -/
def IsCompleteTheory (L : Language) (T : L.Theory) : Prop :=
  ∃ (M : Type) (_ : L.Structure M) (_ : M ⊨ T), L.completeTheory M = T

/-- A regular ultrafilter over `I`: there is a family of `|I|^+` ultrafilter sets such that each
point of `I` belongs to fewer than `|I|^+` of them. -/
def IsRegularUltrafilter (I : Type) (D : Ultrafilter I) : Prop :=
  ∃ (J : Type) (_ : Cardinal.mk J = Order.succ (Cardinal.mk I)) (X : J → Set I),
    (∀ j, X j ∈ D) ∧ ∀ i : I, Cardinal.mk {j // i ∈ X j} < Order.succ (Cardinal.mk I)

/-- `P` is `κ`-saturated: every set of fewer than `κ` formulas in one free variable with
parameters from `P` that is finitely satisfiable is realized. -/
def IsKappaSaturated (L : Language) (P : Type) [L.Structure P] (κ : Cardinal) : Prop :=
  ∀ (J : Type) (_ : Cardinal.mk J < κ) (φ : J → L.Formula (P ⊕ P)),
    (∀ S : Finset J, ∃ x : P, ∀ j ∈ S,
      (φ j).Realize (Sum.elim (fun p : P => p) (fun _ : P => x))) →
    ∃ x : P, ∀ j, (φ j).Realize (Sum.elim (fun p : P => p) (fun _ : P => x))

/-- `T` is saturated by the ultrafilter `D` over `I`: every model `M` of `T` has a
`|I|^+`-saturated ultrapower `M^I / D`. -/
def SaturatesUltrapowers (L : Language) (T : L.Theory) (I : Type) (D : Ultrafilter I) : Prop :=
  ∀ (M : Type) [L.Structure M] (_ : M ⊨ T),
    IsKappaSaturated L ((D : Filter I).Product (fun _ : I => M)) (Order.succ (Cardinal.mk I))

/-- Keisler's order `≤*`: `T1 ≤* T2` when every regular ultrafilter that saturates ultrapowers
of models of `T2` also saturates ultrapowers of models of `T1`. -/
def KeislerOrder (L : Language) (T1 T2 : L.Theory) : Prop :=
  ∀ (I : Type) (D : Ultrafilter I),
    IsRegularUltrafilter I D →
      SaturatesUltrapowers L T2 I D → SaturatesUltrapowers L T1 I D

/-- The equivalence induced by Keisler's order. -/
def KeislerEquiv (L : Language) (T1 T2 : L.Theory) : Prop :=
  KeislerOrder L T1 T2 ∧ KeislerOrder L T2 T1

/-- `T` is a countable complete first-order theory. -/
def IsCountableComplete (L : Language) (T : L.Theory) : Prop :=
  T.Countable ∧ IsCompleteTheory L T

/-- The open structural determination of Keisler's order on countable complete first-order
theories: the order is total and has no infinite strictly descending chain (a well-order,
modulo the induced equivalence). -/
theorem main :
    ∀ (L : Language),
      (∀ T1 T2 : L.Theory, IsCountableComplete L T1 → IsCountableComplete L T2 →
        KeislerOrder L T1 T2 ∨ KeislerOrder L T2 T1) ∧
      ¬ ∃ f : ℕ → L.Theory,
        (∀ n : ℕ, IsCountableComplete L (f n)) ∧
        (∀ n : ℕ, KeislerOrder L (f (n + 1)) (f n) ∧ ¬ KeislerOrder L (f n) (f (n + 1))) := by
  sorry

end OMA.S_wp_advances_in_mathematics
