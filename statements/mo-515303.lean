import Mathlib

/-!
# What's the consistency of parameter free indistinguishability of acyclic hereditarily singletons?

Source: https://mathoverflow.net/questions/515303
Credit: @bufoproover

Take Z to be Zermelo set theory with Extensionality, Empty Set, Pairing,
Union, Power Set, Infinity, and full Separation with parameters, but without
Choice or Replacement. Omit Regularity and add the assertion that every
set s has a transitive closure Tc(s), the least transitive superset of s
under inclusion.

Call x an acyclic hereditarily singleton set (AHS) if x is a singleton and
every y in Tc(x) is a singleton and does not belong to Tc(y). Add the
assertion that an AHS set exists. Is it relatively consistent to add the
following schema, and what is the consistency strength of the extension
relative to this base? For every formula φ in the pure membership language
whose only allowed free variable is a, and every AHS set x, φ holds with
a assigned x if and only if it holds with a assigned P(x), the unique
element of x. No parameters are allowed in φ, and P is not a language symbol.

The single binary symbol of Mathlib's graph language is interpreted as
membership; no graph axioms are imposed. In Separation, free-variable
indices are zero-based: index 0 is the element being tested, followed by
any finite tuple of parameters. In the added schema the sole free-variable
index is the element of Unit. Consistency is expressed as existence of an
ordinary nonempty first-order model, with no well-foundedness or transitivity
requirement on the model. The affirmative relative-consistency claim is
that the base and its extension are equiconsistent.
-/

namespace OMA.S_mo_515303

open FirstOrder

abbrev membershipLanguage := Language.graph

variable {M : Type} [membershipLanguage.Structure M]

def members (x : M) : Set M :=
  {y | Language.Structure.RelMap (L := membershipLanguage) Language.adj ![y, x]}

def TransitiveSet (t : M) : Prop :=
  ∀ y ∈ members t, members y ⊆ members t

def IsTransitiveClosure (s t : M) : Prop :=
  TransitiveSet t ∧ members s ⊆ members t ∧
    ∀ u : M, TransitiveSet u → members s ⊆ members u → members t ⊆ members u

def InTransitiveClosure (y s : M) : Prop :=
  ∃ t : M, IsTransitiveClosure s t ∧ y ∈ members t

def SingletonSet (x : M) : Prop :=
  ∃! y : M, y ∈ members x

def AHS (x : M) : Prop :=
  SingletonSet x ∧
    ∀ y : M, InTransitiveClosure y x →
      SingletonSet y ∧ ¬ InTransitiveClosure y y

def ModelsBase : Prop :=
  (∀ a b : M, (∀ z : M, z ∈ members a ↔ z ∈ members b) → a = b) ∧
  (∃ e : M, ∀ z : M, z ∉ members e) ∧
  (∀ a b : M, ∃ c : M, ∀ z : M, z ∈ members c ↔ z = a ∨ z = b) ∧
  (∀ a : M, ∃ u : M, ∀ z : M,
    z ∈ members u ↔ ∃ y : M, y ∈ members a ∧ z ∈ members y) ∧
  (∀ a : M, ∃ p : M, ∀ z : M, z ∈ members p ↔ members z ⊆ members a) ∧
  (∃ i e : M, (∀ z : M, z ∉ members e) ∧ e ∈ members i ∧
    ∀ x ∈ members i, ∃ s ∈ members i,
      ∀ z : M, z ∈ members s ↔ z ∈ members x ∨ z = x) ∧
  (∀ (n : ℕ) (φ : membershipLanguage.Formula (Fin (n + 1)))
      (p : Fin n → M) (a : M), ∃ b : M, ∀ x : M,
        x ∈ members b ↔ x ∈ members a ∧ φ.Realize (Fin.cons x p)) ∧
  (∀ s : M, ∃ t : M, IsTransitiveClosure s t) ∧
  (∃ x : M, AHS x)

def ModelsSchema : Prop :=
  ∀ (φ : membershipLanguage.Formula Unit) (x : M), AHS x →
    ∀ y ∈ members x, φ.Realize (fun _ => x) ↔ φ.Realize (fun _ => y)

theorem main :
    (∃ (M : Type) (s : membershipLanguage.Structure M), @ModelsBase M s) ↔
    (∃ (M : Type) (s : membershipLanguage.Structure M),
      @ModelsBase M s ∧ @ModelsSchema M s) := by
  sorry

end OMA.S_mo_515303
