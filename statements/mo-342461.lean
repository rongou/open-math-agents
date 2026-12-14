import Mathlib

/-!
# Length of exceptional sequences

Source: https://mathoverflow.net/questions/342461
Credit: @bufoproover

Let A be a finite-dimensional algebra over a field k. An A-module means
a left A-module; no finite-dimensionality condition is imposed on the
terms of the sequence. A module M is exceptional if every A-linear
endomorphism of M is multiplication by a unique scalar in k and
Ext_A^i(M,M) vanishes for every positive integer i.

An ordered pair (M,N) is exceptional if M and N are exceptional and
Ext_A^l(N,M) vanishes for every nonnegative integer l. In degree zero
this is the vanishing of Hom_A(N,M).

A finite sequence (M₁, …, Mₜ) is exceptional if (Mᵢ,Mᵢ₊₁) is exceptional
for every 1 ≤ i < t. Only adjacent pairs are tested, repetitions are
allowed, and the condition is vacuous for the empty sequence and for
singletons.

Is t at most the number of isomorphism classes of simple left A-modules,
at least when A has finite global dimension or is representation-finite?
The statement gives the affirmative answer to the general question,
without either of the two fallback hypotheses.
-/

namespace OMA.S_mo_342461

open CategoryTheory

def Exceptional.{u} (k : Type*) [Field k] {A : Type u} [Ring A] [Algebra k A]
    (M : ModuleCat.{u} A) : Prop :=
  (∀ f : Module.End A M, ∃! c : k, ∀ x : M, f x = (algebraMap k A c) • x) ∧
    (∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext.{u} M M i))

def ExceptionalPair.{u} (k : Type*) [Field k] {A : Type u} [Ring A] [Algebra k A]
    (M N : ModuleCat.{u} A) : Prop :=
  Exceptional k M ∧ Exceptional k N ∧ Subsingleton (N ⟶ M) ∧
    (∀ l : ℕ, 0 < l → Subsingleton (Abelian.Ext.{u} N M l))

def LengthBound.{u} (k : Type*) [Field k] (A : Type u) [Ring A] [Algebra k A] : Prop :=
  ∀ L : List (ModuleCat.{u} A), List.IsChain (ExceptionalPair k) L →
    (L.length : Cardinal) ≤
      Cardinal.mk (Skeleton (ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{u} A => Simple M)))

theorem main :
    ∀ (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A] [FiniteDimensional k A],
      LengthBound k A := by
  sorry

end OMA.S_mo_342461
