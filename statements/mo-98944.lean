import Mathlib

/-!
# Formality of an A∞ category versus formality of its total algebra

Jan Weidner, https://mathoverflow.net/questions/98944.

If the total A∞ algebra of an A∞ category is formal, then the category is formal.

Weidner explicitly reduces to a vanishing differential in the paragraph beginning
Lets apply this to the question. We use that minimal-model formulation over an
arbitrary ground field, consistent with Weidner's related question on formality
of Ext algebras, https://mathoverflow.net/questions/96255. Over a field one can
take minimal models on the cohomology of the individual hom complexes, and their
direct sum gives a minimal model of the total algebra. The family (0, μ, μ₃, ...)
starts in arity one and has zero unary operation. The underlying graded category
in that same paragraph supplies degree-zero identities for μ. Higher operations
may take identity morphisms as inputs.

The opening description of formal linear combinations gives the direct sum of the
homogeneous morphism spaces for all ordered pairs of objects, with no finiteness
bound on objects. An operation on a tuple of homogeneous arrows vanishes if the
tuple is noncomposable and lands in the indicated endpoint summand otherwise.
Inputs are ordered along the path. In the suspended bar sign convention, operations
have degree one, functor components have degree zero, and the suspended identity
has degree minus one. The integer index of each morphism space is its suspended
cohomological degree.

As in the paragraph defining M(A), a formality witness has identity linear component
and goes to the distinguished structure with only binary multiplication. A formality
isomorphism of minimal structures can be normalized by composing with the inverse
of its linear component on the graded target. The witness for the total algebra is
an ordinary A∞ morphism. The witness for the category preserves composability and
endpoints through its zero extension.

Not stated here: the forward implication is given in the question, and the proposed
equivalence of deformation groupoids motivates the converse.

Controls compared insertion indices and Koszul signs with all consecutive blocks
through arity eight, and the binary target sum with all nonempty two-block cuts.
On the matrix units of a graded three-object category, the two suspended
associativity terms cancel for every homogeneous triple, including noncomposable
tuples. Both unit formulas were checked on every matrix unit.
-/

namespace OMA.S_mo_98944

open scoped BigOperators

universe u v w

variable {k : Type u} [Field k] {O : Type v}

abbrev Total (H : O × O × ℤ → Type w)
    [∀ a, AddCommGroup (H a)] := DirectSum (O × O × ℤ) H

variable {H : O × O × ℤ → Type w}
  [∀ a, AddCommGroup (H a)] [∀ a, Module k (H a)]

abbrev Components (k : Type u) [Field k] (A : Type*)
    [AddCommGroup A] [Module k A] :=
  (n : ℕ) → MultilinearMap k (fun _ : Fin n => A) A

noncomputable def arrowInclusion (a : O × O × ℤ) : H a →ₗ[k] Total H := by
  classical
  exact DirectSum.lof k _ H a

noncomputable def homogeneous (d : ℤ) : Submodule k (Total H) :=
  ⨆ p : O × O, (arrowInclusion (k := k) (H := H) (p.1, p.2, d)).range

def HasDegree (f : Components k (Total H)) (shift : ℤ) : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℤ) (x : Fin n → Total H),
    (∀ i, x i ∈ homogeneous (k := k) (H := H) (d i)) →
    f n x ∈ homogeneous (k := k) (H := H) ((∑ i, d i) + shift)

def RespectsObjects (f : Components k (Total H)) (shift : ℤ) : Prop :=
  ∀ (n : ℕ) (p : Fin (n + 1) → O × O) (d : Fin (n + 1) → ℤ)
    (x : (i : Fin (n + 1)) → H ((p i).1, (p i).2, d i)),
    let y := f (n + 1) (fun i => arrowInclusion (k := k) _ (x i))
    let composable := ∀ i : Fin n, (p i.castSucc).2 = (p i.succ).1
    (composable →
      y ∈ (arrowInclusion (k := k) (H := H)
        ((p 0).1, (p (Fin.last n)).2, (∑ i, d i) + shift)).range) ∧
    (¬ composable → y = 0)

def koszulSign (k : Type u) [Field k] (d : ℤ) : k := (-1 : k) ^ d.natAbs

variable {A : Type*} [AddCommGroup A] [Module k A]

/-- Apply a degree-one operation to a nonempty consecutive block, then apply the
outer operation to the resulting word. The sign comes from the preceding inputs. -/
def insertSum (outer inner : Components k A)
    (n : ℕ) (d : ℕ → ℤ) (x : ℕ → A) : A :=
  ∑ width ∈ Finset.Icc 1 n, ∑ start ∈ Finset.range (n - width + 1),
    koszulSign k (∑ j ∈ Finset.range start, d j) •
      outer (n + 1 - width) (fun i =>
        if i.val < start then x i.val
        else if i.val = start then inner width (fun j => x (start + j.val))
        else x (i.val + width - 1))

def HasIdentities (b : Components k (Total H)) : Prop :=
  ∀ o : O, ∃ e : H (o, o, -1),
    (∀ (p : O) (d : ℤ) (x : H (o, p, d)),
      b 2 ![arrowInclusion (k := k) _ e, arrowInclusion (k := k) _ x] =
        arrowInclusion (k := k) _ x) ∧
    (∀ (p : O) (d : ℤ) (x : H (p, o, d)),
      b 2 ![arrowInclusion (k := k) _ x, arrowInclusion (k := k) _ e] =
        koszulSign k (d + 1) • arrowInclusion (k := k) _ x)

/-- A minimal A∞ category presented by the zero extensions of its operations
to the suspended total morphism space. -/
structure MinimalCategory (k : Type u) [Field k] {O : Type v}
    (H : O × O × ℤ → Type w) [∀ a, AddCommGroup (H a)] [∀ a, Module k (H a)] where
  b : Components k (Total H)
  zeroArity : b 0 = 0
  minimal : b 1 = 0
  paths : RespectsObjects b 1
  identities : HasIdentities b
  stasheff : ∀ (n : ℕ) (d : ℕ → ℤ) (x : ℕ → Total H),
    (∀ i : Fin n, x i.val ∈ homogeneous (k := k) (H := H) (d i.val)) →
    insertSum b b n d x = 0

/-- The A∞ morphism equation for a target with only its binary operation. -/
def IsFormalityMorphism (b f : Components k (Total H)) : Prop :=
  f 0 = 0 ∧
  (∀ x : Fin 1 → Total H, f 1 x = x 0) ∧
  HasDegree f 0 ∧
  ∀ (n : ℕ) (d : ℕ → ℤ) (x : ℕ → Total H),
    (∀ i : Fin n, x i.val ∈ homogeneous (k := k) (H := H) (d i.val)) →
    insertSum f b n d x =
      ∑ cut ∈ Finset.Icc 1 (n - 1),
        b 2 ![f cut (fun i => x i.val),
              f (n - cut) (fun i => x (cut + i.val))]

def TotalFormal (C : MinimalCategory k H) : Prop :=
  ∃ f : Components k (Total H), IsFormalityMorphism C.b f

def CategoryFormal (C : MinimalCategory k H) : Prop :=
  ∃ f : Components k (Total H), IsFormalityMorphism C.b f ∧ RespectsObjects f 0

theorem main : ∀ C : MinimalCategory k H, TotalFormal C → CategoryFormal C := by
  sorry

end OMA.S_mo_98944
