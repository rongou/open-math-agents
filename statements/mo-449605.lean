import Mathlib

namespace OMA.S_mo_449605

open CategoryTheory MonoidalCategory

universe v u

/-- Tensor expressions in the algebra and module colors. False denotes the algebra color. -/
inductive TensorTree where
  | unit
  | leaf (color : Bool)
  | node (left right : TensorTree)

def TensorTree.markedInputs : TensorTree → ℕ
  | .unit => 0
  | .leaf color => color.toNat
  | .node left right => left.markedInputs + right.markedInputs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

def colorObject (A M : C) : Bool → C
  | false => A
  | true => M

def TensorTree.eval (A M : C) : TensorTree → C
  | .unit => 𝟙_ C
  | .leaf color => colorObject A M color
  | .node left right => left.eval A M ⊗ right.eval A M

variable [BraidedCategory C]

/-- The evaluations of elementary moves of unital parenthesized braids.
Their inverses and composites are respected whenever these generators are respected. -/
inductive BraidMove (A M : C) :
    (s t : TensorTree) → (s.eval A M ⟶ t.eval A M) → Prop where
  | reassociate (s t r : TensorTree) :
      BraidMove A M (.node (.node s t) r) (.node s (.node t r))
        (α_ (s.eval A M) (t.eval A M) (r.eval A M)).hom
  | cross (s t : TensorTree) :
      BraidMove A M (.node s t) (.node t s) (β_ (s.eval A M) (t.eval A M)).hom
  | removeLeftUnit (s : TensorTree) :
      BraidMove A M (.node .unit s) s (λ_ (s.eval A M)).hom
  | removeRightUnit (s : TensorTree) :
      BraidMove A M (.node s .unit) s (ρ_ (s.eval A M)).hom
  | tensorLeft {s t : TensorTree} {f : s.eval A M ⟶ t.eval A M}
      (r : TensorTree) (move : BraidMove A M s t f) :
      BraidMove A M (.node r s) (.node r t) (r.eval A M ◁ f)
  | tensorRight {s t : TensorTree} {f : s.eval A M ⟶ t.eval A M}
      (r : TensorTree) (move : BraidMove A M s t f) :
      BraidMove A M (.node s r) (.node t r) (f ▷ r.eval A M)

/-- An algebra over the two-colored module operad of unital parenthesized braids, over
the parenthesized-braid operad acting on the braided monoidal category. Each operation
has no marked input for algebra output or one marked input for module output.
Grafting at a binary vertex gives substitution, and reordering the labeled inputs is
read using their colors in braid order. The algebra and the specified left action
are fixed on the nullary and binary generators. -/
structure E2ModuleStructure (A M : C) [MonObj A] (action : A ⊗ M ⟶ M) where
  operation (t : TensorTree) (color : Bool) (h : t.markedInputs = color.toNat) :
    t.eval A M ⟶ colorObject A M color
  identity (color : Bool) : operation (.leaf color) color rfl = 𝟙 (colorObject A M color)
  unit : operation .unit false rfl = MonObj.one (X := A)
  multiplication : operation (.node (.leaf false) (.leaf false)) false rfl = MonObj.mul (X := A)
  leftAction : operation (.node (.leaf false) (.leaf true)) true rfl = action
  substitution (s t : TensorTree) (left right output : Bool)
      (hs : s.markedInputs = left.toNat) (ht : t.markedInputs = right.toNat)
      (h : left.toNat + right.toNat = output.toNat) :
    operation (.node s t) output (by
      change s.markedInputs + t.markedInputs = output.toNat
      rw [hs, ht, h]) =
      (operation s left hs ⊗ₘ operation t right ht) ≫
        operation (.node (.leaf left) (.leaf right)) output h
  equivariance {s t : TensorTree} {f : s.eval A M ⟶ t.eval A M}
      (move : BraidMove A M s t f) (color : Bool)
      (hs : s.markedInputs = color.toNat) (ht : t.markedInputs = color.toNat) :
    f ≫ operation t color ht = operation s color hs

/--
H.Yang, https://mathoverflow.net/questions/449605

A left module over a commutative monoid in a braided monoidal category is local if and
only if its action extends to an operadic E₂-module structure over that monoid.
The opening paragraph identifies the E₂-algebra with a commutative monoid. The
definition of locality uses the given left action and crosses the algebra past the
module and then the module past the algebra before acting.

The request for an argument in the language of operads is interpreted using the
two-colored module construction of Higher Algebra §3.3.3 and the unital
parenthesized-braid model of the little 2-disks operad. Operations with module output
have exactly one module input, and the operation with the algebra input to its
left restricts to the specified action of the question. The hom-sets of the ambient
category are discrete, so paths between operadic operations impose equalities
after transport by the ambient braiding and coherence isomorphisms. See Higher Algebra (https://www.math.ias.edu/~lurie/papers/HA.pdf) and
Horel, Profinite completion of operads and the Grothendieck–Teichmüller group,
Proposition 6.4 (https://arxiv.org/abs/1504.01605).

Controls compared the double braiding with the two binary crossing conditions on
basis elements of the regular and degree-shifted modules over the graded dual
numbers with braiding scalar 2^(ij) in degrees i and j. Both conditions held on
the regular module and both failed on the module shifted up by one degree. The right
action used for these checks was the left action precomposed with the crossing from
module–algebra order.

Not stated here: The E₁-algebra follow-up asks how to interpret E₂-module terminology
for an algebra without the commutative monoid structure of the central question.
-/
theorem main :
    ∀ (A : C) [MonObj A] [IsCommMonObj A] (M : C) [ModObj A M],
      (β_ A M).hom ≫ (β_ M A).hom ≫ ModObj.smul (M := A) (X := M) =
        ModObj.smul (M := A) (X := M) ↔
      Nonempty (E2ModuleStructure A M (ModObj.smul (M := A) (X := M))) := by
  sorry

end OMA.S_mo_449605
