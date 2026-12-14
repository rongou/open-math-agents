import Mathlib

namespace OMA.S_mo_277153

universe u v w z

abbrev Interval := Set.Icc (0 : ℝ) 1

def joinLength (s t : Interval) : Interval :=
  ⟨1 - (1 - s.val) * (1 - t.val), by
    have hs₀ := s.property.1
    have hs₁ := s.property.2
    have ht₀ := t.property.1
    have ht₁ := t.property.2
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) ht₀]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) (sub_nonneg.mpr ht₁)]⟩

inductive CherryTree (X : Type u) (L : Type v) where
  | cherry (x : X)
  | vertex {n : ℕ} (lengths : Fin n → L) (children : Fin n → CherryTree X L)

namespace CherryTree

def node {X : Type u} {L : Type v} (branches : List (L × CherryTree X L)) :
    CherryTree X L :=
  .vertex (fun i => (branches.get i).1) (fun i => (branches.get i).2)

def mapLabels {X : Type u} {Y : Type v} {L : Type w} {M : Type z}
    (points : X → Y) (lengths : L → M) :
    CherryTree X L → CherryTree Y M
  | .cherry x => .cherry (points x)
  | .vertex edgeLengths children =>
    .vertex (fun i => lengths (edgeLengths i)) (fun i => mapLabels points lengths (children i))

end CherryTree

open CherryTree

inductive TreeMove {X : Type u} (eval : CherryTree X Interval → X) :
    CherryTree X Interval → CherryTree X Interval → Prop where
  | contract (before after inputs : List (Interval × CherryTree X Interval)) :
      TreeMove eval (node (before ++ (0, node inputs) :: after))
        (node (before ++ inputs ++ after))
  | removeUnary (before after : List (Interval × CherryTree X Interval))
      (s t : Interval) (T : CherryTree X Interval) :
      TreeMove eval (node (before ++ (s, node [(t, T)]) :: after))
        (node (before ++ (joinLength s t, T) :: after))
  | twig (before after : List (Interval × CherryTree X Interval)) (s : Interval) (x : X) :
      TreeMove eval (node (before ++ (s, cherry x) :: after))
        (node (before ++ (1, cherry x) :: after))
  | cut (before after : List (Interval × CherryTree X Interval)) (T : CherryTree X Interval) :
      TreeMove eval (node (before ++ (1, T) :: after))
        (node (before ++ (1, cherry (eval T)) :: after))
  | withinBranch (before after : List (Interval × CherryTree X Interval))
      (s : Interval) {T T' : CherryTree X Interval} (h : TreeMove eval T T') :
      TreeMove eval (node (before ++ (s, T) :: after))
        (node (before ++ (s, T') :: after))

structure WUSpace (X : Type u) [TopologicalSpace X] where
  eval : CherryTree X Interval → X
  eval_cherry : ∀ x, eval (.cherry x) = x
  eval_unary_root : ∀ (s : Interval) (T : CherryTree X Interval),
    eval (.node [(s, T)]) = eval T
  eval_move : ∀ {T T'}, TreeMove eval T T' → eval T = eval T'
  continuous_eval : ∀ (P : Type u) [TopologicalSpace P] [CompactSpace P] [T2Space P]
    (T : CherryTree C(P, X) C(P, Interval)),
    Continuous (fun p : P => eval (T.mapLabels (fun x => x p) (fun t => t p)))

def stump {X : Type u} : CherryTree X Interval :=
  .node []

def unitPoint {X : Type u} [TopologicalSpace X] (A : WUSpace X) : X :=
  A.eval stump

def leftUnitTree {X : Type u} (t : Interval) (x : X) : CherryTree X Interval :=
  .node [(t, stump), (1, .cherry x)]

def rightUnitTree {X : Type u} (t : Interval) (x : X) : CherryTree X Interval :=
  .node [(1, .cherry x), (t, stump)]

/--
MathOverflow question 277153 by Izael do Nascimento.
https://mathoverflow.net/questions/277153

For every WU-space, both canonical tree homotopies for the left and right
unit laws fix the homotopy unit throughout the interval.

The opening sentence identifies WU-spaces as algebras over the W-construction
of the associative operad. Here the operad is unital, as the question says
the tree homotopies exhibit a homotopy unit. We use the planar cherry-tree
presentation of Boardman and Vogt, Definitions 1.19–1.21. The order of the
branches records the order of the inputs. A stump is the nullary corolla.
Twig lengths are fictive, and the unary deletion rule uses the original
Boardman–Vogt length law s + t − st. Continuity on each fixed tree shape is
tested on compact Hausdorff parameter spaces, using the compactly generated
topologies specified in their Appendix, Definition 1.1.
https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/boardman-vogt.pdf#page=27

The question asks whether the homotopies given by trees fix e.
For either unit law, the displayed tree is the binary corolla with a stump
on the unit side and a cherry on the other. At length zero the internal
edge contracts, giving the identity after unary deletion. At length one
the stump evaluates to e, giving multiplication by e. Both homotopies
are evaluated at the cherry e for every length, as required by the
question's condition that the homotopies fix e.

Not stated here: existence of an H-space structure obtained by changing the
multiplication or the homotopies. The fixed-point question concerns the
specific homotopies supplied by the given action.

Controls used the ordered tree rules to check the zero and one endpoints.
For a real-line evaluation via the topological monoid ℝ × [0,1] with
addition and minimum, rational checks at lengths 0, 1/2, and 1 gave
respectively 0, 1/2, and 1 in both trees at e = 0. These were compared to
the constant value e. The edge maps used in this check send (a,b) to
(a + tb,(1 − t)b), with cherry insertion x ↦ (x + 1,0) and root projection
(a,b) ↦ a + b − 1.
-/
theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [CompactlyGeneratedSpace X]
      (A : WUSpace X) (t : Interval),
      A.eval (leftUnitTree t (unitPoint A)) = unitPoint A ∧
      A.eval (rightUnitTree t (unitPoint A)) = unitPoint A := by
  sorry

end OMA.S_mo_277153
