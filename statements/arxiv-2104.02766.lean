import Mathlib

/-!
# Gauge action on fully flat colourings

Vincent Koppen, João Faria Martins and Paul Purdon Martin, *Exactly solvable models for 2+1D
topological phases derived from crossed modules of semisimple Hopf algebras*, Lemma 58.
https://arxiv.org/abs/2104.02766

The boundary and edge-side walks encode the holonomies in Definition 57.
The vertex operators preserve both flatness conditions and act by the vertex-indexed gauge group.
-/

namespace OMA.S_arxiv_2104_02766

inductive Walk {V E : Type} (src dst : E → V) : V → V → Type
  | nil (v : V) : Walk src dst v v
  | forward (e : E) {v : V} : Walk src dst (dst e) v → Walk src dst (src e) v
  | backward (e : E) {v : V} : Walk src dst (src e) v → Walk src dst (dst e) v

def holonomy {V E G : Type} [Group G] {src dst : E → V} (f : E → G) :
    {u v : V} → Walk src dst u v → G
  | _, _, .nil _ => 1
  | _, _, .forward e p => f e * holonomy f p
  | _, _, .backward e p => (f e)⁻¹ * holonomy f p

structure CellPaths (V E P : Type) where
  src : E → V
  dst : E → V
  base : P → V
  left : E → P
  right : E → P
  boundary (p : P) : Walk src dst (base p) (base p)
  leftPath (e : E) : Walk src dst (base (left e)) (src e)
  rightPath (e : E) : Walk src dst (base (right e)) (src e)

def FullyFlat {V E P G X : Type} [Group G] [Group X] [MulDistribMulAction G X]
    (D : CellPaths V E P) (c : (E → G) × (P → X)) : Prop :=
  (∀ p, holonomy c.1 (D.boundary p) = 1) ∧
    ∀ e, (holonomy c.1 (D.leftPath e))⁻¹ • c.2 (D.left e) =
      (holonomy c.1 (D.rightPath e))⁻¹ • c.2 (D.right e)

def gaugeTransform {V E P G X : Type} [Group G] [Group X] [MulDistribMulAction G X]
    (D : CellPaths V E P) (g : V → G) (c : (E → G) × (P → X)) :
    (E → G) × (P → X) :=
  (fun e => g (D.src e) * c.1 e * (g (D.dst e))⁻¹, fun p => g (D.base p) • c.2 p)

theorem main : ∀ {V E P G X : Type} [Fintype V] [Fintype E] [Fintype P]
    [Group G] [Fintype G] [Group X] [Fintype X] [MulDistribMulAction G X]
    (D : CellPaths V E P),
    ∃ action : MulAction (V → G) {c : (E → G) × (P → X) // FullyFlat D c},
      ∀ g c, (action.smul g c).val = gaugeTransform D g c.val := by
  sorry

end OMA.S_arxiv_2104_02766
