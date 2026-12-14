import Mathlib.Algebra.Ring.Defs

namespace OMA.S_mo_325898

/-!
# Construction of a K(pi, 1)-space from Top-Dimensional Strata of a CW Sphere (MO 325898)

Consider a finite CW-complex structure on the d-dimensional sphere S^d, and let K be S^d
with all strata of codimension at least 2 removed, keeping only the open d-cells and
open (d-1)-cells. The top two strata determine a finite connected dual multigraph
G = (V, E, src, tgt) whose vertices V are the d-cells and whose edges E are the
two-sided (d-1)-cells.

We formalize from first principles:
1. The (d, d-1)-stratum space StratumSpace R d G (open d-cells parameterized by Fin d -> R
   glued to (d-1)-cell bicollars parameterized by R x (Fin (d-1) -> R)) admits an explicit
   strong deformation retraction onto the embedded dual graph DualGraphSpace R G.
2. For any finite connected dual multigraph G with basepoint v0, there exists a spanning
   tree T of G with |T| + 1 = |V| and |E \ T| + |V| = |E| + 1, such that the edge-path
   fundamental group Pi1 G v0 is explicitly isomorphic to the free group
   FreeGroup (NonTreeEdge G T) (certified by its universal property).
3. The universal covering graph UnivCoverVert G v0 is a connected, acyclic, geodesically
   contractible tree carrying a free, fiber-preserving deck transformation action of
   Pi1 G v0 that acts simply transitively on the base fiber, establishing that K is a
   K(pi, 1)-space with free fundamental group pi.
-/

/-- Dual multigraph of the d-cells (vertices) and two-sided (d-1)-cells (edges). -/
structure DualGraph where
  numV : Nat
  numE : Nat
  src : Fin numE → Fin numV
  tgt : Fin numE → Fin numV

/-- An oriented edge (half-edge / dart) of a dual multigraph. -/
structure OrientedEdge (G : DualGraph) where
  edge : Fin G.numE
  forward : Bool
deriving DecidableEq

/-- Reversal of an oriented edge. -/
def OrientedEdge.rev {G : DualGraph} (e : OrientedEdge G) : OrientedEdge G :=
  ⟨e.edge, !e.forward⟩

/-- Initial vertex of an oriented edge. -/
def OrientedEdge.start {G : DualGraph} (e : OrientedEdge G) : Fin G.numV :=
  if e.forward then G.src e.edge else G.tgt e.edge

/-- Terminal vertex of an oriented edge. -/
def OrientedEdge.finish {G : DualGraph} (e : OrientedEdge G) : Fin G.numV :=
  if e.forward then G.tgt e.edge else G.src e.edge

/-- Predicate that a list of oriented edges forms a valid walk from u to v in G. -/
def IsWalk (G : DualGraph) : Fin G.numV → Fin G.numV → List (OrientedEdge G) → Prop
  | u, v, [] => u = v
  | u, v, e :: rest => e.start = u ∧ IsWalk G e.finish v rest

/-- Reversal of a walk (reversing order and flipping each edge orientation). -/
def revPath {G : DualGraph} (p : List (OrientedEdge G)) : List (OrientedEdge G) :=
  (p.map OrientedEdge.rev).reverse

/-- Connectivity of the dual multigraph G. -/
def DualGraph.Connected (G : DualGraph) : Prop :=
  ∀ u v : Fin G.numV, ∃ p : List (OrientedEdge G), IsWalk G u v p

/-- Raw points of the (d, d-1)-stratum space K before endpoint gluing. -/
inductive RawStratumPoint (R : Type) (d : Nat) (G : DualGraph) where
  | cellD (v : Fin G.numV) (x : Fin d → R) : RawStratumPoint R d G
  | cellCodim1 (e : Fin G.numE) (t : R) (y : Fin (d - 1) → R) : RawStratumPoint R d G

/-- Gluing relation identifying the ends of each (d-1)-cell bicollar with the adjacent d-cell centers. -/
inductive StratumRel (R : Type) [CommRing R] (d : Nat) (G : DualGraph) :
    RawStratumPoint R d G → RawStratumPoint R d G → Prop where
  | srcGlue (e : Fin G.numE) :
      StratumRel R d G (.cellCodim1 e 0 (fun _ => 0)) (.cellD (G.src e) (fun _ => 0))
  | tgtGlue (e : Fin G.numE) :
      StratumRel R d G (.cellCodim1 e 1 (fun _ => 0)) (.cellD (G.tgt e) (fun _ => 0))

/-- The (d, d-1)-stratum space K obtained by removing codimension >= 2 strata from S^d. -/
abbrev StratumSpace (R : Type) [CommRing R] (d : Nat) (G : DualGraph) : Type :=
  Quot (StratumRel R d G)

/-- Raw points of the 1-dimensional geometric realization of the dual graph G. -/
inductive RawGraphPoint (R : Type) (G : DualGraph) where
  | vertex (v : Fin G.numV) : RawGraphPoint R G
  | edgePt (e : Fin G.numE) (t : R) : RawGraphPoint R G

/-- Gluing relation for the geometric realization |G| of the dual graph. -/
inductive GraphRel (R : Type) [CommRing R] (G : DualGraph) :
    RawGraphPoint R G → RawGraphPoint R G → Prop where
  | srcGlue (e : Fin G.numE) :
      GraphRel R G (.edgePt e 0) (.vertex (G.src e))
  | tgtGlue (e : Fin G.numE) :
      GraphRel R G (.edgePt e 1) (.vertex (G.tgt e))

/-- Geometric realization |G| of the dual multigraph. -/
abbrev DualGraphSpace (R : Type) [CommRing R] (G : DualGraph) : Type :=
  Quot (GraphRel R G)

/-- Canonical embedding of the dual 1-skeleton |G| into the (d, d-1)-stratum space K. -/
def embedGraph {R : Type} [CommRing R] (d : Nat) (G : DualGraph) :
    DualGraphSpace R G → StratumSpace R d G :=
  Quot.lift
    (fun p => match p with
      | .vertex v => Quot.mk _ (.cellD v (fun _ => 0))
      | .edgePt e t => Quot.mk _ (.cellCodim1 e t (fun _ => 0)))
    (fun _ _ h => match h with
      | .srcGlue e => Quot.sound (.srcGlue e)
      | .tgtGlue e => Quot.sound (.tgtGlue e))

/-- Canonical retraction from the (d, d-1)-stratum space K onto the dual 1-skeleton |G|. -/
def retractToGraph {R : Type} [CommRing R] (d : Nat) (G : DualGraph) :
    StratumSpace R d G → DualGraphSpace R G :=
  Quot.lift
    (fun p => match p with
      | .cellD v _ => Quot.mk _ (.vertex v)
      | .cellCodim1 e t _ => Quot.mk _ (.edgePt e t))
    (fun _ _ h => match h with
      | .srcGlue e => Quot.sound (.srcGlue e)
      | .tgtGlue e => Quot.sound (.tgtGlue e))

/-- Explicit strong deformation retraction shrinking the transversal fiber coordinates at parameter s. -/
def deformRetract {R : Type} [CommRing R] (d : Nat) (G : DualGraph) (s : R) :
    StratumSpace R d G → StratumSpace R d G :=
  Quot.lift
    (fun p => match p with
      | .cellD v x => Quot.mk _ (.cellD v (fun i => (1 - s) * x i))
      | .cellCodim1 e t y => Quot.mk _ (.cellCodim1 e t (fun i => (1 - s) * y i)))
    (fun _ _ h => match h with
      | .srcGlue e => by
          have h1 : (fun _ : Fin d => (1 - s) * (0 : R)) = (fun _ => 0) :=
            funext (fun _ => mul_zero _)
          have h2 : (fun _ : Fin (d - 1) => (1 - s) * (0 : R)) = (fun _ => 0) :=
            funext (fun _ => mul_zero _)
          dsimp only
          rw [h1, h2]
          exact Quot.sound (.srcGlue e)
      | .tgtGlue e => by
          have h1 : (fun _ : Fin d => (1 - s) * (0 : R)) = (fun _ => 0) :=
            funext (fun _ => mul_zero _)
          have h2 : (fun _ : Fin (d - 1) => (1 - s) * (0 : R)) = (fun _ => 0) :=
            funext (fun _ => mul_zero _)
          dsimp only
          rw [h1, h2]
          exact Quot.sound (.tgtGlue e))

/-- Reducedness of an edge-path (no immediate backtracking e :: e.rev). -/
def IsReduced {G : DualGraph} : List (OrientedEdge G) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b ≠ a.rev ∧ IsReduced (b :: rest)

/-- Cons an oriented edge onto a reduced path, canceling if it backtracks. -/
def consReduce {G : DualGraph} (e : OrientedEdge G) :
    List (OrientedEdge G) → List (OrientedEdge G)
  | [] => [e]
  | e' :: rest => if e' = e.rev then rest else e :: e' :: rest

/-- Free reduction of an edge-path. -/
def reducePath {G : DualGraph} : List (OrientedEdge G) → List (OrientedEdge G)
  | [] => []
  | e :: rest => consReduce e (reducePath rest)

/-- Elementary backtracking cancellation step on edge-paths. -/
inductive EdgeHomotopyStep (G : DualGraph) :
    List (OrientedEdge G) → List (OrientedEdge G) → Prop where
  | cancel (p q : List (OrientedEdge G)) (e : OrientedEdge G) :
      EdgeHomotopyStep G (p ++ e :: e.rev :: q) (p ++ q)

/-- Edge-path homotopy: equivalence relation generated by elementary backtracking cancellation. -/
inductive PathHomotopic (G : DualGraph) :
    List (OrientedEdge G) → List (OrientedEdge G) → Prop where
  | rel {p q : List (OrientedEdge G)} (h : EdgeHomotopyStep G p q) : PathHomotopic G p q
  | refl (p : List (OrientedEdge G)) : PathHomotopic G p p
  | symm {p q : List (OrientedEdge G)} (h : PathHomotopic G p q) : PathHomotopic G q p
  | trans {p q r : List (OrientedEdge G)} (h1 : PathHomotopic G p q)
      (h2 : PathHomotopic G q r) : PathHomotopic G p r

/-- Closed edge-paths (loops) based at v0 in G. -/
structure Loop (G : DualGraph) (v₀ : Fin G.numV) where
  path : List (OrientedEdge G)
  isWalk : IsWalk G v₀ v₀ path

/-- The edge-path fundamental group pi_1(G, v0). -/
abbrev Pi1 (G : DualGraph) (v₀ : Fin G.numV) : Type :=
  Quot (fun a b : Loop G v₀ => PathHomotopic G a.path b.path)

/-- Identity element of pi_1(G, v0). -/
def Pi1.one (G : DualGraph) (v₀ : Fin G.numV) : Pi1 G v₀ :=
  Quot.mk _ ⟨[], rfl⟩

/-- Group multiplication on pi_1(G, v0) induced by loop concatenation. -/
def Pi1.mul (G : DualGraph) (v₀ : Fin G.numV) : Pi1 G v₀ → Pi1 G v₀ → Pi1 G v₀ :=
  have hwalkApp : ∀ {u w v : Fin G.numV} {p q : List (OrientedEdge G)},
      IsWalk G u w p → IsWalk G w v q → IsWalk G u v (p ++ q) := by
    intro u w v p q hp hq
    induction p generalizing u with
    | nil => cases hp; exact hq
    | cons e rest ih => exact ⟨hp.1, ih hp.2⟩
  have hleft : ∀ {a₁ a₂ b : List (OrientedEdge G)},
      PathHomotopic G a₁ a₂ → PathHomotopic G (a₁ ++ b) (a₂ ++ b) := by
    intro a₁ a₂ b h
    induction h with
    | rel hxy =>
        cases hxy with
        | cancel p q e =>
            have h1 : (p ++ e :: e.rev :: q) ++ b = p ++ e :: e.rev :: (q ++ b) := by
              simp [List.append_assoc]
            have h2 : (p ++ q) ++ b = p ++ (q ++ b) := List.append_assoc p q b
            rw [h1, h2]
            exact PathHomotopic.rel (.cancel p (q ++ b) e)
    | refl _ => exact PathHomotopic.refl _
    | symm _ ih => exact PathHomotopic.symm ih
    | trans _ _ ih1 ih2 => exact PathHomotopic.trans ih1 ih2
  have hright : ∀ {a b₁ b₂ : List (OrientedEdge G)},
      PathHomotopic G b₁ b₂ → PathHomotopic G (a ++ b₁) (a ++ b₂) := by
    intro a b₁ b₂ h
    induction h with
    | rel hxy =>
        cases hxy with
        | cancel p q e =>
            have h1 : a ++ (p ++ e :: e.rev :: q) = (a ++ p) ++ e :: e.rev :: q := by
              simp [List.append_assoc]
            have h2 : a ++ (p ++ q) = (a ++ p) ++ q := (List.append_assoc a p q).symm
            rw [h1, h2]
            exact PathHomotopic.rel (.cancel (a ++ p) q e)
    | refl _ => exact PathHomotopic.refl _
    | symm _ ih => exact PathHomotopic.symm ih
    | trans _ _ ih1 ih2 => exact PathHomotopic.trans ih1 ih2
  Quot.lift
    (fun a =>
      Quot.lift
        (fun b => Quot.mk _ ⟨a.path ++ b.path, hwalkApp a.isWalk b.isWalk⟩)
        (fun _ _ hb => Quot.sound (hright hb)))
    (fun _ _ ha => funext (fun y => by
      induction y using Quot.ind with
      | _ b => exact Quot.sound (hleft ha)))

/-- Group inverse on pi_1(G, v0) induced by loop reversal. -/
def Pi1.inv (G : DualGraph) (v₀ : Fin G.numV) : Pi1 G v₀ → Pi1 G v₀ :=
  have hwalkApp : ∀ {u w v : Fin G.numV} {p q : List (OrientedEdge G)},
      IsWalk G u w p → IsWalk G w v q → IsWalk G u v (p ++ q) := by
    intro u w v p q hp hq
    induction p generalizing u with
    | nil => cases hp; exact hq
    | cons e rest ih => exact ⟨hp.1, ih hp.2⟩
  have hwalkRev : ∀ {u v : Fin G.numV} {p : List (OrientedEdge G)},
      IsWalk G u v p → IsWalk G v u (revPath p) := by
    intro u v p hp
    induction p generalizing u with
    | nil => cases hp; rfl
    | cons e rest ih =>
        have htail : IsWalk G v e.finish (revPath rest) := ih hp.2
        have hsingle : IsWalk G e.finish u [e.rev] := by
          refine ⟨?_, ?_⟩
          · cases e with
            | mk _ fwd => cases fwd <;> rfl
          · cases hp.1
            cases e with
            | mk _ fwd => cases fwd <;> rfl
        have hrev : revPath (e :: rest) = revPath rest ++ [e.rev] := by
          simp [revPath]
        rw [hrev]
        exact hwalkApp htail hsingle
  have hhomRev : ∀ {a₁ a₂ : List (OrientedEdge G)},
      PathHomotopic G a₁ a₂ → PathHomotopic G (revPath a₁) (revPath a₂) := by
    intro a₁ a₂ h
    induction h with
    | rel hxy =>
        cases hxy with
        | cancel p q e =>
            have hrev_inv : e.rev.rev = e := by
              cases e with
              | mk _ fwd => cases fwd <;> rfl
            have h1 : revPath (p ++ e :: e.rev :: q) = revPath q ++ e :: e.rev :: revPath p := by
              simp [revPath, hrev_inv, List.append_assoc]
            have h2 : revPath (p ++ q) = revPath q ++ revPath p := by
              simp [revPath]
            rw [h1, h2]
            exact PathHomotopic.rel (.cancel (revPath q) (revPath p) e)
    | refl _ => exact PathHomotopic.refl _
    | symm _ ih => exact PathHomotopic.symm ih
    | trans _ _ ih1 ih2 => exact PathHomotopic.trans ih1 ih2
  Quot.lift
    (fun a => Quot.mk _ ⟨revPath a.path, hwalkRev a.isWalk⟩)
    (fun _ _ ha => Quot.sound (hhomRev ha))

/-- Signed generator of a free group on type S. -/
structure SignedGen (S : Type) where
  gen : S
  pos : Bool
deriving DecidableEq

/-- Inverse of a signed generator. -/
def SignedGen.inv {S : Type} (g : SignedGen S) : SignedGen S :=
  ⟨g.gen, !g.pos⟩

/-- Reducedness of a word in signed generators. -/
def IsReducedWord {S : Type} : List (SignedGen S) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b ≠ a.inv ∧ IsReducedWord (b :: rest)

/-- Cons a signed generator onto a reduced word, canceling inverse pairs. -/
def consReduceWord {S : Type} [DecidableEq S] (a : SignedGen S) :
    List (SignedGen S) → List (SignedGen S)
  | [] => [a]
  | b :: rest => if b = a.inv then rest else a :: b :: rest

/-- Free reduction of a word in signed generators. -/
def reduceWord {S : Type} [DecidableEq S] : List (SignedGen S) → List (SignedGen S)
  | [] => []
  | a :: rest => consReduceWord a (reduceWord rest)

/-- Formal inverse of a word in signed generators. -/
def revWord {S : Type} (w : List (SignedGen S)) : List (SignedGen S) :=
  (w.map SignedGen.inv).reverse

/-- The free group F(S) realized as reduced words over SignedGen S. -/
structure FreeGroup (S : Type) [DecidableEq S] where
  word : List (SignedGen S)
  reduced : IsReducedWord word

/-- Identity element of FreeGroup S. -/
def FreeGroup.one {S : Type} [DecidableEq S] : FreeGroup S :=
  ⟨[], trivial⟩

/-- Canonical injection of a generator into FreeGroup S. -/
def FreeGroup.of {S : Type} [DecidableEq S] (s : S) : FreeGroup S :=
  ⟨[⟨s, true⟩], trivial⟩

/-- Construct a FreeGroup element by freely reducing any word. -/
def FreeGroup.mkReduced {S : Type} [DecidableEq S] (w : List (SignedGen S)) : FreeGroup S :=
  ⟨reduceWord w, by
    have hcons : ∀ (a : SignedGen S) (u : List (SignedGen S)),
        IsReducedWord u → IsReducedWord (consReduceWord a u) := by
      intro a u hu
      cases u with
      | nil => trivial
      | cons b rest =>
          simp only [consReduceWord]
          split
          · cases rest with
            | nil => trivial
            | cons _ _ => exact hu.2
          · exact ⟨‹b ≠ a.inv›, hu⟩
    induction w with
    | nil => trivial
    | cons a rest ih => exact hcons a (reduceWord rest) ih⟩

/-- Multiplication in FreeGroup S via reduced concatenation. -/
def FreeGroup.mul {S : Type} [DecidableEq S] (x y : FreeGroup S) : FreeGroup S :=
  FreeGroup.mkReduced (x.word ++ y.word)

/-- Inverse in FreeGroup S via reduced formal reversal. -/
def FreeGroup.inv {S : Type} [DecidableEq S] (x : FreeGroup S) : FreeGroup S :=
  FreeGroup.mkReduced (revWord x.word)

/-- Group axioms for a carrier type with identity, multiplication, and inverse. -/
def IsGroup (A : Type) (one : A) (mul : A → A → A) (inv : A → A) : Prop :=
  (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
  (∀ x, mul one x = x) ∧
  (∀ x, mul x one = x) ∧
  (∀ x, mul (inv x) x = one) ∧
  (∀ x, mul x (inv x) = one)

/-- Group homomorphism predicate. -/
def IsGroupHom {A B : Type}
    (oneA : A) (mulA : A → A → A) (invA : A → A)
    (oneB : B) (mulB : B → B → B) (invB : B → B)
    (f : A → B) : Prop :=
  f oneA = oneB ∧
  (∀ x y, f (mulA x y) = mulB (f x) (f y)) ∧
  (∀ x, f (invA x) = invB (f x))

/-- Group isomorphism predicate given mutual inverse homomorphisms. -/
def IsGroupIso {A B : Type}
    (oneA : A) (mulA : A → A → A) (invA : A → A)
    (oneB : B) (mulB : B → B → B) (invB : B → B)
    (φ : A → B) (ψ : B → A) : Prop :=
  IsGroupHom oneA mulA invA oneB mulB invB φ ∧
  IsGroupHom oneB mulB invB oneA mulA invA ψ ∧
  (∀ x, ψ (φ x) = x) ∧
  (∀ y, φ (ψ y) = y)

/-- Non-tree edges with respect to a boolean indicator of spanning tree edges. -/
abbrev NonTreeEdge (G : DualGraph) (inTree : Fin G.numE → Bool) : Type :=
  { e : Fin G.numE // inTree e = false }

/-- Count of indices in Fin n where predicate p returns true. -/
def countTrue (n : Nat) (p : Fin n → Bool) : Nat :=
  (List.finRange n).countP p

/-- Count of indices in Fin n where predicate p returns false. -/
def countFalse (n : Nat) (p : Fin n → Bool) : Nat :=
  (List.finRange n).countP (fun i => !p i)

/-- Vertices of the universal covering tree of G based at v0: reduced edge-paths from v0. -/
structure UnivCoverVert (G : DualGraph) (v₀ : Fin G.numV) where
  endpoint : Fin G.numV
  path : List (OrientedEdge G)
  isWalk : IsWalk G v₀ endpoint path
  isReduced : IsReduced path

/-- Basepoint (root) of the universal covering tree. -/
def univRoot (G : DualGraph) (v₀ : Fin G.numV) : UnivCoverVert G v₀ :=
  ⟨v₀, [], rfl, trivial⟩

/-- Construct a universal cover vertex by freely reducing a walk from v0 to v. -/
def mkUnivVert (G : DualGraph) (v₀ v : Fin G.numV)
    (p : List (OrientedEdge G)) (hp : IsWalk G v₀ v p) : UnivCoverVert G v₀ :=
  ⟨v, reducePath p,
    by
      have hcons : ∀ {u w t : Fin G.numV} (e : OrientedEdge G) (q : List (OrientedEdge G)),
          e.start = u → e.finish = w → IsWalk G w t q → IsWalk G u t (consReduce e q) := by
        intro u w t e q hs hf hq
        cases q with
        | nil => exact ⟨hs, by rw [hf]; exact hq⟩
        | cons e' rest =>
            simp only [consReduce]
            split
            · rename_i heq
              have hfin : e'.finish = u := by
                rw [heq]
                cases hs
                cases e with
                | mk _ fwd => cases fwd <;> rfl
              rw [← hfin]
              exact hq.2
            · exact ⟨hs, by rw [hf]; exact hq⟩
      have hwalk : ∀ {u t : Fin G.numV} (q : List (OrientedEdge G)),
          IsWalk G u t q → IsWalk G u t (reducePath q) := by
        intro u t q hq
        induction q generalizing u with
        | nil => exact hq
        | cons e rest ih => exact hcons e (reducePath rest) hq.1 rfl (ih hq.2)
      exact hwalk p hp,
    by
      have hcons : ∀ (e : OrientedEdge G) (q : List (OrientedEdge G)),
          IsReduced q → IsReduced (consReduce e q) := by
        intro e q hq
        cases q with
        | nil => trivial
        | cons e' rest =>
            simp only [consReduce]
            split
            · cases rest with
              | nil => trivial
              | cons _ _ => exact hq.2
            · exact ⟨‹e' ≠ e.rev›, hq⟩
      have hred : ∀ (q : List (OrientedEdge G)), IsReduced (reducePath q) := by
        intro q
        induction q with
        | nil => trivial
        | cons e rest ih => exact hcons e (reducePath rest) ih
      exact hred p⟩

/-- Unique path lifting in the universal cover starting from vertex x along a walk w. -/
def liftWalk (G : DualGraph) (v₀ : Fin G.numV) (x : UnivCoverVert G v₀)
    {v : Fin G.numV} (w : List (OrientedEdge G)) (hw : IsWalk G x.endpoint v w) :
    UnivCoverVert G v₀ :=
  have hwalkApp : ∀ {u s t : Fin G.numV} {p q : List (OrientedEdge G)},
      IsWalk G u s p → IsWalk G s t q → IsWalk G u t (p ++ q) := by
    intro u s t p q hp hq
    induction p generalizing u with
    | nil => cases hp; exact hq
    | cons e rest ih => exact ⟨hp.1, ih hp.2⟩
  mkUnivVert G v₀ v (x.path ++ w) (hwalkApp x.isWalk hw)

/-- Endpoint of a walk after dropping its last edge. -/
def dropLastEndpoint {G : DualGraph} (u : Fin G.numV) : List (OrientedEdge G) → Fin G.numV
  | [] => u
  | [_] => u
  | a :: b :: rest => dropLastEndpoint a.finish (b :: rest)

/-- One step of geodesic contraction toward the root of the universal covering tree. -/
def contractStep (G : DualGraph) (v₀ : Fin G.numV) (x : UnivCoverVert G v₀) :
    UnivCoverVert G v₀ :=
  ⟨dropLastEndpoint v₀ x.path, x.path.dropLast,
    by
      have hdl : ∀ {u v : Fin G.numV} (p : List (OrientedEdge G)),
          IsWalk G u v p → IsWalk G u (dropLastEndpoint u p) p.dropLast := by
        intro u v p hp
        induction p generalizing u with
        | nil => rfl
        | cons a rest ih =>
            cases rest with
            | nil => rfl
            | cons b tl =>
                exact ⟨hp.1, ih hp.2⟩
      exact hdl x.path x.isWalk,
    by
      have hred : ∀ (p : List (OrientedEdge G)),
          IsReduced p → IsReduced p.dropLast := by
        intro p hp
        induction p with
        | nil => trivial
        | cons a rest ih =>
            cases rest with
            | nil => trivial
            | cons b tl =>
                cases tl with
                | nil => trivial
                | cons c tl2 =>
                    exact ⟨hp.1, ih hp.2⟩
      exact hred x.path x.isReduced⟩

/-- Iterated geodesic contraction on the universal covering tree. -/
def iterateContract (G : DualGraph) (v₀ : Fin G.numV) :
    Nat → UnivCoverVert G v₀ → UnivCoverVert G v₀
  | 0, x => x
  | n + 1, x => iterateContract G v₀ n (contractStep G v₀ x)

/-- Deck transformation action of pi_1(G, v0) on the universal covering tree. -/
def deckAction (G : DualGraph) (v₀ : Fin G.numV) :
    Pi1 G v₀ → UnivCoverVert G v₀ → UnivCoverVert G v₀ :=
  have hwalkApp : ∀ {u s t : Fin G.numV} {p q : List (OrientedEdge G)},
      IsWalk G u s p → IsWalk G s t q → IsWalk G u t (p ++ q) := by
    intro u s t p q hp hq
    induction p generalizing u with
    | nil => cases hp; exact hq
    | cons e rest ih => exact ⟨hp.1, ih hp.2⟩
  have hleft : ∀ {a₁ a₂ b : List (OrientedEdge G)},
      PathHomotopic G a₁ a₂ → PathHomotopic G (a₁ ++ b) (a₂ ++ b) := by
    intro a₁ a₂ b h
    induction h with
    | rel hxy =>
        cases hxy with
        | cancel p q e =>
            have h1 : (p ++ e :: e.rev :: q) ++ b = p ++ e :: e.rev :: (q ++ b) := by
              simp [List.append_assoc]
            have h2 : (p ++ q) ++ b = p ++ (q ++ b) := List.append_assoc p q b
            rw [h1, h2]
            exact PathHomotopic.rel (.cancel p (q ++ b) e)
    | refl _ => exact PathHomotopic.refl _
    | symm _ ih => exact PathHomotopic.symm ih
    | trans _ _ ih1 ih2 => exact PathHomotopic.trans ih1 ih2
  have hredCons : ∀ (e : OrientedEdge G) (q : List (OrientedEdge G)),
      IsReduced q → IsReduced (consReduce e q) := by
    intro e q hq
    cases q with
    | nil => trivial
    | cons e' rest =>
        simp only [consReduce]
        split
        · cases rest with
          | nil => trivial
          | cons _ _ => exact hq.2
        · exact ⟨‹e' ≠ e.rev›, hq⟩
  have hredAll : ∀ (q : List (OrientedEdge G)), IsReduced (reducePath q) := by
    intro q
    induction q with
    | nil => trivial
    | cons e rest ih => exact hredCons e (reducePath rest) ih
  have hstep : ∀ {p q : List (OrientedEdge G)},
      EdgeHomotopyStep G p q → reducePath p = reducePath q := by
    intro p q h
    cases h with
    | cancel pre suf e =>
        induction pre with
        | nil =>
            have hred : IsReduced (reducePath suf) := hredAll suf
            have hrev : e.rev.rev = e := by
              cases e with
              | mk _ fwd => cases fwd <;> rfl
            simp only [List.nil_append, reducePath]
            cases hsuf : reducePath suf with
            | nil => simp [consReduce]
            | cons c tl =>
                rw [hsuf] at hred
                simp only [consReduce]
                rcases Decidable.em (c = e) with hc | hc
                · subst hc
                  simp only [hrev, ↓reduceIte]
                  cases tl with
                  | nil => rfl
                  | cons d tl2 =>
                      have hne : d ≠ c.rev := hred.1
                      simp [hne]
                · have hc' : c ≠ e.rev.rev := by rwa [hrev]
                  simp [hc']
        | cons z zs ih =>
            simp [reducePath, ih]
  Quot.lift
    (fun a x => mkUnivVert G v₀ x.endpoint (a.path ++ x.path) (hwalkApp a.isWalk x.isWalk))
    (fun a b hab => by
      funext x
      have hhom : ∀ {p q : List (OrientedEdge G)},
          PathHomotopic G p q → reducePath p = reducePath q := by
        intro p q heqv
        induction heqv with
        | rel h => exact hstep h
        | refl _ => rfl
        | symm _ ih => exact ih.symm
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      have hpath : reducePath (a.path ++ x.path) = reducePath (b.path ++ x.path) :=
        hhom (hleft hab)
      cases x with
      | mk ep p iw ir =>
          simp only [mkUnivVert, UnivCoverVert.mk.injEq, true_and]
          exact hpath)

theorem main :
    (∀ (R : Type) [CommRing R] (d : Nat) (G : DualGraph),
      (∀ p : StratumSpace R d G, deformRetract d G 0 p = p) ∧
      (∀ p : StratumSpace R d G,
        deformRetract d G 1 p = embedGraph d G (retractToGraph d G p)) ∧
      (∀ (s : R) (g : DualGraphSpace R G),
        deformRetract d G s (embedGraph d G g) = embedGraph d G g) ∧
      (∀ g : DualGraphSpace R G,
        retractToGraph d G (embedGraph d G g) = g)) ∧
    (∀ (G : DualGraph) (v₀ : Fin G.numV),
      G.Connected →
      IsGroup (Pi1 G v₀) (Pi1.one G v₀) (Pi1.mul G v₀) (Pi1.inv G v₀) ∧
      (∃ (inTree : Fin G.numE → Bool),
        countTrue G.numE inTree + 1 = G.numV ∧
        countFalse G.numE inTree + G.numV = G.numE + 1 ∧
        ∃ (φ : Pi1 G v₀ → FreeGroup (NonTreeEdge G inTree))
          (ψ : FreeGroup (NonTreeEdge G inTree) → Pi1 G v₀),
          IsGroupIso (Pi1.one G v₀) (Pi1.mul G v₀) (Pi1.inv G v₀)
            FreeGroup.one FreeGroup.mul FreeGroup.inv φ ψ ∧
          (∀ (H : Type) (eH : H) (mulH : H → H → H) (invH : H → H),
            IsGroup H eH mulH invH →
            ∀ f : NonTreeEdge G inTree → H,
              ∃ ext : FreeGroup (NonTreeEdge G inTree) → H,
                (IsGroupHom FreeGroup.one FreeGroup.mul FreeGroup.inv eH mulH invH ext ∧
                 ∀ s, ext (FreeGroup.of s) = f s) ∧
                ∀ ext' : FreeGroup (NonTreeEdge G inTree) → H,
                  (IsGroupHom FreeGroup.one FreeGroup.mul FreeGroup.inv eH mulH invH ext' ∧
                   ∀ s, ext' (FreeGroup.of s) = f s) →
                  ext' = ext)) ∧
      ((∀ x : UnivCoverVert G v₀,
          liftWalk G v₀ (univRoot G v₀) x.path x.isWalk = x) ∧
       (∀ (x : UnivCoverVert G v₀) (w : List (OrientedEdge G))
          (hw : IsWalk G x.endpoint x.endpoint w),
          liftWalk G v₀ x w hw = x → PathHomotopic G w []) ∧
       (∀ x : UnivCoverVert G v₀,
          iterateContract G v₀ x.path.length x = univRoot G v₀) ∧
       (contractStep G v₀ (univRoot G v₀) = univRoot G v₀) ∧
       (∀ (g : Pi1 G v₀) (x : UnivCoverVert G v₀),
          (deckAction G v₀ g x).endpoint = x.endpoint) ∧
       (∀ x : UnivCoverVert G v₀, deckAction G v₀ (Pi1.one G v₀) x = x) ∧
       (∀ (g h : Pi1 G v₀) (x : UnivCoverVert G v₀),
          deckAction G v₀ (Pi1.mul G v₀ g h) x =
            deckAction G v₀ g (deckAction G v₀ h x)) ∧
       (∀ (g : Pi1 G v₀) (x : UnivCoverVert G v₀),
          deckAction G v₀ g x = x → g = Pi1.one G v₀) ∧
       (∀ x : UnivCoverVert G v₀, x.endpoint = v₀ →
          ∃ g : Pi1 G v₀,
            deckAction G v₀ g (univRoot G v₀) = x ∧
            ∀ g' : Pi1 G v₀, deckAction G v₀ g' (univRoot G v₀) = x → g' = g))) := by
  sorry

end OMA.S_mo_325898
