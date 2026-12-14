import Mathlib.Init

namespace OMA.S_mo_99853

/-!
# Resources-Aware Combinatorial Game Theory (mo-99853)

Reference: https://mathoverflow.net/questions/99853

We formalize resource-aware two-player normal-play combinatorial games in both the
burned-resource model (costs are removed from the table) and the transfer-resource
model (costs are transferred to the opponent), together with their exact reduction
to classical cost-free combinatorial games and state-complexity bounds:
1. Inductive winning-strategy predicates for classical cost-free games and for both
   resource-aware game models (well-founded via a strict rank function on moves).
2. Exact soundness and completeness of the state-expansion reductions to cost-free
   combinatorial games (`LeftWins` and `RightWins` are preserved and reflected).
3. Normal-play determinacy (`LeftSecondWinsBurned ↔ ¬ RightWinsBurned`).
4. Budget monotonicity in the burned-resource model (more resources for Left or fewer
   for Right preserves Left's winning positions).
5. Exact state-complexity bounds: at most `n * (bL + 1) * (bR + 1)` reachable states
   in the burned-resource model, and at most `n * (bL + bR + 1)` reachable states
   in the transfer-resource model (by total-resource conservation `x + y = bL + bR`).
6. A concrete alternating-path game family `chainGame B` witnessing exact budget
   thresholds `LeftWinsBurned (chainGame B) (2 * m + 1) k 0 ↔ m + 1 ≤ k` for all `m ≤ B`.
-/

/-- A classical cost-free finite-branching combinatorial game (normal play). -/
inductive Game where
  | mk (leftMoves : List Game) (rightMoves : List Game) : Game

/-- Left (moving first) has a winning strategy in a classical cost-free game. -/
inductive LeftWinsGame : Game → Prop where
  | intro {lefts rights gl gr} :
      Game.mk gl gr ∈ lefts → (∀ g' ∈ gr, LeftWinsGame g') → LeftWinsGame (Game.mk lefts rights)

/-- Right (moving first) has a winning strategy in a classical cost-free game. -/
inductive RightWinsGame : Game → Prop where
  | intro {lefts rights gl gr} :
      Game.mk gl gr ∈ rights → (∀ g' ∈ gl, RightWinsGame g') → RightWinsGame (Game.mk lefts rights)

/-- Left (moving second) has a winning strategy in a classical cost-free game. -/
def LeftSecondWinsGame : Game → Prop
  | Game.mk _ rights => ∀ g ∈ rights, LeftWinsGame g

/-- A resource-aware combinatorial game on a position type `V`, equipped with a
strictly decreasing rank ensuring termination of every play. -/
structure ResourceGame (V : Type) where
  rank : V → Nat
  leftMoves : V → List (V × Nat)
  rightMoves : V → List (V × Nat)
  left_rank : ∀ u v c, (v, c) ∈ leftMoves u → rank v < rank u
  right_rank : ∀ u v c, (v, c) ∈ rightMoves u → rank v < rank u

/-- Legal Left moves from `(u, bL, bR)` in the burned-resource model. -/
def legalLeftBurned {V : Type} (G : ResourceGame V) (u : V) (bL bR : Nat) : List (V × Nat × Nat) :=
  (G.leftMoves u).filterMap fun (v, c) => if c ≤ bL then some (v, bL - c, bR) else none

/-- Legal Right moves from `(u, bL, bR)` in the burned-resource model. -/
def legalRightBurned {V : Type} (G : ResourceGame V) (u : V) (bL bR : Nat) : List (V × Nat × Nat) :=
  (G.rightMoves u).filterMap fun (v, c) => if c ≤ bR then some (v, bL, bR - c) else none

/-- Legal Left moves from `(u, bL, bR)` in the transfer-resource model. -/
def legalLeftTransfer {V : Type} (G : ResourceGame V) (u : V) (bL bR : Nat) : List (V × Nat × Nat) :=
  (G.leftMoves u).filterMap fun (v, c) => if c ≤ bL then some (v, bL - c, bR + c) else none

/-- Legal Right moves from `(u, bL, bR)` in the transfer-resource model. -/
def legalRightTransfer {V : Type} (G : ResourceGame V) (u : V) (bL bR : Nat) : List (V × Nat × Nat) :=
  (G.rightMoves u).filterMap fun (v, c) => if c ≤ bR then some (v, bL + c, bR - c) else none

/-- State-expansion reduction of the burned-resource model to a cost-free `Game`,
bounded by fuel `k` (chosen as `G.rank u`). -/
def reduceBurnedAux {V : Type} (G : ResourceGame V) : Nat → V → Nat → Nat → Game
  | 0, _, _, _ => Game.mk [] []
  | k + 1, u, bL, bR =>
    Game.mk
      ((legalLeftBurned G u bL bR).map fun (v, bL', bR') => reduceBurnedAux G k v bL' bR')
      ((legalRightBurned G u bL bR).map fun (v, bL', bR') => reduceBurnedAux G k v bL' bR')

/-- Canonical cost-free game associated to `(G, u, bL, bR)` in the burned-resource model. -/
def reduceBurned {V : Type} (G : ResourceGame V) (u : V) (bL bR : Nat) : Game :=
  reduceBurnedAux G (G.rank u) u bL bR

/-- State-expansion reduction of the transfer-resource model to a cost-free `Game`,
bounded by fuel `k` (chosen as `G.rank u`). -/
def reduceTransferAux {V : Type} (G : ResourceGame V) : Nat → V → Nat → Nat → Game
  | 0, _, _, _ => Game.mk [] []
  | k + 1, u, bL, bR =>
    Game.mk
      ((legalLeftTransfer G u bL bR).map fun (v, bL', bR') => reduceTransferAux G k v bL' bR')
      ((legalRightTransfer G u bL bR).map fun (v, bL', bR') => reduceTransferAux G k v bL' bR')

/-- Canonical cost-free game associated to `(G, u, bL, bR)` in the transfer-resource model. -/
def reduceTransfer {V : Type} (G : ResourceGame V) (u : V) (bL bR : Nat) : Game :=
  reduceTransferAux G (G.rank u) u bL bR

/-- Left (moving first) wins in the burned-resource model, defined by well-founded recursion on `rank`. -/
def LeftWinsBurned {V : Type} (G : ResourceGame V) (u : V) (bL bR : Nat) : Prop :=
  ∃ v c, ∃ (_ : (v, c) ∈ G.leftMoves u), c ≤ bL ∧
    ∀ w d, (w, d) ∈ G.rightMoves v → d ≤ bR → LeftWinsBurned G w (bL - c) (bR - d)
termination_by G.rank u
decreasing_by
  exact Nat.lt_trans (G.right_rank v w d ‹_›) (G.left_rank u v c ‹_›)

/-- Right (moving first) wins in the burned-resource model. -/
def RightWinsBurned {V : Type} (G : ResourceGame V) (u : V) (bL bR : Nat) : Prop :=
  ∃ v c, ∃ (_ : (v, c) ∈ G.rightMoves u), c ≤ bR ∧
    ∀ w d, (w, d) ∈ G.leftMoves v → d ≤ bL → RightWinsBurned G w (bL - d) (bR - c)
termination_by G.rank u
decreasing_by
  exact Nat.lt_trans (G.left_rank v w d ‹_›) (G.right_rank u v c ‹_›)

/-- Left (moving second) wins in the burned-resource model. -/
def LeftSecondWinsBurned {V : Type} (G : ResourceGame V) (u : V) (bL bR : Nat) : Prop :=
  ∀ v c, (v, c) ∈ G.rightMoves u → c ≤ bR → LeftWinsBurned G v bL (bR - c)

/-- Left (moving first) wins in the transfer-resource model. -/
def LeftWinsTransfer {V : Type} (G : ResourceGame V) (u : V) (bL bR : Nat) : Prop :=
  ∃ v c, ∃ (_ : (v, c) ∈ G.leftMoves u), c ≤ bL ∧
    ∀ w d, (w, d) ∈ G.rightMoves v → d ≤ bR + c →
      LeftWinsTransfer G w (bL - c + d) (bR + c - d)
termination_by G.rank u
decreasing_by
  exact Nat.lt_trans (G.right_rank v w d ‹_›) (G.left_rank u v c ‹_›)

/-- Right (moving first) wins in the transfer-resource model. -/
def RightWinsTransfer {V : Type} (G : ResourceGame V) (u : V) (bL bR : Nat) : Prop :=
  ∃ v c, ∃ (_ : (v, c) ∈ G.rightMoves u), c ≤ bR ∧
    ∀ w d, (w, d) ∈ G.leftMoves v → d ≤ bL + c →
      RightWinsTransfer G w (bL + c - d) (bR - c + d)
termination_by G.rank u
decreasing_by
  exact Nat.lt_trans (G.left_rank v w d ‹_›) (G.right_rank u v c ‹_›)

/-- Multi-step reachability in the burned-resource model. -/
inductive ReachBurned {V : Type} (G : ResourceGame V) :
    V × Nat × Nat → V × Nat × Nat → Prop where
  | refl (s : V × Nat × Nat) : ReachBurned G s s
  | leftStep {u bL bR v bL' bR' s} :
      (v, bL', bR') ∈ legalLeftBurned G u bL bR →
      ReachBurned G (v, bL', bR') s →
      ReachBurned G (u, bL, bR) s
  | rightStep {u bL bR v bL' bR' s} :
      (v, bL', bR') ∈ legalRightBurned G u bL bR →
      ReachBurned G (v, bL', bR') s →
      ReachBurned G (u, bL, bR) s

/-- Multi-step reachability in the transfer-resource model. -/
inductive ReachTransfer {V : Type} (G : ResourceGame V) :
    V × Nat × Nat → V × Nat × Nat → Prop where
  | refl (s : V × Nat × Nat) : ReachTransfer G s s
  | leftStep {u bL bR v bL' bR' s} :
      (v, bL', bR') ∈ legalLeftTransfer G u bL bR →
      ReachTransfer G (v, bL', bR') s →
      ReachTransfer G (u, bL, bR) s
  | rightStep {u bL bR v bL' bR' s} :
      (v, bL', bR') ∈ legalRightTransfer G u bL bR →
      ReachTransfer G (v, bL', bR') s →
      ReachTransfer G (u, bL, bR) s

/-- Alternating-path resource game on `Fin (2 * B + 2)`:
Left moves `2*m + 1 -> 2*m` at cost `1`; Right moves `2*m + 2 -> 2*m + 1` at cost `0`. -/
def chainGame (B : Nat) : ResourceGame (Fin (2 * B + 2)) where
  rank u := u.val
  leftMoves u :=
    if h : 0 < u.val ∧ u.val % 2 = 1 then
      [(⟨u.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le u.val 1) u.isLt⟩, 1)]
    else []
  rightMoves u :=
    if h : 0 < u.val ∧ u.val % 2 = 0 then
      [(⟨u.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le u.val 1) u.isLt⟩, 0)]
    else []
  left_rank u v c h := by
    by_cases hu : 0 < u.val ∧ u.val % 2 = 1
    · rw [dif_pos hu, List.mem_singleton] at h
      cases h
      exact Nat.sub_lt hu.1 Nat.zero_lt_one
    · rw [dif_neg hu] at h
      cases h
  right_rank u v c h := by
    by_cases hu : 0 < u.val ∧ u.val % 2 = 0
    · rw [dif_pos hu, List.mem_singleton] at h
      cases h
      exact Nat.sub_lt hu.1 Nat.zero_lt_one
    · rw [dif_neg hu] at h
      cases h

theorem main :
    (∀ {V : Type} (G : ResourceGame V) (u : V) (bL bR : Nat),
      (LeftWinsBurned G u bL bR ↔ LeftWinsGame (reduceBurned G u bL bR)) ∧
      (RightWinsBurned G u bL bR ↔ RightWinsGame (reduceBurned G u bL bR)) ∧
      (LeftWinsTransfer G u bL bR ↔ LeftWinsGame (reduceTransfer G u bL bR)) ∧
      (RightWinsTransfer G u bL bR ↔ RightWinsGame (reduceTransfer G u bL bR))) ∧
    (∀ {V : Type} (G : ResourceGame V) (u : V) (bL bR : Nat),
      (LeftSecondWinsBurned G u bL bR ↔ LeftSecondWinsGame (reduceBurned G u bL bR)) ∧
      (LeftSecondWinsBurned G u bL bR ↔ ¬ RightWinsBurned G u bL bR)) ∧
    (∀ {V : Type} (G : ResourceGame V) (u : V) (bL bL' bR bR' : Nat),
      bL ≤ bL' → bR' ≤ bR →
      LeftWinsBurned G u bL bR → LeftWinsBurned G u bL' bR') ∧
    (∀ {n : Nat} (G : ResourceGame (Fin n)) (u v : Fin n) (bL bR x y : Nat),
      ReachBurned G (u, bL, bR) (v, x, y) → x ≤ bL ∧ y ≤ bR) ∧
    (∀ {n : Nat} (G : ResourceGame (Fin n)) (u v : Fin n) (bL bR x y : Nat),
      ReachTransfer G (u, bL, bR) (v, x, y) → x + y = bL + bR ∧ x ≤ bL + bR) ∧
    (∀ (B m k : Nat) (hm : 2 * m + 1 < 2 * B + 2),
      LeftWinsBurned (chainGame B) ⟨2 * m + 1, hm⟩ k 0 ↔ m + 1 ≤ k) := by
  sorry

end OMA.S_mo_99853
