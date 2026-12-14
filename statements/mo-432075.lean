import Mathlib.Logic.Basic

namespace OMA.S_mo_432075

-- ============================================================================
-- Tits' Graph of Words for the Positive Braid Monoid B_m^+ (Type A_{m})
-- ============================================================================

-- Generators are indexed by Fin m (representing tau_0, ..., tau_{m-1} in Br_{m+1}).
-- Two generators are non-adjacent (commuting) if their indices differ by at least 2,
-- and adjacent (braiding) if their indices differ by exactly 1.

def NonAdj {m : Nat} (i j : Fin m) : Prop :=
  i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val

def Adj {m : Nat} (i j : Fin m) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

-- Elementary moves (undirected edges, oriented by application) in Tits' graph of
-- positive braid words. A move applies either a commutation relation (i j -> j i)
-- or a braid relation (i j i -> j i j) at an arbitrary position in a word.
inductive BraidEdge (m : Nat) : List (Fin m) → List (Fin m) → Type where
  | headComm (i j : Fin m) (h : NonAdj i j) (v : List (Fin m)) :
      BraidEdge m (i :: j :: v) (j :: i :: v)
  | headBraid (i j : Fin m) (h : Adj i j) (v : List (Fin m)) :
      BraidEdge m (i :: j :: i :: v) (j :: i :: j :: v)
  | cons (s : Fin m) {w₁ w₂ : List (Fin m)} (e : BraidEdge m w₁ w₂) :
      BraidEdge m (s :: w₁) (s :: w₂)

def BraidEdge.symm {m : Nat} {w₁ w₂ : List (Fin m)} :
    BraidEdge m w₁ w₂ → BraidEdge m w₂ w₁
  | .headComm i j h v => .headComm j i h.symm v
  | .headBraid i j h v => .headBraid j i h.symm v
  | .cons s e => .cons s e.symm

-- Directed paths in Tits' graph of positive braid words.
inductive BraidPath (m : Nat) : List (Fin m) → List (Fin m) → Type where
  | nil {w : List (Fin m)} : BraidPath m w w
  | cons {w₁ w₂ w₃ : List (Fin m)} (e : BraidEdge m w₁ w₂) (p : BraidPath m w₂ w₃) :
      BraidPath m w₁ w₃

def BraidPath.single {m : Nat} {w₁ w₂ : List (Fin m)} (e : BraidEdge m w₁ w₂) :
    BraidPath m w₁ w₂ :=
  .cons e .nil

def BraidPath.append {m : Nat} {w₁ w₂ w₃ : List (Fin m)} :
    BraidPath m w₁ w₂ → BraidPath m w₂ w₃ → BraidPath m w₁ w₃
  | .nil, q => q
  | .cons e p, q => .cons e (p.append q)

def BraidPath.rev {m : Nat} {w₁ w₂ : List (Fin m)} :
    BraidPath m w₁ w₂ → BraidPath m w₂ w₁
  | .nil => .nil
  | .cons e p => p.rev.append (.single e.symm)

def BraidPath.mapCons {m : Nat} (s : Fin m) {w₁ w₂ : List (Fin m)} :
    BraidPath m w₁ w₂ → BraidPath m (s :: w₁) (s :: w₂)
  | .nil => .nil
  | .cons e p => .cons (.cons s e) (p.mapCons s)

-- Connectedness in Tits' graph (equivalence of positive braid words in B_m^+).
def BraidEquiv (m : Nat) (w₁ w₂ : List (Fin m)) : Prop :=
  Nonempty (BraidPath m w₁ w₂)

-- ============================================================================
-- Explicit Generating Cycle Families for pi_1 of Tits' Graph
-- ============================================================================

-- Type A_1 x A_1 x A_1: the 6-cycle on i :: j :: k :: v (two 3-step paths to k :: j :: i :: v).
def commHexLeft {m : Nat} (i j k : Fin m)
    (hij : NonAdj i j) (hik : NonAdj i k) (hjk : NonAdj j k) (v : List (Fin m)) :
    BraidPath m (i :: j :: k :: v) (k :: j :: i :: v) :=
  .cons (.headComm i j hij (k :: v))
    (.cons (.cons j (.headComm i k hik v))
      (.single (.headComm j k hjk (i :: v))))

def commHexRight {m : Nat} (i j k : Fin m)
    (hij : NonAdj i j) (hik : NonAdj i k) (hjk : NonAdj j k) (v : List (Fin m)) :
    BraidPath m (i :: j :: k :: v) (k :: j :: i :: v) :=
  .cons (.cons i (.headComm j k hjk v))
    (.cons (.headComm i k hik (j :: v))
      (.single (.cons k (.headComm i j hij v))))

-- Type A_2 x A_1: the 8-cycle on i :: j :: i :: k :: v (two 4-step paths to k :: j :: i :: j :: v).
def braidCommOctLeft {m : Nat} (i j k : Fin m)
    (hij : Adj i j) (hik : NonAdj i k) (hjk : NonAdj j k) (v : List (Fin m)) :
    BraidPath m (i :: j :: i :: k :: v) (k :: j :: i :: j :: v) :=
  .cons (.headBraid i j hij (k :: v))
    (.cons (.cons j (.cons i (.headComm j k hjk v)))
      (.cons (.cons j (.headComm i k hik (j :: v)))
        (.single (.headComm j k hjk (i :: j :: v)))))

def braidCommOctRight {m : Nat} (i j k : Fin m)
    (hij : Adj i j) (hik : NonAdj i k) (hjk : NonAdj j k) (v : List (Fin m)) :
    BraidPath m (i :: j :: i :: k :: v) (k :: j :: i :: j :: v) :=
  .cons (.cons i (.cons j (.headComm i k hik v)))
    (.cons (.cons i (.headComm j k hjk (i :: v)))
      (.cons (.headComm i k hik (j :: i :: v))
        (.single (.cons k (.headBraid i j hij v)))))

-- Type A_3 (Zamolodchikov / higher Bruhat): the 14-cycle on i :: j :: i :: k :: j :: i :: v.
def zamolodchikovLoop {m : Nat} (i j k : Fin m)
    (hij : Adj i j) (hjk : Adj j k) (hik : NonAdj i k) (v : List (Fin m)) :
    BraidPath m (i :: j :: i :: k :: j :: i :: v) (i :: j :: i :: k :: j :: i :: v) :=
  -- 1. (i,j,i,k,j,i) -> (j,i,j,k,j,i)
  .cons (.headBraid i j hij (k :: j :: i :: v))
  -- 2. (j,i,j,k,j,i) -> (j,i,k,j,k,i)
  (.cons (.cons j (.cons i (.headBraid j k hjk (i :: v))))
  -- 3. (j,i,k,j,k,i) -> (j,k,i,j,k,i)
  (.cons (.cons j (.headComm i k hik (j :: k :: i :: v)))
  -- 4. (j,k,i,j,k,i) -> (j,k,i,j,i,k)
  (.cons (.cons j (.cons k (.cons i (.cons j (.headComm k i hik.symm v)))))
  -- 5. (j,k,i,j,i,k) -> (j,k,j,i,j,k)
  (.cons (.cons j (.cons k (.headBraid i j hij (k :: v))))
  -- 6. (j,k,j,i,j,k) -> (k,j,k,i,j,k)
  (.cons (.headBraid j k hjk (i :: j :: k :: v))
  -- 7. (k,j,k,i,j,k) -> (k,j,i,k,j,k)
  (.cons (.cons k (.cons j (.headComm k i hik.symm (j :: k :: v))))
  -- 8. (k,j,i,k,j,k) -> (k,j,i,j,k,j)
  (.cons (.cons k (.cons j (.cons i (.headBraid k j hjk.symm v))))
  -- 9. (k,j,i,j,k,j) -> (k,i,j,i,k,j)
  (.cons (.cons k (.headBraid j i hij.symm (k :: j :: v)))
  -- 10. (k,i,j,i,k,j) -> (i,k,j,i,k,j)
  (.cons (.headComm k i hik.symm (j :: i :: k :: j :: v))
  -- 11. (i,k,j,i,k,j) -> (i,k,j,k,i,j)
  (.cons (.cons i (.cons k (.cons j (.headComm i k hik (j :: v)))))
  -- 12. (i,k,j,k,i,j) -> (i,j,k,j,i,j)
  (.cons (.cons i (.headBraid k j hjk.symm (i :: j :: v)))
  -- 13. (i,j,k,j,i,j) -> (i,j,k,i,j,i)
  (.cons (.cons i (.cons j (.cons k (.headBraid j i hij.symm v))))
  -- 14. (i,j,k,i,j,i) -> (i,j,i,k,j,i)
  (.single (.cons i (.cons j (.headComm k i hik.symm (j :: i :: v)))))))))))))))))

-- ============================================================================
-- Path Homotopy Relations (Full 2-Complex, Without A_3, and Free Graph pi_1)
-- ============================================================================

-- Full 2-homotopy generated by backtracks, disjoint 4-cycles, A_1^3 6-cycles,
-- A_2 x A_1 8-cycles, and A_3 14-cycles.
inductive PathHomotopy (m : Nat) :
    {w₁ w₂ : List (Fin m)} → BraidPath m w₁ w₂ → BraidPath m w₁ w₂ → Prop where
  | refl {w₁ w₂} (p : BraidPath m w₁ w₂) : PathHomotopy m p p
  | symm {w₁ w₂} {p q : BraidPath m w₁ w₂} : PathHomotopy m p q → PathHomotopy m q p
  | trans {w₁ w₂} {p q r : BraidPath m w₁ w₂} :
      PathHomotopy m p q → PathHomotopy m q r → PathHomotopy m p r
  | congrAppend {w₁ w₂ w₃} {p₁ p₂ : BraidPath m w₁ w₂} {q₁ q₂ : BraidPath m w₂ w₃} :
      PathHomotopy m p₁ p₂ → PathHomotopy m q₁ q₂ →
      PathHomotopy m (p₁.append q₁) (p₂.append q₂)
  | mapCons {w₁ w₂} (s : Fin m) {p q : BraidPath m w₁ w₂} :
      PathHomotopy m p q → PathHomotopy m (p.mapCons s) (q.mapCons s)
  -- 0. Graph pi_1 backtrack cancellation (2-cycle): e followed by e^{-1} ~ nil
  | backtrack {w₁ w₂} (e : BraidEdge m w₁ w₂) :
      PathHomotopy m (.cons e (.single e.symm)) .nil
  -- 1. Disjoint-support 4-cycles (commutation of moves at disjoint positions)
  | disjointComm (i j : Fin m) (h : NonAdj i j) {v₁ v₂ : List (Fin m)} (e : BraidEdge m v₁ v₂) :
      PathHomotopy m
        (.cons (.headComm i j h v₁) (.single (.cons j (.cons i e))))
        (.cons (.cons i (.cons j e)) (.single (.headComm i j h v₂)))
  | disjointBraid (i j : Fin m) (h : Adj i j) {v₁ v₂ : List (Fin m)} (e : BraidEdge m v₁ v₂) :
      PathHomotopy m
        (.cons (.headBraid i j h v₁) (.single (.cons j (.cons i (.cons j e)))))
        (.cons (.cons i (.cons j (.cons i e))) (.single (.headBraid i j h v₂)))
  -- 2. Type A_1 x A_1 x A_1 (6-cycle)
  | commHexagon (i j k : Fin m) (hij : NonAdj i j) (hik : NonAdj i k) (hjk : NonAdj j k)
      (v : List (Fin m)) :
      PathHomotopy m (commHexLeft i j k hij hik hjk v) (commHexRight i j k hij hik hjk v)
  -- 3. Type A_2 x A_1 (8-cycle)
  | braidCommOctagon (i j k : Fin m) (hij : Adj i j) (hik : NonAdj i k) (hjk : NonAdj j k)
      (v : List (Fin m)) :
      PathHomotopy m (braidCommOctLeft i j k hij hik hjk v) (braidCommOctRight i j k hij hik hjk v)
  -- 4. Type A_3 Zamolodchikov (14-cycle)
  | zamolodchikov14 (i j k : Fin m) (hij : Adj i j) (hjk : Adj j k) (hik : NonAdj i k)
      (v : List (Fin m)) :
      PathHomotopy m (zamolodchikovLoop i j k hij hjk hik v) .nil

-- Free graph homotopy (only backtrack 2-cycles, i.e., equality in the graph pi_1).
inductive FreeHomotopy (m : Nat) :
    {w₁ w₂ : List (Fin m)} → BraidPath m w₁ w₂ → BraidPath m w₁ w₂ → Prop where
  | refl {w₁ w₂} (p : BraidPath m w₁ w₂) : FreeHomotopy m p p
  | symm {w₁ w₂} {p q : BraidPath m w₁ w₂} : FreeHomotopy m p q → FreeHomotopy m q p
  | trans {w₁ w₂} {p q r : BraidPath m w₁ w₂} :
      FreeHomotopy m p q → FreeHomotopy m q r → FreeHomotopy m p r
  | congrAppend {w₁ w₂ w₃} {p₁ p₂ : BraidPath m w₁ w₂} {q₁ q₂ : BraidPath m w₂ w₃} :
      FreeHomotopy m p₁ p₂ → FreeHomotopy m q₁ q₂ →
      FreeHomotopy m (p₁.append q₁) (p₂.append q₂)
  | backtrack {w₁ w₂} (e : BraidEdge m w₁ w₂) :
      FreeHomotopy m (.cons e (.single e.symm)) .nil

-- 2-homotopy WITHOUT the A_3 Zamolodchikov 14-cycle (for proving necessity of the 14-cycle).
inductive PathHomotopyNoA3 (m : Nat) :
    {w₁ w₂ : List (Fin m)} → BraidPath m w₁ w₂ → BraidPath m w₁ w₂ → Prop where
  | refl {w₁ w₂} (p : BraidPath m w₁ w₂) : PathHomotopyNoA3 m p p
  | symm {w₁ w₂} {p q : BraidPath m w₁ w₂} :
      PathHomotopyNoA3 m p q → PathHomotopyNoA3 m q p
  | trans {w₁ w₂} {p q r : BraidPath m w₁ w₂} :
      PathHomotopyNoA3 m p q → PathHomotopyNoA3 m q r → PathHomotopyNoA3 m p r
  | congrAppend {w₁ w₂ w₃} {p₁ p₂ : BraidPath m w₁ w₂} {q₁ q₂ : BraidPath m w₂ w₃} :
      PathHomotopyNoA3 m p₁ p₂ → PathHomotopyNoA3 m q₁ q₂ →
      PathHomotopyNoA3 m (p₁.append q₁) (p₂.append q₂)
  | mapCons {w₁ w₂} (s : Fin m) {p q : BraidPath m w₁ w₂} :
      PathHomotopyNoA3 m p q → PathHomotopyNoA3 m (p.mapCons s) (q.mapCons s)
  | backtrack {w₁ w₂} (e : BraidEdge m w₁ w₂) :
      PathHomotopyNoA3 m (.cons e (.single e.symm)) .nil
  | disjointComm (i j : Fin m) (h : NonAdj i j) {v₁ v₂ : List (Fin m)} (e : BraidEdge m v₁ v₂) :
      PathHomotopyNoA3 m
        (.cons (.headComm i j h v₁) (.single (.cons j (.cons i e))))
        (.cons (.cons i (.cons j e)) (.single (.headComm i j h v₂)))
  | disjointBraid (i j : Fin m) (h : Adj i j) {v₁ v₂ : List (Fin m)} (e : BraidEdge m v₁ v₂) :
      PathHomotopyNoA3 m
        (.cons (.headBraid i j h v₁) (.single (.cons j (.cons i (.cons j e)))))
        (.cons (.cons i (.cons j (.cons i e))) (.single (.headBraid i j h v₂)))
  | commHexagon (i j k : Fin m) (hij : NonAdj i j) (hik : NonAdj i k) (hjk : NonAdj j k)
      (v : List (Fin m)) :
      PathHomotopyNoA3 m (commHexLeft i j k hij hik hjk v) (commHexRight i j k hij hik hjk v)
  | braidCommOctagon (i j k : Fin m) (hij : Adj i j) (hik : NonAdj i k) (hjk : NonAdj j k)
      (v : List (Fin m)) :
      PathHomotopyNoA3 m (braidCommOctLeft i j k hij hik hjk v) (braidCommOctRight i j k hij hik hjk v)

-- ============================================================================
-- Concrete Non-Degeneracy Witnesses
-- ============================================================================

-- Allen Knutson's example 4-cycle:
-- tau_1 tau_3 tau_7 tau_9 ~ tau_3 tau_1 tau_7 tau_9 ~ tau_3 tau_1 tau_9 tau_7
-- ~ tau_1 tau_3 tau_9 tau_7 ~ tau_1 tau_3 tau_7 tau_9 (0-indexed: 0, 2, 6, 8 in Fin 9).
def knutsonWord : List (Fin 9) := [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩]

def knutson4Cycle : BraidPath 9 knutsonWord knutsonWord :=
  let t1 : Fin 9 := ⟨0, by omega⟩
  let t3 : Fin 9 := ⟨2, by omega⟩
  let t7 : Fin 9 := ⟨6, by omega⟩
  let t9 : Fin 9 := ⟨8, by omega⟩
  let h13 : NonAdj t1 t3 := Or.inl (by decide)
  let h79 : NonAdj t7 t9 := Or.inl (by decide)
  .cons (.headComm t1 t3 h13 [t7, t9])
    (.cons (.cons t3 (.cons t1 (.headComm t7 t9 h79 [])))
      (.cons (.headComm t3 t1 h13.symm [t9, t7])
        (.single (.cons t1 (.cons t3 (.headComm t9 t7 h79.symm []))))))

-- The A_3 Zamolodchikov 14-cycle on the half-twist Delta_4 in Fin 3.
def delta4Word : List (Fin 3) :=
  [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩]

def delta4Loop : BraidPath 3 delta4Word delta4Word :=
  zamolodchikovLoop ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    (Or.inl rfl) (Or.inl rfl) (Or.inl (by decide)) []

-- ============================================================================
-- Main Theorem
-- ============================================================================

-- 1. Deligne's Generating-Cycles Theorem: every loop in every connected component
--    of Tits' graph of positive braid words is null-homotopic modulo backtracks,
--    disjoint 4-cycles, A_1^3 6-cycles, A_2 x A_1 8-cycles, and A_3 14-cycles.
-- 2. Brieskorn-Saito / Garside Left-Cancellation and Left-LCM Theorem for B_m^+.
-- 3. Non-degeneracy witness 1: Knutson's 4-cycle is non-trivial in pi_1 of the graph
--    (not null-homotopic under FreeHomotopy), yet null-homotopic in PathHomotopy.
-- 4. Non-degeneracy witness 2: The A_3 Zamolodchikov 14-cycle on Delta_4 is essential
--    (not null-homotopic in PathHomotopyNoA3 even with all 4-, 6-, and 8-cycles).
theorem main :
    (∀ (m : Nat) (w : List (Fin m)) (p : BraidPath m w w),
      PathHomotopy m p .nil) ∧
    (∀ (m : Nat) (s t : Fin m) (u v : List (Fin m)),
      BraidEquiv m (s :: u) (t :: v) →
        (s = t ∧ BraidEquiv m u v) ∨
        (NonAdj s t ∧ ∃ r : List (Fin m), BraidEquiv m u (t :: r) ∧ BraidEquiv m v (s :: r)) ∨
        (Adj s t ∧ ∃ r : List (Fin m), BraidEquiv m u (t :: s :: r) ∧ BraidEquiv m v (s :: t :: r))) ∧
    (¬ FreeHomotopy 9 knutson4Cycle .nil ∧ PathHomotopy 9 knutson4Cycle .nil) ∧
    (¬ PathHomotopyNoA3 3 delta4Loop .nil) := by
  sorry

end OMA.S_mo_432075
