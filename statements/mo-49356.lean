import Mathlib.Init

/-!
MathOverflow 49356. A combinatorial five-cycle detector.
The list of oriented edges has length M (twice the undirected edge count).
The three work lists are the high vertex / edge queries, the low degree
two-step paths for preprocessing, and the paths to be tested against them.
Only three common neighbours per key need be stored. For k of order M^(1/3)
the work lists have total size O(M^(5/3)).
-/
namespace OMA.S_mo_49356

abbrev Graph := Nat → List Nat

def simple (V : List Nat) (G : Graph) : Prop :=
  V.Nodup ∧ (∀ x, (G x).Nodup) ∧ (∀ x, x ∉ G x) ∧
  ∀ x y, y ∈ G x → x ∈ V ∧ x ∈ G y

def pent (G : Graph) (h a u v b : Nat) : Prop :=
  [h,a,u,v,b].Nodup ∧ a ∈ G h ∧ u ∈ G a ∧ v ∈ G u ∧ b ∈ G v ∧ h ∈ G b

def edges (V : List Nat) (G : Graph) : List (Nat × Nat) :=
  V.flatMap fun u => (G u).map fun v => (u,v)

def high (V : List Nat) (G : Graph) (k : Nat) :=
  (V.filter fun h => decide (k ≤ (G h).length)).flatMap fun h =>
    (edges V G).map fun e => (h,e)

def wedges (V : List Nat) (G : Graph) (k : Nat) :=
  (edges V G).flatMap fun e =>
    if (G e.1).length < k then (G e.1).map fun b => (e.2,e.1,b) else []

def low (V : List Nat) (G : Graph) (k : Nat) :=
  (edges V G).flatMap fun e =>
    if (G e.1).length < k ∧ (G e.2).length < k then
      (G e.1).flatMap fun a => (G e.2).map fun b => (a,e.1,e.2,b)
    else []

def via (G : Graph) (x y : Nat) : List Nat :=
  (G x).filter fun z => decide (z ∈ G y)

def short (G : Graph) (k x y : Nat) : List Nat :=
  (via G x y).filter fun z => decide ((G z).length < k)

def detects (V : List Nat) (G : Graph) (k : Nat) : Prop :=
  (∃ h u v, (h,u,v) ∈ high V G k ∧
    ∃ a ∈ (via G u h).take 3, ∃ b ∈ (via G v h).take 3, [h,a,u,v,b].Nodup) ∨
  (∃ a u v b, (a,u,v,b) ∈ low V G k ∧
    ∃ h ∈ (short G k a b).take 3, [h,a,u,v,b].Nodup)

def upperBound : Prop :=
    ∀ (V : List Nat) (G : Graph) (k : Nat), simple V G → 0 < k →
    let M := (edges V G).length
    (high V G k).length * k ≤ M*M ∧
    (wedges V G k).length ≤ M*k ∧
    (low V G k).length ≤ M*(k*k) ∧
    (∀ a h b, (a,h,b) ∈ wedges V G k ↔ h ∈ short G k a b) ∧
    (detects V G k ↔ ∃ h a u v b, pent G h a u v b)

/-- Five layers of ordered pairs. A forward arc shifts an adjacent
    triangle by one vertex. The graph used by the detector is undirected. -/
abbrev Vertex := Fin 5 × Nat × Nat
def triple (G : Graph) (a b c : Nat) :=
  b ∈ G a ∧ c ∈ G b ∧ c ∈ G a
def arc (G : Graph) (x y : Vertex) :=
  y.1.val = (x.1.val+1)%5 ∧ x.2.2 = y.2.1 ∧ triple G x.2.1 x.2.2 y.2.2
def link (G : Graph) (x y : Vertex) := arc G x y ∨ arc G y x

def completeFive (G : Graph) : Prop :=
  ∃ a b c d e : Nat, [a,b,c,d,e].Nodup ∧
    b ∈ G a ∧ c ∈ G a ∧ d ∈ G a ∧ e ∈ G a ∧
    c ∈ G b ∧ d ∈ G b ∧ e ∈ G b ∧
    d ∈ G c ∧ e ∈ G c ∧ e ∈ G d

def cycleFive (G : Graph) : Prop :=
  ∃ x y z u v : Vertex, [x,y,z,u,v].Nodup ∧
    link G x y ∧ link G y z ∧ link G z u ∧ link G u v ∧ link G v x

def arcList (V : List Nat) (G : Graph) : List (Vertex × Vertex) :=
  ([0,1,2,3,4] : List (Fin 5)).flatMap fun i =>
    V.flatMap fun a => V.flatMap fun b =>
      (V.filter fun c => decide (b ∈ G a ∧ c ∈ G b ∧ c ∈ G a)).map fun c =>
        ((i,a,b),(⟨(i.val+1)%5,Nat.mod_lt _ (by decide)⟩,b,c))

def detectorAndReduction : Prop := upperBound ∧
    ∀ V G, simple V G →
      (arcList V G).length ≤ 5*V.length^3 ∧
      (∀ x y, (x,y) ∈ arcList V G ↔ arc G x y) ∧
      (completeFive G ↔ cycleFive G)

/- A sparse host for a circuit lower bound. Between layers i and i+1
   the edge (i,a,b,c) connects the ordered pairs (a,b) and (b,c).
   A full turn spells out the five cyclic triples of a word. -/
abbrev Word5 (n : Nat) := Fin 5 → Fin n
abbrev WireEdge (n : Nat) := Fin 5 × Fin n × Fin n × Fin n

def tile {n : Nat} (x : Word5 n) (i : Fin 5) : WireEdge n :=
  (i, x i, x (i+1), x (i+2))

def turn {n : Nat} (x : Word5 n) : List (WireEdge n) :=
  ([0,1,2,3,4] : List (Fin 5)).map (tile x)

inductive Gate (n : Nat) where
  | input (e : WireEdge n)
  | one
  | zero
  | both (a b : Nat)
  | either (a b : Nat)

/-- Leaves of a finite accepting parse tree, retaining multiplicities. -/
inductive Trace5 {n : Nat} (C : Nat → Gate n) : Nat → List (WireEdge n) → Prop where
  | leaf {g e} : C g = .input e → Trace5 C g [e]
  | unit {g} : C g = .one → Trace5 C g []
  | left {g a b s} : C g = .either a b → Trace5 C a s → Trace5 C g s
  | right {g a b s} : C g = .either a b → Trace5 C b s → Trace5 C g s
  | join {g a b s t} : C g = .both a b → Trace5 C a s → Trace5 C b t →
      Trace5 C g (s ++ t)

/-- Sound on every edge subset, with at least one read-once accepting
    parse for each minimal positive input. Gate numbers below k suffice
    for all binary AND gates. OR gates and inputs are free. -/
def circuitBound : Prop := ∀ (n k out : Nat) (C : Nat → Gate n),
    (∀ g a b, C g = .both a b → g < k) →
    (∀ s, Trace5 C out s → ∃ x : Word5 n, turn x ⊆ s) →
    (∀ x : Word5 n, ∃ s, Trace5 C out s ∧ s.Perm (turn x)) →
    n^5 ≤ k

abbrev Node5 (n : Nat) := Fin 5 × Fin n × Fin n

def step5 {n : Nat} (E : WireEdge n → Prop) (a b : Node5 n) :=
  b.1 = a.1 + 1 ∧ a.2.2 = b.2.1 ∧ E (a.1,a.2.1,a.2.2,b.2.2)

def edge5 {n : Nat} (E : WireEdge n → Prop) (a b : Node5 n) :=
  step5 E a b ∨ step5 E b a

def present5 {n : Nat} (E : WireEdge n → Prop) :=
  ∃ a b c d e : Node5 n, [a,b,c,d,e].Nodup ∧ edge5 E a b ∧ edge5 E b c ∧
    edge5 E c d ∧ edge5 E d e ∧ edge5 E e a

def hostExact : Prop := ∀ n (E : WireEdge n → Prop),
  present5 E ↔ ∃ x : Word5 n, ∀ t ∈ turn x, E t

theorem main : detectorAndReduction ∧ hostExact ∧ circuitBound := by sorry

end OMA.S_mo_49356
