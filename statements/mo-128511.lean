import Mathlib

namespace OMA.S_mo_128511

inductive BoundaryIn : Type
  | TL
  | BR
  deriving DecidableEq

inductive BoundaryOut : Type
  | BL
  | TR
  deriving DecidableEq

inductive NodeKind : Type
  | crossing (overLeftToRight : Bool)
  | strand
  deriving DecidableEq

inductive Port : Type
  | bIn (b : BoundaryIn)
  | bOut (b : BoundaryOut)
  | nodeIn (v : ℕ) (idx : Bool)
  | nodeOut (v : ℕ) (idx : Bool)
  deriving DecidableEq

def isSource (nodes : Finset ℕ) (kind : ℕ → NodeKind) : Port → Prop
  | .bIn _ => True
  | .bOut _ => False
  | .nodeIn _ _ => False
  | .nodeOut v idx =>
      v ∈ nodes ∧ match kind v with
        | .crossing _ => True
        | .strand => idx = false

def isTarget (nodes : Finset ℕ) (kind : ℕ → NodeKind) : Port → Prop
  | .bIn _ => False
  | .bOut _ => True
  | .nodeIn v idx =>
      v ∈ nodes ∧ match kind v with
        | .crossing _ => True
        | .strand => idx = false
  | .nodeOut _ _ => False

structure Diagram : Type where
  nodes : Finset ℕ
  kind : ℕ → NodeKind
  wire : Port → Port
  invWire : Port → Port
  wire_mem : ∀ p, isSource nodes kind p → isTarget nodes kind (wire p)
  inv_mem : ∀ q, isTarget nodes kind q → isSource nodes kind (invWire q)
  left_inv : ∀ p, isSource nodes kind p → invWire (wire p) = p
  right_inv : ∀ q, isTarget nodes kind q → wire (invWire q) = q

/-- Elementary moves on oriented 4-endpoint tangle diagrams (in both directions via symm):
- subdivide: planar isotopy inserting a 2-valent strand node u on an existing wire  ↦ wire a
- splice: SPLICE 1 (s = true) or SPLICE 2 (s = false) replacing crossing  by two strand nodes uL, uR
- ddLoop: LOOP 1 / LOOP 2 adding an isolated 1-node directed loop u
- symm: reverse direction of any move (contraction, reverse splice, loop erasure) -/
inductive Move : Diagram → Diagram → Prop
  | subdivide (D₁ D₂ : Diagram) (u : ℕ) (a : Port) :
      u ∉ D₁.nodes →
      isSource D₁.nodes D₁.kind a →
      D₂.nodes = insert u D₁.nodes →
      D₂.kind u = .strand →
      (∀ w ∈ D₁.nodes, D₂.kind w = D₁.kind w) →
      D₂.wire a = .nodeIn u false →
      D₂.wire (.nodeOut u false) = D₁.wire a →
      (∀ p, isSource D₁.nodes D₁.kind p → p ≠ a → D₂.wire p = D₁.wire p) →
      Move D₁ D₂
  | splice (D₁ D₂ : Diagram) (s : Bool) (v uL uR : ℕ) :
      v ∈ D₁.nodes →
      D₁.kind v = .crossing s →
      uL ≠ uR →
      uL ∉ D₁.nodes.erase v →
      uR ∉ D₁.nodes.erase v →
      D₂.nodes = insert uL (insert uR (D₁.nodes.erase v)) →
      D₂.kind uL = .strand →
      D₂.kind uR = .strand →
      (∀ w ∈ D₁.nodes.erase v, D₂.kind w = D₁.kind w) →
      (let fOut : Port → Port := fun p =>
        if p = .nodeOut v false then .nodeOut uL false
        else if p = .nodeOut v true then .nodeOut uR false else p
      let fIn : Port → Port := fun q =>
        if q = .nodeIn v false then .nodeIn uL false
        else if q = .nodeIn v true then .nodeIn uR false else q
      ∀ p, isSource D₁.nodes D₁.kind p → D₂.wire (fOut p) = fIn (D₁.wire p)) →
      Move D₁ D₂
  | addLoop (D₁ D₂ : Diagram) (u : ℕ) :
      u ∉ D₁.nodes →
      D₂.nodes = insert u D₁.nodes →
      D₂.kind u = .strand →
      (∀ w ∈ D₁.nodes, D₂.kind w = D₁.kind w) →
      D₂.wire (.nodeOut u false) = .nodeIn u false →
      (∀ p, isSource D₁.nodes D₁.kind p → D₂.wire p = D₁.wire p) →
      Move D₁ D₂
  | symm (D₁ D₂ : Diagram) :
      Move D₂ D₁ →
      Move D₁ D₂

def Reachable (D₁ D₂ : Diagram) : Prop :=
  Relation.ReflTransGen Move D₁ D₂

def r2dLHSWire : Port → Port
  | .bIn .TL => .nodeIn 0 false
  | .bIn .BR => .nodeIn 1 false
  | .nodeOut 0 false => .bOut .TR
  | .nodeOut 0 true => .nodeIn 1 true
  | .nodeOut 1 false => .bOut .BL
  | .nodeOut 1 true => .nodeIn 0 true
  | p => p

def r2dLHSInv : Port → Port
  | .nodeIn 0 false => .bIn .TL
  | .nodeIn 1 false => .bIn .BR
  | .bOut .TR => .nodeOut 0 false
  | .nodeIn 1 true => .nodeOut 0 true
  | .bOut .BL => .nodeOut 1 false
  | .nodeIn 0 true => .nodeOut 1 true
  | q => q

def r2dLHSKind : ℕ → NodeKind
  | 0 => .crossing false
  | 1 => .crossing true
  | _ => .strand

def r2dLHS : Diagram where
  nodes := {0, 1}
  kind := r2dLHSKind
  wire := r2dLHSWire
  invWire := r2dLHSInv
  wire_mem p hp := by
    rcases p with b | b | ⟨v, idx⟩ | ⟨v, idx⟩
    · cases b <;> simp [r2dLHSWire, isTarget, r2dLHSKind]
    · simp [isSource] at hp
    · simp [isSource] at hp
    · rcases hp with ⟨hv, _⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> cases idx <;> simp [r2dLHSWire, isTarget, r2dLHSKind]
  inv_mem q hq := by
    rcases q with b | b | ⟨v, idx⟩ | ⟨v, idx⟩
    · simp [isTarget] at hq
    · cases b <;> simp [r2dLHSInv, isSource, r2dLHSKind]
    · rcases hq with ⟨hv, _⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> cases idx <;> simp [r2dLHSInv, isSource, r2dLHSKind]
    · simp [isTarget] at hq
  left_inv p hp := by
    rcases p with b | b | ⟨v, idx⟩ | ⟨v, idx⟩
    · cases b <;> rfl
    · simp [isSource] at hp
    · simp [isSource] at hp
    · rcases hp with ⟨hv, _⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> cases idx <;> rfl
  right_inv q hq := by
    rcases q with b | b | ⟨v, idx⟩ | ⟨v, idx⟩
    · simp [isTarget] at hq
    · cases b <;> rfl
    · rcases hq with ⟨hv, _⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> cases idx <;> rfl
    · simp [isTarget] at hq

def r2dRHSWire : Port → Port
  | .bIn .TL => .bOut .BL
  | .bIn .BR => .bOut .TR
  | p => p

def r2dRHSInv : Port → Port
  | .bOut .BL => .bIn .TL
  | .bOut .TR => .bIn .BR
  | q => q

def r2dRHS : Diagram where
  nodes := ∅
  kind := fun _ => .strand
  wire := r2dRHSWire
  invWire := r2dRHSInv
  wire_mem p hp := by
    rcases p with b | b | ⟨v, idx⟩ | ⟨v, idx⟩
    · cases b <;> simp [r2dRHSWire, isTarget]
    · simp [isSource] at hp
    · simp [isSource] at hp
    · simp [isSource] at hp
  inv_mem q hq := by
    rcases q with b | b | ⟨v, idx⟩ | ⟨v, idx⟩
    · simp [isTarget] at hq
    · cases b <;> simp [r2dRHSInv, isSource]
    · simp [isTarget] at hq
    · simp [isTarget] at hq
  left_inv p hp := by
    rcases p with b | b | ⟨v, idx⟩ | ⟨v, idx⟩
    · cases b <;> rfl
    · simp [isSource] at hp
    · simp [isSource] at hp
    · simp [isSource] at hp
  right_inv q hq := by
    rcases q with b | b | ⟨v, idx⟩ | ⟨v, idx⟩
    · simp [isTarget] at hq
    · cases b <;> rfl
    · simp [isTarget] at hq
    · simp [isTarget] at hq

/-- Oriented Reidemeister move R2d cannot be achieved by splices and loop adding/erasing. -/
theorem main : ¬ Reachable r2dLHS r2dRHS := by
  sorry

end OMA.S_mo_128511
