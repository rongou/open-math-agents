import Mathlib.Data.Nat.Basic

/-!
# η-Reduction in Interaction Nets and Untyped λ-Calculus (mo-126941)

Formalizes untyped λ-calculus with de Bruijn indices (`Term`, `shift`, `subst`,
`BetaStep`, `EtaStep`, `Star`, `IsBetaNormal`, `IsEtaNormal`) and
deterministic interaction-net rewriting systems (`INet`, `NetEq`, `NetStep`,
`IsNetNormal`), establishing:
1. Exact characterization of `IsBetaNormal` via `BetaStep` (no β-redexes).
2. Strong normalization (`termSize` strictly decreases), preservation of
   β-normality, and confluence / uniqueness of η-normal forms for `EtaStep`.
3. One-step diamond property and Church-Rosser confluence (with normal-form
   uniqueness up to multiset permutation `NetEq`) for deterministic
   interaction-net systems.
4. Exact obstruction for η in pure β-interaction nets: on the sound β-net
   encoding `betaNet`, `lam (app (var 1) (var 0))` and `var 0` are both
   β-normal and active-pair-free normal nets yet distinct (`betaNet` is not
   η-invariant).
-/

namespace OMA.S_mo_126941

/-- Untyped λ-terms in de Bruijn representation. -/
inductive Term : Type
  | var : Nat → Term
  | app : Term → Term → Term
  | lam : Term → Term
  deriving DecidableEq

/-- Term size (number of constructors). -/
def termSize : Term → Nat
  | .var _ => 1
  | .app t₁ t₂ => 1 + termSize t₁ + termSize t₂
  | .lam t => 1 + termSize t

/-- De Bruijn index shift by `d` above cutoff `c`. -/
def shift (d c : Nat) : Term → Term
  | .var k => if k < c then .var k else .var (k + d)
  | .app t₁ t₂ => .app (shift d c t₁) (shift d c t₂)
  | .lam t => .lam (shift d (c + 1) t)

/-- Capture-avoiding de Bruijn substitution `t[k := s]`. -/
def subst (k : Nat) (s : Term) : Term → Term
  | .var m =>
    if m = k then s
    else if k < m then .var (m - 1)
    else .var m
  | .app t₁ t₂ => .app (subst k s t₁) (subst k s t₂)
  | .lam t => .lam (subst (k + 1) (shift 1 0 s) t)

/-- Decidable check whether de Bruijn index `k` occurs free in `t`. -/
def freeIn (k : Nat) : Term → Bool
  | .var m => decide (m = k)
  | .app t₁ t₂ => freeIn k t₁ || freeIn k t₂
  | .lam t => freeIn (k + 1) t

/-- Single-step β-reduction. -/
inductive BetaStep : Term → Term → Prop
  | beta (t s : Term) : BetaStep (.app (.lam t) s) (subst 0 s t)
  | appL {t₁ t₁' t₂ : Term} : BetaStep t₁ t₁' → BetaStep (.app t₁ t₂) (.app t₁' t₂)
  | appR {t₁ t₂ t₂' : Term} : BetaStep t₂ t₂' → BetaStep (.app t₁ t₂) (.app t₁ t₂')
  | lam {t t' : Term} : BetaStep t t' → BetaStep (.lam t) (.lam t')

/-- Single-step η-reduction (`λx. (↑x) 0 →η x`). -/
inductive EtaStep : Term → Term → Prop
  | eta (t : Term) : EtaStep (.lam (.app (shift 1 0 t) (.var 0))) t
  | appL {t₁ t₁' t₂ : Term} : EtaStep t₁ t₁' → EtaStep (.app t₁ t₂) (.app t₁' t₂)
  | appR {t₁ t₂ t₂' : Term} : EtaStep t₂ t₂' → EtaStep (.app t₁ t₂) (.app t₁ t₂')
  | lam {t t' : Term} : EtaStep t t' → EtaStep (.lam t) (.lam t')

/-- Reflexive-transitive closure of a relation. -/
inductive Star {α : Type} (R : α → α → Prop) : α → α → Prop
  | refl (a : α) : Star R a a
  | step {a b c : α} : R a b → Star R b c → Star R a c

/-- β-normal form predicate. -/
def IsBetaNormal : Term → Bool
  | .var _ => true
  | .app (.lam _) _ => false
  | .app t₁ t₂ => IsBetaNormal t₁ && IsBetaNormal t₂
  | .lam t => IsBetaNormal t

/-- η-normal form predicate. -/
def IsEtaNormal : Term → Bool
  | .var _ => true
  | .app t₁ t₂ => IsEtaNormal t₁ && IsEtaNormal t₂
  | .lam (.app u (.var 0)) => freeIn 0 u && IsEtaNormal u
  | .lam t => IsEtaNormal t

/-- Interaction net modeled as a multiset (list) of disjoint active pairs
together with passive inert nodes (`inert`). -/
structure INet where
  active : List (Nat × Nat)
  inert : List Nat
  deriving DecidableEq

/-- Multiset equivalence of interaction nets (up to ordering of active pairs and inert nodes). -/
def NetEq (N₁ N₂ : INet) : Prop :=
  N₁.active.Perm N₂.active ∧ N₁.inert.Perm N₂.inert

/-- Deterministic interaction-net rule mapping an active pair `(a, b)`
to new active pairs and new inert nodes. -/
structure INRule where
  apply : Nat → Nat → List (Nat × Nat) × List Nat

/-- Single-step interaction-net reduction at index `i` in `N.active`. -/
def NetStep (R : INRule) (N₁ N₂ : INet) : Prop :=
  ∃ (i : Nat) (p : Nat × Nat),
    N₁.active[i]? = some p ∧
    let (newAct, newInert) := R.apply p.1 p.2
    N₂.active = N₁.active.take i ++ newAct ++ N₁.active.drop (i + 1) ∧
    N₂.inert = N₁.inert ++ newInert

/-- A net is in normal form if it has no active pairs. -/
def IsNetNormal (N : INet) : Prop :=
  N.active = []

/-- Pure β-net encoding of a λ-term into `INet` (`lam` = 1, `app` = 2, `var k` = k + 3;
only β-redexes `app (lam _)` produce active pairs `(1, 2)`). -/
def betaNet : Term → INet
  | .var k => ⟨[], [k + 3]⟩
  | .app (.lam t) s =>
    let nt := betaNet t
    let ns := betaNet s
    ⟨(1, 2) :: (nt.active ++ ns.active), nt.inert ++ ns.inert⟩
  | .app t₁ t₂ =>
    let nt₁ := betaNet t₁
    let nt₂ := betaNet t₂
    ⟨nt₁.active ++ nt₂.active, 2 :: (nt₁.inert ++ nt₂.inert)⟩
  | .lam t =>
    let nt := betaNet t
    ⟨nt.active, 1 :: nt.inert⟩

theorem main :
    (∀ t : Term, IsBetaNormal t = true ↔ ¬ ∃ t' : Term, BetaStep t t') ∧
    (∀ t₁ t₂ : Term, EtaStep t₁ t₂ → termSize t₂ < termSize t₁) ∧
    (∀ t₁ t₂ : Term, IsBetaNormal t₁ = true → EtaStep t₁ t₂ → IsBetaNormal t₂ = true) ∧
    (∃ etaNorm : Term → Term,
      (∀ t : Term, Star EtaStep t (etaNorm t) ∧ IsEtaNormal (etaNorm t) = true) ∧
      (∀ t u : Term, Star EtaStep t u → IsEtaNormal u = true → u = etaNorm t)) ∧
    (∀ (R : INRule) (N N₁ N₂ : INet),
      NetStep R N N₁ → NetStep R N N₂ →
      ∃ N₃ N₃' : INet, (NetEq N₁ N₃ ∨ NetStep R N₁ N₃) ∧ (NetEq N₂ N₃' ∨ NetStep R N₂ N₃') ∧ NetEq N₃ N₃') ∧
    (∀ (R : INRule) (N N₁ N₂ : INet),
      Star (NetStep R) N N₁ → Star (NetStep R) N N₂ →
      IsNetNormal N₁ → IsNetNormal N₂ →
      NetEq N₁ N₂) ∧
    (IsBetaNormal (.lam (.app (shift 1 0 (.var 0)) (.var 0))) = true ∧
      IsBetaNormal (.var 0) = true ∧
      IsNetNormal (betaNet (.lam (.app (shift 1 0 (.var 0)) (.var 0)))) ∧
      IsNetNormal (betaNet (.var 0)) ∧
      betaNet (.lam (.app (shift 1 0 (.var 0)) (.var 0))) ≠ betaNet (.var 0)) := by
  sorry

end OMA.S_mo_126941
