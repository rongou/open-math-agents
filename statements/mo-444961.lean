import Mathlib.Tactic.AdaptationNote

/-!
# Counterexample to the definable (p,q)-theorem outside NIP (`mo-444961`)

Pierre Simon conjectured (and Kaplan proved) a definable (p,q)-theorem in NIP theories:
if `φ(x; d)` does not fork over `M`, then there is an `M`-definable formula `θ(y) ∈ tp(d/M)`
such that `{φ(x; d') : θ(d')}` is consistent.

We construct a concrete counterexample outside NIP (in the simple, hence NTP2, theory of
the Rado graph `(ℕ, radoEdge)`):
1. `radoEdge` is symmetric, irreflexive, and satisfies the full Rado extension axiom.
2. `radoEdge` has the Independence Property (every finite `n` is shattered), so the theory
   is outside NIP.
3. The formula `radoFormula x (y₁, y₂) := radoEdge x y₁ ∧ ¬ radoEdge x y₂` does not divide
   along any order-indiscernible sequence of pairs with distinct coordinates: every finite
   subset of instances along the sequence is satisfiable in the Rado graph.
4. For every finite parameter set `M : List ℕ`, there exists a pair `d = (a, b)` with
   `a ≠ b` such that for every quantifier-free `M`-formula `θ(y₁, y₂)` (which by
   quantifier elimination of the Rado graph exhausts all first-order `M`-formulas) with
   `θ(d)`, the partial type `{radoFormula x d' : θ(d')}` is already 2-inconsistent.
-/

namespace OMA.S_mo_444961

/-- The Rado (Ackermann / BIT) graph relation on `ℕ`. -/
def radoEdge (u v : Nat) : Prop :=
  (u < v ∧ Nat.testBit v u = true) ∨ (v < u ∧ Nat.testBit u v = true)

/-- The binary-parameter formula `φ(x; y₁, y₂) := E(x, y₁) ∧ ¬ E(x, y₂)`. -/
def radoFormula (x : Nat) (d : Nat × Nat) : Prop :=
  radoEdge x d.1 ∧ ¬ radoEdge x d.2

/-- Equality-level order-indiscernibility for a sequence of vertex pairs. -/
def IsPairIndiscernible (seq : Nat → Nat × Nat) : Prop :=
  (∀ i₁ j₁ i₂ j₂, i₁ < j₁ → i₂ < j₂ →
    ((seq i₁).1 = (seq j₁).1 ↔ (seq i₂).1 = (seq j₂).1) ∧
    ((seq i₁).2 = (seq j₁).2 ↔ (seq i₂).2 = (seq j₂).2) ∧
    ((seq i₁).1 = (seq j₁).2 ↔ (seq i₂).1 = (seq j₂).2) ∧
    ((seq i₁).2 = (seq j₁).1 ↔ (seq i₂).2 = (seq j₂).1)) ∧
  (∀ i j, (seq i).1 = (seq i).2 ↔ (seq j).1 = (seq j).2)

/-- Quantifier-free first-order formulas in the language of graphs `{=, E}` in two free
variables `(y₁, y₂)` with parameters from `ℕ`. -/
inductive GraphFormula2 : Type
  | varEq : GraphFormula2
  | varEdge : GraphFormula2
  | eqParam1 : Nat → GraphFormula2
  | eqParam2 : Nat → GraphFormula2
  | edgeParam1 : Nat → GraphFormula2
  | edgeParam2 : Nat → GraphFormula2
  | not : GraphFormula2 → GraphFormula2
  | and : GraphFormula2 → GraphFormula2 → GraphFormula2
  | or : GraphFormula2 → GraphFormula2 → GraphFormula2

/-- Predicate asserting that all parameters occurring in `θ` belong to `M`. -/
def paramsIn (M : List Nat) : GraphFormula2 → Prop
  | .varEq => True
  | .varEdge => True
  | .eqParam1 m => m ∈ M
  | .eqParam2 m => m ∈ M
  | .edgeParam1 m => m ∈ M
  | .edgeParam2 m => m ∈ M
  | .not φ => paramsIn M φ
  | .and φ ψ => paramsIn M φ ∧ paramsIn M ψ
  | .or φ ψ => paramsIn M φ ∧ paramsIn M ψ

/-- Tarski semantics of `GraphFormula2` in the Rado graph `(ℕ, radoEdge)`. -/
def evalFormula2 : GraphFormula2 → Nat × Nat → Prop
  | .varEq, d => d.1 = d.2
  | .varEdge, d => radoEdge d.1 d.2
  | .eqParam1 m, d => d.1 = m
  | .eqParam2 m, d => d.2 = m
  | .edgeParam1 m, d => radoEdge d.1 m
  | .edgeParam2 m, d => radoEdge d.2 m
  | .not φ, d => ¬ evalFormula2 φ d
  | .and φ ψ, d => evalFormula2 φ d ∧ evalFormula2 ψ d
  | .or φ ψ, d => evalFormula2 φ d ∨ evalFormula2 ψ d

theorem main :
    -- (1) The Rado graph is symmetric, irreflexive, and satisfies the full extension axiom.
    (∀ u v, radoEdge u v ↔ radoEdge v u) ∧
    (∀ u, ¬ radoEdge u u) ∧
    (∀ A B : List Nat, (∀ a ∈ A, a ∉ B) →
      ∃ x : Nat, (∀ a ∈ A, radoEdge x a) ∧ (∀ b ∈ B, ¬ radoEdge x b)) ∧
    -- (2) Independence Property (outside NIP): every finite n is shattered by radoEdge.
    (∀ n : Nat, ∃ a : Fin n → Nat, ∀ S : Fin n → Bool, ∃ b : Nat,
      ∀ i : Fin n, radoEdge (a i) b ↔ S i = true) ∧
    -- (3) Non-dividing: radoFormula is finitely satisfiable along every indiscernible
    --     sequence of pairs with distinct coordinates.
    (∀ seq : Nat → Nat × Nat, IsPairIndiscernible seq → (seq 0).1 ≠ (seq 0).2 →
      ∀ I : List Nat, ∃ x : Nat, ∀ i ∈ I, radoFormula x (seq i)) ∧
    -- (4) Counterexample to the definable (p,q)-theorem: for every finite parameter set M,
    --     there is a pair d = (a, b) with a ≠ b such that for every M-formula θ satisfied
    --     by d, the partial type {radoFormula x d' : θ(d')} is 2-inconsistent.
    (∀ M : List Nat, ∃ d : Nat × Nat, d.1 ≠ d.2 ∧
      ∀ θ : GraphFormula2, paramsIn M θ → evalFormula2 θ d →
        ∃ d₁ d₂ : Nat × Nat, evalFormula2 θ d₁ ∧ evalFormula2 θ d₂ ∧
          ∀ x : Nat, ¬ (radoFormula x d₁ ∧ radoFormula x d₂)) := by
  sorry

end OMA.S_mo_444961
