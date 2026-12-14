import OMAReductions.R_opg_5_flow_conjecture_R2

-- Reduction opg-5-flow-conjecture.R2.H2.R1 of step opg-5-flow-conjecture.R2.H2
-- Credit: @asefal

/-!
# 5-flow conjecture: reduction to snarks of girth at least 8

The step `OMA.R_opg_5_flow_conjecture_R2.H2` (a bridgeless multigraph that is not
4-edge-connected has a nowhere-zero 5-flow) is as strong as the whole conjecture, since adjoining
isolated vertices destroys 4-edge-connectivity. This file proves it, for every bridgeless
multigraph, from three hypotheses, by strong induction on `|V| + |E|`.

A *core graph* below is a multigraph that is loopless, has no parallel edges, is cubic (every
vertex is incident with exactly 3 edges), is 3-edge-connected (every cut between two nonempty
vertex sets has at least 3 edges) and has no cycle of length 3, 4, 5, 6 or 7 (girth at least 8).

* `H1` (minimal counterexample, known): if every bridgeless multigraph with a smaller value of
  `|V| + |E|` has a nowhere-zero 5-flow, then so does the bridgeless multigraph `G`, or `G` is a
  core graph. This is the classical chain of reductions for a smallest counterexample (loops,
  2-edge-cuts, digons, triangles and 4-cycles, vertex separations, splitting off two edges at a
  vertex of degree at least 4 by Fleischner's splitting lemma) together with the reducibility of
  5-, 6- and 7-cycles for 5-flows. Kochol (J. Combin. Theory Ser. B 100 (2010) 381-389) shows
  more: a smallest counterexample is cubic of girth at least 11.
* `H2` (known): a core graph with a proper 3-edge-colouring has a nowhere-zero 5-flow (two colour
  classes are disjoint unions of even cycles, giving a nowhere-zero 4-flow).
* `H3` (open): a core graph without a proper 3-edge-colouring, that is a snark of girth at least
  8, has a nowhere-zero 5-flow. This is Tutte's conjecture in its classical form for snarks.
-/

namespace OMA.R_opg_5_flow_conjecture_R2_H2_R1

open OMA.S_opg_5_flow_conjecture

/-- Minimal counterexample: if every bridgeless multigraph with smaller `|V| + |E|` has a
nowhere-zero 5-flow, then `G` has one, or `G` is a core graph (loopless, no parallel edges,
cubic, 3-edge-connected, no cycle of length 3 to 7). -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    Bridgeless tail head →
    (∀ (V' E' : Type) [Fintype V'] [Fintype E'] [DecidableEq V'] (tail' head' : E' → V'),
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      Bridgeless tail' head' → ∃ f : E' → ℤ, IsNowhereZeroFlow tail' head' 5 f) →
    (∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f) ∨
      ((∀ e : E, tail e ≠ head e) ∧
       (∀ e₁ e₂ : E, e₁ ≠ e₂ →
         ¬ ((tail e₂ = tail e₁ ∧ head e₂ = head e₁) ∨ (tail e₂ = head e₁ ∧ head e₂ = tail e₁))) ∧
       (∀ x : V, (Finset.univ.filter (fun e : E => tail e = x ∨ head e = x)).card = 3) ∧
       (∀ X : Finset V, X.Nonempty → (Finset.univ \ X).Nonempty →
         3 ≤ (Finset.univ.filter
           (fun e : E => (tail e ∈ X ∧ head e ∉ X) ∨ (tail e ∉ X ∧ head e ∈ X))).card) ∧
       (∀ (k : ℕ) (hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7),
         ¬ ∃ v : Fin k → V, Function.Injective v ∧ ∀ i : Fin k, ∃ e : E,
           (tail e = v i ∧ head e =
              v ⟨(i.val + 1) % k, Nat.mod_lt _ (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega)⟩) ∨
           (tail e = v ⟨(i.val + 1) % k, Nat.mod_lt _ (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega)⟩ ∧
              head e = v i)))

/-- A 3-edge-colourable core graph has a nowhere-zero 5-flow. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    Bridgeless tail head →
    (∀ e : E, tail e ≠ head e) →
    (∀ e₁ e₂ : E, e₁ ≠ e₂ →
      ¬ ((tail e₂ = tail e₁ ∧ head e₂ = head e₁) ∨ (tail e₂ = head e₁ ∧ head e₂ = tail e₁))) →
    (∀ x : V, (Finset.univ.filter (fun e : E => tail e = x ∨ head e = x)).card = 3) →
    (∀ X : Finset V, X.Nonempty → (Finset.univ \ X).Nonempty →
      3 ≤ (Finset.univ.filter
        (fun e : E => (tail e ∈ X ∧ head e ∉ X) ∨ (tail e ∉ X ∧ head e ∈ X))).card) →
    (∀ (k : ℕ) (hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7),
      ¬ ∃ v : Fin k → V, Function.Injective v ∧ ∀ i : Fin k, ∃ e : E,
        (tail e = v i ∧ head e =
           v ⟨(i.val + 1) % k, Nat.mod_lt _ (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega)⟩) ∨
        (tail e = v ⟨(i.val + 1) % k, Nat.mod_lt _ (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega)⟩ ∧
           head e = v i)) →
    (∃ c : E → Fin 3, ∀ e₁ e₂ : E, e₁ ≠ e₂ →
      (tail e₁ = tail e₂ ∨ tail e₁ = head e₂ ∨ head e₁ = tail e₂ ∨ head e₁ = head e₂) →
      c e₁ ≠ c e₂) →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f

/-- A core graph with no proper 3-edge-colouring (a snark of girth at least 8) has a
nowhere-zero 5-flow. -/
def H3 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    Bridgeless tail head →
    (∀ e : E, tail e ≠ head e) →
    (∀ e₁ e₂ : E, e₁ ≠ e₂ →
      ¬ ((tail e₂ = tail e₁ ∧ head e₂ = head e₁) ∨ (tail e₂ = head e₁ ∧ head e₂ = tail e₁))) →
    (∀ x : V, (Finset.univ.filter (fun e : E => tail e = x ∨ head e = x)).card = 3) →
    (∀ X : Finset V, X.Nonempty → (Finset.univ \ X).Nonempty →
      3 ≤ (Finset.univ.filter
        (fun e : E => (tail e ∈ X ∧ head e ∉ X) ∨ (tail e ∉ X ∧ head e ∈ X))).card) →
    (∀ (k : ℕ) (hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7),
      ¬ ∃ v : Fin k → V, Function.Injective v ∧ ∀ i : Fin k, ∃ e : E,
        (tail e = v i ∧ head e =
           v ⟨(i.val + 1) % k, Nat.mod_lt _ (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega)⟩) ∨
        (tail e = v ⟨(i.val + 1) % k, Nat.mod_lt _ (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega)⟩ ∧
           head e = v i)) →
    ¬ (∃ c : E → Fin 3, ∀ e₁ e₂ : E, e₁ ≠ e₂ →
      (tail e₁ = tail e₂ ∨ tail e₁ = head e₂ ∨ head e₁ = tail e₂ ∨ head e₁ = head e₂) →
      c e₁ ≠ c e₂) →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f

theorem main : H1 → H2 → H3 → OMA.R_opg_5_flow_conjecture_R2.H2 := by
  intro h1 h2 h3
  have key : ∀ (n : ℕ) (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
      Fintype.card V + Fintype.card E = n → Bridgeless tail head →
      ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V E _ _ _ tail head hn hbr
      rcases h1 V E tail head hbr (fun V' E' _ _ _ tail' head' hlt hbr' =>
          ih (Fintype.card V' + Fintype.card E') (by omega) V' E' tail' head' rfl hbr') with
        hf | ⟨hl, hs, hc, h3e, hg⟩
      · exact hf
      · by_cases hcol : ∃ c : E → Fin 3, ∀ e₁ e₂ : E, e₁ ≠ e₂ →
            (tail e₁ = tail e₂ ∨ tail e₁ = head e₂ ∨ head e₁ = tail e₂ ∨ head e₁ = head e₂) →
            c e₁ ≠ c e₂
        · exact h2 V E tail head hbr hl hs hc h3e hg hcol
        · exact h3 V E tail head hbr hl hs hc h3e hg hcol
  intro V E _ _ _ tail head hbr _
  exact key _ V E tail head rfl hbr

end OMA.R_opg_5_flow_conjecture_R2_H2_R1
