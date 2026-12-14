import Mathlib.Data.Fintype.Card

/-! # Circuits by Level (Layering a DAG circuit)
Source: https://mathoverflow.net/questions/77183
Credit: @yhay81

The question considers Boolean circuits divided into layers so that gates at
layer `i + 1` may only take inputs from layer `i` ("layered" circuits). As
noted in the comments, restricting to layered circuits does not change the
computed function and costs only a modest number of additional identity
(buffer) gates.

We formalize this circuit-layering theorem: given any finite DAG circuit
`(V, E)` with topological layer assignment `depth : V → ℕ` (`depth u < depth v`
for every edge `(u, v) ∈ E`, `depth v ≤ D` for all `v`) and evaluated gate
values `val : V → Bool`, there exists a finite layered circuit
`(V', E', depth', val')` with an embedding `emb : V → V'` such that:
1. `emb` is injective and preserves both layer (`depth' (emb v) = depth v`)
   and evaluated output (`val' (emb v) = val v`).
2. Every edge `E' a b` goes strictly from one layer to the next
   (`depth' b = depth' a + 1`), and `depth' a ≤ D` for all `a : V'`.
3. Every original edge `(u, v) ∈ E` supplies `val u` to `emb v` via an
   incoming edge `E' a (emb v)` with `val' a = val u`, and every added buffer
   gate `b ∉ Set.range emb` copies its incoming value (`E' a b → val' b = val' a`).
4. The total number of gates satisfies `Fintype.card V' ≤ Fintype.card V + E.card * D`.
-/

namespace OMA.S_mo_77183

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V]
      (E : Finset (V × V)) (depth : V → ℕ) (D : ℕ) (val : V → Bool),
      (∀ e ∈ E, depth e.1 < depth e.2) →
      (∀ v : V, depth v ≤ D) →
      ∃ (V' : Type) (_ : Fintype V') (E' : V' → V' → Prop)
        (depth' : V' → ℕ) (val' : V' → Bool) (emb : V → V'),
        Function.Injective emb ∧
        (∀ v : V, depth' (emb v) = depth v ∧ val' (emb v) = val v) ∧
        (∀ a : V', depth' a ≤ D) ∧
        (∀ a b : V', E' a b → depth' b = depth' a + 1) ∧
        (∀ e ∈ E, ∃ a : V', E' a (emb e.2) ∧ val' a = val e.1) ∧
        (∀ b : V', (∀ v : V, emb v ≠ b) →
          (∃ a : V', E' a b) ∧ (∀ a : V', E' a b → val' b = val' a)) ∧
        Fintype.card V' ≤ Fintype.card V + E.card * D := by
  sorry

end OMA.S_mo_77183
