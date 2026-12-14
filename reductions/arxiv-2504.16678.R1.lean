import OMAStatements.S_arxiv_2504_16678

/-!
# Reduction of Conjecture 1.8 (Wannerer, arXiv:2504.16678) by dimension and arrangement complexity

Credit: @bigdegenenergy

We decompose Conjecture 1.8 for a finite spanning line arrangement `E` in `ℝ^n` (`0 < n`) into
three disjoint regimes based on ambient dimension `n` and the number of lines `|E|`
(using the linear-algebraic lower bound `n ≤ |E|` for spanning line arrangements and the
uniqueness `|E| = 1` when `n = 1`):

* `H1` (`0 < n ≤ 2` and `E.card = n`): the Boolean arrangement / parallelotope subalgebra in
  dimensions `n ≤ 2` (principally `n = 2, |E| = 2`, covering both `k = 0` and `k = 1`
  injective Hard Lefschetz and Hodge–Riemann relations).
* `H2` (`n = 2` and `2 < E.card`): general planar polygon subalgebras with three or more
  conormal directions.
* `H3` (`3 ≤ n`): higher-dimensional intersection polytope subalgebras.
-/

namespace OMA.R_arxiv_2504_16678_R1

open OMA.S_arxiv_2504_16678

/-- The Boolean arrangement / parallelotope case in dimensions `n ≤ 2` (`E.card = n`). -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → n ≤ 2 → ∀ (E : Lines n), spanningLines E → E.card = n →
    ∀ (k : ℕ), k ≤ n / 2 → ∀ (C₀ : Polytope n), coneRepresentative E C₀ →
    ∀ (C : Fin (n - 2 * k) → Polytope n), (∀ i, coneRepresentative E (C i)) →
    (∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (List.ofFn C) → vanishesAfter x []) ∧
    (∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (C₀ :: List.ofFn C) →
      0 ≤ hodgeValue x (List.ofFn C) ∧
        (hodgeValue x (List.ofFn C) = 0 ↔ vanishesAfter x []))

/-- General planar arrangements in `ℝ²` with `2 < E.card` spanning lines. -/
def H2 : Prop :=
  ∀ (E : Lines 2), spanningLines E → 2 < E.card →
    ∀ (k : ℕ), k ≤ 1 → ∀ (C₀ : Polytope 2), coneRepresentative E C₀ →
    ∀ (C : Fin (2 - 2 * k) → Polytope 2), (∀ i, coneRepresentative E (C i)) →
    (∀ x : Combination 2 k, allowedCombination E x →
      vanishesAfter x (List.ofFn C) → vanishesAfter x []) ∧
    (∀ x : Combination 2 k, allowedCombination E x →
      vanishesAfter x (C₀ :: List.ofFn C) →
      0 ≤ hodgeValue x (List.ofFn C) ∧
        (hodgeValue x (List.ofFn C) = 0 ↔ vanishesAfter x []))

/-- Higher-dimensional arrangements (`3 ≤ n`). -/
def H3 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (E : Lines n), spanningLines E →
    ∀ (k : ℕ), k ≤ n / 2 → ∀ (C₀ : Polytope n), coneRepresentative E C₀ →
    ∀ (C : Fin (n - 2 * k) → Polytope n), (∀ i, coneRepresentative E (C i)) →
    (∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (List.ofFn C) → vanishesAfter x []) ∧
    (∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (C₀ :: List.ofFn C) →
      0 ≤ hodgeValue x (List.ofFn C) ∧
        (hodgeValue x (List.ofFn C) = 0 ↔ vanishesAfter x []))

lemma finrank_sup_le_card {n : ℕ} (F : Lines n)
    (hF : ∀ L ∈ F, Module.finrank ℝ L = 1) :
    Module.finrank ℝ ↥(F.sup id) ≤ F.card := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp
  | @insert L G hLG ih =>
    rw [Finset.sup_insert, id_eq, Finset.card_insert_of_notMem hLG]
    have hL : Module.finrank ℝ L = 1 := hF L (Finset.mem_insert_self L G)
    have hG : Module.finrank ℝ ↥(G.sup id) ≤ G.card :=
      ih (fun M hM => hF M (Finset.mem_insert_of_mem hM))
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq L (G.sup id)
    omega

lemma sup_eq_top_of_spanningLines {n : ℕ} {E : Lines n} (hE : spanningLines E) :
    E.sup id = ⊤ := by
  apply top_unique
  rw [← hE.2, Submodule.span_le]
  rintro u ⟨L, hLE, huL⟩
  exact Finset.le_sup (f := id) hLE huL

lemma dim_le_card_of_spanningLines {n : ℕ} {E : Lines n} (hE : spanningLines E) :
    n ≤ E.card := by
  have hsup : E.sup id = ⊤ := sup_eq_top_of_spanningLines hE
  have hle : Module.finrank ℝ ↥(E.sup id) ≤ E.card := finrank_sup_le_card E hE.1
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ (Space n)) = n := by
    rw [finrank_top, Module.finrank_fin_fun]
  rwa [hsup, htop] at hle

lemma card_eq_one_of_spanningLines_dim_one {E : Lines 1} (hE : spanningLines E) :
    E.card = 1 := by
  classical
  have hge : 1 ≤ E.card := dim_le_card_of_spanningLines hE
  have hsub : E ⊆ ({⊤} : Finset (Submodule ℝ (Space 1))) := by
    intro L hLE
    rw [Finset.mem_singleton]
    apply Submodule.eq_top_of_finrank_eq
    rw [hE.1 L hLE, Module.finrank_fin_fun]
  have hle : E.card ≤ 1 := by
    simpa using Finset.card_le_card hsub
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2504_16678.main := by
  intro h1 h2 h3 n hn E hE
  by_cases hn3 : 3 ≤ n
  · exact h3 n hn3 E hE
  · have hcard : n ≤ E.card := dim_le_card_of_spanningLines hE
    obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    · exact h1 1 hn (by omega) E hE (card_eq_one_of_spanningLines_dim_one hE)
    · by_cases hE2 : E.card = 2
      · exact h1 2 hn (by omega) E hE hE2
      · have hgt : 2 < E.card := by omega
        intro k hk
        exact h2 E hE hgt k (by omega)

end OMA.R_arxiv_2504_16678_R1
