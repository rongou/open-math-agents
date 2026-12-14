import OMAStatements.S_arxiv_2507_10266
import Mathlib

/-!
# Reduction of `arxiv-2507.10266` (Conjectures 7 and 11, Directed Borodin–Kostochka)

Harutyunyan, Kawarabayashi, Picasarri-Arrieta, and Puig i Surroca (`arXiv:2507.10266`) pose two
directed analogues of the Borodin–Kostochka conjecture for loopless digraphs `D` with `Δ ≥ 9`, no
`Δ`-biclique, and no copy of `C_3 ⊞ K_{Δ - 2}` (`ContainsObstruction D Δ`):
- Conjecture 7 (Clause 1 of `main`): if `inDegree D v * outDegree D v ≤ Δ ^ 2` for all `v`, then
  `DiColorable D (Δ - 1)`.
- Conjecture 11 (Clause 2 of `main`): if `outDegree D v ≤ Δ` for all `v` (with unbounded
  `inDegree`), then `DiColorable D (Δ - 1)`.

In this file we prove unconditionally for all `Δ ≥ 9` the structural reduction framework of
Sections 4.1 and 5 of `arXiv:2507.10266`, narrowing Conjecture 7 to strongly connected, vertex-
and arc-critical digraphs with tightly sandwiched degrees (`H1`) and deriving Conjecture 11 from
`H1` together with the Section 5 neighborhood-symmetrization and discharging pivot core (`H2`):

1. `containsObstruction_iff_induced`: under `K_Δ`-biclique-freeness, `ContainsObstruction D Δ` is
   equivalent to containing an induced `C_3 ⊞ K_{Δ - 2}` (all three cycle arcs simple).
2. `dicolorable_of_card_le`: every loopless `K_Δ`-biclique-free digraph on `n ≤ Δ` vertices
   (`2 ≤ Δ`) is `(Δ - 1)`-dicolorable.
3. `dicolorable_of_delete_outDegree_lt`, `dicolorable_reverse_iff`, and
   `dicolorable_of_delete_inDegree_lt`: deleting any vertex of `min(inDegree, outDegree) < k`
   extends any `k`-dicoloring.
4. `dicolorable_of_no_arc_across_cut`: `k`-dicolorability glues across any nontrivial one-way
   vertex cut (`∀ u ∈ S, ∀ w ∉ S, ¬ D u w`), reducing minimal counterexamples to strongly
   connected digraphs (`∀ u w, Relation.ReflTransGen D u w`).
5. `simple_arc_has_simple_neighbors` (Lemma 15 of `arXiv:2507.10266`): in any arc-critical
   non-`k`-dicolorable loopless digraph, every simple arc `u → w` admits both a simple
   out-neighbor of `w` and a simple in-neighbor of `u`.
6. `clause1_of_H1` (Section 4.1 reduction, including Lemma 14 degree sandwich
   `Δ - 1 ≤ inDegree, outDegree ≤ Δ + 1`): reduces Clause 1 unconditionally to `H1`.
7. `no_biclique_join_three_of_minimal` (generalizing Claim 12.1 of `arXiv:2507.10266`): in any
   vertex-minimal counterexample with `outDegree ≤ Δ` (`9 ≤ Δ`), no `(Δ - 2)`-biclique has digons
   to three distinct external vertices (`¬ (H_3 ⊞ K_{Δ - 2})` for every `3`-vertex digraph `H_3`).
8. `inNeighborhood_isBiclique_of_low_inDegree` (Claim 12.4 of `arXiv:2507.10266`): in any
   simple-arc-minimal counterexample with `outDegree ≤ Δ`, every vertex `v` with
   `inDegree D v = Δ - 1` and `outDegree D v = Δ` has `N^-(v)` inducing a `(Δ - 1)`-biclique.
9. `exists_discharged_pivot` (Claims 12.2, 12.3, and 12.5 of `arXiv:2507.10266`): in any
   non-Eulerian counterexample satisfying Claim 12.4, handshake and Section 5 discharging produce
   a vertex `v₀` with `inDegree D v₀ = Δ - 1`, `outDegree D v₀ = Δ`, at least one simple
   in-neighbor, and `inDegree D u ≤ 2 * Δ - 4` for every simple in-neighbor `u` of `v₀`.
10. `clause2_of_clause1_and_H2`: reduces Clause 2 (even without `∃ v, outDegree D v = Δ`) to
    Clause 1 (`H1`) and `H2`, solving the Eulerian case `∀ v, inDegree D v = outDegree D v` via
    `H1` and the non-Eulerian case via `H2`.
-/

namespace OMA.R_arxiv_2507_10266_R1

open OMA.S_arxiv_2507_10266

def H1 : Prop :=
  ∀ (n Δ : ℕ) (D : Digraph n),
    (∀ v, ¬ D v v) →
    9 ≤ Δ →
    Δ + 1 ≤ n →
    (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
    ¬ ContainsObstruction D Δ →
    (∀ u w, Relation.ReflTransGen D u w) →
    (∀ v, Δ - 1 ≤ inDegree D v ∧ inDegree D v ≤ Δ + 1 ∧
      Δ - 1 ≤ outDegree D v ∧ outDegree D v ≤ Δ + 1 ∧
      inDegree D v * outDegree D v ≤ Δ ^ 2) →
    (∀ u w, D u w →
      DiColorable (fun x y => D x y ∧ ¬ (x = u ∧ y = w)) (Δ - 1)) →
    (∀ u w, D u w → ¬ D w u →
      (∃ x, D w x ∧ ¬ D x w) ∧ (∃ y, D y u ∧ ¬ D u y)) →
    DiColorable D (Δ - 1)

def H2 : Prop :=
  ∀ (n Δ : ℕ) (D : Digraph n),
    (∀ v, ¬ D v v) →
    9 ≤ Δ →
    Δ + 1 ≤ n →
    (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
    (∀ (e : Fin (Δ - 2) ↪ Fin n) (t : Fin 3 ↪ Fin n),
      IsBiclique D e → ¬ ∀ i j, e i ≠ t j ∧ D (e i) (t j) ∧ D (t j) (e i)) →
    (∀ u w, Relation.ReflTransGen D u w) →
    (∀ v, Δ - 1 ≤ outDegree D v ∧ outDegree D v ≤ Δ ∧ Δ - 1 ≤ inDegree D v) →
    (∀ v, inDegree D v = Δ - 1 → outDegree D v = Δ →
      ∀ x y, D x v → D y v → x ≠ y → D x y) →
    (∃ v₀, inDegree D v₀ = Δ - 1 ∧ outDegree D v₀ = Δ ∧
      (∃ u₀, D u₀ v₀ ∧ ¬ D v₀ u₀) ∧
      (∀ u, D u v₀ → ¬ D v₀ u → inDegree D u ≤ 2 * Δ - 4)) →
    DiColorable D (Δ - 1)

/-! ### Cycle indexing, digons, and degree cardinality helpers -/

lemma next_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : next i ≠ i := by
  intro h
  have hv : (i.val + 1) % m = i.val := congrArg Fin.val h
  have hi := i.isLt
  by_cases hlt : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have heq : i.val + 1 = m := by omega
    rw [heq, Nat.mod_self] at hv
    omega

lemma exists_next_eq {m : ℕ} (i : Fin m) : ∃ p : Fin m, next p = i := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  by_cases h0 : i.val = 0
  · refine ⟨⟨m - 1, by omega⟩, ?_⟩
    apply Fin.ext
    simp only [next]
    have h1 : m - 1 + 1 = m := by omega
    rw [h1, Nat.mod_self, h0]
  · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
    apply Fin.ext
    simp only [next]
    have h1 : i.val - 1 + 1 = i.val := by omega
    rw [h1, Nat.mod_eq_of_lt i.isLt]

lemma exists_arc_across_of_isCycle {n m : ℕ} (e : Fin m ↪ Fin n)
    (P : Fin n → Prop) {i₀ j₀ : Fin m} (hP : P (e i₀)) (hnP : ¬ P (e j₀)) :
    ∃ r : Fin m, P (e r) ∧ ¬ P (e (next r)) := by
  by_contra hall
  push Not at hall
  have hm : 0 < m := Nat.zero_lt_of_lt i₀.isLt
  let iter : ℕ → Fin m := fun k => ⟨(i₀.val + k) % m, Nat.mod_lt _ hm⟩
  have hiter : ∀ k : ℕ, P (e (iter k)) := by
    intro k
    induction k with
    | zero =>
      have h0 : iter 0 = i₀ := by
        apply Fin.ext
        simp only [iter, Nat.add_zero, Nat.mod_eq_of_lt i₀.isLt]
      simpa [h0] using hP
    | succ k ih =>
      have hnext : next (iter k) = iter (k + 1) := by
        apply Fin.ext
        simp only [next, iter]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [← hnext]
      exact hall (iter k) ih
  have hj : iter (j₀.val + m - i₀.val) = j₀ := by
    apply Fin.ext
    simp only [iter]
    have hsum : i₀.val + (j₀.val + m - i₀.val) = j₀.val + m := by
      have := i₀.isLt
      omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.isLt]
  exact hnP (hj ▸ hiter (j₀.val + m - i₀.val))

lemma not_digon_same_color {n k : ℕ} {D : Digraph n} {f : Fin n → Fin k}
    (hf : ∀ m : ℕ, 2 ≤ m → ∀ e : Fin m ↪ Fin n, IsCycle D e → ∃ i j, f (e i) ≠ f (e j))
    {u w : Fin n} (hne : u ≠ w) (h1 : D u w) (h2 : D w u) (hcol : f u = f w) : False := by
  let e₂ : Fin 2 ↪ Fin n :=
    ⟨fun i => if i.val = 0 then u else w, by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all⟩
  have hcyc : IsCycle D e₂ := by
    intro i
    fin_cases i
    · change D u w; exact h1
    · change D w u; exact h2
  obtain ⟨i, j, hij⟩ := hf 2 (by omega) e₂ hcyc
  fin_cases i <;> fin_cases j <;> simp_all [e₂]

lemma outDegree_eq_card_filter {n : ℕ} (D : Digraph n) (v : Fin n) :
    outDegree D v =
      (@Finset.filter (Fin n) (fun w => D v w) (Classical.decPred _) Finset.univ).card := by
  classical
  unfold outDegree
  rw [← Set.ncard_coe_finset (Finset.univ.filter (fun w => D v w))]
  congr 1
  ext w
  simp

lemma inDegree_eq_card_filter {n : ℕ} (D : Digraph n) (v : Fin n) :
    inDegree D v =
      (@Finset.filter (Fin n) (fun w => D w v) (Classical.decPred _) Finset.univ).card := by
  classical
  unfold inDegree
  rw [← Set.ncard_coe_finset (Finset.univ.filter (fun w => D w v))]
  congr 1
  ext w
  simp

lemma sum_inDegree_eq_sum_outDegree {n : ℕ} (D : Digraph n) :
    (∑ v : Fin n, inDegree D v) = ∑ v : Fin n, outDegree D v := by
  classical
  have hout : ∀ v : Fin n, outDegree D v = ∑ w : Fin n, if D v w then 1 else 0 := by
    intro v
    rw [outDegree_eq_card_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hin : ∀ v : Fin n, inDegree D v = ∑ w : Fin n, if D w v then 1 else 0 := by
    intro v
    rw [inDegree_eq_card_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [hin, hout]
  exact Finset.sum_comm

lemma not_digon_with_biclique {n Δ : ℕ} (D : Digraph n) (hΔ : 2 ≤ Δ)
    (hno_bic : ∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e)
    (e : Fin (Δ - 2) ↪ Fin n) (he : IsBiclique D e)
    {x y : Fin n} (hxy : x ≠ y) (h1 : D x y) (h2 : D y x)
    (hex : ∀ i, e i ≠ x ∧ D (e i) x ∧ D x (e i))
    (hey : ∀ i, e i ≠ y ∧ D (e i) y ∧ D y (e i)) : False := by
  let e' : Fin Δ ↪ Fin n :=
    ⟨fun a =>
      if ha : a.val < Δ - 2 then e ⟨a.val, ha⟩
      else if a.val = Δ - 2 then x
      else y, by
      intro a b hab
      by_cases ha1 : a.val < Δ - 2 <;> by_cases hb1 : b.val < Δ - 2
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        have hidx : (⟨a.val, ha1⟩ : Fin (Δ - 2)) = ⟨b.val, hb1⟩ := e.injective hab
        exact Fin.ext (Fin.mk.inj hidx)
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        split_ifs at hab with hb2
        · exact False.elim ((hex ⟨a.val, ha1⟩).1 hab)
        · exact False.elim ((hey ⟨a.val, ha1⟩).1 hab)
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        split_ifs at hab with ha2
        · exact False.elim ((hex ⟨b.val, hb1⟩).1 hab.symm)
        · exact False.elim ((hey ⟨b.val, hb1⟩).1 hab.symm)
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        by_cases ha2 : a.val = Δ - 2 <;> by_cases hb2 : b.val = Δ - 2
        · exact Fin.ext (by omega)
        · simp only [ha2, hb2, ↓reduceIte] at hab; exact False.elim (hxy hab)
        · simp only [ha2, hb2, ↓reduceIte] at hab; exact False.elim (hxy hab.symm)
        · exact Fin.ext (by omega)⟩
  have he' : ∀ r : Fin Δ,
      e' r = if hr : r.val < Δ - 2 then e ⟨r.val, hr⟩ else if r.val = Δ - 2 then x else y :=
    fun _ => rfl
  apply hno_bic e'
  intro a b hab
  have hab_val : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rw [he' a, he' b]
  by_cases ha1 : a.val < Δ - 2 <;> by_cases hb1 : b.val < Δ - 2
  · simp only [ha1, hb1, ↓reduceDIte]
    exact he ⟨a.val, ha1⟩ ⟨b.val, hb1⟩ (fun h => hab_val (Fin.mk.inj h))
  · simp only [ha1, hb1, ↓reduceDIte]
    split_ifs with hb2
    · exact (hex ⟨a.val, ha1⟩).2.1
    · exact (hey ⟨a.val, ha1⟩).2.1
  · simp only [ha1, hb1, ↓reduceDIte]
    split_ifs with ha2
    · exact (hex ⟨b.val, hb1⟩).2.2
    · exact (hey ⟨b.val, hb1⟩).2.2
  · simp only [ha1, hb1, ↓reduceDIte]
    by_cases ha2 : a.val = Δ - 2 <;> by_cases hb2 : b.val = Δ - 2
    · omega
    · simp only [ha2, hb2, ↓reduceIte]; exact h1
    · simp only [ha2, hb2, ↓reduceIte]; exact h2
    · omega

/-! ### Exact equivalence of `ContainsObstruction` with induced `C_3 ⊞ K_{Δ - 2}` -/

/-- Under `K_Δ`-biclique-freeness, `ContainsObstruction D Δ` is equivalent to containing an
induced directed `3`-cycle joined by digons to a `(Δ - 2)`-biclique (all three cycle arcs are
simple arcs). -/
theorem containsObstruction_iff_induced {n Δ : ℕ} (D : Digraph n) (hΔ : 2 ≤ Δ)
    (hno_bic : ∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) :
    ContainsObstruction D Δ ↔
      ∃ (e : Fin (Δ - 2) ↪ Fin n) (c : Fin 3 ↪ Fin n),
        IsBiclique D e ∧ IsCycle D c ∧ (∀ j, ¬ D (c (next j)) (c j)) ∧
          ∀ i j, e i ≠ c j ∧ D (e i) (c j) ∧ D (c j) (e i) := by
  constructor
  · rintro ⟨e, c, he, hc, hec⟩
    refine ⟨e, c, he, hc, ?_, hec⟩
    intro j hrev
    have hcj_ne : c j ≠ c (next j) := c.injective.ne (next_ne_self (by omega) j).symm
    exact not_digon_with_biclique D hΔ hno_bic e he hcj_ne (hc j) hrev
      (fun i => hec i j) (fun i => hec i (next j))
  · rintro ⟨e, c, he, hc, _, hec⟩
    exact ⟨e, c, he, hc, hec⟩

/-! ### Induced and arc-subdigraph inheritance -/

lemma induced_properties {n m Δ : ℕ} (D : Digraph n) (emb : Fin m ↪ Fin n)
    (hloop : ∀ v, ¬ D v v)
    (hno_bic : ∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e)
    (hno_obs : ¬ ContainsObstruction D Δ) :
    let D' : Digraph m := fun i j => D (emb i) (emb j)
    (∀ i, ¬ D' i i) ∧
    (∀ i, outDegree D' i ≤ outDegree D (emb i)) ∧
    (∀ i, inDegree D' i ≤ inDegree D (emb i)) ∧
    (∀ e : Fin Δ ↪ Fin m, ¬ IsBiclique D' e) ∧
    ¬ ContainsObstruction D' Δ := by
  classical
  dsimp only
  refine ⟨fun i => hloop (emb i), ?_, ?_, ?_, ?_⟩
  · intro i
    rw [outDegree_eq_card_filter, outDegree_eq_card_filter]
    have hsub : (Finset.univ.filter (fun j => D (emb i) (emb j))).map emb ⊆
        Finset.univ.filter (fun w => D (emb i) w) := by
      intro w hw
      rcases Finset.mem_map.mp hw with ⟨j, hj, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    simpa using Finset.card_le_card hsub
  · intro i
    rw [inDegree_eq_card_filter, inDegree_eq_card_filter]
    have hsub : (Finset.univ.filter (fun j => D (emb j) (emb i))).map emb ⊆
        Finset.univ.filter (fun w => D w (emb i)) := by
      intro w hw
      rcases Finset.mem_map.mp hw with ⟨j, hj, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    simpa using Finset.card_le_card hsub
  · intro e he
    exact hno_bic (e.trans emb) (fun a b hab => he a b hab)
  · rintro ⟨e, c, he, hc, hec⟩
    apply hno_obs
    refine ⟨e.trans emb, c.trans emb, fun a b hab => he a b hab, fun j => hc j, ?_⟩
    intro i j
    exact ⟨emb.injective.ne (hec i j).1, (hec i j).2.1, (hec i j).2.2⟩

lemma subdigraph_properties {n Δ : ℕ} {D D' : Digraph n}
    (hle : ∀ x y, D' x y → D x y)
    (hloop : ∀ v, ¬ D v v)
    (hno_bic : ∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e)
    (hno_obs : ¬ ContainsObstruction D Δ) :
    (∀ v, ¬ D' v v) ∧
    (∀ v, outDegree D' v ≤ outDegree D v) ∧
    (∀ v, inDegree D' v ≤ inDegree D v) ∧
    (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D' e) ∧
    ¬ ContainsObstruction D' Δ := by
  classical
  refine ⟨fun v hv => hloop v (hle v v hv), ?_, ?_, ?_, ?_⟩
  · intro v
    rw [outDegree_eq_card_filter, outDegree_eq_card_filter]
    exact Finset.card_le_card (fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hle v w hw)
  · intro v
    rw [inDegree_eq_card_filter, inDegree_eq_card_filter]
    exact Finset.card_le_card (fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hle w v hw)
  · intro e he
    exact hno_bic e (fun i j hij => hle _ _ (he i j hij))
  · rintro ⟨e, c, he, hc, hec⟩
    apply hno_obs
    refine ⟨e, c, fun i j hij => hle _ _ (he i j hij), fun j => hle _ _ (hc j), ?_⟩
    intro i j
    exact ⟨(hec i j).1, hle _ _ (hec i j).2.1, hle _ _ (hec i j).2.2⟩

/-! ### Low-order base case (`n ≤ Δ`) and low-degree vertex deletion -/

/-- Every loopless `K_Δ`-biclique-free digraph on `n ≤ Δ` vertices (`2 ≤ Δ`) is
`(Δ - 1)`-dicolorable. -/
theorem dicolorable_of_card_le {n Δ : ℕ} (D : Digraph n) (_hloop : ∀ v, ¬ D v v)
    (hΔ : 2 ≤ Δ) (hn : n ≤ Δ) (hno_bic : ∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) :
    DiColorable D (Δ - 1) := by
  by_cases hlt : n ≤ Δ - 1
  · refine ⟨fun v => ⟨v.val, by omega⟩, ?_⟩
    intro m hm e _
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    refine ⟨i0, i1, ?_⟩
    intro hcol
    dsimp only at hcol
    have hv : (e i0).val = (e i1).val := Fin.mk.inj hcol
    have heq : i0 = i1 := e.injective (Fin.ext hv)
    have h01 : i0.val = i1.val := congrArg Fin.val heq
    dsimp only [i0, i1] at h01
    omega
  · have hn_eq : n = Δ := by omega
    subst hn_eq
    have hnot_all : ¬ ∀ i j : Fin n, i ≠ j → D i j := by
      intro hall
      exact hno_bic (Function.Embedding.refl (Fin n)) hall
    push Not at hnot_all
    obtain ⟨u, w, huw_ne, hnot_uw⟩ := hnot_all
    classical
    let rem : Finset (Fin n) := (Finset.univ.erase u).erase w
    have hrem_card : rem.card = n - 2 := by
      have hw_mem : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huw_ne.symm, Finset.mem_univ w⟩
      rw [Finset.card_erase_of_mem hw_mem, Finset.card_erase_of_mem (Finset.mem_univ u)]
      simp
      omega
    let eqv : rem ≃ Fin (n - 2) := rem.equivFin.trans (finCongr hrem_card)
    let f : Fin n → Fin (n - 1) := fun x =>
      if hx : x ∈ rem then ⟨(eqv ⟨x, hx⟩).val + 1, by have := (eqv ⟨x, hx⟩).isLt; omega⟩
      else ⟨0, by omega⟩
    refine ⟨f, ?_⟩
    intro m hm e hcyc
    by_contra hmono
    push Not at hmono
    have hne01 : e ⟨0, by omega⟩ ≠ e ⟨1, by omega⟩ := by
      intro h
      have h1 : (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ := e.injective h
      have h2 : (0 : ℕ) = 1 := congrArg Fin.val h1
      omega
    have hnot_rem : ∀ i : Fin m, e i ∉ rem := by
      intro i hi
      let j : Fin m := next i
      have hij_ne : e i ≠ e j := e.injective.ne (next_ne_self hm i).symm
      have hfij : f (e i) = f (e j) := hmono i j
      by_cases hj : e j ∈ rem
      · simp only [f, hi, hj, ↓reduceDIte, Fin.mk.injEq] at hfij
        have hsub : (⟨e i, hi⟩ : rem) = ⟨e j, hj⟩ := eqv.injective (Fin.ext (by omega))
        exact hij_ne (congrArg Subtype.val hsub)
      · simp only [f, hi, hj, ↓reduceDIte, Fin.mk.injEq] at hfij
        omega
    have hmem_uw : ∀ i : Fin m, e i = u ∨ e i = w := by
      intro i
      have hni := hnot_rem i
      simp only [rem, Finset.mem_erase, Finset.mem_univ, and_true, not_and, Decidable.not_not] at hni
      by_cases h1 : e i = w
      · exact Or.inr h1
      · exact Or.inl (hni h1)
    have hm_le2 : m ≤ 2 := by
      by_contra hgt
      let j0 : Fin m := ⟨0, by omega⟩
      let j1 : Fin m := ⟨1, by omega⟩
      let j2 : Fin m := ⟨2, by omega⟩
      have h01 : e j0 ≠ e j1 :=
        e.injective.ne (fun h => by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega)
      have h02 : e j0 ≠ e j2 :=
        e.injective.ne (fun h => by have := congrArg Fin.val h; dsimp [j0, j2] at this; omega)
      have h12 : e j1 ≠ e j2 :=
        e.injective.ne (fun h => by have := congrArg Fin.val h; dsimp [j1, j2] at this; omega)
      rcases hmem_uw j0 with h0 | h0 <;>
        rcases hmem_uw j1 with h1 | h1 <;>
        rcases hmem_uw j2 with h2 | h2
      · exact h01 (h0.trans h1.symm)
      · exact h01 (h0.trans h1.symm)
      · exact h02 (h0.trans h2.symm)
      · exact h12 (h1.trans h2.symm)
      · exact h12 (h1.trans h2.symm)
      · exact h02 (h0.trans h2.symm)
      · exact h01 (h0.trans h1.symm)
      · exact h01 (h0.trans h1.symm)
    have hm2 : m = 2 := by omega
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hnext0 : next i0 = i1 := by
      apply Fin.ext; simp [next, i0, i1, hm2]
    have hnext1 : next i1 = i0 := by
      apply Fin.ext; simp [next, i0, i1, hm2]
    have h01_arc : D (e i0) (e i1) := by simpa [hnext0] using hcyc i0
    have h10_arc : D (e i1) (e i0) := by simpa [hnext1] using hcyc i1
    rcases hmem_uw i0 with h0 | h0 <;> rcases hmem_uw i1 with h1 | h1
    · exact hne01 (h0.trans h1.symm)
    · rw [h0, h1] at h01_arc; exact hnot_uw h01_arc
    · rw [h0, h1] at h10_arc; exact hnot_uw h10_arc
    · exact hne01 (h0.trans h1.symm)

/-- Deleting a vertex `v` of `outDegree D v < k` (`1 ≤ k`) extends any `k`-dicoloring of `D - v`
to `D`. -/
theorem dicolorable_of_delete_outDegree_lt {n k : ℕ} (D : OMA.S_arxiv_2507_10266.Digraph (n + 1))
    (hloop : ∀ x, ¬ D x x) (_hk : 1 ≤ k) (v : Fin (n + 1)) (hdeg : outDegree D v < k)
    (hsub : DiColorable (fun i j : Fin n => D (v.succAbove i) (v.succAbove j)) k) :
    DiColorable D k := by
  classical
  obtain ⟨f₀, hf₀⟩ := hsub
  have hex_pull : ∀ x : Fin (n + 1), x ≠ v → ∃ i : Fin n, v.succAbove i = x :=
    fun _ hx => Fin.exists_succAbove_eq hx
  let pull : ∀ x : Fin (n + 1), x ≠ v → Fin n := fun x hx => Classical.choose (hex_pull x hx)
  have hpull : ∀ (x : Fin (n + 1)) (hx : x ≠ v), v.succAbove (pull x hx) = x :=
    fun x hx => Classical.choose_spec (hex_pull x hx)
  let outN : Finset (Fin (n + 1)) :=
    @Finset.filter (Fin (n + 1)) (fun w => D v w) (Classical.decPred _) Finset.univ
  have houtN_card : outN.card < k := by
    rw [← outDegree_eq_card_filter D v]
    exact hdeg
  let usedColors : Finset (Fin k) :=
    outN.attach.image (fun w =>
      f₀ (pull w.1 (by
        intro hw
        have h := (Finset.mem_filter.mp w.2).2
        rw [hw] at h
        exact hloop v h)))
  have hused_lt : usedColors.card < (Finset.univ : Finset (Fin k)).card := by
    calc usedColors.card
        ≤ outN.attach.card := Finset.card_image_le
      _ = outN.card := Finset.card_attach
      _ < k := houtN_card
      _ = (Finset.univ : Finset (Fin k)).card := by simp
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
  let f : Fin (n + 1) → Fin k := fun x =>
    if hx : x = v then c₀ else f₀ (pull x hx)
  refine ⟨f, ?_⟩
  intro m hm e hcyc
  by_cases hv_in : ∃ i : Fin m, e i = v
  · obtain ⟨i, hi⟩ := hv_in
    let j := next i
    have hij_ne : e j ≠ v := by
      rw [← hi]
      exact e.injective.ne (next_ne_self hm i)
    have hvw : D v (e j) := by rw [← hi]; exact hcyc i
    have hj_mem : e j ∈ outN := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩
    refine ⟨i, j, ?_⟩
    have hfi : f (e i) = c₀ := by simp [f, hi]
    have hfj : f (e j) = f₀ (pull (e j) hij_ne) := by simp only [f, hij_ne, ↓reduceDIte]
    rw [hfi, hfj]
    intro heq
    apply hc₀
    rw [heq]
    exact Finset.mem_image.mpr ⟨⟨e j, hj_mem⟩, Finset.mem_attach _ _, rfl⟩
  · push Not at hv_in
    let e' : Fin m ↪ Fin n :=
      ⟨fun i => pull (e i) (hv_in i), by
        intro a b hab
        have h1 := congrArg v.succAbove hab
        dsimp only at h1
        rw [hpull (e a) (hv_in a), hpull (e b) (hv_in b)] at h1
        exact e.injective h1⟩
    have he' : ∀ r, e' r = pull (e r) (hv_in r) := fun _ => rfl
    have hcyc' : IsCycle (fun i j : Fin n => D (v.succAbove i) (v.succAbove j)) e' := by
      intro i
      rw [he' i, he' (next i), hpull (e i) (hv_in i), hpull (e (next i)) (hv_in (next i))]
      exact hcyc i
    obtain ⟨i, j, hij⟩ := hf₀ m hm e' hcyc'
    refine ⟨i, j, ?_⟩
    simp only [f, hv_in i, hv_in j, ↓reduceDIte]
    rw [← he' i, ← he' j]
    exact hij

/-- Reversing all arcs preserves `k`-dicolorability (duality between `inDegree` and `outDegree`). -/
theorem dicolorable_reverse_iff {n k : ℕ} (D : Digraph n) :
    DiColorable (fun u w => D w u) k ↔ DiColorable D k := by
  have hhalf : ∀ G : Digraph n, DiColorable G k → DiColorable (fun u w => G w u) k := by
    intro G ⟨f, hf⟩
    refine ⟨f, ?_⟩
    intro m hm e hcyc
    let revIdx : Fin m ↪ Fin m :=
      ⟨fun i => ⟨m - 1 - i.val, by omega⟩, by
        intro a b hab
        have hv : m - 1 - a.val = m - 1 - b.val := congrArg Fin.val hab
        have ha := a.isLt
        have hb := b.isLt
        exact Fin.ext (by omega)⟩
    let e' : Fin m ↪ Fin n := revIdx.trans e
    have hcyc' : IsCycle G e' := by
      intro i
      dsimp [e', revIdx, next]
      let j : Fin m := ⟨m - 1 - (i.val + 1) % m, by
        have hm0 : 0 < m := by omega
        have := Nat.mod_lt (i.val + 1) hm0
        omega⟩
      have hnext_j : next j = ⟨m - 1 - i.val, by omega⟩ := by
        apply Fin.ext
        simp only [next, j]
        have hi := i.isLt
        by_cases hlt : i.val + 1 < m
        · rw [Nat.mod_eq_of_lt hlt]
          have h1 : m - 1 - (i.val + 1) + 1 = m - 1 - i.val := by omega
          rw [h1, Nat.mod_eq_of_lt (by omega)]
        · have heq : i.val + 1 = m := by omega
          rw [heq, Nat.mod_self]
          have h1 : m - 1 - 0 + 1 = m := by omega
          rw [h1, Nat.mod_self]
          omega
      have hj_cyc : G (e (next j)) (e j) := hcyc j
      rw [hnext_j] at hj_cyc
      exact hj_cyc
    obtain ⟨i, j, hij⟩ := hf m hm e' hcyc'
    exact ⟨revIdx i, revIdx j, hij⟩
  exact ⟨fun h => hhalf _ h, hhalf D⟩

/-- Deleting a vertex `v` of `inDegree D v < k` (`1 ≤ k`) extends any `k`-dicoloring of `D - v`
to `D`. -/
theorem dicolorable_of_delete_inDegree_lt {n k : ℕ} (D : OMA.S_arxiv_2507_10266.Digraph (n + 1))
    (hloop : ∀ x, ¬ D x x) (hk : 1 ≤ k) (v : Fin (n + 1)) (hdeg : inDegree D v < k)
    (hsub : DiColorable (fun i j : Fin n => D (v.succAbove i) (v.succAbove j)) k) :
    DiColorable D k := by
  rw [← dicolorable_reverse_iff]
  apply dicolorable_of_delete_outDegree_lt (fun u w => D w u) hloop hk v
  · exact hdeg
  · rwa [dicolorable_reverse_iff]

/-! ### Strongly connected component (one-way cut) decomposition -/

/-- If `S : Finset (Fin n)` has no arcs leaving `S` (`∀ u ∈ S, ∀ w ∉ S, ¬ D u w`), and both
induced subdigraphs `D[S]` and `D[Sᶜ]` are `k`-dicolorable, then `D` is `k`-dicolorable. -/
theorem dicolorable_of_no_arc_across_cut {n k : ℕ} (D : Digraph n) (S : Finset (Fin n))
    (hno_out : ∀ u ∈ S, ∀ w ∉ S, ¬ D u w)
    (hS : DiColorable (fun i j : Fin S.card => D (S.equivFin.symm i).1 (S.equivFin.symm j).1) k)
    (hSc : DiColorable
      (fun i j : Fin Sᶜ.card => D (Sᶜ.equivFin.symm i).1 (Sᶜ.equivFin.symm j).1) k) :
    DiColorable D k := by
  classical
  obtain ⟨f₁, hf₁⟩ := hS
  obtain ⟨f₂, hf₂⟩ := hSc
  let f : Fin n → Fin k := fun x =>
    if hx : x ∈ S then f₁ (S.equivFin ⟨x, hx⟩)
    else f₂ (Sᶜ.equivFin ⟨x, Finset.mem_compl.mpr hx⟩)
  refine ⟨f, ?_⟩
  intro m hm e hcyc
  by_cases hallS : ∀ i : Fin m, e i ∈ S
  · let e₁ : Fin m ↪ Fin S.card :=
      ⟨fun i => S.equivFin ⟨e i, hallS i⟩, by
        intro a b hab
        have h1 := S.equivFin.injective hab
        exact e.injective (congrArg Subtype.val h1)⟩
    have he₁ : ∀ r, e₁ r = S.equivFin ⟨e r, hallS r⟩ := fun _ => rfl
    have hcyc₁ :
        IsCycle (fun i j : Fin S.card => D (S.equivFin.symm i).1 (S.equivFin.symm j).1) e₁ := by
      intro i
      rw [he₁, he₁, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hcyc i
    obtain ⟨i, j, hij⟩ := hf₁ m hm e₁ hcyc₁
    refine ⟨i, j, ?_⟩
    simp only [f, hallS i, hallS j, ↓reduceDIte]
    rw [← he₁ i, ← he₁ j]
    exact hij
  · push Not at hallS
    obtain ⟨j₀, hj₀⟩ := hallS
    by_cases hexS : ∃ i₀ : Fin m, e i₀ ∈ S
    · obtain ⟨i₀, hi₀⟩ := hexS
      obtain ⟨r, hr1, hr2⟩ := exists_arc_across_of_isCycle e (fun x => x ∈ S) hi₀ hj₀
      exact False.elim (hno_out (e r) hr1 (e (next r)) hr2 (hcyc r))
    · push Not at hexS
      let e₂ : Fin m ↪ Fin Sᶜ.card :=
        ⟨fun i => Sᶜ.equivFin ⟨e i, Finset.mem_compl.mpr (hexS i)⟩, by
          intro a b hab
          have h1 := Sᶜ.equivFin.injective hab
          exact e.injective (congrArg Subtype.val h1)⟩
      have he₂ : ∀ r, e₂ r = Sᶜ.equivFin ⟨e r, Finset.mem_compl.mpr (hexS r)⟩ := fun _ => rfl
      have hcyc₂ :
          IsCycle (fun i j : Fin Sᶜ.card => D (Sᶜ.equivFin.symm i).1 (Sᶜ.equivFin.symm j).1) e₂ := by
        intro i
        rw [he₂, he₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact hcyc i
      obtain ⟨i, j, hij⟩ := hf₂ m hm e₂ hcyc₂
      refine ⟨i, j, ?_⟩
      simp only [f, hexS i, hexS j, ↓reduceDIte]
      rw [← he₂ i, ← he₂ j]
      exact hij

/-! ### Lemma 15 of `arXiv:2507.10266`: simple arcs in arc-critical digraphs -/

/-- Lemma 15 of `arXiv:2507.10266`: if `D` is loopless, not `k`-dicolorable, and removing any
arc `(u, w)` makes `D` `k`-dicolorable, then for every simple arc `u → w` (`D u w ∧ ¬ D w u`),
`w` has a simple out-neighbor and `u` has a simple in-neighbor. -/
theorem simple_arc_has_simple_neighbors {n k : ℕ} (D : Digraph n) (hloop : ∀ v, ¬ D v v)
    (hnot : ¬ DiColorable D k)
    (hcrit : ∀ u w, D u w → DiColorable (fun x y => D x y ∧ ¬ (x = u ∧ y = w)) k)
    {u w : Fin n} (huw : D u w) (hnwu : ¬ D w u) :
    (∃ x, D w x ∧ ¬ D x w) ∧ (∃ y, D y u ∧ ¬ D u y) := by
  obtain ⟨f, hf⟩ := hcrit u w huw
  have hu_ne_w : u ≠ w := fun h => hloop u (h ▸ huw)
  have hex_mono : ∃ (m : ℕ) (_ : 2 ≤ m) (e : Fin m ↪ Fin n),
      IsCycle D e ∧ (∀ i j, f (e i) = f (e j)) ∧ ∃ r : Fin m, e r = u ∧ e (next r) = w := by
    by_contra hnone
    apply hnot
    refine ⟨f, ?_⟩
    intro m hm e hcyc
    by_contra hmono
    push Not at hmono
    by_cases huse : ∃ r : Fin m, e r = u ∧ e (next r) = w
    · exact hnone ⟨m, hm, e, hcyc, hmono, huse⟩
    · push Not at huse
      have hcyc' : IsCycle (fun x y => D x y ∧ ¬ (x = u ∧ y = w)) e := by
        intro r
        exact ⟨hcyc r, fun h => huse r h.1 h.2⟩
      obtain ⟨i, j, hij⟩ := hf m hm e hcyc'
      exact hij (hmono i j)
  obtain ⟨m, hm, e, hcyc, hmono, r, hru, hrw⟩ := hex_mono
  constructor
  · by_contra hall_dig
    push Not at hall_dig
    let x := e (next (next r))
    have hwx : D w x := by rw [← hrw]; exact hcyc (next r)
    have hxw : D x w := hall_dig x hwx
    have hx_ne_u : x ≠ u := fun h => hnwu (h ▸ hwx)
    have hw_ne_x : w ≠ x := fun h => hloop w (h ▸ hwx)
    exact not_digon_same_color hf hw_ne_x
      ⟨hwx, fun h => hu_ne_w h.1.symm⟩
      ⟨hxw, fun h => hx_ne_u h.1⟩
      (by rw [← hrw]; exact hmono (next r) (next (next r)))
  · by_contra hall_dig
    push Not at hall_dig
    obtain ⟨p, hp⟩ := exists_next_eq r
    let y := e p
    have hyu : D y u := by
      have := hcyc p
      rwa [hp, hru] at this
    have huy : D u y := hall_dig y hyu
    have hy_ne_w : y ≠ w := fun h => hnwu (h ▸ hyu)
    have hy_ne_u : y ≠ u := fun h => hloop y (h ▸ hyu)
    exact not_digon_same_color hf hy_ne_u
      ⟨hyu, fun h => hy_ne_u h.1⟩
      ⟨huy, fun h => hy_ne_w h.2⟩
      (by rw [← hru]; exact hmono p r)

/-! ### Complete reduction of Clause 1 (Conjecture 7) to `H1` -/

theorem clause1_of_H1 (h1 : H1) :
    ∀ (n Δ : ℕ) (D : Digraph n), (∀ v, ¬ D v v) → 9 ≤ Δ →
      (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
      ¬ ContainsObstruction D Δ →
      (∀ v, inDegree D v * outDegree D v ≤ Δ ^ 2) →
      DiColorable D (Δ - 1) := by
  intro n Δ
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro D₀ hloop₀ hΔ hno_bic₀ hno_obs₀ hdeg₀
    classical
    suffices h_arc : ∀ (m : ℕ) (D : Digraph n),
        (@Finset.filter (Fin n × Fin n) (fun p => D p.1 p.2) (Classical.decPred _) Finset.univ).card = m →
        (∀ v, ¬ D v v) →
        (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
        ¬ ContainsObstruction D Δ →
        (∀ v, inDegree D v * outDegree D v ≤ Δ ^ 2) →
        DiColorable D (Δ - 1) from
      h_arc _ D₀ rfl hloop₀ hno_bic₀ hno_obs₀ hdeg₀
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih_m =>
      intro D hm hloop hno_bic hno_obs hdeg
      by_cases hn_le : n ≤ Δ
      · exact dicolorable_of_card_le D hloop (by omega) hn_le hno_bic
      have hn_ge : Δ + 1 ≤ n := by omega
      by_cases hex_low_out : ∃ v : Fin n, outDegree D v < Δ - 1
      · obtain ⟨v, hv⟩ := hex_low_out
        rcases n with _ | n'
        · exact Fin.elim0 v
        apply dicolorable_of_delete_outDegree_lt D hloop (by omega) v hv
        rcases induced_properties D v.succAboveEmb hloop hno_bic hno_obs with
          ⟨hlp, houtp, hinp, hbicp, hobsp⟩
        apply ih_n n' (by omega) _ hlp hΔ hbicp hobsp
        intro i
        exact Nat.le_trans (Nat.mul_le_mul (hinp i) (houtp i)) (hdeg (v.succAbove i))
      by_cases hex_low_in : ∃ v : Fin n, inDegree D v < Δ - 1
      · obtain ⟨v, hv⟩ := hex_low_in
        rcases n with _ | n'
        · exact Fin.elim0 v
        apply dicolorable_of_delete_inDegree_lt D hloop (by omega) v hv
        rcases induced_properties D v.succAboveEmb hloop hno_bic hno_obs with
          ⟨hlp, houtp, hinp, hbicp, hobsp⟩
        apply ih_n n' (by omega) _ hlp hΔ hbicp hobsp
        intro i
        exact Nat.le_trans (Nat.mul_le_mul (hinp i) (houtp i)) (hdeg (v.succAbove i))
      push Not at hex_low_out hex_low_in
      have hdeg_sand : ∀ v, Δ - 1 ≤ inDegree D v ∧ inDegree D v ≤ Δ + 1 ∧
          Δ - 1 ≤ outDegree D v ∧ outDegree D v ≤ Δ + 1 ∧
          inDegree D v * outDegree D v ≤ Δ ^ 2 := by
        intro v
        have hin_lo := hex_low_in v
        have hout_lo := hex_low_out v
        have hprod := hdeg v
        have hsq_lt : Δ ^ 2 < (Δ + 2) * (Δ - 1) := by
          obtain ⟨d, rfl⟩ : ∃ d, Δ = d + 9 := ⟨Δ - 9, by omega⟩
          have hsub : d + 9 - 1 = d + 8 := by omega
          rw [hsub]
          have hring : (d + 9 + 2) * (d + 8) = (d + 9) ^ 2 + d + 7 := by ring
          rw [hring]
          omega
        have hin_hi : inDegree D v ≤ Δ + 1 := by
          by_contra hgt
          have hge : Δ + 2 ≤ inDegree D v := by omega
          have hmul : (Δ + 2) * (Δ - 1) ≤ inDegree D v * outDegree D v :=
            Nat.mul_le_mul hge hout_lo
          omega
        have hout_hi : outDegree D v ≤ Δ + 1 := by
          by_contra hgt
          have hge : Δ + 2 ≤ outDegree D v := by omega
          have hmul : (Δ + 2) * (Δ - 1) ≤ inDegree D v * outDegree D v := by
            rw [Nat.mul_comm]
            exact Nat.mul_le_mul hin_lo hge
          omega
        exact ⟨hin_lo, hin_hi, hout_lo, hout_hi, hprod⟩
      by_cases hsc : ∀ u w : Fin n, Relation.ReflTransGen D u w
      · by_contra hnot_col
        have hcrit : ∀ u w, D u w →
            DiColorable (fun x y => D x y ∧ ¬ (x = u ∧ y = w)) (Δ - 1) := by
          intro u w huw
          let D' : Digraph n := fun x y => D x y ∧ ¬ (x = u ∧ y = w)
          rcases subdigraph_properties (D := D) (D' := D') (fun _ _ h => h.1) hloop hno_bic hno_obs with
            ⟨hlp, houtp, hinp, hbicp, hobsp⟩
          have hcard_lt :
              (@Finset.filter (Fin n × Fin n) (fun p => D' p.1 p.2) (Classical.decPred _)
                Finset.univ).card < m := by
            rw [Finset.filter_congr_decidable, ← hm, Finset.filter_congr_decidable]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun p hp => ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
            · intro heq
              have hmem : (u, w) ∈ Finset.univ.filter (fun p : Fin n × Fin n => D p.1 p.2) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
              rw [← heq] at hmem
              exact (Finset.mem_filter.mp hmem).2.2 ⟨rfl, rfl⟩
          exact ih_m _ hcard_lt D' rfl hlp hbicp hobsp (fun v =>
            Nat.le_trans (Nat.mul_le_mul (hinp v) (houtp v)) (hdeg v))
        have hsimp : ∀ u w, D u w → ¬ D w u →
            (∃ x, D w x ∧ ¬ D x w) ∧ (∃ y, D y u ∧ ¬ D u y) :=
          fun u w huw hnwu => simple_arc_has_simple_neighbors D hloop hnot_col hcrit huw hnwu
        exact hnot_col (h1 n Δ D hloop hΔ hn_ge hno_bic hno_obs hsc hdeg_sand hcrit hsimp)
      · push Not at hsc
        obtain ⟨u₀, w₀, hnot_reach⟩ := hsc
        let S : Finset (Fin n) := Finset.univ.filter (fun x => Relation.ReflTransGen D u₀ x)
        have hu₀ : u₀ ∈ S := by simp [S, Relation.ReflTransGen.refl]
        have hw₀ : w₀ ∉ S := by simp [S, hnot_reach]
        have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
        have hSc_pos : 0 < Sᶜ.card := Finset.card_pos.mpr ⟨w₀, Finset.mem_compl.mpr hw₀⟩
        have hsum_cards : S.card + Sᶜ.card = n := by
          simp
        have hno_out : ∀ u ∈ S, ∀ w ∉ S, ¬ D u w := by
          intro u hu w hw huw
          apply hw
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact Relation.ReflTransGen.tail hu huw
        apply dicolorable_of_no_arc_across_cut D S hno_out
        · let embS : Fin S.card ↪ Fin n :=
            (S.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
          rcases induced_properties D embS hloop hno_bic hno_obs with
            ⟨hlp, houtp, hinp, hbicp, hobsp⟩
          exact ih_n S.card (by omega) _ hlp hΔ hbicp hobsp (fun i =>
            Nat.le_trans (Nat.mul_le_mul (hinp i) (houtp i)) (hdeg (embS i)))
        · let embSc : Fin Sᶜ.card ↪ Fin n :=
            (Sᶜ.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
          rcases induced_properties D embSc hloop hno_bic hno_obs with
            ⟨hlp, houtp, hinp, hbicp, hobsp⟩
          exact ih_n Sᶜ.card (by omega) _ hlp hΔ hbicp hobsp (fun i =>
            Nat.le_trans (Nat.mul_le_mul (hinp i) (houtp i)) (hdeg (embSc i)))

/-! ### Generalized Claim 12.1 of `arXiv:2507.10266`: excluding `H_3 ⊞ K_{Δ - 2}` -/

/-- Generalizing Claim 12.1 of `arXiv:2507.10266`: in any vertex-minimal non-`(Δ - 1)`-dicolorable
loopless digraph `D` with `outDegree ≤ Δ` (`9 ≤ Δ`), `K_Δ`-biclique-free and obstruction-free,
no `(Δ - 2)`-biclique `e` can be joined by digons to three distinct external vertices `t`. -/
theorem no_biclique_join_three_of_minimal {n Δ : ℕ} (D : Digraph n)
    (_hloop : ∀ v, ¬ D v v) (hΔ : 9 ≤ Δ)
    (hno_bic : ∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e)
    (hno_obs : ¬ ContainsObstruction D Δ)
    (hout : ∀ v, outDegree D v ≤ Δ)
    (hnot_col : ¬ DiColorable D (Δ - 1))
    (hmin : ∀ m : ℕ, m < n → ∀ emb : Fin m ↪ Fin n,
      DiColorable (fun i j => D (emb i) (emb j)) (Δ - 1))
    (e : Fin (Δ - 2) ↪ Fin n) (t : Fin 3 ↪ Fin n) (he : IsBiclique D e) :
    ¬ ∀ i j, e i ≠ t j ∧ D (e i) (t j) ∧ D (t j) (e i) := by
  classical
  intro het
  let E : Finset (Fin n) := Finset.univ.image e
  let T : Finset (Fin n) := Finset.univ.image t
  let R : Finset (Fin n) := Finset.univ \ (E ∪ T)
  have ht0_not_R : t 0 ∉ R := by simp [R, T]
  have hR_lt : R.card < n := by
    calc R.card
        < (insert (t 0) R).card := Finset.card_lt_card (Finset.ssubset_insert ht0_not_R)
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  let embR : Fin R.card ↪ Fin n :=
    (R.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
  obtain ⟨fR, hfR⟩ := hmin R.card hR_lt embR
  have hT_acyc : ∀ (m : ℕ), 2 ≤ m → ∀ ec : Fin m ↪ Fin n,
      (∀ r, ec r ∈ T) → ¬ IsCycle D ec := by
    intro m hm ec hmem hcyc
    have hm_le : m ≤ 3 := by
      have hex_idx : ∀ r : Fin m, ∃ j : Fin 3, t j = ec r := fun r => by simpa [T] using hmem r
      let g : Fin m ↪ Fin 3 :=
        ⟨fun r => Classical.choose (hex_idx r), by
          intro a b hab
          have h1 : t (Classical.choose (hex_idx a)) = t (Classical.choose (hex_idx b)) :=
            congrArg t hab
          rw [Classical.choose_spec (hex_idx a), Classical.choose_spec (hex_idx b)] at h1
          exact ec.injective h1⟩
      simpa using Fintype.card_le_of_injective g g.injective
    rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl
    · obtain ⟨j0, hj0⟩ : ∃ j : Fin 3, t j = ec 0 := by simpa [T] using hmem 0
      obtain ⟨j1, hj1⟩ : ∃ j : Fin 3, t j = ec 1 := by simpa [T] using hmem 1
      have h01_ne : ec 0 ≠ ec 1 := ec.injective.ne (by decide)
      exact not_digon_with_biclique D (by omega) hno_bic e he h01_ne
        (hcyc 0) (hcyc 1)
        (fun i => by rw [← hj0]; exact het i j0)
        (fun i => by rw [← hj1]; exact het i j1)
    · apply hno_obs
      refine ⟨e, ec, he, hcyc, ?_⟩
      intro i r
      obtain ⟨j, hj⟩ : ∃ j : Fin 3, t j = ec r := by simpa [T] using hmem r
      rw [← hj]
      exact het i j
  have hRt_le : ∀ j : Fin 3, (R.filter (fun w => D (t j) w)).card ≤ 2 := by
    intro j
    have hdisj : Disjoint E (R.filter (fun w => D (t j) w)) := by
      rw [Finset.disjoint_left]
      intro w hwE hwR
      have hwR' := (Finset.mem_filter.mp hwR).1
      simp [R, hwE] at hwR'
    have hsub : E ∪ R.filter (fun w => D (t j) w) ⊆ Finset.univ.filter (fun w => D (t j) w) := by
      intro w hw
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with hwE | hwR
      · rcases Finset.mem_image.mp hwE with ⟨i, _, rfl⟩
        exact (het i j).2.2
      · exact hwR.2
    have hE_card : E.card = Δ - 2 := by
      simpa [E] using Finset.card_image_of_injective Finset.univ e.injective
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hE_card, ← outDegree_eq_card_filter] at hcard_le
    have := hout (t j)
    omega
  let B : Finset (Fin n) :=
    R.filter (fun w => D (t 0) w) ∪ R.filter (fun w => D (t 1) w) ∪ R.filter (fun w => D (t 2) w)
  have hB_card : B.card ≤ 6 := by
    calc B.card
        ≤ (R.filter (fun w => D (t 0) w) ∪ R.filter (fun w => D (t 1) w)).card +
            (R.filter (fun w => D (t 2) w)).card := Finset.card_union_le _ _
      _ ≤ (R.filter (fun w => D (t 0) w)).card + (R.filter (fun w => D (t 1) w)).card +
            (R.filter (fun w => D (t 2) w)).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 2 + 2 + 2 := Nat.add_le_add (Nat.add_le_add (hRt_le 0) (hRt_le 1)) (hRt_le 2)
  let usedB : Finset (Fin (Δ - 1)) :=
    B.attach.image (fun w => fR (R.equivFin ⟨w.1, by
      have hw := w.2
      simp only [B, Finset.mem_union, Finset.mem_filter] at hw
      rcases hw with (hw | hw) | hw <;> exact hw.1⟩))
  have husedB_lt : usedB.card < (Finset.univ : Finset (Fin (Δ - 1))).card := by
    calc usedB.card
        ≤ B.attach.card := Finset.card_image_le
      _ = B.card := Finset.card_attach
      _ ≤ 6 := hB_card
      _ < Δ - 1 := by omega
      _ = (Finset.univ : Finset (Fin (Δ - 1))).card := by simp
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card husedB_lt
  let S₀ : Finset (Fin n) := R ∪ T
  let f₀ : Fin n → Fin (Δ - 1) := fun x =>
    if hx : x ∈ R then fR (R.equivFin ⟨x, hx⟩) else c₀
  have hf₀_t : ∀ j : Fin 3, f₀ (t j) = c₀ := by
    intro j
    have hnotR : t j ∉ R := by
      have : t j ∈ T := Finset.mem_image_of_mem t (Finset.mem_univ j)
      simp [R, this]
    simp [f₀, hnotR]
  have hf₀_valid : ∀ (m : ℕ), 2 ≤ m → ∀ ec : Fin m ↪ Fin n,
      (∀ r, ec r ∈ S₀) → IsCycle D ec → ∃ a b, f₀ (ec a) ≠ f₀ (ec b) := by
    intro m hm ec hmem hcyc
    by_contra hmono
    push Not at hmono
    by_cases hallR : ∀ r : Fin m, ec r ∈ R
    · let ecR : Fin m ↪ Fin R.card :=
        ⟨fun r => R.equivFin ⟨ec r, hallR r⟩, by
          intro a b hab
          exact ec.injective (congrArg Subtype.val (R.equivFin.injective hab))⟩
      have hecR : ∀ r, ecR r = R.equivFin ⟨ec r, hallR r⟩ := fun _ => rfl
      have hemb_ec : ∀ r, embR (ecR r) = ec r := by
        intro r
        change (R.equivFin.symm (ecR r)).1 = ec r
        rw [hecR, Equiv.symm_apply_apply]
      have hcycR : IsCycle (fun i j => D (embR i) (embR j)) ecR := by
        intro r
        rw [hemb_ec, hemb_ec]
        exact hcyc r
      obtain ⟨a, b, hab⟩ := hfR m hm ecR hcycR
      have h1 := hmono a b
      simp only [f₀, hallR a, hallR b, ↓reduceDIte] at h1
      rw [← hecR a, ← hecR b] at h1
      exact hab h1
    · push Not at hallR
      obtain ⟨rT, hrT_notR⟩ := hallR
      by_cases hallNotR : ∀ r : Fin m, ec r ∉ R
      · have hallT : ∀ r : Fin m, ec r ∈ T := by
          intro r
          rcases Finset.mem_union.mp (hmem r) with h1 | h2
          · exact False.elim (hallNotR r h1)
          · exact h2
        exact hT_acyc m hm ec hallT hcyc
      · push Not at hallNotR
        obtain ⟨rR, hrR⟩ := hallNotR
        obtain ⟨r, hr_notR, hr_nextR⟩ :=
          exists_arc_across_of_isCycle ec (fun x => x ∉ R) hrT_notR (not_not.mpr hrR)
        have hr_next_inR : ec (next r) ∈ R := not_not.mp hr_nextR
        have hr_inT : ec r ∈ T := by
          rcases Finset.mem_union.mp (hmem r) with h1 | h2
          · exact False.elim (hr_notR h1)
          · exact h2
        rcases Finset.mem_image.mp hr_inT with ⟨j, _, hj_eq⟩
        have hmemB : ec (next r) ∈ B := by
          have harc : D (t j) (ec (next r)) := hj_eq ▸ hcyc r
          fin_cases j
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hr_next_inR, harc⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hr_next_inR, harc⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr_next_inR, harc⟩)
        have hcol_eq : f₀ (ec r) = f₀ (ec (next r)) := hmono r (next r)
        rw [← hj_eq, hf₀_t] at hcol_eq
        simp only [f₀, hr_next_inR, ↓reduceDIte] at hcol_eq
        exact hc₀ (hcol_eq ▸ Finset.mem_image.mpr ⟨⟨ec (next r), hmemB⟩, Finset.mem_attach _ _, rfl⟩)
  have hind : ∀ s : ℕ, s ≤ Δ - 2 →
      ∃ f : Fin n → Fin (Δ - 1), (∀ j : Fin 3, f (t j) = c₀) ∧
        ∀ (m : ℕ), 2 ≤ m → ∀ ec : Fin m ↪ Fin n,
          (∀ r, ec r ∈ S₀ ∪ (Finset.univ.filter (fun i : Fin (Δ - 2) => i.val < s)).image e) →
          IsCycle D ec → ∃ a b, f (ec a) ≠ f (ec b) := by
    intro s hs
    induction s with
    | zero =>
      refine ⟨f₀, hf₀_t, ?_⟩
      intro m hm ec hmem hcyc
      apply hf₀_valid m hm ec _ hcyc
      intro r
      have hr := hmem r
      simp at hr
      simpa [S₀] using hr
    | succ s ih =>
      obtain ⟨f, hft, hf_val⟩ := ih (by omega)
      let idx_s : Fin (Δ - 2) := ⟨s, hs⟩
      let x : Fin n := e idx_s
      let Prev : Finset (Fin n) :=
        S₀ ∪ (Finset.univ.filter (fun i : Fin (Δ - 2) => i.val < s)).image e
      let Nx : Finset (Fin n) := Prev.filter (fun w => D x w)
      have ht_in_Nx : ∀ j : Fin 3, t j ∈ Nx := by
        intro j
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ ?_), ?_⟩
        · exact Finset.mem_image_of_mem t (Finset.mem_univ j)
        · exact (het idx_s j).2.1
      have hNx_card : Nx.card ≤ Δ := by
        calc Nx.card
            ≤ (Finset.univ.filter (fun w => D x w)).card :=
              Finset.card_le_card (fun w hw => by
                simp only [Nx, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.2)
          _ = outDegree D x := (outDegree_eq_card_filter D x).symm
          _ ≤ Δ := hout x
      let Nx_red : Finset (Fin n) := (Nx.erase (t 1)).erase (t 2)
      have ht01_ne : t 0 ≠ t 1 := t.injective.ne (by decide)
      have ht02_ne : t 0 ≠ t 2 := t.injective.ne (by decide)
      have ht12_ne : t 1 ≠ t 2 := t.injective.ne (by decide)
      have ht0_red : t 0 ∈ Nx_red := by
        simp [Nx_red, ht02_ne, ht01_ne, ht_in_Nx 0]
      have hNx_red_card : Nx_red.card ≤ Δ - 2 := by
        have ht2_mem : t 2 ∈ Nx.erase (t 1) :=
          Finset.mem_erase.mpr ⟨ht12_ne.symm, ht_in_Nx 2⟩
        have h1 : Nx_red.card = (Nx.erase (t 1)).card - 1 := Finset.card_erase_of_mem ht2_mem
        have h2 : (Nx.erase (t 1)).card = Nx.card - 1 := Finset.card_erase_of_mem (ht_in_Nx 1)
        have ht0_pos : 3 ≤ Nx.card := by
          have hsub3 : ({t 0, t 1, t 2} : Finset (Fin n)) ⊆ Nx := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact ht_in_Nx 0
            · exact ht_in_Nx 1
            · exact ht_in_Nx 2
          calc 3 = ({t 0, t 1, t 2} : Finset (Fin n)).card := by
                rw [Finset.card_insert_of_notMem (by simp [ht01_ne, ht02_ne]),
                    Finset.card_insert_of_notMem (by simp [ht12_ne]), Finset.card_singleton]
            _ ≤ Nx.card := Finset.card_le_card hsub3
        omega
      have himg_sub : Nx.image f ⊆ Nx_red.image f := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨w, hw, rfl⟩
        by_cases hw1 : w = t 1
        · rw [hw1, hft 1, ← hft 0]
          exact Finset.mem_image_of_mem f ht0_red
        · by_cases hw2 : w = t 2
          · rw [hw2, hft 2, ← hft 0]
            exact Finset.mem_image_of_mem f ht0_red
          · exact Finset.mem_image_of_mem f (by simp [Nx_red, hw1, hw2, hw])
      have himg_lt : (Nx.image f).card < (Finset.univ : Finset (Fin (Δ - 1))).card := by
        calc (Nx.image f).card
            ≤ (Nx_red.image f).card := Finset.card_le_card himg_sub
          _ ≤ Nx_red.card := Finset.card_image_le
          _ ≤ Δ - 2 := hNx_red_card
          _ < Δ - 1 := by omega
          _ = (Finset.univ : Finset (Fin (Δ - 1))).card := by simp
      obtain ⟨cx, _, hcx⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
      let f' : Fin n → Fin (Δ - 1) := fun y => if y = x then cx else f y
      refine ⟨f', ?_, ?_⟩
      · intro j
        have hne : t j ≠ x := (het idx_s j).1.symm
        simp [f', hne, hft j]
      · intro m hm ec hmem hcyc
        have hStepEq :
            S₀ ∪ (Finset.univ.filter (fun i : Fin (Δ - 2) => i.val < s + 1)).image e =
              insert x Prev := by
          ext y
          simp only [Prev, x, idx_s, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro (hyS | ⟨i, hi, rfl⟩)
            · exact Or.inr (Or.inl hyS)
            · by_cases his : i.val = s
              · left; exact congrArg e (Fin.ext his)
              · right; right; exact ⟨i, by omega, rfl⟩
          · rintro (rfl | hyS | ⟨i, hi, rfl⟩)
            · right; exact ⟨⟨s, hs⟩, Nat.lt_succ_self s, rfl⟩
            · exact Or.inl hyS
            · right; exact ⟨i, by omega, rfl⟩
        by_cases hx_in : ∃ r : Fin m, ec r = x
        · obtain ⟨r, hr⟩ := hx_in
          let r' := next r
          have hne_rr' : ec r' ≠ x := by
            rw [← hr]; exact ec.injective.ne (next_ne_self hm r)
          have hr'_mem : ec r' ∈ Prev := by
            have hm1 := hmem r'
            rw [hStepEq, Finset.mem_insert] at hm1
            rcases hm1 with h1 | h2
            · exact False.elim (hne_rr' h1)
            · exact h2
          have hx_arc : D x (ec r') := by rw [← hr]; exact hcyc r
          have hr'_Nx : ec r' ∈ Nx := Finset.mem_filter.mpr ⟨hr'_mem, hx_arc⟩
          refine ⟨r, r', ?_⟩
          have hfr : f' (ec r) = cx := by simp [f', hr]
          have hfr' : f' (ec r') = f (ec r') := by simp [f', hne_rr']
          rw [hfr, hfr']
          intro heq
          exact hcx (heq ▸ Finset.mem_image_of_mem f hr'_Nx)
        · push Not at hx_in
          have hmem_Prev : ∀ r : Fin m, ec r ∈ Prev := by
            intro r
            have hm1 := hmem r
            rw [hStepEq, Finset.mem_insert] at hm1
            rcases hm1 with h1 | h2
            · exact False.elim (hx_in r h1)
            · exact h2
          obtain ⟨a, b, hab⟩ := hf_val m hm ec hmem_Prev hcyc
          refine ⟨a, b, ?_⟩
          simpa [f', hx_in a, hx_in b] using hab
  obtain ⟨f_all, _, hf_all⟩ := hind (Δ - 2) le_rfl
  apply hnot_col
  refine ⟨f_all, ?_⟩
  intro m hm ec hcyc
  apply hf_all m hm ec _ hcyc
  intro r
  by_cases hrE : ec r ∈ E
  · rcases Finset.mem_image.mp hrE with ⟨i, _, hi⟩
    rw [← hi]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem e (by simp))
  · by_cases hrT : ec r ∈ T
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hrT)
    · have hrR : ec r ∈ R := by simp [R, hrE, hrT]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hrR)

/-! ### Claim 12.4 of `arXiv:2507.10266`: `N^-(v)` is a `(Δ - 1)`-biclique for `v ∈ V_{Δ - 1}` -/

/-- Claim 12.4 of `arXiv:2507.10266`: in any simple-arc-minimal non-`(Δ - 1)`-dicolorable loopless
digraph `D` with `outDegree ≤ Δ` (`9 ≤ Δ`), `K_Δ`-biclique-free and obstruction-free, for every
`v` with `inDegree D v = Δ - 1` and `outDegree D v = Δ`, `N^-(v)` induces a biclique in `D`. -/
theorem inNeighborhood_isBiclique_of_low_inDegree {n Δ : ℕ} (D : Digraph n)
    (hloop : ∀ z, ¬ D z z) (hΔ : 9 ≤ Δ)
    (hno_bic : ∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e)
    (hno_obs : ¬ ContainsObstruction D Δ)
    (hout : ∀ z, outDegree D z ≤ Δ)
    (hnot_col : ¬ DiColorable D (Δ - 1))
    (hmin_simp : ∀ D' : Digraph n,
      (@Finset.filter (Fin n × Fin n) (fun p => D' p.1 p.2 ∧ ¬ D' p.2 p.1) (Classical.decPred _)
        Finset.univ).card <
      (@Finset.filter (Fin n × Fin n) (fun p => D p.1 p.2 ∧ ¬ D p.2 p.1) (Classical.decPred _)
        Finset.univ).card →
      (∀ z, ¬ D' z z) →
      (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D' e) →
      ¬ ContainsObstruction D' Δ →
      (∀ z, outDegree D' z ≤ Δ) →
      DiColorable D' (Δ - 1))
    {v : Fin n} (hin_v : inDegree D v = Δ - 1) (hout_v : outDegree D v = Δ) :
    ∀ x y, D x v → D y v → x ≠ y → D x y := by
  classical
  let D' : Digraph n := fun x y => if x = v then D y v else D x y
  have hloop' : ∀ z, ¬ D' z z := by
    intro z; dsimp [D']; split_ifs with hz
    · subst hz; exact hloop z
    · exact hloop z
  have hout'_v : outDegree D' v = Δ - 1 := by
    rw [outDegree_eq_card_filter, ← hin_v, inDegree_eq_card_filter]
    congr 1; ext w; simp [D']
  have hout' : ∀ z, outDegree D' z ≤ Δ := by
    intro z
    by_cases hzv : z = v
    · subst hzv; omega
    · have heq : outDegree D' z = outDegree D z := by
        rw [outDegree_eq_card_filter, outDegree_eq_card_filter]
        congr 1; ext w; simp [D', hzv]
      rw [heq]; exact hout z
  have hex_w₀ : ∃ w₀ : Fin n, D v w₀ ∧ ¬ D w₀ v := by
    by_contra hsub
    push Not at hsub
    have hle : (Finset.univ.filter (fun w => D v w)).card ≤
        (Finset.univ.filter (fun w => D w v)).card :=
      Finset.card_le_card (fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hsub w hw)
    rw [← outDegree_eq_card_filter, ← inDegree_eq_card_filter, hout_v, hin_v] at hle
    omega
  obtain ⟨w₀, hvw₀, hnw₀v⟩ := hex_w₀
  have hsimp_lt :
      (@Finset.filter (Fin n × Fin n) (fun p => D' p.1 p.2 ∧ ¬ D' p.2 p.1) (Classical.decPred _)
        Finset.univ).card <
      (@Finset.filter (Fin n × Fin n) (fun p => D p.1 p.2 ∧ ¬ D p.2 p.1) (Classical.decPred _)
        Finset.univ).card := by
    rw [Finset.filter_congr_decidable Finset.univ (fun p : Fin n × Fin n => D' p.1 p.2 ∧ ¬ D' p.2 p.1),
        Finset.filter_congr_decidable Finset.univ (fun p : Fin n × Fin n => D p.1 p.2 ∧ ¬ D p.2 p.1)]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun p hp => ?_, ?_⟩
    · rcases p with ⟨a, b⟩
      have hp' := (Finset.mem_filter.mp hp).2
      dsimp only [D'] at hp'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      by_cases ha : a = v
      · by_cases hb : b = v
        · rw [ha, hb] at hp'
          exact False.elim (hp'.2 hp'.1)
        · rw [ha] at hp'
          simp [hb] at hp'
      · by_cases hb : b = v
        · rw [hb] at hp'
          simp [ha] at hp'
        · simp only [ha, hb, ↓reduceIte] at hp'
          exact hp'
    · intro heq
      have hmem : (v, w₀) ∈ Finset.univ.filter (fun p : Fin n × Fin n => D p.1 p.2 ∧ ¬ D p.2 p.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw₀, hnw₀v⟩
      rw [← heq] at hmem
      have hmem' := (Finset.mem_filter.mp hmem).2
      dsimp only [D'] at hmem'
      by_cases hwv : w₀ = v
      · rw [hwv] at hvw₀; exact hloop v hvw₀
      · simp [hwv] at hmem'
  have hnot_col' : ¬ DiColorable D' (Δ - 1) := by
    rintro ⟨f, hf⟩
    apply hnot_col
    refine ⟨f, ?_⟩
    intro m hm ec hcyc
    by_contra hmono
    push Not at hmono
    by_cases hv_in : ∃ r : Fin m, ec r = v
    · obtain ⟨r, hr⟩ := hv_in
      obtain ⟨p, hp⟩ := exists_next_eq r
      have hp_ne_v : ec p ≠ v := by
        rw [← hr, ← hp]
        exact ec.injective.ne (next_ne_self hm p).symm
      have hpv : D (ec p) v := by
        have := hcyc p
        rwa [hp, hr] at this
      exact not_digon_same_color hf hp_ne_v
        (by simp [D', hp_ne_v, hpv])
        (by simp [D', hpv])
        (by rw [← hr]; exact hmono p r)
    · push Not at hv_in
      have hcyc' : IsCycle D' ec := by
        intro r
        simpa [D', hv_in r] using hcyc r
      obtain ⟨a, b, hab⟩ := hf m hm ec hcyc'
      exact hab (hmono a b)
  by_cases hbic' : ∃ e : Fin Δ ↪ Fin n, IsBiclique D' e
  · obtain ⟨e, he⟩ := hbic'
    have hv_in : ∃ i₀ : Fin Δ, e i₀ = v := by
      by_contra hnot
      push Not at hnot
      apply hno_bic e
      intro i j hij
      simpa [D', hnot i] using he i j hij
    obtain ⟨i₀, hi₀⟩ := hv_in
    let S : Finset (Fin n) := (Finset.univ.erase i₀).image e
    have hS_sub : S ⊆ Finset.univ.filter (fun z => D z v) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
      have hi_ne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hei_ne : e i ≠ v := by rw [← hi₀]; exact e.injective.ne hi_ne
      have h1 : D' (e i) v := by rw [← hi₀]; exact he i i₀ hi_ne
      simp only [D', hei_ne, ↓reduceIte] at h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    have hS_card : S.card = Δ - 1 := by
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
      simp
    have hNv_card : (Finset.univ.filter (fun z => D z v)).card = Δ - 1 := by
      rwa [← inDegree_eq_card_filter]
    have hS_eq : S = Finset.univ.filter (fun z => D z v) :=
      Finset.eq_of_subset_of_card_le hS_sub (by omega)
    intro x y hxv hyv hxy
    have hxS : x ∈ S := by rw [hS_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩
    have hyS : y ∈ S := by rw [hS_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv⟩
    rcases Finset.mem_image.mp hxS with ⟨ix, _, rfl⟩
    rcases Finset.mem_image.mp hyS with ⟨iy, _, rfl⟩
    have hix_ne_v : e ix ≠ v := fun h => hloop v (h ▸ hxv)
    have h1 : D' (e ix) (e iy) := he ix iy (fun h => hxy (congrArg e h))
    simpa [D', hix_ne_v] using h1
  · push Not at hbic'
    have hobs' : ContainsObstruction D' Δ := by
      by_contra hno_obs'
      exact hnot_col' (hmin_simp D' hsimp_lt hloop' hbic' hno_obs' hout')
    obtain ⟨e, c, he, hc, hec⟩ := hobs'
    by_cases hv_e : ∃ i₀ : Fin (Δ - 2), e i₀ = v
    · obtain ⟨i₀, hi₀⟩ := hv_e
      let A : Finset (Fin n) := (Finset.univ.erase i₀).image e
      let C : Finset (Fin n) := Finset.univ.image c
      have hdisj : Disjoint A C := by
        rw [Finset.disjoint_left]
        intro z hzA hzC
        rcases Finset.mem_image.mp hzA with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hzC with ⟨j, _, hj⟩
        exact (hec i j).1 hj.symm
      have hsub : A ∪ C ⊆ @Finset.filter (Fin n) (fun w => D' v w) (Classical.decPred _) Finset.univ := by
        rw [Finset.filter_congr_decidable]
        intro w hw
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hi₀]
        rcases Finset.mem_union.mp hw with hwA | hwC
        · rcases Finset.mem_image.mp hwA with ⟨i, hi, rfl⟩
          exact he i₀ i (Finset.mem_erase.mp hi).1.symm
        · rcases Finset.mem_image.mp hwC with ⟨j, _, rfl⟩
          exact (hec i₀ j).2.1
      have hA_card : A.card = Δ - 3 := by
        rw [Finset.card_image_of_injective _ e.injective, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
        simp; omega
      have hC_card : C.card = 3 := by
        simpa [C] using Finset.card_image_of_injective Finset.univ c.injective
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hA_card, hC_card, ← outDegree_eq_card_filter D' v, hout'_v] at hle
      omega
    · push Not at hv_e
      by_cases hv_c : ∃ j₀ : Fin 3, c j₀ = v
      · obtain ⟨j₀, hj₀⟩ := hv_c
        have hforw : D' (c j₀) (c (next j₀)) := hc j₀
        have hc_ne : c j₀ ≠ c (next j₀) := c.injective.ne (next_ne_self (by omega) j₀).symm
        have h1 : D' v (c (next j₀)) := hj₀ ▸ hforw
        have h2 : D (c (next j₀)) v := by simpa [D'] using h1
        have hne_next : c (next j₀) ≠ v := by rw [← hj₀]; exact hc_ne.symm
        have hrev : D' (c (next j₀)) (c j₀) := by simpa [D', hne_next, hj₀] using h2
        exact False.elim (not_digon_with_biclique D' (by omega) hbic' e he hc_ne hforw hrev
          (fun i => hec i j₀) (fun i => hec i (next j₀)))
      · push Not at hv_c
        apply False.elim (hno_obs _)
        refine ⟨e, c, ?_, ?_, ?_⟩
        · intro i j hij
          simpa [D', hv_e i] using he i j hij
        · intro j
          simpa [D', hv_c j] using hc j
        · intro i j
          refine ⟨(hec i j).1, ?_, ?_⟩
          · simpa [D', hv_e i] using (hec i j).2.1
          · simpa [D', hv_c j] using (hec i j).2.2

/-! ### Claims 12.2, 12.3 & 12.5 of `arXiv:2507.10266`: Handshake + Section 5 Discharging -/

/-- Claims 12.2, 12.3 & 12.5 of `arXiv:2507.10266`: if `D` is loopless, `K_Δ`-biclique-free,
`9 ≤ Δ`, every vertex satisfies `Δ - 1 ≤ outDegree D z ≤ Δ` and `Δ - 1 ≤ inDegree D z`, not every
vertex satisfies `inDegree D z = outDegree D z`, and every `v` with `inDegree D v = Δ - 1` and
`outDegree D v = Δ` has `N^-(v)` a biclique, then there exists a discharged pivot `v₀` with
`inDegree D v₀ = Δ - 1`, `outDegree D v₀ = Δ`, at least one simple in-neighbor `u₀`, and every
simple in-neighbor `u` of `v₀` satisfying `inDegree D u ≤ 2 * Δ - 4`. -/
theorem exists_discharged_pivot {n Δ : ℕ} (D : Digraph n)
    (hloop : ∀ z, ¬ D z z) (hΔ : 9 ≤ Δ)
    (hno_bic : ∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e)
    (hdeg : ∀ z, Δ - 1 ≤ outDegree D z ∧ outDegree D z ≤ Δ ∧ Δ - 1 ≤ inDegree D z)
    (hnot_reg : ¬ ∀ z, inDegree D z = outDegree D z)
    (hbic_in : ∀ v, inDegree D v = Δ - 1 → outDegree D v = Δ →
      ∀ x y, D x v → D y v → x ≠ y → D x y) :
    ∃ v₀, inDegree D v₀ = Δ - 1 ∧ outDegree D v₀ = Δ ∧
      (∃ u₀, D u₀ v₀ ∧ ¬ D v₀ u₀) ∧
      (∀ u, D u v₀ → ¬ D v₀ u → inDegree D u ≤ 2 * Δ - 4) := by
  classical
  let V_low : Finset (Fin n) :=
    Finset.univ.filter (fun v => inDegree D v = Δ - 1 ∧ outDegree D v = Δ)
  have hV_nonempty : V_low.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hge : ∀ z : Fin n, outDegree D z ≤ inDegree D z := by
      intro z
      obtain ⟨ho1, ho2, hi1⟩ := hdeg z
      by_contra hlt
      have hmem : z ∈ V_low := by
        simp only [V_low, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hemp] at hmem
      simp at hmem
    have hsum := sum_inDegree_eq_sum_outDegree D
    have heq_all : ∀ z ∈ (Finset.univ : Finset (Fin n)), outDegree D z = inDegree D z :=
      (Finset.sum_eq_sum_iff_of_le (fun z _ => hge z)).mp hsum.symm
    exact hnot_reg (fun z => (heq_all z (Finset.mem_univ z)).symm)
  have hex_simp_in : ∀ v ∈ V_low, ∃ u, D u v ∧ ¬ D v u := by
    intro v hv
    simp only [V_low, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    by_contra hall_dig
    push Not at hall_dig
    let S : Finset (Fin n) := insert v (Finset.univ.filter (fun u => D u v))
    have hv_not : v ∉ Finset.univ.filter (fun u => D u v) := by simp [hloop v]
    have hS_card : S.card = Δ := by
      rw [Finset.card_insert_of_notMem hv_not, ← inDegree_eq_card_filter, hv.1]
      omega
    let eqv : Fin Δ ≃ S := (finCongr hS_card.symm).trans S.equivFin.symm
    let e : Fin Δ ↪ Fin n := eqv.toEmbedding.trans (Function.Embedding.subtype _)
    apply hno_bic e
    intro a b hab
    have hne_val : (e a : Fin n) ≠ e b := e.injective.ne hab
    have haS : e a ∈ S := (eqv a).2
    have hbS : e b ∈ S := (eqv b).2
    simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at haS hbS
    rcases haS with ha_eq | ha_in <;> rcases hbS with hb_eq | hb_in
    · exact False.elim (hne_val (ha_eq.trans hb_eq.symm))
    · rw [ha_eq]; exact hall_dig (e b) hb_in
    · rw [hb_eq]; exact ha_in
    · exact hbic_in v hv.1 hv.2 (e a) (e b) ha_in hb_in hne_val
  by_contra hnone
  have hall_bad : ∀ v ∈ V_low, ∃ u, D u v ∧ ¬ D v u ∧ 2 * Δ - 3 ≤ inDegree D u := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := (Finset.mem_filter.mp hv).2
    by_contra hgood
    push Not at hgood
    exact hnone ⟨v, hv1, hv2, hex_simp_in v hv, fun u huv hnvu => by
      have := hgood u huv hnvu; omega⟩
  let H_high : Finset (Fin n) := Finset.univ.filter (fun u => 2 * Δ - 3 ≤ inDegree D u)
  have hlow_le : V_low.card ≤ ∑ v ∈ V_low, ∑ u ∈ H_high, if D u v ∧ ¬ D v u then 1 else 0 := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro v hv
    obtain ⟨u, huv, hnvu, hu_deg⟩ := hall_bad v hv
    have huH : u ∈ H_high := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_deg⟩
    calc 1 = (if D u v ∧ ¬ D v u then 1 else 0) := by simp [huv, hnvu]
      _ ≤ ∑ u' ∈ H_high, if D u' v ∧ ¬ D v u' then 1 else 0 :=
        Finset.single_le_sum (fun u' _ => Nat.zero_le (if D u' v ∧ ¬ D v u' then 1 else 0)) huH
  have hhigh_fiber : ∀ u ∈ H_high,
      (∑ v ∈ V_low, if D u v ∧ ¬ D v u then 1 else 0) ≤ 2 := by
    intro u _
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    let Fu : Finset (Fin n) := V_low.filter (fun v => D u v ∧ ¬ D v u)
    change Fu.card ≤ 2
    by_cases hFu : Fu.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hFu
      have hv₀_low : v₀ ∈ V_low := (Finset.mem_filter.mp hv₀).1
      have huv₀ : D u v₀ := (Finset.mem_filter.mp hv₀).2.1
      obtain ⟨hv₀_in, hv₀_out⟩ := (Finset.mem_filter.mp hv₀_low).2
      let Ku : Finset (Fin n) := (Finset.univ.filter (fun z => D z v₀)).erase u
      have hu_mem_Nv₀ : u ∈ Finset.univ.filter (fun z => D z v₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv₀⟩
      have hKu_card : Ku.card = Δ - 2 := by
        rw [Finset.card_erase_of_mem hu_mem_Nv₀, ← inDegree_eq_card_filter, hv₀_in]
        omega
      have hdisj : Disjoint Ku Fu := by
        rw [Finset.disjoint_left]
        intro z hzK hzF
        rcases Finset.mem_erase.mp hzK with ⟨hz_ne_u, hz_in⟩
        have hzv₀ : D z v₀ := (Finset.mem_filter.mp hz_in).2
        have hzu : D z u := hbic_in v₀ hv₀_in hv₀_out z u hzv₀ huv₀ hz_ne_u
        have hnzu : ¬ D z u := (Finset.mem_filter.mp hzF).2.2
        exact hnzu hzu
      have hsub : Ku ∪ Fu ⊆ @Finset.filter (Fin n) (fun w => D u w) (Classical.decPred _) Finset.univ := by
        intro w hw
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.mp hw with hwK | hwF
        · rcases Finset.mem_erase.mp hwK with ⟨hw_ne_u, hw_in⟩
          have hwv₀ : D w v₀ := (Finset.mem_filter.mp hw_in).2
          exact hbic_in v₀ hv₀_in hv₀_out u w huv₀ hwv₀ hw_ne_u.symm
        · exact (Finset.mem_filter.mp hwF).2.1
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hKu_card, ← outDegree_eq_card_filter D u] at hcard_le
      have := (hdeg u).2.1
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hFu
      simp [hFu]
  have hV_le_2H : V_low.card ≤ 2 * H_high.card := by
    calc V_low.card
        ≤ ∑ v ∈ V_low, ∑ u ∈ H_high, if D u v ∧ ¬ D v u then 1 else 0 := hlow_le
      _ = ∑ u ∈ H_high, ∑ v ∈ V_low, if D u v ∧ ¬ D v u then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _u ∈ H_high, 2 := Finset.sum_le_sum hhigh_fiber
      _ = 2 * H_high.card := by simp [Nat.mul_comm]
  have hsum_exact :
      (∑ z : Fin n,
        (inDegree D z + (if outDegree D z = Δ - 1 then 1 else 0) +
          (if z ∈ V_low then 1 else 0))) = n * Δ + V_low.card := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_inDegree_eq_sum_outDegree,
        ← Finset.sum_add_distrib]
    have hout_pt : ∀ z : Fin n, outDegree D z + (if outDegree D z = Δ - 1 then 1 else 0) = Δ := by
      intro z
      obtain ⟨ho1, ho2, _⟩ := hdeg z
      split_ifs <;> omega
    have h1 : (∑ z : Fin n, (outDegree D z + if outDegree D z = Δ - 1 then 1 else 0)) = n * Δ := by
      simp_rw [hout_pt]
      simp
    have h2 : (∑ z : Fin n, if z ∈ V_low then 1 else 0) = V_low.card := by
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
      congr 1; ext z; simp
    rw [h1, h2]
  have hpt_lower : ∀ z : Fin n,
      Δ + (if z ∈ H_high then 4 else 0) ≤
        inDegree D z + (if outDegree D z = Δ - 1 then 1 else 0) +
          (if z ∈ V_low then 1 else 0) := by
    intro z
    obtain ⟨ho1, ho2, hi1⟩ := hdeg z
    by_cases hzH : z ∈ H_high
    · have hz_deg : 2 * Δ - 3 ≤ inDegree D z := (Finset.mem_filter.mp hzH).2
      simp only [hzH, ↓reduceIte]
      omega
    · simp only [hzH, ↓reduceIte, Nat.add_zero]
      by_cases hzV : z ∈ V_low
      · simp only [hzV, ↓reduceIte]
        omega
      · simp only [hzV, ↓reduceIte, Nat.add_zero]
        by_cases hin_eq : inDegree D z = Δ - 1
        · have hout_ne : outDegree D z ≠ Δ := by
            intro ho_eq
            exact hzV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin_eq, ho_eq⟩)
          have hout_eq : outDegree D z = Δ - 1 := by omega
          simp [hout_eq, hin_eq]; omega
        · omega
  have hsum_lower :
      n * Δ + 4 * H_high.card ≤ n * Δ + V_low.card := by
    rw [← hsum_exact]
    calc n * Δ + 4 * H_high.card
        = ∑ z : Fin n, (Δ + if z ∈ H_high then 4 else 0) := by
          rw [Finset.sum_add_distrib]
          have hH : (∑ z : Fin n, if z ∈ H_high then 4 else 0) = 4 * H_high.card := by
            have : (∑ z : Fin n, if z ∈ H_high then 4 else 0) = ∑ _z ∈ H_high, 4 := by
              rw [← Finset.sum_filter]; congr 1; ext z; simp
            rw [this]; simp [Nat.mul_comm]
          simp [hH]
      _ ≤ ∑ z : Fin n,
          (inDegree D z + (if outDegree D z = Δ - 1 then 1 else 0) +
            (if z ∈ V_low then 1 else 0)) := Finset.sum_le_sum (fun z _ => hpt_lower z)
  have hV_pos : 1 ≤ V_low.card := Finset.card_pos.mpr hV_nonempty
  omega

/-! ### Complete reduction of Clause 2 (Conjecture 11) to Clause 1 + `H2` -/

theorem clause2_of_clause1_and_H2
    (hc1 : ∀ (n Δ : ℕ) (D : Digraph n), (∀ v, ¬ D v v) → 9 ≤ Δ →
      (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
      ¬ ContainsObstruction D Δ →
      (∀ v, inDegree D v * outDegree D v ≤ Δ ^ 2) →
      DiColorable D (Δ - 1))
    (h2 : H2) :
    ∀ (n Δ : ℕ) (D : Digraph n), (∀ v, ¬ D v v) → 9 ≤ Δ →
      (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
      ¬ ContainsObstruction D Δ →
      (∀ v, outDegree D v ≤ Δ) →
      DiColorable D (Δ - 1) := by
  intro n Δ
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro D₀ hloop₀ hΔ hno_bic₀ hno_obs₀ hout₀
    classical
    suffices h_simp : ∀ (m : ℕ) (D : Digraph n),
        (@Finset.filter (Fin n × Fin n) (fun p => D p.1 p.2 ∧ ¬ D p.2 p.1) (Classical.decPred _)
          Finset.univ).card = m →
        (∀ v, ¬ D v v) →
        (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
        ¬ ContainsObstruction D Δ →
        (∀ v, outDegree D v ≤ Δ) →
        DiColorable D (Δ - 1) from
      h_simp _ D₀ rfl hloop₀ hno_bic₀ hno_obs₀ hout₀
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih_m =>
      intro D hm hloop hno_bic hno_obs hout
      by_cases hn_le : n ≤ Δ
      · exact dicolorable_of_card_le D hloop (by omega) hn_le hno_bic
      have hn_ge : Δ + 1 ≤ n := by omega
      by_cases hex_low_out : ∃ v : Fin n, outDegree D v < Δ - 1
      · obtain ⟨v, hv⟩ := hex_low_out
        rcases n with _ | n'
        · exact Fin.elim0 v
        apply dicolorable_of_delete_outDegree_lt D hloop (by omega) v hv
        rcases induced_properties D v.succAboveEmb hloop hno_bic hno_obs with
          ⟨hlp, houtp, _, hbicp, hobsp⟩
        exact ih_n n' (by omega) _ hlp hΔ hbicp hobsp
          (fun i => (houtp i).trans (hout (v.succAbove i)))
      by_cases hex_low_in : ∃ v : Fin n, inDegree D v < Δ - 1
      · obtain ⟨v, hv⟩ := hex_low_in
        rcases n with _ | n'
        · exact Fin.elim0 v
        apply dicolorable_of_delete_inDegree_lt D hloop (by omega) v hv
        rcases induced_properties D v.succAboveEmb hloop hno_bic hno_obs with
          ⟨hlp, houtp, _, hbicp, hobsp⟩
        exact ih_n n' (by omega) _ hlp hΔ hbicp hobsp
          (fun i => (houtp i).trans (hout (v.succAbove i)))
      push Not at hex_low_out hex_low_in
      have hdeg : ∀ v, Δ - 1 ≤ outDegree D v ∧ outDegree D v ≤ Δ ∧ Δ - 1 ≤ inDegree D v :=
        fun v => ⟨hex_low_out v, hout v, hex_low_in v⟩
      by_cases hsc : ∀ u w : Fin n, Relation.ReflTransGen D u w
      · by_cases hreg : ∀ v : Fin n, inDegree D v = outDegree D v
        · apply hc1 n Δ D hloop hΔ hno_bic hno_obs
          intro v
          rw [hreg v, sq]
          exact Nat.mul_le_mul (hout v) (hout v)
        · by_contra hnot_col
          have hmin_vert : ∀ k : ℕ, k < n → ∀ emb : Fin k ↪ Fin n,
              DiColorable (fun i j => D (emb i) (emb j)) (Δ - 1) := by
            intro k hk emb
            rcases induced_properties D emb hloop hno_bic hno_obs with
              ⟨hlp, houtp, _, hbicp, hobsp⟩
            exact ih_n k hk _ hlp hΔ hbicp hobsp (fun i => (houtp i).trans (hout (emb i)))
          have hno_join3 : ∀ (e : Fin (Δ - 2) ↪ Fin n) (t : Fin 3 ↪ Fin n),
              IsBiclique D e → ¬ ∀ i j, e i ≠ t j ∧ D (e i) (t j) ∧ D (t j) (e i) :=
            fun e t he =>
              no_biclique_join_three_of_minimal D hloop hΔ hno_bic hno_obs hout hnot_col
                hmin_vert e t he
          have hmin_simp : ∀ D' : Digraph n,
              (@Finset.filter (Fin n × Fin n) (fun p => D' p.1 p.2 ∧ ¬ D' p.2 p.1)
                (Classical.decPred _) Finset.univ).card <
              (@Finset.filter (Fin n × Fin n) (fun p => D p.1 p.2 ∧ ¬ D p.2 p.1)
                (Classical.decPred _) Finset.univ).card →
              (∀ z, ¬ D' z z) →
              (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D' e) →
              ¬ ContainsObstruction D' Δ →
              (∀ z, outDegree D' z ≤ Δ) →
              DiColorable D' (Δ - 1) := by
            intro D' hlt hlp' hbic' hobs' hout'
            rw [hm] at hlt
            exact ih_m _ hlt D' rfl hlp' hbic' hobs' hout'
          have hbic_in : ∀ v, inDegree D v = Δ - 1 → outDegree D v = Δ →
              ∀ x y, D x v → D y v → x ≠ y → D x y :=
            fun v hinv houtv =>
              inNeighborhood_isBiclique_of_low_inDegree D hloop hΔ hno_bic hno_obs hout hnot_col
                hmin_simp hinv houtv
          have hpivot := exists_discharged_pivot D hloop hΔ hno_bic hdeg hreg hbic_in
          exact hnot_col (h2 n Δ D hloop hΔ hn_ge hno_bic hno_join3 hsc hdeg hbic_in hpivot)
      · push Not at hsc
        obtain ⟨u₀, w₀, hnot_reach⟩ := hsc
        let S : Finset (Fin n) := Finset.univ.filter (fun x => Relation.ReflTransGen D u₀ x)
        have hu₀ : u₀ ∈ S := by simp [S, Relation.ReflTransGen.refl]
        have hw₀ : w₀ ∉ S := by simp [S, hnot_reach]
        have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
        have hSc_pos : 0 < Sᶜ.card := Finset.card_pos.mpr ⟨w₀, Finset.mem_compl.mpr hw₀⟩
        have hsum_cards : S.card + Sᶜ.card = n := by
          simp
        have hno_out : ∀ u ∈ S, ∀ w ∉ S, ¬ D u w := by
          intro u hu w hw huw
          apply hw
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact Relation.ReflTransGen.tail hu huw
        apply dicolorable_of_no_arc_across_cut D S hno_out
        · let embS : Fin S.card ↪ Fin n :=
            (S.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
          rcases induced_properties D embS hloop hno_bic hno_obs with
            ⟨hlp, houtp, _, hbicp, hobsp⟩
          exact ih_n S.card (by omega) _ hlp hΔ hbicp hobsp
            (fun i => (houtp i).trans (hout (embS i)))
        · let embSc : Fin Sᶜ.card ↪ Fin n :=
            (Sᶜ.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
          rcases induced_properties D embSc hloop hno_bic hno_obs with
            ⟨hlp, houtp, _, hbicp, hobsp⟩
          exact ih_n Sᶜ.card (by omega) _ hlp hΔ hbicp hobsp
            (fun i => (houtp i).trans (hout (embSc i)))

/-! ### Main reduction theorem -/

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2507_10266.main := by
  intro h1 h2 n Δ D hloop hΔ hno_bic hno_obs
  have hc1 := clause1_of_H1 h1
  exact ⟨hc1 n Δ D hloop hΔ hno_bic hno_obs,
    fun hout _ => clause2_of_clause1_and_H2 hc1 h2 n Δ D hloop hΔ hno_bic hno_obs hout⟩

end OMA.R_arxiv_2507_10266_R1
