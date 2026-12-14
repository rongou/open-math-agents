import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2 of step Erdos128.erdos_128.R1.H2.R2.H2

/-!
# Erdős 128, small-second-moment middle range: chromatic density floors, sharp α < 2n/5,
# minimum-degree stratification, and neighborhood-union dichotomy

The target step `OMA.R_Erdos128_erdos_128_R1_H2_R2.H2` asks for a sparse half (`V'` with
`2 * V'.ncard + 1 ≥ n` and `50 * e(G[V']) ≤ n ^ 2`) in every triangle-free graph `G` on `n`
vertices with `2 n ^ 2 < 25 e`, `5 e < n ^ 2`, and `11240 D + 931 n ^ 3 < 14163 n e`, where
`D = ∑ v, d(v) ^ 2`.

Directly inside `main`, we prove for all finite `n` (zero `sorry`, standard axioms only):
1. **Exact zero-loss rational fractional rounding** (`fractional_sparse_half`): any weighting
   `x : V → ℚ` with `0 ≤ x v ≤ 1`, `∑ v, x v ≥ ⌊n / 2⌋` (or `n / 2`), and
   `25 * ∑ u, ∑ v, (if G.Adj u v then x u * x v else 0) ≤ n ^ 2` rounds without loss to an
   integral sparse half `V'`.
2. **Sharp independent-set bound (`5 * α(G) < 2 * n`)** (`five_mul_indep_lt_two_mul_card`,
   Razborov 2021 for all finite `n`, adapted from `@iskamag`'s merged `R2`): immediately forces
   `5 * d(v) < 2 * n` for every vertex `v`.
3. **Small graphs (`12 ≤ n`)** (`twelve_le_card`): derived via `5 * α(G) < 2 * n` and
   elementary Ramsey bounds `R(3, 3) ≤ 6`, `R(3, 4) ≤ 9`.
4. **Cauchy–Schwarz density floor (`934 * n ^ 2 < 10000 * e`)** (`density_floor_of_moment`).
5. **3-colorable density floor (`G.Colorable 3 → 3 * n ^ 2 < 25 * e`)**
   (`three_colorable_density_floor`): closes all 3-colorable graphs with `e ≤ 0.12 n ^ 2`.
6. **4-colorable density floor (`G.Colorable 4 → n ^ 2 < 9 * e`)**
   (`four_colorable_density_floor`): closed-form algebraic dual proof closing all 4-colorable
   graphs with `e ≤ n ^ 2 / 9 ≈ 0.11111 n ^ 2` (for all finite `n`, no minimality needed).
7. **`C_5`-homomorphism elimination and Häggkvist/Jin theorem (`∃ v, 8 * d(v) ≤ 3 * n`)**
   (`hom_C5_sparse_half`, `haggkvist_of_C5` adapted from `@ashnewmanjones`'s merged `R1.H2.R1.H2.R1`).
8. **Exact finite-`n` Case A / Case B structural invariants**:
   - In Case A (`∃ u ≠ w` non-adjacent with `2 * |N(u) ∪ N(w)| ≥ n`): eliminates both asymmetric
     cut bounds `≤ n ^ 2` and forces `50 * |N(u) ∩ N(w)| < 11 * n`.
   - In Case B (`∀ u w` non-adjacent, `2 * |N(u) ∪ N(w)| < n`): proves the exact quadratic walk
     bound `10 * n * e < 6 * D + n ^ 3`, the exact cubic degree-moment bound
     `3 * n * D + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * ∑ v, d(v) ^ 3`, `∃ v, 3 * d(v) < n`, and the
     strict upper density ceiling `1000 * e < 191 * n ^ 2` (`e < 0.191 n ^ 2`).

The remaining tightened core is split into four disjoint, literature-aligned leaves:
* `H1`: High minimum-degree Norin–Yepremyan band `5 / 14 ≤ δ(G) / n ≤ 3 / 8`.
* `H2`: Brandt–Thomassé Vega band `1 / 3 < δ(G) / n < 5 / 14`.
* `H3`: Low minimum-degree (`δ(G) ≤ n / 3`) Case A (neighborhood-union covering core).
* `H4`: Low minimum-degree (`δ(G) < n / 3`) Case B (sub-half neighborhood-union core with
  `1000 * e < 191 * n ^ 2` and exact quadratic + cubic degree-moment bounds).
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

open Finset SimpleGraph

/-- `H1`: High minimum-degree band `5 / 14 ≤ δ(G) / n ≤ 3 / 8` inside the tightened core. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    12 ≤ Fintype.card V →
    934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (G.Colorable 3 → 3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (G.Colorable 4 → Fintype.card V ^ 2 < 9 * G.edgeSet.ncard) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ v : V, 5 * Fintype.card V ≤ 14 * (G.neighborSet v).ncard) →
    (∃ v : V, 8 * (G.neighborSet v).ncard ≤ 3 * Fintype.card V) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- `H2`: Brandt–Thomassé Vega band `1 / 3 < δ(G) / n < 5 / 14` inside the tightened core. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    12 ≤ Fintype.card V →
    934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (G.Colorable 3 → 3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (G.Colorable 4 → Fintype.card V ^ 2 < 9 * G.edgeSet.ncard) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ v : V, Fintype.card V < 3 * (G.neighborSet v).ncard) →
    (∃ v : V, 14 * (G.neighborSet v).ncard < 5 * Fintype.card V) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- `H3`: Low minimum-degree (`δ(G) ≤ n / 3`) Case A (neighborhood-union covering core). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    12 ≤ Fintype.card V →
    934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (G.Colorable 3 → 3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (G.Colorable 4 → Fintype.card V ^ 2 < 9 * G.edgeSet.ncard) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard ∧
      Fintype.card V ^ 2 <
        50 * (G.neighborSet u \ G.neighborSet w).ncard *
          (Fintype.card V / 2 - (G.neighborSet u).ncard) ∧
      Fintype.card V ^ 2 <
        50 * (G.neighborSet w \ G.neighborSet u).ncard *
          (Fintype.card V / 2 - (G.neighborSet w).ncard) ∧
      50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * Fintype.card V) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- `H4`: Low minimum-degree (`δ(G) < n / 3`) Case B (sub-half neighborhood-union core) with
exact quadratic and cubic walk-counting degree-moment bounds and `1000 * e < 191 * n ^ 2`. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    12 ≤ Fintype.card V →
    934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard →
    1000 * G.edgeSet.ncard < 191 * Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (G.Colorable 3 → 3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (G.Colorable 4 → Fintype.card V ^ 2 < 9 * G.edgeSet.ncard) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V) →
    10 * Fintype.card V * G.edgeSet.ncard <
      6 * (∑ v, (G.neighborSet v).ncard ^ 2) + Fintype.card V ^ 3 →
    3 * Fintype.card V * (∑ v, (G.neighborSet v).ncard ^ 2) + 8 * G.edgeSet.ncard ^ 2 <
      2 * Fintype.card V ^ 2 * G.edgeSet.ncard + 6 * (∑ v, (G.neighborSet v).ncard ^ 3) →
    (∃ v : V, 3 * (G.neighborSet v).ncard < Fintype.card V) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/- ## Section 1: Core edge-counting and averaging bridges -/

lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

private lemma induce_empty_edgeSet_ncard {V : Type} (G : SimpleGraph V) :
    (G.induce (∅ : Set V)).edgeSet.ncard = 0 := by
  have : (G.induce (∅ : Set V)).edgeSet = ∅ := by
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    induction e using Sym2.ind with
    | _ u v => exact u.2.elim
  rw [this, Set.ncard_empty]

lemma ncard_neighborSet_eq_card_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = #((Finset.univ : Finset V).filter (G.Adj v)) := by
  have : G.neighborSet v = (((Finset.univ : Finset V).filter (G.Adj v)) : Set V) := by
    ext u; simp [SimpleGraph.mem_neighborSet]
  rw [this, Set.ncard_coe_finset]

lemma two_mul_edgeSet_ncard {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard = ∑ v : V, (G.neighborSet v).ncard := by
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges]
  apply Finset.sum_congr rfl
  intro v _
  rw [ncard_neighborSet_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]

lemma not_adj_of_cliqueFree_three {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    False := by
  classical
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ac : a ≠ c := G.ne_of_adj hac
  apply hTF {a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc |
      exact hbc.symm | exact hac | exact hac.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]

lemma filter_adj_indep {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (A : Finset V) (v : V) :
    ∀ x ∈ A.filter (G.Adj v), ∀ y ∈ A.filter (G.Adj v), ¬ G.Adj x y := by
  intro x hx y hy hxy
  exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2

lemma sparse_of_indep_ge_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V)
    (hI : ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w) (hcard : Fintype.card V / 2 ≤ I.card) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  obtain ⟨S, hSI, hS⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨(S : Set V), by rw [Set.ncard_coe_finset, hS]; omega, ?_⟩
  have h2 := two_mul_induce_edgeSet_ncard G S
  have h0 : ∑ u ∈ S, #(S.filter (G.Adj u)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    exact hI u (hSI hu) v (hSI hv)
  omega

/- ## Section 2: Exact finite-`n` zero-loss rational fractional rounding -/

private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) {a b : V} (hab : a ≠ b) (t : ℚ) :
    let xt : V → ℚ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℚ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℚ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℚ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℚ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℚ) = (k : ℚ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℚ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℚ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℚ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℚ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℚ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℚ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℚ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℚ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) < (1 : ℚ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℚ := min (x a) (1 - x b)
      let d2 : ℚ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℚ → (V → ℚ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℚ, ∑ v : V, step t v = (k : ℚ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℚ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℚ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℚ → ℚ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℚ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℚ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

/-- Exact finite-`n` zero-loss rational fractional sparse-half rounding theorem. -/
theorem fractional_sparse_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (hsum : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ v : V, x v)
    (hedge : 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤
      (Fintype.card V : ℚ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by simp; omega, ?_⟩
    rw [induce_empty_edgeSet_ncard]; simp
  · have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℚ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℚ := (k : ℚ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℚ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℚ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨(S : Set V), by rw [Set.ncard_coe_finset, hSk]; omega, ?_⟩
    have h2 := two_mul_induce_edgeSet_ncard G S
    have h25q : 25 * ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤ (n : ℚ) ^ 2 := by
      linarith [hSQ, hy_edge, hedge]
    have h25n : 25 * (∑ u ∈ S, #(S.filter (G.Adj u))) ≤ n ^ 2 := by exact_mod_cast h25q
    omega

/-- Convenience form of `fractional_sparse_half` with mass `∑ x v ≥ n / 2`. -/
theorem fractional_sparse_half_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (hsum : (Fintype.card V : ℚ) / 2 ≤ ∑ v : V, x v)
    (hedge : 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤
      (Fintype.card V : ℚ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  apply fractional_sparse_half G x hbox _ hedge
  have h2k : 2 * (Fintype.card V / 2) ≤ Fintype.card V := Nat.mul_div_le _ 2
  have h2kq : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) := by
    exact_mod_cast h2k
  linarith

/- ## Section 3: Exact density floor from the second-moment bound -/

lemma density_floor_of_moment {V : Type} [Fintype V] (G : SimpleGraph V)
    (hmom : 11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard) :
    934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard := by
  classical
  set n := Fintype.card V
  set e := G.edgeSet.ncard
  set D := ∑ v : V, (G.neighborSet v).ncard ^ 2
  have hsum : ∑ v : V, (G.neighborSet v).ncard = 2 * e := (two_mul_edgeSet_ncard G).symm
  have hcs : 4 * e ^ 2 ≤ n * D := by
    have hnn : (0 : ℤ) ≤ ∑ u : V, ∑ v : V,
        (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : (∑ u : V, ∑ v : V,
        (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2) =
        2 * (n : ℤ) * (D : ℤ) - 2 * (2 * (e : ℤ)) ^ 2 := by
      have h1 : ∀ u v : V,
          (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2 =
          ((G.neighborSet u).ncard : ℤ) ^ 2 + ((G.neighborSet v).ncard : ℤ) ^ 2 -
            2 * (((G.neighborSet u).ncard : ℤ) * ((G.neighborSet v).ncard : ℤ)) := fun _ _ => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      have hsum_z : (∑ v : V, ((G.neighborSet v).ncard : ℤ)) = 2 * (e : ℤ) := by exact_mod_cast hsum
      have hD_z : (∑ v : V, ((G.neighborSet v).ncard : ℤ) ^ 2) = (D : ℤ) := by simp [D]
      rw [hsum_z, hD_z]; dsimp [n]; ring
    exact_mod_cast (show (4 : ℤ) * (e : ℤ) ^ 2 ≤ (n : ℤ) * (D : ℤ) by linarith)
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0] at hmom; simp at hmom
  have hquad : 44960 * e ^ 2 + 931 * n ^ 4 < 14163 * n ^ 2 * e := by
    have h1 : 11240 * (n * D) + 931 * n ^ 4 < 14163 * n ^ 2 * e := by
      have := Nat.mul_lt_mul_of_pos_left hmom hn_pos; linarith
    have h2 : 44960 * e ^ 2 ≤ 11240 * (n * D) := by linarith
    omega
  by_contra hle
  push Not at hle
  have hq : (44960 : ℤ) * (e : ℤ) ^ 2 + 931 * (n : ℤ) ^ 4 < 14163 * (n : ℤ) ^ 2 * (e : ℤ) := by
    exact_mod_cast hquad
  have hle_z : (10000 : ℤ) * (e : ℤ) ≤ 934 * (n : ℤ) ^ 2 := by exact_mod_cast hle
  have hn_z : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn_pos
  have hpoly : (0 : ℤ) ≤ (934 * (n : ℤ) ^ 2 - 10000 * (e : ℤ)) *
      (141630000 * (n : ℤ) ^ 2 - 44960 * (10000 * (e : ℤ) + 934 * (n : ℤ) ^ 2)) := by
    apply mul_nonneg <;> nlinarith
  nlinarith

/- ## Section 4: Sharp independent-set bound `5 * α(G) < 2 * n` (Razborov 2021) -/

private lemma sum_adj_union_indep {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I S : Finset V}
    (hdisj : Disjoint I S) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    ∑ u ∈ I ∪ S, #((I ∪ S).filter (G.Adj u)) =
      2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  rw [Finset.sum_union hdisj]
  have hfilter : ∀ u, #((I ∪ S).filter (G.Adj u)) =
      #(I.filter (G.Adj u)) + #(S.filter (G.Adj u)) := by
    intro u
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  simp_rw [hfilter, Finset.sum_add_distrib]
  have hII : ∑ u ∈ I, #(I.filter (G.Adj u)) = 0 := by
    apply Finset.sum_eq_zero; intro u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv; exact hI u hu v hv
  have hIS : ∑ u ∈ I, #(S.filter (G.Adj u)) = ∑ w ∈ S, #(I.filter (G.Adj w)) := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    apply Finset.sum_congr rfl; intro u _; simp [G.adj_comm]
  omega

private lemma card_powersetCard_mem {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {w : V} (hw : w ∈ R) (hr : 1 ≤ r) :
    #((R.powersetCard r).filter (w ∈ ·)) = (#R - 1).choose (r - 1) := by
  have hbij : #((R.powersetCard r).filter (w ∈ ·)) = #((R.erase w).powersetCard (r - 1)) := by
    refine Finset.card_bij (fun S _ => S.erase w) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.erase_subset_erase w hS.1.1, by rw [Finset.card_erase_of_mem hS.2, hS.1.2]⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hwT : w ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      refine ⟨insert w T, ?_, Finset.erase_insert hwT⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
      refine ⟨Finset.insert_subset hw (hT.1.trans (Finset.erase_subset w R)), ?_⟩
      rw [Finset.card_insert_of_notMem hwT, hT.2]; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hw]

private lemma card_powersetCard_pair_mem {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {u v : V} (hu : u ∈ R) (hv : v ∈ R) (huv : u ≠ v) (hr : 2 ≤ r) :
    #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) = (#R - 2).choose (r - 2) := by
  have hbij : #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
      #(((R.erase u).erase v).powersetCard (r - 2)) := by
    refine Finset.card_bij (fun S _ => (S.erase u).erase v) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      have hv' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS.2.2⟩
      refine ⟨Finset.erase_subset_erase v (Finset.erase_subset_erase u hS.1.1), ?_⟩
      rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hS.2.1, hS.1.2]
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      have hv₁ : v ∈ S₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₁.2.2⟩
      have hv₂ : v ∈ S₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₂.2.2⟩
      have h1 : S₁.erase u = S₂.erase u := by
        rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, heq]
      rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, h1]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      have huT : u ∉ T := fun h =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h)).2).1 rfl
      have hu_ins : u ∉ insert v T := by
        simp only [Finset.mem_insert, not_or]; exact ⟨huv, huT⟩
      refine ⟨insert u (insert v T), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or,
          or_true, and_self, and_true]
        refine ⟨Finset.insert_subset hu (Finset.insert_subset hv
          (hT.1.trans ((Finset.erase_subset v _).trans (Finset.erase_subset u R)))), ?_⟩
        rw [Finset.card_insert_of_notMem hu_ins, Finset.card_insert_of_notMem hvT, hT.2]; omega
      · rw [Finset.erase_insert hu_ins, Finset.erase_insert hvT]
  rw [hbij, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩), Finset.card_erase_of_mem hu,
    Nat.sub_sub]

private lemma avg_indep_union_gt {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hdisj : Disjoint I R) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T < 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :
    T * #R * (#R - 1) <
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hsum_cross : ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w)) =
      (#R - 1).choose (r - 1) * ∑ w ∈ R, #(I.filter (G.Adj w)) := by
    calc ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w))
        = ∑ S ∈ R.powersetCard r, ∑ w ∈ R, if w ∈ S then #(I.filter (G.Adj w)) else 0 := by
          apply Finset.sum_congr rfl; intro S hS
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
      _ = ∑ w ∈ R, ∑ S ∈ R.powersetCard r, if w ∈ S then #(I.filter (G.Adj w)) else 0 :=
          Finset.sum_comm
      _ = ∑ w ∈ R, #((R.powersetCard r).filter (w ∈ ·)) * #(I.filter (G.Adj w)) := by
          apply Finset.sum_congr rfl; intro w _
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = ∑ w ∈ R, (#R - 1).choose (r - 1) * #(I.filter (G.Adj w)) := by
          apply Finset.sum_congr rfl; intro w hw; rw [card_powersetCard_mem R hw hr1]
      _ = (#R - 1).choose (r - 1) * ∑ w ∈ R, #(I.filter (G.Adj w)) := (Finset.mul_sum _ _ _).symm
  have hsum_int : ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u)) =
      (if 2 ≤ r then (#R - 2).choose (r - 2) else 0) * ∑ u ∈ R, #(R.filter (G.Adj u)) := by
    have hstep : ∀ S ∈ R.powersetCard r,
        ∑ u ∈ S, #(S.filter (G.Adj u)) =
        ∑ u ∈ R, ∑ v ∈ R, if G.Adj u v ∧ u ∈ S ∧ v ∈ S then 1 else 0 := by
      intro S hS
      have hSR : S ⊆ R := (Finset.mem_powersetCard.mp hS).1
      calc ∑ u ∈ S, #(S.filter (G.Adj u))
          = ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then 1 else 0 := by
            apply Finset.sum_congr rfl; intro u _; rw [Finset.card_filter]
        _ = ∑ u ∈ S, ∑ v ∈ R, if v ∈ S then (if G.Adj u v then 1 else 0) else 0 := by
            apply Finset.sum_congr rfl; intro u _
            symm
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSR]
        _ = ∑ u ∈ R, if u ∈ S then
              ∑ v ∈ R, if v ∈ S then (if G.Adj u v then 1 else 0) else 0 else 0 := by
            symm
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSR]
        _ = ∑ u ∈ R, ∑ v ∈ R, if G.Adj u v ∧ u ∈ S ∧ v ∈ S then 1 else 0 := by
            apply Finset.sum_congr rfl; intro u _
            by_cases hu : u ∈ S
            · simp only [hu, ↓reduceIte, true_and]
              apply Finset.sum_congr rfl; intro v _
              by_cases hv : v ∈ S <;> by_cases huv : G.Adj u v <;> simp [hv, huv]
            · simp [hu]
    rw [Finset.sum_congr rfl hstep]
    trans (∑ u ∈ R, ∑ v ∈ R, ∑ S ∈ R.powersetCard r,
      if G.Adj u v ∧ u ∈ S ∧ v ∈ S then 1 else 0)
    · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
    · have hinner : ∀ u ∈ R, ∀ v ∈ R,
          (∑ S ∈ R.powersetCard r, if G.Adj u v ∧ u ∈ S ∧ v ∈ S then 1 else 0) =
          (if 2 ≤ r then (#R - 2).choose (r - 2) else 0) * (if G.Adj u v then 1 else 0) := by
        intro u hu v hv
        by_cases huv : G.Adj u v
        · simp only [huv, true_and, ↓reduceIte, mul_one]
          have hne : u ≠ v := G.ne_of_adj huv
          by_cases hr2 : 2 ≤ r
          · rw [if_pos hr2, ← Finset.card_filter]; exact card_powersetCard_pair_mem R hu hv hne hr2
          · rw [if_neg hr2]
            apply Finset.sum_eq_zero; intro S hS
            rw [ite_eq_right_iff]; rintro ⟨huS, hvS⟩
            have hcard := (Finset.mem_powersetCard.mp hS).2
            have h2 : 2 ≤ #S := by
              calc 2 = #({u, v} : Finset V) := (Finset.card_pair hne).symm
                _ ≤ #S := Finset.card_le_card (Finset.insert_subset huS (Finset.singleton_subset_iff.mpr hvS))
            omega
        · simp [huv]
      have h1 : (∑ u ∈ R, ∑ v ∈ R, ∑ S ∈ R.powersetCard r,
            if G.Adj u v ∧ u ∈ S ∧ v ∈ S then (1 : ℕ) else 0) =
          ∑ u ∈ R, ∑ v ∈ R, (if 2 ≤ r then (#R - 2).choose (r - 2) else 0) *
            (if G.Adj u v then 1 else 0) := by
        apply Finset.sum_congr rfl; intro u hu
        apply Finset.sum_congr rfl; intro v hv; exact hinner u hu v hv
      rw [h1]
      have h2 : (∑ u ∈ R, ∑ v ∈ R, (if 2 ≤ r then (#R - 2).choose (r - 2) else 0) *
            (if G.Adj u v then 1 else 0)) =
          (if 2 ≤ r then (#R - 2).choose (r - 2) else 0) *
            ∑ u ∈ R, ∑ v ∈ R, if G.Adj u v then 1 else 0 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
      rw [h2]; congr 1
      apply Finset.sum_congr rfl; intro u _; exact (Finset.card_filter _ _).symm
  have hge_sum : (#R).choose r * (T + 1) ≤
      2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      (if 2 ≤ r then (#R - 2).choose (r - 2) else 0) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
    calc (#R).choose r * (T + 1)
        = ∑ _S ∈ R.powersetCard r, (T + 1) := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      _ ≤ ∑ S ∈ R.powersetCard r, (2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :=
          Finset.sum_le_sum (fun S hS => Nat.succ_le_of_lt (hbound S hS))
      _ = ∑ S ∈ R.powersetCard r,
            (2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u))) := by
          apply Finset.sum_congr rfl; intro S hS
          rw [two_mul_induce_edgeSet_ncard,
            sum_adj_union_indep G (hdisj.mono_right (Finset.mem_powersetCard.mp hS).1) hI]
      _ = 2 * (∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w))) +
          ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by rw [hsum_cross, hsum_int]; ring
  have hc1 : (#R).choose r * r = #R * (#R - 1).choose (r - 1) := by
    have h := Nat.add_one_mul_choose_eq (#R - 1) (r - 1)
    rw [show #R - 1 + 1 = #R by omega, show r - 1 + 1 = r by omega] at h; linarith
  have hc2 : 2 ≤ r → (#R).choose r * r * (r - 1) = #R * (#R - 1) * (#R - 2).choose (r - 2) := by
    intro hr2
    have h := Nat.add_one_mul_choose_eq (#R - 2) (r - 2)
    rw [show #R - 2 + 1 = #R - 1 by omega, show r - 2 + 1 = r - 1 by omega] at h
    calc (#R).choose r * r * (r - 1) = #R * ((#R - 1).choose (r - 1) * (r - 1)) := by rw [hc1]; ring
      _ = #R * ((#R - 1) * (#R - 2).choose (r - 2)) := by
        rw [show (#R - 1).choose (r - 1) * (r - 1) = (#R - 1) * (#R - 2).choose (r - 2) by linarith]
      _ = #R * (#R - 1) * (#R - 2).choose (r - 2) := by ring
  have hpos : 0 < (#R).choose r := Nat.choose_pos hrR
  have hmul := Nat.mul_le_mul_left (#R * (#R - 1)) hge_sum
  have hR_pos : 0 < #R * (#R - 1) := Nat.mul_pos (by omega) (by omega)
  by_cases hr2 : 2 ≤ r
  · rw [if_pos hr2] at hmul
    have hkey : (#R).choose r * ((T + 1) * #R * (#R - 1)) ≤
        (#R).choose r * (2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose r * ((T + 1) * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose r * (T + 1)) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
              (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (r - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            (#R * (#R - 1) * (#R - 2).choose (r - 2)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by ring
        _ = 2 * ((#R).choose r * r) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            ((#R).choose r * r * (r - 1)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by rw [← hc1, ← hc2 hr2]
        _ = _ := by ring
    have hle := Nat.le_of_mul_le_mul_left hkey hpos
    nlinarith
  · rw [if_neg hr2, zero_mul, add_zero] at hmul
    have hr_eq : r = 1 := by omega
    subst hr_eq
    have hkey : (#R).choose 1 * ((T + 1) * #R * (#R - 1)) ≤
        (#R).choose 1 * (2 * 1 * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          1 * (1 - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose 1 * ((T + 1) * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose 1 * (T + 1)) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (1 - 1) * (∑ w ∈ R, #(I.filter (G.Adj w)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (1 - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by ring
        _ = 2 * ((#R).choose 1 * 1) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by rw [← hc1]
        _ = _ := by simp; ring
    have hle := Nat.le_of_mul_le_mul_left hkey hpos
    nlinarith

/-- Sharp independent-set bound `5 * α(G) < 2 * n` (Razborov 2021, elementary all-finite-`n`
proof adapted from `@iskamag`'s merged `R2`). -/
theorem five_mul_indep_lt_two_mul_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I₀ : Set V) (hI₀ : G.IsIndepSet I₀) :
    5 * I₀.ncard < 2 * Fintype.card V := by
  classical
  by_contra hge
  push Not at hge
  set n := Fintype.card V
  set k := n / 2
  have hk_cond : ∀ S : Finset V, #S = k → 50 * (G.induce (S : Set V)).edgeSet.ncard > n ^ 2 := by
    intro S hS; apply hH (S : Set V); rw [Set.ncard_coe_finset, hS]; omega
  let indepSets : Finset (Finset V) :=
    Finset.univ.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hI₀_mem : I₀.toFinset ∈ indepSets := by
    simp only [indepSets, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
    intro x hx y hy hadj; exact hI₀ hx hy (G.ne_of_adj hadj) hadj
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image indepSets Finset.card ⟨I₀.toFinset, hI₀_mem⟩
  have hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := (Finset.mem_filter.mp hI_mem).2
  have hI_le : ∀ J : Finset V, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → #J ≤ #I :=
    fun J hJ => hI_max J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)
  set α := #I
  have h5a : 2 * n ≤ 5 * α := by
    have hcard : I₀.ncard = #I₀.toFinset := Set.ncard_eq_toFinset_card' I₀
    have hle : #I₀.toFinset ≤ α := hI_max I₀.toFinset hI₀_mem
    omega
  have hα_lt_k : α < k := by
    by_contra hka; push Not at hka
    obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq hka
    have hpos := hk_cond S hScard
    have hzero : 2 * (G.induce (S : Set V)).edgeSet.ncard = 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      apply Finset.sum_eq_zero; intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv; exact hI u (hSI hu) v (hSI hv)
    omega
  set r := k - α
  have hr1 : 1 ≤ r := by omega
  have hα_pos : 0 < α := by omega
  have h_gt_ar : ∀ S : Finset V, #S = k → α * r < 2 * (G.induce (S : Set V)).edgeSet.ncard := by
    intro S hS
    have h50 := hk_cond S hS
    have h50ar : 50 * (α * r) ≤ 2 * n ^ 2 := by
      have h2r : 2 * r + 2 * α ≤ n := by omega
      have h1 : (0 : ℤ) ≤ (5 * (α : ℤ) - 2 * n) * (10 * α - n) :=
        mul_nonneg (by omega) (by omega)
      zify; nlinarith
    omega
  let R₁ : Finset V := (Finset.univ \ I).filter (fun v => α < 2 * #(I.filter (G.Adj v)))
  let R₀ : Finset V := (Finset.univ \ I).filter (fun v => 2 * #(I.filter (G.Adj v)) ≤ α)
  have hR₁_indep : ∀ u ∈ R₁, ∀ v ∈ R₁, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hdisj : Disjoint (I.filter (G.Adj u)) (I.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]; intro x hxu hxv
      exact not_adj_of_cliqueFree_three hTF huv (Finset.mem_filter.mp hxv).2 (Finset.mem_filter.mp hxu).2
    have hunion : #(I.filter (G.Adj u)) + #(I.filter (G.Adj v)) ≤ #I := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    omega
  set m₁ := #R₁
  set m₀ := #R₀
  have hm₁_le : m₁ ≤ α := hI_le R₁ hR₁_indep
  have hdisj_IR₀ : Disjoint I R₀ := by
    rw [Finset.disjoint_left]; intro x hx hx0
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx0).1).2 hx
  have hdisj_IR₁ : Disjoint I R₁ := by
    rw [Finset.disjoint_left]; intro x hx hx1
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 hx
  have hdisj_R₁R₀ : Disjoint R₁ R₀ := by
    rw [Finset.disjoint_left]; intro x hx1 hx0
    have h1 := (Finset.mem_filter.mp hx1).2
    have h0 := (Finset.mem_filter.mp hx0).2; omega
  have hpart : α + m₁ + m₀ = n := by
    have hR : m₁ + m₀ = #(Finset.univ \ I) := by
      rw [← Finset.card_union_of_disjoint hdisj_R₁R₀]; congr 1; ext x
      simp only [R₁, R₀, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h : α < 2 * #(I.filter (G.Adj x))
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hsdiff : #(Finset.univ \ I) + α = n := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I), Finset.card_univ]
    omega
  set r₁ := k - m₁
  have hr_le_r₁ : r ≤ r₁ := by omega
  have hr_sum : r + r₁ ≤ m₀ := by omega
  let indepR₀ : Finset (Finset V) :=
    R₀.powerset.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image indepR₀ Finset.card ⟨∅, by simp [indepR₀]⟩
  have hJ_sub : J ⊆ R₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
  have hJ_indep : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := (Finset.mem_filter.mp hJ_mem).2
  set β := #J
  by_cases hβ : r ≤ β
  · obtain ⟨S, hSJ, hScard⟩ := Finset.exists_subset_card_eq hβ
    have hSR₀ : S ⊆ R₀ := hSJ.trans hJ_sub
    have hS_indep : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := fun x hx y hy => hJ_indep x (hSJ hx) y (hSJ hy)
    have hcard_IS : #(I ∪ S) = k := by
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right hSR₀), hScard]; omega
    have hgt := h_gt_ar (I ∪ S) hcard_IS
    rw [two_mul_induce_edgeSet_ncard, sum_adj_union_indep G (hdisj_IR₀.mono_right hSR₀) hI] at hgt
    have hSS : ∑ u ∈ S, #(S.filter (G.Adj u)) = 0 := by
      apply Finset.sum_eq_zero; intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv; exact hS_indep u hu v hv
    have hIS : 2 * ∑ w ∈ S, #(I.filter (G.Adj w)) ≤ r * α := by
      calc 2 * ∑ w ∈ S, #(I.filter (G.Adj w))
          = ∑ w ∈ S, 2 * #(I.filter (G.Adj w)) := Finset.mul_sum _ _ _
        _ ≤ ∑ _w ∈ S, α := Finset.sum_le_sum (fun w hw => (Finset.mem_filter.mp (hSR₀ hw)).2)
        _ = r * α := by rw [Finset.sum_const, hScard, smul_eq_mul]
    nlinarith
  · push Not at hβ
    have hβ_pos : 1 ≤ β := by
      have hm₀_pos : 0 < #R₀ := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hm₀_pos
      have hw_mem : ({w} : Finset V) ∈ indepR₀ := by
        simp only [indepR₀, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
          Finset.mem_singleton]
        refine ⟨hw, ?_⟩; rintro _ rfl _ rfl; exact G.loopless.irrefl _
      simpa using hJ_max {w} hw_mem
    have hr2 : 2 ≤ r := by omega
    have hm₀2 : 2 ≤ m₀ := by omega
    set e₁ := ∑ w ∈ R₀, #(I.filter (G.Adj w))
    set e₂ := ∑ w ∈ R₀, #(R₁.filter (G.Adj w))
    set d₀ := ∑ u ∈ R₀, #(R₀.filter (G.Adj u))
    have hF1 : e₁ + e₂ + d₀ ≤ m₀ * α := by
      have hsum : e₁ + e₂ + d₀ =
          ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w))) := by
        simp only [e₁, e₂, d₀, Finset.sum_add_distrib]
      rw [hsum]
      calc ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w)))
          ≤ ∑ _w ∈ R₀, α := by
            apply Finset.sum_le_sum; intro w _
            have hd1 : Disjoint (I.filter (G.Adj w)) (R₁.filter (G.Adj w)) :=
              hdisj_IR₁.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hd2 : Disjoint (I.filter (G.Adj w) ∪ R₁.filter (G.Adj w)) (R₀.filter (G.Adj w)) :=
              (Finset.disjoint_union_left.mpr ⟨hdisj_IR₀, hdisj_R₁R₀⟩).mono
                (Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _))
                (Finset.filter_subset _ _)
            rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
            have hsub : I.filter (G.Adj w) ∪ R₁.filter (G.Adj w) ∪ R₀.filter (G.Adj w) ⊆
                Finset.univ.filter (G.Adj w) := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> exact h
            exact (Finset.card_le_card hsub).trans (hI_le _ (filter_adj_indep hTF Finset.univ w))
        _ = m₀ * α := by rw [Finset.sum_const, smul_eq_mul]
    have hF2 : e₁ ≤ α * (r - 1) := by
      have hswap : e₁ = ∑ x ∈ I, #(R₀.filter (G.Adj x)) := by
        simp only [e₁, Finset.card_filter]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro w _; simp [G.adj_comm]
      rw [hswap]
      calc ∑ x ∈ I, #(R₀.filter (G.Adj x))
          ≤ ∑ _x ∈ I, (r - 1) := by
            apply Finset.sum_le_sum; intro x _
            have hmem : R₀.filter (G.Adj x) ∈ indepR₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
                filter_adj_indep hTF R₀ x⟩
            have hle := hJ_max _ hmem; omega
        _ = α * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hF3_raw : α * r * m₀ * (m₀ - 1) < 2 * r * (m₀ - 1) * e₁ + r * (r - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_IR₀ hI hr1 (by omega) hm₀2 ?_
      intro S hS; apply h_gt_ar (I ∪ S)
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right (Finset.mem_powersetCard.mp hS).1),
        (Finset.mem_powersetCard.mp hS).2]; omega
    have hF3 : α * m₀ * (m₀ - 1) < 2 * (m₀ - 1) * e₁ + (r - 1) * d₀ := by
      have hrpos : 0 < r := by omega
      nlinarith
    have hF4 : α * r * m₀ * (m₀ - 1) < 2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_R₁R₀ hR₁_indep (by omega) (by omega) hm₀2 ?_
      intro S hS; apply h_gt_ar (R₁ ∪ S)
      rw [Finset.card_union_of_disjoint (hdisj_R₁R₀.mono_right (Finset.mem_powersetCard.mp hS).1),
        (Finset.mem_powersetCard.mp hS).2]; omega
    have hA : (0 : ℤ) < (α : ℤ) := Nat.cast_pos.mpr hα_pos
    have hR : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
    have hRR1 : (r : ℤ) ≤ (r₁ : ℤ) := Nat.cast_le.mpr hr_le_r₁
    have hsumR : (r : ℤ) + (r₁ : ℤ) ≤ (m₀ : ℤ) := by exact_mod_cast hr_sum
    have hD0 : (0 : ℤ) ≤ (d₀ : ℤ) := Nat.cast_nonneg d₀
    have h1z : (e₁ : ℤ) + (e₂ : ℤ) + (d₀ : ℤ) ≤ (m₀ : ℤ) * (α : ℤ) := by exact_mod_cast hF1
    have h2z : (e₁ : ℤ) ≤ (α : ℤ) * ((r : ℤ) - 1) := by
      have : (e₁ : ℤ) ≤ ((α * (r - 1) : ℕ) : ℤ) := Nat.cast_le.mpr hF2
      rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this; simpa using this
    have h3z : (α : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
        2 * ((m₀ : ℤ) - 1) * (e₁ : ℤ) + ((r : ℤ) - 1) * (d₀ : ℤ) := by
      have : ((α * m₀ * (m₀ - 1) : ℕ) : ℤ) < ((2 * (m₀ - 1) * e₁ + (r - 1) * d₀ : ℕ) : ℤ) :=
        Nat.cast_lt.mpr hF3
      push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r by omega)] at this
      simpa using this
    have h4z : (α : ℤ) * (r : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
        2 * (r₁ : ℤ) * ((m₀ : ℤ) - 1) * (e₂ : ℤ) + (r₁ : ℤ) * ((r₁ : ℤ) - 1) * (d₀ : ℤ) := by
      have : ((α * r * m₀ * (m₀ - 1) : ℕ) : ℤ) <
          ((2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ : ℕ) : ℤ) := Nat.cast_lt.mpr hF4
      push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r₁ by omega)] at this
      simpa using this
    set A : ℤ := (α : ℤ); set M : ℤ := (m₀ : ℤ); set R : ℤ := (r : ℤ)
    set R1 : ℤ := (r₁ : ℤ); set E1 : ℤ := (e₁ : ℤ); set E2 : ℤ := (e₂ : ℤ); set D0 : ℤ := (d₀ : ℤ)
    have hM1 : 0 < M - 1 := by linarith
    have hMpos : 0 < M := by linarith
    have hR1pos : 0 < R1 := by linarith
    have hR1m : 0 < R - 1 := by linarith
    have hw1 : 0 < R1 * (M + R - 1) := mul_pos hR1pos (by linarith)
    have hc1 := mul_lt_mul_of_pos_left h3z hw1
    have hc2 := mul_lt_mul_of_pos_left h4z hR1m
    have hadd : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) <
        R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
        (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) := add_lt_add hc1 hc2
    have hnn1 : 0 ≤ 2 * (M - 1) * R1 * (R - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hR1m.le
    have hnn2 : 0 ≤ 2 * (M - 1) * R1 * M :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hMpos.le
    have hnn3 : 0 ≤ (R - 1) * R1 * D0 :=
      mul_nonneg (mul_nonneg hR1m.le hR1pos.le) hD0
    have hterm1 := mul_le_mul_of_nonneg_left h1z hnn1
    have hterm2 := mul_le_mul_of_nonneg_left h2z hnn2
    have hterm3 : (R - 1) * R1 * D0 * (R + R1 - M) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnn3 (by linarith)
    have hid : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
        (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) =
        2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) +
        2 * (M - 1) * R1 * M * E1 +
        (R - 1) * R1 * D0 * (R + R1 - M) := by ring
    have hrhs : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
        (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) ≤
        4 * A * M * (M - 1) * R1 * (R - 1) := by
      have hsum4 : 2 * (M - 1) * R1 * (R - 1) * (M * A) +
          2 * (M - 1) * R1 * M * (A * (R - 1)) = 4 * A * M * (M - 1) * R1 * (R - 1) := by ring
      linarith
    have hcore : 0 < R1 * (M - 3 * R + 3) + R * (R - 1) := by
      have hdecomp : R1 * (M - 3 * R + 3) + R * (R - 1) =
          (R1 - R) ^ 2 + R1 * (M - R - R1) + 2 * R + 3 * (R1 - R) := by ring
      have h1 : 0 ≤ (R1 - R) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ R1 * (M - R - R1) := mul_nonneg hR1pos.le (by linarith)
      linarith
    have hdiff_pos : 0 < A * M * (M - 1) * (R1 * (M - 3 * R + 3) + R * (R - 1)) :=
      mul_pos (mul_pos (mul_pos hA hMpos) hM1) hcore
    have hlhs : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) -
        4 * A * M * (M - 1) * R1 * (R - 1) =
        A * M * (M - 1) * (R1 * (M - 3 * R + 3) + R * (R - 1)) := by ring
    linarith

lemma deg_lt_two_fifths_of_alpha {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) (v : V) :
    5 * (G.neighborSet v).ncard < 2 * Fintype.card V := by
  apply hα (G.neighborSet v)
  intro x hx y hy _ hxy
  exact not_adj_of_cliqueFree_three hTF hx hxy hy

/- ## Section 5: Elementary small-order elimination (`12 ≤ n`) -/

private lemma ramsey_three_three {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (h6 : 6 ≤ Fintype.card V) :
    ∃ I : Finset V, #I = 3 ∧ ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w := by
  classical
  have hne : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨v, _⟩ := hne
  let Nv := (Finset.univ : Finset V).filter (G.Adj v)
  by_cases hN : 3 ≤ #Nv
  · obtain ⟨I, hIN, hI3⟩ := Finset.exists_subset_card_eq hN
    exact ⟨I, hI3, fun u hu w hw => filter_adj_indep hTF Finset.univ v u (hIN hu) w (hIN hw)⟩
  · let R := ((Finset.univ : Finset V).erase v) \ Nv
    have hR_card : 3 ≤ #R := by
      have hsub : Nv ⊆ (Finset.univ : Finset V).erase v := by
        intro x hx; exact Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hx).2).symm, Finset.mem_univ x⟩
      have h1 : #R + #Nv = #((Finset.univ : Finset V).erase v) :=
        Finset.card_sdiff_add_card_eq_card hsub
      have h2 : #((Finset.univ : Finset V).erase v) = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      omega
    obtain ⟨S, hSR, hS3⟩ := Finset.exists_subset_card_eq hR_card
    have hS_not_clique : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G.Adj x y := by
      by_contra hall; push Not at hall
      exact hTF S ⟨fun x hx y hy hxy => hall x hx y hy hxy, hS3⟩
    obtain ⟨x, hxS, y, hyS, hxy, hnxy⟩ := hS_not_clique
    have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hSR hxS)).1).1
    have hyv : y ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hSR hyS)).1).1
    have hnxv : ¬ G.Adj v x := fun h => (Finset.mem_sdiff.mp (hSR hxS)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    have hnyv : ¬ G.Adj v y := fun h => (Finset.mem_sdiff.mp (hSR hyS)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
    refine ⟨{v, x, y}, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hxy]
      · simp [hxv.symm, hyv.symm]
    · intro a ha b hb hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      all_goals first | exact G.loopless.irrefl _ hadj | exact hnxv hadj | exact hnxv hadj.symm |
        exact hnyv hadj | exact hnyv hadj.symm | exact hnxy hadj | exact hnxy hadj.symm

private lemma ramsey_three_four {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (h10 : 10 ≤ Fintype.card V) :
    ∃ I : Finset V, #I = 4 ∧ ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w := by
  classical
  have hne : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨v, _⟩ := hne
  let Nv := (Finset.univ : Finset V).filter (G.Adj v)
  by_cases hN : 4 ≤ #Nv
  · obtain ⟨I, hIN, hI4⟩ := Finset.exists_subset_card_eq hN
    exact ⟨I, hI4, fun u hu w hw => filter_adj_indep hTF Finset.univ v u (hIN hu) w (hIN hw)⟩
  · let R := ((Finset.univ : Finset V).erase v) \ Nv
    have hR_card : 6 ≤ #R := by
      have hsub : Nv ⊆ (Finset.univ : Finset V).erase v := by
        intro x hx; exact Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hx).2).symm, Finset.mem_univ x⟩
      have h1 : #R + #Nv = #((Finset.univ : Finset V).erase v) :=
        Finset.card_sdiff_add_card_eq_card hsub
      have h2 : #((Finset.univ : Finset V).erase v) = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      omega
    have hTF_R : (G.induce (R : Set V)).CliqueFree 3 := by
      intro S ⟨hScl, hS3⟩
      refine hTF (S.map (Function.Embedding.subtype (· ∈ (R : Set V)))) ⟨?_, by rw [Finset.card_map]; exact hS3⟩
      intro x hx y hy hxy
      simp only [Finset.coe_map, Set.mem_image, Function.Embedding.coe_subtype, Subtype.exists] at hx hy
      obtain ⟨a, haR, haS, rfl⟩ := hx; obtain ⟨b, hbR, hbS, rfl⟩ := hy
      exact hScl haS hbS (fun h => hxy (congrArg Subtype.val h))
    have hcard_R : 6 ≤ Fintype.card (R : Set V) := by
      have hEq : Fintype.card (R : Set V) = #R := by
        rw [Fintype.card_subtype]
        congr 1; ext x; simp
      omega
    obtain ⟨J, hJ3, hJind⟩ := ramsey_three_three (G.induce (R : Set V)) hTF_R hcard_R
    let I0 : Finset V := J.map (Function.Embedding.subtype (· ∈ (R : Set V)))
    have hvI0 : v ∉ I0 := by
      intro hv
      simp only [I0, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists] at hv
      obtain ⟨a, haR, _, rfl⟩ := hv
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp haR).1).1 rfl
    refine ⟨insert v I0, by rw [Finset.card_insert_of_notMem hvI0, Finset.card_map, hJ3], ?_⟩
    intro a ha b hb hadj
    simp only [Finset.mem_insert, I0, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists] at ha hb
    rcases ha with rfl | ⟨a', ha'R, ha'J, rfl⟩
    · rcases hb with rfl | ⟨b', hb'R, _, rfl⟩
      · exact G.loopless.irrefl _ hadj
      · exact (Finset.mem_sdiff.mp hb'R).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ b', hadj⟩)
    · rcases hb with rfl | ⟨b', hb'R, hb'J, rfl⟩
      · exact (Finset.mem_sdiff.mp ha'R).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ a', hadj.symm⟩)
      · exact hJind ⟨a', ha'R⟩ ha'J ⟨b', hb'R⟩ hb'J hadj

lemma twelve_le_card {V : Type} [Fintype V] (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    12 ≤ Fintype.card V := by
  classical
  have hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V :=
    fun I hI => five_mul_indep_lt_two_mul_card G hTF hH I hI
  have hdeg : ∀ v : V, 5 * (G.neighborSet v).ncard < 2 * Fintype.card V :=
    deg_lt_two_fifths_of_alpha G hTF hα
  set n := Fintype.card V with hn_def
  by_contra hlt
  push Not at hlt
  have hn_ge_3 : 3 ≤ n := by
    by_contra h2
    by_cases h1 : n ≤ 1
    · have h0 := hH ∅ (by simp only [Set.ncard_empty]; omega)
      rw [induce_empty_edgeSet_ncard] at h0
      simp at h0
    · have hn2 : n = 2 := by omega
      obtain ⟨v, _⟩ := Finset.card_pos.mp (show 0 < #(Finset.univ : Finset V) by rw [Finset.card_univ]; omega)
      obtain ⟨V', hV1, hV2⟩ := sparse_of_indep_ge_half G {v}
        (fun a ha b hb hadj => by
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hadj
          exact G.loopless.irrefl _ hadj)
        (by rw [Finset.card_singleton]; change n / 2 ≤ 1; omega)
      exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hn_ge_6 : 6 ≤ n := by
    by_contra h5
    obtain ⟨S, _, hS3⟩ := Finset.exists_subset_card_eq
      (show 3 ≤ #(Finset.univ : Finset V) by rw [Finset.card_univ]; omega)
    have hnotcl : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G.Adj x y := by
      by_contra hall; push Not at hall
      exact hTF S ⟨fun x hx y hy hxy => hall x hx y hy hxy, hS3⟩
    obtain ⟨x, _, y, _, hxy, hnxy⟩ := hnotcl
    have hind : G.IsIndepSet ({x, y} : Set V) := by
      intro a ha b hb _ hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      all_goals first | exact G.loopless.irrefl _ hab | exact hnxy hab | exact hnxy hab.symm
    have hcard2 : ({x, y} : Set V).ncard = 2 := Set.ncard_pair hxy
    have := hα {x, y} hind
    omega
  have hn_ge_8 : 8 ≤ n := by
    by_contra h7
    obtain ⟨I, hI3, hIind⟩ := ramsey_three_three G hTF (by omega)
    have hind : G.IsIndepSet (I : Set V) := fun x hx y hy _ => hIind x hx y hy
    have h := hα (I : Set V) hind
    rw [Set.ncard_coe_finset, hI3] at h
    omega
  have hn_ne_10 : n ≠ 10 := by
    intro h10
    obtain ⟨I, hI4, hIind⟩ := ramsey_three_four G hTF (by omega)
    have hind : G.IsIndepSet (I : Set V) := fun x hx y hy _ => hIind x hx y hy
    have h := hα (I : Set V) hind
    rw [Set.ncard_coe_finset, hI4] at h
    omega
  by_cases h11 : n = 11
  · obtain ⟨I, hI4, hIind⟩ := ramsey_three_four G hTF (by omega)
    let R := (Finset.univ : Finset V) \ I
    have hR7 : #R = 7 := by
      have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
      rw [Finset.card_univ] at hcard; change #R + #I = Fintype.card V at hcard; omega
    have hsum_deg : ∑ u ∈ R, #(I.filter (G.Adj u)) ≤ 16 := by
      have hswap : ∑ u ∈ R, #(I.filter (G.Adj u)) = ∑ x ∈ I, #(R.filter (G.Adj x)) := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro u _; simp [G.adj_comm]
      rw [hswap]
      calc ∑ x ∈ I, #(R.filter (G.Adj x))
          ≤ ∑ _x ∈ I, 4 := by
            apply Finset.sum_le_sum; intro x _
            have hd := hdeg x; rw [ncard_neighborSet_eq_card_filter] at hd
            have hle : #(R.filter (G.Adj x)) ≤ #((Finset.univ : Finset V).filter (G.Adj x)) :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ R))
            omega
        _ = 16 := by rw [Finset.sum_const, hI4, smul_eq_mul]
    have hex : ∃ u ∈ R, #(I.filter (G.Adj u)) ≤ 2 := by
      by_contra hall; push Not at hall
      have h21 : 21 ≤ ∑ u ∈ R, #(I.filter (G.Adj u)) := by
        calc 21 = ∑ _u ∈ R, 3 := by rw [Finset.sum_const, hR7, smul_eq_mul]
          _ ≤ ∑ u ∈ R, #(I.filter (G.Adj u)) := Finset.sum_le_sum (fun u hu => by have := hall u hu; omega)
      omega
    obtain ⟨u, huR, hu2⟩ := hex
    have huI : u ∉ I := (Finset.mem_sdiff.mp huR).2
    have hcard5 : #(insert u I) = 5 := by rw [Finset.card_insert_of_notMem huI, hI4]
    have h50 := hH ((insert u I : Finset V) : Set V) (by rw [Set.ncard_coe_finset, hcard5]; omega)
    have h2e := two_mul_induce_edgeSet_ncard G (insert u I)
    have hsum_ins : ∑ x ∈ insert u I, #((insert u I).filter (G.Adj x)) = 2 * #(I.filter (G.Adj u)) := by
      have hdisj : Disjoint I {u} := Finset.disjoint_singleton_right.mpr huI
      have heq : insert u I = I ∪ {u} := by ext z; simp
      rw [heq, sum_adj_union_indep G hdisj hIind]
      simp
    rw [h11] at h50
    omega
  · obtain ⟨I, hI3, hIind⟩ := ramsey_three_three G hTF (by omega)
    let R := (Finset.univ : Finset V) \ I
    have hR5 : 5 ≤ #R := by
      have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
      rw [Finset.card_univ] at hcard; change #R + #I = Fintype.card V at hcard; omega
    have hsum_deg : ∑ u ∈ R, #(I.filter (G.Adj u)) ≤ 9 := by
      have hswap : ∑ u ∈ R, #(I.filter (G.Adj u)) = ∑ x ∈ I, #(R.filter (G.Adj x)) := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro u _; simp [G.adj_comm]
      rw [hswap]
      calc ∑ x ∈ I, #(R.filter (G.Adj x))
          ≤ ∑ _x ∈ I, 3 := by
            apply Finset.sum_le_sum; intro x _
            have hd := hdeg x; rw [ncard_neighborSet_eq_card_filter] at hd
            have hle : #(R.filter (G.Adj x)) ≤ #((Finset.univ : Finset V).filter (G.Adj x)) :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ R))
            omega
        _ = 9 := by rw [Finset.sum_const, hI3, smul_eq_mul]
    have hex : ∃ u ∈ R, #(I.filter (G.Adj u)) ≤ 1 := by
      by_contra hall; push Not at hall
      have h10 : 10 ≤ ∑ u ∈ R, #(I.filter (G.Adj u)) := by
        calc 10 ≤ #R * 2 := by omega
          _ = ∑ _u ∈ R, 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ u ∈ R, #(I.filter (G.Adj u)) := Finset.sum_le_sum (fun u hu => by have := hall u hu; omega)
      omega
    obtain ⟨u, huR, hu1⟩ := hex
    have huI : u ∉ I := (Finset.mem_sdiff.mp huR).2
    have hcard4 : #(insert u I) = 4 := by rw [Finset.card_insert_of_notMem huI, hI3]
    have h50 := hH ((insert u I : Finset V) : Set V) (by rw [Set.ncard_coe_finset, hcard4]; omega)
    have h2e := two_mul_induce_edgeSet_ncard G (insert u I)
    have hsum_ins : ∑ x ∈ insert u I, #((insert u I).filter (G.Adj x)) = 2 * #(I.filter (G.Adj u)) := by
      have hdisj : Disjoint I {u} := Finset.disjoint_singleton_right.mpr huI
      have heq : insert u I = I ∪ {u} := by ext z; simp
      rw [heq, sum_adj_union_indep G hdisj hIind]
      simp
    nlinarith

/- ## Section 6: 3-colorable density floor (`G.Colorable 3 → 3 * n ^ 2 < 25 * e`) -/

private lemma color_class_quad_sum {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin k)) (w : Fin k → ℚ) :
    (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      ∑ i : Fin k, ∑ j : Fin k,
        w i * w j * ((∑ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i),
          #(((Finset.univ : Finset V).filter (fun v => c v = j)).filter (G.Adj u)) : ℕ) : ℚ) := by
  have hpart : ∀ (f : V → ℚ), ∑ u : V, f u =
      ∑ i : Fin k, ∑ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i), f u := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => c u) (t := (Finset.univ : Finset (Fin k)))
      (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  apply Finset.sum_congr rfl; intro i _
  have hinner : ∀ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i),
      (∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      ∑ j : Fin k, w i * w j * (#(((Finset.univ : Finset V).filter (fun v => c v = j)).filter (G.Adj u)) : ℚ) := by
    intro u hu
    have hcu : c u = i := (Finset.mem_filter.mp hu).2
    rw [hpart]
    apply Finset.sum_congr rfl; intro j _
    have hterm : (∑ v ∈ (Finset.univ : Finset V).filter (fun v => c v = j),
        if G.Adj u v then w (c u) * w (c v) else 0) =
        ∑ v ∈ ((Finset.univ : Finset V).filter (fun v => c v = j)).filter (G.Adj u), (w i * w j) := by
      symm; rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro v hv
      rw [hcu, (Finset.mem_filter.mp hv).2]
    rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [← Finset.mul_sum, Nat.cast_sum]

private lemma color_class_sum_weight {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (c : V → Fin k) (w : Fin k → ℚ) :
    (∑ v : V, w (c v)) =
      ∑ i : Fin k, w i * (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := (Finset.univ : Finset (Fin k)))
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl; intro i _
  have : ∑ v ∈ (Finset.univ : Finset V).filter (fun v => c v = i), w (c v) =
      ∑ _v ∈ (Finset.univ : Finset V).filter (fun v => c v = i), w i :=
    Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2])
  rw [this, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma color_class_edge_symm {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin k)) (i j : Fin k) :
    (∑ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i),
        #(((Finset.univ : Finset V).filter (fun v => c v = j)).filter (G.Adj u))) =
    (∑ u ∈ (Finset.univ : Finset V).filter (fun u => c u = j),
        #(((Finset.univ : Finset V).filter (fun v => c v = i)).filter (G.Adj u))) := by
  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro u _; simp [G.adj_comm]

private lemma color_class_edge_diag {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin k)) (i : Fin k) :
    (∑ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i),
        #(((Finset.univ : Finset V).filter (fun v => c v = i)).filter (G.Adj u))) = 0 := by
  apply Finset.sum_eq_zero; intro u hu
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv huv
  exact c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)

private lemma color_class_edge_total {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin k)) :
    (∑ i : Fin k, ∑ j : Fin k,
      (∑ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i),
        #(((Finset.univ : Finset V).filter (fun v => c v = j)).filter (G.Adj u)))) =
      2 * G.edgeSet.ncard := by
  rw [two_mul_edgeSet_ncard]
  have hpart : ∀ (f : V → ℕ), ∑ u : V, f u =
      ∑ i : Fin k, ∑ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i), f u := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => c u) (t := (Finset.univ : Finset (Fin k)))
      (fun _ _ => Finset.mem_univ _)]
  symm; rw [hpart]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  rw [ncard_neighborSet_eq_card_filter, Finset.card_filter, hpart]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.card_filter]

/-- Fast pair-weighting bound for any `k`-coloring (avoids `fin_cases` explosions). -/
private lemma color_pair_bound {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (c : G.Coloring (Fin k))
    (hn_pos : (0 : ℚ) < (Fintype.card V : ℚ))
    {i j : Fin k} (hij : i ≠ j)
    (hai : (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) < 1 / 2)
    (haj_pos : 0 < (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ))
    (hge : 1 / 2 ≤ (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ)) :
    (Fintype.card V : ℚ) ^ 2 *
      ((#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ)) <
    50 * (1 / 2 - (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ)) *
      ((∑ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i),
        #(((Finset.univ : Finset V).filter (fun v => c v = j)).filter (G.Adj u)) : ℕ) : ℚ) := by
  set n := Fintype.card V
  let C : Fin k → Finset V := fun t => (Finset.univ : Finset V).filter (fun v => c v = t)
  let a : Fin k → ℚ := fun t => (#(C t) : ℚ) / (n : ℚ)
  let E : Fin k → Fin k → ℚ := fun t1 t2 => ((∑ u ∈ C t1, #((C t2).filter (G.Adj u)) : ℕ) : ℚ)
  let r : ℚ := (1 / 2 - a i) / a j
  have hr0 : 0 ≤ r := div_nonneg (by linarith) haj_pos.le
  have hr1 : r ≤ 1 := (div_le_one haj_pos).mpr (by linarith)
  let w : Fin k → ℚ := fun t => if t = i then 1 else if t = j then r else 0
  have hw_box : ∀ v : V, 0 ≤ w (c v) ∧ w (c v) ≤ 1 := fun v => by
    dsimp [w]; split_ifs <;> constructor <;> linarith
  have haj_ne : a j ≠ 0 := ne_of_gt haj_pos
  have hw_sum : (n : ℚ) / 2 ≤ ∑ v : V, w (c v) := by
    rw [color_class_sum_weight (fun v => c v) w]
    change (n : ℚ) / 2 ≤ ∑ t : Fin k, w t * (#(C t) : ℚ)
    have hterm : ∀ t : Fin k, w t * (#(C t) : ℚ) =
        (if t = i then (#(C t) : ℚ) else 0) + (if t = j then r * (#(C t) : ℚ) else 0) := by
      intro t; dsimp [w]
      by_cases hti : t = i
      · subst hti; simp [hij]
      · by_cases htj : t = j
        · subst htj; simp [hti]
        · simp [hti, htj]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hCi : (#(C i) : ℚ) = a i * (n : ℚ) := (div_mul_cancel₀ (#(C i) : ℚ) hn_pos.ne').symm
    have hCj : (#(C j) : ℚ) = a j * (n : ℚ) := (div_mul_cancel₀ (#(C j) : ℚ) hn_pos.ne').symm
    rw [hCi, hCj]; dsimp [r]; field_simp [haj_ne]; linarith
  have hw_quad : (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      2 * r * E i j := by
    rw [color_class_quad_sum G c w]
    change (∑ t1 : Fin k, ∑ t2 : Fin k, w t1 * w t2 * E t1 t2) = 2 * r * E i j
    have hsym : E j i = E i j := by dsimp [E]; exact_mod_cast color_class_edge_symm G c j i
    have hdi : E i i = 0 := by dsimp [E]; exact_mod_cast color_class_edge_diag G c i
    have hdj : E j j = 0 := by dsimp [E]; exact_mod_cast color_class_edge_diag G c j
    have houter : ∀ t1 : Fin k, (∑ t2 : Fin k, w t1 * w t2 * E t1 t2) =
        (if t1 = i then r * E i j else 0) + (if t1 = j then r * E j i else 0) := by
      intro t1
      by_cases h1 : t1 = i
      · subst h1; simp only [↓reduceIte, hij, add_zero]
        have : ∀ t2 : Fin k, w t1 * w t2 * E t1 t2 = if t2 = j then r * E t1 t2 else 0 := by
          intro t2; dsimp [w]
          by_cases h2 : t2 = t1
          · subst h2; simp [hij, hdi]
          · by_cases h2j : t2 = j
            · subst h2j; simp [h2]
            · simp [h2, h2j]
        simp_rw [this]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · by_cases h1j : t1 = j
        · subst h1j; simp only [h1, ↓reduceIte, zero_add]
          have : ∀ t2 : Fin k, w t1 * w t2 * E t1 t2 = if t2 = i then r * E t1 t2 else 0 := by
            intro t2; dsimp [w]
            by_cases h2 : t2 = i
            · subst h2; simp [h1]
            · by_cases h2j : t2 = t1
              · subst h2j; simp [h2, hdj]
              · simp [h2, h2j]
          simp_rw [this]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · simp only [h1, h1j, ↓reduceIte, add_zero]
          apply Finset.sum_eq_zero; intro t2 _; dsimp [w]; simp [h1, h1j]
    simp_rw [houter, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsym]; ring
  have hgt : (n : ℚ) ^ 2 < 25 * (2 * r * E i j) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun v => w (c v)) hw_box hw_sum
      (by rw [hw_quad]; exact hle)
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hmul := mul_lt_mul_of_pos_right hgt haj_pos
  have hsimp : 25 * (2 * r * E i j) * a j = 50 * (1 / 2 - a i) * E i j := by
    dsimp [r]; field_simp [haj_ne]; ring
  linarith

/-- Fast triple-weighting bound for any `k`-coloring (avoids `fin_cases` explosions). -/
private lemma color_triple_bound {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (c : G.Coloring (Fin k))
    (hn_pos : (0 : ℚ) < (Fintype.card V : ℚ))
    {i j t : Fin k} (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (hat_pos : 0 < (#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ))
    (hle : (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ) ≤ 1 / 2)
    (hge : 1 / 2 ≤ (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ)) :
    (Fintype.card V : ℚ) ^ 2 *
      ((#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ)) <
    50 * (((#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ)) *
        ((∑ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i),
          #(((Finset.univ : Finset V).filter (fun v => c v = j)).filter (G.Adj u)) : ℕ) : ℚ) +
      (1 / 2 - (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) -
        (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ)) *
        (((∑ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i),
          #(((Finset.univ : Finset V).filter (fun v => c v = t)).filter (G.Adj u)) : ℕ) : ℚ) +
         ((∑ u ∈ (Finset.univ : Finset V).filter (fun u => c u = j),
          #(((Finset.univ : Finset V).filter (fun v => c v = t)).filter (G.Adj u)) : ℕ) : ℚ))) := by
  set n := Fintype.card V
  let C : Fin k → Finset V := fun p => (Finset.univ : Finset V).filter (fun v => c v = p)
  let a : Fin k → ℚ := fun p => (#(C p) : ℚ) / (n : ℚ)
  let E : Fin k → Fin k → ℚ := fun p1 p2 => ((∑ u ∈ C p1, #((C p2).filter (G.Adj u)) : ℕ) : ℚ)
  let r : ℚ := (1 / 2 - a i - a j) / a t
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hat_pos.le
  have hr1 : r ≤ 1 := (div_le_one hat_pos).mpr (by linarith)
  let w : Fin k → ℚ := fun p => if p = i ∨ p = j then 1 else if p = t then r else 0
  have hw_box : ∀ v : V, 0 ≤ w (c v) ∧ w (c v) ≤ 1 := fun v => by
    dsimp [w]; split_ifs <;> constructor <;> linarith
  have hat_ne : a t ≠ 0 := ne_of_gt hat_pos
  have hw_sum : (n : ℚ) / 2 ≤ ∑ v : V, w (c v) := by
    rw [color_class_sum_weight (fun v => c v) w]
    change (n : ℚ) / 2 ≤ ∑ p : Fin k, w p * (#(C p) : ℚ)
    have hterm : ∀ p : Fin k, w p * (#(C p) : ℚ) =
        (if p = i then (#(C p) : ℚ) else 0) + (if p = j then (#(C p) : ℚ) else 0) +
        (if p = t then r * (#(C p) : ℚ) else 0) := by
      intro p; dsimp [w]
      by_cases hpi : p = i
      · subst hpi; simp [hij, hit]
      · by_cases hpj : p = j
        · subst hpj; simp [hpi, hjt]
        · by_cases hpt : p = t
          · subst hpt; simp [hpi, hpj]
          · simp [hpi, hpj, hpt]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hCi : (#(C i) : ℚ) = a i * (n : ℚ) := (div_mul_cancel₀ (#(C i) : ℚ) hn_pos.ne').symm
    have hCj : (#(C j) : ℚ) = a j * (n : ℚ) := (div_mul_cancel₀ (#(C j) : ℚ) hn_pos.ne').symm
    have hCt : (#(C t) : ℚ) = a t * (n : ℚ) := (div_mul_cancel₀ (#(C t) : ℚ) hn_pos.ne').symm
    rw [hCi, hCj, hCt]; dsimp [r]; field_simp [hat_ne]; linarith
  have hw_quad : (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      2 * (E i j + r * (E i t + E j t)) := by
    rw [color_class_quad_sum G c w]
    change (∑ p1 : Fin k, ∑ p2 : Fin k, w p1 * w p2 * E p1 p2) = 2 * (E i j + r * (E i t + E j t))
    have hsym : ∀ p q : Fin k, E p q = E q p := fun p q => by
      dsimp [E]; exact_mod_cast color_class_edge_symm G c p q
    have hdiag : ∀ p : Fin k, E p p = 0 := fun p => by
      dsimp [E]; exact_mod_cast color_class_edge_diag G c p
    have houter : ∀ p1 : Fin k, (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
        (if p1 = i then E i j + r * E i t else 0) +
        (if p1 = j then E j i + r * E j t else 0) +
        (if p1 = t then r * E t i + r * E t j else 0) := by
      intro p1
      have hsub : ∀ c1 : ℚ, w p1 = c1 →
          (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
          c1 * (E p1 i + E p1 j + r * E p1 t) := by
        intro c1 hc1
        have h2 : ∀ p2 : Fin k, w p1 * w p2 * E p1 p2 =
            (if p2 = i then c1 * E p1 p2 else 0) + (if p2 = j then c1 * E p1 p2 else 0) +
            (if p2 = t then c1 * r * E p1 p2 else 0) := by
          intro p2; rw [hc1]; dsimp [w]
          by_cases h2i : p2 = i
          · subst h2i; simp [hij, hit]
          · by_cases h2j : p2 = j
            · subst h2j; simp [h2i, hjt]
            · by_cases h2t : p2 = t
              · subst h2t; simp [h2i, h2j]
              · simp [h2i, h2j, h2t]
        simp_rw [h2, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      by_cases h1i : p1 = i
      · subst h1i
        rw [hsub 1 (by dsimp [w]; simp), hdiag p1]
        simp [hij, hit]
      · by_cases h1j : p1 = j
        · subst h1j
          rw [hsub 1 (by dsimp [w]; simp), hdiag p1]
          simp [h1i, hjt]
        · by_cases h1t : p1 = t
          · subst h1t
            rw [hsub r (by dsimp [w]; simp [h1i, h1j]), hdiag p1]
            simp [h1i, h1j]; ring
          · rw [hsub 0 (by dsimp [w]; simp [h1i, h1j, h1t])]
            simp [h1i, h1j, h1t]
    simp_rw [houter, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsym j i, hsym t i, hsym t j]; ring
  have hgt : (n : ℚ) ^ 2 < 25 * (2 * (E i j + r * (E i t + E j t))) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun v => w (c v)) hw_box hw_sum
      (by rw [hw_quad]; exact hle)
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hmul := mul_lt_mul_of_pos_right hgt hat_pos
  have hsimp : 25 * (2 * (E i j + r * (E i t + E j t))) * a t =
      50 * (a t * E i j + (1 / 2 - a i - a j) * (E i t + E j t)) := by
    dsimp [r]; field_simp [hat_ne]; ring
  linarith

/-- Every 3-colorable graph on `n` vertices with `25 * e ≤ 3 * n ^ 2` (`e ≤ 0.12 n ^ 2`)
has a sparse half. -/
theorem three_colorable_density_floor {V : Type} [Fintype V] (G : SimpleGraph V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (h3 : G.Colorable 3) :
    3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard := by
  classical
  obtain ⟨c⟩ := h3
  set n := Fintype.card V
  have hn_pos : (0 : ℚ) < (n : ℚ) := by
    have : 0 < n := by
      by_contra h0
      have hbad := hH ∅ (by simp only [Set.ncard_empty]; omega)
      rw [induce_empty_edgeSet_ncard] at hbad; simp at hbad
    exact_mod_cast this
  let C : Fin 3 → Finset V := fun i => (Finset.univ : Finset V).filter (fun v => c v = i)
  let a : Fin 3 → ℚ := fun i => (#(C i) : ℚ) / (n : ℚ)
  let E : Fin 3 → Fin 3 → ℚ := fun i j => ((∑ u ∈ C i, #((C j).filter (G.Adj u)) : ℕ) : ℚ)
  have hsum_a : a 0 + a 1 + a 2 = 1 := by
    have hcard : #(C 0) + #(C 1) + #(C 2) = n := by
      have h := color_class_sum_weight (fun v => c v) (fun _ => (1 : ℚ))
      simp only [Fin.sum_univ_three, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at h
      have : ((#(C 0) + #(C 1) + #(C 2) : ℕ) : ℚ) = (n : ℚ) := by push_cast; linarith
      exact_mod_cast this
    dsimp [a]; field_simp [hn_pos.ne']
    have : (#(C 0) : ℚ) + (#(C 1) : ℚ) + (#(C 2) : ℚ) = (n : ℚ) := by exact_mod_cast hcard
    linarith
  have ha_lt_half : ∀ i : Fin 3, a i < 1 / 2 := by
    intro i; by_contra hge; push Not at hge
    have hcard : n / 2 ≤ #(C i) := by
      have h2 : (n : ℚ) ≤ 2 * (#(C i) : ℚ) := by
        dsimp [a] at hge; rw [le_div_iff₀ hn_pos] at hge; linarith
      have h2n : n ≤ 2 * #(C i) := by exact_mod_cast h2
      omega
    obtain ⟨V', hV1, hV2⟩ := sparse_of_indep_ge_half G (C i)
      (fun u hu v hv huv => c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
      hcard
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have ha0_pos : 0 < a 0 := by linarith [ha_lt_half 1, ha_lt_half 2]
  have ha1_pos : 0 < a 1 := by linarith [ha_lt_half 0, ha_lt_half 2]
  have ha2_pos : 0 < a 2 := by linarith [ha_lt_half 0, ha_lt_half 1]
  have hE_symm : ∀ i j : Fin 3, E i j = E j i := fun i j => by
    dsimp [E]; exact_mod_cast color_class_edge_symm G c i j
  have hE_diag : ∀ i : Fin 3, E i i = 0 := fun i => by
    dsimp [E]; exact_mod_cast color_class_edge_diag G c i
  let x0 : ℚ := 1 / 2 - a 0; let x1 : ℚ := 1 / 2 - a 1; let x2 : ℚ := 1 / 2 - a 2
  have hx0 : 0 < x0 := by dsimp [x0]; linarith [ha_lt_half 0]
  have hx1 : 0 < x1 := by dsimp [x1]; linarith [ha_lt_half 1]
  have hx2 : 0 < x2 := by dsimp [x2]; linarith [ha_lt_half 2]
  have hdiv_step : ∀ {p q r : ℚ}, 0 < q → (n : ℚ) ^ 2 * p < 50 * q * r →
      (n : ℚ) ^ 2 * (p / q) < 50 * r := by
    intro p q r hq hlt
    have h1 : (n : ℚ) ^ 2 * p / q < 50 * r := (div_lt_iff₀ hq).mpr (by linarith)
    linarith [mul_div_assoc ((n : ℚ) ^ 2) p q]
  have hE01 : (n : ℚ) ^ 2 * (1 + (x2 / x0 + x2 / x1) / 2) < 50 * E 0 1 := by
    have h1 := hdiv_step hx0 (color_pair_bound G hH c hn_pos (show (0 : Fin 3) ≠ 1 by decide)
      (ha_lt_half 0) ha1_pos (by linarith [ha_lt_half 2]))
    have h2 := hdiv_step hx1 (color_pair_bound G hH c hn_pos (show (1 : Fin 3) ≠ 0 by decide)
      (ha_lt_half 1) ha0_pos (by linarith [ha_lt_half 2]))
    change (n : ℚ) ^ 2 * (a 1 / x0) < 50 * E 0 1 at h1
    change (n : ℚ) ^ 2 * (a 0 / x1) < 50 * E 1 0 at h2
    rw [hE_symm 1 0] at h2
    have ha1 : a 1 = x0 + x2 := by dsimp [x0, x2]; linarith
    have ha0 : a 0 = x1 + x2 := by dsimp [x1, x2]; linarith
    have hid : a 1 / x0 + a 0 / x1 = 2 + x2 / x0 + x2 / x1 := by
      rw [ha1, ha0]; field_simp [hx0.ne', hx1.ne']; ring
    have hsum : (n : ℚ) ^ 2 * (a 1 / x0 + a 0 / x1) < 100 * E 0 1 := by linarith
    rw [hid] at hsum; linarith
  have hE02 : (n : ℚ) ^ 2 * (1 + (x1 / x0 + x1 / x2) / 2) < 50 * E 0 2 := by
    have h1 := hdiv_step hx0 (color_pair_bound G hH c hn_pos (show (0 : Fin 3) ≠ 2 by decide)
      (ha_lt_half 0) ha2_pos (by linarith [ha_lt_half 1]))
    have h2 := hdiv_step hx2 (color_pair_bound G hH c hn_pos (show (2 : Fin 3) ≠ 0 by decide)
      (ha_lt_half 2) ha0_pos (by linarith [ha_lt_half 1]))
    change (n : ℚ) ^ 2 * (a 2 / x0) < 50 * E 0 2 at h1
    change (n : ℚ) ^ 2 * (a 0 / x2) < 50 * E 2 0 at h2
    rw [hE_symm 2 0] at h2
    have ha2 : a 2 = x0 + x1 := by dsimp [x0, x1]; linarith
    have ha0 : a 0 = x2 + x1 := by dsimp [x1, x2]; linarith
    have hid : a 2 / x0 + a 0 / x2 = 2 + x1 / x0 + x1 / x2 := by
      rw [ha2, ha0]; field_simp [hx0.ne', hx2.ne']; ring
    have hsum : (n : ℚ) ^ 2 * (a 2 / x0 + a 0 / x2) < 100 * E 0 2 := by linarith
    rw [hid] at hsum; linarith
  have hE12 : (n : ℚ) ^ 2 * (1 + (x0 / x1 + x0 / x2) / 2) < 50 * E 1 2 := by
    have h1 := hdiv_step hx1 (color_pair_bound G hH c hn_pos (show (1 : Fin 3) ≠ 2 by decide)
      (ha_lt_half 1) ha2_pos (by linarith [ha_lt_half 0]))
    have h2 := hdiv_step hx2 (color_pair_bound G hH c hn_pos (show (2 : Fin 3) ≠ 1 by decide)
      (ha_lt_half 2) ha1_pos (by linarith [ha_lt_half 0]))
    change (n : ℚ) ^ 2 * (a 2 / x1) < 50 * E 1 2 at h1
    change (n : ℚ) ^ 2 * (a 1 / x2) < 50 * E 2 1 at h2
    rw [hE_symm 2 1] at h2
    have ha2 : a 2 = x1 + x0 := by dsimp [x0, x1]; linarith
    have ha1 : a 1 = x2 + x0 := by dsimp [x0, x2]; linarith
    have hid : a 2 / x1 + a 1 / x2 = 2 + x0 / x1 + x0 / x2 := by
      rw [ha2, ha1]; field_simp [hx1.ne', hx2.ne']; ring
    have hsum : (n : ℚ) ^ 2 * (a 2 / x1 + a 1 / x2) < 100 * E 1 2 := by linarith
    rw [hid] at hsum; linarith
  have ham : ∀ u v : ℚ, 0 < u → 0 < v → 2 ≤ u / v + v / u := by
    intro u v hu hv
    have hsub : 0 ≤ u / v + v / u - 2 := by
      rw [show u / v + v / u - 2 = (u - v) ^ 2 / (u * v) by field_simp [hu.ne', hv.ne']; ring]
      positivity
    linarith
  have hge6 : (6 : ℚ) ≤ (1 + (x2 / x0 + x2 / x1) / 2) + (1 + (x1 / x0 + x1 / x2) / 2) +
      (1 + (x0 / x1 + x0 / x2) / 2) := by
    linarith [ham x0 x1 hx0 hx1, ham x1 x2 hx1 hx2, ham x0 x2 hx0 hx2]
  have htotE : E 0 1 + E 0 2 + E 1 2 = (G.edgeSet.ncard : ℚ) := by
    have ht := color_class_edge_total G c
    have htq : (∑ i : Fin 3, ∑ j : Fin 3, E i j) = 2 * (G.edgeSet.ncard : ℚ) := by
      dsimp [E]; exact_mod_cast ht
    simp only [Fin.sum_univ_three] at htq
    rw [hE_diag 0, hE_diag 1, hE_diag 2, hE_symm 1 0, hE_symm 2 0, hE_symm 2 1] at htq
    linarith
  have hq : 6 * (n : ℚ) ^ 2 < 50 * (G.edgeSet.ncard : ℚ) := by
    have hnn : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
    nlinarith [hE01, hE02, hE12, hge6, htotE]
  have hq3 : ((3 * n ^ 2 : ℕ) : ℚ) < ((25 * G.edgeSet.ncard : ℕ) : ℚ) := by
    push_cast; linarith
  exact_mod_cast hq3

/- ## Section 7: Brand-new 4-colorable density floor (`G.Colorable 4 → n ^ 2 < 9 * e`) -/

private lemma titu_three {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    9 / (x + y + z) ≤ 1 / x + 1 / y + 1 / z := by
  have hsum : 0 < x + y + z := by linarith
  rw [div_le_iff₀ hsum]
  have hid : (1 / x + 1 / y + 1 / z) * (x + y + z) - 9 =
      (x - y) ^ 2 / (x * y) + (y - z) ^ 2 / (y * z) + (z - x) ^ 2 / (z * x) := by
    field_simp [hx.ne', hy.ne', hz.ne']; ring
  have hnn : 0 ≤ (x - y) ^ 2 / (x * y) + (y - z) ^ 2 / (y * z) + (z - x) ^ 2 / (z * x) := by
    positivity
  linarith

private lemma four_col_alg_A {N Etot a0 a1 a2 a3 E01 E02 E03 E12 E13 E23 : ℚ}
    (hEtot : E01 + E02 + E03 + E12 + E13 + E23 = Etot) (hEtot_nn : 0 ≤ Etot)
    (hsum : a0 + a1 + a2 + a3 = 1) (ha3 : 0 < a3)
    (h0lt : a0 < 1 / 2) (h1lt : a1 < 1 / 2) (h2lt : a2 < 1 / 2) (h3lt : a3 < 1 / 2)
    (h4A : 1 / 2 ≤ a1 + a2)
    (ht01 : N ^ 2 * a1 < 50 * (a1 * E03 + (1 / 2 - a0 - a3) * (E01 + E13)))
    (ht02 : N ^ 2 * a2 < 50 * (a2 * E03 + (1 / 2 - a0 - a3) * (E02 + E23)))
    (ht10 : N ^ 2 * a0 < 50 * (a0 * E13 + (1 / 2 - a1 - a3) * (E01 + E03)))
    (ht12 : N ^ 2 * a2 < 50 * (a2 * E13 + (1 / 2 - a1 - a3) * (E12 + E23)))
    (ht20 : N ^ 2 * a0 < 50 * (a0 * E23 + (1 / 2 - a2 - a3) * (E02 + E03)))
    (ht21 : N ^ 2 * a1 < 50 * (a1 * E23 + (1 / 2 - a2 - a3) * (E12 + E13)))
    (hp01_1 : N ^ 2 * (a1 / (1 / 2 - a0)) < 50 * E01)
    (hp01_2 : N ^ 2 * (a0 / (1 / 2 - a1)) < 50 * E01)
    (hp02_1 : N ^ 2 * (a2 / (1 / 2 - a0)) < 50 * E02)
    (hp02_2 : N ^ 2 * (a0 / (1 / 2 - a2)) < 50 * E02)
    (hp12_1 : N ^ 2 * (a2 / (1 / 2 - a1)) < 50 * E12)
    (hp12_2 : N ^ 2 * (a1 / (1 / 2 - a2)) < 50 * E12)
    (hpos01 : 0 < a0 + a1) (hpos02 : 0 < a0 + a2) (hpos12 : 0 < a1 + a2) (ha0 : 0 < a0) :
    N ^ 2 < 9 * Etot := by
  have ha0_eq : a0 = 1 - a1 - a2 - a3 := by linarith only [hsum]
  have htri_sum : 2 * (1 - a3) * N ^ 2 <
      50 * ((1 - 2 * a3) * (E03 + E13 + E23) +
        (a2 - a3) * E01 + (a1 - a3) * E02 + (a0 - a3) * E12) := by
    have hL : N ^ 2 * a1 + N ^ 2 * a2 + N ^ 2 * a0 + N ^ 2 * a2 + N ^ 2 * a0 + N ^ 2 * a1 =
        2 * (1 - a3) * N ^ 2 := by rw [ha0_eq]; ring
    have hR : (a1 * E03 + (1 / 2 - a0 - a3) * (E01 + E13)) +
        (a2 * E03 + (1 / 2 - a0 - a3) * (E02 + E23)) +
        (a0 * E13 + (1 / 2 - a1 - a3) * (E01 + E03)) +
        (a2 * E13 + (1 / 2 - a1 - a3) * (E12 + E23)) +
        (a0 * E23 + (1 / 2 - a2 - a3) * (E02 + E03)) +
        (a1 * E23 + (1 / 2 - a2 - a3) * (E12 + E13)) =
        (1 - 2 * a3) * (E03 + E13 + E23) +
        (a2 - a3) * E01 + (a1 - a3) * E02 + (a0 - a3) * E12 := by rw [ha0_eq]; ring
    linarith only [ht01, ht02, ht10, ht12, ht20, ht21, hL, hR]
  let x0 : ℚ := 1 / 2 - a0; let x1 : ℚ := 1 / 2 - a1; let x2 : ℚ := 1 / 2 - a2
  have hx0 : 0 < x0 := by dsimp [x0]; linarith only [h0lt]
  have hx1 : 0 < x1 := by dsimp [x1]; linarith only [h1lt]
  have hx2 : 0 < x2 := by dsimp [x2]; linarith only [h2lt]
  have hp01 : N ^ 2 * ((a0 + a1) * (a1 / x0 + a0 / x1) / 2) < 50 * ((a0 + a1) * E01) := by
    nlinarith only [hp01_1, hp01_2, hpos01]
  have hp02 : N ^ 2 * ((a0 + a2) * (a2 / x0 + a0 / x2) / 2) < 50 * ((a0 + a2) * E02) := by
    nlinarith only [hp02_1, hp02_2, hpos02]
  have hp12 : N ^ 2 * ((a1 + a2) * (a2 / x1 + a1 / x2) / 2) < 50 * ((a1 + a2) * E12) := by
    nlinarith only [hp12_1, hp12_2, hpos12]
  let s : ℚ := a0 + a1 + a2
  have hs_eq : s = 1 - a3 := by dsimp [s]; linarith only [hsum]
  have hs_ge : (1 / 2 : ℚ) ≤ s := by dsimp [s]; linarith only [h4A, ha0]
  have hcomb : N ^ 2 * (2 * s +
      ((a0 + a1) * (a1 / x0 + a0 / x1) / 2 +
       (a0 + a2) * (a2 / x0 + a0 / x2) / 2 +
       (a1 + a2) * (a2 / x1 + a1 / x2) / 2)) <
      50 * (1 - 2 * a3) * Etot := by
    have hR : ((1 - 2 * a3) * (E03 + E13 + E23) +
        (a2 - a3) * E01 + (a1 - a3) * E02 + (a0 - a3) * E12) +
        (a0 + a1) * E01 + (a0 + a2) * E02 + (a1 + a2) * E12 =
        (1 - 2 * a3) * (E01 + E02 + E03 + E12 + E13 + E23) := by rw [ha0_eq]; ring
    have hL : N ^ 2 * (2 * s +
        ((a0 + a1) * (a1 / x0 + a0 / x1) / 2 +
         (a0 + a2) * (a2 / x0 + a0 / x2) / 2 +
         (a1 + a2) * (a2 / x1 + a1 / x2) / 2)) =
        2 * (1 - a3) * N ^ 2 +
        N ^ 2 * ((a0 + a1) * (a1 / x0 + a0 / x1) / 2) +
        N ^ 2 * ((a0 + a2) * (a2 / x0 + a0 / x2) / 2) +
        N ^ 2 * ((a1 + a2) * (a2 / x1 + a1 / x2) / 2) := by rw [hs_eq]; ring
    rw [← hEtot, hL]; linarith only [htri_sum, hp01, hp02, hp12, hR]
  have hN0 : (s ^ 2 - a0 ^ 2) / 4 ≤ ((a0 + a1) * a1 + (a0 + a2) * a2) / 2 := by
    dsimp [s]; nlinarith only [sq_nonneg (a1 - a2)]
  have hN1 : (s ^ 2 - a1 ^ 2) / 4 ≤ ((a0 + a1) * a0 + (a1 + a2) * a2) / 2 := by
    dsimp [s]; nlinarith only [sq_nonneg (a0 - a2)]
  have hN2 : (s ^ 2 - a2 ^ 2) / 4 ≤ ((a0 + a2) * a0 + (a1 + a2) * a1) / 2 := by
    dsimp [s]; nlinarith only [sq_nonneg (a0 - a1)]
  have hSp_ge : ((s ^ 2 - a0 ^ 2) / x0 + (s ^ 2 - a1 ^ 2) / x1 + (s ^ 2 - a2 ^ 2) / x2) / 4 ≤
      (a0 + a1) * (a1 / x0 + a0 / x1) / 2 +
      (a0 + a2) * (a2 / x0 + a0 / x2) / 2 +
      (a1 + a2) * (a2 / x1 + a1 / x2) / 2 := by
    have h0 := div_le_div_of_nonneg_right hN0 hx0.le
    have h1 := div_le_div_of_nonneg_right hN1 hx1.le
    have h2 := div_le_div_of_nonneg_right hN2 hx2.le
    have hid : ((a0 + a1) * a1 + (a0 + a2) * a2) / 2 / x0 +
        ((a0 + a1) * a0 + (a1 + a2) * a2) / 2 / x1 +
        ((a0 + a2) * a0 + (a1 + a2) * a1) / 2 / x2 =
        (a0 + a1) * (a1 / x0 + a0 / x1) / 2 +
        (a0 + a2) * (a2 / x0 + a0 / x2) / 2 +
        (a1 + a2) * (a2 / x1 + a1 / x2) / 2 := by
      field_simp [hx0.ne', hx1.ne', hx2.ne']; ring
    have hdiv4 : ∀ u v : ℚ, u / 4 / v = (u / v) / 4 := fun _ _ => by ring
    rw [hdiv4] at h0 h1 h2
    linarith only [h0, h1, h2, hid]
  have hdecomp : ∀ t x : ℚ, x = 1 / 2 - t → 0 < x →
      (s ^ 2 - t ^ 2) / x = (t + 1 / 2) + (s ^ 2 - 1 / 4) / x := by
    intro t x hxt hx
    rw [div_eq_iff hx.ne', add_mul, div_mul_cancel₀ _ hx.ne', hxt]; ring
  have htitu := titu_three hx0 hx1 hx2
  have hxs : x0 + x1 + x2 = 1 / 2 + a3 := by dsimp [x0, x1, x2]; linarith only [hsum]
  have hxsum_pos : 0 < 1 / 2 + a3 := by linarith only [ha3]
  have hs2_ge : 0 ≤ s ^ 2 - 1 / 4 := by nlinarith only [hs_ge]
  have hSp_titu : 2 * s ^ 2 / (1 / 2 + a3) ≤
      ((s ^ 2 - a0 ^ 2) / x0 + (s ^ 2 - a1 ^ 2) / x1 + (s ^ 2 - a2 ^ 2) / x2) / 4 := by
    rw [hdecomp a0 x0 rfl hx0, hdecomp a1 x1 rfl hx1, hdecomp a2 x2 rfl hx2]
    have hmul_titu : (s ^ 2 - 1 / 4) * (9 / (1 / 2 + a3)) ≤
        (s ^ 2 - 1 / 4) * (1 / x0 + 1 / x1 + 1 / x2) := by
      rw [← hxs]; exact mul_le_mul_of_nonneg_left htitu hs2_ge
    have hstep1 : (s + 3 / 2 + (s ^ 2 - 1 / 4) * (9 / (1 / 2 + a3))) / 4 ≤
        ((a0 + 1 / 2 + (s ^ 2 - 1 / 4) / x0) + (a1 + 1 / 2 + (s ^ 2 - 1 / 4) / x1) +
         (a2 + 1 / 2 + (s ^ 2 - 1 / 4) / x2)) / 4 := by
      have : (s ^ 2 - 1 / 4) / x0 + (s ^ 2 - 1 / 4) / x1 + (s ^ 2 - 1 / 4) / x2 =
          (s ^ 2 - 1 / 4) * (1 / x0 + 1 / x1 + 1 / x2) := by ring
      have hs_def : s = a0 + a1 + a2 := rfl
      linarith only [hmul_titu, this, hs_def]
    have hid2 : (s + 3 / 2 + (s ^ 2 - 1 / 4) * (9 / (1 / 2 + a3))) / 4 =
        2 * s ^ 2 / (1 / 2 + a3) := by
      rw [hs_eq]; field_simp [hxsum_pos.ne']; ring
    linarith only [hstep1, hid2]
  have h3s : 3 * (1 - a3) / (1 / 2 + a3) ≤ 2 * s + 2 * s ^ 2 / (1 / 2 + a3) := by
    rw [hs_eq]; field_simp [hxsum_pos.ne']; nlinarith only [ha3]
  have hquad_a3 : 50 * (1 / 2 + a3) * (1 - 2 * a3) < 27 * (1 - a3) := by
    nlinarith only [sq_nonneg (20 * a3 - 27 / 10)]
  have hmain_lt : N ^ 2 * (3 * (1 - a3) / (1 / 2 + a3)) < 50 * (1 - 2 * a3) * Etot := by
    have hnn : (0 : ℚ) ≤ N ^ 2 := sq_nonneg _
    nlinarith only [hcomb, hSp_ge, hSp_titu, h3s, hnn]
  have hmul_den := mul_lt_mul_of_pos_right hmain_lt hxsum_pos
  have hcancel : N ^ 2 * (3 * (1 - a3) / (1 / 2 + a3)) * (1 / 2 + a3) =
      N ^ 2 * (3 * (1 - a3)) := by field_simp [hxsum_pos.ne']
  rw [hcancel] at hmul_den
  have h1m : 0 < 1 - a3 := by linarith only [h3lt]
  have hstep : 50 * (1 - 2 * a3) * Etot * (1 / 2 + a3) ≤ 27 * (1 - a3) * Etot := by
    have : 50 * (1 - 2 * a3) * Etot * (1 / 2 + a3) =
        (50 * (1 / 2 + a3) * (1 - 2 * a3)) * Etot := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hquad_a3.le hEtot_nn
  have hlt3 : N ^ 2 * (3 * (1 - a3)) < (9 * Etot) * (3 * (1 - a3)) := by
    linarith only [hmul_den, hstep]
  exact lt_of_mul_lt_mul_right hlt3 (by linarith only [h1m])

private lemma four_col_alg_B {N Etot a0 a1 a2 a3 E01 E02 E03 E12 E13 E23 : ℚ}
    (hN : 0 < N) (hEtot : E01 + E02 + E03 + E12 + E13 + E23 = Etot)
    (hsum : a0 + a1 + a2 + a3 = 1) (ha0 : 0 < a0) (h0lt : a0 < 1 / 2)
    (hp01 : N ^ 2 * a1 < 50 * (1 / 2 - a0) * E01)
    (hp02 : N ^ 2 * a2 < 50 * (1 / 2 - a0) * E02)
    (hp03 : N ^ 2 * a3 < 50 * (1 / 2 - a0) * E03)
    (ht3 : N ^ 2 * a3 < 50 * (a3 * E12 + (1 / 2 - a1 - a2) * (E13 + E23)))
    (ht2 : N ^ 2 * a2 < 50 * (a2 * E13 + (1 / 2 - a1 - a3) * (E12 + E23)))
    (ht1 : N ^ 2 * a1 < 50 * (a1 * E23 + (1 / 2 - a2 - a3) * (E12 + E13))) :
    N ^ 2 < 9 * Etot := by
  have hx0 : 0 < 1 / 2 - a0 := by linarith only [h0lt]
  have ha1_eq : a1 = 1 - a0 - a2 - a3 := by linarith only [hsum]
  have hsum0 : N ^ 2 * (1 - a0) < 50 * (1 / 2 - a0) * (E01 + E02 + E03) := by
    have hL : N ^ 2 * a1 + N ^ 2 * a2 + N ^ 2 * a3 = N ^ 2 * (1 - a0) := by rw [ha1_eq]; ring
    linarith only [hp01, hp02, hp03, hL]
  have hsum1 : N ^ 2 * (1 - a0) < 50 * a0 * (E12 + E13 + E23) := by
    have hL : N ^ 2 * a3 + N ^ 2 * a2 + N ^ 2 * a1 = N ^ 2 * (1 - a0) := by rw [ha1_eq]; ring
    have hR : (a3 * E12 + (1 / 2 - a1 - a2) * (E13 + E23)) +
        (a2 * E13 + (1 / 2 - a1 - a3) * (E12 + E23)) +
        (a1 * E23 + (1 / 2 - a2 - a3) * (E12 + E13)) =
        a0 * (E12 + E13 + E23) := by rw [ha1_eq]; ring
    linarith only [ht3, ht2, ht1, hL, hR]
  have hdiv_step : ∀ {p q r : ℚ}, 0 < q → N ^ 2 * p < 50 * q * r → N ^ 2 * (p / q) < 50 * r := by
    intro p q r hq hlt
    have h1 : N ^ 2 * p / q < 50 * r := (div_lt_iff₀ hq).mpr (by linarith)
    linarith [mul_div_assoc (N ^ 2) p q]
  have hdiv0 := hdiv_step hx0 hsum0
  have hdiv1 := hdiv_step ha0 hsum1
  have hsum_all : N ^ 2 * ((1 - a0) / (1 / 2 - a0) + (1 - a0) / a0) < 50 * Etot := by
    rw [← hEtot]; linarith only [hdiv0, hdiv1]
  have hcoeff : (50 / 9 : ℚ) ≤ (1 - a0) / (1 / 2 - a0) + (1 - a0) / a0 := by
    have hden_pos : 0 < 2 * a0 * (1 / 2 - a0) := mul_pos (mul_pos (by norm_num) ha0) hx0
    have hid : (1 - a0) / (1 / 2 - a0) + (1 - a0) / a0 = (1 - a0) / (2 * a0 * (1 / 2 - a0)) := by
      rw [div_add_div _ _ hx0.ne' ha0.ne', div_eq_div_iff (mul_ne_zero hx0.ne' ha0.ne') hden_pos.ne']
      ring
    rw [hid, le_div_iff₀ hden_pos]
    nlinarith only [sq_nonneg (20 * a0 - 59 / 10)]
  have hn2_pos : 0 < N ^ 2 := sq_pos_of_pos hN
  nlinarith only [hsum_all, hcoeff, hn2_pos]

/-- Every 4-colorable graph on `n` vertices with `9 * e ≤ n ^ 2` (`e ≤ n ^ 2 / 9 ≈ 0.11111 n ^ 2`)
has a sparse half. -/
theorem four_colorable_density_floor {V : Type} [Fintype V] (G : SimpleGraph V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (h4 : G.Colorable 4) :
    Fintype.card V ^ 2 < 9 * G.edgeSet.ncard := by
  classical
  obtain ⟨c0⟩ := h4
  set n := Fintype.card V with hn_def
  have hn_pos : (0 : ℚ) < (n : ℚ) := by
    have : 0 < n := by
      by_contra h0
      have hbad := hH ∅ (by simp only [Set.ncard_empty]; omega)
      rw [induce_empty_edgeSet_ncard] at hbad; simp at hbad
    exact_mod_cast this
  let sz0 : Fin 4 → ℕ := fun i => #((Finset.univ : Finset V).filter (fun v => c0 v = i))
  let ord : Equiv.Perm (Fin 4) := Tuple.sort (fun i : Fin 4 => OrderDual.toDual (sz0 i))
  let c : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk (fun v => ord.symm (c0 v))
    (fun {u v} huv h => c0.valid huv (ord.symm.injective h))
  let C : Fin 4 → Finset V := fun i => (Finset.univ : Finset V).filter (fun v => c v = i)
  have hC_card : ∀ i : Fin 4, #(C i) = sz0 (ord i) := by
    intro i; dsimp [C, sz0]; congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change ord.symm (c0 v) = i ↔ c0 v = ord i
    exact Equiv.symm_apply_eq ord
  have hmono : ∀ i j : Fin 4, i ≤ j → #(C j) ≤ #(C i) := by
    intro i j hij
    rw [hC_card i, hC_card j]
    exact Tuple.monotone_sort (fun t : Fin 4 => OrderDual.toDual (sz0 t)) hij
  let a : Fin 4 → ℚ := fun i => (#(C i) : ℚ) / (n : ℚ)
  have ha_mono : a 3 ≤ a 2 ∧ a 2 ≤ a 1 ∧ a 1 ≤ a 0 := by
    refine ⟨?_, ?_, ?_⟩
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hmono 2 3 (by decide)) hn_pos.le
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hmono 1 2 (by decide)) hn_pos.le
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hmono 0 1 (by decide)) hn_pos.le
  by_cases hC3 : #(C 3) = 0
  · have h3col : G.Colorable 3 := by
      refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(c v).val, ?_⟩) ?_⟩
      · have hne3 : c v ≠ 3 := by
          intro hv3
          have hmem : v ∈ C 3 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv3⟩
          have := Finset.card_pos.mpr ⟨v, hmem⟩; omega
        have := (c v).isLt; omega
      · intro u v huv heq
        exact c.valid huv (Fin.ext (Fin.mk.inj heq))
    have h3 := three_colorable_density_floor G hH h3col
    rw [← hn_def] at h3; omega
  have ha3_pos : 0 < a 3 := div_pos (by exact_mod_cast (show 0 < #(C 3) by omega)) hn_pos
  have ha2_pos : 0 < a 2 := lt_of_lt_of_le ha3_pos ha_mono.1
  have ha1_pos : 0 < a 1 := lt_of_lt_of_le ha2_pos ha_mono.2.1
  have ha0_pos : 0 < a 0 := lt_of_lt_of_le ha1_pos ha_mono.2.2
  have ha_lt_half : ∀ i : Fin 4, a i < 1 / 2 := by
    intro i; by_contra hge; push Not at hge
    have hcard : n / 2 ≤ #(C i) := by
      have h2 : (n : ℚ) ≤ 2 * (#(C i) : ℚ) := by
        dsimp [a] at hge; rw [le_div_iff₀ hn_pos] at hge; linarith
      have h2n : n ≤ 2 * #(C i) := by exact_mod_cast h2
      omega
    obtain ⟨V', hV1, hV2⟩ := sparse_of_indep_ge_half G (C i)
      (fun u hu v hv huv => c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
      hcard
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hsum_a : a 0 + a 1 + a 2 + a 3 = 1 := by
    have hcard : #(C 0) + #(C 1) + #(C 2) + #(C 3) = n := by
      have h := color_class_sum_weight (fun v => c v) (fun _ => (1 : ℚ))
      simp only [Fin.sum_univ_four, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at h
      have : ((#(C 0) + #(C 1) + #(C 2) + #(C 3) : ℕ) : ℚ) = (n : ℚ) := by push_cast; linarith
      exact_mod_cast this
    dsimp [a]; field_simp [hn_pos.ne']
    have : (#(C 0) : ℚ) + (#(C 1) : ℚ) + (#(C 2) : ℚ) + (#(C 3) : ℚ) = (n : ℚ) := by exact_mod_cast hcard
    linarith
  let E : Fin 4 → Fin 4 → ℚ := fun i j => ((∑ u ∈ C i, #((C j).filter (G.Adj u)) : ℕ) : ℚ)
  have hE_symm : ∀ i j : Fin 4, E i j = E j i := fun i j => by
    dsimp [E]; exact_mod_cast color_class_edge_symm G c i j
  have hE_diag : ∀ i : Fin 4, E i i = 0 := fun i => by
    dsimp [E]; exact_mod_cast color_class_edge_diag G c i
  have htotE : E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3 = (G.edgeSet.ncard : ℚ) := by
    have ht := color_class_edge_total G c
    have htq : (∑ i : Fin 4, ∑ j : Fin 4, E i j) = 2 * (G.edgeSet.ncard : ℚ) := by
      dsimp [E]; exact_mod_cast ht
    simp only [Fin.sum_univ_four] at htq
    rw [hE_diag 0, hE_diag 1, hE_diag 2, hE_diag 3,
      hE_symm 1 0, hE_symm 2 0, hE_symm 3 0, hE_symm 2 1, hE_symm 3 1, hE_symm 3 2] at htq
    linarith
  have hdiv_step : ∀ {p q r : ℚ}, 0 < q → (n : ℚ) ^ 2 * p < 50 * q * r →
      (n : ℚ) ^ 2 * (p / q) < 50 * r := by
    intro p q r hq hlt
    have h1 : (n : ℚ) ^ 2 * p / q < 50 * r := (div_lt_iff₀ hq).mpr (by linarith)
    linarith [mul_div_assoc ((n : ℚ) ^ 2) p q]
  have hfinal_q : (n : ℚ) ^ 2 < 9 * (G.edgeSet.ncard : ℚ) := by
    by_cases h4A : 1 / 2 ≤ a 1 + a 2
    · have h03 : a 0 + a 3 ≤ 1 / 2 := by linarith
      have h13 : a 1 + a 3 ≤ 1 / 2 := by linarith [ha_mono.2.2]
      have h23 : a 2 + a 3 ≤ 1 / 2 := by linarith [ha_mono.2.1, ha_mono.2.2]
      have ht01 : (n : ℚ) ^ 2 * a 1 < 50 * (a 1 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 1 + E 3 1)) :=
        color_triple_bound G hH c hn_pos (show (0 : Fin 4) ≠ 3 by decide) (by decide) (by decide)
          ha1_pos h03 (by linarith [ha_lt_half 2])
      have ht02 : (n : ℚ) ^ 2 * a 2 < 50 * (a 2 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 2 + E 3 2)) :=
        color_triple_bound G hH c hn_pos (show (0 : Fin 4) ≠ 3 by decide) (by decide) (by decide)
          ha2_pos h03 (by linarith [ha_lt_half 1])
      have ht10 : (n : ℚ) ^ 2 * a 0 < 50 * (a 0 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 0 + E 3 0)) :=
        color_triple_bound G hH c hn_pos (show (1 : Fin 4) ≠ 3 by decide) (by decide) (by decide)
          ha0_pos h13 (by linarith [ha_lt_half 2])
      have ht12 : (n : ℚ) ^ 2 * a 2 < 50 * (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 3 2)) :=
        color_triple_bound G hH c hn_pos (show (1 : Fin 4) ≠ 3 by decide) (by decide) (by decide)
          ha2_pos h13 (by linarith [ha_lt_half 0])
      have ht20 : (n : ℚ) ^ 2 * a 0 < 50 * (a 0 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 2 0 + E 3 0)) :=
        color_triple_bound G hH c hn_pos (show (2 : Fin 4) ≠ 3 by decide) (by decide) (by decide)
          ha0_pos h23 (by linarith [ha_lt_half 1])
      have ht21 : (n : ℚ) ^ 2 * a 1 < 50 * (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 2 1 + E 3 1)) :=
        color_triple_bound G hH c hn_pos (show (2 : Fin 4) ≠ 3 by decide) (by decide) (by decide)
          ha1_pos h23 (by linarith [ha_lt_half 0])
      rw [hE_symm 1 0] at ht10; rw [hE_symm 2 0] at ht20; rw [hE_symm 2 1] at ht21
      rw [hE_symm 3 1] at ht01 ht21; rw [hE_symm 3 2] at ht02 ht12; rw [hE_symm 3 0] at ht10 ht20
      have hx0 : 0 < 1 / 2 - a 0 := by linarith only [ha_lt_half 0]
      have hx1 : 0 < 1 / 2 - a 1 := by linarith only [ha_lt_half 1]
      have hx2 : 0 < 1 / 2 - a 2 := by linarith only [ha_lt_half 2]
      have hp01_1 := hdiv_step hx0 (color_pair_bound G hH c hn_pos (show (0 : Fin 4) ≠ 1 by decide)
        (ha_lt_half 0) ha1_pos (by linarith only [h4A, ha_mono.2.1, ha_mono.2.2]))
      have hp01_2 := hdiv_step hx1 (color_pair_bound G hH c hn_pos (show (1 : Fin 4) ≠ 0 by decide)
        (ha_lt_half 1) ha0_pos (by linarith only [h4A, ha_mono.2.1, ha_mono.2.2]))
      have hp02_1 := hdiv_step hx0 (color_pair_bound G hH c hn_pos (show (0 : Fin 4) ≠ 2 by decide)
        (ha_lt_half 0) ha2_pos (by linarith only [h4A, ha_mono.2.2]))
      have hp02_2 := hdiv_step hx2 (color_pair_bound G hH c hn_pos (show (2 : Fin 4) ≠ 0 by decide)
        (ha_lt_half 2) ha0_pos (by linarith only [h4A, ha_mono.2.2]))
      have hp12_1 := hdiv_step hx1 (color_pair_bound G hH c hn_pos (show (1 : Fin 4) ≠ 2 by decide)
        (ha_lt_half 1) ha2_pos h4A)
      have hp12_2 := hdiv_step hx2 (color_pair_bound G hH c hn_pos (show (2 : Fin 4) ≠ 1 by decide)
        (ha_lt_half 2) ha1_pos (by linarith only [h4A]))
      change (n : ℚ) ^ 2 * (a 1 / (1 / 2 - a 0)) < 50 * E 0 1 at hp01_1
      change (n : ℚ) ^ 2 * (a 0 / (1 / 2 - a 1)) < 50 * E 1 0 at hp01_2
      change (n : ℚ) ^ 2 * (a 2 / (1 / 2 - a 0)) < 50 * E 0 2 at hp02_1
      change (n : ℚ) ^ 2 * (a 0 / (1 / 2 - a 2)) < 50 * E 2 0 at hp02_2
      change (n : ℚ) ^ 2 * (a 2 / (1 / 2 - a 1)) < 50 * E 1 2 at hp12_1
      change (n : ℚ) ^ 2 * (a 1 / (1 / 2 - a 2)) < 50 * E 2 1 at hp12_2
      rw [hE_symm 1 0] at hp01_2; rw [hE_symm 2 0] at hp02_2; rw [hE_symm 2 1] at hp12_2
      exact four_col_alg_A htotE (Nat.cast_nonneg _) hsum_a ha3_pos
        (ha_lt_half 0) (ha_lt_half 1) (ha_lt_half 2) (ha_lt_half 3) h4A
        ht01 ht02 ht10 ht12 ht20 ht21 hp01_1 hp01_2 hp02_1 hp02_2 hp12_1 hp12_2
        (by linarith only [ha0_pos, ha1_pos]) (by linarith only [ha0_pos, ha2_pos])
        (by linarith only [ha1_pos, ha2_pos]) ha0_pos
    · push Not at h4A
      have h03 : 1 / 2 ≤ a 0 + a 3 := by linarith only [hsum_a, h4A]
      have h02 : 1 / 2 ≤ a 0 + a 2 := by linarith only [h03, ha_mono.1]
      have h01 : 1 / 2 ≤ a 0 + a 1 := by linarith only [h02, ha_mono.2.1]
      have hp01 : (n : ℚ) ^ 2 * a 1 < 50 * (1 / 2 - a 0) * E 0 1 :=
        color_pair_bound G hH c hn_pos (show (0 : Fin 4) ≠ 1 by decide) (ha_lt_half 0) ha1_pos h01
      have hp02 : (n : ℚ) ^ 2 * a 2 < 50 * (1 / 2 - a 0) * E 0 2 :=
        color_pair_bound G hH c hn_pos (show (0 : Fin 4) ≠ 2 by decide) (ha_lt_half 0) ha2_pos h02
      have hp03 : (n : ℚ) ^ 2 * a 3 < 50 * (1 / 2 - a 0) * E 0 3 :=
        color_pair_bound G hH c hn_pos (show (0 : Fin 4) ≠ 3 by decide) (ha_lt_half 0) ha3_pos h03
      have h12 : a 1 + a 2 ≤ 1 / 2 := h4A.le
      have h13 : a 1 + a 3 ≤ 1 / 2 := by linarith only [h12, ha_mono.1]
      have h23 : a 2 + a 3 ≤ 1 / 2 := by linarith only [h13, ha_mono.2.1]
      have h123 : 1 / 2 ≤ a 1 + a 2 + a 3 := by linarith only [hsum_a, ha_lt_half 0]
      have ht3 : (n : ℚ) ^ 2 * a 3 < 50 * (a 3 * E 1 2 + (1 / 2 - a 1 - a 2) * (E 1 3 + E 2 3)) :=
        color_triple_bound G hH c hn_pos (show (1 : Fin 4) ≠ 2 by decide) (by decide) (by decide)
          ha3_pos h12 h123
      have ht2 : (n : ℚ) ^ 2 * a 2 < 50 * (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 3 2)) :=
        color_triple_bound G hH c hn_pos (show (1 : Fin 4) ≠ 3 by decide) (by decide) (by decide)
          ha2_pos h13 (by linarith only [h123])
      have ht1 : (n : ℚ) ^ 2 * a 1 < 50 * (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 2 1 + E 3 1)) :=
        color_triple_bound G hH c hn_pos (show (2 : Fin 4) ≠ 3 by decide) (by decide) (by decide)
          ha1_pos h23 (by linarith only [h123])
      rw [hE_symm 3 2] at ht2; rw [hE_symm 2 1, hE_symm 3 1] at ht1
      exact four_col_alg_B hn_pos htotE hsum_a ha0_pos (ha_lt_half 0) hp01 hp02 hp03 ht3 ht2 ht1
  have hcast : ((n ^ 2 : ℕ) : ℚ) < ((9 * G.edgeSet.ncard : ℕ) : ℚ) := by
    push_cast; exact hfinal_q
  exact_mod_cast hcast

/- ## Section 8: `C_5`-homomorphism elimination and Häggkvist's theorem (`δ ≤ 3n/8`) -/

private lemma fin5_sum_perm1 (f : Fin 5 → ℚ) : ∀ i : Fin 5,
    f i + f (i + 2) + f (i + 4) + (f (i + 1) + f (i + 1 + 2)) =
    f 0 + f 1 + f 2 + f 3 + f 4
  | 0 => by change f 0 + f 2 + f 4 + (f 1 + f 3) = _; ring
  | 1 => by change f 1 + f 3 + f 0 + (f 2 + f 4) = _; ring
  | 2 => by change f 2 + f 4 + f 1 + (f 3 + f 0) = _; ring
  | 3 => by change f 3 + f 0 + f 2 + (f 4 + f 1) = _; ring
  | 4 => by change f 4 + f 1 + f 3 + (f 0 + f 2) = _; ring

private lemma fin5_sum_perm2 (f : Fin 5 → ℚ) : ∀ i : Fin 5,
    f (i + 2) + f i + f (i + 3) + (f (i + 4) + f (i + 4 + 2)) =
    f 0 + f 1 + f 2 + f 3 + f 4
  | 0 => by change f 2 + f 0 + f 3 + (f 4 + f 1) = _; ring
  | 1 => by change f 3 + f 1 + f 4 + (f 0 + f 2) = _; ring
  | 2 => by change f 4 + f 2 + f 0 + (f 1 + f 3) = _; ring
  | 3 => by change f 0 + f 3 + f 1 + (f 2 + f 4) = _; ring
  | 4 => by change f 1 + f 4 + f 2 + (f 3 + f 0) = _; ring

/-- Every graph homomorphic to `C_5` has a sparse half (via rational fractional rounding). -/
theorem hom_C5_sparse_half {V : Type} [Fintype V] (G : SimpleGraph V)
    (φ : V → Fin 5) (hφ : ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  set n := Fintype.card V
  by_cases hn0 : n = 0
  · refine ⟨∅, by simp only [Set.ncard_empty]; omega, ?_⟩
    rw [induce_empty_edgeSet_ncard]; simp
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  let P : Fin 5 → Finset V := fun i => (Finset.univ : Finset V).filter (fun v => φ v = i)
  let a : Fin 5 → ℚ := fun i => (#(P i) : ℚ) / (n : ℚ)
  have hsum_a : ∑ i : Fin 5, a i = 1 := by
    have hcard : ∑ i : Fin 5, #(P i) = n := by
      have h := color_class_sum_weight φ (fun _ => (1 : ℚ))
      simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
      have : ((∑ i : Fin 5, #(P i) : ℕ) : ℚ) = (n : ℚ) := by push_cast; linarith
      exact_mod_cast this
    dsimp [a]; rw [← Finset.sum_div, ← Nat.cast_sum, hcard, div_self hn_pos.ne']
  by_cases hbig : ∃ i : Fin 5, (1 / 2 : ℚ) ≤ a i + a (i + 2)
  · obtain ⟨i, hi⟩ := hbig
    have hdisj : Disjoint (P i) (P (i + 2)) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      have e1 := (Finset.mem_filter.mp hv1).2; have e2 := (Finset.mem_filter.mp hv2).2
      have hne : i ≠ i + 2 := by fin_cases i <;> decide
      exact hne (e1.symm.trans e2)
    have hcard : n / 2 ≤ #(P i ∪ P (i + 2)) := by
      rw [Finset.card_union_of_disjoint hdisj]
      have h2 : (n : ℚ) ≤ 2 * ((#(P i) : ℚ) + (#(P (i + 2)) : ℚ)) := by
        dsimp [a] at hi; rw [← add_div, le_div_iff₀ hn_pos] at hi; linarith
      have h2n : n ≤ 2 * (#(P i) + #(P (i + 2))) := by exact_mod_cast h2
      omega
    refine sparse_of_indep_ge_half G (P i ∪ P (i + 2)) ?_ hcard
    intro u hu v hv huv
    have hadj := hφ u v huv
    simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at hadj <;>
      (fin_cases i <;> revert hadj <;> decide)
  · push Not at hbig
    let s : Fin 5 → ℚ := fun i => a i + a (i + 2)
    have hsum_s : ∑ i : Fin 5, s i = 2 := by
      simp only [Fin.sum_univ_five, s, Fin.reduceAdd]
      simp only [Fin.sum_univ_five] at hsum_a
      linarith
    have hex_i : ∃ i : Fin 5, s i * (1 / 2 - s i) ≤ 1 / 25 := by
      by_contra hall; push Not at hall
      have hsum_gt : 5 * (1 / 25 : ℚ) < ∑ i : Fin 5, s i * (1 / 2 - s i) := by
        have := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 5)))
          (Finset.univ_nonempty) (fun i _ => hall i)
        simpa using this
      have hconc : ∑ i : Fin 5, (s i - 2 / 5) ^ 2 ≥ 0 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have hid : ∑ i : Fin 5, s i * (1 / 2 - s i) =
          1 / 5 - ∑ i : Fin 5, (s i - 2 / 5) ^ 2 := by
        simp only [Fin.sum_univ_five] at hsum_s ⊢
        linarith [show (s 0 - 2/5)^2 + (s 1 - 2/5)^2 + (s 2 - 2/5)^2 + (s 3 - 2/5)^2 + (s 4 - 2/5)^2 =
          (s 0^2 + s 1^2 + s 2^2 + s 3^2 + s 4^2) - 4/5 * (s 0 + s 1 + s 2 + s 3 + s 4) + 4/5 by ring]
      linarith
    obtain ⟨i, hi_le⟩ := hex_i
    have hcomplete : ∀ (p q t : Fin 5), p ≠ q → p ≠ t → q ≠ t →
        (∀ u v, G.Adj u v → (φ u = p ∨ φ u = q ∨ φ u = t) → (φ v = p ∨ φ v = q ∨ φ v = t) →
          (φ u = p ∧ φ v = t) ∨ (φ u = t ∧ φ v = p)) →
        a p + a q < 1 / 2 → 1 / 2 < a p + a q + a t →
        a p * (1 / 2 - a p - a q) ≤ 1 / 50 →
        ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧
          50 * (G.induce V').edgeSet.ncard ≤ n ^ 2 := by
      intro p q t hpq hpt hqt hedge_only hlt hgt hprod
      have hat_pos : 0 < a t := by linarith
      let r : ℚ := (1 / 2 - a p - a q) / a t
      have hr0 : 0 ≤ r := div_nonneg (by linarith) hat_pos.le
      have hr1 : r ≤ 1 := (div_le_one hat_pos).mpr (by linarith)
      let w : Fin 5 → ℚ := fun j => if j = p ∨ j = q then 1 else if j = t then r else 0
      refine fractional_sparse_half_half G (fun v => w (φ v))
        (fun v => by dsimp [w]; split_ifs <;> constructor <;> linarith) ?_ ?_
      · rw [color_class_sum_weight φ w]
        have htot : ∑ j : Fin 5, w j * (#(P j) : ℚ) = (#(P p) : ℚ) + (#(P q) : ℚ) + r * (#(P t) : ℚ) := by
          have : ∀ j : Fin 5, w j * (#(P j) : ℚ) =
              (if j = p then (#(P j) : ℚ) else 0) + (if j = q then (#(P j) : ℚ) else 0) +
              (if j = t then r * (#(P j) : ℚ) else 0) := by
            intro j; dsimp [w]
            by_cases hjp : j = p
            · subst hjp; simp [hpq, hpt]
            · by_cases hjq : j = q
              · subst hjq; simp [hjp, hqt]
              · by_cases hjt : j = t
                · subst hjt; simp [hjp, hjq]
                · simp [hjp, hjq, hjt]
          simp_rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [htot]
        have hP : ∀ j : Fin 5, (#(P j) : ℚ) = a j * (n : ℚ) := fun j => by
          dsimp [a]; field_simp [hn_pos.ne']
        rw [hP p, hP q, hP t]; dsimp [r]; field_simp [hat_pos.ne']; linarith
      · have hbound_q : (∑ u : V, ∑ v : V, if G.Adj u v then w (φ u) * w (φ v) else 0) ≤
            2 * r * (#(P p) : ℚ) * (#(P t) : ℚ) := by
          have hpt_sum : (∑ u : V, ∑ v : V, if G.Adj u v then w (φ u) * w (φ v) else 0) ≤
              ∑ u : V, ∑ v : V,
                ((if φ u = p ∧ φ v = t then r else 0) + (if φ u = t ∧ φ v = p then r else 0)) := by
            apply Finset.sum_le_sum; intro u _
            apply Finset.sum_le_sum; intro v _
            by_cases huv : G.Adj u v
            · simp only [huv, ↓reduceIte]
              by_cases hu : φ u = p ∨ φ u = q ∨ φ u = t
              · by_cases hv : φ v = p ∨ φ v = q ∨ φ v = t
                · rcases hedge_only u v huv hu hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · dsimp [w]; simp [h1, h2, hpt, hpt.symm, hqt.symm]
                  · dsimp [w]; simp [h1, h2, hpt, hpt.symm, hqt.symm]
                · have hwv : w (φ v) = 0 := by dsimp [w]; simp_all
                  rw [hwv, mul_zero]; split_ifs <;> linarith
              · have hwu : w (φ u) = 0 := by dsimp [w]; simp_all
                rw [hwu, zero_mul]; split_ifs <;> linarith
            · simp only [huv, ↓reduceIte]; split_ifs <;> linarith
          have hcalc : (∑ u : V, ∑ v : V,
              ((if φ u = p ∧ φ v = t then r else 0) + (if φ u = t ∧ φ v = p then r else 0))) =
              2 * r * (#(P p) : ℚ) * (#(P t) : ℚ) := by
            simp_rw [Finset.sum_add_distrib]
            have h1 : ∀ a1 a2 : Fin 5,
                (∑ u : V, ∑ v : V, if φ u = a1 ∧ φ v = a2 then r else 0) =
                r * (#(P a1) : ℚ) * (#(P a2) : ℚ) := by
              intro a1 a2
              have : ∀ u : V, (∑ v : V, if φ u = a1 ∧ φ v = a2 then r else 0) =
                  if φ u = a1 then (#(P a2) : ℚ) * r else 0 := by
                intro u
                by_cases hu : φ u = a1
                · simp only [hu, true_and, ↓reduceIte]
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                · simp [hu]
              simp_rw [this]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
            rw [h1 p t, h1 t p]; ring
          linarith
        have hP : ∀ j : Fin 5, (#(P j) : ℚ) = a j * (n : ℚ) := fun j => by
          dsimp [a]; field_simp [hn_pos.ne']
        rw [hP p, hP t] at hbound_q
        have hsimp : 2 * r * (a p * (n : ℚ)) * (a t * (n : ℚ)) =
            2 * (a p * (1 / 2 - a p - a q)) * (n : ℚ) ^ 2 := by
          dsimp [r]; field_simp [hat_pos.ne']
        rw [hsimp] at hbound_q
        have hn2 : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
        nlinarith only [hbound_q, hprod, hn2]
    by_cases hle : a i ≤ a (i + 2)
    · have hgt : 1 / 2 < a i + a (i + 2) + a (i + 4) := by
        have := hbig (i + 1)
        have h5 : a i + a (i + 2) + a (i + 4) + (a (i + 1) + a (i + 1 + 2)) = 1 := by
          simp only [Fin.sum_univ_five] at hsum_a
          rw [fin5_sum_perm1 a i, hsum_a]
        linarith only [this, h5]
      refine hcomplete i (i + 2) (i + 4) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
        (by fin_cases i <;> decide) ?_ (hbig i) hgt (by dsimp [s] at hi_le; nlinarith only [hle, hi_le, hbig i])
      intro u v huv hu hv
      have hadj := hφ u v huv
      rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv] at hadj
      all_goals try (exfalso; fin_cases i <;> revert hadj <;> decide)
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hv⟩
    · have hgt : 1 / 2 < a (i + 2) + a i + a (i + 3) := by
        have := hbig (i + 4)
        have h5 : a (i + 2) + a i + a (i + 3) + (a (i + 4) + a (i + 4 + 2)) = 1 := by
          simp only [Fin.sum_univ_five] at hsum_a
          rw [fin5_sum_perm2 a i, hsum_a]
        linarith only [this, h5]
      refine hcomplete (i + 2) i (i + 3) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
        (by fin_cases i <;> decide) ?_ (by linarith only [hbig i]) hgt
        (by have hlt : a (i + 2) < a i := lt_of_not_ge hle; dsimp [s] at hi_le; nlinarith only [hlt, hi_le, hbig i])
      intro u v huv hu hv
      have hadj := hφ u v huv
      rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv] at hadj
      all_goals try (exfalso; fin_cases i <;> revert hadj <;> decide)
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hv⟩

lemma cyclic_of_walk {V : Type} {G : SimpleGraph V} {u : V} (p : G.Walk u u) (_hpos : 0 < p.length) :
    ∃ f : ℕ → V, ∀ i < p.length, G.Adj (f i) (f ((i + 1) % p.length)) := by
  refine ⟨fun i => p.getVert i, fun i hi => ?_⟩
  by_cases hlast : i + 1 = p.length
  · rw [hlast, Nat.mod_self]
    have h1 := p.adj_getVert_succ hi
    rw [hlast, SimpleGraph.Walk.getVert_length] at h1
    simpa [SimpleGraph.Walk.getVert_zero] using h1
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact p.adj_getVert_succ hi

-- Absence of odd cyclic walks implies bipartiteness (hence a homomorphism to C_5).
lemma bipartite_of_no_odd_cycle {V : Type} (G : SimpleGraph V)
    (hno : ∀ L, Odd L → ¬ ∃ f : ℕ → V, ∀ i < L, G.Adj (f i) (f ((i + 1) % L))) :
    ∃ c : V → Fin 5, ∀ u v, G.Adj u v → c u + 1 = c v ∨ c v + 1 = c u := by
  classical
  have hno_walk : ∀ (u : V) (p : G.Walk u u), ¬ Odd p.length := by
    intro u p hodd
    have hpos : 0 < p.length := by rcases hodd with ⟨m, hm⟩; omega
    exact hno p.length hodd (cyclic_of_walk p hpos)
  -- For each connected component, pick a canonical representative and walk to every vertex in it.
  let rep : G.ConnectedComponent → V := fun comp => Quot.out comp
  have hreach : ∀ v : V, G.Reachable (rep (G.connectedComponentMk v)) v := by
    intro v
    have heq : G.connectedComponentMk (rep (G.connectedComponentMk v)) = G.connectedComponentMk v :=
      Quot.out_eq (G.connectedComponentMk v)
    exact SimpleGraph.ConnectedComponent.exact heq
  let distParity : V → Bool := fun v =>
    decide (Even (Classical.choice (hreach v)).length)
  refine ⟨fun v => if distParity v then 0 else 1, fun u v huv => ?_⟩
  have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable huv)
  have hsame : rep (G.connectedComponentMk u) = rep (G.connectedComponentMk v) := by rw [hcomp]
  set p := Classical.choice (hreach u) with hp_def
  set q := Classical.choice (hreach v) with hq_def
  let q' : G.Walk (rep (G.connectedComponentMk u)) v := q.copy hsame.symm rfl
  have hqlen : q'.length = q.length := SimpleGraph.Walk.length_copy q hsame.symm rfl
  let w : G.Walk (rep (G.connectedComponentMk u)) (rep (G.connectedComponentMk u)) :=
    p.append (SimpleGraph.Walk.cons huv q'.reverse)
  have hw_len : w.length = p.length + 1 + q.length := by
    simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_reverse, hqlen]
    omega
  have hnotodd := hno_walk _ w
  rw [hw_len] at hnotodd
  have hdiff : distParity u ≠ distParity v := by
    intro heq
    dsimp only [distParity] at heq
    rw [decide_eq_decide, ← hp_def, ← hq_def] at heq
    apply hnotodd
    rcases Nat.even_or_odd p.length with hp | hp
    · have hq := heq.mp hp
      rcases hp with ⟨a, ha⟩; rcases hq with ⟨b, hb⟩
      exact ⟨a + b, by omega⟩
    · have hq : Odd q.length := by
        rcases Nat.even_or_odd q.length with hqe | hqo
        · exfalso; exact (Nat.not_even_iff_odd.mpr hp) (heq.mpr hqe)
        · exact hqo
      rcases hp with ⟨a, ha⟩; rcases hq with ⟨b, hb⟩
      exact ⟨a + b + 1, by omega⟩
  cases hu : distParity u <;> cases hv : distParity v <;> simp_all

-- Helper: a vertex x adjacent to two vertices at arc distance d along a cyclic walk creates a
-- cyclic walk of length d + 2.
lemma arc_cycle {V : Type} {G : SimpleGraph V} {L : ℕ} (hL : 0 < L) (f : ℕ → V)
    (hf : ∀ i < L, G.Adj (f i) (f ((i + 1) % L))) (x : V) (s d : ℕ) (hd : 0 < d)
    (hs : G.Adj x (f (s % L))) (he : G.Adj x (f ((s + d) % L))) :
    ∃ g : ℕ → V, ∀ t < d + 2, G.Adj (g t) (g ((t + 1) % (d + 2))) := by
  refine ⟨fun t => if t = 0 then x else f ((s + t - 1) % L), fun t ht => ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    have h1 : (0 + 1) % (d + 2) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    simpa using hs
  · by_cases htlast : t = d + 1
    · subst htlast
      have h1 : (d + 1 + 1) % (d + 2) = 0 := Nat.mod_self _
      rw [h1]
      have h2 : s + (d + 1) - 1 = s + d := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, h2]
      exact he.symm
    · have h1 : (t + 1) % (d + 2) = t + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      simp only [ht0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hmod := hf ((s + t - 1) % L) (Nat.mod_lt _ hL)
      have hstep : ((s + t - 1) % L + 1) % L = (s + (t + 1) - 1) % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [hstep] at hmod
      exact hmod

-- Any triangle-free graph with δ > 3n/8 is either homomorphic to C_5 (via bipartiteness) or
-- contains a 5-cycle.
lemma bipartite_or_C5 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (hdeg : ∀ v : V, 3 * Fintype.card V < 8 * ((univ : Finset V).filter (G.Adj v)).card) :
    (∃ c : V → Fin 5, ∀ u v, G.Adj u v → c u + 1 = c v ∨ c v + 1 = c u) ∨
      ∃ v : Fin 5 → V, ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) := by
  classical
  by_cases hodd : ∃ L, Odd L ∧ ∃ f : ℕ → V, ∀ i < L, G.Adj (f i) (f ((i + 1) % L))
  · right
    set L := Nat.find hodd with hL_def
    have hL_spec : Odd L ∧ ∃ f : ℕ → V, ∀ i < L, G.Adj (f i) (f ((i + 1) % L)) :=
      Nat.find_spec hodd
    have hL_min : ∀ L' < L, Odd L' → ¬ ∃ f : ℕ → V, ∀ i < L', G.Adj (f i) (f ((i + 1) % L')) :=
      fun L' hlt ho => fun hex => Nat.find_min hodd hlt ⟨ho, hex⟩
    obtain ⟨hL_odd, f, hf⟩ := hL_spec
    have hL_ne1 : L ≠ 1 := by
      intro h1
      have h0 := hf 0 (by omega)
      rw [h1] at h0; norm_num at h0
    have hL_ne3 : L ≠ 3 := by
      intro h3
      have e0 := hf 0 (by omega)
      have e1 := hf 1 (by omega)
      have e2 := hf 2 (by omega)
      rw [h3] at e0 e1 e2; norm_num at e0 e1 e2
      exact hcf {f 0, f 1, f 2} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e0, e2.symm, e1⟩)
    have hL_ge5 : 5 ≤ L := by rcases hL_odd with ⟨m, hm⟩; omega
    by_cases hL5 : L = 5
    · refine ⟨fun i => f i.1, fun i => ?_⟩
      have h := hf i.1 (by omega)
      rw [hL5] at h
      have hval : (i + 1 : Fin 5).1 = (i.1 + 1) % 5 := rfl
      rw [← hval] at h
      exact h
    · exfalso
      have hL7 : 7 ≤ L := by rcases hL_odd with ⟨m, hm⟩; omega
      -- Step 1: f is injective on Fin L
      have hinj : ∀ a b : Fin L, f a.1 = f b.1 → a = b := by
        have hlt_ne : ∀ i j, i < j → j < L → f i ≠ f j := by
          intro i j hij hjL heq
          set L1 := j - i
          set L2 := L - (j - i)
          have h12 : L1 + L2 = L := by omega
          have hex1 : ∃ g : ℕ → V, ∀ t < L1, G.Adj (g t) (g ((t + 1) % L1)) := by
            refine ⟨fun t => f (i + t), fun t ht => ?_⟩
            by_cases hlast : t + 1 = L1
            · dsimp only; rw [hlast, Nat.mod_self, add_zero]
              have h := hf (i + t) (by omega)
              have e1 : (i + t + 1) % L = j := by rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [e1, ← heq] at h; exact h
            · dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
              have h := hf (i + t) (by omega)
              have e1 : (i + t + 1) % L = i + (t + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [e1] at h; exact h
          have hex2 : ∃ g : ℕ → V, ∀ t < L2, G.Adj (g t) (g ((t + 1) % L2)) := by
            refine ⟨fun t => if t < i then f t else f (t + L1), fun t ht => ?_⟩
            by_cases hlast : t + 1 = L2
            · rw [hlast, Nat.mod_self]
              have hge : ¬ t < i := by omega
              simp only [hge, ↓reduceIte]
              have h := hf (L - 1) (by omega)
              have e1 : (L - 1 + 1) % L = 0 := by
                have : L - 1 + 1 = L := by omega
                rw [this, Nat.mod_self]
              rw [e1] at h
              have e2 : t + L1 = L - 1 := by omega
              rw [e2]
              by_cases hi0 : 0 < i
              · simp [hi0, h]
              · have hi0' : i = 0 := by omega
                simp only [hi0, ↓reduceIte, zero_add]
                have e3 : L1 = j := by omega
                rw [e3, ← heq, hi0']; exact h
            · rw [Nat.mod_eq_of_lt (by omega)]
              by_cases ht1 : t + 1 < i
              · have ht0 : t < i := by omega
                simp only [ht0, ht1, ↓reduceIte]
                have h := hf t (by omega)
                rw [Nat.mod_eq_of_lt (by omega)] at h; exact h
              · by_cases ht0 : t < i
                · simp only [ht0, ht1, ↓reduceIte]
                  have hti : t + 1 = i := by omega
                  have h := hf t (by omega)
                  rw [Nat.mod_eq_of_lt (by omega), hti, heq] at h
                  have e1 : t + 1 + L1 = j := by omega
                  rw [e1]; exact h
                · simp only [ht0, ht1, ↓reduceIte]
                  have h := hf (t + L1) (by omega)
                  have e1 : (t + L1 + 1) % L = t + 1 + L1 := by
                    rw [Nat.mod_eq_of_lt (by omega)]; omega
                  rw [e1] at h; exact h
          rcases Nat.even_or_odd L1 with h1e | h1o
          · have h2o : Odd L2 := by
              rcases h1e with ⟨a, ha⟩; rcases hL_odd with ⟨b, hb⟩; exact ⟨b - a, by omega⟩
            exact hL_min L2 (by omega) h2o hex2
          · exact hL_min L1 (by omega) h1o hex1
        intro a b hab
        rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
        · exact absurd hab (hlt_ne a.1 b.1 hlt b.2)
        · exact Fin.ext heq
        · exact absurd hab.symm (hlt_ne b.1 a.1 hgt a.2)
      -- Step 2: Every vertex x has at most 2 neighbors among {f i | i : Fin L}
      have hnb_le2 : ∀ x : V, ((univ : Finset (Fin L)).filter (fun i => G.Adj x (f i.1))).card ≤ 2 := by
        intro x
        by_contra hgt
        push Not at hgt
        have h3 : 3 ≤ ((univ : Finset (Fin L)).filter (fun i => G.Adj x (f i.1))).card := hgt
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
        -- Extract three distinct elements of T, sorted by value
        obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
            ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a.1 < b.1 ∧ b.1 < c.1 ∧ c.1 < L := by
          obtain ⟨u, hu, hT1⟩ : ∃ u ∈ T, (T.erase u).card = 2 := by
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
            exact ⟨u, hu, by rw [Finset.card_erase_of_mem hu, hTcard]⟩
          obtain ⟨v, hv, hT2⟩ : ∃ v ∈ T.erase u, ((T.erase u).erase v).card = 1 := by
            obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase u).card)
            exact ⟨v, hv, by rw [Finset.card_erase_of_mem hv, hT1]⟩
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hT2
          have hw' : w ∈ (T.erase u).erase v := by rw [hw]; simp
          have hvT : v ∈ T := Finset.mem_of_mem_erase hv
          have hwT : w ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw')
          have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
          have hvw : v ≠ w := (Finset.mem_erase.mp hw').1.symm
          have huw : u ≠ w := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw')).1.symm
          have ne1 : u.1 ≠ v.1 := fun e => huv (Fin.ext e)
          have ne2 : v.1 ≠ w.1 := fun e => hvw (Fin.ext e)
          have ne3 : u.1 ≠ w.1 := fun e => huw (Fin.ext e)
          rcases lt_or_gt_of_ne ne1 with h1 | h1 <;>
          rcases lt_or_gt_of_ne ne2 with h2 | h2 <;>
          rcases lt_or_gt_of_ne ne3 with h3' | h3'
          · exact ⟨u, hu, v, hvT, w, hwT, h1, h2, w.2⟩
          · omega
          · exact ⟨u, hu, w, hwT, v, hvT, h3', h2, v.2⟩
          · exact ⟨w, hwT, u, hu, v, hvT, h3', h1, v.2⟩
          · exact ⟨v, hvT, u, hu, w, hwT, h1, h3', w.2⟩
          · exact ⟨v, hvT, w, hwT, u, hu, h2, h3', u.2⟩
          · omega
          · exact ⟨w, hwT, v, hvT, u, hu, h2, h1, u.2⟩
        have hxa : G.Adj x (f a.1) := (Finset.mem_filter.mp (hTsub ha)).2
        have hxb : G.Adj x (f b.1) := (Finset.mem_filter.mp (hTsub hb)).2
        have hxc : G.Adj x (f c.1) := (Finset.mem_filter.mp (hTsub hc)).2
        set d1 := b.1 - a.1
        set d2 := c.1 - b.1
        set d3 := L - (c.1 - a.1)
        have hd1_ge2 : 2 ≤ d1 := by
          by_contra h1
          have : b.1 = a.1 + 1 := by omega
          have hadj := hf a.1 a.2
          rw [Nat.mod_eq_of_lt (by omega), ← this] at hadj
          exact hcf {x, f a.1, f b.1} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxa, hxb, hadj⟩)
        have hd2_ge2 : 2 ≤ d2 := by
          by_contra h1
          have : c.1 = b.1 + 1 := by omega
          have hadj := hf b.1 b.2
          rw [Nat.mod_eq_of_lt (by omega), ← this] at hadj
          exact hcf {x, f b.1, f c.1} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxb, hxc, hadj⟩)
        have hd3_ge2 : 2 ≤ d3 := by
          by_contra h1
          have hcL : c.1 = L - 1 := by omega
          have ha0 : a.1 = 0 := by omega
          have hadj := hf c.1 c.2
          have e1 : (c.1 + 1) % L = a.1 := by rw [hcL, ha0, show L - 1 + 1 = L by omega, Nat.mod_self]
          rw [e1] at hadj
          exact hcf {x, f c.1, f a.1} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxc, hxa, hadj⟩)
        have hsumd : d1 + d2 + d3 = L := by omega
        -- One of d1, d2, d3 is odd, giving a shorter odd cyclic walk!
        rcases Nat.even_or_odd d1 with h1e | h1o
        · rcases Nat.even_or_odd d2 with h2e | h2o
          · have h3o : Odd d3 := by
              rcases h1e with ⟨p, hp⟩; rcases h2e with ⟨q, hq⟩; rcases hL_odd with ⟨r, hr⟩
              exact ⟨r - p - q, by omega⟩
            have h3o2 : Odd (d3 + 2) := by rcases h3o with ⟨p, hp⟩; exact ⟨p + 1, by omega⟩
            have e1 : c.1 % L = c.1 := Nat.mod_eq_of_lt c.2
            have e2 : (c.1 + d3) % L = a.1 := by
              have : c.1 + d3 = L + a.1 := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt a.2]
            exact hL_min (d3 + 2) (by omega) h3o2
              (arc_cycle (by omega) f hf x c.1 d3 (by omega) (by rw [e1]; exact hxc) (by rw [e2]; exact hxa))
          · have h2o2 : Odd (d2 + 2) := by rcases h2o with ⟨p, hp⟩; exact ⟨p + 1, by omega⟩
            have e1 : b.1 % L = b.1 := Nat.mod_eq_of_lt b.2
            have e2 : (b.1 + d2) % L = c.1 := by
              have : b.1 + d2 = c.1 := by omega
              rw [this, Nat.mod_eq_of_lt c.2]
            exact hL_min (d2 + 2) (by omega) h2o2
              (arc_cycle (by omega) f hf x b.1 d2 (by omega) (by rw [e1]; exact hxb) (by rw [e2]; exact hxc))
        · have h1o2 : Odd (d1 + 2) := by rcases h1o with ⟨p, hp⟩; exact ⟨p + 1, by omega⟩
          have e1 : a.1 % L = a.1 := Nat.mod_eq_of_lt a.2
          have e2 : (a.1 + d1) % L = b.1 := by
            have : a.1 + d1 = b.1 := by omega
            rw [this, Nat.mod_eq_of_lt b.2]
          exact hL_min (d1 + 2) (by omega) h1o2
            (arc_cycle (by omega) f hf x a.1 d1 (by omega) (by rw [e1]; exact hxa) (by rw [e2]; exact hxb))
      -- Step 3: Double-count edges between C and V: L * (3n/8) < ∑ deg ≤ 2n, contradicting L ≥ 7
      have hdouble : ∑ i : Fin L, ((univ : Finset V).filter (G.Adj (f i.1))).card =
          ∑ x : V, ((univ : Finset (Fin L)).filter (fun i => G.Adj x (f i.1))).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
        simp only [G.adj_comm]
      have hupper : ∑ i : Fin L, ((univ : Finset V).filter (G.Adj (f i.1))).card ≤ 2 * Fintype.card V := by
        rw [hdouble]
        calc ∑ x : V, ((univ : Finset (Fin L)).filter (fun i => G.Adj x (f i.1))).card
            ≤ ∑ _x : V, 2 := Finset.sum_le_sum fun x _ => hnb_le2 x
          _ = 2 * Fintype.card V := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      have hlower : L * (3 * Fintype.card V + 1) ≤
          8 * ∑ i : Fin L, ((univ : Finset V).filter (G.Adj (f i.1))).card := by
        calc L * (3 * Fintype.card V + 1)
            = ∑ _i : Fin L, (3 * Fintype.card V + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ ∑ i : Fin L, 8 * ((univ : Finset V).filter (G.Adj (f i.1))).card :=
              Finset.sum_le_sum fun i _ => hdeg (f i.1)
          _ = 8 * ∑ i : Fin L, ((univ : Finset V).filter (G.Adj (f i.1))).card := by
              rw [Finset.mul_sum]
      nlinarith
  · left
    exact bipartite_of_no_odd_cycle G (fun L hL hex => hodd ⟨L, hL, hex⟩)

-- Finite Fin 5 check for Häggkvist's homomorphism on edges.
lemma fin5_haggkvist_check : ∀ (S1 S2 : Finset (Fin 5)),
    (∀ j : Fin 5, j + 4 ∈ S1 ∪ S2 ∨ j + 1 ∈ S1 ∪ S2) →
    ∀ c1 c2 : Fin 5,
      (S1 = {c1 + 4, c1 + 1} ∨ S1 = {c1 + 4}) →
      (S2 = {c2 + 4, c2 + 1} ∨ S2 = {c2 + 4}) →
      c1 + 1 = c2 ∨ c2 + 1 = c1 := by
  intro S1 S2 hhit c1 c2 h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    (simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hhit;
     revert hhit c1 c2; decide)

lemma fin5_indep_classify : ∀ (S : Finset (Fin 5)), S.Nonempty →
    (∀ a ∈ S, ∀ b ∈ S, a + 1 ≠ b) →
    ∃ c : Fin 5, S = {c + 4, c + 1} ∨ S = {c + 4} := by
  intro S hne hind
  obtain ⟨x, hx⟩ := hne
  have h1 : x + 1 ∉ S := fun h => hind x hx (x + 1) h rfl
  have h4 : x + 4 ∉ S := fun h => hind (x + 4) h x hx (by fin_cases x <;> decide)
  have hmem : ∀ y : Fin 5, y = x ∨ y = x + 1 ∨ y = x + 2 ∨ y = x + 3 ∨ y = x + 4 := by
    intro y; fin_cases x <;> fin_cases y <;> decide
  by_cases h2 : x + 2 ∈ S
  · have h3 : x + 3 ∉ S := fun h => hind (x + 2) h2 (x + 3) h (by fin_cases x <;> decide)
    refine ⟨x + 1, Or.inl ?_⟩
    ext y
    have e1 : x + 1 + 4 = x := by fin_cases x <;> decide
    have e2 : x + 1 + 1 = x + 2 := by fin_cases x <;> decide
    rw [e1, e2, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hy
      rcases hmem y with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hy h1
      · exact Or.inr rfl
      · exact absurd hy h3
      · exact absurd hy h4
    · rintro (rfl | rfl) <;> assumption
  · by_cases h3 : x + 3 ∈ S
    · refine ⟨x + 4, Or.inl ?_⟩
      ext y
      have e1 : x + 4 + 4 = x + 3 := by fin_cases x <;> decide
      have e2 : x + 4 + 1 = x := by fin_cases x <;> decide
      rw [e1, e2, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hy
        rcases hmem y with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr rfl
        · exact absurd hy h1
        · exact absurd hy h2
        · exact Or.inl rfl
        · exact absurd hy h4
      · rintro (rfl | rfl) <;> assumption
    · refine ⟨x + 1, Or.inr ?_⟩
      ext y
      have e1 : x + 1 + 4 = x := by fin_cases x <;> decide
      rw [e1, Finset.mem_singleton]
      constructor
      · intro hy
        rcases hmem y with rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact absurd hy h1
        · exact absurd hy h2
        · exact absurd hy h3
        · exact absurd hy h4
      · rintro rfl; exact hx

-- Häggkvist's theorem: a triangle-free graph with δ > 3n/8 containing a C_5 is homomorphic to C_5.
lemma haggkvist_of_C5 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (hdeg : ∀ v : V, 3 * Fintype.card V < 8 * ((univ : Finset V).filter (G.Adj v)).card)
    (v : Fin 5 → V) (hv : ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) :
    ∃ c : V → Fin 5, ∀ u w, G.Adj u w → c u + 1 = c w ∨ c w + 1 = c u := by
  classical
  set n := Fintype.card V with hn
  let A : Fin 5 → Finset V := fun i =>
    (univ : Finset V).filter (fun x => G.Adj x (v (i + 4)) ∧ G.Adj x (v (i + 1)))
  have hv_adj_prev : ∀ i : Fin 5, G.Adj (v i) (v (i + 4)) := by
    intro i
    have h := hv (i + 4)
    have e : i + 4 + 1 = i := by fin_cases i <;> decide
    rw [e] at h; exact h.symm
  have hv_mem : ∀ i : Fin 5, v i ∈ A i := by
    intro i
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hv_adj_prev i, hv i⟩
  -- No vertex is adjacent to two consecutive vertices of the C_5
  have hno_consec : ∀ (x : V) (i : Fin 5), ¬ (G.Adj x (v i) ∧ G.Adj x (v (i + 1))) := by
    intro x i ⟨h1, h2⟩
    exact hcf {x, v i, v (i + 1)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, h2, hv i⟩)
  -- The 5 sets A i are pairwise disjoint
  have hA_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hxi).2
    obtain ⟨h3, h4⟩ := (Finset.mem_filter.mp hxj).2
    have hcases : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by
      fin_cases i <;> fin_cases j <;> simp_all
    rcases hcases with rfl | rfl | rfl | rfl
    · have e : i + 1 + 4 = i := by fin_cases i <;> decide
      have e2 : i + 4 + 1 = i := by fin_cases i <;> decide
      rw [e] at h3
      exact hno_consec x (i + 4) ⟨h1, by rw [e2]; exact h3⟩
    · have e2 : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
      have e3 : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
      rw [e2] at h4
      exact hno_consec x (i + 3) ⟨h4, by rw [e3]; exact h1⟩
    · have e : i + 3 + 4 = i + 2 := by fin_cases i <;> decide
      rw [e] at h3
      exact hno_consec x (i + 1) ⟨h2, by
        have e2 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
        rw [e2]; exact h3⟩
    · have e : i + 4 + 1 = i := by fin_cases i <;> decide
      rw [e] at h4
      exact hno_consec x i ⟨h4, h2⟩
  -- Adjacency inside A is restricted to consecutive indices
  have hA_adj : ∀ (i j : Fin 5) (x : V), x ∈ A i → ∀ y ∈ A j, G.Adj x y →
      i + 1 = j ∨ j + 1 = i := by
    intro i j x hxi y hyj hxy
    obtain ⟨hx1, hx2⟩ := (Finset.mem_filter.mp hxi).2
    obtain ⟨hy1, hy2⟩ := (Finset.mem_filter.mp hyj).2
    by_contra hnot
    have hcases : j = i ∨ j = i + 2 ∨ j = i + 3 := by
      fin_cases i <;> fin_cases j <;> simp_all
    rcases hcases with rfl | rfl | rfl
    · exact hcf {x, y, v (j + 1)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hx2, hy2⟩)
    · have e : i + 2 + 4 = i + 1 := by fin_cases i <;> decide
      rw [e] at hy1
      exact hcf {x, y, v (i + 1)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hx2, hy1⟩)
    · have e : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
      rw [e] at hy2
      exact hcf {x, y, v (i + 4)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hx1, hy2⟩)
  -- Union Aall and remainder R
  set Aall := (univ : Finset (Fin 5)).biUnion A with hAall
  set R := (univ : Finset V) \ Aall with hR
  have hdisj_AR : Disjoint Aall R := Finset.disjoint_sdiff
  have hunion_AR : Aall ∪ R = univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hAR_card : Aall.card + R.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj_AR, hunion_AR, Finset.card_univ]
  -- Count edges between C_5 and V to prove 8 * R.card + 5 ≤ n
  have hR_small : 8 * R.card + 5 ≤ n := by
    have hcnt_x : ∀ x : V, ((univ : Finset (Fin 5)).filter (fun i => G.Adj x (v i))).card ≤
        if x ∈ Aall then 2 else 1 := by
      intro x
      set T := (univ : Finset (Fin 5)).filter (fun i => G.Adj x (v i))
      have hTind : ∀ a ∈ T, ∀ b ∈ T, a + 1 ≠ b := by
        intro a ha b hb hab
        have h1 := (Finset.mem_filter.mp ha).2
        have h2 := (Finset.mem_filter.mp hb).2
        rw [← hab] at h2
        exact hno_consec x a ⟨h1, h2⟩
      have hT_le2 : T.card ≤ 2 := by
        rcases T.eq_empty_or_nonempty with hTe | hTne
        · simp [hTe]
        · obtain ⟨i, hi | hi⟩ := fin5_indep_classify T hTne hTind
          · rw [hi]; exact Finset.card_le_two
          · rw [hi, Finset.card_singleton]; omega
      split_ifs with hxA
      · exact hT_le2
      · by_contra hgt
        have hT2 : T.card = 2 := by omega
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i, hi | hi⟩ := fin5_indep_classify T hTne hTind
        · have hxAi : x ∈ A i := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
            have m1 : i + 4 ∈ T := by rw [hi]; simp
            have m2 : i + 1 ∈ T := by rw [hi]; simp
            exact ⟨(Finset.mem_filter.mp m1).2, (Finset.mem_filter.mp m2).2⟩
          exact hxA (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxAi⟩)
        · rw [hi, Finset.card_singleton] at hT2; omega
    have hdouble : ∑ i : Fin 5, ((univ : Finset V).filter (G.Adj (v i))).card =
        ∑ x : V, ((univ : Finset (Fin 5)).filter (fun i => G.Adj x (v i))).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [G.adj_comm]
    have hupper : ∑ i : Fin 5, ((univ : Finset V).filter (G.Adj (v i))).card ≤ 2 * Aall.card + R.card := by
      rw [hdouble]
      calc ∑ x : V, ((univ : Finset (Fin 5)).filter (fun i => G.Adj x (v i))).card
          ≤ ∑ x : V, (if x ∈ Aall then 2 else 1) := Finset.sum_le_sum fun x _ => hcnt_x x
        _ = ∑ x ∈ Aall, 2 + ∑ x ∈ R, 1 := by
            rw [← hunion_AR, Finset.sum_union hdisj_AR]
            congr 1
            · refine Finset.sum_congr rfl fun x hx => by simp [hx]
            · refine Finset.sum_congr rfl fun x hx => ?_
              have hx' : x ∉ Aall := Finset.disjoint_right.mp hdisj_AR hx
              simp [hx']
        _ = 2 * Aall.card + R.card := by
            rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]; ring
    have hlower : 5 * (3 * n + 1) ≤ 8 * ∑ i : Fin 5, ((univ : Finset V).filter (G.Adj (v i))).card := by
      calc 5 * (3 * n + 1) = ∑ _i : Fin 5, (3 * n + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ i : Fin 5, 8 * ((univ : Finset V).filter (G.Adj (v i))).card :=
            Finset.sum_le_sum fun i _ => hdeg (v i)
        _ = 8 * ∑ i : Fin 5, ((univ : Finset V).filter (G.Adj (v i))).card := by rw [Finset.mul_sum]
    omega
  -- Key triple-disjointness contradiction lemma
  have htriple : ∀ x y z : V, G.Adj x y →
      Disjoint (Aall.filter (G.Adj x)) (Aall.filter (G.Adj y)) →
      Disjoint (Aall.filter (G.Adj x)) (Aall.filter (G.Adj z)) →
      Disjoint (Aall.filter (G.Adj y)) (Aall.filter (G.Adj z)) → False := by
    intro x y z hxy hdxy hdxz hdyz
    have hdeg_split : ∀ w : V, ((univ : Finset V).filter (G.Adj w)).card =
        (Aall.filter (G.Adj w)).card + (R.filter (G.Adj w)).card := by
      intro w
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_AR),
        ← Finset.filter_union, hunion_AR]
    have hA3 : (Aall.filter (G.Adj x)).card + (Aall.filter (G.Adj y)).card +
        (Aall.filter (G.Adj z)).card ≤ Aall.card := by
      have hd12 : Disjoint (Aall.filter (G.Adj x) ∪ Aall.filter (G.Adj y)) (Aall.filter (G.Adj z)) :=
        Finset.disjoint_union_left.mpr ⟨hdxz, hdyz⟩
      have hsub : Aall.filter (G.Adj x) ∪ Aall.filter (G.Adj y) ∪ Aall.filter (G.Adj z) ⊆ Aall :=
        Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (Finset.filter_subset _ _)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hdxy] at hc
      exact hc
    have hRxy : (R.filter (G.Adj x)).card + (R.filter (G.Adj y)).card ≤ R.card := by
      have hd : Disjoint (R.filter (G.Adj x)) (R.filter (G.Adj y)) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        exact hcf {x, y, t} (SimpleGraph.is3Clique_triple_iff.mpr
          ⟨hxy, (Finset.mem_filter.mp ht1).2, (Finset.mem_filter.mp ht2).2⟩)
      have hsub : R.filter (G.Adj x) ∪ R.filter (G.Adj y) ⊆ R :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd] at hc
      exact hc
    have hRz : (R.filter (G.Adj z)).card ≤ R.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hdx := hdeg x
    have hdy := hdeg y
    have hdz := hdeg z
    rw [hdeg_split x] at hdx
    rw [hdeg_split y] at hdy
    rw [hdeg_split z] at hdz
    omega
  -- Helper: adjacent vertices have disjoint Aall-neighborhoods
  have hdisj_of_adj : ∀ x y : V, G.Adj x y →
      Disjoint (Aall.filter (G.Adj x)) (Aall.filter (G.Adj y)) := by
    intro x y hxy
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    exact hcf {x, y, t} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨hxy, (Finset.mem_filter.mp ht1).2, (Finset.mem_filter.mp ht2).2⟩)
  -- For each x : V, define S(x) = {i : Fin 5 | ∃ u ∈ A i, G.Adj x u}
  let S : V → Finset (Fin 5) := fun x =>
    (univ : Finset (Fin 5)).filter (fun i => ∃ u ∈ A i, G.Adj x u)
  -- Every vertex x has S(x) nonempty
  have hS_ne : ∀ x : V, (S x).Nonempty := by
    intro x
    have hdeg_split : ((univ : Finset V).filter (G.Adj x)).card =
        (Aall.filter (G.Adj x)).card + (R.filter (G.Adj x)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_AR),
        ← Finset.filter_union, hunion_AR]
    have hdx := hdeg x
    rw [hdeg_split] at hdx
    have hRx : (R.filter (G.Adj x)).card ≤ R.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hpos : 0 < (Aall.filter (G.Adj x)).card := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    obtain ⟨huA, hxu⟩ := Finset.mem_filter.mp hu
    obtain ⟨i, -, hui⟩ := Finset.mem_biUnion.mp huA
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hui, hxu⟩⟩
  -- For every x, S(x) is independent in C_5 (no i and i + 1 both in S(x))
  have hS_ind : ∀ x : V, ∀ a ∈ S x, ∀ b ∈ S x, a + 1 ≠ b := by
    intro x a ha b hb hab
    subst hab
    obtain ⟨u, hua, hxu⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨w, hwb, hxw⟩ := (Finset.mem_filter.mp hb).2
    have hdisj_uw : Disjoint (Aall.filter (G.Adj u)) (Aall.filter (G.Adj w)) := by
      rw [Finset.disjoint_left]
      intro t htu htw
      obtain ⟨htA, hut⟩ := Finset.mem_filter.mp htu
      obtain ⟨-, hwt⟩ := Finset.mem_filter.mp htw
      obtain ⟨k, -, htk⟩ := Finset.mem_biUnion.mp htA
      have h1 := hA_adj a k u hua t htk hut
      have h2 := hA_adj (a + 1) k w hwb t htk hwt
      have hcontra : ∀ a k : Fin 5, (a + 1 = k ∨ k + 1 = a) →
          (a + 1 + 1 = k ∨ k + 1 = a + 1) → False := by decide
      exact hcontra a k h1 h2
    exact htriple x u w hxu (hdisj_of_adj x u hxu) (hdisj_of_adj x w hxw) hdisj_uw
  -- For any adjacent x, y, S(x) ∪ S(y) hits {j + 4, j + 1} for every j : Fin 5
  have hS_hit : ∀ x y : V, G.Adj x y → ∀ j : Fin 5, j + 4 ∈ S x ∪ S y ∨ j + 1 ∈ S x ∪ S y := by
    intro x y hxy j
    by_contra hmiss
    push Not at hmiss
    obtain ⟨hm1, hm2⟩ := hmiss
    have hdj : ∀ w : V, j + 4 ∉ S w → j + 1 ∉ S w →
        Disjoint (Aall.filter (G.Adj w)) (Aall.filter (G.Adj (v j))) := by
      intro w h1 h2
      rw [Finset.disjoint_left]
      intro t htw htv
      obtain ⟨htA, hwt⟩ := Finset.mem_filter.mp htw
      obtain ⟨-, hvt⟩ := Finset.mem_filter.mp htv
      obtain ⟨k, -, htk⟩ := Finset.mem_biUnion.mp htA
      have hk := hA_adj j k (v j) (hv_mem j) t htk hvt
      rcases hk with rfl | hk2
      · exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, htk, hwt⟩)
      · have hprev : ∀ j k : Fin 5, k + 1 = j → k = j + 4 := by decide
        have ek : k = j + 4 := hprev j k hk2
        subst ek
        exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, htk, hwt⟩)
    have hx1 : j + 4 ∉ S x := fun h => hm1 (Finset.mem_union_left _ h)
    have hx2 : j + 1 ∉ S x := fun h => hm2 (Finset.mem_union_left _ h)
    have hy1 : j + 4 ∉ S y := fun h => hm1 (Finset.mem_union_right _ h)
    have hy2 : j + 1 ∉ S y := fun h => hm2 (Finset.mem_union_right _ h)
    exact htriple x y (v j) hxy (hdisj_of_adj x y hxy) (hdj x hx1 hx2) (hdj y hy1 hy2)
  -- Assign every vertex x a color c(x) : Fin 5 directly from S(x)!
  -- Notice that for x ∈ A i, S(x) ⊆ {i + 4, i + 1} (and in fact v (i+4) ∈ A (i+4), v (i+1) ∈ A (i+1),
  -- so S(x) = {i + 4, i + 1} automatically!). So ONE uniform formula handles ALL vertices x : V!
  let c : V → Fin 5 := fun x =>
    Classical.choose (fin5_indep_classify (S x) (hS_ne x) (hS_ind x))
  have hc_spec : ∀ x : V, S x = {c x + 4, c x + 1} ∨ S x = {c x + 4} :=
    fun x => Classical.choose_spec (fin5_indep_classify (S x) (hS_ne x) (hS_ind x))
  refine ⟨c, fun x y hxy => ?_⟩
  exact fin5_haggkvist_check (S x) (S y) (hS_hit x y hxy) (c x) (c y) (hc_spec x) (hc_spec y)



lemma haggkvist_min_deg_le_three_eighths {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hnoC5 : ¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) :
    ∃ v : V, 8 * (G.neighborSet v).ncard ≤ 3 * Fintype.card V := by
  classical
  by_contra hall
  push Not at hall
  have hdeg' : ∀ v : V, 3 * Fintype.card V < 8 * #((Finset.univ : Finset V).filter (G.Adj v)) := by
    intro v; rw [← ncard_neighborSet_eq_card_filter]; exact hall v
  rcases bipartite_or_C5 G hTF hdeg' with hC5 | ⟨v, hv⟩
  · exact hnoC5 hC5
  · exact hnoC5 (haggkvist_of_C5 G hTF hdeg' v hv)

/- ## Section 9: Case A cut elimination & Case B exact quadratic + cubic walk-counting bounds -/

private lemma card_filter_not_adj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    #((Finset.univ : Finset V).filter (fun w => ¬ G.Adj u w)) +
      #((Finset.univ : Finset V).filter (G.Adj u)) = Fintype.card V := by
  have hdisj : Disjoint ((Finset.univ : Finset V).filter (fun w => ¬ G.Adj u w))
      ((Finset.univ : Finset V).filter (G.Adj u)) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.univ : Finset V).filter (fun w => ¬ G.Adj u w) ∪
      (Finset.univ : Finset V).filter (G.Adj u) = Finset.univ := by
    ext w; simp [em']
  rw [hunion, Finset.card_univ]

lemma caseA_cut_sparse_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u w : V)
    (hcov : Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard)
    (hcut : 50 * (G.neighborSet u \ G.neighborSet w).ncard *
      (Fintype.card V / 2 - (G.neighborSet u).ncard) ≤ Fintype.card V ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  set n := Fintype.card V
  set k := n / 2
  let Nu : Finset V := (Finset.univ : Finset V).filter (G.Adj u)
  let Nw : Finset V := (Finset.univ : Finset V).filter (G.Adj w)
  have hNu_eq : (G.neighborSet u).ncard = #Nu := ncard_neighborSet_eq_card_filter G u
  have hU_eq : (G.neighborSet u ∪ G.neighborSet w).ncard = #(Nu ∪ Nw) := by
    have : G.neighborSet u ∪ G.neighborSet w = ((Nu ∪ Nw : Finset V) : Set V) := by
      ext z; simp [Nu, Nw, SimpleGraph.mem_neighborSet]
    rw [this, Set.ncard_coe_finset]
  have hDiff_eq : (G.neighborSet u \ G.neighborSet w).ncard = #(Nu \ Nw) := by
    have : G.neighborSet u \ G.neighborSet w = ((Nu \ Nw : Finset V) : Set V) := by
      ext z; simp [Nu, Nw, SimpleGraph.mem_neighborSet]
    rw [this, Set.ncard_coe_finset]
  have hdu : 5 * #Nu < 2 * n := by rw [← hNu_eq]; exact deg_lt_two_fifths_of_alpha G hTF hα u
  have hdu_lt_k : #Nu ≤ k := by omega
  have hcov_k : k ≤ #(Nu ∪ Nw) := by omega
  have hdisj : Disjoint Nu (Nw \ Nu) := Finset.disjoint_sdiff
  have hunion : Nu ∪ (Nw \ Nu) = Nu ∪ Nw := Finset.union_sdiff_self_eq_union
  have hcard_sdiff : k - #Nu ≤ #(Nw \ Nu) := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion] at this; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard_sdiff
  have hdisjT : Disjoint Nu T := hdisj.mono_right hTsub
  have hcard_S : #(Nu ∪ T) = k := by rw [Finset.card_union_of_disjoint hdisjT, hTcard]; omega
  refine ⟨((Nu ∪ T : Finset V) : Set V), by rw [Set.ncard_coe_finset, hcard_S]; omega, ?_⟩
  have hNu_indep : ∀ x ∈ Nu, ∀ y ∈ Nu, ¬ G.Adj x y := filter_adj_indep hTF Finset.univ u
  have hT_indep : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y := fun x hx y hy =>
    filter_adj_indep hTF Finset.univ w x (Finset.mem_sdiff.mp (hTsub hx)).1 y
      (Finset.mem_sdiff.mp (hTsub hy)).1
  have h2e := two_mul_induce_edgeSet_ncard G (Nu ∪ T)
  rw [sum_adj_union_indep G hdisjT hNu_indep] at h2e
  have hTT : ∑ x ∈ T, #(T.filter (G.Adj x)) = 0 := by
    apply Finset.sum_eq_zero; intro x hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy; exact hT_indep x hx y hy
  have hcross : ∑ x ∈ T, #(Nu.filter (G.Adj x)) ≤ #T * #(Nu \ Nw) := by
    calc ∑ x ∈ T, #(Nu.filter (G.Adj x))
        ≤ ∑ _x ∈ T, #(Nu \ Nw) := by
          apply Finset.sum_le_sum; intro x hx
          apply Finset.card_le_card; intro y hy
          have hyNu := (Finset.mem_filter.mp hy).1
          have hxy := (Finset.mem_filter.mp hy).2
          have hxNw := (Finset.mem_sdiff.mp (hTsub hx)).1
          refine Finset.mem_sdiff.mpr ⟨hyNu, fun hyNw => ?_⟩
          exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hxNw).2 hxy
            (Finset.mem_filter.mp hyNw).2
      _ = #T * #(Nu \ Nw) := by rw [Finset.sum_const, smul_eq_mul]
  rw [hNu_eq, hDiff_eq] at hcut
  nlinarith

lemma caseA_common_nbhd_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u w : V)
    (hcut : Fintype.card V ^ 2 < 50 * (G.neighborSet u \ G.neighborSet w).ncard *
      (Fintype.card V / 2 - (G.neighborSet u).ncard)) :
    50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * Fintype.card V := by
  set n := Fintype.card V
  let Nu : Finset V := (Finset.univ : Finset V).filter (G.Adj u)
  let Nw : Finset V := (Finset.univ : Finset V).filter (G.Adj w)
  have hNu : (G.neighborSet u).ncard = #Nu := ncard_neighborSet_eq_card_filter G u
  have hDiff : (G.neighborSet u \ G.neighborSet w).ncard = #(Nu \ Nw) := by
    have : G.neighborSet u \ G.neighborSet w = ((Nu \ Nw : Finset V) : Set V) := by
      ext z; simp [Nu, Nw, SimpleGraph.mem_neighborSet]
    rw [this, Set.ncard_coe_finset]
  have hInter : (G.neighborSet u ∩ G.neighborSet w).ncard = #(Nu ∩ Nw) := by
    have : G.neighborSet u ∩ G.neighborSet w = ((Nu ∩ Nw : Finset V) : Set V) := by
      ext z; simp [Nu, Nw, SimpleGraph.mem_neighborSet]
    rw [this, Set.ncard_coe_finset]
  have hpart : #(Nu \ Nw) + #(Nu ∩ Nw) = #Nu := Finset.card_sdiff_add_card_inter Nu Nw
  rw [hNu, hDiff] at hcut
  rw [hInter]
  set d := #Nu; set c := #(Nu ∩ Nw); set a := #(Nu \ Nw)
  set k := n / 2
  have h2k : 2 * k ≤ n := Nat.mul_div_le n 2
  have h1 : (n : ℤ) ^ 2 < 50 * (a : ℤ) * ((k : ℤ) - (d : ℤ)) := by
    have hdk : d ≤ k := by
      have := deg_lt_two_fifths_of_alpha G hTF hα u; rw [hNu] at this; omega
    have : ((n ^ 2 : ℕ) : ℤ) < ((50 * a * (k - d) : ℕ) : ℤ) := Nat.cast_lt.mpr hcut
    push_cast [Nat.cast_sub hdk] at this; linarith
  have h2 : 4 * (a : ℤ) * ((k : ℤ) - (d : ℤ)) ≤ ((k : ℤ) - (c : ℤ)) ^ 2 := by
    have hsum : (a : ℤ) + ((k : ℤ) - (d : ℤ)) = (k : ℤ) - (c : ℤ) := by omega
    nlinarith [sq_nonneg ((a : ℤ) - ((k : ℤ) - (d : ℤ)))]
  have h3 : 4 * (n : ℤ) ^ 2 < 50 * ((k : ℤ) - (c : ℤ)) ^ 2 := by linarith
  have h4 : 8 * (n : ℤ) ^ 2 < 25 * ((n : ℤ) - 2 * (c : ℤ)) ^ 2 := by
    have hnn : (0 : ℤ) ≤ (k : ℤ) - (c : ℤ) := by
      have : c ≤ d := by omega
      have := deg_lt_two_fifths_of_alpha G hTF hα u; rw [hNu] at this; omega
    have hle : 2 * ((k : ℤ) - (c : ℤ)) ≤ (n : ℤ) - 2 * (c : ℤ) := by omega
    nlinarith
  by_contra hge; push Not at hge
  have hc_ge : 11 * (n : ℤ) ≤ 50 * (c : ℤ) := by exact_mod_cast hge
  have hc_le : 2 * (c : ℤ) ≤ (n : ℤ) := by
    have := deg_lt_two_fifths_of_alpha G hTF hα u; rw [hNu] at this; omega
  have hrem : 25 * ((n : ℤ) - 2 * (c : ℤ)) ≤ 14 * (n : ℤ) := by linarith
  have hsq : 25 * (25 * ((n : ℤ) - 2 * (c : ℤ))) ^ 2 ≤ 25 * (14 * (n : ℤ)) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    nlinarith
  nlinarith

/-- Exact Case B quadratic walk-counting bound: `10 * n * e < 6 * D + n ^ 3`. -/
lemma caseB_quad_moment {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hn : 0 < Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V) :
    10 * Fintype.card V * G.edgeSet.ncard <
      6 * (∑ v, (G.neighborSet v).ncard ^ 2) + Fintype.card V ^ 3 := by
  set n := Fintype.card V
  set e := G.edgeSet.ncard
  let d : V → ℕ := fun v => #((Finset.univ : Finset V).filter (G.Adj v))
  have hd : ∀ v, (G.neighborSet v).ncard = d v := ncard_neighborSet_eq_card_filter G
  have hsum_d : ∑ v : V, d v = 2 * e := by
    have h := two_mul_edgeSet_ncard G
    change 2 * e = ∑ v : V, (G.neighborSet v).ncard at h
    rw [h]; apply Finset.sum_congr rfl; intro v _; exact (hd v).symm
  set D := ∑ v : V, d v ^ 2
  have hD_eq : (∑ v : V, (G.neighborSet v).ncard ^ 2) = D := by
    apply Finset.sum_congr rfl; intro v _; rw [hd v]
  rw [hD_eq]
  let P : Finset (V × V) := (Finset.univ : Finset (V × V)).filter (fun p => ¬ G.Adj p.1 p.2)
  have hP_ne : P.Nonempty := by
    obtain ⟨v0, _⟩ := Finset.card_pos.mp (show 0 < #(Finset.univ : Finset V) by simpa using hn)
    exact ⟨(v0, v0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.loopless.irrefl v0⟩⟩
  have hper : ∀ p ∈ P,
      2 * (d p.1 + d p.2 - #(((Finset.univ : Finset V).filter (G.Adj p.1)) ∩
        ((Finset.univ : Finset V).filter (G.Adj p.2)))) < n := by
    intro p hp
    have hnp : ¬ G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
    have hlt := hB p.1 p.2 hnp
    have hU : (G.neighborSet p.1 ∪ G.neighborSet p.2).ncard =
        #(((Finset.univ : Finset V).filter (G.Adj p.1)) ∪
          ((Finset.univ : Finset V).filter (G.Adj p.2))) := by
      have : G.neighborSet p.1 ∪ G.neighborSet p.2 =
          ((((Finset.univ : Finset V).filter (G.Adj p.1)) ∪
            ((Finset.univ : Finset V).filter (G.Adj p.2)) : Finset V) : Set V) := by
        ext z; simp [SimpleGraph.mem_neighborSet]
      rw [this, Set.ncard_coe_finset]
    have hie := Finset.card_union_add_card_inter
      ((Finset.univ : Finset V).filter (G.Adj p.1))
      ((Finset.univ : Finset V).filter (G.Adj p.2))
    rw [hU] at hlt; dsimp [d]; omega
  have hsum_lt : (∑ p ∈ P, ((2 * (d p.1 : ℤ) + 2 * (d p.2 : ℤ) -
      2 * (#(((Finset.univ : Finset V).filter (G.Adj p.1)) ∩
        ((Finset.univ : Finset V).filter (G.Adj p.2))) : ℤ)))) < ∑ _p ∈ P, (n : ℤ) := by
    apply Finset.sum_lt_sum_of_nonempty hP_ne
    intro p hp
    have h := hper p hp
    have hle : #(((Finset.univ : Finset V).filter (G.Adj p.1)) ∩
        ((Finset.univ : Finset V).filter (G.Adj p.2))) ≤ d p.1 + d p.2 := by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := (Finset.univ : Finset V).filter (G.Adj p.1))
        (s₂ := (Finset.univ : Finset V).filter (G.Adj p.2)))
      dsimp [d]; omega
    omega
  have hP_card : (#P : ℤ) = (n : ℤ) ^ 2 - 2 * (e : ℤ) := by
    have h1 : #P = ∑ u : V, (n - d u) := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro u _
      have hcomp : ∑ w : V, (if ¬ G.Adj u w then 1 else 0) = #((Finset.univ : Finset V).filter (fun w => ¬ G.Adj u w)) :=
        (Finset.card_filter _ _).symm
      rw [hcomp]
      have htot := card_filter_not_adj G u
      dsimp [d]; omega
    have hle : ∀ u : V, d u ≤ n := fun u => (Finset.card_le_univ _).trans (by simp [n])
    have h2 : ((#P : ℕ) : ℤ) = ∑ u : V, ((n : ℤ) - (d u : ℤ)) := by
      rw [h1, Nat.cast_sum]; apply Finset.sum_congr rfl; intro u _; exact Nat.cast_sub (hle u)
    rw [h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (∑ u : V, (d u : ℤ)) = 2 * (e : ℤ) := by exact_mod_cast hsum_d
    rw [this]; dsimp [n]; ring
  have hsum_d1 : (∑ p ∈ P, (d p.1 : ℤ)) = 2 * (n : ℤ) * (e : ℤ) - (D : ℤ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hinner : ∀ u : V, (∑ w : V, if ¬ G.Adj u w then (d u : ℤ) else 0) =
        (d u : ℤ) * ((n : ℤ) - (d u : ℤ)) := by
      intro u
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have htot := card_filter_not_adj G u
      have hsub : (#((Finset.univ : Finset V).filter (fun w => ¬ G.Adj u w)) : ℤ) = (n : ℤ) - (d u : ℤ) := by
        dsimp [d] at *; omega
      rw [hsub]; ring
    simp_rw [hinner]
    have : (∑ u : V, (d u : ℤ) * ((n : ℤ) - (d u : ℤ))) =
        (n : ℤ) * (∑ u : V, (d u : ℤ)) - (∑ u : V, (d u : ℤ) ^ 2) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]; ring
    rw [this]
    have h1 : (∑ u : V, (d u : ℤ)) = 2 * (e : ℤ) := by exact_mod_cast hsum_d
    have h2 : (∑ u : V, (d u : ℤ) ^ 2) = (D : ℤ) := by simp [D]
    rw [h1, h2]; ring
  have hsum_d2 : (∑ p ∈ P, (d p.2 : ℤ)) = 2 * (n : ℤ) * (e : ℤ) - (D : ℤ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    have : (∑ w : V, ∑ u : V, if ¬ G.Adj u w then (d w : ℤ) else 0) =
        ∑ w : V, ∑ u : V, if ¬ G.Adj w u then (d w : ℤ) else 0 := by
      apply Finset.sum_congr rfl; intro w _; apply Finset.sum_congr rfl; intro u _
      simp [G.adj_comm]
    have h1' : (∑ w : V, ∑ u : V, if ¬ G.Adj w u then (d w : ℤ) else 0) =
        ∑ p ∈ P, (d p.1 : ℤ) := by rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [this, h1']
    exact hsum_d1
  have hsum_c : (∑ p ∈ P, (#(((Finset.univ : Finset V).filter (G.Adj p.1)) ∩
      ((Finset.univ : Finset V).filter (G.Adj p.2))) : ℤ)) = (D : ℤ) := by
    have hnat : (∑ p ∈ P, #(((Finset.univ : Finset V).filter (G.Adj p.1)) ∩
        ((Finset.univ : Finset V).filter (G.Adj p.2)))) = D := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      have hinner : ∀ u w : V,
          (if ¬ G.Adj u w then #(((Finset.univ : Finset V).filter (G.Adj u)) ∩
            ((Finset.univ : Finset V).filter (G.Adj w))) else 0) =
          ∑ z : V, if G.Adj u z ∧ G.Adj w z then 1 else 0 := by
        intro u w
        by_cases huw : G.Adj u w
        · simp only [huw, not_true_eq_false, ↓reduceIte]
          symm; apply Finset.sum_eq_zero; intro z _
          rw [ite_eq_right_iff]; rintro ⟨huz, hwz⟩
          exact (not_adj_of_cliqueFree_three hTF huw hwz huz).elim
        · simp only [huw, not_false_eq_true, ↓reduceIte, Finset.card_eq_sum_ones]
          rw [← Finset.sum_filter]
          congr 1; ext z; simp
      simp_rw [hinner]
      trans (∑ z : V, ∑ u : V, ∑ w : V, if G.Adj u z ∧ G.Adj w z then 1 else 0)
      · calc ∑ u : V, ∑ w : V, ∑ z : V, (if G.Adj u z ∧ G.Adj w z then 1 else 0)
            = ∑ u : V, ∑ z : V, ∑ w : V, (if G.Adj u z ∧ G.Adj w z then 1 else 0) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ z : V, ∑ u : V, ∑ w : V, (if G.Adj u z ∧ G.Adj w z then 1 else 0) :=
              Finset.sum_comm
      · apply Finset.sum_congr rfl; intro z _
        have hstep : ∀ u : V, (∑ w : V, if G.Adj u z ∧ G.Adj w z then 1 else 0) =
            if G.Adj z u then d z else 0 := by
          intro u
          by_cases huz : G.Adj z u
          · have huz' : G.Adj u z := (G.adj_comm z u).mp huz
            simp only [huz, huz', true_and, ↓reduceIte]
            dsimp [d]; rw [Finset.card_filter]
            apply Finset.sum_congr rfl; intro w _; simp [G.adj_comm]
          · have huz' : ¬ G.Adj u z := fun h => huz ((G.adj_comm u z).mp h)
            simp [huz, huz']
        simp_rw [hstep, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        dsimp [d]; ring
    exact_mod_cast hnat
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hsum_lt
  rw [hsum_d1, hsum_d2, hsum_c, hP_card] at hsum_lt
  have hcast : ((10 * n * e : ℕ) : ℤ) < ((6 * D + n ^ 3 : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast hcast

/-- Exact Case B cubic degree-moment bound: `3 n D + 8 e^2 < 2 n^2 e + 6 ∑ d(v)^3`. -/
lemma caseB_cubic_moment {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (he_pos : 0 < G.edgeSet.ncard)
    (hB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V) :
    3 * Fintype.card V * (∑ v, (G.neighborSet v).ncard ^ 2) + 8 * G.edgeSet.ncard ^ 2 <
      2 * Fintype.card V ^ 2 * G.edgeSet.ncard + 6 * (∑ v, (G.neighborSet v).ncard ^ 3) := by
  set n := Fintype.card V
  set e := G.edgeSet.ncard
  let d : V → ℕ := fun v => #((Finset.univ : Finset V).filter (G.Adj v))
  have hd : ∀ v, (G.neighborSet v).ncard = d v := ncard_neighborSet_eq_card_filter G
  have hsum_d : ∑ v : V, d v = 2 * e := by
    have h := two_mul_edgeSet_ncard G
    change 2 * e = ∑ v : V, (G.neighborSet v).ncard at h
    rw [h]; apply Finset.sum_congr rfl; intro v _; exact (hd v).symm
  set D := ∑ v : V, d v ^ 2
  set T := ∑ v : V, d v ^ 3
  have hD_eq : (∑ v : V, (G.neighborSet v).ncard ^ 2) = D := by
    apply Finset.sum_congr rfl; intro v _; rw [hd v]
  have hT_eq : (∑ v : V, (G.neighborSet v).ncard ^ 3) = T := by
    apply Finset.sum_congr rfl; intro v _; rw [hd v]
  rw [hD_eq, hT_eq]
  let P : Finset (V × V) := (Finset.univ : Finset (V × V)).filter (fun p => ¬ G.Adj p.1 p.2)
  have hex_pos : ∃ v0 : V, 0 < d v0 := by
    by_contra h0; push Not at h0
    have : ∑ v : V, d v = 0 := Finset.sum_eq_zero (fun v _ => by have := h0 v; omega)
    omega
  obtain ⟨v0, hv0⟩ := hex_pos
  have hle_all : ∀ p ∈ P,
      (d p.1 : ℤ) * (2 * (d p.1 : ℤ) + 2 * (d p.2 : ℤ) -
        2 * (#(((Finset.univ : Finset V).filter (G.Adj p.1)) ∩
          ((Finset.univ : Finset V).filter (G.Adj p.2))) : ℤ)) ≤
      (d p.1 : ℤ) * (n : ℤ) := by
    intro p hp
    have hlt := hB p.1 p.2 (Finset.mem_filter.mp hp).2
    have hU : (G.neighborSet p.1 ∪ G.neighborSet p.2).ncard =
        #(((Finset.univ : Finset V).filter (G.Adj p.1)) ∪
          ((Finset.univ : Finset V).filter (G.Adj p.2))) := by
      have : G.neighborSet p.1 ∪ G.neighborSet p.2 =
          ((((Finset.univ : Finset V).filter (G.Adj p.1)) ∪
            ((Finset.univ : Finset V).filter (G.Adj p.2)) : Finset V) : Set V) := by
        ext z; simp [SimpleGraph.mem_neighborSet]
      rw [this, Set.ncard_coe_finset]
    have hie := Finset.card_union_add_card_inter
      ((Finset.univ : Finset V).filter (G.Adj p.1))
      ((Finset.univ : Finset V).filter (G.Adj p.2))
    rw [hU] at hlt
    have hbound : 2 * (d p.1 : ℤ) + 2 * (d p.2 : ℤ) -
        2 * (#(((Finset.univ : Finset V).filter (G.Adj p.1)) ∩
          ((Finset.univ : Finset V).filter (G.Adj p.2))) : ℤ) < (n : ℤ) := by
      dsimp [d] at *; omega
    exact mul_le_mul_of_nonneg_left hbound.le (Nat.cast_nonneg _)
  have hstrict : (d v0 : ℤ) * (2 * (d v0 : ℤ) + 2 * (d v0 : ℤ) -
      2 * (#(((Finset.univ : Finset V).filter (G.Adj v0)) ∩
        ((Finset.univ : Finset V).filter (G.Adj v0))) : ℤ)) < (d v0 : ℤ) * (n : ℤ) := by
    have hlt := hB v0 v0 (G.loopless.irrefl v0)
    rw [Set.union_self, hd v0] at hlt
    rw [Finset.inter_self]
    have hpos : (0 : ℤ) < (d v0 : ℤ) := by exact_mod_cast hv0
    have hbound : 2 * (d v0 : ℤ) + 2 * (d v0 : ℤ) - 2 * (d v0 : ℤ) < (n : ℤ) := by omega
    exact mul_lt_mul_of_pos_left hbound hpos
  have hsum_lt := Finset.sum_lt_sum hle_all
    ⟨(v0, v0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.loopless.irrefl v0⟩, hstrict⟩
  let Edd : ℤ := ∑ u : V, ∑ w : V, if G.Adj u w then (d u : ℤ) * (d w : ℤ) else 0
  have hEdd_le : Edd ≤ (T : ℤ) := by
    have h2 : 2 * Edd ≤ 2 * (T : ℤ) := by
      have h1 : 2 * Edd ≤ ∑ u : V, ∑ w : V, if G.Adj u w then (d u : ℤ) ^ 2 + (d w : ℤ) ^ 2 else 0 := by
        dsimp [Edd]; rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro u _
        rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro w _
        split_ifs
        · nlinarith [sq_nonneg ((d u : ℤ) - (d w : ℤ))]
        · exact le_refl 0
      have h2eq : (∑ u : V, ∑ w : V, if G.Adj u w then (d u : ℤ) ^ 2 + (d w : ℤ) ^ 2 else 0) =
          2 * (T : ℤ) := by
        have hsplit : (∑ u : V, ∑ w : V, if G.Adj u w then (d u : ℤ) ^ 2 + (d w : ℤ) ^ 2 else 0) =
            (∑ u : V, ∑ w : V, if G.Adj u w then (d u : ℤ) ^ 2 else 0) +
            (∑ u : V, ∑ w : V, if G.Adj u w then (d w : ℤ) ^ 2 else 0) := by
          simp_rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro w _
          split_ifs <;> ring
        have hA : (∑ u : V, ∑ w : V, if G.Adj u w then (d u : ℤ) ^ 2 else 0) = (T : ℤ) := by
          have : ∀ u : V, (∑ w : V, if G.Adj u w then (d u : ℤ) ^ 2 else 0) = (d u : ℤ) ^ 3 := by
            intro u; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; dsimp [d]; ring
          simp_rw [this]; simp [T]
        have hB' : (∑ u : V, ∑ w : V, if G.Adj u w then (d w : ℤ) ^ 2 else 0) = (T : ℤ) := by
          rw [Finset.sum_comm]
          have : (∑ w : V, ∑ u : V, if G.Adj u w then (d w : ℤ) ^ 2 else 0) =
              ∑ w : V, ∑ u : V, if G.Adj w u then (d w : ℤ) ^ 2 else 0 := by
            apply Finset.sum_congr rfl; intro w _; apply Finset.sum_congr rfl; intro u _; simp [G.adj_comm]
          rw [this]; exact hA
        rw [hsplit, hA, hB']; ring
      linarith
    linarith
  have hRHS : (∑ p ∈ P, (d p.1 : ℤ) * (n : ℤ)) = (n : ℤ) * (2 * (n : ℤ) * (e : ℤ) - (D : ℤ)) := by
    rw [← Finset.sum_mul, Finset.sum_filter, Fintype.sum_prod_type]
    have hinner : ∀ u : V, (∑ w : V, if ¬ G.Adj u w then (d u : ℤ) else 0) =
        (d u : ℤ) * ((n : ℤ) - (d u : ℤ)) := by
      intro u; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have htot := card_filter_not_adj G u
      have hsub : (#((Finset.univ : Finset V).filter (fun w => ¬ G.Adj u w)) : ℤ) = (n : ℤ) - (d u : ℤ) := by
        dsimp [d] at *; omega
      rw [hsub]; ring
    simp_rw [hinner]
    have : (∑ u : V, (d u : ℤ) * ((n : ℤ) - (d u : ℤ))) =
        (n : ℤ) * (∑ u : V, (d u : ℤ)) - (∑ u : V, (d u : ℤ) ^ 2) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]; ring
    rw [this]
    have h1 : (∑ u : V, (d u : ℤ)) = 2 * (e : ℤ) := by exact_mod_cast hsum_d
    have h2 : (∑ u : V, (d u : ℤ) ^ 2) = (D : ℤ) := by simp [D]
    rw [h1, h2]; ring
  have hS1 : (∑ p ∈ P, (d p.1 : ℤ) * (d p.1 : ℤ)) = (n : ℤ) * (D : ℤ) - (T : ℤ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hinner : ∀ u : V, (∑ w : V, if ¬ G.Adj u w then (d u : ℤ) * (d u : ℤ) else 0) =
        (d u : ℤ) ^ 2 * ((n : ℤ) - (d u : ℤ)) := by
      intro u; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have htot := card_filter_not_adj G u
      have hsub : (#((Finset.univ : Finset V).filter (fun w => ¬ G.Adj u w)) : ℤ) = (n : ℤ) - (d u : ℤ) := by
        dsimp [d] at *; omega
      rw [hsub]; ring
    simp_rw [hinner]
    have : (∑ u : V, (d u : ℤ) ^ 2 * ((n : ℤ) - (d u : ℤ))) =
        (n : ℤ) * (∑ u : V, (d u : ℤ) ^ 2) - (∑ u : V, (d u : ℤ) ^ 3) := by
      have hsub1 : (∑ u : V, (d u : ℤ) ^ 2 * (n : ℤ)) = (n : ℤ) * (∑ u : V, (d u : ℤ) ^ 2) := by
        rw [← Finset.sum_mul, mul_comm]
      have hsub2 : (∑ u : V, (d u : ℤ) ^ 2 * (d u : ℤ)) = ∑ u : V, (d u : ℤ) ^ 3 := by
        apply Finset.sum_congr rfl; intro u _; ring
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hsub1, hsub2]
    rw [this]
    have h1 : (∑ u : V, (d u : ℤ) ^ 2) = (D : ℤ) := by simp [D]
    have h2 : (∑ u : V, (d u : ℤ) ^ 3) = (T : ℤ) := by simp [T]
    rw [h1, h2]
  have hS2 : (∑ p ∈ P, (d p.1 : ℤ) * (d p.2 : ℤ)) = 4 * (e : ℤ) ^ 2 - Edd := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have htot : (∑ u : V, ∑ w : V, (d u : ℤ) * (d w : ℤ)) = 4 * (e : ℤ) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have h1 : (∑ u : V, (d u : ℤ)) = 2 * (e : ℤ) := by exact_mod_cast hsum_d
      rw [h1]; ring
    have hsplit : (∑ u : V, ∑ w : V, if ¬ G.Adj u w then (d u : ℤ) * (d w : ℤ) else 0) + Edd =
        ∑ u : V, ∑ w : V, (d u : ℤ) * (d w : ℤ) := by
      dsimp [Edd]; simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro w _
      by_cases h : G.Adj u w <;> simp [h]
    linarith
  have hS3 : (∑ p ∈ P, (d p.1 : ℤ) * (#(((Finset.univ : Finset V).filter (G.Adj p.1)) ∩
      ((Finset.univ : Finset V).filter (G.Adj p.2))) : ℤ)) = Edd := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hinner : ∀ u w : V,
        (if ¬ G.Adj u w then (d u : ℤ) * (#(((Finset.univ : Finset V).filter (G.Adj u)) ∩
          ((Finset.univ : Finset V).filter (G.Adj w))) : ℤ) else 0) =
        ∑ z : V, if G.Adj u z ∧ G.Adj w z then (d u : ℤ) else 0 := by
      intro u w
      by_cases huw : G.Adj u w
      · simp only [huw, not_true_eq_false, ↓reduceIte]
        symm; apply Finset.sum_eq_zero; intro z _
        rw [ite_eq_right_iff]; rintro ⟨huz, hwz⟩
        exact (not_adj_of_cliqueFree_three hTF huw hwz huz).elim
      · simp only [huw, not_false_eq_true, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have heq_f : (Finset.univ : Finset V).filter (fun z => G.Adj u z ∧ G.Adj w z) =
            (Finset.univ : Finset V).filter (G.Adj u) ∩ (Finset.univ : Finset V).filter (G.Adj w) := by
          ext z; simp
        rw [heq_f]
    simp_rw [hinner]
    trans (∑ u : V, ∑ z : V, ∑ w : V, if G.Adj u z ∧ G.Adj w z then (d u : ℤ) else 0)
    · apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
    · dsimp [Edd]; apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro z _
      by_cases huz : G.Adj u z
      · simp only [huz, true_and, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcz : #((Finset.univ : Finset V).filter (fun w => G.Adj w z)) = d z := by
          dsimp [d]; congr 1; ext w; simp [G.adj_comm]
        rw [hcz]; ring
      · simp [huz]
  have hLHS : (∑ p ∈ P, (d p.1 : ℤ) * (2 * (d p.1 : ℤ) + 2 * (d p.2 : ℤ) -
      2 * (#(((Finset.univ : Finset V).filter (G.Adj p.1)) ∩
        ((Finset.univ : Finset V).filter (G.Adj p.2))) : ℤ))) =
      2 * (∑ p ∈ P, (d p.1 : ℤ) * (d p.1 : ℤ)) +
      2 * (∑ p ∈ P, (d p.1 : ℤ) * (d p.2 : ℤ)) -
      2 * (∑ p ∈ P, (d p.1 : ℤ) * (#(((Finset.univ : Finset V).filter (G.Adj p.1)) ∩
        ((Finset.univ : Finset V).filter (G.Adj p.2))) : ℤ)) := by
    have : ∀ p ∈ P, (d p.1 : ℤ) * (2 * (d p.1 : ℤ) + 2 * (d p.2 : ℤ) -
        2 * (#(((Finset.univ : Finset V).filter (G.Adj p.1)) ∩
          ((Finset.univ : Finset V).filter (G.Adj p.2))) : ℤ)) =
        2 * ((d p.1 : ℤ) * (d p.1 : ℤ)) + 2 * ((d p.1 : ℤ) * (d p.2 : ℤ)) -
        2 * ((d p.1 : ℤ) * (#(((Finset.univ : Finset V).filter (G.Adj p.1)) ∩
          ((Finset.univ : Finset V).filter (G.Adj p.2))) : ℤ)) := fun p _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hLHS, hS1, hS2, hS3, hRHS] at hsum_lt
  have hcast : ((3 * n * D + 8 * e ^ 2 : ℕ) : ℤ) < ((2 * n ^ 2 * e + 6 * T : ℕ) : ℤ) := by
    push_cast; linarith [hsum_lt, hEdd_le]
  exact_mod_cast hcast

/-- Case B strict upper density ceiling: `1000 * e < 191 * n ^ 2` (`e < 0.191 n ^ 2`). -/
lemma caseB_edge_upper_bound {V : Type} [Fintype V] (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (hn : 0 < Fintype.card V)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hquad : 10 * Fintype.card V * G.edgeSet.ncard <
      6 * (∑ v, (G.neighborSet v).ncard ^ 2) + Fintype.card V ^ 3)
    (hcub : 3 * Fintype.card V * (∑ v, (G.neighborSet v).ncard ^ 2) + 8 * G.edgeSet.ncard ^ 2 <
      2 * Fintype.card V ^ 2 * G.edgeSet.ncard + 6 * (∑ v, (G.neighborSet v).ncard ^ 3)) :
    1000 * G.edgeSet.ncard < 191 * Fintype.card V ^ 2 := by
  set n := Fintype.card V
  set e := G.edgeSet.ncard
  set D := ∑ v : V, (G.neighborSet v).ncard ^ 2
  set T := ∑ v : V, (G.neighborSet v).ncard ^ 3
  have h5T : 5 * T ≤ 2 * n * D := by
    have : 5 * T = ∑ v : V, (5 * (G.neighborSet v).ncard) * (G.neighborSet v).ncard ^ 2 := by
      dsimp [T]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
    rw [this]
    calc ∑ v : V, (5 * (G.neighborSet v).ncard) * (G.neighborSet v).ncard ^ 2
        ≤ ∑ v : V, (2 * n) * (G.neighborSet v).ncard ^ 2 := by
          apply Finset.sum_le_sum; intro v _
          exact Nat.mul_le_mul_right _ (Nat.le_of_lt (deg_lt_two_fifths_of_alpha G hTF hα v))
      _ = 2 * n * D := by rw [← Finset.mul_sum]
  have h3nD : 3 * n * D + 40 * e ^ 2 < 10 * n ^ 2 * e := by
    change 3 * n * D + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * T at hcub
    nlinarith
  have hnq : 10 * n ^ 2 * e < 6 * n * D + n ^ 4 := by
    change 10 * n * e < 6 * D + n ^ 3 at hquad
    have := Nat.mul_lt_mul_of_pos_left hquad hn
    nlinarith
  have h80 : 80 * e ^ 2 < 10 * n ^ 2 * e + n ^ 4 := by nlinarith
  by_contra hge; push Not at hge
  have h1 : (80 : ℤ) * (e : ℤ) ^ 2 < 10 * (n : ℤ) ^ 2 * (e : ℤ) + (n : ℤ) ^ 4 := by exact_mod_cast h80
  have h2 : (191 : ℤ) * (n : ℤ) ^ 2 ≤ 1000 * (e : ℤ) := by exact_mod_cast hge
  have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hpoly : (0 : ℤ) ≤ (1000 * (e : ℤ) - 191 * (n : ℤ) ^ 2) *
      (80 * (1000 * (e : ℤ) + 191 * (n : ℤ) ^ 2) - 10000 * (n : ℤ) ^ 2) := by
    apply mul_nonneg <;> nlinarith
  nlinarith

lemma caseB_min_deg_lt_third {V : Type} [Fintype V] (G : SimpleGraph V)
    (hB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hquad : 10 * Fintype.card V * G.edgeSet.ncard <
      6 * (∑ v, (G.neighborSet v).ncard ^ 2) + Fintype.card V ^ 3) :
    ∃ v : V, 3 * (G.neighborSet v).ncard < Fintype.card V := by
  classical
  set n := Fintype.card V
  have hsum_d : ∑ v : V, (G.neighborSet v).ncard = 2 * G.edgeSet.ncard :=
    (two_mul_edgeSet_ncard G).symm
  have hpos_sum : (0 : ℤ) < ∑ v : V, ((3 * ((G.neighborSet v).ncard : ℤ) - (n : ℤ)) *
      (2 * ((G.neighborSet v).ncard : ℤ) - (n : ℤ))) := by
    have hexp : ∑ v : V, ((3 * ((G.neighborSet v).ncard : ℤ) - (n : ℤ)) *
        (2 * ((G.neighborSet v).ncard : ℤ) - (n : ℤ))) =
        6 * (∑ v : V, ((G.neighborSet v).ncard : ℤ) ^ 2) -
        5 * (n : ℤ) * (∑ v : V, ((G.neighborSet v).ncard : ℤ)) + (n : ℤ) ^ 3 := by
      have : ∀ v : V, (3 * ((G.neighborSet v).ncard : ℤ) - (n : ℤ)) *
          (2 * ((G.neighborSet v).ncard : ℤ) - (n : ℤ)) =
          6 * ((G.neighborSet v).ncard : ℤ) ^ 2 - 5 * (n : ℤ) * ((G.neighborSet v).ncard : ℤ) +
          (n : ℤ) ^ 2 := fun v => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [n]; ring
    rw [hexp]
    have hd_z : (∑ v : V, ((G.neighborSet v).ncard : ℤ)) = 2 * (G.edgeSet.ncard : ℤ) := by
      exact_mod_cast hsum_d
    have hD_z : (∑ v : V, ((G.neighborSet v).ncard : ℤ) ^ 2) =
        ((∑ v : V, (G.neighborSet v).ncard ^ 2 : ℕ) : ℤ) := by simp
    have hq_z : (10 : ℤ) * (n : ℤ) * (G.edgeSet.ncard : ℤ) <
        6 * ((∑ v : V, (G.neighborSet v).ncard ^ 2 : ℕ) : ℤ) + (n : ℤ) ^ 3 := by
      exact_mod_cast hquad
    rw [hd_z, hD_z]; linarith
  by_contra hge; push Not at hge
  have hle0 : (∑ v : V, ((3 * ((G.neighborSet v).ncard : ℤ) - (n : ℤ)) *
      (2 * ((G.neighborSet v).ncard : ℤ) - (n : ℤ)))) ≤ 0 := by
    apply Finset.sum_nonpos; intro v _
    have h2 : 2 * (G.neighborSet v).ncard < n := by
      have := hB v v (G.loopless.irrefl v); rwa [Set.union_self] at this
    have h3 : n ≤ 3 * (G.neighborSet v).ncard := hge v
    exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  linarith

/- ## Section 10: Main reduction -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4 V _ G hTF _ hhigh hmom
  classical
  by_contra hno
  push Not at hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := fun V' hV' => hno V' hV'
  have hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V :=
    fun I hI => five_mul_indep_lt_two_mul_card G hTF hH I hI
  have hn12 : 12 ≤ Fintype.card V := twelve_le_card G hTF hH
  have h934 : 934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard :=
    density_floor_of_moment G hmom
  have h3col : G.Colorable 3 → 3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard :=
    three_colorable_density_floor G hH
  have h4col : G.Colorable 4 → Fintype.card V ^ 2 < 9 * G.edgeSet.ncard :=
    four_colorable_density_floor G hH
  have hnoC5 : ¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u := by
    rintro ⟨φ, hφ⟩
    obtain ⟨V', hV1, hV2⟩ := hom_C5_sparse_half G φ hφ
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have h38 : ∃ v : V, 8 * (G.neighborSet v).ncard ≤ 3 * Fintype.card V :=
    haggkvist_min_deg_le_three_eighths G hTF hnoC5
  by_cases h514 : ∀ v : V, 5 * Fintype.card V ≤ 14 * (G.neighborSet v).ncard
  · obtain ⟨V', hV1, hV2⟩ := h1 V G hTF hn12 h934 hhigh hmom hα h3col h4col hnoC5 h514 h38
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  · push Not at h514
    by_cases h13 : ∀ v : V, Fintype.card V < 3 * (G.neighborSet v).ncard
    · obtain ⟨V', hV1, hV2⟩ := h2 V G hTF hn12 h934 hhigh hmom hα h3col h4col hnoC5 h13 h514
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    · push Not at h13
      by_cases hCaseA : ∃ u w : V, ¬ G.Adj u w ∧
          Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard
      · obtain ⟨u, w, hnuw, hcov⟩ := hCaseA
        have huw : u ≠ w := by
          intro heq; subst heq; rw [Set.union_self] at hcov
          have := deg_lt_two_fifths_of_alpha G hTF hα u; omega
        by_cases hcut1 : 50 * (G.neighborSet u \ G.neighborSet w).ncard *
            (Fintype.card V / 2 - (G.neighborSet u).ncard) ≤ Fintype.card V ^ 2
        · obtain ⟨V', hV1, hV2⟩ := caseA_cut_sparse_half G hTF hα u w hcov hcut1
          exact absurd hV2 (not_le.mpr (hH V' hV1))
        · push Not at hcut1
          by_cases hcut2 : 50 * (G.neighborSet w \ G.neighborSet u).ncard *
              (Fintype.card V / 2 - (G.neighborSet w).ncard) ≤ Fintype.card V ^ 2
          · have hcov' : Fintype.card V ≤ 2 * (G.neighborSet w ∪ G.neighborSet u).ncard := by
              rwa [Set.union_comm]
            obtain ⟨V', hV1, hV2⟩ := caseA_cut_sparse_half G hTF hα w u hcov' hcut2
            exact absurd hV2 (not_le.mpr (hH V' hV1))
          · push Not at hcut2
            have hinter : 50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * Fintype.card V :=
              caseA_common_nbhd_bound G hTF hα u w hcut1
            obtain ⟨V', hV1, hV2⟩ := h3 V G hTF hn12 h934 hhigh hmom hα h3col h4col hnoC5 h13
              ⟨u, w, huw, hnuw, hcov, hcut1, hcut2, hinter⟩
            exact absurd hV2 (not_le.mpr (hH V' hV1))
      · push Not at hCaseA
        have hquad := caseB_quad_moment G hTF (by omega) hCaseA
        have he_pos : 0 < G.edgeSet.ncard := by
          have : 0 < 934 * Fintype.card V ^ 2 := by positivity
          omega
        have hcub := caseB_cubic_moment G hTF he_pos hCaseA
        have h191 := caseB_edge_upper_bound G hTF (by omega) hα hquad hcub
        have hdeg3 := caseB_min_deg_lt_third G hCaseA hquad
        obtain ⟨V', hV1, hV2⟩ := h4 V G hTF hn12 h934 h191 hmom hα h3col h4col hnoC5
          hCaseA hquad hcub hdeg3
        exact absurd hV2 (not_le.mpr (hH V' hV1))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
