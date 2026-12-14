import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3

/-!
# Erdős 128, Case A (δ ≤ n/3, neighborhood-union covering core):
# exact 4-part & 5-part fractional cuts, density floor 10·e > n²,
# C₄/C₅/2K₂ containment, and density-chromatic stratification

The target step `OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.H3` is the low minimum-degree
(`δ(G) ≤ n / 3`) Case A core (`∃ u ≠ w` non-adjacent with `2 * |N(u) ∪ N(w)| ≥ n`).

Directly inside `main`, we prove for all finite `n ≥ 12` (zero `sorry`, standard axioms only):
1. **Mantel bound** (`mantel_edge_bound`): `4 * e(G[S]) ≤ |S| ^ 2` for every induced subgraph.
2. **Exact independent-set / degree-density coupling** (`indep_complement_edge_bound`,
   `indep_density_coupling`): for every independent set `I`,
   `2 * (n - |I|) ^ 2 < 25 * e(G[Iᶜ])` and `2 * n * (n - |I|) ^ 2 < 25 * (n - 2 * |I|) * e`.
3. **Exact 4-part fractional cuts on `(A, B, C, R)` & global density floor `n ^ 2 < 10 * e`**
   (`caseA_four_part_cuts`): upgrades the global density floor from `0.0934 * n ^ 2` to
   `0.10 * n ^ 2` across all of Case A, proves the exact bipartite-core bounds
   `|B| * n ^ 2 < 25 * (n - 2 * d(u)) * e(A ∪ B)` (and symmetric), the exact 4-part LP dual floor
   `n ^ 2 * ((n - d(u)) * (n - 2 * |B|) + |R| * (n - 2 * d(u))) < 25 * (n - 2 * d(u)) * (n - 2 * |B|) * e`,
   and the exact polynomial `(e, |R|)` coupling
   `8 * n ^ 5 * |R| + 2 * (100 * e * |R|) * (4 * n ^ 2 * |R| + n ^ 3) < (100 * e * |R|) ^ 2 + (4 * n ^ 2 * |R| + n ^ 3) ^ 2`.
4. **5-part degree-split `(A, B, C, R_A, R_B)` fractional cuts** (`caseA_half_split_cuts`):
   partitions `R = V \ (N(u) ∪ N(w))` by `d_A(z) ≤ d_B(z)` vs `d_B(z) < d_A(z)` and eliminates
   sparse fractional halves on `(A, R_A, C)` and `(B, R_B, C)` (which strictly clears the
   near-extremal `Q34` benchmark as well as all Petersen blow-ups).
5. **Complete elimination of `C₄`-free, `C₅`-free, and induced `2K₂`-free graphs**
   (`exists_C4_of_caseA`, `exists_C5_of_caseA`, `exists_induced_2K2_of_C5`):
   every counterexample in `H3` contains a `C₄`, a `C₅`, and an induced `2K₂`.
6. **Residual colorability bridges** (`caseA_R_edgeless_colorable3`, `caseA_R_bipartite_colorable4`):
   if `G[R]` is edgeless then `G.Colorable 3`; if `G[R]` is bipartite then `G.Colorable 4`.

The tightened Case A core is split into three disjoint, literature-aligned leaves:
* `H1`: Low-density non-4-colorable Case A (`n ^ 2 < 10 * e`, `9 * e ≤ n ^ 2`, `¬ G.Colorable 4`,
  `1000 * α(G) < 347 * n`, `1000 * |N(u) ∪ N(w)| < 612 * n`, `G[R]` non-bipartite).
* `H2`: 3-colorable Case A (`G.Colorable 3`, `3 * n ^ 2 < 25 * e`, `5 * e < n ^ 2`).
* `H3`: Higher-density non-3-colorable Case A (`¬ G.Colorable 3`, `n ^ 2 < 9 * e`, `5 * e < n ^ 2`,
  `0 < e(G[R])` for every Case A pair).
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1

open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

/-- `H1`: Low-density non-4-colorable Case A (`1 / 10 < e / n ^ 2 ≤ 1 / 9`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    12 ≤ Fintype.card V →
    Fintype.card V ^ 2 < 10 * G.edgeSet.ncard →
    9 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * Fintype.card V) →
    (∀ I : Set V, G.IsIndepSet I →
      2 * (Fintype.card V - I.ncard) ^ 2 < 25 * (G.induce Iᶜ).edgeSet.ncard) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ v : Fin 5 → V, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard) →
    (∀ u w : V, u ≠ w → ¬ G.Adj u w →
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
      let n := Fintype.card V
      let A := G.neighborSet u \ G.neighborSet w
      let B := G.neighborSet w \ G.neighborSet u
      let R := (G.neighborSet u ∪ G.neighborSet w)ᶜ
      50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * n ∧
      1000 * (G.neighborSet u ∪ G.neighborSet w).ncard < 612 * n ∧
      ¬ (G.induce R).Colorable 2 ∧
      B.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet u).ncard) * (G.induce (A ∪ B)).edgeSet.ncard ∧
      A.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet w).ncard) * (G.induce (A ∪ B)).edgeSet.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- `H2`: 3-colorable Case A (`G.Colorable 3`, `3 / 25 < e / n ^ 2 < 1 / 5`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    12 ≤ Fintype.card V →
    3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Set V, G.IsIndepSet I →
      2 * (Fintype.card V - I.ncard) ^ 2 < 25 * (G.induce Iᶜ).edgeSet.ncard) →
    (∀ I : Set V, G.IsIndepSet I →
      2 * Fintype.card V * (Fintype.card V - I.ncard) ^ 2 <
        25 * (Fintype.card V - 2 * I.ncard) * G.edgeSet.ncard) →
    G.Colorable 3 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ v : Fin 5 → V, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard) →
    (∀ u w : V, u ≠ w → ¬ G.Adj u w →
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
      let n := Fintype.card V
      let A := G.neighborSet u \ G.neighborSet w
      let B := G.neighborSet w \ G.neighborSet u
      50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * n ∧
      B.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet u).ncard) * (G.induce (A ∪ B)).edgeSet.ncard ∧
      A.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet w).ncard) * (G.induce (A ∪ B)).edgeSet.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- `H3`: Higher-density non-3-colorable Case A (`¬ G.Colorable 3`, `1 / 9 < e / n ^ 2 < 1 / 5`). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    12 ≤ Fintype.card V →
    Fintype.card V ^ 2 < 9 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Set V, G.IsIndepSet I →
      2 * (Fintype.card V - I.ncard) ^ 2 < 25 * (G.induce Iᶜ).edgeSet.ncard) →
    (∀ I : Set V, G.IsIndepSet I →
      2 * Fintype.card V * (Fintype.card V - I.ncard) ^ 2 <
        25 * (Fintype.card V - 2 * I.ncard) * G.edgeSet.ncard) →
    ¬ G.Colorable 3 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ v : Fin 5 → V, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard) →
    (∀ u w : V, u ≠ w → ¬ G.Adj u w →
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
      let n := Fintype.card V
      let A := G.neighborSet u \ G.neighborSet w
      let B := G.neighborSet w \ G.neighborSet u
      50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * n ∧
      0 < (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).edgeSet.ncard ∧
      B.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet u).ncard) * (G.induce (A ∪ B)).edgeSet.ncard ∧
      A.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet w).ncard) * (G.induce (A ∪ B)).edgeSet.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/- ## Section 1: Cross-edge algebra, block weighting bridge, and Mantel bound -/

section Helpers

private def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : ℕ :=
  ∑ u ∈ S, #(T.filter (G.Adj u))

private lemma crossEdges_symm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : crossEdges G S T = crossEdges G T S := by
  unfold crossEdges
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro u _
  simp [G.adj_comm]

private lemma crossEdges_self {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : crossEdges G S S = 2 * (G.induce (S : Set V)).edgeSet.ncard :=
  (two_mul_induce_edgeSet_ncard G S).symm

private lemma crossEdges_eq_zero {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S T : Finset V} (h : ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v) :
    crossEdges G S T = 0 := by
  unfold crossEdges
  apply Finset.sum_eq_zero; intro u hu
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun v hv => h u hu v hv

private lemma crossEdges_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S₁ S₂ T : Finset V} (hd : Disjoint S₁ S₂) :
    crossEdges G (S₁ ∪ S₂) T = crossEdges G S₁ T + crossEdges G S₂ T := by
  unfold crossEdges
  exact Finset.sum_union hd

private lemma crossEdges_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S T₁ T₂ : Finset V} (hd : Disjoint T₁ T₂) :
    crossEdges G S (T₁ ∪ T₂) = crossEdges G S T₁ + crossEdges G S T₂ := by
  rw [crossEdges_symm, crossEdges_union_left G hd, crossEdges_symm G T₁ S, crossEdges_symm G T₂ S]

private lemma induce_union_edgeSet_ncard {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S T : Finset V} (hd : Disjoint S T) :
    (G.induce ((S ∪ T : Finset V) : Set V)).edgeSet.ncard =
      (G.induce (S : Set V)).edgeSet.ncard + crossEdges G S T +
        (G.induce (T : Set V)).edgeSet.ncard := by
  have h1 := crossEdges_self G (S ∪ T)
  rw [crossEdges_union_left G hd, crossEdges_union_right G hd, crossEdges_union_right G hd,
    crossEdges_self G S, crossEdges_self G T, crossEdges_symm G T S] at h1
  omega

private lemma induce_indep_edgeSet_ncard {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} (hI : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :
    (G.induce (S : Set V)).edgeSet.ncard = 0 := by
  have h1 := crossEdges_self G S
  rw [crossEdges_eq_zero G hI] at h1
  omega

private lemma crossEdges_univ_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : crossEdges G Finset.univ Finset.univ = 2 * G.edgeSet.ncard := by
  unfold crossEdges
  rw [two_mul_edgeSet_ncard]
  apply Finset.sum_congr rfl; intro v _
  exact (ncard_neighborSet_eq_card_filter G v).symm

private lemma sum_blocks {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (f : V → ι) (w : ι → ℚ) :
    ∑ v : V, w (f v) = ∑ i : ι, (#(Finset.univ.filter (fun v => f v = i)) : ℚ) * w i := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl; intro i _
  have hcongr : ∑ v ∈ Finset.univ.filter (fun v => f v = i), w (f v) =
      ∑ _v ∈ Finset.univ.filter (fun v => f v = i), w i := by
    apply Finset.sum_congr rfl; intro v hv
    rw [(Finset.mem_filter.mp hv).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

private lemma quad_sum_blocks {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ι) (w : ι → ℚ) :
    (∑ u : V, ∑ v : V, if G.Adj u v then w (f u) * w (f v) else 0) =
      ∑ i : ι, ∑ j : ι,
        (crossEdges G (Finset.univ.filter (fun v => f v = i))
                      (Finset.univ.filter (fun v => f v = j)) : ℚ) * (w i * w j) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl; intro i _
  have hinner : ∀ u ∈ Finset.univ.filter (fun v => f v = i),
      (∑ v : V, if G.Adj u v then w (f u) * w (f v) else 0) =
        ∑ j : ι, (#((Finset.univ.filter (fun v => f v = j)).filter (G.Adj u)) : ℚ) *
          (w i * w j) := by
    intro u hu
    have hfu : f u = i := (Finset.mem_filter.mp hu).2
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro v hv
    have hfv : f v = j := (Finset.mem_filter.mp hv).2
    by_cases hadj : G.Adj u v
    · simp [hadj, hfu, hfv]
    · simp [hadj]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [← Finset.sum_mul]
  congr 1
  unfold crossEdges
  exact (Nat.cast_sum _ _).symm

/-- Mantel's theorem for every induced subgraph of a triangle-free graph. -/
lemma mantel_edge_bound {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3) (S : Finset V) :
    4 * (G.induce (S : Set V)).edgeSet.ncard ≤ S.card ^ 2 := by
  set eS := (G.induce (S : Set V)).edgeSet.ncard
  let d : V → ℕ := fun u => #(S.filter (G.Adj u))
  have hsum : ∑ u ∈ S, d u = 2 * eS := (two_mul_induce_edgeSet_ncard G S).symm
  have hadj_sum : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → d u + d v ≤ S.card := by
    intro u _ v _ huv
    have hdisj : Disjoint (S.filter (G.Adj u)) (S.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]; intro z hzu hzv
      exact not_adj_of_cliqueFree_three hTF huv (Finset.mem_filter.mp hzv).2
        (Finset.mem_filter.mp hzu).2
    have hsub : S.filter (G.Adj u) ∪ S.filter (G.Adj v) ⊆ S :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    calc d u + d v = #(S.filter (G.Adj u) ∪ S.filter (G.Adj v)) :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hD_le : ∑ u ∈ S, d u ^ 2 ≤ S.card * eS := by
    have h1 : ∑ u ∈ S, ∑ v ∈ S.filter (G.Adj u), (d u + d v) ≤
        ∑ u ∈ S, ∑ _v ∈ S.filter (G.Adj u), S.card := by
      apply Finset.sum_le_sum; intro u hu
      apply Finset.sum_le_sum; intro v hv
      exact hadj_sum u hu v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
    have h2 : ∑ u ∈ S, ∑ _v ∈ S.filter (G.Adj u), S.card = 2 * eS * S.card := by
      simp_rw [Finset.sum_const, smul_eq_mul]
      rw [← Finset.sum_mul, hsum]
    have h3 : ∑ u ∈ S, ∑ v ∈ S.filter (G.Adj u), (d u + d v) = 2 * ∑ u ∈ S, d u ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      have hleft : ∑ u ∈ S, ∑ _v ∈ S.filter (G.Adj u), d u = ∑ u ∈ S, d u ^ 2 := by
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_const, smul_eq_mul, sq]
      have hright : ∑ u ∈ S, ∑ v ∈ S.filter (G.Adj u), d v = ∑ u ∈ S, d u ^ 2 := by
        have hrew : ∀ u ∈ S, ∑ v ∈ S.filter (G.Adj u), d v =
            ∑ v ∈ S, if G.Adj u v then d v else 0 := by
          intro u _; rw [Finset.sum_filter]
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _
        have : ∑ u ∈ S, (if G.Adj u v then d v else 0) =
            ∑ _u ∈ S.filter (G.Adj v), d v := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro u _
          simp [G.adj_comm]
        rw [this, Finset.sum_const, smul_eq_mul, sq]
      omega
    have h4 : 2 * ∑ u ∈ S, d u ^ 2 ≤ 2 * (S.card * eS) := by
      calc 2 * ∑ u ∈ S, d u ^ 2 = ∑ u ∈ S, ∑ v ∈ S.filter (G.Adj u), (d u + d v) := h3.symm
        _ ≤ ∑ u ∈ S, ∑ _v ∈ S.filter (G.Adj u), S.card := h1
        _ = 2 * eS * S.card := h2
        _ = 2 * (S.card * eS) := by ring
    omega
  have hcs : (∑ u ∈ S, d u) ^ 2 ≤ S.card * ∑ u ∈ S, d u ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ u ∈ S, ∑ v ∈ S, ((d u : ℤ) - (d v : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ u ∈ S, ∑ v ∈ S, ((d u : ℤ) - (d v : ℤ)) ^ 2 =
        2 * (S.card : ℤ) * (∑ u ∈ S, (d u : ℤ) ^ 2) - 2 * (∑ u ∈ S, (d u : ℤ)) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum]; ring
    have hiz : (∑ u ∈ S, (d u : ℤ)) ^ 2 ≤ (S.card : ℤ) * ∑ u ∈ S, (d u : ℤ) ^ 2 := by linarith
    exact_mod_cast hiz
  rw [hsum] at hcs
  by_cases he0 : eS = 0
  · simp [he0]
  · have : 4 * eS * eS ≤ S.card ^ 2 * eS := by nlinarith
    exact Nat.le_of_mul_le_mul_right this (Nat.pos_of_ne_zero he0)

/- ## Section 2: Exact independent-set / degree-density coupling -/

private lemma indep_comp_alg {n w eW : ℚ} (hn : 0 ≤ n) (hw : 0 < w)
    (hnw : n ≤ 2 * w) (hle : 25 * eW ≤ 2 * w ^ 2) :
    let t := n / (2 * w)
    0 ≤ t ∧ t ≤ 1 ∧ n / 2 ≤ w * t ∧ 25 * (2 * eW * (t * t)) ≤ n ^ 2 := by
  dsimp only
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  · field_simp [hw.ne']; linarith
  · have h1 : 25 * (2 * eW * (n / (2 * w) * (n / (2 * w)))) =
        (25 * eW) * n ^ 2 / (2 * w ^ 2) := by field_simp [hw.ne']; try ring
    rw [h1, div_le_iff₀ (by positivity)]; nlinarith

lemma indep_complement_edge_bound {V : Type} [Fintype V]
    (G : SimpleGraph V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (I : Set V) (hI : G.IsIndepSet I) :
    2 * (Fintype.card V - I.ncard) ^ 2 < 25 * (G.induce Iᶜ).edgeSet.ncard := by
  classical
  set n := Fintype.card V
  let If : Finset V := I.toFinset
  let Wf : Finset V := Finset.univ \ If
  have hIf_eq : I = (If : Set V) := by ext v; simp [If]
  have hWf_eq : Iᶜ = (Wf : Set V) := by ext v; simp [Wf, If]
  have hi : I.ncard = #If := by rw [hIf_eq, Set.ncard_coe_finset]
  have hw : #Wf = n - #If := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ If)
    rw [Finset.card_univ] at h
    change #Wf + #If = n at h
    omega
  have h5i : 5 * #If < 2 * n := by rw [← hi]; exact hα I hI
  have hn_pos : 0 < n := by omega
  have hw_pos : 0 < #Wf := by omega
  let f : V → Fin 2 := fun v => if v ∈ If then 0 else 1
  have hP0 : Finset.univ.filter (fun v => f v = 0) = If := by
    ext v; dsimp only [f]; simp
  have hP1 : Finset.univ.filter (fun v => f v = 1) = Wf := by
    ext v; dsimp only [f, Wf]; simp
  by_contra hle; push Not at hle
  have hwq_pos : (0 : ℚ) < (#Wf : ℚ) := by exact_mod_cast hw_pos
  have hnw_q : (n : ℚ) ≤ 2 * (#Wf : ℚ) := by exact_mod_cast (show n ≤ 2 * #Wf by omega)
  have hle_q : 25 * ((G.induce Iᶜ).edgeSet.ncard : ℚ) ≤ 2 * ((#Wf : ℚ) ^ 2) := by
    have : 25 * (G.induce Iᶜ).edgeSet.ncard ≤ 2 * (#Wf) ^ 2 := by rw [hw, ← hi]; exact hle
    exact_mod_cast this
  obtain ⟨ht_pos, ht_le1, hsum_w, hedge_w⟩ :=
    indep_comp_alg (Nat.cast_nonneg n) hwq_pos hnw_q hle_q
  let t : ℚ := (n : ℚ) / (2 * (#Wf : ℚ))
  let w : Fin 2 → ℚ := fun j => match j with | 0 => 0 | 1 => t
  have hbox : ∀ v : V, 0 ≤ w (f v) ∧ w (f v) ≤ 1 := by
    intro v; generalize f v = k; fin_cases k <;> dsimp [w]
    · exact ⟨le_refl 0, by norm_num⟩
    · exact ⟨ht_pos, ht_le1⟩
  have hsum : (n : ℚ) / 2 ≤ ∑ v : V, w (f v) := by
    rw [sum_blocks f w, Fin.sum_univ_two, hP0, hP1]
    dsimp only [w]
    linarith
  have hedge : 25 * (∑ u : V, ∑ v : V, if G.Adj u v then w (f u) * w (f v) else 0) ≤
      (n : ℚ) ^ 2 := by
    rw [quad_sum_blocks G f w, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, hP0, hP1]
    dsimp only [w]
    rw [crossEdges_self G Wf, ← hWf_eq]
    calc _ = 25 * (2 * ((G.induce Iᶜ).edgeSet.ncard : ℚ) * (t * t)) := by push_cast; ring
      _ ≤ (n : ℚ) ^ 2 := hedge_w
  obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun v => w (f v)) hbox hsum hedge
  exact absurd hV2 (not_le.mpr (hH V' hV1))

private lemma indep_density_alg {n i w e c eW : ℚ}
    (hn : 0 < n) (hw : 0 < w) (hsum_iw : i + w = n) (h2i : 2 * i < n)
    (he : e = c + eW) (hcomp : 2 * w ^ 2 < 25 * eW) :
    let t := (n - 2 * i) / (2 * w)
    0 < t ∧ t ≤ 1 ∧ n / 2 ≤ i * 1 + w * t ∧
    (n ^ 2 < 25 * (0 * (1 * 1) + c * (1 * t) + (c * (t * 1) + 2 * eW * (t * t))) →
      2 * n * w ^ 2 < 25 * (n - 2 * i) * e) := by
  dsimp only
  set t : ℚ := (n - 2 * i) / (2 * w)
  have ht_pos : 0 < t := div_pos (by linarith) (by positivity)
  have ht_le1 : t ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hsum : n / 2 ≤ i * 1 + w * t := by dsimp [t]; field_simp [hw.ne']; linarith
  refine ⟨ht_pos, ht_le1, hsum, fun hgt => ?_⟩
  have h1mt : 1 - t = n / (2 * w) := by dsimp [t]; field_simp [hw.ne']; linarith
  have hgt' : n ^ 2 < 50 * t * e - 50 * t * (1 - t) * eW := by
    have hrew : 25 * (0 * (1 * 1) + c * (1 * t) + (c * (t * 1) + 2 * eW * (t * t))) =
        50 * t * e - 50 * t * (1 - t) * eW := by rw [he]; ring
    linarith
  have h1mt_pos : 0 < 1 - t := by rw [h1mt]; positivity
  have hsub_gt : 4 * t * (1 - t) * w ^ 2 < 50 * t * (1 - t) * eW := by
    have ht1 : 0 < t * (1 - t) := mul_pos ht_pos h1mt_pos
    nlinarith
  have hprod : 4 * t * (1 - t) * w ^ 2 = n * (n - 2 * i) := by
    rw [h1mt]; dsimp [t]; field_simp [hw.ne']; ring
  have h50t : 2 * n * w < 50 * t * e := by
    have : n ^ 2 + n * (n - 2 * i) = 2 * n * w := by nlinarith [hsum_iw]
    linarith
  have hmul : 50 * t * e * w = 25 * (n - 2 * i) * e := by
    dsimp [t]; field_simp [hw.ne']; ring
  have := mul_lt_mul_of_pos_right h50t hw
  linarith

lemma indep_density_coupling {V : Type} [Fintype V]
    (G : SimpleGraph V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (I : Set V) (hI : G.IsIndepSet I) :
    2 * Fintype.card V * (Fintype.card V - I.ncard) ^ 2 <
      25 * (Fintype.card V - 2 * I.ncard) * G.edgeSet.ncard := by
  classical
  set n := Fintype.card V
  let If : Finset V := I.toFinset
  let Wf : Finset V := Finset.univ \ If
  have hIf_eq : I = (If : Set V) := by ext v; simp [If]
  have hWf_eq : Iᶜ = (Wf : Set V) := by ext v; simp [Wf, If]
  have hi : I.ncard = #If := by rw [hIf_eq, Set.ncard_coe_finset]
  have hw : #Wf = n - #If := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ If)
    rw [Finset.card_univ] at h
    change #Wf + #If = n at h
    omega
  have h5i : 5 * #If < 2 * n := by rw [← hi]; exact hα I hI
  have hn_pos : 0 < n := by omega
  have hw_pos : 0 < #Wf := by omega
  have hIf_indep : ∀ u ∈ If, ∀ v ∈ If, ¬ G.Adj u v := by
    intro u hu v hv huv
    exact hI (Set.mem_toFinset.mp hu) (Set.mem_toFinset.mp hv) (G.ne_of_adj huv) huv
  have he_part : G.edgeSet.ncard = crossEdges G If Wf + (G.induce (Wf : Set V)).edgeSet.ncard := by
    have hdisj : Disjoint If Wf := Finset.disjoint_sdiff
    have hunion : If ∪ Wf = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ If)
    have h1 := induce_union_edgeSet_ncard G hdisj
    rw [hunion, induce_indep_edgeSet_ncard G hIf_indep, zero_add] at h1
    have hall : (G.induce ((Finset.univ : Finset V) : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
      have h2 := crossEdges_self G Finset.univ
      rw [crossEdges_univ_eq G] at h2; omega
    omega
  have hcomp := indep_complement_edge_bound G hH hα I hI
  rw [hi, hWf_eq] at hcomp
  let f : V → Fin 2 := fun v => if v ∈ If then 0 else 1
  have hP0 : Finset.univ.filter (fun v => f v = 0) = If := by ext v; dsimp only [f]; simp
  have hP1 : Finset.univ.filter (fun v => f v = 1) = Wf := by ext v; dsimp only [f, Wf]; simp
  have hwq_pos : (0 : ℚ) < (#Wf : ℚ) := by exact_mod_cast hw_pos
  have hnq_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos
  have hsum_iw : (#If : ℚ) + (#Wf : ℚ) = (n : ℚ) := by
    exact_mod_cast (show #If + #Wf = n by omega)
  have h2i_q : 2 * (#If : ℚ) < (n : ℚ) := by exact_mod_cast (show 2 * #If < n by omega)
  have he_q : (G.edgeSet.ncard : ℚ) =
      (crossEdges G If Wf : ℚ) + ((G.induce (Wf : Set V)).edgeSet.ncard : ℚ) := by
    exact_mod_cast he_part
  have hcomp_q : 2 * (#Wf : ℚ) ^ 2 < 25 * ((G.induce (Wf : Set V)).edgeSet.ncard : ℚ) := by
    have : 2 * (#Wf) ^ 2 < 25 * (G.induce (Wf : Set V)).edgeSet.ncard := by rw [hw]; exact hcomp
    exact_mod_cast this
  obtain ⟨ht_pos, ht_le1, hsum_w, hfinal_step⟩ :=
    indep_density_alg hnq_pos hwq_pos hsum_iw h2i_q he_q hcomp_q
  let t : ℚ := ((n : ℚ) - 2 * (#If : ℚ)) / (2 * (#Wf : ℚ))
  let w : Fin 2 → ℚ := fun j => match j with | 0 => 1 | 1 => t
  have hbox : ∀ v : V, 0 ≤ w (f v) ∧ w (f v) ≤ 1 := by
    intro v; generalize f v = k; fin_cases k <;> dsimp [w]
    · exact ⟨by norm_num, le_refl 1⟩
    · exact ⟨ht_pos.le, ht_le1⟩
  have hsum : (n : ℚ) / 2 ≤ ∑ v : V, w (f v) := by
    rw [sum_blocks f w, Fin.sum_univ_two, hP0, hP1]
    dsimp only [w]
    exact hsum_w
  have hgt : (n : ℚ) ^ 2 <
      25 * (∑ u : V, ∑ v : V, if G.Adj u v then w (f u) * w (f v) else 0) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun v => w (f v)) hbox hsum hle
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  rw [quad_sum_blocks G f w, Fin.sum_univ_two] at hgt
  simp only [Fin.sum_univ_two, hP0, hP1] at hgt
  dsimp only [w] at hgt
  rw [crossEdges_eq_zero G hIf_indep, crossEdges_symm G Wf If, crossEdges_self G Wf] at hgt
  push_cast at hgt
  have hfinal_q : 2 * (n : ℚ) * (#Wf : ℚ) ^ 2 <
      25 * ((n : ℚ) - 2 * (#If : ℚ)) * (G.edgeSet.ncard : ℚ) := hfinal_step hgt
  have h2i_le : 2 * #If ≤ n := by omega
  have hfinal_n : 2 * n * (#Wf) ^ 2 < 25 * (n - 2 * #If) * G.edgeSet.ncard := by
    have : ((2 * n * (#Wf) ^ 2 : ℕ) : ℚ) < ((25 * (n - 2 * #If) * G.edgeSet.ncard : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub h2i_le]; linarith
    exact_mod_cast this
  rw [hi, ← hw]; exact hfinal_n

/- ## Section 3: Exact 4-part fractional cuts & global density floor `10 * e > n ^ 2` -/

private lemma caseA_four_part_alg {n a b c r du dw EAB EAR EBR ECR ERR e : ℚ}
    (hnq : 0 < n) (haq : 0 < a) (hbq : 0 < b) (hrq : 0 < r)
    (hEAB_nn : 0 ≤ EAB)
    (hpu_q : a + c = du) (hpw_q : b + c = dw) (htot_q : a + b + c + r = n)
    (hcov_q : n ≤ 2 * (a + b + c))
    (hp_pos : 0 < n - 2 * du) (hpw_pos : 0 < n - 2 * dw) (hqb_pos : 0 < n - 2 * b)
    (he_q : e = EAB + EAR + EBR + ECR + ERR)
    (h4cut : ∀ xA xB xC xR : ℚ,
      0 ≤ xA → xA ≤ 1 → 0 ≤ xB → xB ≤ 1 → 0 ≤ xC → xC ≤ 1 → 0 ≤ xR → xR ≤ 1 →
      n / 2 ≤ a * xA + b * xB + c * xC + r * xR →
      n ^ 2 < 50 * (xA * xB * EAB + xA * xR * EAR +
        xB * xR * EBR + xC * xR * ECR + xR * xR * ERR)) :
    b * n ^ 2 < 25 * (n - 2 * du) * EAB ∧
    a * n ^ 2 < 25 * (n - 2 * dw) * EAB ∧
    n ^ 2 * ((n - du) * (n - 2 * b) + r * (n - 2 * du)) <
      25 * (n - 2 * du) * (n - 2 * b) * e ∧
    n ^ 2 < 10 * e ∧
    4 * n ^ 2 * r + n ^ 3 < 100 * e * r ∧
    8 * n ^ 5 * r + 2 * (100 * e * r) * (4 * n ^ 2 * r + n ^ 3) <
      (100 * e * r) ^ 2 + (4 * n ^ 2 * r + n ^ 3) ^ 2 := by
  have hW1_q : b * n ^ 2 < 25 * (n - 2 * du) * EAB := by
    let y : ℚ := (n - 2 * du) / (2 * b)
    have hy0 : 0 ≤ y := by dsimp [y]; positivity
    have hy1 : y ≤ 1 := by dsimp [y]; rw [div_le_one (by positivity)]; linarith
    have hmass : n / 2 ≤ a * 1 + b * y + c * 1 + r * 0 := by
      dsimp only [y]; field_simp [hbq.ne']; linarith
    have h1 := h4cut 1 y 1 0 (by norm_num) (by norm_num) hy0 hy1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hmass
    simp only [one_mul, mul_zero, zero_mul, add_zero] at h1
    have hrew : 50 * (y * EAB) * b = 25 * (n - 2 * du) * EAB := by
      dsimp only [y]; field_simp [hbq.ne']; ring
    have := mul_lt_mul_of_pos_right h1 hbq
    linarith
  have hW2_q : a * n ^ 2 < 25 * (n - 2 * dw) * EAB := by
    let x : ℚ := (n - 2 * dw) / (2 * a)
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hx1 : x ≤ 1 := by dsimp [x]; rw [div_le_one (by positivity)]; linarith
    have hmass : n / 2 ≤ a * x + b * 1 + c * 1 + r * 0 := by
      dsimp only [x]; field_simp [haq.ne']; linarith
    have h2 := h4cut x 1 1 0 hx0 hx1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hmass
    simp only [mul_one, mul_zero, zero_mul, add_zero] at h2
    have hrew : 50 * (x * EAB) * a = 25 * (n - 2 * dw) * EAB := by
      dsimp only [x]; field_simp [haq.ne']; ring
    have := mul_lt_mul_of_pos_right h2 haq
    linarith
  let t1 : ℚ := (n - 2 * du) / (2 * r)
  have ht1_pos : 0 < t1 := by dsimp [t1]; positivity
  have ht1_le1 : t1 ≤ 1 := by dsimp [t1]; rw [div_le_one (by positivity)]; linarith
  have hW3 : n ^ 2 / (50 * t1) < EAR + ECR + t1 * ERR := by
    have hmass : n / 2 ≤ a * 1 + b * 0 + c * 1 + r * t1 := by
      dsimp only [t1]; field_simp [hrq.ne']; linarith
    have h3 := h4cut 1 0 1 t1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ht1_pos.le ht1_le1 hmass
    rw [div_lt_iff₀ (by positivity)]
    linarith
  let t2 : ℚ := (n - 2 * b) / (2 * r)
  have ht2_pos : 0 < t2 := by dsimp [t2]; positivity
  have ht2_le1 : t2 ≤ 1 := by dsimp [t2]; rw [div_le_one (by positivity)]; linarith
  have hW4 : n ^ 2 / (50 * t2) < EBR + t2 * ERR := by
    have hmass : n / 2 ≤ a * 0 + b * 1 + c * 0 + r * t2 := by
      dsimp only [t2]; field_simp [hrq.ne']; linarith
    have h4 := h4cut 0 1 0 t2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ht2_pos.le ht2_le1 hmass
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have ht12 : t1 + t2 = 1 := by
    dsimp only [t1, t2]; field_simp [hrq.ne']; linarith
  have hEAB_lb : b * n ^ 2 / (25 * (n - 2 * du)) < EAB := by
    rw [div_lt_iff₀ (by positivity)]; linarith [hW1_q]
  have hsum34 : n ^ 2 / (50 * t1) + n ^ 2 / (50 * t2) < EAR + EBR + ECR + ERR := by
    have : EAR + ECR + t1 * ERR + (EBR + t2 * ERR) = EAR + EBR + ECR + (t1 + t2) * ERR := by ring
    rw [ht12, one_mul] at this; linarith
  have hLP_q : n ^ 2 * ((n - du) * (n - 2 * b) + r * (n - 2 * du)) <
      25 * (n - 2 * du) * (n - 2 * b) * e := by
    have hsum_all : b * n ^ 2 / (25 * (n - 2 * du)) +
        n ^ 2 / (50 * t1) + n ^ 2 / (50 * t2) < e := by
      linarith [hEAB_lb, hsum34, he_q]
    have hT1 : (b * n ^ 2 / (25 * (n - 2 * du))) * (25 * (n - 2 * du) * (n - 2 * b)) =
        b * n ^ 2 * (n - 2 * b) := by
      have h25p : 25 * (n - 2 * du) ≠ 0 := by positivity
      field_simp [h25p]; try ring
    have hT2 : (n ^ 2 / (50 * t1)) * (25 * (n - 2 * du) * (n - 2 * b)) =
        r * n ^ 2 * (n - 2 * b) := by
      dsimp only [t1]
      have : 50 * ((n - 2 * du) / (2 * r)) = 25 * (n - 2 * du) / r := by ring
      rw [this]
      have h25p : 25 * (n - 2 * du) ≠ 0 := by positivity
      field_simp [h25p, hrq.ne']; try ring
    have hT3 : (n ^ 2 / (50 * t2)) * (25 * (n - 2 * du) * (n - 2 * b)) =
        r * n ^ 2 * (n - 2 * du) := by
      dsimp only [t2]
      have : 50 * ((n - 2 * b) / (2 * r)) = 25 * (n - 2 * b) / r := by ring
      rw [this]
      have h25q : 25 * (n - 2 * b) ≠ 0 := by positivity
      field_simp [h25q, hrq.ne']; try ring
    have hLHS_eq : (b * n ^ 2 / (25 * (n - 2 * du)) +
        n ^ 2 / (50 * t1) + n ^ 2 / (50 * t2)) *
        (25 * (n - 2 * du) * (n - 2 * b)) =
        n ^ 2 * ((n - du) * (n - 2 * b) + r * (n - 2 * du)) := by
      have hbr : b + r = n - du := by linarith
      calc _ = b * n ^ 2 * (n - 2 * b) + r * n ^ 2 * (n - 2 * b) + r * n ^ 2 * (n - 2 * du) := by
            linear_combination hT1 + hT2 + hT3
        _ = n ^ 2 * ((b + r) * (n - 2 * b) + r * (n - 2 * du)) := by ring
        _ = n ^ 2 * ((n - du) * (n - 2 * b) + r * (n - 2 * du)) := by rw [hbr]
    have hpos_mul : 0 < 25 * (n - 2 * du) * (n - 2 * b) := by positivity
    have := mul_lt_mul_of_pos_right hsum_all hpos_mul
    linarith
  have h10e_q : n ^ 2 < 10 * e := by
    have hEAB50 : n ^ 2 / 50 < EAB := by
      have hle_b : n - 2 * du ≤ 2 * b := by linarith
      have h1 : b * n ^ 2 < 50 * b * EAB := by
        have := mul_le_mul_of_nonneg_right hle_b hEAB_nn
        linarith [hW1_q]
      have h2 : n ^ 2 < 50 * EAB := by
        have : b * n ^ 2 < b * (50 * EAB) := by linarith
        exact lt_of_mul_lt_mul_left this hbq.le
      linarith
    have hR25 : 2 * n ^ 2 / 25 < EAR + EBR + ECR + ERR := by
      have hamhm : 4 ≤ 1 / t1 + 1 / t2 := by
        have hsq : 0 ≤ (t1 - t2) ^ 2 := sq_nonneg _
        have : 4 * (t1 * t2) ≤ (t1 + t2) ^ 2 := by linarith
        rw [ht12] at this
        have h1 : 1 / t1 + 1 / t2 = (t1 + t2) / (t1 * t2) := by
          field_simp [ht1_pos.ne', ht2_pos.ne']; ring
        rw [h1, ht12, le_div_iff₀ (mul_pos ht1_pos ht2_pos)]; linarith
      have : 2 * n ^ 2 / 25 ≤ n ^ 2 / (50 * t1) + n ^ 2 / (50 * t2) := by
        have hrew : n ^ 2 / (50 * t1) + n ^ 2 / (50 * t2) = (n ^ 2 / 50) * (1 / t1 + 1 / t2) := by ring
        rw [hrew]
        have := mul_le_mul_of_nonneg_left hamhm (show 0 ≤ n ^ 2 / 50 by positivity)
        linarith
      linarith
    linarith [hEAB50, hR25, he_q]
  set p : ℚ := n - 2 * du
  set q : ℚ := n - 2 * b
  have hpq_sum : p + q = 2 * r := by dsimp [p, q]; linarith
  have h2 : n ^ 2 * (n * q + p * q + 2 * r * p) < 50 * p * q * e := by
    have hnd : 2 * (n - du) = n + p := by dsimp [p]; ring
    have heq : n ^ 2 * (n * q + p * q + 2 * r * p) =
        2 * (n ^ 2 * ((n - du) * q + r * p)) := by
      linear_combination - n ^ 2 * q * hnd
    linarith [hLP_q]
  have hdiv : n ^ 2 * (n / p + 1 + 2 * r / q) < 50 * e := by
    have hrew : n ^ 2 * (n / p + 1 + 2 * r / q) * (p * q) =
        n ^ 2 * (n * q + p * q + 2 * r * p) := by field_simp [hp_pos.ne', hqb_pos.ne']; try ring
    have hpq_pos : 0 < p * q := mul_pos hp_pos hqb_pos
    have : n ^ 2 * (n / p + 1 + 2 * r / q) * (p * q) < (50 * e) * (p * q) := by linarith
    exact lt_of_mul_lt_mul_right this hpq_pos.le
  have hmul2r : n ^ 2 * (4 * r + n + n * q / p + 2 * r * p / q) < 100 * e * r := by
    have hrew : n ^ 2 * (n / p + 1 + 2 * r / q) * (2 * r) =
        n ^ 2 * (4 * r + n + n * q / p + 2 * r * p / q) := by
      have hr : r = (p + q) / 2 := by linarith [hpq_sum]
      rw [hr]; field_simp [hp_pos.ne', hqb_pos.ne']; try ring
    have := mul_lt_mul_of_pos_right hdiv (show 0 < 2 * r by positivity)
    linarith
  have hlin : 4 * n ^ 2 * r + n ^ 3 < 100 * e * r := by
    have h1 : 0 < n ^ 2 * (n * q / p + 2 * r * p / q) := by positivity
    linarith
  have hamgm : 8 * n * r ≤ (n * q / p + 2 * r * p / q) ^ 2 := by
    have hsq : 0 ≤ (n * q / p - 2 * r * p / q) ^ 2 := sq_nonneg _
    have hprod : (n * q / p) * (2 * r * p / q) = 2 * n * r := by
      field_simp [hp_pos.ne', hqb_pos.ne']; try ring
    nlinarith only [hsq, hprod]
  have hsq_gt : 8 * n ^ 5 * r < (100 * e * r - (4 * n ^ 2 * r + n ^ 3)) ^ 2 := by
    have h1 : 8 * n ^ 5 * r ≤ (n ^ 2 * (n * q / p + 2 * r * p / q)) ^ 2 := by
      have hrew : (n ^ 2 * (n * q / p + 2 * r * p / q)) ^ 2 =
          n ^ 4 * (n * q / p + 2 * r * p / q) ^ 2 := by ring
      rw [hrew]
      have := mul_le_mul_of_nonneg_left hamgm (pow_nonneg hnq.le 4)
      linarith
    have hposL : 0 < n ^ 2 * (n * q / p + 2 * r * p / q) := by positivity
    have hdiff_gt : n ^ 2 * (n * q / p + 2 * r * p / q) <
        100 * e * r - (4 * n ^ 2 * r + n ^ 3) := by linarith
    have hsq_lt : (n ^ 2 * (n * q / p + 2 * r * p / q)) ^ 2 <
        (100 * e * r - (4 * n ^ 2 * r + n ^ 3)) ^ 2 := by
      nlinarith only [hposL, hdiff_gt]
    linarith
  have hpoly_q : 8 * n ^ 5 * r + 2 * (100 * e * r) * (4 * n ^ 2 * r + n ^ 3) <
      (100 * e * r) ^ 2 + (4 * n ^ 2 * r + n ^ 3) ^ 2 := by
    have hexp : (100 * e * r - (4 * n ^ 2 * r + n ^ 3)) ^ 2 =
        (100 * e * r) ^ 2 + (4 * n ^ 2 * r + n ^ 3) ^ 2 -
        2 * (100 * e * r) * (4 * n ^ 2 * r + n ^ 3) := by ring
    linarith
  exact ⟨hW1_q, hW2_q, hLP_q, h10e_q, hlin, hpoly_q⟩

lemma caseA_four_part_cuts {V : Type} [Fintype V]
    (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u w : V) (_huw : u ≠ w) (_hnuw : ¬ G.Adj u w)
    (hcov : Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard) :
    let n := Fintype.card V
    let A := G.neighborSet u \ G.neighborSet w
    let B := G.neighborSet w \ G.neighborSet u
    let C := G.neighborSet u ∩ G.neighborSet w
    let R := (G.neighborSet u ∪ G.neighborSet w)ᶜ
    50 * C.ncard < 11 * n ∧
    B.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet u).ncard) * (G.induce (A ∪ B)).edgeSet.ncard ∧
    A.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet w).ncard) * (G.induce (A ∪ B)).edgeSet.ncard ∧
    n ^ 2 * ((n - (G.neighborSet u).ncard) * (n - 2 * B.ncard) +
      R.ncard * (n - 2 * (G.neighborSet u).ncard)) <
      25 * (n - 2 * (G.neighborSet u).ncard) * (n - 2 * B.ncard) * G.edgeSet.ncard ∧
    n ^ 2 < 10 * G.edgeSet.ncard ∧
    4 * n ^ 2 * R.ncard + n ^ 3 < 100 * G.edgeSet.ncard * R.ncard ∧
    8 * n ^ 5 * R.ncard + 2 * (100 * G.edgeSet.ncard * R.ncard) * (4 * n ^ 2 * R.ncard + n ^ 3) <
      (100 * G.edgeSet.ncard * R.ncard) ^ 2 + (4 * n ^ 2 * R.ncard + n ^ 3) ^ 2 := by
  classical
  dsimp only
  set n := Fintype.card V
  let Nu : Finset V := Finset.univ.filter (G.Adj u)
  let Nw : Finset V := Finset.univ.filter (G.Adj w)
  let Af : Finset V := Nu \ Nw
  let Bf : Finset V := Nw \ Nu
  let Cf : Finset V := Nu ∩ Nw
  let Rf : Finset V := Finset.univ \ (Nu ∪ Nw)
  have hNu_set : G.neighborSet u = (Nu : Set V) := by ext z; simp [Nu, SimpleGraph.mem_neighborSet]
  have hNw_set : G.neighborSet w = (Nw : Set V) := by ext z; simp [Nw, SimpleGraph.mem_neighborSet]
  have hA_set : G.neighborSet u \ G.neighborSet w = (Af : Set V) := by
    ext z; simp [Af, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hB_set : G.neighborSet w \ G.neighborSet u = (Bf : Set V) := by
    ext z; simp [Bf, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hC_set : G.neighborSet u ∩ G.neighborSet w = (Cf : Set V) := by
    ext z; simp [Cf, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hU_set : G.neighborSet u ∪ G.neighborSet w = ((Nu ∪ Nw : Finset V) : Set V) := by
    ext z; simp [Nu, Nw, SimpleGraph.mem_neighborSet]
  have hR_set : (G.neighborSet u ∪ G.neighborSet w)ᶜ = (Rf : Set V) := by
    ext z; simp [Rf, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hAB_set : (G.neighborSet u \ G.neighborSet w) ∪ (G.neighborSet w \ G.neighborSet u) =
      ((Af ∪ Bf : Finset V) : Set V) := by rw [hA_set, hB_set]; norm_cast
  have hNu_c : (G.neighborSet u).ncard = #Nu := by rw [hNu_set, Set.ncard_coe_finset]
  have hNw_c : (G.neighborSet w).ncard = #Nw := by rw [hNw_set, Set.ncard_coe_finset]
  have hA_c : (G.neighborSet u \ G.neighborSet w).ncard = #Af := by rw [hA_set, Set.ncard_coe_finset]
  have hB_c : (G.neighborSet w \ G.neighborSet u).ncard = #Bf := by rw [hB_set, Set.ncard_coe_finset]
  have hC_c : (G.neighborSet u ∩ G.neighborSet w).ncard = #Cf := by rw [hC_set, Set.ncard_coe_finset]
  have hU_c : (G.neighborSet u ∪ G.neighborSet w).ncard = #(Nu ∪ Nw) := by
    rw [hU_set, Set.ncard_coe_finset]
  have hR_c : (G.neighborSet u ∪ G.neighborSet w)ᶜ.ncard = #Rf := by
    rw [hR_set, Set.ncard_coe_finset]
  have hdu_lt : 5 * #Nu < 2 * n := by rw [← hNu_c]; exact deg_lt_two_fifths_of_alpha G hTF hα u
  have hdw_lt : 5 * #Nw < 2 * n := by rw [← hNw_c]; exact deg_lt_two_fifths_of_alpha G hTF hα w
  have hpart_u : #Af + #Cf = #Nu := Finset.card_sdiff_add_card_inter Nu Nw
  have hpart_w : #Bf + #Cf = #Nw := by
    have := Finset.card_sdiff_add_card_inter Nw Nu
    rw [Finset.inter_comm] at this
    exact this
  have hpart_U : #Af + #Bf + #Cf = #(Nu ∪ Nw) := by
    have hd : Disjoint Nu Bf := Finset.disjoint_sdiff
    have hu : Nu ∪ Bf = Nu ∪ Nw := Finset.union_sdiff_self_eq_union
    have := Finset.card_union_of_disjoint hd; rw [hu] at this; omega
  have hpart_V : #(Nu ∪ Nw) + #Rf = n := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Nu ∪ Nw))
    rw [Finset.card_univ] at h
    change #Rf + #(Nu ∪ Nw) = n at h
    omega
  have hcov_f : n ≤ 2 * (#Af + #Bf + #Cf) := by rw [hpart_U, ← hU_c]; exact hcov
  have hn_pos : 0 < n := by omega
  have ha_pos : 0 < #Af := by omega
  have hb_pos : 0 < #Bf := by omega
  have hr_pos : 0 < #Rf := by omega
  have hC_lt : 50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * n := by
    apply caseA_common_nbhd_bound G hTF hα u w
    by_contra hcut; push Not at hcut
    obtain ⟨V', hV1, hV2⟩ := caseA_cut_sparse_half G hTF hα u w hcov hcut
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hNu_ind : ∀ x ∈ Nu, ∀ y ∈ Nu, ¬ G.Adj x y := filter_adj_indep hTF Finset.univ u
  have hNw_ind : ∀ x ∈ Nw, ∀ y ∈ Nw, ¬ G.Adj x y := filter_adj_indep hTF Finset.univ w
  have hAA : crossEdges G Af Af = 0 := crossEdges_eq_zero G fun x hx y hy =>
    hNu_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
  have hBB : crossEdges G Bf Bf = 0 := crossEdges_eq_zero G fun x hx y hy =>
    hNw_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
  have hCC : crossEdges G Cf Cf = 0 := crossEdges_eq_zero G fun x hx y hy =>
    hNu_ind x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
  have hAC : crossEdges G Af Cf = 0 := crossEdges_eq_zero G fun x hx y hy =>
    hNu_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_inter.mp hy).1
  have hBC : crossEdges G Bf Cf = 0 := crossEdges_eq_zero G fun x hx y hy =>
    hNw_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_inter.mp hy).2
  have hCA : crossEdges G Cf Af = 0 := by rw [crossEdges_symm, hAC]
  have hCB : crossEdges G Cf Bf = 0 := by rw [crossEdges_symm, hBC]
  have hAB_ind : (G.induce ((Af ∪ Bf : Finset V) : Set V)).edgeSet.ncard = crossEdges G Af Bf := by
    have hd : Disjoint Af Bf := by
      rw [Finset.disjoint_left]; intro z hzA hzB
      exact (Finset.mem_sdiff.mp hzA).2 (Finset.mem_sdiff.mp hzB).1
    rw [induce_union_edgeSet_ncard G hd,
      induce_indep_edgeSet_ncard G (fun x hx y hy =>
        hNu_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1),
      induce_indep_edgeSet_ncard G (fun x hx y hy =>
        hNw_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1)]
    omega
  set EAB := crossEdges G Af Bf
  set EAR := crossEdges G Af Rf
  set EBR := crossEdges G Bf Rf
  set ECR := crossEdges G Cf Rf
  set ERR := (G.induce (Rf : Set V)).edgeSet.ncard
  let f : V → Fin 4 := fun z =>
    if z ∈ Af then 0 else if z ∈ Bf then 1 else if z ∈ Cf then 2 else 3
  have hP0 : Finset.univ.filter (fun z => f z = 0) = Af := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases hA : z ∈ Af <;> [simp [hA]; simp [hA]]
    by_cases hB : z ∈ Bf <;> [simp [hB]; simp [hB]]
    by_cases hC : z ∈ Cf <;> simp [hC]
  have hP1 : Finset.univ.filter (fun z => f z = 1) = Bf := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases hA : z ∈ Af
    · have hnotB : z ∉ Bf := fun hB => (Finset.mem_sdiff.mp hA).2 (Finset.mem_sdiff.mp hB).1
      simp [hA, hnotB]
    · by_cases hB : z ∈ Bf
      · simp [hA, hB]
      · by_cases hC : z ∈ Cf <;> simp [hA, hB, hC]
  have hP2 : Finset.univ.filter (fun z => f z = 2) = Cf := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases hA : z ∈ Af
    · have hnotC : z ∉ Cf := fun hC => (Finset.mem_sdiff.mp hA).2 (Finset.mem_inter.mp hC).2
      simp [hA, hnotC]
    · by_cases hB : z ∈ Bf
      · have hnotC : z ∉ Cf := fun hC => (Finset.mem_sdiff.mp hB).2 (Finset.mem_inter.mp hC).1
        simp [hA, hB, hnotC]
      · by_cases hC : z ∈ Cf <;> simp [hA, hB, hC]
  have hP3 : Finset.univ.filter (fun z => f z = 3) = Rf := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Rf, Af, Bf, Cf,
      Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
    by_cases hu : z ∈ Nu <;> by_cases hw : z ∈ Nw <;> simp [hu, hw]
  have he_decomp : G.edgeSet.ncard = EAB + EAR + EBR + ECR + ERR := by
    have h1 := quad_sum_blocks G f (fun _ => (1 : ℚ))
    have hL : (∑ x : V, ∑ y : V, if G.Adj x y then (1 : ℚ) * 1 else 0) =
        ((2 * G.edgeSet.ncard : ℕ) : ℚ) := by
      rw [← crossEdges_univ_eq G]
      unfold crossEdges; rw [Nat.cast_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro y _; split_ifs <;> simp
    rw [hL, Fin.sum_univ_four] at h1
    simp only [Fin.sum_univ_four, hP0, hP1, hP2, hP3, mul_one, hAA, hBB, hCC, hAC, hBC, hCA, hCB,
      Nat.cast_zero, add_zero, zero_add, crossEdges_symm G Bf Af,
      crossEdges_symm G Rf Af, crossEdges_symm G Rf Bf, crossEdges_symm G Rf Cf,
      crossEdges_self G Rf] at h1
    have h1q : ((2 * G.edgeSet.ncard : ℕ) : ℚ) =
        ((2 * (EAB + EAR + EBR + ECR + ERR) : ℕ) : ℚ) := by
      dsimp only [EAB, EAR, EBR, ECR, ERR]; push_cast at h1 ⊢; linarith
    have h1n : 2 * G.edgeSet.ncard = 2 * (EAB + EAR + EBR + ECR + ERR) := by exact_mod_cast h1q
    omega
  have h4cut : ∀ xA xB xC xR : ℚ,
      0 ≤ xA → xA ≤ 1 → 0 ≤ xB → xB ≤ 1 → 0 ≤ xC → xC ≤ 1 → 0 ≤ xR → xR ≤ 1 →
      (n : ℚ) / 2 ≤ (#Af : ℚ) * xA + (#Bf : ℚ) * xB + (#Cf : ℚ) * xC + (#Rf : ℚ) * xR →
      (n : ℚ) ^ 2 < 50 * (xA * xB * (EAB : ℚ) + xA * xR * (EAR : ℚ) +
        xB * xR * (EBR : ℚ) + xC * xR * (ECR : ℚ) + xR * xR * (ERR : ℚ)) := by
    intro xA xB xC xR hA0 hA1 hB0 hB1 hC0 hC1 hR0 hR1 hmass
    let wv : Fin 4 → ℚ := fun i => match i with | 0 => xA | 1 => xB | 2 => xC | 3 => xR
    have hbox : ∀ z : V, 0 ≤ wv (f z) ∧ wv (f z) ≤ 1 := by
      intro z
      generalize f z = k
      fin_cases k <;> dsimp [wv]
      · exact ⟨hA0, hA1⟩
      · exact ⟨hB0, hB1⟩
      · exact ⟨hC0, hC1⟩
      · exact ⟨hR0, hR1⟩
    have hsum : (n : ℚ) / 2 ≤ ∑ z : V, wv (f z) := by
      rw [sum_blocks f wv, Fin.sum_univ_four, hP0, hP1, hP2, hP3]
      dsimp [wv]; linarith
    by_contra hle; push Not at hle
    have hedge : 25 * (∑ x : V, ∑ y : V, if G.Adj x y then wv (f x) * wv (f y) else 0) ≤
        (n : ℚ) ^ 2 := by
      rw [quad_sum_blocks G f wv, Fin.sum_univ_four]
      simp only [Fin.sum_univ_four, hP0, hP1, hP2, hP3, hAA, hBB, hCC, hAC, hBC, hCA, hCB,
        Nat.cast_zero, zero_mul, add_zero, zero_add, crossEdges_symm G Bf Af,
        crossEdges_symm G Rf Af, crossEdges_symm G Rf Bf, crossEdges_symm G Rf Cf,
        crossEdges_self G Rf]
      dsimp only [wv, EAB, EAR, EBR, ECR, ERR] at hle ⊢
      calc _ = 50 * (xA * xB * (crossEdges G Af Bf : ℚ) + xA * xR * (crossEdges G Af Rf : ℚ) +
            xB * xR * (crossEdges G Bf Rf : ℚ) + xC * xR * (crossEdges G Cf Rf : ℚ) +
            xR * xR * ((G.induce (Rf : Set V)).edgeSet.ncard : ℚ)) := by push_cast; ring
        _ ≤ (n : ℚ) ^ 2 := hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun z => wv (f z)) hbox hsum hedge
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos
  have haq : (0 : ℚ) < (#Af : ℚ) := by exact_mod_cast ha_pos
  have hbq : (0 : ℚ) < (#Bf : ℚ) := by exact_mod_cast hb_pos
  have hrq : (0 : ℚ) < (#Rf : ℚ) := by exact_mod_cast hr_pos
  have hpu_q : (#Af : ℚ) + (#Cf : ℚ) = (#Nu : ℚ) := by exact_mod_cast hpart_u
  have hpw_q : (#Bf : ℚ) + (#Cf : ℚ) = (#Nw : ℚ) := by exact_mod_cast hpart_w
  have htot_q : (#Af : ℚ) + (#Bf : ℚ) + (#Cf : ℚ) + (#Rf : ℚ) = (n : ℚ) := by
    exact_mod_cast (show #Af + #Bf + #Cf + #Rf = n by omega)
  have hcov_q : (n : ℚ) ≤ 2 * ((#Af : ℚ) + (#Bf : ℚ) + (#Cf : ℚ)) := by exact_mod_cast hcov_f
  have hp_pos : (0 : ℚ) < (n : ℚ) - 2 * (#Nu : ℚ) := by
    have : 2 * (#Nu : ℚ) < (n : ℚ) := by exact_mod_cast (show 2 * #Nu < n by omega)
    linarith
  have hpw_pos : (0 : ℚ) < (n : ℚ) - 2 * (#Nw : ℚ) := by
    have : 2 * (#Nw : ℚ) < (n : ℚ) := by exact_mod_cast (show 2 * #Nw < n by omega)
    linarith
  have hqb_pos : (0 : ℚ) < (n : ℚ) - 2 * (#Bf : ℚ) := by
    have : 2 * (#Bf : ℚ) < (n : ℚ) := by exact_mod_cast (show 2 * #Bf < n by omega)
    linarith
  have he_q : (G.edgeSet.ncard : ℚ) =
      (EAB : ℚ) + (EAR : ℚ) + (EBR : ℚ) + (ECR : ℚ) + (ERR : ℚ) := by
    exact_mod_cast he_decomp
  obtain ⟨hW1_q, hW2_q, hLP_q, h10e_q, hlin_q, hpoly_q⟩ :=
    caseA_four_part_alg hnq haq hbq hrq (Nat.cast_nonneg EAB) hpu_q hpw_q htot_q hcov_q
      hp_pos hpw_pos hqb_pos he_q h4cut
  have h2u_le : 2 * #Nu ≤ n := by omega
  have h2w_le : 2 * #Nw ≤ n := by omega
  have h2b_le : 2 * #Bf ≤ n := by omega
  have hdu_le : #Nu ≤ n := by omega
  refine ⟨hC_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hB_c, hNu_c, hAB_set, hAB_ind]
    have : ((#Bf * n ^ 2 : ℕ) : ℚ) < ((25 * (n - 2 * #Nu) * EAB : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub h2u_le]; linarith
    exact_mod_cast this
  · rw [hA_c, hNw_c, hAB_set, hAB_ind]
    have : ((#Af * n ^ 2 : ℕ) : ℚ) < ((25 * (n - 2 * #Nw) * EAB : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub h2w_le]; linarith
    exact_mod_cast this
  · rw [hNu_c, hB_c, hR_c]
    have : ((n ^ 2 * ((n - #Nu) * (n - 2 * #Bf) + #Rf * (n - 2 * #Nu)) : ℕ) : ℚ) <
        ((25 * (n - 2 * #Nu) * (n - 2 * #Bf) * G.edgeSet.ncard : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub hdu_le, Nat.cast_sub h2b_le, Nat.cast_sub h2u_le]; linarith
    exact_mod_cast this
  · exact_mod_cast h10e_q
  · rw [hR_c]; exact_mod_cast hlin_q
  · rw [hR_c]; exact_mod_cast hpoly_q

/- ## Section 4: 5-part `(A, B, C, R_A, R_B)` fractional cuts (eliminates `Q34`) -/

private lemma caseA_half_split_alg1 {n a c s eAS eCS eS eA_S : ℚ}
    (hs : 0 < s) (h2a : 2 * a < n) (hge : n ≤ 2 * (a + s)) (hAS : eA_S = eAS + eS)
    (h3cut : ∀ xA xC xS : ℚ, 0 ≤ xA → xA ≤ 1 → 0 ≤ xC → xC ≤ 1 → 0 ≤ xS → xS ≤ 1 →
      n / 2 ≤ a * xA + c * xC + s * xS →
      n ^ 2 < 50 * (xA * xS * eAS + xC * xS * eCS + xS * xS * eS)) :
    2 * s ^ 2 * n ^ 2 + 25 * (n - 2 * a) * (2 * (a + s) - n) * eS <
      50 * s * (n - 2 * a) * eA_S := by
  let t : ℚ := (n - 2 * a) / (2 * s)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have ht1 : t ≤ 1 := by dsimp [t]; rw [div_le_one (by positivity)]; linarith
  have hmass : n / 2 ≤ a * 1 + c * 0 + s * t := by
    dsimp only [t]; field_simp [hs.ne']; linarith
  have hcut := h3cut 1 0 t (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1 hmass
  simp only [one_mul, zero_mul, add_zero] at hcut
  have hrew : 50 * (t * eAS + t * t * eS) * (2 * s ^ 2) =
      50 * s * (n - 2 * a) * eAS + 25 * (n - 2 * a) ^ 2 * eS := by
    dsimp only [t]; field_simp [hs.ne']; try ring
  have hmul := mul_lt_mul_of_pos_right hcut (show 0 < 2 * s ^ 2 by positivity)
  have hlin : 2 * s ^ 2 * n ^ 2 <
      50 * s * (n - 2 * a) * eAS + 25 * (n - 2 * a) ^ 2 * eS := by linarith
  have hid : 50 * s * (n - 2 * a) * eA_S - 25 * (n - 2 * a) * (2 * (a + s) - n) * eS =
      50 * s * (n - 2 * a) * eAS + 25 * (n - 2 * a) ^ 2 * eS := by rw [hAS]; ring
  linarith

private lemma caseA_half_split_alg2 {n a c s eAS eCS eS eA_S eACS : ℚ}
    (hc : 0 < c) (hlt : 2 * (a + s) < n) (hge : n ≤ 2 * (a + s + c))
    (hAS : eA_S = eAS + eS) (hACS : eACS = eA_S + eCS)
    (h3cut : ∀ xA xC xS : ℚ, 0 ≤ xA → xA ≤ 1 → 0 ≤ xC → xC ≤ 1 → 0 ≤ xS → xS ≤ 1 →
      n / 2 ≤ a * xA + c * xC + s * xS →
      n ^ 2 < 50 * (xA * xS * eAS + xC * xS * eCS + xS * xS * eS)) :
    c * n ^ 2 <
      25 * (2 * (a + s + c) - n) * eA_S + 25 * (n - 2 * (a + s)) * eACS := by
  let t : ℚ := (n - 2 * (a + s)) / (2 * c)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have ht1 : t ≤ 1 := by dsimp [t]; rw [div_le_one (by positivity)]; linarith
  have hmass : n / 2 ≤ a * 1 + c * t + s * 1 := by
    dsimp only [t]; field_simp [hc.ne']; linarith
  have hcut := h3cut 1 t 1 (by norm_num) (by norm_num) ht0 ht1 (by norm_num) (by norm_num) hmass
  simp only [one_mul, mul_one] at hcut
  have hrew : 50 * (eAS + t * eCS + eS) * c =
      25 * (2 * (a + s + c) - n) * eA_S + 25 * (n - 2 * (a + s)) * eACS := by
    rw [hACS, hAS]; dsimp only [t]; field_simp [hc.ne']; try ring
  have hmul := mul_lt_mul_of_pos_right hcut hc
  linarith

lemma caseA_half_split_cuts {V : Type} [Fintype V]
    (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u w : V)
    (S : Set V) (hSsub : S ⊆ (G.neighborSet u ∪ G.neighborSet w)ᶜ) :
    let n := Fintype.card V
    let A := G.neighborSet u \ G.neighborSet w
    let C := G.neighborSet u ∩ G.neighborSet w
    (n ≤ 2 * (A.ncard + S.ncard) →
      2 * S.ncard ^ 2 * n ^ 2 +
        25 * (n - 2 * A.ncard) * (2 * (A.ncard + S.ncard) - n) * (G.induce S).edgeSet.ncard <
        50 * S.ncard * (n - 2 * A.ncard) * (G.induce (A ∪ S)).edgeSet.ncard) ∧
    (2 * (A.ncard + S.ncard) < n → n ≤ 2 * (A.ncard + S.ncard + C.ncard) →
      C.ncard * n ^ 2 <
        25 * (2 * (A.ncard + S.ncard + C.ncard) - n) * (G.induce (A ∪ S)).edgeSet.ncard +
        25 * (n - 2 * (A.ncard + S.ncard)) * (G.induce (A ∪ C ∪ S)).edgeSet.ncard) := by
  classical
  dsimp only
  set n := Fintype.card V
  let Nu : Finset V := Finset.univ.filter (G.Adj u)
  let Nw : Finset V := Finset.univ.filter (G.Adj w)
  let Af : Finset V := Nu \ Nw
  let Cf : Finset V := Nu ∩ Nw
  let Sf : Finset V := S.toFinset
  have hA_set : G.neighborSet u \ G.neighborSet w = (Af : Set V) := by
    ext z; simp [Af, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hC_set : G.neighborSet u ∩ G.neighborSet w = (Cf : Set V) := by
    ext z; simp [Cf, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hS_set : S = (Sf : Set V) := by ext z; simp [Sf]
  have hAS_set : (G.neighborSet u \ G.neighborSet w) ∪ S = ((Af ∪ Sf : Finset V) : Set V) := by
    rw [hA_set, hS_set]; norm_cast
  have hACS_set : (G.neighborSet u \ G.neighborSet w) ∪ (G.neighborSet u ∩ G.neighborSet w) ∪ S =
      ((Af ∪ Cf ∪ Sf : Finset V) : Set V) := by
    rw [hA_set, hC_set, hS_set]; norm_cast
  have hA_c : (G.neighborSet u \ G.neighborSet w).ncard = #Af := by rw [hA_set, Set.ncard_coe_finset]
  have hC_c : (G.neighborSet u ∩ G.neighborSet w).ncard = #Cf := by rw [hC_set, Set.ncard_coe_finset]
  have hS_c : S.ncard = #Sf := by rw [hS_set, Set.ncard_coe_finset]
  have hNu_c : (G.neighborSet u).ncard = #Nu := by
    have : G.neighborSet u = (Nu : Set V) := by ext z; simp [Nu, SimpleGraph.mem_neighborSet]
    rw [this, Set.ncard_coe_finset]
  have hdu_lt : 5 * #Nu < 2 * n := by rw [← hNu_c]; exact deg_lt_two_fifths_of_alpha G hTF hα u
  have hpart_u : #Af + #Cf = #Nu := Finset.card_sdiff_add_card_inter Nu Nw
  have hdisj_AC : Disjoint Af Cf := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hdisj_AS : Disjoint Af Sf := by
    rw [Finset.disjoint_left]; intro z h1 h2
    have hzS : z ∈ S := Set.mem_toFinset.mp h2
    have hzR := hSsub hzS
    have hzu : z ∈ G.neighborSet u := by
      have := (Finset.mem_sdiff.mp h1).1
      simpa [Nu, SimpleGraph.mem_neighborSet] using this
    exact hzR (Or.inl hzu)
  have hdisj_CS : Disjoint Cf Sf := by
    rw [Finset.disjoint_left]; intro z h1 h2
    have hzS : z ∈ S := Set.mem_toFinset.mp h2
    have hzR := hSsub hzS
    have hzu : z ∈ G.neighborSet u := by
      have := (Finset.mem_inter.mp h1).1
      simpa [Nu, SimpleGraph.mem_neighborSet] using this
    exact hzR (Or.inl hzu)
  have hNu_ind : ∀ x ∈ Nu, ∀ y ∈ Nu, ¬ G.Adj x y := filter_adj_indep hTF Finset.univ u
  have hA_ind : ∀ x ∈ Af, ∀ y ∈ Af, ¬ G.Adj x y := fun x hx y hy =>
    hNu_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
  have hC_ind : ∀ x ∈ Cf, ∀ y ∈ Cf, ¬ G.Adj x y := fun x hx y hy =>
    hNu_ind x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
  have hAC_zero : crossEdges G Af Cf = 0 := crossEdges_eq_zero G fun x hx y hy =>
    hNu_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_inter.mp hy).1
  have hAS_edges : (G.induce ((Af ∪ Sf : Finset V) : Set V)).edgeSet.ncard =
      crossEdges G Af Sf + (G.induce (Sf : Set V)).edgeSet.ncard := by
    rw [induce_union_edgeSet_ncard G hdisj_AS, induce_indep_edgeSet_ncard G hA_ind, zero_add]
  have hACS_edges : (G.induce ((Af ∪ Cf ∪ Sf : Finset V) : Set V)).edgeSet.ncard =
      (G.induce ((Af ∪ Sf : Finset V) : Set V)).edgeSet.ncard + crossEdges G Cf Sf := by
    have hdisj1 : Disjoint (Af ∪ Cf) Sf := Finset.disjoint_union_left.mpr ⟨hdisj_AS, hdisj_CS⟩
    rw [induce_union_edgeSet_ncard G hdisj1, induce_union_edgeSet_ncard G hdisj_AC,
      induce_indep_edgeSet_ncard G hA_ind, induce_indep_edgeSet_ncard G hC_ind,
      hAC_zero, crossEdges_union_left G hdisj_AC, hAS_edges]
    omega
  let f : V → Fin 4 := fun z =>
    if z ∈ Af then 0 else if z ∈ Cf then 1 else if z ∈ Sf then 2 else 3
  have hP0 : Finset.univ.filter (fun z => f z = 0) = Af := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases h1 : z ∈ Af <;> [simp [h1]; simp [h1]]
    by_cases h2 : z ∈ Cf <;> [simp [h2]; simp [h2]]
    by_cases h3 : z ∈ Sf <;> simp [h3]
  have hP1 : Finset.univ.filter (fun z => f z = 1) = Cf := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases h1 : z ∈ Af
    · have hnot : z ∉ Cf := Finset.disjoint_left.mp hdisj_AC h1
      simp [h1, hnot]
    · by_cases h2 : z ∈ Cf
      · simp [h1, h2]
      · by_cases h3 : z ∈ Sf <;> simp [h1, h2, h3]
  have hP2 : Finset.univ.filter (fun z => f z = 2) = Sf := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases h1 : z ∈ Af
    · have hnot : z ∉ Sf := Finset.disjoint_left.mp hdisj_AS h1
      simp [h1, hnot]
    · by_cases h2 : z ∈ Cf
      · have hnot : z ∉ Sf := Finset.disjoint_left.mp hdisj_CS h2
        simp [h1, h2, hnot]
      · by_cases h3 : z ∈ Sf <;> simp [h1, h2, h3]
  have h3cut : ∀ xA xC xS : ℚ,
      0 ≤ xA → xA ≤ 1 → 0 ≤ xC → xC ≤ 1 → 0 ≤ xS → xS ≤ 1 →
      (n : ℚ) / 2 ≤ (#Af : ℚ) * xA + (#Cf : ℚ) * xC + (#Sf : ℚ) * xS →
      (n : ℚ) ^ 2 < 50 * (xA * xS * (crossEdges G Af Sf : ℚ) +
        xC * xS * (crossEdges G Cf Sf : ℚ) +
        xS * xS * ((G.induce (Sf : Set V)).edgeSet.ncard : ℚ)) := by
    intro xA xC xS hA0 hA1 hC0 hC1 hS0 hS1 hmass
    let wv : Fin 4 → ℚ := fun i => match i with | 0 => xA | 1 => xC | 2 => xS | 3 => 0
    have hbox : ∀ z : V, 0 ≤ wv (f z) ∧ wv (f z) ≤ 1 := by
      intro z
      generalize f z = k
      fin_cases k <;> dsimp [wv]
      · exact ⟨hA0, hA1⟩
      · exact ⟨hC0, hC1⟩
      · exact ⟨hS0, hS1⟩
      · exact ⟨le_refl 0, by norm_num⟩
    have hsum : (n : ℚ) / 2 ≤ ∑ z : V, wv (f z) := by
      rw [sum_blocks f wv, Fin.sum_univ_four, hP0, hP1, hP2]
      dsimp [wv]; linarith
    by_contra hle; push Not at hle
    have hedge : 25 * (∑ x : V, ∑ y : V, if G.Adj x y then wv (f x) * wv (f y) else 0) ≤
        (n : ℚ) ^ 2 := by
      rw [quad_sum_blocks G f wv, Fin.sum_univ_four]
      simp only [Fin.sum_univ_four, hP0, hP1, hP2,
        crossEdges_eq_zero G hA_ind, crossEdges_eq_zero G hC_ind, hAC_zero,
        crossEdges_symm G Cf Af, crossEdges_symm G Sf Af, crossEdges_symm G Sf Cf,
        crossEdges_self G Sf]
      dsimp only [wv]
      calc _ = 50 * (xA * xS * (crossEdges G Af Sf : ℚ) + xC * xS * (crossEdges G Cf Sf : ℚ) +
            xS * xS * ((G.induce (Sf : Set V)).edgeSet.ncard : ℚ)) := by push_cast; ring
        _ ≤ (n : ℚ) ^ 2 := hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun z => wv (f z)) hbox hsum hedge
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  constructor
  · intro hge
    rw [hA_c, hS_c] at hge ⊢
    rw [hAS_set, hS_set]
    have h2a_lt : 2 * #Af < n := by omega
    have hS_pos : 0 < #Sf := by omega
    have hSq : (0 : ℚ) < (#Sf : ℚ) := by exact_mod_cast hS_pos
    have h2a_q : 2 * (#Af : ℚ) < (n : ℚ) := by exact_mod_cast h2a_lt
    have hge_q : (n : ℚ) ≤ 2 * ((#Af : ℚ) + (#Sf : ℚ)) := by exact_mod_cast hge
    have hAS_q : ((G.induce ((Af ∪ Sf : Finset V) : Set V)).edgeSet.ncard : ℚ) =
        (crossEdges G Af Sf : ℚ) + ((G.induce (Sf : Set V)).edgeSet.ncard : ℚ) := by
      exact_mod_cast hAS_edges
    have hq_final := caseA_half_split_alg1 hSq h2a_q hge_q hAS_q h3cut
    have h2a_le : 2 * #Af ≤ n := by omega
    have : ((2 * (#Sf) ^ 2 * n ^ 2 +
        25 * (n - 2 * #Af) * (2 * (#Af + #Sf) - n) *
          (G.induce (Sf : Set V)).edgeSet.ncard : ℕ) : ℚ) <
        ((50 * #Sf * (n - 2 * #Af) *
          (G.induce ((Af ∪ Sf : Finset V) : Set V)).edgeSet.ncard : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub h2a_le, Nat.cast_sub hge]
      exact hq_final
    exact_mod_cast this
  · intro hlt hge
    rw [hA_c, hS_c] at hlt hge ⊢
    rw [hC_c] at hge ⊢
    rw [hACS_set, hAS_set]
    have hC_pos : 0 < #Cf := by omega
    have hCq : (0 : ℚ) < (#Cf : ℚ) := by exact_mod_cast hC_pos
    have hlt_q : 2 * ((#Af : ℚ) + (#Sf : ℚ)) < (n : ℚ) := by exact_mod_cast hlt
    have hge_q : (n : ℚ) ≤ 2 * ((#Af : ℚ) + (#Sf : ℚ) + (#Cf : ℚ)) := by exact_mod_cast hge
    have hAS_q : ((G.induce ((Af ∪ Sf : Finset V) : Set V)).edgeSet.ncard : ℚ) =
        (crossEdges G Af Sf : ℚ) + ((G.induce (Sf : Set V)).edgeSet.ncard : ℚ) := by
      exact_mod_cast hAS_edges
    have hACS_q : ((G.induce ((Af ∪ Cf ∪ Sf : Finset V) : Set V)).edgeSet.ncard : ℚ) =
        ((G.induce ((Af ∪ Sf : Finset V) : Set V)).edgeSet.ncard : ℚ) +
          (crossEdges G Cf Sf : ℚ) := by
      exact_mod_cast hACS_edges
    have hq_final := caseA_half_split_alg2 hCq hlt_q hge_q hAS_q hACS_q h3cut
    have hlt_le : 2 * (#Af + #Sf) ≤ n := by omega
    have : ((#Cf * n ^ 2 : ℕ) : ℚ) <
        ((25 * (2 * (#Af + #Sf + #Cf) - n) *
            (G.induce ((Af ∪ Sf : Finset V) : Set V)).edgeSet.ncard +
          25 * (n - 2 * (#Af + #Sf)) *
            (G.induce ((Af ∪ Cf ∪ Sf : Finset V) : Set V)).edgeSet.ncard : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub hge, Nat.cast_sub hlt_le]
      exact hq_final
    exact_mod_cast this

/- ## Section 5: Complete elimination of `C₄`-free, `C₅`-free, and induced `2K₂`-free graphs -/

lemma exists_C4_of_caseA {V : Type} [Fintype V]
    (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (hn12 : 12 ≤ Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u w : V) (huw : u ≠ w) (hnuw : ¬ G.Adj u w)
    (hcov : Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard) :
    ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  classical
  by_contra hnoC4; push Not at hnoC4
  set n := Fintype.card V
  let Nu : Finset V := Finset.univ.filter (G.Adj u)
  let Nw : Finset V := Finset.univ.filter (G.Adj w)
  let Af : Finset V := Nu \ Nw
  let Bf : Finset V := Nw \ Nu
  let Cf : Finset V := Nu ∩ Nw
  let Rf : Finset V := Finset.univ \ (Nu ∪ Nw)
  have hNu_c : (G.neighborSet u).ncard = #Nu := ncard_neighborSet_eq_card_filter G u
  have hNw_c : (G.neighborSet w).ncard = #Nw := ncard_neighborSet_eq_card_filter G w
  have hA_set : G.neighborSet u \ G.neighborSet w = (Af : Set V) := by
    ext z; simp [Af, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hB_set : G.neighborSet w \ G.neighborSet u = (Bf : Set V) := by
    ext z; simp [Bf, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hAB_set : (G.neighborSet u \ G.neighborSet w) ∪ (G.neighborSet w \ G.neighborSet u) =
      ((Af ∪ Bf : Finset V) : Set V) := by rw [hA_set, hB_set]; norm_cast
  have hA_c : (G.neighborSet u \ G.neighborSet w).ncard = #Af := by rw [hA_set, Set.ncard_coe_finset]
  have hB_c : (G.neighborSet w \ G.neighborSet u).ncard = #Bf := by rw [hB_set, Set.ncard_coe_finset]
  have hU_c : (G.neighborSet u ∪ G.neighborSet w).ncard = #(Nu ∪ Nw) := by
    have : G.neighborSet u ∪ G.neighborSet w = ((Nu ∪ Nw : Finset V) : Set V) := by
      ext z; simp [Nu, Nw, SimpleGraph.mem_neighborSet]
    rw [this, Set.ncard_coe_finset]
  have hdegA_le1 : ∀ z : V, z ≠ u → #(Af.filter (G.Adj z)) ≤ 1 := by
    intro z hzu
    rw [Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    by_contra hne
    have hx₁A := (Finset.mem_filter.mp hx₁).1
    have hzx₁ := (Finset.mem_filter.mp hx₁).2
    have hx₂A := (Finset.mem_filter.mp hx₂).1
    have hzx₂ := (Finset.mem_filter.mp hx₂).2
    have hux₁ : G.Adj u x₁ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₁A).1).2
    have hux₂ : G.Adj u x₂ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₂A).1).2
    exact hnoC4 u x₁ z x₂ hzu.symm hne hux₁ hzx₁.symm hzx₂ hux₂.symm
  have hdegB_le1 : ∀ z : V, z ≠ w → #(Bf.filter (G.Adj z)) ≤ 1 := by
    intro z hzw
    rw [Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    by_contra hne
    have hx₁B := (Finset.mem_filter.mp hx₁).1
    have hzx₁ := (Finset.mem_filter.mp hx₁).2
    have hx₂B := (Finset.mem_filter.mp hx₂).1
    have hzx₂ := (Finset.mem_filter.mp hx₂).2
    have hwx₁ : G.Adj w x₁ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₁B).1).2
    have hwx₂ : G.Adj w x₂ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₂B).1).2
    exact hnoC4 w x₁ z x₂ hzw.symm hne hwx₁ hzx₁.symm hzx₂ hwx₂.symm
  have hAB_ind : (G.induce ((Af ∪ Bf : Finset V) : Set V)).edgeSet.ncard = crossEdges G Af Bf := by
    have hd : Disjoint Af Bf := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hNu_ind := filter_adj_indep hTF Finset.univ u
    have hNw_ind := filter_adj_indep hTF Finset.univ w
    rw [induce_union_edgeSet_ncard G hd,
      induce_indep_edgeSet_ncard G (fun x hx y hy =>
        hNu_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1),
      induce_indep_edgeSet_ncard G (fun x hx y hy =>
        hNw_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1)]
    omega
  have hEAB_le_B : crossEdges G Af Bf ≤ #Bf := by
    rw [crossEdges_symm]
    calc ∑ y ∈ Bf, #(Af.filter (G.Adj y))
        ≤ ∑ _y ∈ Bf, 1 := by
          apply Finset.sum_le_sum; intro y hy
          have hyu : y ≠ u := by
            intro heq; subst heq
            exact hnuw (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2.symm
          exact hdegA_le1 y hyu
      _ = #Bf := by simp
  have hEAB_le_A : crossEdges G Af Bf ≤ #Af := by
    calc ∑ x ∈ Af, #(Bf.filter (G.Adj x))
        ≤ ∑ _x ∈ Af, 1 := by
          apply Finset.sum_le_sum; intro x hx
          have hxw : x ≠ w := by
            intro heq; subst heq
            exact hnuw (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
          exact hdegB_le1 x hxw
      _ = #Af := by simp
  obtain ⟨_, hcutU, hcutW, _, _, _, _⟩ := caseA_four_part_cuts G hTF hH hα u w huw hnuw hcov
  rw [hB_c, hNu_c, hAB_set, hAB_ind] at hcutU
  rw [hA_c, hNw_c, hAB_set, hAB_ind] at hcutW
  have hdu_lt : 5 * #Nu < 2 * n := by rw [← hNu_c]; exact deg_lt_two_fifths_of_alpha G hTF hα u
  have hdw_lt : 5 * #Nw < 2 * n := by rw [← hNw_c]; exact deg_lt_two_fifths_of_alpha G hTF hα w
  have hpart_u : #Af + #Cf = #Nu := Finset.card_sdiff_add_card_inter Nu Nw
  have hpart_w : #Bf + #Cf = #Nw := by
    have := Finset.card_sdiff_add_card_inter Nw Nu
    rw [Finset.inter_comm] at this
    exact this
  have hpart_U : #Af + #Bf + #Cf = #(Nu ∪ Nw) := by
    have hd : Disjoint Nu Bf := Finset.disjoint_sdiff
    have hu : Nu ∪ Bf = Nu ∪ Nw := Finset.union_sdiff_self_eq_union
    have := Finset.card_union_of_disjoint hd; rw [hu] at this; omega
  have hcov_f : n ≤ 2 * (#Af + #Bf + #Cf) := by rw [hpart_U, ← hU_c]; exact hcov
  have hnu_bnd : n ^ 2 < 25 * (n - 2 * #Nu) := by
    have h1 : #Bf * n ^ 2 < #Bf * (25 * (n - 2 * #Nu)) :=
      calc #Bf * n ^ 2 < 25 * (n - 2 * #Nu) * crossEdges G Af Bf := hcutU
        _ ≤ 25 * (n - 2 * #Nu) * #Bf := Nat.mul_le_mul_left _ hEAB_le_B
        _ = #Bf * (25 * (n - 2 * #Nu)) := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_left h1
  have hnw_bnd : n ^ 2 < 25 * (n - 2 * #Nw) := by
    have h1 : #Af * n ^ 2 < #Af * (25 * (n - 2 * #Nw)) :=
      calc #Af * n ^ 2 < 25 * (n - 2 * #Nw) * crossEdges G Af Bf := hcutW
        _ ≤ 25 * (n - 2 * #Nw) * #Af := Nat.mul_le_mul_left _ hEAB_le_A
        _ = #Af * (25 * (n - 2 * #Nw)) := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_left h1
  have hn_eq12 : n = 12 := by
    have hsum_deg : n ≤ 2 * (#Nu + #Nw) := by omega
    have h2 : 2 * n ^ 2 < 25 * n := by omega
    have h13 : n < 13 := by
      by_contra hge; push Not at hge
      have : 2 * 13 * n ≤ 2 * n ^ 2 := by
        rw [sq, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right n (by omega)
      omega
    omega
  have h144 : n ^ 2 = 144 := by rw [hn_eq12]; norm_num
  rw [h144, hn_eq12] at hnu_bnd hnw_bnd
  have hdu3 : #Nu = 3 := by omega
  have hdw3 : #Nw = 3 := by omega
  have hc0 : #Cf = 0 := by omega
  have ha3 : #Af = 3 := by omega
  have hb3 : #Bf = 3 := by omega
  have hr6 : #Rf = 6 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Nu ∪ Nw))
    rw [Finset.card_univ] at h
    change #Rf + #(Nu ∪ Nw) = n at h
    omega
  have huR : u ∈ Rf := by
    simp only [Rf, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, Nu, Nw, not_or]
    exact ⟨G.loopless.irrefl u, fun h => hnuw h.symm⟩
  have hwR : w ∈ Rf := by
    simp only [Rf, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, Nu, Nw, not_or]
    exact ⟨hnuw, G.loopless.irrefl w⟩
  let R2 : Finset V := Rf \ {u, w}
  have hR2_card : #R2 = 4 := by
    have hsub : ({u, w} : Finset V) ⊆ Rf := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair huw, hr6] at h
    change #R2 + 2 = 6 at h
    omega
  have hnonadj : ∃ x ∈ R2, ∃ y ∈ R2, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra hall; push Not at hall
    obtain ⟨T, hTR2, hTcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ #R2 by omega)
    apply hTF T
    refine ⟨?_, hTcard⟩
    intro x hx y hy hxy
    exact hall x (hTR2 hx) y (hTR2 hy) hxy
  obtain ⟨x, hxR2, y, hyR2, hxy_ne, hxy_nadj⟩ := hnonadj
  have hxR : x ∈ Rf := (Finset.mem_sdiff.mp hxR2).1
  have hyR : y ∈ Rf := (Finset.mem_sdiff.mp hyR2).1
  have hxu : x ≠ u := by
    intro h; subst h; exact (Finset.mem_sdiff.mp hxR2).2 (by simp)
  have hxw : x ≠ w := by
    intro h; subst h; exact (Finset.mem_sdiff.mp hxR2).2 (by simp)
  have hyu : y ≠ u := by
    intro h; subst h; exact (Finset.mem_sdiff.mp hyR2).2 (by simp)
  have hyw : y ≠ w := by
    intro h; subst h; exact (Finset.mem_sdiff.mp hyR2).2 (by simp)
  let T : Finset V := {w, x, y}
  have hT_card : #T = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hxy_ne]
    simp [hxw.symm, hyw.symm]
  have hdisj_AT : Disjoint Af T := by
    rw [Finset.disjoint_left]; intro z hzA hzT
    have hzNu : z ∈ Nu := (Finset.mem_sdiff.mp hzA).1
    have hzRf : z ∈ Rf := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hzT
      rcases hzT with rfl | rfl | rfl <;> assumption
    exact (Finset.mem_sdiff.mp hzRf).2 (Finset.mem_union_left _ hzNu)
  have hT_ind : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b := by
    intro a ha b hb hab
    have hnotw : ∀ z ∈ Rf, ¬ G.Adj w z := fun z hz h =>
      (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hab
    · exact G.loopless.irrefl w hab
    · exact hnotw x hxR hab
    · exact hnotw y hyR hab
    · exact hnotw x hxR hab.symm
    · exact G.loopless.irrefl x hab
    · exact hxy_nadj hab
    · exact hnotw y hyR hab.symm
    · exact hxy_nadj hab.symm
    · exact G.loopless.irrefl y hab
  have hA_ind : ∀ a ∈ Af, ∀ b ∈ Af, ¬ G.Adj a b := fun a ha b hb =>
    filter_adj_indep hTF Finset.univ u a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1
  have hS_edges : (G.induce ((Af ∪ T : Finset V) : Set V)).edgeSet.ncard ≤ 2 := by
    rw [induce_union_edgeSet_ncard G hdisj_AT, induce_indep_edgeSet_ncard G hA_ind,
      induce_indep_edgeSet_ncard G hT_ind, zero_add, add_zero, crossEdges_symm]
    unfold crossEdges
    rw [Finset.sum_insert (by simp [hxw.symm, hyw.symm]), Finset.sum_pair hxy_ne]
    have hwA : #(Af.filter (G.Adj w)) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz h
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hxA : #(Af.filter (G.Adj x)) ≤ 1 := hdegA_le1 x hxu
    have hyA : #(Af.filter (G.Adj y)) ≤ 1 := hdegA_le1 y hyu
    omega
  have hS_card : ((Af ∪ T : Finset V) : Set V).ncard = 6 := by
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj_AT, ha3, hT_card]
  have hgt := hH ((Af ∪ T : Finset V) : Set V) (by rw [hS_card]; omega)
  change 50 * (G.induce ((Af ∪ T : Finset V) : Set V)).edgeSet.ncard > n ^ 2 at hgt
  rw [h144] at hgt
  omega

lemma exists_C5_of_caseA {V : Type} [Fintype V]
    (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u w : V)
    (hcov : Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard) :
    ∃ v : Fin 5 → V, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) := by
  classical
  by_contra hnoC5; push Not at hnoC5
  set n := Fintype.card V
  have hmax : ∃ v0 : V, n ≤ 4 * (G.neighborSet v0).ncard := by
    have hunion : (G.neighborSet u ∪ G.neighborSet w).ncard ≤
        (G.neighborSet u).ncard + (G.neighborSet w).ncard := Set.ncard_union_le _ _
    by_cases h : n ≤ 4 * (G.neighborSet u).ncard
    · exact ⟨u, h⟩
    · exact ⟨w, by omega⟩
  obtain ⟨v0, hv0_deg⟩ := hmax
  let I1 : Finset V := Finset.univ.filter (G.Adj v0)
  let I2 : Finset V := Finset.univ.filter (fun x => x ∉ I1 ∧ (x = v0 ∨ ∃ y ∈ I1, G.Adj x y))
  let W3 : Finset V := Finset.univ \ (I1 ∪ I2)
  have hd_eq : (G.neighborSet v0).ncard = #I1 := ncard_neighborSet_eq_card_filter G v0
  have h4d : n ≤ 4 * #I1 := by rwa [← hd_eq]
  have h5d : 5 * #I1 < 2 * n := by rw [← hd_eq]; exact deg_lt_two_fifths_of_alpha G hTF hα v0
  have hI1_ind : ∀ x ∈ I1, ∀ y ∈ I1, ¬ G.Adj x y := filter_adj_indep hTF Finset.univ v0
  have hI2_ind : ∀ x ∈ I2, ∀ y ∈ I2, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hx_not1 : x ∉ I1 := (Finset.mem_filter.mp hx).2.1
    have hy_not1 : y ∉ I1 := (Finset.mem_filter.mp hy).2.1
    rcases (Finset.mem_filter.mp hx).2.2 with rfl | ⟨x', hx', hxx'⟩
    · exact hy_not1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
    · rcases (Finset.mem_filter.mp hy).2.2 with rfl | ⟨y', hy', hyy'⟩
      · exact hx_not1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩)
      · by_cases heq : x' = y'
        · subst heq; exact not_adj_of_cliqueFree_three hTF hxy hyy' hxx'
        · have hvx' : G.Adj v0 x' := (Finset.mem_filter.mp hx').2
          have hvy' : G.Adj v0 y' := (Finset.mem_filter.mp hy').2
          have hx_ne_v0 : x ≠ v0 := by
            intro h; subst h; exact hy_not1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
          have hy_ne_v0 : y ≠ v0 := by
            intro h; subst h; exact hx_not1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩)
          have hx'_ne_v0 : x' ≠ v0 := G.ne_of_adj hvx'.symm
          have hy'_ne_v0 : y' ≠ v0 := G.ne_of_adj hvy'.symm
          have hx_ne_x' : x ≠ x' := G.ne_of_adj hxx'
          have hy_ne_y' : y ≠ y' := G.ne_of_adj hyy'
          have hx_ne_y' : x ≠ y' := fun h => hx_not1 (h ▸ hy')
          have hy_ne_x' : y ≠ x' := fun h => hy_not1 (h ▸ hx')
          have hx_ne_y : x ≠ y := G.ne_of_adj hxy
          have hx'_ne_y' : x' ≠ y' := heq
          let c5 : Fin 5 → V := ![v0, x', x, y, y']
          have hinj : Function.Injective c5 := by
            intro i j hij
            fin_cases i <;> fin_cases j <;> simp [c5] at hij ⊢
            all_goals first
              | exact absurd hij hx'_ne_v0.symm | exact absurd hij hx'_ne_v0
              | exact absurd hij hx_ne_v0.symm | exact absurd hij hx_ne_v0
              | exact absurd hij hy_ne_v0.symm | exact absurd hij hy_ne_v0
              | exact absurd hij hy'_ne_v0.symm | exact absurd hij hy'_ne_v0
              | exact absurd hij hx_ne_x'.symm | exact absurd hij hx_ne_x'
              | exact absurd hij hy_ne_x'.symm | exact absurd hij hy_ne_x'
              | exact absurd hij hx'_ne_y' | exact absurd hij hx'_ne_y'.symm
              | exact absurd hij hx_ne_y | exact absurd hij hx_ne_y.symm
              | exact absurd hij hx_ne_y' | exact absurd hij hx_ne_y'.symm
              | exact absurd hij hy_ne_y' | exact absurd hij hy_ne_y'.symm
          obtain ⟨i, hi⟩ := hnoC5 c5 hinj
          fin_cases i <;> simp [c5] at hi
          · exact hi hvx'
          · exact hi hxx'.symm
          · exact hi hxy
          · exact hi hyy'
          · exact hi hvy'.symm
  have hI2_isIndep : G.IsIndepSet (I2 : Set V) := by
    intro x hx y hy _ hxy
    exact hI2_ind x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
  have h5I2 : 5 * #I2 < 2 * n := by
    have := hα (I2 : Set V) hI2_isIndep
    rwa [Set.ncard_coe_finset] at this
  have hI1W3 : crossEdges G I1 W3 = 0 := by
    apply crossEdges_eq_zero; intro y hy z hz hyz
    have hz_not : z ∉ I1 ∪ I2 := (Finset.mem_sdiff.mp hz).2
    have hz1 : z ∉ I1 := fun h => hz_not (Finset.mem_union_left _ h)
    have hz2 : z ∈ I2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1, Or.inr ⟨y, hy, hyz.symm⟩⟩
    exact hz_not (Finset.mem_union_right _ hz2)
  have hdisj12 : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    exact (Finset.mem_filter.mp hz2).2.1 hz1
  have hcard_W3 : #I1 + #I2 + #W3 = n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I1 ∪ I2))
    rw [Finset.card_univ, Finset.card_union_of_disjoint hdisj12] at h1
    change #W3 + (#I1 + #I2) = n at h1
    omega
  have hW3_pos : 0 < #W3 := by omega
  have hW3q : (0 : ℚ) < (#W3 : ℚ) := by exact_mod_cast hW3_pos
  let f : V → Fin 3 := fun z => if z ∈ I1 then 0 else if z ∈ I2 then 1 else 2
  have hP0 : Finset.univ.filter (fun z => f z = 0) = I1 := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases h1 : z ∈ I1 <;> [simp [h1]; simp [h1]]
    by_cases h2 : z ∈ I2 <;> simp [h2]
  have hP1 : Finset.univ.filter (fun z => f z = 1) = I2 := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases h1 : z ∈ I1
    · simp [h1, Finset.disjoint_left.mp hdisj12 h1]
    · by_cases h2 : z ∈ I2 <;> simp [h1, h2]
  have hP2 : Finset.univ.filter (fun z => f z = 2) = W3 := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, W3, Finset.mem_sdiff,
      Finset.mem_union]
    by_cases h1 : z ∈ I1 <;> by_cases h2 : z ∈ I2 <;> simp [h1, h2]
  let t : ℚ := ((n : ℚ) - 2 * (#I1 : ℚ)) / (2 * (#W3 : ℚ))
  let wv : Fin 3 → ℚ := fun i => match i with | 0 => 1 | 1 => 0 | 2 => t
  have ht0 : 0 ≤ t := by
    dsimp [t]; apply div_nonneg _ (by positivity)
    have : 2 * (#I1 : ℚ) < (n : ℚ) := by exact_mod_cast (show 2 * #I1 < n by omega)
    linarith
  have ht1 : t ≤ 1 := by
    dsimp [t]; rw [div_le_one (by positivity)]
    have : (n : ℚ) ≤ 2 * (#I1 : ℚ) + 2 * (#W3 : ℚ) := by
      exact_mod_cast (show n ≤ 2 * #I1 + 2 * #W3 by omega)
    linarith
  have hbox : ∀ z : V, 0 ≤ wv (f z) ∧ wv (f z) ≤ 1 := by
    intro z
    generalize f z = k
    fin_cases k <;> dsimp [wv]
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨ht0, ht1⟩
  have hsum : (n : ℚ) / 2 ≤ ∑ z : V, wv (f z) := by
    rw [sum_blocks f wv, Fin.sum_univ_three, hP0, hP1, hP2]
    dsimp only [wv, t]; field_simp [hW3q.ne']; linarith
  have hedge : 25 * (∑ x : V, ∑ y : V, if G.Adj x y then wv (f x) * wv (f y) else 0) ≤
      (n : ℚ) ^ 2 := by
    rw [quad_sum_blocks G f wv, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hP0, hP1, hP2, crossEdges_eq_zero G hI1_ind,
      hI1W3, crossEdges_symm G W3 I1, crossEdges_self G W3]
    dsimp only [wv]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add]
    have hmantel : 4 * ((G.induce (W3 : Set V)).edgeSet.ncard : ℚ) ≤ (#W3 : ℚ) ^ 2 := by
      exact_mod_cast mantel_edge_bound G hTF W3
    have h4d_q : (n : ℚ) ≤ 4 * (#I1 : ℚ) := by exact_mod_cast h4d
    have h2d_le : 2 * (#I1 : ℚ) ≤ (n : ℚ) := by
      exact_mod_cast (show 2 * #I1 ≤ n by omega)
    have hnd_le : 2 * ((n : ℚ) - 2 * (#I1 : ℚ)) ≤ (n : ℚ) := by linarith
    have hrew : 25 * (((2 * (G.induce (W3 : Set V)).edgeSet.ncard : ℕ) : ℚ) * (t * t)) =
        25 * ((n : ℚ) - 2 * (#I1 : ℚ)) ^ 2 * (4 * ((G.induce (W3 : Set V)).edgeSet.ncard : ℚ)) /
          (8 * (#W3 : ℚ) ^ 2) := by
      dsimp only [t]; push_cast; field_simp [hW3q.ne']; ring
    rw [hrew, div_le_iff₀ (by positivity)]
    have h1 : 25 * ((n : ℚ) - 2 * (#I1 : ℚ)) ^ 2 * (4 * ((G.induce (W3 : Set V)).edgeSet.ncard : ℚ)) ≤
        25 * ((n : ℚ) - 2 * (#I1 : ℚ)) ^ 2 * (#W3 : ℚ) ^ 2 := by
      apply mul_le_mul_of_nonneg_left hmantel (by positivity)
    have h2 : 4 * ((n : ℚ) - 2 * (#I1 : ℚ)) ^ 2 ≤ (n : ℚ) ^ 2 := by nlinarith
    have h3 : 25 * ((n : ℚ) - 2 * (#I1 : ℚ)) ^ 2 ≤ 8 * (n : ℚ) ^ 2 := by
      linarith [h2, sq_nonneg (n : ℚ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (#W3 : ℚ))
    linarith
  obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun z => wv (f z)) hbox hsum hedge
  exact absurd hV2 (not_le.mpr (hH V' hV1))

private lemma fin5_indep_cases (S : Finset (Fin 5))
    (hind : ∀ i ∈ S, ∀ j ∈ S, i + 1 ≠ j) :
    S = ∅ ∨ (∃ i : Fin 5, S = {i}) ∨ (∃ i : Fin 5, S = {i - 1, i + 1}) := by
  decide +revert

private lemma fin5_adj_of_disj_pairs (i j : Fin 5)
    (h : Disjoint ({i - 1, i + 1} : Finset (Fin 5)) {j - 1, j + 1}) :
    i + 1 = j ∨ j + 1 = i := by
  revert i j; decide

private lemma fin5_miss_edge (S : Finset (Fin 5))
    (hind : ∀ i ∈ S, ∀ j ∈ S, i + 1 ≠ j) :
    ∃ i : Fin 5, i ∉ S ∧ i + 1 ∉ S := by
  decide +revert

private lemma fin5_hit_three_edges (i : Fin 5) (S : Finset (Fin 5))
    (hind : ∀ a ∈ S, ∀ b ∈ S, a + 1 ≠ b)
    (h1 : i + 1 ∈ S ∨ i + 2 ∈ S)
    (h2 : i + 2 ∈ S ∨ i + 3 ∈ S)
    (h3 : i + 3 ∈ S ∨ i + 4 ∈ S) :
    S = {i + 1, i + 3} ∨ S = {i + 2, i + 4} := by
  revert i; decide +revert

private lemma fin5_not_adj_cases (i j : Fin 5) (h1 : j ≠ i - 1) (h2 : j ≠ i + 1) :
    j = i ∨ j = i + 2 ∨ j = i + 3 := by
  revert i j h1 h2; decide

private lemma fin5_pair_eq_inj (i j : Fin 5)
    (h : ({i - 1, i + 1} : Finset (Fin 5)) = {j - 1, j + 1}) : j = i := by
  revert i j h; decide

private lemma fin5_single_ne_pair (i j : Fin 5) :
    ({i} : Finset (Fin 5)) ≠ {j - 1, j + 1} := by
  revert i j; decide

private lemma fin5_pair_shift1 (i : Fin 5) :
    ({i + 1, i + 3} : Finset (Fin 5)) = {(i + 2) - 1, (i + 2) + 1} := by
  revert i; decide

private lemma fin5_pair_shift2 (i : Fin 5) :
    ({i + 2, i + 4} : Finset (Fin 5)) = {(i - 2) - 1, (i - 2) + 1} := by
  revert i; decide

private lemma fin5_excl_facts (i : Fin 5) :
    i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i + 3 ∧ i + 3 + 1 = i + 4 ∧
    i + 3 + 2 = i ∧ i + 4 + 2 = i + 1 ∧
    i + 1 ≠ i ∧ i + 1 + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 2 + 1 ≠ i ∧ i + 3 ≠ i ∧ i + 3 + 1 ≠ i ∧
    i + 4 ∉ ({i + 1, i + 3} : Finset (Fin 5)) ∧
    i + 1 ∉ ({i + 2, i + 4} : Finset (Fin 5)) ∧
    ({i + 1, i + 3} : Finset (Fin 5)) ≠ {i + 2, i + 4} ∧
    ({(i + 4) - 1, (i + 4) + 1} : Finset (Fin 5)) ≠ {i + 1, i + 3} ∧
    ({(i + 1) - 1, (i + 1) + 1} : Finset (Fin 5)) ≠ {i + 2, i + 4} ∧
    i + 1 ≠ i + 4 ∧
    (i - 1) + 1 = i ∧ (i + 1) + 1 = i + 2 ∧ (i - 2) + 1 = i - 1 := by
  revert i; decide

lemma exists_induced_2K2_of_C5 {V : Type} [Fintype V]
    (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (hnoC5 : ¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u)
    (c5 : Fin 5 → V) (hinj : Function.Injective c5)
    (hc5 : ∀ i : Fin 5, G.Adj (c5 i) (c5 (i + 1))) :
    ∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d := by
  classical
  by_contra hno2K2; push Not at hno2K2
  have hcross : ∀ a b c d : V, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      G.Adj a b → G.Adj c d → G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d := by
    intro a b c d h1 h2 h3 h4 hab hcd
    by_contra h; push Not at h
    exact h.2.2.2 (hno2K2 a b c d h1 h2 h3 h4 hab hcd h.1 h.2.1 h.2.2.1)
  have hc5_nonadj : ∀ i : Fin 5, ¬ G.Adj (c5 i) (c5 (i + 2)) := by
    intro i h
    have h1 := hc5 i
    have h2 := hc5 (i + 1)
    rw [(fin5_excl_facts i).1] at h2
    exact not_adj_of_cliqueFree_three hTF h1 h2 h
  let S : V → Finset (Fin 5) := fun x => Finset.univ.filter (fun i => G.Adj x (c5 i))
  have hS_ind : ∀ x : V, ∀ i ∈ S x, ∀ j ∈ S x, i + 1 ≠ j := by
    intro x i hi j hj hij
    subst hij
    exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hi).2 (hc5 i)
      (Finset.mem_filter.mp hj).2
  have hS_c5 : ∀ i : Fin 5, S (c5 i) = {i - 1, i + 1} := by
    intro i
    ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hadj
      by_contra hne; push Not at hne
      rcases fin5_not_adj_cases i j hne.1 hne.2 with rfl | rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hc5_nonadj i hadj
      · have := hc5_nonadj (i + 3); rw [(fin5_excl_facts i).2.2.2.1] at this
        exact this hadj.symm
    · rintro (rfl | rfl)
      · have := hc5 (i - 1); rw [(fin5_excl_facts i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at this
        exact this.symm
      · exact hc5 i
  have hS_empty_iso : ∀ x y : V, S x = ∅ → ¬ G.Adj x y := by
    intro x y hx hxy
    obtain ⟨i, hi1, hi2⟩ := fin5_miss_edge (S y) (hS_ind y)
    have hnx1 : ¬ G.Adj x (c5 i) := fun h => by
      have : i ∈ S x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩; rw [hx] at this; simp at this
    have hnx2 : ¬ G.Adj x (c5 (i + 1)) := fun h => by
      have : i + 1 ∈ S x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩; rw [hx] at this; simp at this
    have hny1 : ¬ G.Adj y (c5 i) := fun h => hi1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hny2 : ¬ G.Adj y (c5 (i + 1)) := fun h => hi2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h1 : x ≠ c5 i := fun h => hnx2 (h ▸ hc5 i)
    have h2 : x ≠ c5 (i + 1) := fun h => hnx1 (h ▸ (hc5 i).symm)
    have h3 : y ≠ c5 i := fun h => hny2 (h ▸ hc5 i)
    have h4 : y ≠ c5 (i + 1) := fun h => hny1 (h ▸ (hc5 i).symm)
    rcases hcross x y (c5 i) (c5 (i + 1)) h1 h2 h3 h4 hxy (hc5 i) with h | h | h | h
    · exact hnx1 h
    · exact hnx2 h
    · exact hny1 h
    · exact hny2 h
  have hS_single_nbr : ∀ (x y : V) (i : Fin 5), S x = {i} → G.Adj x y → y ≠ c5 i →
      S y = {i + 1, i + 3} ∨ S y = {i + 2, i + 4} := by
    intro x y i hx hxy _
    have hf := fin5_excl_facts i
    have hhit : ∀ k : Fin 5, k ≠ i → k + 1 ≠ i → k ∈ S y ∨ k + 1 ∈ S y := by
      intro k hk1 hk2
      have hnx1 : ¬ G.Adj x (c5 k) := fun h => by
        have : k ∈ S x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hx, Finset.mem_singleton] at this; exact hk1 this
      have hnx2 : ¬ G.Adj x (c5 (k + 1)) := fun h => by
        have : k + 1 ∈ S x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hx, Finset.mem_singleton] at this; exact hk2 this
      have h1 : x ≠ c5 k := fun h => hnx2 (h ▸ hc5 k)
      have h2 : x ≠ c5 (k + 1) := fun h => hnx1 (h ▸ (hc5 k).symm)
      by_cases hy1 : y = c5 k
      · right; subst hy1; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc5 k⟩
      · by_cases hy2 : y = c5 (k + 1)
        · left; subst hy2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hc5 k).symm⟩
        · rcases hcross x y (c5 k) (c5 (k + 1)) h1 h2 hy1 hy2 hxy (hc5 k) with h | h | h | h
          · exact absurd h hnx1
          · exact absurd h hnx2
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h1 := hhit (i + 1) hf.2.2.2.2.2.1 hf.2.2.2.2.2.2.1
    have h2 := hhit (i + 2) hf.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.1
    have h3 := hhit (i + 3) hf.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.1
    rw [hf.1] at h1; rw [hf.2.1] at h2; rw [hf.2.2.1] at h3
    exact fin5_hit_three_edges i (S y) (hS_ind y) h1 h2 h3
  have hS_single_excl : ∀ (x y1 y2 : V) (i : Fin 5), S x = {i} →
      G.Adj x y1 → S y1 = {i + 1, i + 3} →
      G.Adj x y2 → S y2 = {i + 2, i + 4} → False := by
    intro x y1 y2 i _ hxy1 hy1 hxy2 hy2
    have hf := fin5_excl_facts i
    have hy1_adj : G.Adj y1 (c5 (i + 1)) := by
      have : i + 1 ∈ S y1 := by rw [hy1]; simp
      exact (Finset.mem_filter.mp this).2
    have hy2_adj : G.Adj y2 (c5 (i + 4)) := by
      have : i + 4 ∈ S y2 := by rw [hy2]; simp
      exact (Finset.mem_filter.mp this).2
    have hy1y2_nadj : ¬ G.Adj y1 y2 := fun h => not_adj_of_cliqueFree_three hTF hxy1 h hxy2
    have hy1_n4 : ¬ G.Adj y1 (c5 (i + 4)) := fun h => by
      have : i + 4 ∈ S y1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hy1] at this; exact hf.2.2.2.2.2.2.2.2.2.2.2.1 this
    have hy2_n1 : ¬ G.Adj y2 (c5 (i + 1)) := fun h => by
      have : i + 1 ∈ S y2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hy2] at this; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.1 this
    have hc14_nadj : ¬ G.Adj (c5 (i + 1)) (c5 (i + 4)) := by
      have := hc5_nonadj (i + 4); rw [hf.2.2.2.2.1] at this; exact fun h => this h.symm
    have hne1 : y1 ≠ y2 := fun h => by
      subst h; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hy1.symm.trans hy2)
    have hne2 : y1 ≠ c5 (i + 4) := fun h => by
      subst h; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ((hS_c5 (i + 4)).symm.trans hy1)
    have hne3 : c5 (i + 1) ≠ y2 := fun h => by
      subst h; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ((hS_c5 (i + 1)).symm.trans hy2)
    have hne4 : c5 (i + 1) ≠ c5 (i + 4) := fun h =>
      hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hinj h)
    rcases hcross y1 (c5 (i + 1)) y2 (c5 (i + 4)) hne1 hne2 hne3 hne4 hy1_adj hy2_adj with
      h | h | h | h
    · exact hy1y2_nadj h
    · exact hy1_n4 h
    · exact hy2_n1 h.symm
    · exact hc14_nadj h
  let φ : V → Fin 5 := fun x =>
    if h2 : ∃ i : Fin 5, S x = {i - 1, i + 1} then h2.choose
    else if h1 : ∃ i : Fin 5, S x = {i} then
      let i := h1.choose
      if ∃ y : V, G.Adj x y ∧ S y = {i + 1, i + 3} then i + 1 else i - 1
    else 0
  have hφ_pair : ∀ (x : V) (i : Fin 5), S x = {i - 1, i + 1} → φ x = i := by
    intro x i hxi
    have hex : ∃ j : Fin 5, S x = {j - 1, j + 1} := ⟨i, hxi⟩
    dsimp [φ]; rw [dif_pos hex]
    exact fin5_pair_eq_inj i hex.choose (hxi.symm.trans hex.choose_spec)
  have hφ_single_not_pair : ∀ (x : V) (i : Fin 5), S x = {i} → ¬ ∃ j : Fin 5, S x = {j - 1, j + 1} := by
    intro x i hxi ⟨j, hxj⟩; exact fin5_single_ne_pair i j (hxi.symm.trans hxj)
  have hφ_single : ∀ (x : V) (i : Fin 5), S x = {i} →
      φ x = if ∃ y : V, G.Adj x y ∧ S y = {i + 1, i + 3} then i + 1 else i - 1 := by
    intro x i hxi
    have hnp := hφ_single_not_pair x i hxi
    have hex : ∃ j : Fin 5, S x = {j} := ⟨i, hxi⟩
    dsimp [φ]; rw [dif_neg hnp, dif_pos hex]
    have hch : hex.choose = i := Finset.singleton_injective (hex.choose_spec.symm.trans hxi)
    simp only [hch]
  apply hnoC5
  refine ⟨φ, fun x y hxy => ?_⟩
  rcases fin5_indep_cases (S x) (hS_ind x) with hx0 | ⟨i, hxi⟩ | ⟨i, hxi⟩
  · exact absurd hxy (hS_empty_iso x y hx0)
  · rw [hφ_single x i hxi]
    have hf := fin5_excl_facts i
    by_cases hy_eq : y = c5 i
    · subst hy_eq
      rw [hφ_pair (c5 i) i (hS_c5 i)]
      split_ifs
      · right; rfl
      · left; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · rcases hS_single_nbr x y i hxi hxy hy_eq with hy1 | hy2
      · have hex1 : ∃ z : V, G.Adj x z ∧ S z = {i + 1, i + 3} := ⟨y, hxy, hy1⟩
        rw [if_pos hex1]
        rw [hφ_pair y (i + 2) (hy1.trans (fin5_pair_shift1 i))]
        left; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · have hnex1 : ¬ ∃ z : V, G.Adj x z ∧ S z = {i + 1, i + 3} := by
          rintro ⟨z, hxz, hz⟩; exact hS_single_excl x z y i hxi hxz hz hxy hy2
        rw [if_neg hnex1]
        rw [hφ_pair y (i - 2) (hy2.trans (fin5_pair_shift2 i))]
        right; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · rcases fin5_indep_cases (S y) (hS_ind y) with hy0 | ⟨j, hyj⟩ | ⟨j, hyj⟩
    · exact absurd hxy.symm (hS_empty_iso y x hy0)
    · rw [hφ_single y j hyj]
      have hf := fin5_excl_facts j
      by_cases hx_eq : x = c5 j
      · subst hx_eq
        rw [hφ_pair (c5 j) j (hS_c5 j)]
        split_ifs
        · left; rfl
        · right; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · rcases hS_single_nbr y x j hyj hxy.symm hx_eq with hx1 | hx2
        · have hex1 : ∃ z : V, G.Adj y z ∧ S z = {j + 1, j + 3} := ⟨x, hxy.symm, hx1⟩
          rw [if_pos hex1]
          rw [hφ_pair x (j + 2) (hx1.trans (fin5_pair_shift1 j))]
          right; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        · have hnex1 : ¬ ∃ z : V, G.Adj y z ∧ S z = {j + 1, j + 3} := by
            rintro ⟨z, hyz, hz⟩; exact hS_single_excl y z x j hyj hyz hz hxy.symm hx2
          rw [if_neg hnex1]
          rw [hφ_pair x (j - 2) (hx2.trans (fin5_pair_shift2 j))]
          left; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · rw [hφ_pair x i hxi, hφ_pair y j hyj]
      apply fin5_adj_of_disj_pairs i j
      rw [← hxi, ← hyj, Finset.disjoint_left]
      intro k hkx hky
      exact not_adj_of_cliqueFree_three hTF hxy (Finset.mem_filter.mp hky).2
        (Finset.mem_filter.mp hkx).2

/- ## Section 6: Residual colorability bridges & low-density tightenings -/

lemma caseA_R_edgeless_colorable3 {V : Type} [Fintype V]
    (G : SimpleGraph V) (hTF : G.CliqueFree 3) (u w : V)
    (hR0 : (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).edgeSet.ncard = 0) :
    G.Colorable 3 := by
  classical
  have hR_ind : ∀ x y : V, x ∈ (G.neighborSet u ∪ G.neighborSet w)ᶜ →
      y ∈ (G.neighborSet u ∪ G.neighborSet w)ᶜ → ¬ G.Adj x y := by
    intro x y hx hy hxy
    let R : Set V := (G.neighborSet u ∪ G.neighborSet w)ᶜ
    have hne : (G.induce R).edgeSet.Nonempty := by
      refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_⟩
      simpa using hxy
    have hpos : 0 < (G.induce R).edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
    dsimp only [R] at hpos
    omega
  let c : V → Fin 3 := fun z =>
    if G.Adj u z then 0 else if G.Adj w z then 1 else 2
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro x y hxy
  dsimp [c]
  by_cases hux : G.Adj u x
  · by_cases huy : G.Adj u y
    · exact absurd hxy (fun h => not_adj_of_cliqueFree_three hTF hux h huy)
    · by_cases hwy : G.Adj w y <;> simp [hux, huy, hwy]
  · by_cases hwx : G.Adj w x
    · by_cases huy : G.Adj u y
      · simp [hux, hwx, huy]
      · by_cases hwy : G.Adj w y
        · exact absurd hxy (fun h => not_adj_of_cliqueFree_three hTF hwx h hwy)
        · simp [hux, hwx, huy, hwy]
    · by_cases huy : G.Adj u y
      · simp [hux, hwx, huy]
      · by_cases hwy : G.Adj w y
        · simp [hux, hwx, huy, hwy]
        · exact absurd hxy (hR_ind x y (by simp [SimpleGraph.mem_neighborSet, hux, hwx])
            (by simp [SimpleGraph.mem_neighborSet, huy, hwy]))

lemma caseA_R_bipartite_colorable4 {V : Type} [Fintype V]
    (G : SimpleGraph V) (hTF : G.CliqueFree 3) (u w : V)
    (hRbip : (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).Colorable 2) :
    G.Colorable 4 := by
  classical
  obtain ⟨cR⟩ := hRbip
  let R : Set V := (G.neighborSet u ∪ G.neighborSet w)ᶜ
  let c : V → Fin 4 := fun z =>
    if G.Adj u z then 0
    else if G.Adj w z then 1
    else if hz : z ∈ R then if cR ⟨z, hz⟩ = 0 then 2 else 3
    else 2
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro x y hxy
  dsimp [c]
  by_cases hux : G.Adj u x
  · by_cases huy : G.Adj u y
    · exact absurd hxy (fun h => not_adj_of_cliqueFree_three hTF hux h huy)
    · by_cases hwy : G.Adj w y
      · simp [hux, huy, hwy]
      · have hyR : y ∈ R := by simp [R, SimpleGraph.mem_neighborSet, huy, hwy]
        simp only [hux, ↓reduceIte, huy, hwy, hyR]
        split_ifs <;> decide
  · by_cases hwx : G.Adj w x
    · by_cases huy : G.Adj u y
      · simp [hux, hwx, huy]
      · by_cases hwy : G.Adj w y
        · exact absurd hxy (fun h => not_adj_of_cliqueFree_three hTF hwx h hwy)
        · have hyR : y ∈ R := by simp [R, SimpleGraph.mem_neighborSet, huy, hwy]
          simp only [hux, ↓reduceIte, hwx, huy, hwy, hyR]
          split_ifs <;> decide
    · have hxR : x ∈ R := by simp [R, SimpleGraph.mem_neighborSet, hux, hwx]
      by_cases huy : G.Adj u y
      · simp only [hux, ↓reduceIte, hwx, hxR, huy]
        split_ifs <;> decide
      · by_cases hwy : G.Adj w y
        · simp only [hux, ↓reduceIte, hwx, hxR, huy, hwy]
          split_ifs <;> decide
        · have hyR : y ∈ R := by simp [R, SimpleGraph.mem_neighborSet, huy, hwy]
          simp only [hux, ↓reduceIte, hwx, hxR, huy, hwy, hyR]
          have hne : cR ⟨x, hxR⟩ ≠ cR ⟨y, hyR⟩ := cR.valid hxy
          have hfin2 : ∀ a b : Fin 2, a ≠ b →
              (if a = 0 then (2 : Fin 4) else 3) ≠ (if b = 0 then 2 else 3) := by decide
          exact hfin2 (cR ⟨x, hxR⟩) (cR ⟨y, hyR⟩) hne

private lemma low_density_indep_347 {n e i : ℕ}
    (hn : 0 < n) (h9e : 9 * e ≤ n ^ 2) (h5i : 5 * i < 2 * n)
    (hcoup : 2 * n * (n - i) ^ 2 < 25 * (n - 2 * i) * e) :
    1000 * i < 347 * n := by
  have hi_le : i ≤ n := by omega
  have h2i_le : 2 * i ≤ n := by omega
  have h1 : 18 * n * (n - i) ^ 2 < 25 * (n - 2 * i) * n ^ 2 := by nlinarith
  have h1z : 18 * (n : ℤ) * ((n : ℤ) - (i : ℤ)) ^ 2 <
      25 * ((n : ℤ) - 2 * (i : ℤ)) * (n : ℤ) ^ 2 := by
    have : ((18 * n * (n - i) ^ 2 : ℕ) : ℤ) < ((25 * (n - 2 * i) * n ^ 2 : ℕ) : ℤ) :=
      Nat.cast_lt.mpr h1
    push_cast [Nat.cast_sub hi_le, Nat.cast_sub h2i_le] at this
    exact this
  have hnq : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hquad : 18 * (i : ℤ) ^ 2 + 14 * (n : ℤ) * (i : ℤ) < 7 * (n : ℤ) ^ 2 := by nlinarith
  by_contra hge; push Not at hge
  have hiz : 347 * (n : ℤ) ≤ 1000 * (i : ℤ) := by exact_mod_cast hge
  nlinarith

private lemma low_density_union_612 {n e u r : ℕ}
    (hn : 0 < n) (h9e : 9 * e ≤ n ^ 2) (hur : u + r = n) (hr_pos : 0 < r)
    (hlin : 4 * n ^ 2 * r + n ^ 3 < 100 * e * r)
    (hquad : 8 * n ^ 5 * r + 2 * (100 * e * r) * (4 * n ^ 2 * r + n ^ 3) <
      (100 * e * r) ^ 2 + (4 * n ^ 2 * r + n ^ 3) ^ 2) :
    1000 * u < 612 * n := by
  have hnz : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hrz : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr_pos
  have hlin_z : (0 : ℤ) < 100 * (e : ℤ) * (r : ℤ) - (4 * (n : ℤ) ^ 2 * (r : ℤ) + (n : ℤ) ^ 3) := by
    have : ((4 * n ^ 2 * r + n ^ 3 : ℕ) : ℤ) < ((100 * e * r : ℕ) : ℤ) := Nat.cast_lt.mpr hlin
    push_cast at this; linarith
  have hsq_z : 8 * (n : ℤ) ^ 5 * (r : ℤ) <
      (100 * (e : ℤ) * (r : ℤ) - (4 * (n : ℤ) ^ 2 * (r : ℤ) + (n : ℤ) ^ 3)) ^ 2 := by
    have : ((8 * n ^ 5 * r + 2 * (100 * e * r) * (4 * n ^ 2 * r + n ^ 3) : ℕ) : ℤ) <
        (((100 * e * r) ^ 2 + (4 * n ^ 2 * r + n ^ 3) ^ 2 : ℕ) : ℤ) := Nat.cast_lt.mpr hquad
    push_cast at this; linarith
  have h9e_z : 9 * (e : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast h9e
  have hdiff_le : 9 * (100 * (e : ℤ) * (r : ℤ) - (4 * (n : ℤ) ^ 2 * (r : ℤ) + (n : ℤ) ^ 3)) ≤
      (64 * (r : ℤ) - 9 * (n : ℤ)) * (n : ℤ) ^ 2 := by nlinarith
  have hpos_rhs : (0 : ℤ) < 64 * (r : ℤ) - 9 * (n : ℤ) := by nlinarith
  have hsq2 : 81 * (8 * (n : ℤ) ^ 5 * (r : ℤ)) <
      ((64 * (r : ℤ) - 9 * (n : ℤ)) * (n : ℤ) ^ 2) ^ 2 := by nlinarith
  have hpoly : 0 < 4096 * (r : ℤ) ^ 2 - 1800 * (n : ℤ) * (r : ℤ) + 81 * (n : ℤ) ^ 2 := by
    have hn4 : (0 : ℤ) < (n : ℤ) ^ 4 := by positivity
    nlinarith
  by_contra hge; push Not at hge
  have hle_r : 1000 * (r : ℤ) ≤ 388 * (n : ℤ) := by
    have : (u : ℤ) + (r : ℤ) = (n : ℤ) := by exact_mod_cast hur
    have : 612 * (n : ℤ) ≤ 1000 * (u : ℤ) := by exact_mod_cast hge
    linarith
  have hneg : 4096 * (r : ℤ) ^ 2 - 1800 * (n : ℤ) * (r : ℤ) + 81 * (n : ℤ) ^ 2 ≤ 0 := by
    have hprod1 : (64 * (r : ℤ) - 9 * (n : ℤ)) * (1000 * (r : ℤ) - 388 * (n : ℤ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos_rhs.le (by linarith)
    nlinarith
  linarith

end Helpers

/- ## Section 7: Main reduction -/

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.H3 := by
  intro h1 h2 h3 V _ G hTF hn12 _ hhigh hmom hα h3col h4col hnoC5 h13 hCaseA
  classical
  by_contra hno
  push Not at hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := fun V' hV' => hno V' hV'
  obtain ⟨u0, w0, huw0, hnuw0, hcov0, _, _, _⟩ := hCaseA
  have hcomp : ∀ I : Set V, G.IsIndepSet I →
      2 * (Fintype.card V - I.ncard) ^ 2 < 25 * (G.induce Iᶜ).edgeSet.ncard :=
    fun I hI => indep_complement_edge_bound G hH hα I hI
  have hcoup : ∀ I : Set V, G.IsIndepSet I →
      2 * Fintype.card V * (Fintype.card V - I.ncard) ^ 2 <
        25 * (Fintype.card V - 2 * I.ncard) * G.edgeSet.ncard :=
    fun I hI => indep_density_coupling G hH hα I hI
  have hC4 := exists_C4_of_caseA G hTF hn12 hH hα u0 w0 huw0 hnuw0 hcov0
  obtain ⟨c5, hc5_inj, hc5_adj⟩ := exists_C5_of_caseA G hTF hH hα u0 w0 hcov0
  have hC5 : ∃ v : Fin 5 → V, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) :=
    ⟨c5, hc5_inj, hc5_adj⟩
  have h2K2 := exists_induced_2K2_of_C5 G hTF hnoC5 c5 hc5_inj hc5_adj
  have h10e : Fintype.card V ^ 2 < 10 * G.edgeSet.ncard :=
    (caseA_four_part_cuts G hTF hH hα u0 w0 huw0 hnuw0 hcov0).2.2.2.2.1
  have hwit : ∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard :=
    ⟨u0, w0, huw0, hnuw0, hcov0⟩
  have hall_pairs : ∀ u w : V, u ≠ w → ¬ G.Adj u w →
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
      let n := Fintype.card V
      let A := G.neighborSet u \ G.neighborSet w
      let B := G.neighborSet w \ G.neighborSet u
      50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * n ∧
      B.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet u).ncard) * (G.induce (A ∪ B)).edgeSet.ncard ∧
      A.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet w).ncard) * (G.induce (A ∪ B)).edgeSet.ncard := by
    intro u w huw hnuw hcov
    obtain ⟨hC, hAB1, hAB2, _, _, _, _⟩ :=
      caseA_four_part_cuts G hTF hH hα u w huw hnuw hcov
    exact ⟨hC, hAB1, hAB2⟩
  by_cases h9e : 9 * G.edgeSet.ncard ≤ Fintype.card V ^ 2
  · have hno4 : ¬ G.Colorable 4 := fun hc4 => by have := h4col hc4; omega
    have h347 : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * Fintype.card V :=
      fun I hI => low_density_indep_347 (by omega) h9e (hα I hI) (hcoup I hI)
    have hall1 : ∀ u w : V, u ≠ w → ¬ G.Adj u w →
        Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
        let n := Fintype.card V
        let A := G.neighborSet u \ G.neighborSet w
        let B := G.neighborSet w \ G.neighborSet u
        let R := (G.neighborSet u ∪ G.neighborSet w)ᶜ
        50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * n ∧
        1000 * (G.neighborSet u ∪ G.neighborSet w).ncard < 612 * n ∧
        ¬ (G.induce R).Colorable 2 ∧
        B.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet u).ncard) * (G.induce (A ∪ B)).edgeSet.ncard ∧
        A.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet w).ncard) * (G.induce (A ∪ B)).edgeSet.ncard := by
      intro u w huw hnuw hcov
      obtain ⟨hC, hAB1, hAB2, _, _, hlin, hquad⟩ :=
        caseA_four_part_cuts G hTF hH hα u w huw hnuw hcov
      have hUR : (G.neighborSet u ∪ G.neighborSet w).ncard +
          (G.neighborSet u ∪ G.neighborSet w)ᶜ.ncard = Fintype.card V := by
        rw [← Set.ncard_union_eq disjoint_compl_right, Set.union_compl_self, Set.ncard_univ,
          Nat.card_eq_fintype_card]
      have hRpos : 0 < (G.neighborSet u ∪ G.neighborSet w)ᶜ.ncard := by
        have hdu := deg_lt_two_fifths_of_alpha G hTF hα u
        have hdw := deg_lt_two_fifths_of_alpha G hTF hα w
        have hle := Set.ncard_union_le (G.neighborSet u) (G.neighborSet w)
        omega
      have h612 := low_density_union_612 (by omega) h9e hUR hRpos hlin hquad
      have hRbip : ¬ (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).Colorable 2 :=
        fun hb => hno4 (caseA_R_bipartite_colorable4 G hTF u w hb)
      exact ⟨hC, h612, hRbip, hAB1, hAB2⟩
    obtain ⟨V', hV1, hV2⟩ :=
      h1 V G hTF hn12 h10e h9e hmom h347 hcomp hno4 hnoC5 h13 hC4 hC5 h2K2 hwit hall1
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  · push Not at h9e
    by_cases hc3 : G.Colorable 3
    · have h12e : 3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard := h3col hc3
      obtain ⟨V', hV1, hV2⟩ :=
        h2 V G hTF hn12 h12e hhigh hmom hα hcomp hcoup hc3 hnoC5 h13 hC4 hC5 h2K2 hwit hall_pairs
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    · have hall3 : ∀ u w : V, u ≠ w → ¬ G.Adj u w →
          Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
          let n := Fintype.card V
          let A := G.neighborSet u \ G.neighborSet w
          let B := G.neighborSet w \ G.neighborSet u
          50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * n ∧
          0 < (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).edgeSet.ncard ∧
          B.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet u).ncard) * (G.induce (A ∪ B)).edgeSet.ncard ∧
          A.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet w).ncard) * (G.induce (A ∪ B)).edgeSet.ncard := by
        intro u w huw hnuw hcov
        obtain ⟨hC, hAB1, hAB2⟩ := hall_pairs u w huw hnuw hcov
        have hRpos : 0 < (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).edgeSet.ncard := by
          by_contra h0
          have heq0 : (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).edgeSet.ncard = 0 := by omega
          exact hc3 (caseA_R_edgeless_colorable3 G hTF u w heq0)
        exact ⟨hC, hRpos, hAB1, hAB2⟩
      obtain ⟨V', hV1, hV2⟩ :=
        h3 V G hTF hn12 h9e hhigh hmom hα hcomp hcoup hc3 hnoC5 h13 hC4 hC5 h2K2 hwit hall3
      exact absurd hV2 (not_le.mpr (hH V' hV1))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1
