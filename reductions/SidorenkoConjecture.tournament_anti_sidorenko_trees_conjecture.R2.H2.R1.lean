import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2

-- Reduction SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R2.H2.R1 of step SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R2.H2
-- Credit: @danwahl

/-!
# Subdivided-Star Elimination and Lower-Order Bound for Tournament Anti-Sidorenko Trees (`R2.H2`)

Eliminates all cherry-free subdivided stars `S(2^a, 1^b)` (`b ≤ 1`, all `a ≥ 2`, including
`S(2, 2, 1)` and `S(2, 2, 2)`) and forces `7 ≤ Fintype.card V` directly from
`SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R2.H2`:
1. **Balanced length-2 leg pairing inequality** (`leg2_pair_bound`): for every vertex `x` in any
   tournament `G` on `N` vertices, letting `g_+(x) = |{(u, w) | x → u → w}|` and
   `f_-(x) = |{(u, w) | u → x ∧ u → w}|`, we have `g_+(x) + f_-(x) ≤ |E(G)| = N(N - 1)/2`,
   hence `16 * g_+(x) * f_-(x) ≤ N^4`.
2. **All cherry-free subdivided stars** (`subdivided_star_anti_sidorenko`): given `a = 2p + r`
   length-2 legs and `b ≤ 1` length-1 leaves at center `c`, orient `p + r` length-2 legs as
   `c → u → w` and `p` length-2 legs as `c ← u → w`, and orient any single length-1 leaf as
   `c → y` (when `r = 0`) or `y → c` (when `r = 1`). Fibering `D →g G` over `φ c` and applying
   `leg2_pair_bound` plus the 4 residual core bounds (`∅`, `K₂`, `P₃`, directed `P₄`) yields
   `2 ^ |E(T)| * homCount D G ≤ N ^ |V|`.
3. **Lower-order bound** (`cherry_free_non_substar_seven_verts`): in any cherry-free tree with a
   vertex `z` of degree `≥ 3`, at most one neighbor of `z` is a leaf, so at least two neighbors of
   `z` have children, giving `|V| ≥ 6`; when `|V| = 6`, every vertex is accounted for and `T` is
   `S(2, 2, 1)` (a subdivided star). Thus `7 ≤ Fintype.card V`.

Splits the remaining cherry-free, non-subdivided-star trees (`7 ≤ Fintype.card V`, `∃ z, 3 ≤ T.degree z`) into:
- `H1`: radius at most 2 (`∃ c : V, ∀ v : V, T.dist c v ≤ 2`, where some neighbor of `c` has degree `≥ 3`);
- `H2`: radius at least 3 (`¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2`).
-/

namespace OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1

open SimpleGraph Digraph Finset
open scoped Classical

private lemma tournament_indeg_add_outdeg {W : Type} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsTournament) (z : W) :
    (Finset.univ.filter fun w => G.Adj w z).card + (Finset.univ.filter fun w => G.Adj z w).card =
      Fintype.card W - 1 := by
  have hdisj : Disjoint (Finset.univ.filter fun w => G.Adj w z) (Finset.univ.filter fun w => G.Adj z w) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have hwz : G.Adj w z := (Finset.mem_filter.mp h1).2
    have hzw : G.Adj z w := (Finset.mem_filter.mp h2).2
    exact (hG.2 w z (fun h => hG.1 w (h ▸ hwz))).mp hwz hzw
  have hunion : (Finset.univ.filter fun w => G.Adj w z) ∪ (Finset.univ.filter fun w => G.Adj z w) =
      Finset.univ.erase z := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro (h | h)
      · exact fun heq => hG.1 z (heq ▸ h)
      · exact fun heq => hG.1 z (heq ▸ h)
    · intro hne
      by_cases h : G.Adj w z
      · exact Or.inl h
      · exact Or.inr (not_not.mp fun h' => h ((hG.2 w z hne).mpr h'))
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]

private lemma tournament_twice_sum_outdeg {W : Type} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsTournament) :
    2 * (∑ u : W, (Finset.univ.filter fun w => G.Adj u w).card) = Fintype.card W * (Fintype.card W - 1) := by
  have hsymm : ∑ u : W, (Finset.univ.filter fun w => G.Adj u w).card =
      ∑ u : W, (Finset.univ.filter fun w => G.Adj w u).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hsum : (∑ u : W, (Finset.univ.filter fun w => G.Adj w u).card) +
      (∑ u : W, (Finset.univ.filter fun w => G.Adj u w).card) = Fintype.card W * (Fintype.card W - 1) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun u _ => tournament_indeg_add_outdeg G hG u]
    simp
  omega

private lemma leg2_pair_bound {W : Type} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsTournament) (x : W) :
    16 * ((Finset.univ.filter fun p : W × W => G.Adj x p.1 ∧ G.Adj p.1 p.2).card *
      (Finset.univ.filter fun p : W × W => G.Adj p.1 x ∧ G.Adj p.1 p.2).card) ≤
      (Fintype.card W) ^ 4 := by
  let A : Finset (W × W) := Finset.univ.filter fun p : W × W => G.Adj x p.1 ∧ G.Adj p.1 p.2
  let B : Finset (W × W) := Finset.univ.filter fun p : W × W => G.Adj p.1 x ∧ G.Adj p.1 p.2
  let E : Finset (W × W) := Finset.univ.filter fun p : W × W => G.Adj p.1 p.2
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have hxp : G.Adj x p.1 := (Finset.mem_filter.mp h1).2.1
    have hpx : G.Adj p.1 x := (Finset.mem_filter.mp h2).2.1
    exact (hG.2 x p.1 (fun h => hG.1 x (h ▸ hxp))).mp hxp hpx
  have hsub : A ∪ B ⊆ E := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩
  have hE_card : E.card = ∑ u : W, (Finset.univ.filter fun w => G.Adj u w).card := by
    have h1 : E.card = ∑ p : W × W, if G.Adj p.1 p.2 then 1 else 0 := by
      dsimp only [E]; rw [Finset.card_filter]
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
  have hAB_le : A.card + B.card ≤ E.card := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsub
  have h2E := tournament_twice_sum_outdeg G hG
  have h2AB : 2 * (A.card + B.card) ≤ (Fintype.card W) ^ 2 := by
    have hle : Fintype.card W * (Fintype.card W - 1) ≤ (Fintype.card W) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    omega
  change 16 * (A.card * B.card) ≤ (Fintype.card W) ^ 4
  have h4 : 4 * (A.card * B.card) ≤ (A.card + B.card) ^ 2 := by
    zify; nlinarith [sq_nonneg ((A.card : ℤ) - B.card)]
  have h16 : 16 * (A.card * B.card) ≤ (2 * (A.card + B.card)) ^ 2 := by
    calc 16 * (A.card * B.card) = 4 * (4 * (A.card * B.card)) := by ring
      _ ≤ 4 * (A.card + B.card) ^ 2 := Nat.mul_le_mul_left 4 h4
      _ = (2 * (A.card + B.card)) ^ 2 := by ring
  calc 16 * (A.card * B.card) ≤ (2 * (A.card + B.card)) ^ 2 := h16
    _ ≤ ((Fintype.card W) ^ 2) ^ 2 := Nat.pow_le_pow_left h2AB 2
    _ = (Fintype.card W) ^ 4 := by ring

private lemma residual_sum_bound {W : Type} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsTournament) (r b : ℕ) (hr : r ≤ 1) (hb : b ≤ 1) :
    2 ^ (2 * r + b) * ∑ x : W,
      (if r = 0 then (if b = 0 then 1 else (Finset.univ.filter fun w => G.Adj x w).card)
       else if b = 0 then (Finset.univ.filter fun p : W × W => G.Adj x p.1 ∧ G.Adj p.1 p.2).card
       else (Finset.univ.filter fun w => G.Adj w x).card *
            (Finset.univ.filter fun p : W × W => G.Adj x p.1 ∧ G.Adj p.1 p.2).card) ≤
      (Fintype.card W) ^ (1 + 2 * r + b) := by
  let N : ℕ := Fintype.card W
  let indeg : W → ℕ := fun z => (Finset.univ.filter fun w => G.Adj w z).card
  let outdeg : W → ℕ := fun z => (Finset.univ.filter fun w => G.Adj z w).card
  have hdeg : ∀ z : W, indeg z + outdeg z = N - 1 := fun z => tournament_indeg_add_outdeg G hG z
  have hamgm : ∀ z : W, 4 * (indeg z * outdeg z) ≤ N ^ 2 := fun z => by
    have h1 := hdeg z; have hle : indeg z + outdeg z ≤ N := by omega
    zify at hle ⊢; nlinarith [sq_nonneg ((indeg z : ℤ) - outdeg z)]
  have hsum_amgm : 4 * ∑ z : W, indeg z * outdeg z ≤ N ^ 3 := by
    rw [Finset.mul_sum]
    calc ∑ z : W, 4 * (indeg z * outdeg z) ≤ ∑ _z : W, N ^ 2 := Finset.sum_le_sum fun z _ => hamgm z
      _ = N * N ^ 2 := by simp [N]
      _ = N ^ 3 := by ring
  have hgplus : ∀ x : W, (Finset.univ.filter fun p : W × W => G.Adj x p.1 ∧ G.Adj p.1 p.2).card =
      ∑ u : W, if G.Adj x u then outdeg u else 0 := by
    intro x
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hxu : G.Adj x u
    · simp only [hxu, true_and, ↓reduceIte, outdeg, Finset.card_filter]
    · simp only [hxu, false_and, ↓reduceIte, Finset.sum_const_zero]
  have hr_cases : r = 0 ∨ r = 1 := by omega
  have hb_cases : b = 0 ∨ b = 1 := by omega
  rcases hr_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
  · simp only [Nat.mul_zero, zero_add, Nat.add_zero, pow_zero, one_mul, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, pow_one, le_refl]
  · simp only [Nat.mul_zero, zero_add, pow_one, ↓reduceIte, one_ne_zero]
    have h2E := tournament_twice_sum_outdeg G hG
    have hle : N * (N - 1) ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left N (Nat.sub_le N 1)
    rw [show 1 + 0 + 1 = 2 by rfl]
    dsimp only [N] at hle ⊢; omega
  · simp only [Nat.mul_one, Nat.add_zero, one_ne_zero, ↓reduceIte]
    have hrew : ∑ x : W, (Finset.univ.filter fun p : W × W => G.Adj x p.1 ∧ G.Adj p.1 p.2).card =
        ∑ u : W, indeg u * outdeg u := by
      simp_rw [hgplus]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [hrew]
    exact hsum_amgm
  · simp only [Nat.mul_one, one_ne_zero, ↓reduceIte]
    have hrew : ∑ x : W, indeg x * (Finset.univ.filter fun p : W × W => G.Adj x p.1 ∧ G.Adj p.1 p.2).card =
        ∑ x : W, ∑ u : W, if G.Adj x u then indeg x * outdeg u else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hgplus x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    change 8 * ∑ x : W, indeg x * (Finset.univ.filter fun p : W × W => G.Adj x p.1 ∧ G.Adj p.1 p.2).card ≤ N ^ 4
    rw [hrew]
    have h2ab : 2 * ∑ x : W, ∑ u : W, (if G.Adj x u then indeg x * outdeg u else 0) ≤
        (∑ x : W, ∑ u : W, if G.Adj x u then indeg x ^ 2 else 0) +
        (∑ x : W, ∑ u : W, if G.Adj x u then outdeg u ^ 2 else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs
      · zify; nlinarith [sq_nonneg ((indeg x : ℤ) - outdeg u)]
      · omega
    have hs1 : ∑ x : W, ∑ u : W, (if G.Adj x u then indeg x ^ 2 else 0) =
        ∑ x : W, outdeg x * indeg x ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hs2 : ∑ x : W, ∑ u : W, (if G.Adj x u then outdeg u ^ 2 else 0) =
        ∑ u : W, indeg u * outdeg u ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hcomb : (∑ x : W, outdeg x * indeg x ^ 2) + (∑ u : W, indeg u * outdeg u ^ 2) =
        (N - 1) * ∑ z : W, indeg z * outdeg z := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have := hdeg z
      calc outdeg z * indeg z ^ 2 + indeg z * outdeg z ^ 2
          = (indeg z + outdeg z) * (indeg z * outdeg z) := by ring
        _ = (N - 1) * (indeg z * outdeg z) := by rw [this]
    have h4 : 4 * ((N - 1) * ∑ z : W, indeg z * outdeg z) ≤ N ^ 4 := by
      calc 4 * ((N - 1) * ∑ z : W, indeg z * outdeg z)
          = (N - 1) * (4 * ∑ z : W, indeg z * outdeg z) := by ring
        _ ≤ N * N ^ 3 := Nat.mul_le_mul (by omega) hsum_amgm
        _ = N ^ 4 := by ring
    omega

private lemma subdivided_star_anti_sidorenko {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hnoch : ∀ a b c : V, a ≠ b → (∀ x, T.Adj a x ↔ x = c) → ¬ (∀ x, T.Adj b x ↔ x = c))
    (c : V) (hrad : ∀ v : V, T.dist c v ≤ 2)
    (hdeg2 : ∀ u : V, T.Adj c u → ∀ w₁ w₂ : V, w₁ ≠ c → w₂ ≠ c → T.Adj u w₁ → T.Adj u w₂ → w₁ = w₂) :
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W) [DecidableRel G.Adj],
        G.IsTournament → D.homDensity G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card := by
  let U : Finset V := Finset.univ.filter fun u => T.Adj c u ∧ ∃ w : V, w ≠ c ∧ T.Adj u w
  let Y : Finset V := Finset.univ.filter fun u => T.Adj c u ∧ ¬ ∃ w : V, w ≠ c ∧ T.Adj u w
  let L : Finset V := Finset.univ.filter fun w => w ≠ c ∧ ¬ T.Adj c w
  have hL_parent : ∀ w ∈ L, ∃! u : V, u ∈ U ∧ T.Adj u w := by
    intro w hw
    have hw_ne : w ≠ c := (Finset.mem_filter.mp hw).2.1
    have hw_nadj : ¬ T.Adj c w := (Finset.mem_filter.mp hw).2.2
    obtain ⟨p, hp_len⟩ := hT.connected.exists_walk_length_eq_dist c w
    have hdist : T.dist c w = 2 := by
      have hle := hrad w
      have hne0 : T.dist c w ≠ 0 := fun h0 =>
        hw_ne (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 |>.resolve_right
          (not_not.mpr (hT.connected c w))).symm
      have hne1 : T.dist c w ≠ 1 := by
        intro h1; rw [h1] at hp_len
        cases p with
        | nil => simp at hp_len
        | cons hadj p' =>
          cases p' with
          | nil => exact hw_nadj hadj
          | cons _ _ => simp at hp_len
      omega
    rw [hdist] at hp_len
    cases p with
    | nil => simp at hp_len
    | @cons _ u _ hcu p' =>
      cases p' with
      | nil => simp at hp_len
      | @cons _ w' _ huw p'' =>
        cases p'' with
        | nil =>
          have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu, w, hw_ne, huw⟩
          refine ⟨u, ⟨huU, huw⟩, fun u' ⟨hu'U, hu'w⟩ => ?_⟩
          have hcu' : T.Adj c u' := (Finset.mem_filter.mp hu'U).2.1
          let q1 : T.Walk c w := Walk.cons hcu (Walk.cons huw Walk.nil)
          let q2 : T.Walk c w := Walk.cons hcu' (Walk.cons hu'w Walk.nil)
          have hq1 : q1.IsPath := by rw [Walk.isPath_def]; simp [q1, T.ne_of_adj hcu, T.ne_of_adj huw, hw_ne.symm]
          have hq2 : q2.IsPath := by rw [Walk.isPath_def]; simp [q2, T.ne_of_adj hcu', T.ne_of_adj hu'w, hw_ne.symm]
          exact (congrArg (fun q : T.Walk c w => q.getVert 1) ((hT.existsUnique_path c w).unique hq1 hq2)).symm
        | cons _ _ => simp at hp_len
  have hU_child : ∀ u ∈ U, ∃! w : V, w ∈ L ∧ T.Adj u w := by
    intro u hu
    have hcu : T.Adj c u := (Finset.mem_filter.mp hu).2.1
    obtain ⟨w, hw_ne, huw⟩ := (Finset.mem_filter.mp hu).2.2
    have hw_nadj : ¬ T.Adj c w := by
      intro hcw
      let cyc : T.Walk c c := Walk.cons hcu (Walk.cons huw (Walk.cons hcw.symm Walk.nil))
      have hcyc : cyc.IsCycle := by
        refine Walk.IsCycle.mk (Walk.IsCircuit.mk ⟨?_⟩ (by simp [cyc])) ?_
        · simp [cyc, T.ne_of_adj hcu, T.ne_of_adj huw, hw_ne.symm, (T.ne_of_adj hcu).symm]
        · simp [cyc, T.ne_of_adj huw, (T.ne_of_adj hcu).symm, hw_ne]
      exact hT.isAcyclic cyc hcyc
    have hwL : w ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_ne, hw_nadj⟩
    refine ⟨w, ⟨hwL, huw⟩, fun w' ⟨hw'L, huw'⟩ => ?_⟩
    exact hdeg2 u hcu w' w (Finset.mem_filter.mp hw'L).2.1 hw_ne huw' huw
  let childOf : ↥U → ↥L := fun u => ⟨Classical.choose (hU_child u.1 u.2), (Classical.choose_spec (hU_child u.1 u.2)).1.1⟩
  have hchild_adj : ∀ u : ↥U, T.Adj u.1 (childOf u).1 := fun u => (Classical.choose_spec (hU_child u.1 u.2)).1.2
  have hchild_bij : Function.Bijective childOf := by
    constructor
    · intro u₁ u₂ heq
      have h1 : T.Adj u₁.1 (childOf u₁).1 := hchild_adj u₁
      have h2 : T.Adj u₂.1 (childOf u₁).1 := heq ▸ hchild_adj u₂
      exact Subtype.ext ((hL_parent (childOf u₁).1 (childOf u₁).2).unique ⟨u₁.2, h1⟩ ⟨u₂.2, h2⟩)
    · intro w
      obtain ⟨u, ⟨huU, huw⟩, _⟩ := hL_parent w.1 w.2
      refine ⟨⟨u, huU⟩, Subtype.ext ?_⟩
      exact (hU_child u huU).unique (Classical.choose_spec (hU_child u huU)).1 ⟨w.2, huw⟩
  let eUL : ↥U ≃ ↥L := Equiv.ofBijective childOf hchild_bij
  -- Every vertex in Y is a leaf adjacent to c, so cherry-free gives Y.card ≤ 1!
  have hY_le1 : Y.card ≤ 1 := by
    by_contra hgt
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Y.card)
    have hleaf : ∀ y ∈ Y, ∀ x : V, T.Adj y x ↔ x = c := by
      intro y hy x
      have hcy : T.Adj c y := (Finset.mem_filter.mp hy).2.1
      have hno : ¬ ∃ w : V, w ≠ c ∧ T.Adj y w := (Finset.mem_filter.mp hy).2.2
      constructor
      · intro hyx; by_contra hxc; exact hno ⟨x, hxc, hyx⟩
      · rintro rfl; exact hcy.symm
    exact hnoch y₁ y₂ c hne (hleaf y₁ hy₁) (hleaf y₂ hy₂)
  let a : ℕ := U.card
  let b : ℕ := Y.card
  let p : ℕ := a / 2
  let r : ℕ := a % 2
  have hL_card : L.card = a := by
    dsimp only [a]; rw [← Fintype.card_coe U, ← Fintype.card_coe L]; exact (Fintype.card_congr eUL).symm
  have hdisj_UY : Disjoint U Y := by
    rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hdisj_UYL : Disjoint (U ∪ Y) L := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have hcv : T.Adj c v := (Finset.mem_union.mp h1).elim (fun h => (Finset.mem_filter.mp h).2.1) (fun h => (Finset.mem_filter.mp h).2.1)
    exact (Finset.mem_filter.mp h2).2.2 hcv
  have hc_notU : c ∉ U := fun h => T.loopless.irrefl c (Finset.mem_filter.mp h).2.1
  have hc_notY : c ∉ Y := fun h => T.loopless.irrefl c (Finset.mem_filter.mp h).2.1
  have hc_notL : c ∉ L := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hV_cov : ∀ v : V, v = c ∨ v ∈ U ∨ v ∈ Y ∨ v ∈ L := by
    intro v
    by_cases hvc : v = c
    · exact Or.inl hvc
    · by_cases hadj : T.Adj c v
      · by_cases hex : ∃ w : V, w ≠ c ∧ T.Adj v w
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hex⟩))
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hex⟩)))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc, hadj⟩)))
  have hcard_V : Fintype.card V = 1 + 2 * a + b := by
    have hunion : insert c ((U ∪ Y) ∪ L) = Finset.univ := by
      ext v; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hV_cov v with rfl | h | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr h)
    have htot := congrArg Finset.card hunion
    rw [Finset.card_insert_of_notMem (by simp [hc_notU, hc_notY, hc_notL]),
      Finset.card_union_of_disjoint hdisj_UYL, Finset.card_union_of_disjoint hdisj_UY,
      Finset.card_univ, hL_card] at htot
    dsimp only [a, b]; omega
  have hcard_E : T.edgeFinset.card = 2 * a + b := by have := hT.card_edgeFinset; omega
  -- No edges within U, within L, or between Y and anything other than c
  have hT_edges : ∀ u v : V, T.Adj u v →
      (u = c ∧ v ∈ U) ∨ (v = c ∧ u ∈ U) ∨
      (u = c ∧ v ∈ Y) ∨ (v = c ∧ u ∈ Y) ∨
      (∃ hu : u ∈ U, v = (eUL ⟨u, hu⟩).1) ∨ (∃ hv : v ∈ U, u = (eUL ⟨v, hv⟩).1) := by
    intro u v huv
    have hne : u ≠ v := T.ne_of_adj huv
    rcases hV_cov u with rfl | huU | huY | huL <;> rcases hV_cov v with rfl | hvU | hvY | hvL
    · exact (hne rfl).elim
    · exact Or.inl ⟨rfl, hvU⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hvY⟩))
    · exact ((Finset.mem_filter.mp hvL).2.2 huv).elim
    · exact Or.inr (Or.inl ⟨rfl, huU⟩)
    · -- No edge between two neighbors of c (triangle with c!)
      have hcu : T.Adj c u := (Finset.mem_filter.mp huU).2.1
      have hcv : T.Adj c v := (Finset.mem_filter.mp hvU).2.1
      let cyc : T.Walk c c := Walk.cons hcu (Walk.cons huv (Walk.cons hcv.symm Walk.nil))
      have hcyc : cyc.IsCycle := Walk.IsCycle.mk
        (Walk.IsCircuit.mk ⟨by simp [cyc, T.ne_of_adj hcu, hne, T.ne_of_adj hcv, (T.ne_of_adj hcu).symm]⟩ (by simp [cyc]))
        (by simp [cyc, hne, (T.ne_of_adj hcu).symm, (T.ne_of_adj hcv).symm])
      exact (hT.isAcyclic cyc hcyc).elim
    · exact ((Finset.mem_filter.mp hvY).2.2 ⟨u, fun h => hc_notU (h ▸ huU), huv.symm⟩).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨huU, (hU_child u huU).unique ⟨hvL, huv⟩ (Classical.choose_spec (hU_child u huU)).1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, huY⟩)))
    · exact ((Finset.mem_filter.mp huY).2.2 ⟨v, fun h => hc_notU (h ▸ hvU), huv⟩).elim
    · exact ((Finset.mem_filter.mp huY).2.2 ⟨v, fun h => hc_notY (h ▸ hvY), huv⟩).elim
    · exact ((Finset.mem_filter.mp huY).2.2 ⟨v, fun h => hc_notL (h ▸ hvL), huv⟩).elim
    · exact ((Finset.mem_filter.mp huL).2.2 huv.symm).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hvU, (hU_child v hvU).unique ⟨huL, huv.symm⟩ (Classical.choose_spec (hU_child v hvU)).1⟩))))
    · exact ((Finset.mem_filter.mp hvY).2.2 ⟨u, fun h => hc_notL (h ▸ huL), huv.symm⟩).elim
    · -- No edge between two vertices in L (would form 4-cycle or 3-cycle with c!)
      obtain ⟨pu, ⟨hpuU, hpu_adj⟩, _⟩ := hL_parent u huL
      obtain ⟨pv, ⟨hpvU, hpv_adj⟩, _⟩ := hL_parent v hvL
      by_cases hp_eq : pu = pv
      · subst hp_eq
        exact (hne (hdeg2 pu (Finset.mem_filter.mp hpuU).2.1 u v (Finset.mem_filter.mp huL).2.1
          (Finset.mem_filter.mp hvL).2.1 hpu_adj hpv_adj)).elim
      · have hcpu : T.Adj c pu := (Finset.mem_filter.mp hpuU).2.1
        have hcpv : T.Adj c pv := (Finset.mem_filter.mp hpvU).2.1
        let q1 : T.Walk c u := Walk.cons hcpu (Walk.cons hpu_adj Walk.nil)
        let q2 : T.Walk c u := Walk.cons hcpv (Walk.cons hpv_adj (Walk.cons huv.symm Walk.nil))
        have hq1 : q1.IsPath := by rw [Walk.isPath_def]; simp [q1, T.ne_of_adj hcpu, T.ne_of_adj hpu_adj, (Finset.mem_filter.mp huL).2.1.symm]
        have hq2 : q2.IsPath := by
          rw [Walk.isPath_def]
          have hv_ne_pu : v ≠ pu := fun h => Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_left Y hpuU) (h ▸ hvL)
          have hu_ne_pv : u ≠ pv := fun h => Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_left Y hpvU) (h ▸ huL)
          simp [q2, T.ne_of_adj hcpv, (Finset.mem_filter.mp hvL).2.1.symm, (Finset.mem_filter.mp huL).2.1.symm,
            T.ne_of_adj hpv_adj, hu_ne_pv.symm, hne.symm]
        have hqq := (hT.existsUnique_path c u).unique hq1 hq2
        have hlen := congrArg Walk.length hqq; simp [q1, q2] at hlen
  -- Split U into U_B (size p, oriented c ← u → w) and U_A (size p + r, oriented c → u → w)
  let eU : ↥U ≃ Fin a := U.equivFin
  let UB : Finset V := U.filter fun u => ∃ hu : u ∈ U, (eU ⟨u, hu⟩).val < p
  let UA : Finset V := U.filter fun u => ∃ hu : u ∈ U, p ≤ (eU ⟨u, hu⟩).val
  have hU_disj : Disjoint UB UA := by
    rw [Finset.disjoint_left]; intro u h1 h2
    obtain ⟨_, hlt⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨_, hge⟩ := (Finset.mem_filter.mp h2).2
    omega
  have hU_union : UB ∪ UA = U := by
    ext u; simp only [Finset.mem_union, UB, UA, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hu; by_cases h : (eU ⟨u, hu⟩).val < p
      · exact Or.inl ⟨hu, hu, h⟩
      · exact Or.inr ⟨hu, hu, by omega⟩
  have hUB_card : UB.card = p := by
    have hbij : UB.card = (Finset.range p).card := by
      refine Finset.card_bij (fun u hu => (eU ⟨u, (Finset.mem_filter.mp hu).1⟩).val) ?_ ?_ ?_
      · intro u hu; obtain ⟨_, hlt⟩ := (Finset.mem_filter.mp hu).2; exact Finset.mem_range.mpr hlt
      · intro u₁ _ u₂ _ heq; exact congrArg Subtype.val (eU.injective (Fin.ext heq))
      · intro t ht
        have hta : t < a := by have := Finset.mem_range.mp ht; dsimp only [p] at this; omega
        refine ⟨(eU.symm ⟨t, hta⟩).1, Finset.mem_filter.mpr ⟨(eU.symm ⟨t, hta⟩).2, (eU.symm ⟨t, hta⟩).2, ?_⟩, ?_⟩
        · have heq : eU ⟨(eU.symm ⟨t, hta⟩).1, (eU.symm ⟨t, hta⟩).2⟩ = ⟨t, hta⟩ := eU.apply_symm_apply ⟨t, hta⟩
          rw [heq]; exact Finset.mem_range.mp ht
        · have heq : eU ⟨(eU.symm ⟨t, hta⟩).1, (eU.symm ⟨t, hta⟩).2⟩ = ⟨t, hta⟩ := eU.apply_symm_apply ⟨t, hta⟩
          rw [heq]
    rw [hbij, Finset.card_range]
  have hUA_card : UA.card = p + r := by
    have := congrArg Finset.card hU_union
    rw [Finset.card_union_of_disjoint hU_disj, hUB_card] at this
    dsimp only [a, p, r] at *; omega
  have hUA_sub : UA ⊆ U := Finset.filter_subset _ U
  have hUB_sub : UB ⊆ U := Finset.filter_subset _ U
  -- Orient T: UA as c → u → w, UB as c ← u → w, Y as c → y (if r = 0) or y → c (if r = 1)
  let D : Digraph V :=
    ⟨fun u v =>
      (u = c ∧ v ∈ UA) ∨ (u ∈ UB ∧ v = c) ∨
      (∃ hu : u ∈ U, v = (eUL ⟨u, hu⟩).1) ∨
      (r = 0 ∧ u = c ∧ v ∈ Y) ∨ (r ≠ 0 ∧ u ∈ Y ∧ v = c)⟩
  have hD_ori : D.IsOrientation T := by
    refine ⟨?_, ?_⟩
    · intro u v huv
      rcases huv with ⟨rfl, hv⟩ | ⟨hu, rfl⟩ | ⟨hu, rfl⟩ | ⟨_, rfl, hv⟩ | ⟨_, hu, rfl⟩
      · exact (Finset.mem_filter.mp (hUA_sub hv)).2.1
      · exact (Finset.mem_filter.mp (hUB_sub hu)).2.1.symm
      · exact hchild_adj ⟨u, hu⟩
      · exact (Finset.mem_filter.mp hv).2.1
      · exact (Finset.mem_filter.mp hu).2.1.symm
    · intro u v huv
      constructor
      · intro h1 h2
        rcases h1 with ⟨rfl, hv⟩ | ⟨hu, rfl⟩ | ⟨hu, rfl⟩ | ⟨hr0, rfl, hv⟩ | ⟨hr1, hu, rfl⟩
        · rcases h2 with ⟨h, _⟩ | ⟨hv', _⟩ | ⟨hv', h⟩ | ⟨_, h, _⟩ | ⟨_, hv', _⟩
          · exact hc_notU (h ▸ hUA_sub hv)
          · exact Finset.disjoint_left.mp hU_disj hv' hv
          · exact hc_notL (h ▸ (eUL ⟨v, hv'⟩).2)
          · exact hc_notU (h ▸ hUA_sub hv)
          · exact Finset.disjoint_left.mp hdisj_UY (hUA_sub hv) hv'
        · rcases h2 with ⟨_, hu'⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, hu'⟩ | ⟨_, _, h⟩
          · exact Finset.disjoint_left.mp hU_disj hu hu'
          · exact hc_notU (h ▸ hUB_sub hu)
          · exact Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_left Y (hUB_sub hu)) (h ▸ (eUL _).2)
          · exact Finset.disjoint_left.mp hdisj_UY (hUB_sub hu) hu'
          · exact hc_notU (h ▸ hUB_sub hu)
        · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hL, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
          · exact hc_notL (h ▸ (eUL ⟨u, hu⟩).2)
          · exact Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_left Y (hUB_sub h)) (eUL ⟨u, hu⟩).2
          · exact Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_left Y hL) (eUL ⟨u, hu⟩).2
          · exact hc_notL (h ▸ (eUL ⟨u, hu⟩).2)
          · exact Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_right U h) (eUL ⟨u, hu⟩).2
        · rcases h2 with ⟨h, _⟩ | ⟨hv', _⟩ | ⟨hv', h⟩ | ⟨_, h, _⟩ | ⟨hr1, _, _⟩
          · exact hc_notY (h ▸ hv)
          · exact Finset.disjoint_left.mp hdisj_UY (hUB_sub hv') hv
          · exact hc_notL (h ▸ (eUL ⟨v, hv'⟩).2)
          · exact hc_notY (h ▸ hv)
          · exact hr1 hr0
        · rcases h2 with ⟨_, hu'⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hr0, _, _⟩ | ⟨_, _, h⟩
          · exact Finset.disjoint_left.mp hdisj_UY (hUA_sub hu') hu
          · exact hc_notY (h ▸ hu)
          · exact Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_right U hu) (h ▸ (eUL _).2)
          · exact hr1 hr0
          · exact hc_notY (h ▸ hu)
      · intro hnot
        rcases hT_edges u v huv with ⟨rfl, hvU⟩ | ⟨rfl, huU⟩ | ⟨rfl, hvY⟩ | ⟨rfl, huY⟩ | ⟨huU, rfl⟩ | ⟨hvU, rfl⟩
        · rcases Finset.mem_union.mp (hU_union.symm ▸ hvU) with hvB | hvA
          · exact (hnot (Or.inr (Or.inl ⟨hvB, rfl⟩))).elim
          · exact Or.inl ⟨rfl, hvA⟩
        · rcases Finset.mem_union.mp (hU_union.symm ▸ huU) with huB | huA
          · exact Or.inr (Or.inl ⟨huB, rfl⟩)
          · exact (hnot (Or.inl ⟨rfl, huA⟩)).elim
        · by_cases hr0 : r = 0
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr0, rfl, hvY⟩)))
          · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr0, hvY, rfl⟩))))).elim
        · by_cases hr0 : r = 0
          · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr0, rfl, huY⟩))))).elim
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hr0, huY, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨huU, rfl⟩))
        · exact (hnot (Or.inr (Or.inr (Or.inl ⟨hvU, rfl⟩)))).elim
  refine ⟨D, hD_ori, ?_⟩
  intro W _ _ _ G _ hG
  let N : ℕ := Fintype.card W
  have hN_pos : 0 < N := Fintype.card_pos
  have hnat : 2 ^ T.edgeFinset.card * Digraph.homCount D G ≤ N ^ Fintype.card V := by
    let PA : W → Finset (W × W) := fun x => Finset.univ.filter fun q : W × W => G.Adj x q.1 ∧ G.Adj q.1 q.2
    let PB : W → Finset (W × W) := fun x => Finset.univ.filter fun q : W × W => G.Adj q.1 x ∧ G.Adj q.1 q.2
    let PY : W → Finset W := fun x => Finset.univ.filter fun w => if r = 0 then G.Adj x w else G.Adj w x
    have hcount : Digraph.homCount D G =
        ∑ x : W, (PA x).card ^ UA.card * (PB x).card ^ UB.card * (PY x).card ^ Y.card := by
      unfold Digraph.homCount
      let proj : (D →g G) → W := fun φ => φ c
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := proj) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      let Tprod := (↥UA → ↥(PA x)) × (↥UB → ↥(PB x)) × (↥Y → ↥(PY x))
      have hcard_prod : Fintype.card Tprod = (PA x).card ^ UA.card * (PB x).card ^ UB.card * (PY x).card ^ Y.card := by
        simp only [Tprod, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe]; ring
      rw [← hcard_prod]
      let toP : {φ : D →g G // proj φ = x} → Tprod := fun ⟨φ, hφ⟩ =>
        (fun u => ⟨(φ u.1, φ (eUL ⟨u.1, hUA_sub u.2⟩).1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ ▸ φ.2 (Or.inl ⟨rfl, u.2⟩),
            φ.2 (Or.inr (Or.inr (Or.inl ⟨hUA_sub u.2, rfl⟩)))⟩⟩,
         fun u => ⟨(φ u.1, φ (eUL ⟨u.1, hUB_sub u.2⟩).1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ ▸ φ.2 (Or.inr (Or.inl ⟨u.2, rfl⟩)),
            φ.2 (Or.inr (Or.inr (Or.inl ⟨hUB_sub u.2, rfl⟩)))⟩⟩,
         fun y => ⟨φ y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          split_ifs with hr0
          · exact hφ ▸ φ.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr0, rfl, y.2⟩))))
          · exact hφ ▸ φ.2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr0, y.2, rfl⟩))))⟩⟩)
      let ofP : Tprod → {φ : D →g G // proj φ = x} := fun ⟨fA, fB, fY⟩ =>
        let fn : V → W := fun v =>
          if v = c then x
          else if h : v ∈ UA then (fA ⟨v, h⟩).1.1
          else if h : v ∈ UB then (fB ⟨v, h⟩).1.1
          else if h : v ∈ Y then (fY ⟨v, h⟩).1
          else if h : v ∈ L then
            let u := eUL.symm ⟨v, h⟩
            if huA : u.1 ∈ UA then (fA ⟨u.1, huA⟩).1.2
            else if huB : u.1 ∈ UB then (fB ⟨u.1, huB⟩).1.2
            else x
          else x
        have hfn_c : fn c = x := by simp [fn]
        have hfn_A : ∀ u (hu : u ∈ UA), fn u = (fA ⟨u, hu⟩).1.1 := fun u hu => by
          have h1 : u ≠ c := fun h => hc_notU (h ▸ hUA_sub hu)
          simp [fn, h1, hu]
        have hfn_B : ∀ u (hu : u ∈ UB), fn u = (fB ⟨u, hu⟩).1.1 := fun u hu => by
          have h1 : u ≠ c := fun h => hc_notU (h ▸ hUB_sub hu)
          have h2 : u ∉ UA := Finset.disjoint_left.mp hU_disj hu
          simp [fn, h1, h2, hu]
        have hfn_Y : ∀ y (hy : y ∈ Y), fn y = (fY ⟨y, hy⟩).1 := fun y hy => by
          have h1 : y ≠ c := fun h => hc_notY (h ▸ hy)
          have h2 : y ∉ UA := fun h => Finset.disjoint_left.mp hdisj_UY (hUA_sub h) hy
          have h3 : y ∉ UB := fun h => Finset.disjoint_left.mp hdisj_UY (hUB_sub h) hy
          simp [fn, h1, h2, h3, hy]
        have hfn_LA : ∀ u (hu : u ∈ UA), fn (eUL ⟨u, hUA_sub hu⟩).1 = (fA ⟨u, hu⟩).1.2 := fun u hu => by
          let w := (eUL ⟨u, hUA_sub hu⟩).1
          change fn w = (fA ⟨u, hu⟩).1.2
          have hwL : w ∈ L := (eUL ⟨u, hUA_sub hu⟩).2
          have h1 : w ≠ c := fun h => hc_notL (h ▸ hwL)
          have h2 : w ∉ UA := fun h => Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_left Y (hUA_sub h)) hwL
          have h3 : w ∉ UB := fun h => Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_left Y (hUB_sub h)) hwL
          have h4 : w ∉ Y := fun h => Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_right U h) hwL
          have hsym : eUL.symm ⟨w, hwL⟩ = ⟨u, hUA_sub hu⟩ := eUL.symm_apply_apply ⟨u, hUA_sub hu⟩
          simp only [fn, h1, h2, h3, h4, hwL, ↓reduceIte, ↓reduceDIte, hsym, hu]
        have hfn_LB : ∀ u (hu : u ∈ UB), fn (eUL ⟨u, hUB_sub hu⟩).1 = (fB ⟨u, hu⟩).1.2 := fun u hu => by
          let w := (eUL ⟨u, hUB_sub hu⟩).1
          change fn w = (fB ⟨u, hu⟩).1.2
          have hwL : w ∈ L := (eUL ⟨u, hUB_sub hu⟩).2
          have h1 : w ≠ c := fun h => hc_notL (h ▸ hwL)
          have h2 : w ∉ UA := fun h => Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_left Y (hUA_sub h)) hwL
          have h3 : w ∉ UB := fun h => Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_left Y (hUB_sub h)) hwL
          have h4 : w ∉ Y := fun h => Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_right U h) hwL
          have h5 : u ∉ UA := Finset.disjoint_left.mp hU_disj hu
          have hsym : eUL.symm ⟨w, hwL⟩ = ⟨u, hUB_sub hu⟩ := eUL.symm_apply_apply ⟨u, hUB_sub hu⟩
          simp only [fn, h1, h2, h3, h4, hwL, ↓reduceIte, ↓reduceDIte, hsym, h5, hu]
        ⟨⟨fn, by
          intro u v huv
          rcases huv with ⟨rfl, hvA⟩ | ⟨huB, rfl⟩ | ⟨huU, rfl⟩ | ⟨hr0, rfl, hvY⟩ | ⟨hr1, huY, rfl⟩
          · rw [hfn_c, hfn_A v hvA]; exact (Finset.mem_filter.mp (fA ⟨v, hvA⟩).2).2.1
          · rw [hfn_B u huB, hfn_c]; exact (Finset.mem_filter.mp (fB ⟨u, huB⟩).2).2.1
          · rcases Finset.mem_union.mp (hU_union.symm ▸ huU) with huB | huA
            · rw [hfn_B u huB, hfn_LB u huB]; exact (Finset.mem_filter.mp (fB ⟨u, huB⟩).2).2.2
            · rw [hfn_A u huA, hfn_LA u huA]; exact (Finset.mem_filter.mp (fA ⟨u, huA⟩).2).2.2
          · rw [hfn_c, hfn_Y v hvY]; have h := (Finset.mem_filter.mp (fY ⟨v, hvY⟩).2).2; simpa [hr0] using h
          · rw [hfn_Y u huY, hfn_c]; have h := (Finset.mem_filter.mp (fY ⟨u, huY⟩).2).2; simpa [hr1] using h⟩,
         hfn_c⟩
      have hcard_eq : Fintype.card {φ : D →g G // proj φ = x} = Fintype.card Tprod := by
        refine Fintype.card_congr ⟨toP, ofP, ?_, ?_⟩
        · rintro ⟨⟨fn, hfn⟩, hφ⟩
          apply Subtype.ext
          change (ofP (toP ⟨⟨fn, hfn⟩, hφ⟩)).1 = ⟨fn, hfn⟩
          have hfun : (ofP (toP ⟨⟨fn, hfn⟩, hφ⟩)).1.toFun = fn := by
            funext v
            have hφ' : fn c = x := hφ
            rcases hV_cov v with rfl | hvU | hvY | hvL
            · simp [ofP, toP, hφ']
            · rcases Finset.mem_union.mp (hU_union.symm ▸ hvU) with hvB | hvA
              · have h1 : v ≠ c := fun h => hc_notU (h ▸ hvU)
                have h2 : v ∉ UA := Finset.disjoint_left.mp hU_disj hvB
                simp [ofP, toP, h1, h2, hvB]
              · have h1 : v ≠ c := fun h => hc_notU (h ▸ hvU)
                simp [ofP, toP, h1, hvA]
            · have h1 : v ≠ c := fun h => hc_notY (h ▸ hvY)
              have h2 : v ∉ UA := fun h => Finset.disjoint_left.mp hdisj_UY (hUA_sub h) hvY
              have h3 : v ∉ UB := fun h => Finset.disjoint_left.mp hdisj_UY (hUB_sub h) hvY
              simp [ofP, toP, h1, h2, h3, hvY]
            · have h1 : v ≠ c := fun h => hc_notL (h ▸ hvL)
              have h2 : v ∉ UA := fun h => Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_left Y (hUA_sub h)) hvL
              have h3 : v ∉ UB := fun h => Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_left Y (hUB_sub h)) hvL
              have h4 : v ∉ Y := fun h => Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_right U h) hvL
              let u := eUL.symm ⟨v, hvL⟩
              have hu_un : u.1 ∈ UB ∪ UA := by rw [hU_union]; exact u.2
              have heq_v : (eUL u).1 = v := congrArg Subtype.val (eUL.apply_symm_apply ⟨v, hvL⟩)
              rcases Finset.mem_union.mp hu_un with huB | huA
              · have huNA : u.1 ∉ UA := Finset.disjoint_left.mp hU_disj huB
                change (if v = c then x else if h : v ∈ UA then _ else if h : v ∈ UB then _
                  else if h : v ∈ Y then _ else if h : v ∈ L then
                    let u' := eUL.symm ⟨v, h⟩
                    if huA' : u'.1 ∈ UA then fn (eUL ⟨u'.1, hUA_sub huA'⟩).1
                    else if huB' : u'.1 ∈ UB then fn (eUL ⟨u'.1, hUB_sub huB'⟩).1 else x
                  else x) = fn v
                simp only [h1, h2, h3, h4, hvL, ↓reduceIte, ↓reduceDIte]
                change (if huA' : u.1 ∈ UA then fn (eUL ⟨u.1, hUA_sub huA'⟩).1
                  else if huB' : u.1 ∈ UB then fn (eUL ⟨u.1, hUB_sub huB'⟩).1 else x) = fn v
                simp only [huNA, huB, ↓reduceDIte]
                exact congrArg fn heq_v
              · change (if v = c then x else if h : v ∈ UA then _ else if h : v ∈ UB then _
                  else if h : v ∈ Y then _ else if h : v ∈ L then
                    let u' := eUL.symm ⟨v, h⟩
                    if huA' : u'.1 ∈ UA then fn (eUL ⟨u'.1, hUA_sub huA'⟩).1
                    else if huB' : u'.1 ∈ UB then fn (eUL ⟨u'.1, hUB_sub huB'⟩).1 else x
                  else x) = fn v
                simp only [h1, h2, h3, h4, hvL, ↓reduceIte, ↓reduceDIte]
                change (if huA' : u.1 ∈ UA then fn (eUL ⟨u.1, hUA_sub huA'⟩).1
                  else if huB' : u.1 ∈ UB then fn (eUL ⟨u.1, hUB_sub huB'⟩).1 else x) = fn v
                simp only [huA, ↓reduceDIte]
                exact congrArg fn heq_v
          cases hof : (ofP (toP ⟨⟨fn, hfn⟩, hφ⟩)).1 with
          | mk fn' hfn' => rw [hof] at hfun; subst hfun; rfl
        · rintro ⟨fA, fB, fY⟩
          refine Prod.ext (funext fun u => Subtype.ext (Prod.ext ?_ ?_))
            (Prod.ext (funext fun u => Subtype.ext (Prod.ext ?_ ?_))
              (funext fun y => Subtype.ext ?_))
          · have h1 : u.1 ≠ c := fun h => hc_notU (h ▸ hUA_sub u.2)
            simp [toP, ofP, h1, u.2]
          · let w := (eUL ⟨u.1, hUA_sub u.2⟩).1
            have hwL : w ∈ L := (eUL ⟨u.1, hUA_sub u.2⟩).2
            have h1 : w ≠ c := fun h => hc_notL (h ▸ hwL)
            have h2 : w ∉ UA := fun h => Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_left Y (hUA_sub h)) hwL
            have h3 : w ∉ UB := fun h => Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_left Y (hUB_sub h)) hwL
            have h4 : w ∉ Y := fun h => Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_right U h) hwL
            have hsym : eUL.symm ⟨w, hwL⟩ = ⟨u.1, hUA_sub u.2⟩ := eUL.symm_apply_apply _
            change (ofP (fA, fB, fY)).1.toFun w = (fA u).1.2
            dsimp only [ofP]
            rw [if_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_pos hwL]
            rw [hsym, dif_pos u.2]
          · have h1 : u.1 ≠ c := fun h => hc_notU (h ▸ hUB_sub u.2)
            have h2 : u.1 ∉ UA := Finset.disjoint_left.mp hU_disj u.2
            simp [toP, ofP, h1, h2, u.2]
          · let w := (eUL ⟨u.1, hUB_sub u.2⟩).1
            have hwL : w ∈ L := (eUL ⟨u.1, hUB_sub u.2⟩).2
            have h1 : w ≠ c := fun h => hc_notL (h ▸ hwL)
            have h2 : w ∉ UA := fun h => Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_left Y (hUA_sub h)) hwL
            have h3 : w ∉ UB := fun h => Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_left Y (hUB_sub h)) hwL
            have h4 : w ∉ Y := fun h => Finset.disjoint_left.mp hdisj_UYL (Finset.mem_union_right U h) hwL
            have h5 : u.1 ∉ UA := Finset.disjoint_left.mp hU_disj u.2
            have hsym : eUL.symm ⟨w, hwL⟩ = ⟨u.1, hUB_sub u.2⟩ := eUL.symm_apply_apply _
            change (ofP (fA, fB, fY)).1.toFun w = (fB u).1.2
            dsimp only [ofP]
            rw [if_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_pos hwL]
            rw [hsym, dif_neg h5, dif_pos u.2]
          · have h1 : y.1 ≠ c := fun h => hc_notY (h ▸ y.2)
            have h2 : y.1 ∉ UA := fun h => Finset.disjoint_left.mp hdisj_UY (hUA_sub h) y.2
            have h3 : y.1 ∉ UB := fun h => Finset.disjoint_left.mp hdisj_UY (hUB_sub h) y.2
            simp [toP, ofP, h1, h2, h3, y.2]
      have hcf : (Finset.univ.filter fun φ : D →g G => proj φ = x).card =
          Fintype.card {φ : D →g G // proj φ = x} := (Fintype.card_subtype _).symm
      rw [hcf, hcard_eq]
    rw [hcount, hcard_E, hcard_V, hUA_card, hUB_card]
    have ha_eq : a = 2 * p + r := (Nat.div_add_mod a 2).symm
    have hpow_pair : ∀ x : W, 2 ^ (4 * p) * ((PA x).card ^ p * (PB x).card ^ p) ≤ N ^ (4 * p) := fun x => by
      calc 2 ^ (4 * p) * ((PA x).card ^ p * (PB x).card ^ p)
          = (16 * ((PA x).card * (PB x).card)) ^ p := by
            rw [mul_pow, mul_pow, show (16 : ℕ) ^ p = 2 ^ (4 * p) by rw [pow_mul]; norm_num]
        _ ≤ (N ^ 4) ^ p := Nat.pow_le_pow_left (leg2_pair_bound G hG x) p
        _ = N ^ (4 * p) := by rw [← pow_mul]
    have hres := residual_sum_bound G hG r b (by dsimp only [r]; omega) hY_le1
    have hterm_eq : ∀ x : W, (PA x).card ^ r * (PY x).card ^ b =
        (if r = 0 then (if b = 0 then 1 else (Finset.univ.filter fun w => G.Adj x w).card)
         else if b = 0 then (Finset.univ.filter fun q : W × W => G.Adj x q.1 ∧ G.Adj q.1 q.2).card
         else (Finset.univ.filter fun w => G.Adj w x).card *
              (Finset.univ.filter fun q : W × W => G.Adj x q.1 ∧ G.Adj q.1 q.2).card) := by
      intro x
      have hr_c : r = 0 ∨ r = 1 := by dsimp only [r]; omega
      have hb_c : b = 0 ∨ b = 1 := by omega
      rcases hr_c with hr0 | hr1 <;> rcases hb_c with hb0 | hb1
      · simp [hr0, hb0]
      · simp [hr0, hb1, PY]
      · simp [hr1, hb0, PA]
      · simp [hr1, hb1, PA, PY, mul_comm]
    have hexp_E : 2 * a + b = 4 * p + (2 * r + b) := by omega
    have hexp_V : 1 + 2 * a + b = 4 * p + (1 + 2 * r + b) := by omega
    rw [hexp_E, hexp_V, pow_add 2 (4 * p), pow_add N (4 * p)]
    calc 2 ^ (4 * p) * 2 ^ (2 * r + b) * ∑ x : W, (PA x).card ^ (p + r) * (PB x).card ^ p * (PY x).card ^ b
        = 2 ^ (2 * r + b) * ∑ x : W, (2 ^ (4 * p) * ((PA x).card ^ p * (PB x).card ^ p)) *
            ((PA x).card ^ r * (PY x).card ^ b) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [pow_add]; ring
      _ ≤ 2 ^ (2 * r + b) * ∑ x : W, N ^ (4 * p) * ((PA x).card ^ r * (PY x).card ^ b) := by
          refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun x _ => Nat.mul_le_mul_right _ (hpow_pair x))
      _ = N ^ (4 * p) * (2 ^ (2 * r + b) * ∑ x : W, (PA x).card ^ r * (PY x).card ^ b) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ N ^ (4 * p) * N ^ (1 + 2 * r + b) := by
          refine Nat.mul_le_mul_left _ ?_
          simp_rw [hterm_eq]
          exact hres
  unfold Digraph.homDensity
  have hNr : (0 : ℝ) < (N : ℝ) ^ Fintype.card V := pow_pos (by exact_mod_cast hN_pos) _
  rw [div_le_iff₀ hNr, one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)]
  have hcast : ((2 ^ T.edgeFinset.card * Digraph.homCount D G : ℕ) : ℝ) ≤ ((N ^ Fintype.card V : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  rw [mul_comm]
  exact hcast

private lemma cherry_free_non_substar_seven_verts {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hnoch : ∀ a b c : V, a ≠ b → (∀ x, T.Adj a x ↔ x = c) → ¬ (∀ x, T.Adj b x ↔ x = c))
    (hdeg3 : ∃ z : V, 3 ≤ T.degree z)
    (hnsub : ¬ ∃ c : V, (∀ v : V, T.dist c v ≤ 2) ∧
      (∀ u : V, T.Adj c u → ∀ w₁ w₂ : V, w₁ ≠ c → w₂ ≠ c → T.Adj u w₁ → T.Adj u w₂ → w₁ = w₂)) :
    7 ≤ Fintype.card V := by
  obtain ⟨z, hz⟩ := hdeg3
  let Nz : Finset V := T.neighborFinset z
  have hmemNz : ∀ u : V, u ∈ Nz ↔ T.Adj z u := fun u => SimpleGraph.mem_neighborFinset T z u
  have hNz3 : 3 ≤ Nz.card := by simpa [Nz, SimpleGraph.card_neighborFinset_eq_degree] using hz
  let U : Finset V := Nz.filter fun u => ∃ w : V, w ≠ z ∧ T.Adj u w
  let Y : Finset V := Nz.filter fun u => ¬ ∃ w : V, w ≠ z ∧ T.Adj u w
  have hY_le1 : Y.card ≤ 1 := by
    by_contra hgt
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Y.card)
    have hleaf : ∀ y ∈ Y, ∀ x : V, T.Adj y x ↔ x = z := by
      intro y hy x
      have hzy : T.Adj z y := (hmemNz y).mp (Finset.mem_filter.mp hy).1
      have hno : ¬ ∃ w : V, w ≠ z ∧ T.Adj y w := (Finset.mem_filter.mp hy).2
      constructor
      · intro hyx; by_contra hxz; exact hno ⟨x, hxz, hyx⟩
      · rintro rfl; exact hzy.symm
    exact hnoch y₁ y₂ z hne (hleaf y₁ hy₁) (hleaf y₂ hy₂)
  have hUY_disj : Disjoint U Y := by
    rw [Finset.disjoint_left]; intro u h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hUY_union : U ∪ Y = Nz := by
    ext u; simp only [Finset.mem_union, U, Y, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hx : ∃ w : V, w ≠ z ∧ T.Adj u w
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨h, hx⟩
  have hU_ge2 : 2 ≤ U.card := by
    have := congrArg Finset.card hUY_union
    rw [Finset.card_union_of_disjoint hUY_disj] at this; omega
  have hchild_ex : ∀ u : ↥U, ∃ w : V, w ≠ z ∧ T.Adj u.1 w := fun u => (Finset.mem_filter.mp u.2).2
  choose ch hch_ne hch_adj using hchild_ex
  have hch_inj : Function.Injective ch := by
    intro u₁ u₂ heq
    by_contra hne
    have hzu1 : T.Adj z u₁.1 := (hmemNz u₁.1).mp (Finset.mem_filter.mp u₁.2).1
    have hzu2 : T.Adj z u₂.1 := (hmemNz u₂.1).mp (Finset.mem_filter.mp u₂.2).1
    let q1 : T.Walk z (ch u₁) := Walk.cons hzu1 (Walk.cons (hch_adj u₁) Walk.nil)
    let q2 : T.Walk z (ch u₁) := Walk.cons hzu2 (Walk.cons (heq ▸ hch_adj u₂) Walk.nil)
    have hq1 : q1.IsPath := by rw [Walk.isPath_def]; simp [q1, T.ne_of_adj hzu1, T.ne_of_adj (hch_adj u₁), (hch_ne u₁).symm]
    have hq2 : q2.IsPath := by rw [Walk.isPath_def]; simp [q2, T.ne_of_adj hzu2, T.ne_of_adj (heq ▸ hch_adj u₂), (hch_ne u₁).symm]
    have h1 := congrArg (fun q : T.Walk z (ch u₁) => q.getVert 1) ((hT.existsUnique_path z (ch u₁)).unique hq1 hq2)
    exact hne (Subtype.ext h1)
  let Cset : Finset V := Finset.univ.image ch
  have hC_card : Cset.card = U.card := by
    rw [Finset.card_image_of_injective _ hch_inj, Finset.card_univ, Fintype.card_coe]
  have hz_notNz : z ∉ Nz := fun h => T.loopless.irrefl z ((hmemNz z).mp h)
  have hz_notC : z ∉ Cset := by
    intro hm; obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hm; exact hch_ne u hu
  have hNzC_disj : Disjoint Nz Cset := by
    rw [Finset.disjoint_left]; intro v hvN hvC
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hvC
    have hzv : T.Adj z (ch u) := (hmemNz (ch u)).mp hvN
    have hzu : T.Adj z u.1 := (hmemNz u.1).mp (Finset.mem_filter.mp u.2).1
    let cyc : T.Walk z z := Walk.cons hzu (Walk.cons (hch_adj u) (Walk.cons hzv.symm Walk.nil))
    have hcyc : cyc.IsCycle := Walk.IsCycle.mk
      (Walk.IsCircuit.mk ⟨by simp [cyc, T.ne_of_adj hzu, T.ne_of_adj (hch_adj u), (hch_ne u).symm, (T.ne_of_adj hzu).symm]⟩ (by simp [cyc]))
      (by simp [cyc, T.ne_of_adj (hch_adj u), (T.ne_of_adj hzu).symm, hch_ne u])
    exact hT.isAcyclic cyc hcyc
  let S6 : Finset V := insert z (Nz ∪ Cset)
  have hS6_card : S6.card = 1 + Nz.card + U.card := by
    dsimp only [S6]
    rw [Finset.card_insert_of_notMem (by simp [hz_notNz, hz_notC]),
      Finset.card_union_of_disjoint hNzC_disj, hC_card]; omega
  have hS6_le : S6.card ≤ Fintype.card V := Finset.card_le_univ S6
  by_contra hlt7
  have hcard6 : Fintype.card V = 6 := by omega
  have hS6_univ : S6 = Finset.univ := Finset.eq_univ_of_card S6 (by omega)
  have hNz_eq3 : Nz.card = 3 := by omega
  have hU_eq2 : U.card = 2 := by omega
  apply hnsub
  refine ⟨z, ?_, ?_⟩
  · intro v
    have hv : v ∈ S6 := hS6_univ ▸ Finset.mem_univ v
    simp only [S6, Cset, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with rfl | hvN | ⟨u, rfl⟩
    · simp
    · exact le_trans (SimpleGraph.dist_le (Walk.cons ((hmemNz v).mp hvN) Walk.nil)) (by simp)
    · have hzu : T.Adj z u.1 := (hmemNz u.1).mp (Finset.mem_filter.mp u.2).1
      exact SimpleGraph.dist_le (Walk.cons hzu (Walk.cons (hch_adj u) Walk.nil))
  · intro u hzu w₁ w₂ hw1 hw2 huw1 huw2
    have hnb_C : ∀ w : V, w ≠ z → T.Adj u w → w ∈ Cset := by
      intro w hwz huw
      have hwS : w ∈ S6 := hS6_univ ▸ Finset.mem_univ w
      simp only [S6, Finset.mem_insert, Finset.mem_union] at hwS
      rcases hwS with rfl | hwN | hwC
      · exact (hwz rfl).elim
      · have hzw : T.Adj z w := (hmemNz w).mp hwN
        let cyc : T.Walk z z := Walk.cons hzu (Walk.cons huw (Walk.cons hzw.symm Walk.nil))
        have hcyc : cyc.IsCycle := Walk.IsCycle.mk
          (Walk.IsCircuit.mk ⟨by simp [cyc, T.ne_of_adj hzu, T.ne_of_adj huw, hwz.symm, (T.ne_of_adj hzu).symm]⟩ (by simp [cyc]))
          (by simp [cyc, T.ne_of_adj huw, (T.ne_of_adj hzu).symm, hwz])
        exact (hT.isAcyclic cyc hcyc).elim
      · exact hwC
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp (hnb_C w₁ hw1 huw1)
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp (hnb_C w₂ hw2 huw2)
    have hu_eq : ∀ u' : ↥U, T.Adj u (ch u') → u'.1 = u := by
      intro u' hadj
      have hzu' : T.Adj z u'.1 := (hmemNz u'.1).mp (Finset.mem_filter.mp u'.2).1
      let q1 : T.Walk z (ch u') := Walk.cons hzu' (Walk.cons (hch_adj u') Walk.nil)
      let q2 : T.Walk z (ch u') := Walk.cons hzu (Walk.cons hadj Walk.nil)
      have hq1 : q1.IsPath := by rw [Walk.isPath_def]; simp [q1, T.ne_of_adj hzu', T.ne_of_adj (hch_adj u'), (hch_ne u').symm]
      have hq2 : q2.IsPath := by rw [Walk.isPath_def]; simp [q2, T.ne_of_adj hzu, T.ne_of_adj hadj, (hch_ne u').symm]
      exact congrArg (fun q : T.Walk z (ch u') => q.getVert 1) ((hT.existsUnique_path z (ch u')).unique hq1 hq2)
    have h12 : u₁ = u₂ := Subtype.ext ((hu_eq u₁ huw1).trans (hu_eq u₂ huw2).symm)
    rw [h12]

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
    7 ≤ Fintype.card V →
    (∀ a b c : V, a ≠ b → (∀ x, T.Adj a x ↔ x = c) → ¬ (∀ x, T.Adj b x ↔ x = c)) →
    (∃ z : V, 3 ≤ T.degree z) →
    (¬ ∃ c : V, (∀ v : V, T.dist c v ≤ 2) ∧
      (∀ u : V, T.Adj c u → ∀ w₁ w₂ : V, w₁ ≠ c → w₂ ≠ c → T.Adj u w₁ → T.Adj u w₂ → w₁ = w₂)) →
    (∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
        [DecidableRel G.Adj], G.IsTournament → D.homDensity G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
    7 ≤ Fintype.card V →
    (∀ a b c : V, a ≠ b → (∀ x, T.Adj a x ↔ x = c) → ¬ (∀ x, T.Adj b x ↔ x = c)) →
    (∃ z : V, 3 ≤ T.degree z) →
    (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
        [DecidableRel G.Adj], G.IsTournament → D.homDensity G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

theorem main : H1 → H2 →
    OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2.H2 := by
  intro h1 h2 V _ _ T _ hT hnoch hdeg3
  by_cases hsub : ∃ c : V, (∀ v : V, T.dist c v ≤ 2) ∧
      (∀ u : V, T.Adj c u → ∀ w₁ w₂ : V, w₁ ≠ c → w₂ ≠ c → T.Adj u w₁ → T.Adj u w₂ → w₁ = w₂)
  · obtain ⟨c, hrad, hdeg2⟩ := hsub
    exact subdivided_star_anti_sidorenko T hT hnoch c hrad hdeg2
  · have h7 : 7 ≤ Fintype.card V := cherry_free_non_substar_seven_verts T hT hnoch hdeg3 hsub
    by_cases hrad : ∃ c : V, ∀ v : V, T.dist c v ≤ 2
    · exact h1 T hT h7 hnoch hdeg3 hsub hrad
    · exact h2 T hT h7 hnoch hdeg3 hrad

end OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1
