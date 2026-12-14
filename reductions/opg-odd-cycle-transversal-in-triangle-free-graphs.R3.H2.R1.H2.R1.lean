import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3_H2_R1

/-!
# Structural reduction of `opg-odd-cycle-transversal-in-triangle-free-graphs.R3.H2.R1.H2`

We strengthen the intermediate-density window `(2 / 25) n² < |E(G)| < (1 / 5) n²` via four
unconditional structural cut theorems for triangle-free graphs:

1. **Mantel's theorem on induced subgraphs**: for every vertex subset `B`,
   `2 * |{(x, y) ∈ B × B | G.Adj x y}| ≤ |B|²`, proved via double counting and Cauchy–Schwarz.
2. **Independent-set Mantel cut**: if `G` admits an independent set `A` with `3 * n ≤ 5 * |A|`
   (in particular, if any vertex has degree `≥ (3 / 5) n`), deleting `E(G[V \ A])` yields an
   odd-cycle transversal of size `≤ |V \ A|² / 4 ≤ n² / 25`. This tightens the upper bound on
   both independence number and maximum degree from `< (8 / 11) n` to `< (3 / 5) n`.
3. **Second-moment neighborhood-degree cut**: averaging `∑_{v ∈ N(u)} deg(v)` over all `u ∈ V`
   yields a vertex `u` whose independent neighborhood `N(u)` is incident to at least
   `(1 / n) ∑_v deg(v)²` edges, discharging every graph with
   `25 * n * (2|E|) ≤ 50 * ∑_v deg(v)² + 2 * n³` and forcing bounded degree variance on the core.
4. **Three-colorable merge cut**: every `3`-colorable graph has an odd-cycle transversal of size
   at most `|E| / 3`, eliminating the entire `3`-colorable sub-window `(2 / 25) n² < |E| ≤ (3 / 25) n²`.

The remaining core splits cleanly by chromatic number into:
* `H1`: `3`-colorable triangle-free non-bipartite graphs in the narrowed window
  `(3 / 25) n² < |E| < (1 / 5) n²` with `α(G) < (3 / 5) n`, `Δ(G) < (3 / 5) n`, and the
  second-moment degree-variance bound.
* `H2`: triangle-free graphs with `¬ G.Colorable 3` (`χ(G) ≥ 4`) in `(2 / 25) n² < |E| < (1 / 5) n²`
  with `α(G) < (3 / 5) n`, `Δ(G) < (3 / 5) n`, and the second-moment degree-variance bound.
-/

namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3_H2_R1_H2_R1

open OMA.S_opg_odd_cycle_transversal_in_triangle_free_graphs
open OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3
open OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3_H2_R1
open SimpleGraph Finset

/-- Parity of walk lengths in the graph obtained by deleting all monochromatic edges of `f`. -/
private lemma walk_parity_delete_mono {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → Bool)
    (S : Finset (Sym2 V))
    (hS : ∀ x y : V, G.Adj x y → f x = f y → s(x, y) ∈ S) :
    ∀ {u v : V} (w : (G.deleteEdges (S : Set (Sym2 V))).Walk u v),
      (f u = f v ↔ Even w.length) := by
  intro u v w
  induction w with
  | nil => simp
  | @cons a b c hab w' ih =>
    have hne : f a ≠ f b := by
      intro heq
      exact hab.2 ⟨hS a b hab.1 heq, G.ne_of_adj hab.1⟩
    have hflip : f a = f c ↔ f b ≠ f c := by
      cases ha : f a <;> cases hb : f b <;> cases hc : f c <;> simp_all
    rw [hflip, Walk.length_cons, Nat.even_add_one, ← ih]

/-- For any `f : V → Bool`, deleting the monochromatic edges of `f` produces an odd-cycle
transversal `S` satisfying `2 * S.card = |{(x, y) | G.Adj x y ∧ f x = f y}|`. -/
private lemma exists_cut_of_bool {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → Bool) :
    ∃ S : Finset (Sym2 V),
      2 * S.card = (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ f p.1 = f p.2)).card ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length := by
  classical
  let Ord : Finset (V × V) :=
    Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ f p.1 = f p.2)
  let φ : V × V → Sym2 V := fun p => s(p.1, p.2)
  let S : Finset (Sym2 V) := Ord.image φ
  have hS_mem : ∀ x y : V, G.Adj x y → f x = f y → s(x, y) ∈ S := by
    intro x y hxy hf
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hf⟩, rfl⟩
  have hfiber : ∀ e ∈ S, (Ord.filter (fun p => φ p = e)).card = 2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨x, y⟩, hxy, rfl⟩
    have hadj : G.Adj x y := (Finset.mem_filter.mp hxy).2.1
    have hfeq : f x = f y := (Finset.mem_filter.mp hxy).2.2
    have hne : (x, y) ≠ (y, x) := by
      intro h
      exact G.ne_of_adj hadj (congrArg Prod.fst h)
    have heq_set : Ord.filter (fun p => φ p = s(x, y)) = {(x, y), (y, x)} := by
      ext ⟨a, b⟩
      simp only [Ord, φ, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨-, h⟩
        exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨hadj, hfeq⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hadj.symm, hfeq.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [heq_set, Finset.card_pair hne]
  have hcard : Ord.card = 2 * S.card := by
    have hsum := Finset.card_eq_sum_card_image φ Ord
    rw [hsum]
    calc ∑ e ∈ S, (Ord.filter (fun p => φ p = e)).card
        = ∑ _e ∈ S, 2 := Finset.sum_congr rfl hfiber
      _ = 2 * S.card := by simp [mul_comm]
  refine ⟨S, hcard.symm, ?_⟩
  intro v c _
  exact (walk_parity_delete_mono G f S hS_mem c).mp rfl

/-- **Mantel's theorem** on any vertex subset `B` of a triangle-free graph:
`2 * |{(x, y) ∈ B × B | G.Adj x y}| ≤ |B|²`. -/
lemma mantel_on_finset {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (B : Finset V) :
    2 * ((B ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card ≤ B.card ^ 2 := by
  let E : Finset (V × V) := (B ×ˢ B).filter (fun p => G.Adj p.1 p.2)
  let dB : V → ℕ := fun x => (B.filter (fun y => G.Adj x y)).card
  have hE_sum : E.card = ∑ x ∈ B, dB x := by
    simp only [E, dB, Finset.card_filter, Finset.sum_product]
  have hdeg_sum_le : ∀ p ∈ E, dB p.1 + dB p.2 ≤ B.card := by
    intro ⟨x, y⟩ hxy
    rcases Finset.mem_filter.mp hxy with ⟨-, hadj⟩
    have hdisj : Disjoint (B.filter (fun z => G.Adj x z)) (B.filter (fun z => G.Adj y z)) := by
      rw [Finset.disjoint_left]
      intro z hzx hzy
      have hxz : G.Adj x z := (Finset.mem_filter.mp hzx).2
      have hyz : G.Adj y z := (Finset.mem_filter.mp hzy).2
      have hcliq : G.IsNClique 3 ({x, y, z} : Finset V) := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact absurd rfl hab
          · exact hadj
          · exact hxz
          · exact hadj.symm
          · exact absurd rfl hab
          · exact hyz
          · exact hxz.symm
          · exact hyz.symm
          · exact absurd rfl hab
        · rw [Finset.card_insert_of_notMem, Finset.card_pair (G.ne_of_adj hyz)]
          simp [G.ne_of_adj hadj, G.ne_of_adj hxz]
      exact hcf {x, y, z} hcliq
    calc dB x + dB y
        = ((B.filter (fun z => G.Adj x z)) ∪ (B.filter (fun z => G.Adj y z))).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ B.card := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
  have hsum_le : ∑ p ∈ E, (dB p.1 + dB p.2) ≤ E.card * B.card := by
    simpa [smul_eq_mul] using Finset.sum_le_card_nsmul E (fun p => dB p.1 + dB p.2) B.card hdeg_sum_le
  have hsum_fst : ∑ p ∈ E, dB p.1 = ∑ x ∈ B, dB x * dB x := by
    have h1 : ∑ p ∈ E, dB p.1 =
        ∑ x ∈ B, ∑ y ∈ B, if G.Adj x y then dB x else 0 := by
      rw [← Finset.sum_product']
      simp only [E, Finset.sum_filter]
    rw [h1]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_filter]
    simp [dB]
  have hsum_snd : ∑ p ∈ E, dB p.2 = ∑ y ∈ B, dB y * dB y := by
    have h1 : ∑ p ∈ E, dB p.2 =
        ∑ x ∈ B, ∑ y ∈ B, if G.Adj x y then dB y else 0 := by
      rw [← Finset.sum_product']
      simp only [E, Finset.sum_filter]
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    have hsym : ∀ x : V, (if G.Adj x y then dB y else 0) = if G.Adj y x then dB y else 0 := by
      intro x
      by_cases h : G.Adj x y
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    simp_rw [hsym]
    rw [← Finset.sum_filter]
    simp [dB]
  have h2sq : 2 * ∑ x ∈ B, dB x ^ 2 ≤ E.card * B.card := by
    have hsplit : ∑ p ∈ E, (dB p.1 + dB p.2) = 2 * ∑ x ∈ B, dB x ^ 2 := by
      rw [Finset.sum_add_distrib, hsum_fst, hsum_snd]
      have hsq : ∑ x ∈ B, dB x * dB x = ∑ x ∈ B, dB x ^ 2 :=
        Finset.sum_congr rfl (fun x _ => (sq (dB x)).symm)
      rw [hsq]
      ring
    omega
  have hcs : (∑ x ∈ B, (dB x : ℤ)) ^ 2 ≤ (B.card : ℤ) * ∑ x ∈ B, (dB x : ℤ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcs_nat : E.card ^ 2 ≤ B.card * ∑ x ∈ B, dB x ^ 2 := by
    have h1 : (E.card : ℤ) ^ 2 ≤ (B.card : ℤ) * ∑ x ∈ B, (dB x : ℤ) ^ 2 := by
      rw [hE_sum]
      simpa using hcs
    exact_mod_cast h1
  by_cases hE0 : E.card = 0
  · rw [hE0]; simp
  · have hmul : 2 * E.card ^ 2 ≤ E.card * B.card ^ 2 := by
      calc 2 * E.card ^ 2
          ≤ 2 * (B.card * ∑ x ∈ B, dB x ^ 2) := Nat.mul_le_mul_left 2 hcs_nat
        _ = B.card * (2 * ∑ x ∈ B, dB x ^ 2) := by ring
        _ ≤ B.card * (E.card * B.card) := Nat.mul_le_mul_left B.card h2sq
        _ = E.card * B.card ^ 2 := by ring
    nlinarith

/-- **Independent-set Mantel cut**: if a triangle-free graph has an independent set `A` with
`3 * |V| ≤ 5 * |A|`, then it admits an odd-cycle transversal of size at most `|V|² / 25`. -/
lemma oct_of_large_indep {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcf : G.CliqueFree 3) (A : Finset V)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hA_size : 3 * Fintype.card V ≤ 5 * A.card) :
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length := by
  classical
  let f : V → Bool := fun v => decide (v ∈ A)
  obtain ⟨S, hScard, hSeven⟩ := exists_cut_of_bool G f
  let B : Finset V := Finset.univ \ A
  have hsub : Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ f p.1 = f p.2) ⊆
      (B ×ˢ B).filter (fun p => G.Adj p.1 p.2) := by
    intro ⟨x, y⟩ hxy
    rcases Finset.mem_filter.mp hxy with ⟨-, hadj, hf⟩
    have hxB : x ∈ B := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
      intro hxA
      have hyA : y ∈ A := by
        simp only [f, decide_eq_decide] at hf
        exact hf.mp hxA
      exact hA_ind x hxA y hyA hadj
    have hyB : y ∈ B := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, ?_⟩
      intro hyA
      have hxA : x ∈ A := by
        simp only [f, decide_eq_decide] at hf
        exact hf.mpr hyA
      exact hA_ind x hxA y hyA hadj
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hyB⟩, hadj⟩
  have hle1 : 2 * S.card ≤ ((B ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card := by
    rw [hScard]
    exact Finset.card_le_card hsub
  have hmantel := mantel_on_finset G hcf B
  have hBcard : A.card + B.card = Fintype.card V := by
    have hdisj : Disjoint A B := Finset.disjoint_sdiff
    have hunion : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have h5B : 5 * B.card ≤ 2 * Fintype.card V := by omega
  have h25S : 25 * S.card ≤ (Fintype.card V) ^ 2 := by nlinarith
  have h25R : (25 : ℝ) * (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast h25S
  exact ⟨S, by linarith, hSeven⟩

/-- **Second-moment neighborhood-degree cut**: if `25 * n * (2|E|) ≤ 50 * ∑ deg(v)² + 2 * n³`
for a nonempty triangle-free graph `G`, then deleting `E(G[V \ N(u)])` for a vertex `u`
maximizing `∑_{v ∈ N(u)} deg(v)` yields an odd-cycle transversal of size at most `n² / 25`. -/
lemma oct_of_high_deg_sq_sum {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hcf : G.CliqueFree 3)
    (hvar : 25 * Fintype.card V * Nat.card {p : V × V // G.Adj p.1 p.2} ≤
      50 * ∑ v : V, (Nat.card {w : V // G.Adj v w}) ^ 2 + 2 * (Fintype.card V) ^ 3) :
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length := by
  classical
  let deg : V → ℕ := fun v => (Finset.univ.filter (fun w => G.Adj v w)).card
  have hdeg_eq : ∀ v : V, Nat.card {w : V // G.Adj v w} = deg v := by
    intro v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let OrdAll : Finset (V × V) := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)
  have hOrdAll_eq : Nat.card {p : V × V // G.Adj p.1 p.2} = OrdAll.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let score : V → ℕ := fun u => ∑ v ∈ Finset.univ.filter (fun w => G.Adj u w), deg v
  have hdouble : ∑ u : V, score u = ∑ v : V, deg v ^ 2 := by
    calc ∑ u : V, score u
        = ∑ u : V, ∑ v : V, if G.Adj u v then deg v else 0 := by
          apply Finset.sum_congr rfl; intro u _; dsimp [score]; rw [Finset.sum_filter]
      _ = ∑ v : V, ∑ u : V, if G.Adj u v then deg v else 0 := Finset.sum_comm
      _ = ∑ v : V, deg v ^ 2 := by
          apply Finset.sum_congr rfl
          intro v _
          have hsym : ∀ u : V, (if G.Adj u v then deg v else 0) = if G.Adj v u then deg v else 0 := by
            intro u
            by_cases h : G.Adj u v
            · rw [if_pos h, if_pos h.symm]
            · rw [if_neg h, if_neg (fun h' => h h'.symm)]
          simp_rw [hsym]
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
  obtain ⟨u, -, humax⟩ := Finset.exists_max_image (Finset.univ : Finset V) score Finset.univ_nonempty
  have havg : ∑ v : V, deg v ^ 2 ≤ Fintype.card V * score u := by
    rw [← hdouble]
    simpa [smul_eq_mul] using
      Finset.sum_le_card_nsmul (Finset.univ : Finset V) score (score u) (fun x hx => humax x hx)
  let A : Finset V := Finset.univ.filter (fun w => G.Adj u w)
  have hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hux : G.Adj u x := (Finset.mem_filter.mp hx).2
    have huy : G.Adj u y := (Finset.mem_filter.mp hy).2
    have hcliq : G.IsNClique 3 ({u, x, y} : Finset V) := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact hux
        · exact huy
        · exact hux.symm
        · exact absurd rfl hab
        · exact hxy
        · exact huy.symm
        · exact hxy.symm
        · exact absurd rfl hab
      · rw [Finset.card_insert_of_notMem, Finset.card_pair (G.ne_of_adj hxy)]
        simp [G.ne_of_adj hux, G.ne_of_adj huy]
    exact hcf {u, x, y} hcliq
  let f : V → Bool := fun v => decide (v ∈ A)
  obtain ⟨S, hScard, hSeven⟩ := exists_cut_of_bool G f
  let OrdMono := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ f p.1 = f p.2)
  let OrdAB := OrdAll.filter (fun p => p.1 ∈ A)
  let OrdBA := OrdAll.filter (fun p => p.2 ∈ A)
  have hAB_card : OrdAB.card = score u := by
    have h1 : OrdAB = (A ×ˢ (Finset.univ : Finset V)).filter (fun p => G.Adj p.1 p.2) := by
      ext ⟨v, w⟩
      simp only [OrdAB, OrdAll, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, and_true]
      tauto
    rw [h1, Finset.card_filter, Finset.sum_product]
    simp only [score, deg, Finset.card_filter, A]
  have hBA_card : OrdBA.card = score u := by
    have hbij : OrdAB.image Prod.swap = OrdBA := by
      ext ⟨x, y⟩
      simp only [OrdAB, OrdBA, OrdAll, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨a, b, ⟨hab, haA⟩, rfl, rfl⟩
        exact ⟨hab.symm, haA⟩
      · rintro ⟨hxy, hyA⟩
        exact ⟨y, x, ⟨hxy.symm, hyA⟩, rfl, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ Prod.swap_injective, hAB_card]
  have hdisj_AB_BA : Disjoint OrdAB OrdBA := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    exact hA_ind x (Finset.mem_filter.mp h1).2 y (Finset.mem_filter.mp h2).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
  have hdisj_Mono : Disjoint OrdMono (OrdAB ∪ OrdBA) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    rcases Finset.mem_filter.mp h1 with ⟨-, hadj, hf⟩
    simp only [f, decide_eq_decide] at hf
    rcases Finset.mem_union.mp h2 with hAB | hBA
    · have hxA : x ∈ A := (Finset.mem_filter.mp hAB).2
      exact hA_ind x hxA y (hf.mp hxA) hadj
    · have hyA : y ∈ A := (Finset.mem_filter.mp hBA).2
      exact hA_ind x (hf.mpr hyA) y hyA hadj
  have hsub_All : OrdMono ∪ (OrdAB ∪ OrdBA) ⊆ OrdAll := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp h1).2.1⟩
    · rcases Finset.mem_union.mp h2 with hAB | hBA
      · exact (Finset.mem_filter.mp hAB).1
      · exact (Finset.mem_filter.mp hBA).1
  have hsum_card : 2 * S.card + 2 * score u ≤ OrdAll.card := by
    have hle := Finset.card_le_card hsub_All
    rw [Finset.card_union_of_disjoint hdisj_Mono, Finset.card_union_of_disjoint hdisj_AB_BA,
      hAB_card, hBA_card, ← hScard] at hle
    omega
  rw [hOrdAll_eq] at hvar
  simp_rw [hdeg_eq] at hvar
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos
  have h25S : 25 * S.card ≤ (Fintype.card V) ^ 2 := by nlinarith
  have h25R : (25 : ℝ) * (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast h25S
  exact ⟨S, by linarith, hSeven⟩

/-- **Three-colorable merge cut**: every `3`-colorable graph with `25 * (2|E|) ≤ 6 * |V|²`
admits an odd-cycle transversal of size at most `|V|² / 25`. -/
lemma oct_of_three_colorable_sparse {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcol3 : G.Colorable 3)
    (hsparse : 25 * Nat.card {p : V × V // G.Adj p.1 p.2} ≤ 6 * (Fintype.card V) ^ 2) :
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length := by
  classical
  obtain ⟨c⟩ := hcol3
  let f0 : V → Bool := fun v => decide (c v = 0)
  let f1 : V → Bool := fun v => decide (c v = 1)
  let f2 : V → Bool := fun v => decide (c v = 2)
  obtain ⟨S0, hS0, hev0⟩ := exists_cut_of_bool G f0
  obtain ⟨S1, hS1, hev1⟩ := exists_cut_of_bool G f1
  obtain ⟨S2, hS2, hev2⟩ := exists_cut_of_bool G f2
  let M0 := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ f0 p.1 = f0 p.2)
  let M1 := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ f1 p.1 = f1 p.2)
  let M2 := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ f2 p.1 = f2 p.2)
  let OrdAll := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)
  have hOrdAll_eq : Nat.card {p : V × V // G.Adj p.1 p.2} = OrdAll.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdisj01 : Disjoint M0 M1 := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h0 h1
    rcases Finset.mem_filter.mp h0 with ⟨-, hxy, hf0⟩
    rcases Finset.mem_filter.mp h1 with ⟨-, -, hf1⟩
    have hne : c x ≠ c y := c.valid hxy
    simp only [f0, f1, decide_eq_decide] at hf0 hf1
    have hx := (c x).2
    have hy := (c y).2
    have hne_val : (c x).1 ≠ (c y).1 := fun h => hne (Fin.ext h)
    have h0_iff : (c x).1 = 0 ↔ (c y).1 = 0 := by
      constructor <;> intro h
      · exact congrArg Fin.val (hf0.mp (Fin.ext h))
      · exact congrArg Fin.val (hf0.mpr (Fin.ext h))
    have h1_iff : (c x).1 = 1 ↔ (c y).1 = 1 := by
      constructor <;> intro h
      · exact congrArg Fin.val (hf1.mp (Fin.ext h))
      · exact congrArg Fin.val (hf1.mpr (Fin.ext h))
    omega
  have hdisj01_2 : Disjoint (M0 ∪ M1) M2 := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h01 h2
    rcases Finset.mem_filter.mp h2 with ⟨-, hxy, hf2⟩
    have hne : c x ≠ c y := c.valid hxy
    simp only [f2, decide_eq_decide] at hf2
    have hx := (c x).2
    have hy := (c y).2
    have hne_val : (c x).1 ≠ (c y).1 := fun h => hne (Fin.ext h)
    have h2_iff : (c x).1 = 2 ↔ (c y).1 = 2 := by
      constructor <;> intro h
      · exact congrArg Fin.val (hf2.mp (Fin.ext h))
      · exact congrArg Fin.val (hf2.mpr (Fin.ext h))
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have hf0 := (Finset.mem_filter.mp h0).2.2
      simp only [f0, decide_eq_decide] at hf0
      have h0_iff : (c x).1 = 0 ↔ (c y).1 = 0 := by
        constructor <;> intro h
        · exact congrArg Fin.val (hf0.mp (Fin.ext h))
        · exact congrArg Fin.val (hf0.mpr (Fin.ext h))
      omega
    · have hf1 := (Finset.mem_filter.mp h1).2.2
      simp only [f1, decide_eq_decide] at hf1
      have h1_iff : (c x).1 = 1 ↔ (c y).1 = 1 := by
        constructor <;> intro h
        · exact congrArg Fin.val (hf1.mp (Fin.ext h))
        · exact congrArg Fin.val (hf1.mpr (Fin.ext h))
      omega
  have hsub : M0 ∪ M1 ∪ M2 ⊆ OrdAll := by
    intro p hp
    rcases Finset.mem_union.mp hp with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp h0).2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp h1).2.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp h2).2.1⟩
  have hsum : 2 * S0.card + 2 * S1.card + 2 * S2.card ≤ OrdAll.card := by
    have hle := Finset.card_le_card hsub
    have hM0 : 2 * S0.card = M0.card := hS0
    have hM1 : 2 * S1.card = M1.card := hS1
    have hM2 : 2 * S2.card = M2.card := hS2
    rw [Finset.card_union_of_disjoint hdisj01_2, Finset.card_union_of_disjoint hdisj01] at hle
    omega
  rw [hOrdAll_eq] at hsparse
  by_cases h0 : 25 * S0.card ≤ (Fintype.card V) ^ 2
  · have hR : (25 : ℝ) * (S0.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast h0
    exact ⟨S0, by linarith, hev0⟩
  · by_cases h1 : 25 * S1.card ≤ (Fintype.card V) ^ 2
    · have hR : (25 : ℝ) * (S1.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast h1
      exact ⟨S1, by linarith, hev1⟩
    · have h2 : 25 * S2.card ≤ (Fintype.card V) ^ 2 := by omega
      have hR : (25 : ℝ) * (S2.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast h2
      exact ⟨S2, by linarith, hev2⟩

/-- `H1`: `3`-colorable triangle-free non-bipartite graphs in the narrowed density window
`(3 / 25) n² < |E| < (1 / 5) n²` with `α(G) < (3 / 5) n`, `Δ(G) < (3 / 5) n`, and the
second-moment degree-variance bound. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 → ¬ G.Colorable 2 → G.Colorable 3 →
    6 * (Fintype.card V) ^ 2 < 25 * Nat.card {p : V × V // G.Adj p.1 p.2} →
    5 * Nat.card {p : V × V // G.Adj p.1 p.2} < 2 * (Fintype.card V) ^ 2 →
    (∀ A : Finset V, (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) → 5 * A.card < 3 * Fintype.card V) →
    (∀ u : V, 5 * Nat.card {w : V // G.Adj u w} < 3 * Fintype.card V) →
    50 * ∑ v : V, (Nat.card {w : V // G.Adj v w}) ^ 2 + 2 * (Fintype.card V) ^ 3 <
      25 * Fintype.card V * Nat.card {p : V × V // G.Adj p.1 p.2} →
      ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
        ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
          c.IsCycle → Even c.length

/-- `H2`: Triangle-free graphs with `¬ G.Colorable 3` (`χ(G) ≥ 4`) in the density window
`(2 / 25) n² < |E| < (1 / 5) n²` with `α(G) < (3 / 5) n`, `Δ(G) < (3 / 5) n`, and the
second-moment degree-variance bound. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 → ¬ G.Colorable 3 →
    4 * (Fintype.card V) ^ 2 < 25 * Nat.card {p : V × V // G.Adj p.1 p.2} →
    5 * Nat.card {p : V × V // G.Adj p.1 p.2} < 2 * (Fintype.card V) ^ 2 →
    (∀ A : Finset V, (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) → 5 * A.card < 3 * Fintype.card V) →
    (∀ u : V, 5 * Nat.card {w : V // G.Adj u w} < 3 * Fintype.card V) →
    50 * ∑ v : V, (Nat.card {w : V // G.Adj v w}) ^ 2 + 2 * (Fintype.card V) ^ 3 <
      25 * Fintype.card V * Nat.card {p : V × V // G.Adj p.1 p.2} →
      ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
        ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
          c.IsCycle → Even c.length

theorem main :
    H1 → H2 → OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3_H2_R1.H2 := by
  intro h1 h2 V _ G hcf hnbip hlow _hdeg811 hhigh
  have hneV : Nonempty V := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact hnbip ⟨SimpleGraph.Coloring.mk (fun v => IsEmpty.elim hempty v)
      (fun {u _} _ => IsEmpty.elim hempty u)⟩
  by_cases hind : ∃ A : Finset V,
      (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) ∧ 3 * Fintype.card V ≤ 5 * A.card
  · obtain ⟨A, hA_ind, hA_size⟩ := hind
    exact oct_of_large_indep G hcf A hA_ind hA_size
  · have hind_lt : ∀ A : Finset V,
        (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) → 5 * A.card < 3 * Fintype.card V := by
      intro A hA
      by_contra hge
      exact hind ⟨A, hA, by omega⟩
    have hdeg_lt : ∀ u : V, 5 * Nat.card {w : V // G.Adj u w} < 3 * Fintype.card V := by
      classical
      intro u
      let Nu : Finset V := Finset.univ.filter (fun w => G.Adj u w)
      have hNu_ind : ∀ x ∈ Nu, ∀ y ∈ Nu, ¬ G.Adj x y := by
        intro x hx y hy hxy
        have hux : G.Adj u x := (Finset.mem_filter.mp hx).2
        have huy : G.Adj u y := (Finset.mem_filter.mp hy).2
        have hcliq : G.IsNClique 3 ({u, x, y} : Finset V) := by
          refine ⟨?_, ?_⟩
          · intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
            · exact absurd rfl hab
            · exact hux
            · exact huy
            · exact hux.symm
            · exact absurd rfl hab
            · exact hxy
            · exact huy.symm
            · exact hxy.symm
            · exact absurd rfl hab
          · rw [Finset.card_insert_of_notMem, Finset.card_pair (G.ne_of_adj hxy)]
            simp [G.ne_of_adj hux, G.ne_of_adj huy]
        exact hcf {u, x, y} hcliq
      have hNu_card : Nat.card {w : V // G.Adj u w} = Nu.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hNu_card]
      exact hind_lt Nu hNu_ind
    by_cases hvar : 25 * Fintype.card V * Nat.card {p : V × V // G.Adj p.1 p.2} ≤
        50 * ∑ v : V, (Nat.card {w : V // G.Adj v w}) ^ 2 + 2 * (Fintype.card V) ^ 3
    · exact oct_of_high_deg_sq_sum G hcf hvar
    · have hvar_lt : 50 * ∑ v : V, (Nat.card {w : V // G.Adj v w}) ^ 2 + 2 * (Fintype.card V) ^ 3 <
          25 * Fintype.card V * Nat.card {p : V × V // G.Adj p.1 p.2} := by omega
      by_cases hcol3 : G.Colorable 3
      · by_cases hsp3 : 25 * Nat.card {p : V × V // G.Adj p.1 p.2} ≤ 6 * (Fintype.card V) ^ 2
        · exact oct_of_three_colorable_sparse G hcol3 hsp3
        · exact h1 V G hcf hnbip hcol3 (by omega) hhigh hind_lt hdeg_lt hvar_lt
      · exact h2 V G hcf hcol3 hlow hhigh hind_lt hdeg_lt hvar_lt

end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3_H2_R1_H2_R1
