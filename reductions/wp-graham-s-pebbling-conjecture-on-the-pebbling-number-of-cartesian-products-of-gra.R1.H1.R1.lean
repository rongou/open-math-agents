import OMAReductions.R_wp_graham_s_pebbling_conjecture_on_the_pebbling_number_of_cartesian_products_of_gra_R1
import Mathlib

/-!
# Moews Tree-Product Theorem Reduction for Graham's Pebbling Conjecture

This file reduces `OMA.R_wp_graham_s_pebbling_conjecture_on_the_pebbling_number_of_cartesian_products_of_gra_R1.H1`
(the tree-factor case `G.IsTree` of Graham's pebbling conjecture) by proving unconditionally:

1. **Chung's `k`-pebbling amplification** (`solvableK_of_hasTwoPebbling`): whenever a connected
   graph `H` satisfies the 2-pebbling property (`2 * π(H) + 1 ≤ ∑ c + |supp c| → SolvableK H c r 2`),
   it satisfies the `k`-pebbling property (`k * π(H) + 1 ≤ ∑ c + |supp c| → SolvableK H c r k`)
   for every `k ≥ 2`, and hence `k * π(H) ≤ ∑ c → SolvableK H c r k` for all `k ≥ 1`.
2. **Exact tree-pebbling capacity** (`treeCap` and `treeCap_monotone`): for every rooted tree
   `(T, r₀)`, the recursive capacity `treeCap c x = c x + ∑_{v ∈ children x} treeCap c v / 2`
   is non-increasing under every pebbling move (upward or downward) and yields:
   - the exact rooted lower bound `2^(treeHeight x) + treeLoss x ≤ π(T)` via explicit unsolvable
     configurations `treeBadCfg`;
   - Chung's theorem that **every tree satisfies the 2-pebbling property** (`tree_hasTwoPebbling`);
   - that **every complete graph satisfies the 2-pebbling property** (`complete_hasTwoPebbling`).
3. **Moews's 1992 Tree-Product Theorem** (`moews_tree_product`): for every finite tree `G` and
   every connected graph `H` satisfying the 2-pebbling property,
   `pebblingNumber (G □ H) ≤ pebblingNumber G * pebblingNumber H`.
   In particular, all products `T₁ □ T₂` of two trees and all `T □ K_n` are resolved outright.

The remaining non-2-pebbling second factors `H` (which are necessarily neither trees nor complete
graphs) are split cleanly by Class 0 (`pebblingNumber H = n`, `H1`) versus Class 1+
(`n < pebblingNumber H`, `H2`).
-/

namespace OMA.R_wp_graham_s_pebbling_conjecture_on_the_pebbling_number_of_cartesian_products_of_gra_R1_H1_R1

open OMA.S_wp_graham_s_pebbling_conjecture_on_the_pebbling_number_of_cartesian_products_of_gra
open scoped BigOperators

/-! ### Part 1: Basic pebbling moves, `k`-solvability, and `k`-pebbling amplification -/

private def SolvableK {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : V → ℕ) (r : V) (k : ℕ) : Prop :=
  ∃ c' : V → ℕ, Relation.ReflTransGen (PebbleMove G) c c' ∧ k ≤ c' r

private def HasTwoPebbling {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  ∀ (c : V → ℕ) (r : V),
    2 * pebblingNumber G + 1 ≤
      (∑ v : V, c v) + (Finset.univ.filter (fun v : V => 0 < c v)).card →
    SolvableK G c r 2

private lemma pebbleMove_add_right {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c c' : V → ℕ} (d : V → ℕ) (h : PebbleMove G c c') :
    PebbleMove G (fun v => c v + d v) (fun v => c' v + d v) := by
  obtain ⟨u, v, hadj, hcu, rfl⟩ := h
  refine ⟨u, v, hadj, by dsimp only; omega, ?_⟩
  funext x
  have huv : u ≠ v := G.ne_of_adj hadj
  by_cases hxv : x = v
  · subst hxv
    simp [Function.update_self]
    omega
  · by_cases hxu : x = u
    · subst hxu
      simp [Function.update_of_ne huv, Function.update_self]
      omega
    · simp [Function.update_of_ne hxv, Function.update_of_ne hxu]

private lemma reachable_add_right {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c c' : V → ℕ} (d : V → ℕ)
    (h : Relation.ReflTransGen (PebbleMove G) c c') :
    Relation.ReflTransGen (PebbleMove G) (fun v => c v + d v) (fun v => c' v + d v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (pebbleMove_add_right d hstep)

private lemma reachable_add_left {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : V → ℕ) {c c' : V → ℕ}
    (h : Relation.ReflTransGen (PebbleMove G) c c') :
    Relation.ReflTransGen (PebbleMove G) (fun v => d v + c v) (fun v => d v + c' v) := by
  have h1 := reachable_add_right d h
  convert h1 using 1 <;> (funext x; omega)

private lemma pebbleMove_mono {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c₁ c₂ c₁' : V → ℕ} (hle : ∀ v, c₁ v ≤ c₂ v)
    (h : Relation.ReflTransGen (PebbleMove G) c₁ c₁') :
    ∃ c₂', Relation.ReflTransGen (PebbleMove G) c₂ c₂' ∧ ∀ v, c₁' v ≤ c₂' v := by
  let d : V → ℕ := fun v => c₂ v - c₁ v
  have hdecomp : c₂ = fun v => c₁ v + d v := by
    funext v; dsimp [d]; have := hle v; omega
  rw [hdecomp]
  exact ⟨fun v => c₁' v + d v, reachable_add_right d h, fun v => by dsimp only; omega⟩

private lemma pebble_moves_step {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    ∀ (k : ℕ) (c : V → ℕ), 2 * k ≤ c u →
      ∃ c₁ : V → ℕ, Relation.ReflTransGen (PebbleMove G) c c₁ ∧
        c₁ u = c u - 2 * k ∧ c₁ v = c v + k ∧ ∀ x, x ≠ u → x ≠ v → c₁ x = c x
  | 0, c, _ => ⟨c, Relation.ReflTransGen.refl, by omega, by omega, fun _ _ _ => rfl⟩
  | k + 1, c, hcu => by
    have huv : u ≠ v := G.ne_of_adj hadj
    let c₀ : V → ℕ := Function.update (Function.update c u (c u - 2)) v (c v + 1)
    have hmove : PebbleMove G c c₀ := ⟨u, v, hadj, by omega, rfl⟩
    have hc₀u : c₀ u = c u - 2 := by
      simp [c₀, Function.update_of_ne huv, Function.update_self]
    have hc₀v : c₀ v = c v + 1 := by
      simp [c₀, Function.update_self]
    obtain ⟨c₁, hrest, hu₁, hv₁, hoth⟩ := pebble_moves_step hadj k c₀ (by omega)
    refine ⟨c₁, Relation.ReflTransGen.head hmove hrest, by omega, by omega, ?_⟩
    intro x hxu hxv
    rw [hoth x hxu hxv]
    simp [c₀, Function.update_of_ne hxv, Function.update_of_ne hxu]

private lemma pebble_along_walk {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} :
    ∀ {u r : V} (w : G.Walk u r) (c : V → ℕ), 2 ^ w.length ≤ c u →
      ∃ c' : V → ℕ, Relation.ReflTransGen (PebbleMove G) c c' ∧ 1 ≤ c' r
  | _, _, .nil, c, hcu => ⟨c, Relation.ReflTransGen.refl, by simpa using hcu⟩
  | u, _, .cons hadj w', c, hcu => by
    have hcu' : 2 * 2 ^ w'.length ≤ c u := by
      simpa only [SimpleGraph.Walk.length_cons, pow_succ'] using hcu
    obtain ⟨c₁, h₁, _, hc₁v, _⟩ := pebble_moves_step hadj (2 ^ w'.length) c hcu'
    obtain ⟨c', h₂, hr⟩ := pebble_along_walk w' c₁ (by omega)
    exact ⟨c', h₁.trans h₂, hr⟩

private lemma solvable_pebblingNumber {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) : Solvable G (pebblingNumber G) := by
  let M : ℕ := (Finset.univ : Finset (V × V)).sup
    (fun p => 2 ^ (hG.preconnected p.1 p.2).some.length)
  let N : ℕ := Fintype.card V * M + 1
  have hsolv : Solvable G N := by
    intro c hc r
    have hex : ∃ u : V, M ≤ c u := by
      by_contra hall
      have hle : ∀ u : V, c u ≤ M := fun u => by
        by_contra hlt
        exact hall ⟨u, by omega⟩
      have hsum : ∑ u : V, c u ≤ ∑ _ : V, M := Finset.sum_le_sum (fun u _ => hle u)
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hc] at hsum
      dsimp [N] at hsum
      omega
    obtain ⟨u, hcu⟩ := hex
    let w : G.Walk u r := (hG.preconnected u r).some
    have hw : 2 ^ w.length ≤ M :=
      Finset.le_sup (f := fun p : V × V => 2 ^ (hG.preconnected p.1 p.2).some.length)
        (Finset.mem_univ (u, r))
    exact pebble_along_walk w c (le_trans hw hcu)
  exact Nat.sInf_mem (s := {n : ℕ | Solvable G n}) ⟨N, hsolv⟩

private lemma card_le_pebblingNumber {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) : Fintype.card V ≤ pebblingNumber G := by
  by_contra hlt
  have hlt' : pebblingNumber G < Fintype.card V := by omega
  have hsolv : Solvable G (pebblingNumber G) := solvable_pebblingNumber hG
  have hne : Nonempty V := hG.nonempty
  obtain ⟨r⟩ := hne
  have hcard_er : pebblingNumber G ≤ (Finset.univ.erase r).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard_er
  let c : V → ℕ := fun v => if v ∈ S then 1 else 0
  have hsum : ∑ v : V, c v = pebblingNumber G := by
    simp [c, Finset.sum_ite_mem, hScard]
  obtain ⟨c', hreach, hr⟩ := hsolv c hsum r
  have hdead : ∀ x, ¬ PebbleMove G c x := by
    rintro x ⟨u, v, _, hcu, _⟩
    dsimp [c] at hcu
    split_ifs at hcu <;> omega
  have hce : c = c' := by
    clear hr
    induction hreach with
    | refl => rfl
    | tail _ hstep ih =>
      subst ih
      exact absurd hstep (hdead _)
  subst hce
  have hrnot : r ∉ S := fun h => (Finset.mem_erase.mp (hSsub h)).1 rfl
  simp [c, hrnot] at hr

private lemma exists_subcfg_sum {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (S : Finset V) (b : V → ℕ) (m : ℕ), m ≤ ∑ v ∈ S, b v →
      ∃ a : V → ℕ, (∀ v ∈ S, a v ≤ b v) ∧ (∀ v ∉ S, a v = 0) ∧ ∑ v ∈ S, a v = m := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro b m hm
    simp at hm
    subst hm
    exact ⟨fun _ => 0, fun _ h => False.elim (Finset.notMem_empty _ h), fun _ _ => rfl, by simp⟩
  | @insert x s hx ih =>
    intro b m hm
    rw [Finset.sum_insert hx] at hm
    let take := min m (b x)
    have hrem : m - take ≤ ∑ v ∈ s, b v := by omega
    obtain ⟨a₀, hle₀, hout₀, hsum₀⟩ := ih b (m - take) hrem
    refine ⟨Function.update a₀ x take, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · simp [Function.update_self, take]
      · have hne : v ≠ x := fun h => hx (h ▸ hvs)
        simp [Function.update_of_ne hne, hle₀ v hvs]
    · intro v hv
      have hne : v ≠ x := fun h => hv (h ▸ Finset.mem_insert_self x s)
      have hns : v ∉ s := fun h => hv (Finset.mem_insert_of_mem h)
      simp [Function.update_of_ne hne, hout₀ v hns]
    · rw [Finset.sum_insert hx, Function.update_self]
      have hsum_s : ∑ v ∈ s, Function.update a₀ x take v = ∑ v ∈ s, a₀ v := by
        apply Finset.sum_congr rfl
        intro v hv
        have hne : v ≠ x := fun h => hx (h ▸ hv)
        exact Function.update_of_ne hne _ _
      rw [hsum_s, hsum₀]
      omega

private lemma solvableK_one_of_ge {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {c : V → ℕ} {r : V}
    (hsum : pebblingNumber G ≤ ∑ v : V, c v) :
    SolvableK G c r 1 := by
  obtain ⟨a, hle, _, ha_sum⟩ := exists_subcfg_sum Finset.univ c (pebblingNumber G) hsum
  obtain ⟨a', hreach, hr⟩ := solvable_pebblingNumber hG a ha_sum r
  obtain ⟨c', hreach', hc'⟩ := pebbleMove_mono (fun v => hle v (Finset.mem_univ v)) hreach
  exact ⟨c', hreach', le_trans hr (hc' r)⟩

private lemma solvableK_of_hasTwoPebbling {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (h2 : HasTwoPebbling G) :
    ∀ k : ℕ, 2 ≤ k → ∀ (c : V → ℕ) (r : V),
      k * pebblingNumber G + 1 ≤
        (∑ v : V, c v) + (Finset.univ.filter (fun v : V => 0 < c v)).card →
      SolvableK G c r k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro c r hbound
    by_cases hk1 : k = 1
    · subst hk1
      exact h2 c r hbound
    · have hk2 : 2 ≤ k := by omega
      let h := pebblingNumber G
      let supp := Finset.univ.filter (fun v : V => 0 < c v)
      have hq_le : supp.card ≤ h := le_trans (Finset.card_le_univ supp) (card_le_pebblingNumber hG)
      let excess : V → ℕ := fun v => c v - (if 0 < c v then 1 else 0)
      have hex_sum : ∑ v : V, excess v + supp.card = ∑ v : V, c v := by
        have h1 : ∀ v : V, excess v + (if 0 < c v then 1 else 0) = c v := by
          intro v; dsimp [excess]; split_ifs <;> omega
        calc ∑ v : V, excess v + supp.card
            = ∑ v : V, excess v + ∑ v : V, (if 0 < c v then 1 else 0) := by
                congr 1; simp [supp, Finset.sum_boole]
          _ = ∑ v : V, (excess v + (if 0 < c v then 1 else 0)) := (Finset.sum_add_distrib).symm
          _ = ∑ v : V, c v := Finset.sum_congr rfl (fun v _ => h1 v)
      have hh_le_ex : h ≤ ∑ v : V, excess v := by
        have : (k + 1) * h + 1 ≤ (∑ v : V, c v) + supp.card := hbound
        have hmul : (k + 1) * h = k * h + h := by ring
        have h2h : 2 * h ≤ k * h := Nat.mul_le_mul_right h hk2
        omega
      obtain ⟨c₁, hle₁, _, hsum₁⟩ := exists_subcfg_sum Finset.univ excess h hh_le_ex
      let c₂ : V → ℕ := fun v => c v - c₁ v
      have hc_eq : c = fun v => c₁ v + c₂ v := by
        funext v
        have hv1 := hle₁ v (Finset.mem_univ v)
        dsimp [c₂, excess] at hv1 ⊢
        split_ifs at hv1 <;> omega
      have hsupp₂ : supp ⊆ Finset.univ.filter (fun v : V => 0 < c₂ v) := by
        intro v hv
        have hcv : 0 < c v := (Finset.mem_filter.mp hv).2
        have hv1 := hle₁ v (Finset.mem_univ v)
        dsimp [excess] at hv1
        rw [if_pos hcv] at hv1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by dsimp [c₂]; omega⟩
      have hq₂ : supp.card ≤ (Finset.univ.filter (fun v : V => 0 < c₂ v)).card :=
        Finset.card_le_card hsupp₂
      have hsum_add : (∑ v : V, c₁ v) + (∑ v : V, c₂ v) = ∑ v : V, c v := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun v _ => by
          have := congrFun hc_eq v; omega)
      have hbound₂ : k * pebblingNumber G + 1 ≤
          (∑ v : V, c₂ v) + (Finset.univ.filter (fun v : V => 0 < c₂ v)).card := by
        dsimp only [h, supp] at hsum₁ hq₂
        have hmul : (k + 1) * pebblingNumber G = k * pebblingNumber G + pebblingNumber G := by ring
        omega
      obtain ⟨c₁', hreach₁, hr₁⟩ := solvable_pebblingNumber hG c₁ hsum₁ r
      obtain ⟨c₂', hreach₂, hr₂⟩ := ih hk2 c₂ r hbound₂
      refine ⟨fun v => c₁' v + c₂' v, ?_, by dsimp only; omega⟩
      rw [hc_eq]
      exact (reachable_add_right c₂ hreach₁).trans (reachable_add_left c₁' hreach₂)

private lemma solvableK_of_mul_ge {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (h2 : HasTwoPebbling G)
    {k : ℕ} (hk : 1 ≤ k) {c : V → ℕ} {r : V} (hsum : k * pebblingNumber G ≤ ∑ v : V, c v) :
    SolvableK G c r k := by
  by_cases hk1 : k = 1
  · subst hk1
    exact solvableK_one_of_ge hG (by simpa using hsum)
  · have hk2 : 2 ≤ k := by omega
    have hG_pos : 1 ≤ pebblingNumber G := le_trans (Fintype.card_pos_iff.mpr hG.nonempty)
      (card_le_pebblingNumber hG)
    have hsum_pos : 0 < ∑ v : V, c v := by
      have : 1 * 1 ≤ k * pebblingNumber G := Nat.mul_le_mul hk hG_pos
      omega
    obtain ⟨u, _, hcu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ v : V, c v ≠ 0)
    have hq_pos : 1 ≤ (Finset.univ.filter (fun v : V => 0 < c v)).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Nat.pos_of_ne_zero hcu⟩⟩
    exact solvableK_of_hasTwoPebbling hG h2 k hk2 c r (by omega)

/-! ### Part 2: Complete graphs satisfy the 2-pebbling property -/

private lemma complete_pebblingNumber {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] :
    pebblingNumber (⊤ : SimpleGraph V) = Fintype.card V := by
  apply le_antisymm
  · apply Nat.sInf_le
    intro c hsum r
    by_cases hr : 1 ≤ c r
    · exact ⟨c, Relation.ReflTransGen.refl, hr⟩
    · have hex : ∃ u : V, u ≠ r ∧ 2 ≤ c u := by
        by_contra hall
        have hle : ∀ u : V, c u ≤ (if u = r then 0 else 1) := by
          intro u
          split_ifs with hur
          · subst hur; omega
          · by_contra hgt
            exact hall ⟨u, hur, by omega⟩
        have h1 : ∑ u : V, c u ≤ ∑ u : V, (if u = r then 0 else 1) :=
          Finset.sum_le_sum (fun u _ => hle u)
        have h2 : ∑ u : V, (if u = r then 0 else 1) = Fintype.card V - 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), if_pos rfl, zero_add]
          have h' : ∑ u ∈ Finset.univ.erase r, (if u = r then 0 else 1) =
              ∑ _u ∈ Finset.univ.erase r, 1 :=
            Finset.sum_congr rfl (fun u hu => if_neg (Finset.mem_erase.mp hu).1)
          rw [h', Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
        have hpos : 0 < Fintype.card V := Fintype.card_pos
        omega
      obtain ⟨u, hur, hcu⟩ := hex
      obtain ⟨c', hreach, _, hcr, _⟩ := pebble_moves_step (G := (⊤ : SimpleGraph V))
        (by simpa using hur) 1 c (by omega)
      exact ⟨c', hreach, by omega⟩
  · exact card_le_pebblingNumber (by
      refine ⟨fun u v => ?_⟩
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable (by simpa using huv))

private lemma complete_hasTwoPebbling {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] :
    HasTwoPebbling (⊤ : SimpleGraph V) := by
  intro c r hbound
  rw [complete_pebblingNumber] at hbound
  let n := Fintype.card V
  have hn_pos : 1 ≤ n := Fintype.card_pos
  change 2 * n + 1 ≤ (∑ v : V, c v) + (Finset.univ.filter (fun v : V => 0 < c v)).card at hbound
  by_cases hr2 : 2 ≤ c r
  · exact ⟨c, Relation.ReflTransGen.refl, hr2⟩
  · by_cases hr1 : c r = 1
    · have hex : ∃ u : V, u ≠ r ∧ 2 ≤ c u := by
        by_contra hall
        have hle : ∀ u : V, c u ≤ 1 := by
          intro u
          by_cases hur : u = r
          · subst hur; omega
          · by_contra hgt; exact hall ⟨u, hur, by omega⟩
        have hsum : ∑ u : V, c u ≤ n := by
          calc ∑ u : V, c u ≤ ∑ _ : V, 1 := Finset.sum_le_sum (fun u _ => hle u)
            _ = n := by simp [n]
        have hq : (Finset.univ.filter (fun v : V => 0 < c v)).card ≤ n :=
          Finset.card_le_univ _
        omega
      obtain ⟨u, hur, hcu⟩ := hex
      obtain ⟨c', hreach, _, hcr, _⟩ := pebble_moves_step (G := (⊤ : SimpleGraph V))
        (by simpa using hur) 1 c (by omega)
      exact ⟨c', hreach, by omega⟩
    · have hr0 : c r = 0 := by omega
      have hq_le : (Finset.univ.filter (fun v : V => 0 < c v)).card ≤ n - 1 := by
        have hsub : Finset.univ.filter (fun v : V => 0 < c v) ⊆ Finset.univ.erase r := by
          intro v hv
          have hcv := (Finset.mem_filter.mp hv).2
          exact Finset.mem_erase.mpr ⟨fun h => by subst h; omega, Finset.mem_univ v⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at hc
        exact hc
      have hsum_ge : n + 2 ≤ ∑ v : V, c v := by omega
      have hsum_div : 2 ≤ ∑ v ∈ Finset.univ.erase r, c v / 2 := by
        have h1 : ∀ v ∈ Finset.univ.erase r, c v ≤ 2 * (c v / 2) + 1 := fun v _ => by omega
        have h2 : ∑ v ∈ Finset.univ.erase r, c v ≤
            ∑ v ∈ Finset.univ.erase r, (2 * (c v / 2) + 1) := Finset.sum_le_sum h1
        have h3 : ∑ v ∈ Finset.univ.erase r, c v = ∑ v : V, c v := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hr0, zero_add]
        rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at h2
        dsimp only [n] at hsum_ge hn_pos
        omega
      -- Either some u ≠ r has c u ≥ 4, or two distinct u₁, u₂ ≠ r have c uᵢ ≥ 2
      by_cases hex4 : ∃ u ∈ Finset.univ.erase r, 4 ≤ c u
      · obtain ⟨u, hu, hcu⟩ := hex4
        have hur : u ≠ r := (Finset.mem_erase.mp hu).1
        obtain ⟨c', hreach, _, hcr, _⟩ := pebble_moves_step (G := (⊤ : SimpleGraph V))
          (by simpa using hur) 2 c (by omega)
        exact ⟨c', hreach, by omega⟩
      · have hle3 : ∀ u ∈ Finset.univ.erase r, c u / 2 ≤ 1 := by
          intro u hu
          have : ¬ 4 ≤ c u := fun h => hex4 ⟨u, hu, h⟩
          omega
        let S2 := (Finset.univ.erase r).filter (fun u => 2 ≤ c u)
        have hS2_ge : 2 ≤ S2.card := by
          have h1 : ∑ u ∈ Finset.univ.erase r, c u / 2 ≤ S2.card := by
            calc ∑ u ∈ Finset.univ.erase r, c u / 2
                ≤ ∑ u ∈ Finset.univ.erase r, (if 2 ≤ c u then 1 else 0) := by
                  apply Finset.sum_le_sum
                  intro u hu
                  have := hle3 u hu
                  split_ifs <;> omega
              _ = S2.card := by simp [S2, Finset.sum_boole]
          omega
        obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < S2.card)
        have hu₁' := Finset.mem_filter.mp hu₁
        have hu₂' := Finset.mem_filter.mp hu₂
        have h1r : u₁ ≠ r := (Finset.mem_erase.mp hu₁'.1).1
        have h2r : u₂ ≠ r := (Finset.mem_erase.mp hu₂'.1).1
        obtain ⟨c₁, hreach₁, _, hcr₁, hoth₁⟩ := pebble_moves_step (G := (⊤ : SimpleGraph V))
          (by simpa using h1r) 1 c (by omega)
        have hc₁u₂ : c₁ u₂ = c u₂ := hoth₁ u₂ hne12.symm h2r
        obtain ⟨c₂, hreach₂, _, hcr₂, _⟩ := pebble_moves_step (G := (⊤ : SimpleGraph V))
          (by simpa using h2r) 1 c₁ (by omega)
        exact ⟨c₂, hreach₁.trans hreach₂, by omega⟩

/-! ### Part 3: Rooted tree structure, `treeCap`, and exact tree-pebbling theory -/

private noncomputable def treePath {V : Type} {T : SimpleGraph V}
    (hT : T.IsTree) (r₀ u : V) : T.Walk r₀ u :=
  (hT.existsUnique_path r₀ u).choose

private lemma treePath_isPath {V : Type} {T : SimpleGraph V}
    (hT : T.IsTree) (r₀ u : V) : (treePath hT r₀ u).IsPath :=
  (hT.existsUnique_path r₀ u).choose_spec.1

private lemma treePath_unique {V : Type} {T : SimpleGraph V}
    (hT : T.IsTree) {r₀ u : V} {p : T.Walk r₀ u} (hp : p.IsPath) :
    p = treePath hT r₀ u :=
  (hT.existsUnique_path r₀ u).choose_spec.2 p hp

private noncomputable def treeDepth {V : Type} {T : SimpleGraph V}
    (hT : T.IsTree) (r₀ u : V) : ℕ :=
  (treePath hT r₀ u).length

private lemma treePath_takeUntil {V : Type} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {r₀ u x : V} (hx : x ∈ (treePath hT r₀ u).support) :
    (treePath hT r₀ u).takeUntil x hx = treePath hT r₀ x := by
  exact treePath_unique hT ((treePath_isPath hT r₀ u).takeUntil hx)

private lemma treeDepth_le_of_mem_support {V : Type} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {r₀ u x : V} (hx : x ∈ (treePath hT r₀ u).support) :
    treeDepth hT r₀ x ≤ treeDepth hT r₀ u := by
  unfold treeDepth
  rw [← treePath_takeUntil hT hx]
  exact SimpleGraph.Walk.length_takeUntil_le_length _ _

private lemma treeDepth_lt_of_mem_support_ne {V : Type} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {r₀ u x : V} (hx : x ∈ (treePath hT r₀ u).support) (hne : x ≠ u) :
    treeDepth hT r₀ x < treeDepth hT r₀ u := by
  unfold treeDepth
  have hspec := SimpleGraph.Walk.take_spec (treePath hT r₀ u) hx
  have hlen : ((treePath hT r₀ u).takeUntil x hx).length +
      ((treePath hT r₀ u).dropUntil x hx).length = (treePath hT r₀ u).length := by
    rw [← SimpleGraph.Walk.length_append, hspec]
  rw [treePath_takeUntil hT hx] at hlen
  have hpos : 0 < ((treePath hT r₀ u).dropUntil x hx).length := by
    cases hd : (treePath hT r₀ u).dropUntil x hx with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  omega

private lemma treePath_adj_dichotomy {V : Type} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r₀ : V) {x y : V} (hadj : T.Adj x y) :
    (treePath hT r₀ y = (treePath hT r₀ x).concat hadj ∧
      treeDepth hT r₀ y = treeDepth hT r₀ x + 1) ∨
    (treePath hT r₀ x = (treePath hT r₀ y).concat hadj.symm ∧
      treeDepth hT r₀ x = treeDepth hT r₀ y + 1) := by
  have hxy : x ≠ y := T.ne_of_adj hadj
  by_cases hyx : y ∈ (treePath hT r₀ x).support
  · by_cases hxy' : x ∈ (treePath hT r₀ y).support
    · have h1 := treeDepth_lt_of_mem_support_ne hT hyx hxy.symm
      have h2 := treeDepth_lt_of_mem_support_ne hT hxy' hxy
      omega
    · right
      have hp : ((treePath hT r₀ y).concat hadj.symm).IsPath :=
        (treePath_isPath hT r₀ y).concat hxy' hadj.symm
      have heq := (treePath_unique hT hp).symm
      refine ⟨heq, ?_⟩
      unfold treeDepth
      rw [heq, SimpleGraph.Walk.length_concat]
  · left
    have hp : ((treePath hT r₀ x).concat hadj).IsPath :=
      (treePath_isPath hT r₀ x).concat hyx hadj
    have heq := (treePath_unique hT hp).symm
    refine ⟨heq, ?_⟩
    unfold treeDepth
    rw [heq, SimpleGraph.Walk.length_concat]

private noncomputable def treeChildren {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ x : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => T.Adj x v ∧ treeDepth hT r₀ x < treeDepth hT r₀ v)

private noncomputable def treeSub {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ x : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => x ∈ (treePath hT r₀ u).support)

private lemma mem_treeChildren_iff {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ x v : V) :
    v ∈ treeChildren hT r₀ x ↔ T.Adj x v ∧ treeDepth hT r₀ x < treeDepth hT r₀ v := by
  classical
  simp [treeChildren]

private lemma mem_treeSub_iff {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ x u : V) :
    u ∈ treeSub hT r₀ x ↔ x ∈ (treePath hT r₀ u).support := by
  classical
  simp [treeSub]

private lemma self_mem_treeSub {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ x : V) :
    x ∈ treeSub hT r₀ x := by
  rw [mem_treeSub_iff]
  exact SimpleGraph.Walk.end_mem_support _

private lemma treeSub_root_eq_univ {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V) :
    treeSub hT r₀ r₀ = Finset.univ := by
  ext u
  simp [mem_treeSub_iff, SimpleGraph.Walk.start_mem_support]

private lemma treePath_child {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r₀ x v : V} (hv : v ∈ treeChildren hT r₀ x) :
    ∃ hadj : T.Adj x v,
      treePath hT r₀ v = (treePath hT r₀ x).concat hadj ∧
      treeDepth hT r₀ v = treeDepth hT r₀ x + 1 := by
  rw [mem_treeChildren_iff] at hv
  rcases treePath_adj_dichotomy hT r₀ hv.1 with ⟨h1, h2⟩ | ⟨_, h2⟩
  · exact ⟨hv.1, h1, h2⟩
  · omega

private lemma treeSub_child_subset {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r₀ x v : V} (hv : v ∈ treeChildren hT r₀ x) :
    treeSub hT r₀ v ⊆ treeSub hT r₀ x := by
  intro u hu
  rw [mem_treeSub_iff] at hu ⊢
  obtain ⟨hadj, hpath, _⟩ := treePath_child hT hv
  have hx_in_v : x ∈ (treePath hT r₀ v).support := by
    rw [hpath, SimpleGraph.Walk.support_concat]
    exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
  rw [← treePath_takeUntil hT hu] at hx_in_v
  exact SimpleGraph.Walk.support_takeUntil_subset_support (treePath hT r₀ u) hu hx_in_v

private lemma not_mem_treeSub_child {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r₀ x v : V} (hv : v ∈ treeChildren hT r₀ x) :
    x ∉ treeSub hT r₀ v := by
  intro hx
  rw [mem_treeSub_iff] at hx
  have h1 := treeDepth_le_of_mem_support hT hx
  have h2 := (mem_treeChildren_iff hT r₀ x v).mp hv
  omega

private lemma card_treeSub_lt {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r₀ x v : V} (hv : v ∈ treeChildren hT r₀ x) :
    (treeSub hT r₀ v).card < (treeSub hT r₀ x).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨treeSub_child_subset hT hv, ?_⟩
  intro heq
  have hx := self_mem_treeSub hT r₀ x
  rw [← heq] at hx
  exact not_mem_treeSub_child hT hv hx

private lemma treeSub_children_disjoint {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r₀ x v₁ v₂ : V}
    (hv₁ : v₁ ∈ treeChildren hT r₀ x) (hv₂ : v₂ ∈ treeChildren hT r₀ x) (hne : v₁ ≠ v₂) :
    Disjoint (treeSub hT r₀ v₁) (treeSub hT r₀ v₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [mem_treeSub_iff] at hu₁ hu₂
  obtain ⟨_, _, hd₁⟩ := treePath_child hT hv₁
  obtain ⟨_, _, hd₂⟩ := treePath_child hT hv₂
  -- Either v₁ is in takeUntil v₂ or in dropUntil v₂
  have hspec := SimpleGraph.Walk.take_spec (treePath hT r₀ u) hu₂
  have hsup : (treePath hT r₀ u).support ⊆
      ((treePath hT r₀ u).takeUntil v₂ hu₂).support ++
      ((treePath hT r₀ u).dropUntil v₂ hu₂).support := by
    intro z hz
    rw [← hspec, SimpleGraph.Walk.support_append] at hz
    rcases List.mem_append.mp hz with h1 | h2
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (List.mem_of_mem_tail h2)
  rcases List.mem_append.mp (hsup hu₁) with htake | hdrop
  · rw [treePath_takeUntil hT hu₂] at htake
    have hlt := treeDepth_lt_of_mem_support_ne hT htake hne
    omega
  · -- v₂ is before v₁ along treePath u, so v₂ ∈ (treePath v₁).support
    have hspec1 := SimpleGraph.Walk.take_spec (treePath hT r₀ u) hu₁
    have hv₂_in : v₂ ∈ ((treePath hT r₀ u).takeUntil v₁ hu₁).support := by
      -- Since support is nodup and v₁ ∈ dropUntil v₂, v₂ cannot be strictly after v₁
      by_contra hnot
      have hsup1 : (treePath hT r₀ u).support ⊆
          ((treePath hT r₀ u).takeUntil v₁ hu₁).support ++
          ((treePath hT r₀ u).dropUntil v₁ hu₁).support := by
        intro z hz
        rw [← hspec1, SimpleGraph.Walk.support_append] at hz
        rcases List.mem_append.mp hz with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_of_mem_tail h2)
      -- Split treePath u at v₂, then v₁ ∈ dropUntil v₂ means dropUntil v₂ splits at v₁
      have hdrop_split := SimpleGraph.Walk.take_spec ((treePath hT r₀ u).dropUntil v₂ hu₂) hdrop
      have hcomb : ((treePath hT r₀ u).takeUntil v₂ hu₂).append
          (((treePath hT r₀ u).dropUntil v₂ hu₂).takeUntil v₁ hdrop) =
          treePath hT r₀ v₁ := by
        apply treePath_unique hT
        have hp := treePath_isPath hT r₀ u
        rw [← hspec, ← hdrop_split, SimpleGraph.Walk.append_assoc] at hp
        exact hp.of_append_left
      have hv₂_mem : v₂ ∈ (treePath hT r₀ v₁).support := by
        rw [← hcomb, SimpleGraph.Walk.support_append]
        exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
      rw [treePath_takeUntil hT hu₁] at hnot
      exact hnot hv₂_mem
    rw [treePath_takeUntil hT hu₁] at hv₂_in
    have hlt := treeDepth_lt_of_mem_support_ne hT hv₂_in hne.symm
    omega

private lemma treeSub_eq_insert_biUnion {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ x : V) :
    treeSub hT r₀ x = insert x ((treeChildren hT r₀ x).biUnion (treeSub hT r₀)) := by
  ext u
  rw [Finset.mem_insert, Finset.mem_biUnion, mem_treeSub_iff]
  constructor
  · intro hx
    by_cases hux : u = x
    · exact Or.inl hux
    · right
      have hspec := SimpleGraph.Walk.take_spec (treePath hT r₀ u) hx
      cases hd : (treePath hT r₀ u).dropUntil x hx with
      | nil => exact absurd rfl hux
      | @cons _ v _ hadj rest =>
        have hpath_u : treePath hT r₀ u =
            (treePath hT r₀ x).append (SimpleGraph.Walk.cons hadj rest) := by
          rw [← hspec, treePath_takeUntil hT hx, hd]
        have hp_u := treePath_isPath hT r₀ u
        rw [hpath_u] at hp_u
        have hv_not : v ∉ (treePath hT r₀ x).support := by
          have hnodup := hp_u.support_nodup
          rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons] at hnodup
          exact fun hvx => (List.nodup_append.mp hnodup).2.2 v hvx v
            (SimpleGraph.Walk.start_mem_support _) rfl
        have hv_child : v ∈ treeChildren hT r₀ x := by
          rw [mem_treeChildren_iff]
          refine ⟨hadj, ?_⟩
          rcases treePath_adj_dichotomy hT r₀ hadj with ⟨_, h2⟩ | ⟨h1, _⟩
          · omega
          · exfalso
            have hv_in : v ∈ (treePath hT r₀ x).support := by
              rw [h1, SimpleGraph.Walk.support_concat]
              exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
            exact hv_not hv_in
        refine ⟨v, hv_child, ?_⟩
        rw [mem_treeSub_iff, hpath_u, SimpleGraph.Walk.support_append,
          SimpleGraph.Walk.support_cons, List.tail_cons]
        exact List.mem_append_right _ (SimpleGraph.Walk.start_mem_support _)
  · rintro (rfl | ⟨v, hv, hu⟩)
    · exact SimpleGraph.Walk.end_mem_support _
    · exact (mem_treeSub_iff hT r₀ x u).mp (treeSub_child_subset hT hv hu)

private lemma sum_treeSub {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ x : V) (f : V → ℕ) :
    ∑ u ∈ treeSub hT r₀ x, f u =
      f x + ∑ v ∈ treeChildren hT r₀ x, ∑ u ∈ treeSub hT r₀ v, f u := by
  rw [treeSub_eq_insert_biUnion hT r₀ x]
  have hx_not : x ∉ (treeChildren hT r₀ x).biUnion (treeSub hT r₀) := by
    rw [Finset.mem_biUnion]
    rintro ⟨v, hv, hxv⟩
    exact not_mem_treeSub_child hT hv hxv
  rw [Finset.sum_insert hx_not, Finset.sum_biUnion]
  intro v₁ hv₁ v₂ hv₂ hne
  exact treeSub_children_disjoint hT hv₁ hv₂ hne

private noncomputable def treeCap {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V) (c : V → ℕ) (x : V) : ℕ :=
  c x + ∑ v ∈ (treeChildren hT r₀ x).attach, treeCap hT r₀ c v.1 / 2
termination_by (treeSub hT r₀ x).card
decreasing_by exact card_treeSub_lt hT v.2

private lemma treeCap_eq {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V) (c : V → ℕ) (x : V) :
    treeCap hT r₀ c x = c x + ∑ v ∈ treeChildren hT r₀ x, treeCap hT r₀ c v / 2 := by
  rw [treeCap]
  congr 1
  exact Finset.sum_attach (treeChildren hT r₀ x) (fun v => treeCap hT r₀ c v / 2)

private lemma treeCap_congr_on_sub {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V) {c₁ c₂ : V → ℕ} (x : V)
    (heq : ∀ u ∈ treeSub hT r₀ x, c₁ u = c₂ u) :
    treeCap hT r₀ c₁ x = treeCap hT r₀ c₂ x := by
  rw [treeCap_eq, treeCap_eq]
  rw [heq x (self_mem_treeSub hT r₀ x)]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  have hsub := treeSub_child_subset hT hv
  have := card_treeSub_lt hT hv
  rw [treeCap_congr_on_sub hT r₀ v (fun u hu => heq u (hsub hu))]
termination_by (treeSub hT r₀ x).card

private lemma treeCap_step_up {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V) {c : V → ℕ} {p v : V}
    (hv : v ∈ treeChildren hT r₀ p) (hcv : 2 ≤ c v)
    (x : V) (hpx : p ∈ treeSub hT r₀ x) :
    treeCap hT r₀ (Function.update (Function.update c v (c v - 2)) p (c p + 1)) x =
      treeCap hT r₀ c x := by
  let c' := Function.update (Function.update c v (c v - 2)) p (c p + 1)
  change treeCap hT r₀ c' x = treeCap hT r₀ c x
  have hvp : v ≠ p := (T.ne_of_adj ((mem_treeChildren_iff hT r₀ p v).mp hv).1).symm
  by_cases hxp : x = p
  · subst x
    rw [treeCap_eq hT r₀ c' p, treeCap_eq hT r₀ c p]
    have hc'p : c' p = c p + 1 := by simp [c', Function.update_self]
    rw [hc'p]
    have hv_eq : treeCap hT r₀ c' v = treeCap hT r₀ c v - 2 := by
      rw [treeCap_eq hT r₀ c' v, treeCap_eq hT r₀ c v]
      have hc'v : c' v = c v - 2 := by
        simp [c', Function.update_of_ne hvp, Function.update_self]
      rw [hc'v]
      have hsum_v : ∑ w ∈ treeChildren hT r₀ v, treeCap hT r₀ c' w / 2 =
          ∑ w ∈ treeChildren hT r₀ v, treeCap hT r₀ c w / 2 := by
        apply Finset.sum_congr rfl
        intro w hw
        have hsubw : ∀ u ∈ treeSub hT r₀ w, c' u = c u := by
          intro u hu
          have hne_v : u ≠ v := fun h => not_mem_treeSub_child hT hw (h ▸ hu)
          have hne_p : u ≠ p := fun h =>
            not_mem_treeSub_child hT hv (treeSub_child_subset hT hw (h ▸ hu))
          simp [c', Function.update_of_ne hne_p, Function.update_of_ne hne_v]
        rw [treeCap_congr_on_sub hT r₀ w hsubw]
      rw [hsum_v]
      omega
    have hge2 : 2 ≤ treeCap hT r₀ c v := by
      rw [treeCap_eq]; omega
    rw [← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase _ _ hv]
    have hoth : ∑ w ∈ (treeChildren hT r₀ p).erase v, treeCap hT r₀ c' w / 2 =
        ∑ w ∈ (treeChildren hT r₀ p).erase v, treeCap hT r₀ c w / 2 := by
      apply Finset.sum_congr rfl
      intro w hw
      have hne_wv : w ≠ v := (Finset.mem_erase.mp hw).1
      have hw_ch : w ∈ treeChildren hT r₀ p := (Finset.mem_erase.mp hw).2
      have hdisj := treeSub_children_disjoint hT hw_ch hv hne_wv
      have hsubw : ∀ u ∈ treeSub hT r₀ w, c' u = c u := by
        intro u hu
        have hne_p : u ≠ p := fun h => not_mem_treeSub_child hT hw_ch (h ▸ hu)
        have hne_v : u ≠ v := fun h =>
          Finset.disjoint_left.mp hdisj hu (h ▸ self_mem_treeSub hT r₀ v)
        simp [c', Function.update_of_ne hne_p, Function.update_of_ne hne_v]
      rw [treeCap_congr_on_sub hT r₀ w hsubw]
    rw [hoth, hv_eq]
    omega
  · rw [treeCap_eq hT r₀ c' x, treeCap_eq hT r₀ c x]
    have hxv : x ≠ v := fun h => by
      subst x
      have h1 := treeDepth_le_of_mem_support hT ((mem_treeSub_iff hT r₀ v p).mp hpx)
      have h2 := (mem_treeChildren_iff hT r₀ p v).mp hv
      omega
    have hc'x : c' x = c x := by
      simp [c', Function.update_of_ne hxp, Function.update_of_ne hxv]
    rw [hc'x]
    congr 1
    apply Finset.sum_congr rfl
    intro w hw
    have := card_treeSub_lt hT hw
    by_cases hpw : p ∈ treeSub hT r₀ w
    · rw [treeCap_step_up hT r₀ hv hcv w hpw]
    · have hsubw : ∀ u ∈ treeSub hT r₀ w, c' u = c u := by
        intro u hu
        have hne_p : u ≠ p := fun h => hpw (h ▸ hu)
        have hne_v : u ≠ v := by
          intro huv; subst u
          have hv_mem := (mem_treeSub_iff hT r₀ w v).mp hu
          obtain ⟨_, hpath, _⟩ := treePath_child hT hv
          rw [hpath, SimpleGraph.Walk.support_concat] at hv_mem
          rcases List.mem_append.mp hv_mem with hwp | hwv
          · exact hpw ((mem_treeSub_iff hT r₀ w p).mpr hwp)
          · simp only [List.mem_singleton] at hwv
            subst w
            obtain ⟨_, _, hd1⟩ := treePath_child hT hw
            obtain ⟨_, _, hd2⟩ := treePath_child hT hv
            have hlt := treeDepth_lt_of_mem_support_ne hT ((mem_treeSub_iff hT r₀ x p).mp hpx) hxp
            omega
        simp [c', Function.update_of_ne hne_p, Function.update_of_ne hne_v]
      rw [treeCap_congr_on_sub hT r₀ w hsubw]
termination_by (treeSub hT r₀ x).card

private lemma treeCap_step_down {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V) {c : V → ℕ} {p v : V}
    (hv : v ∈ treeChildren hT r₀ p) (hcp : 2 ≤ c p)
    (x : V) (hpx : p ∈ treeSub hT r₀ x) :
    treeCap hT r₀ (Function.update (Function.update c p (c p - 2)) v (c v + 1)) x ≤
      treeCap hT r₀ c x := by
  let c' := Function.update (Function.update c p (c p - 2)) v (c v + 1)
  change treeCap hT r₀ c' x ≤ treeCap hT r₀ c x
  have hvp : v ≠ p := (T.ne_of_adj ((mem_treeChildren_iff hT r₀ p v).mp hv).1).symm
  by_cases hxp : x = p
  · subst x
    rw [treeCap_eq hT r₀ c' p, treeCap_eq hT r₀ c p]
    have hc'p : c' p = c p - 2 := by
      simp [c', Function.update_of_ne hvp.symm, Function.update_self]
    rw [hc'p]
    have hv_eq : treeCap hT r₀ c' v = treeCap hT r₀ c v + 1 := by
      rw [treeCap_eq hT r₀ c' v, treeCap_eq hT r₀ c v]
      have hc'v : c' v = c v + 1 := by simp [c', Function.update_self]
      rw [hc'v]
      have hsum_v : ∑ w ∈ treeChildren hT r₀ v, treeCap hT r₀ c' w / 2 =
          ∑ w ∈ treeChildren hT r₀ v, treeCap hT r₀ c w / 2 := by
        apply Finset.sum_congr rfl
        intro w hw
        have hsubw : ∀ u ∈ treeSub hT r₀ w, c' u = c u := by
          intro u hu
          have hne_v : u ≠ v := fun h => not_mem_treeSub_child hT hw (h ▸ hu)
          have hne_p : u ≠ p := fun h =>
            not_mem_treeSub_child hT hv (treeSub_child_subset hT hw (h ▸ hu))
          simp [c', Function.update_of_ne hne_v, Function.update_of_ne hne_p]
        rw [treeCap_congr_on_sub hT r₀ w hsubw]
      rw [hsum_v]
      omega
    rw [← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase _ _ hv]
    have hoth : ∑ w ∈ (treeChildren hT r₀ p).erase v, treeCap hT r₀ c' w / 2 =
        ∑ w ∈ (treeChildren hT r₀ p).erase v, treeCap hT r₀ c w / 2 := by
      apply Finset.sum_congr rfl
      intro w hw
      have hne_wv : w ≠ v := (Finset.mem_erase.mp hw).1
      have hw_ch : w ∈ treeChildren hT r₀ p := (Finset.mem_erase.mp hw).2
      have hdisj := treeSub_children_disjoint hT hw_ch hv hne_wv
      have hsubw : ∀ u ∈ treeSub hT r₀ w, c' u = c u := by
        intro u hu
        have hne_p : u ≠ p := fun h => not_mem_treeSub_child hT hw_ch (h ▸ hu)
        have hne_v : u ≠ v := fun h =>
          Finset.disjoint_left.mp hdisj hu (h ▸ self_mem_treeSub hT r₀ v)
        simp [c', Function.update_of_ne hne_v, Function.update_of_ne hne_p]
      rw [treeCap_congr_on_sub hT r₀ w hsubw]
    rw [hoth, hv_eq]
    omega
  · rw [treeCap_eq hT r₀ c' x, treeCap_eq hT r₀ c x]
    have hxv : x ≠ v := fun h => by
      subst x
      have h1 := treeDepth_le_of_mem_support hT ((mem_treeSub_iff hT r₀ v p).mp hpx)
      have h2 := (mem_treeChildren_iff hT r₀ p v).mp hv
      omega
    have hc'x : c' x = c x := by
      simp [c', Function.update_of_ne hxv, Function.update_of_ne hxp]
    rw [hc'x]
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro w hw
    apply Nat.div_le_div_right
    have := card_treeSub_lt hT hw
    by_cases hpw : p ∈ treeSub hT r₀ w
    · exact treeCap_step_down hT r₀ hv hcp w hpw
    · have hsubw : ∀ u ∈ treeSub hT r₀ w, c' u = c u := by
        intro u hu
        have hne_p : u ≠ p := fun h => hpw (h ▸ hu)
        have hne_v : u ≠ v := by
          intro huv; subst u
          have hv_mem := (mem_treeSub_iff hT r₀ w v).mp hu
          obtain ⟨_, hpath, _⟩ := treePath_child hT hv
          rw [hpath, SimpleGraph.Walk.support_concat] at hv_mem
          rcases List.mem_append.mp hv_mem with hwp | hwv
          · exact hpw ((mem_treeSub_iff hT r₀ w p).mpr hwp)
          · simp only [List.mem_singleton] at hwv
            subst w
            obtain ⟨_, _, hd1⟩ := treePath_child hT hw
            obtain ⟨_, _, hd2⟩ := treePath_child hT hv
            have hlt := treeDepth_lt_of_mem_support_ne hT ((mem_treeSub_iff hT r₀ x p).mp hpx) hxp
            omega
        simp [c', Function.update_of_ne hne_v, Function.update_of_ne hne_p]
      rw [treeCap_congr_on_sub hT r₀ w hsubw]
termination_by (treeSub hT r₀ x).card

private lemma treeCap_monotone {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V) {c c' : V → ℕ}
    (h : Relation.ReflTransGen (PebbleMove T) c c') :
    treeCap hT r₀ c' r₀ ≤ treeCap hT r₀ c r₀ := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    refine le_trans ?_ ih
    obtain ⟨u, v, hadj, hcu, rfl⟩ := hstep
    rcases treePath_adj_dichotomy hT r₀ hadj with ⟨_, hd⟩ | ⟨_, hd⟩
    · have hv : v ∈ treeChildren hT r₀ u := (mem_treeChildren_iff hT r₀ u v).mpr ⟨hadj, by omega⟩
      exact treeCap_step_down hT r₀ hv hcu r₀ (by rw [treeSub_root_eq_univ]; exact Finset.mem_univ u)
    · have hu : u ∈ treeChildren hT r₀ v :=
        (mem_treeChildren_iff hT r₀ v u).mpr ⟨hadj.symm, by omega⟩
      exact le_of_eq (treeCap_step_up hT r₀ hu hcu r₀
        (by rw [treeSub_root_eq_univ]; exact Finset.mem_univ v))

/-! ### Part 4: Moves localized to a subset and exact `treeCap` reachability -/

private def MoveIn {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (c c' : V → ℕ) : Prop :=
  ∃ u v, u ∈ S ∧ v ∈ S ∧ G.Adj u v ∧ 2 ≤ c u ∧
    c' = Function.update (Function.update c u (c u - 2)) v (c v + 1)

private lemma moveIn_to_pebbleMove {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {c c' : V → ℕ}
    (h : Relation.ReflTransGen (MoveIn G S) c c') :
    Relation.ReflTransGen (PebbleMove G) c c' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨u, v, _, _, hadj, hcu, rfl⟩ := hstep
    exact ih.tail ⟨u, v, hadj, hcu, rfl⟩

private lemma moveIn_mono {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) {c c' : V → ℕ}
    (h : Relation.ReflTransGen (MoveIn G S₁) c c') :
    Relation.ReflTransGen (MoveIn G S₂) c c' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨u, v, hu, hv, hadj, hcu, rfl⟩ := hstep
    exact ih.tail ⟨u, v, hsub hu, hsub hv, hadj, hcu, rfl⟩

private lemma moveIn_eq_outside {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {c c' : V → ℕ}
    (h : Relation.ReflTransGen (MoveIn G S) c c') {x : V} (hx : x ∉ S) :
    c' x = c x := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨u, v, hu, hv, _, _, rfl⟩ := hstep
    have hxu : x ≠ u := fun h => hx (h ▸ hu)
    have hxv : x ≠ v := fun h => hx (h ▸ hv)
    simp [Function.update_of_ne hxv, Function.update_of_ne hxu, ih]

private lemma moveIn_patch {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {c₁ c₁' c₂ : V → ℕ}
    (hagree : ∀ x ∈ S, c₁ x = c₂ x)
    (h : Relation.ReflTransGen (MoveIn G S) c₁ c₁') :
    ∃ c₂', Relation.ReflTransGen (MoveIn G S) c₂ c₂' ∧
      (∀ x ∈ S, c₂' x = c₁' x) ∧ (∀ x ∉ S, c₂' x = c₂ x) := by
  induction h with
  | refl => exact ⟨c₂, Relation.ReflTransGen.refl, fun x hx => (hagree x hx).symm, fun _ _ => rfl⟩
  | @tail b d _ hstep ih =>
    obtain ⟨c₂b, hreach, hin, hout⟩ := ih
    obtain ⟨u, v, hu, hv, hadj, hbu, rfl⟩ := hstep
    have hc₂u : 2 ≤ c₂b u := by rw [hin u hu]; exact hbu
    let c₂d := Function.update (Function.update c₂b u (c₂b u - 2)) v (c₂b v + 1)
    have hstep2 : MoveIn G S c₂b c₂d := ⟨u, v, hu, hv, hadj, hc₂u, rfl⟩
    refine ⟨c₂d, hreach.tail hstep2, ?_, ?_⟩
    · intro x hx
      by_cases hxv : x = v
      · subst x; simp [c₂d, Function.update_self, hin v hv]
      · by_cases hxu : x = u
        · subst x
          have huv : u ≠ v := G.ne_of_adj hadj
          simp [c₂d, Function.update_of_ne huv, hin u hu]
        · simp [c₂d, Function.update_of_ne hxv, Function.update_of_ne hxu, hin x hx]
    · intro x hx
      have hxu : x ≠ u := fun h => hx (h ▸ hu)
      have hxv : x ≠ v := fun h => hx (h ▸ hv)
      simp [c₂d, Function.update_of_ne hxv, Function.update_of_ne hxu, hout x hx]

private lemma moveIn_compose_disjoint {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]
    {G : SimpleGraph V} (I : Finset ι) (S : ι → Finset V) (U : Finset V)
    (hsub : ∀ i ∈ I, S i ⊆ U)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j))
    (c : V → ℕ) (f : ι → V → ℕ)
    (hreach : ∀ i ∈ I, Relation.ReflTransGen (MoveIn G (S i)) c (f i)) :
    ∃ c', Relation.ReflTransGen (MoveIn G U) c c' ∧
      (∀ i ∈ I, ∀ x ∈ S i, c' x = f i x) ∧
      (∀ x, (∀ i ∈ I, x ∉ S i) → c' x = c x) := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨c, Relation.ReflTransGen.refl, fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ _ => rfl⟩
  | @insert a s ha ih =>
    obtain ⟨c₁, hreach₁, hin₁, hout₁⟩ := ih
      (fun i hi => hsub i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hne => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne)
      (fun i hi => hreach i (Finset.mem_insert_of_mem hi))
    have hagree_a : ∀ x ∈ S a, c x = c₁ x := by
      intro x hx
      symm
      apply hout₁ x
      intro i hi hxi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      exact Finset.disjoint_left.mp (hdisj a (Finset.mem_insert_self a s)
        i (Finset.mem_insert_of_mem hi) hne) hx hxi
    obtain ⟨c₂, hreach₂, hin₂, hout₂⟩ := moveIn_patch hagree_a (hreach a (Finset.mem_insert_self a s))
    refine ⟨c₂, hreach₁.trans (moveIn_mono (hsub a (Finset.mem_insert_self a s)) hreach₂), ?_, ?_⟩
    · intro i hi x hx
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hin₂ x hx
      · have hne : i ≠ a := fun h => ha (h ▸ his)
        have hnot_a : x ∉ S a := fun hxa =>
          Finset.disjoint_left.mp (hdisj i (Finset.mem_insert_of_mem his)
            a (Finset.mem_insert_self a s) hne) hx hxa
        rw [hout₂ x hnot_a, hin₁ i his x hx]
    · intro x hall
      rw [hout₂ x (hall a (Finset.mem_insert_self a s))]
      exact hout₁ x (fun i hi => hall i (Finset.mem_insert_of_mem hi))

private lemma moveIn_step {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (hadj : G.Adj u v) :
    ∀ (k : ℕ) (c : V → ℕ), 2 * k ≤ c u →
      ∃ c₁ : V → ℕ, Relation.ReflTransGen (MoveIn G S) c c₁ ∧
        c₁ u = c u - 2 * k ∧ c₁ v = c v + k ∧ ∀ x, x ≠ u → x ≠ v → c₁ x = c x
  | 0, c, _ => ⟨c, Relation.ReflTransGen.refl, by omega, by omega, fun _ _ _ => rfl⟩
  | k + 1, c, hcu => by
    have huv : u ≠ v := G.ne_of_adj hadj
    let c₀ := Function.update (Function.update c u (c u - 2)) v (c v + 1)
    have hmove : MoveIn G S c c₀ := ⟨u, v, hu, hv, hadj, by omega, rfl⟩
    have hc₀u : c₀ u = c u - 2 := by simp [c₀, Function.update_of_ne huv, Function.update_self]
    have hc₀v : c₀ v = c v + 1 := by simp [c₀, Function.update_self]
    obtain ⟨c₁, hrest, hu₁, hv₁, hoth⟩ := moveIn_step hu hv hadj k c₀ (by omega)
    refine ⟨c₁, Relation.ReflTransGen.head hmove hrest, by omega, by omega, ?_⟩
    intro x hxu hxv
    rw [hoth x hxu hxv]
    simp [c₀, Function.update_of_ne hxv, Function.update_of_ne hxu]

private lemma moveIn_push_list {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {r : V} (hr : r ∈ S)
    (I : Finset V) (hI_sub : I ⊆ S) (hr_not : r ∉ I)
    (hadj : ∀ v ∈ I, G.Adj v r) (k : V → ℕ) (c : V → ℕ) (hk : ∀ v ∈ I, 2 * k v ≤ c v) :
    ∃ c', Relation.ReflTransGen (MoveIn G S) c c' ∧
      c' r = c r + ∑ v ∈ I, k v ∧ ∀ x, x ≠ r → x ∉ I → c' x = c x := by
  induction I using Finset.induction_on generalizing c with
  | empty => exact ⟨c, Relation.ReflTransGen.refl, by simp, fun _ _ _ => rfl⟩
  | @insert a s ha ih =>
    have ha_in : a ∈ S := hI_sub (Finset.mem_insert_self a s)
    have har : G.Adj a r := hadj a (Finset.mem_insert_self a s)
    have hne_ar : a ≠ r := G.ne_of_adj har
    obtain ⟨c₁, h₁, _, hcr₁, hoth₁⟩ := moveIn_step ha_in hr har (k a) c
      (hk a (Finset.mem_insert_self a s))
    have hk_s : ∀ v ∈ s, 2 * k v ≤ c₁ v := by
      intro v hv
      have hne_va : v ≠ a := fun h => ha (h ▸ hv)
      have hne_vr : v ≠ r := fun h => hr_not (Finset.mem_insert_of_mem (h ▸ hv))
      rw [hoth₁ v hne_va hne_vr]
      exact hk v (Finset.mem_insert_of_mem hv)
    obtain ⟨c₂, h₂, hcr₂, hoth₂⟩ := ih
      (fun v hv => hI_sub (Finset.mem_insert_of_mem hv))
      (fun h => hr_not (Finset.mem_insert_of_mem h))
      (fun v hv => hadj v (Finset.mem_insert_of_mem hv))
      c₁ hk_s
    refine ⟨c₂, h₁.trans h₂, ?_, ?_⟩
    · rw [hcr₂, hcr₁, Finset.sum_insert ha]; omega
    · intro x hxr hxnot
      have hxa : x ≠ a := fun h => hxnot (h ▸ Finset.mem_insert_self a s)
      have hxs : x ∉ s := fun h => hxnot (Finset.mem_insert_of_mem h)
      rw [hoth₂ x hxr hxs, hoth₁ x hxa hxr]

private lemma treeCap_achievable {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V) (c : V → ℕ) (x : V) :
    ∃ c', Relation.ReflTransGen (MoveIn T (treeSub hT r₀ x)) c c' ∧
      treeCap hT r₀ c x ≤ c' x := by
  classical
  have hih : ∀ v ∈ treeChildren hT r₀ x,
      ∃ fv : V → ℕ, Relation.ReflTransGen (MoveIn T (treeSub hT r₀ v)) c fv ∧
        treeCap hT r₀ c v ≤ fv v := by
    intro v hv
    have := card_treeSub_lt hT hv
    exact treeCap_achievable hT r₀ c v
  choose f hf_reach hf_cap using hih
  let f' : V → V → ℕ := fun v => if hv : v ∈ treeChildren hT r₀ x then f v hv else c
  obtain ⟨c₁, hreach₁, hin₁, hout₁⟩ := moveIn_compose_disjoint
    (treeChildren hT r₀ x) (treeSub hT r₀) (treeSub hT r₀ x)
    (fun v hv => treeSub_child_subset hT hv)
    (fun v₁ hv₁ v₂ hv₂ hne => treeSub_children_disjoint hT hv₁ hv₂ hne)
    c f' (fun v hv => by simp [f', hv]; exact hf_reach v hv)
  have hc₁x : c₁ x = c x := by
    apply hout₁ x
    intro v hv
    exact not_mem_treeSub_child hT hv
  have hk : ∀ v ∈ treeChildren hT r₀ x, 2 * (treeCap hT r₀ c v / 2) ≤ c₁ v := by
    intro v hv
    rw [hin₁ v hv v (self_mem_treeSub hT r₀ v)]
    simp only [f', hv, dite_true]
    have := hf_cap v hv
    omega
  have hch_sub : treeChildren hT r₀ x ⊆ treeSub hT r₀ x :=
    fun v hv => treeSub_child_subset hT hv (self_mem_treeSub hT r₀ v)
  have hx_not_ch : x ∉ treeChildren hT r₀ x := fun hx =>
    (T.loopless.irrefl x) ((mem_treeChildren_iff hT r₀ x x).mp hx).1
  obtain ⟨c₂, hreach₂, hc₂x, _⟩ := moveIn_push_list (self_mem_treeSub hT r₀ x)
    (treeChildren hT r₀ x) hch_sub hx_not_ch
    (fun v hv => ((mem_treeChildren_iff hT r₀ x v).mp hv).1.symm)
    (fun v => treeCap hT r₀ c v / 2) c₁ hk
  refine ⟨c₂, hreach₁.trans hreach₂, ?_⟩
  rw [treeCap_eq, hc₂x, hc₁x]
termination_by (treeSub hT r₀ x).card

/-! ### Part 5: Recursive tree height `treeHeight`, path-partition loss `treeLoss`, lower bound, and 2-pebbling for trees -/

private noncomputable def treeHeight {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ x : V) : ℕ :=
  if hne : (treeChildren hT r₀ x).Nonempty then
    ((treeChildren hT r₀ x).attach.image (fun v => treeHeight hT r₀ v.1)).max'
      (Finset.Nonempty.image (Finset.Nonempty.attach hne) _) + 1
  else 0
termination_by (treeSub hT r₀ x).card
decreasing_by exact card_treeSub_lt hT v.2

private lemma treeHeight_of_empty {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ x : V)
    (h : treeChildren hT r₀ x = ∅) : treeHeight hT r₀ x = 0 := by
  rw [treeHeight]
  have hnot : ¬ (treeChildren hT r₀ x).Nonempty := by simp [h]
  rw [dif_neg hnot]

private lemma exists_pref_child {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ x : V)
    (hne : (treeChildren hT r₀ x).Nonempty) :
    ∃ v₁ ∈ treeChildren hT r₀ x,
      treeHeight hT r₀ x = treeHeight hT r₀ v₁ + 1 ∧
      ∀ v ∈ treeChildren hT r₀ x, treeHeight hT r₀ v ≤ treeHeight hT r₀ v₁ := by
  let S := (treeChildren hT r₀ x).attach.image (fun v => treeHeight hT r₀ v.1)
  have hSne : S.Nonempty := Finset.Nonempty.image (Finset.Nonempty.attach hne) _
  have hmax_mem : S.max' hSne ∈ S := Finset.max'_mem S hSne
  rcases Finset.mem_image.mp hmax_mem with ⟨⟨v₁, hv₁⟩, _, hv₁_eq⟩
  refine ⟨v₁, hv₁, ?_, ?_⟩
  · rw [treeHeight, dif_pos hne, hv₁_eq]
  · intro v hv
    have hmem : treeHeight hT r₀ v ∈ S :=
      Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩
    dsimp only at hv₁_eq
    rw [hv₁_eq]
    exact Finset.le_max' S _ hmem

private noncomputable def treeLoss {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ x : V) : ℕ :=
  if hne : (treeChildren hT r₀ x).Nonempty then
    (∑ v ∈ (treeChildren hT r₀ x).attach,
      (treeLoss hT r₀ v.1 + 2 ^ (treeHeight hT r₀ v.1 + 1) - 1)) -
      (2 ^ (treeHeight hT r₀ x) - 1)
  else 0
termination_by (treeSub hT r₀ x).card
decreasing_by exact card_treeSub_lt hT v.2

private lemma treeLoss_of_empty {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ x : V)
    (h : treeChildren hT r₀ x = ∅) : treeLoss hT r₀ x = 0 := by
  rw [treeLoss]
  have hnot : ¬ (treeChildren hT r₀ x).Nonempty := by simp [h]
  rw [dif_neg hnot]

private lemma treeLoss_eq_pref {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ x v₁ : V)
    (hv₁ : v₁ ∈ treeChildren hT r₀ x)
    (hh : treeHeight hT r₀ x = treeHeight hT r₀ v₁ + 1) :
    treeLoss hT r₀ x =
      treeLoss hT r₀ v₁ +
        ∑ v ∈ (treeChildren hT r₀ x).erase v₁,
          (treeLoss hT r₀ v + (2 ^ (treeHeight hT r₀ v + 1) - 1)) := by
  have hne : (treeChildren hT r₀ x).Nonempty := ⟨v₁, hv₁⟩
  rw [treeLoss, dif_pos hne]
  have hsum : ∑ v ∈ (treeChildren hT r₀ x).attach,
        (treeLoss hT r₀ v.1 + 2 ^ (treeHeight hT r₀ v.1 + 1) - 1) =
      ∑ v ∈ treeChildren hT r₀ x,
        (treeLoss hT r₀ v + (2 ^ (treeHeight hT r₀ v + 1) - 1)) := by
    rw [Finset.sum_attach (treeChildren hT r₀ x)
      (fun v => treeLoss hT r₀ v + 2 ^ (treeHeight hT r₀ v + 1) - 1)]
    apply Finset.sum_congr rfl
    intro v _
    have hpow : 1 ≤ 2 ^ (treeHeight hT r₀ v + 1) := Nat.one_le_two_pow
    omega
  rw [hsum, ← Finset.add_sum_erase _ _ hv₁, hh]
  omega

private lemma exists_treeBadCfg {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ x : V) :
    ∀ k : ℕ, ∃ c : V → ℕ,
      (∀ u ∉ treeSub hT r₀ x, c u = 0) ∧
      (∑ u ∈ treeSub hT r₀ x, c u) + 1 = (k + 1) * 2 ^ (treeHeight hT r₀ x) + treeLoss hT r₀ x ∧
      treeCap hT r₀ c x = k := by
  intro k
  by_cases hne : (treeChildren hT r₀ x).Nonempty
  · obtain ⟨v₁, hv₁, hh₁, _⟩ := exists_pref_child hT r₀ x hne
    have hlt₁ := card_treeSub_lt hT hv₁
    obtain ⟨c₁, hout₁, hsum₁, hcap₁⟩ := exists_treeBadCfg hT r₀ v₁ (2 * k + 1)
    have hoth : ∀ v ∈ (treeChildren hT r₀ x).erase v₁,
        ∃ cv : V → ℕ,
          (∀ u ∉ treeSub hT r₀ v, cv u = 0) ∧
          (∑ u ∈ treeSub hT r₀ v, cv u) + 1 = 2 * 2 ^ (treeHeight hT r₀ v) + treeLoss hT r₀ v ∧
          treeCap hT r₀ cv v = 1 := by
      intro v hv
      have hv_ch := (Finset.mem_erase.mp hv).2
      have := card_treeSub_lt hT hv_ch
      exact exists_treeBadCfg hT r₀ v 1
    choose f hf_out hf_sum hf_cap using hoth
    let c : V → ℕ := fun u =>
      if u ∈ treeSub hT r₀ v₁ then c₁ u
      else ∑ v ∈ ((treeChildren hT r₀ x).erase v₁).attach, f v.1 v.2 u
    have hc_on_v₁ : ∀ u ∈ treeSub hT r₀ v₁, c u = c₁ u := fun u hu => by simp [c, hu]
    have hc_on_oth : ∀ v (hv : v ∈ (treeChildren hT r₀ x).erase v₁),
        ∀ u ∈ treeSub hT r₀ v, c u = f v hv u := by
      intro v hv u hu
      have hne_v : v ≠ v₁ := (Finset.mem_erase.mp hv).1
      have hv_ch : v ∈ treeChildren hT r₀ x := (Finset.mem_erase.mp hv).2
      have hnot₁ : u ∉ treeSub hT r₀ v₁ := fun h1 =>
        Finset.disjoint_left.mp (treeSub_children_disjoint hT hv_ch hv₁ hne_v) hu h1
      simp only [c, if_neg hnot₁]
      rw [Finset.sum_eq_single ⟨v, hv⟩]
      · intro ⟨w, hw⟩ _ hne_w
        have hwv : w ≠ v := fun h => hne_w (Subtype.ext h)
        have hnotw : u ∉ treeSub hT r₀ w := fun huw =>
          Finset.disjoint_left.mp (treeSub_children_disjoint hT hv_ch
            (Finset.mem_erase.mp hw).2 hwv.symm) hu huw
        exact hf_out w hw u hnotw
      · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
    have hc_x : c x = 0 := by
      have hnot₁ : x ∉ treeSub hT r₀ v₁ := not_mem_treeSub_child hT hv₁
      simp only [c, if_neg hnot₁]
      apply Finset.sum_eq_zero
      intro ⟨w, hw⟩ _
      exact hf_out w hw x (not_mem_treeSub_child hT (Finset.mem_erase.mp hw).2)
    refine ⟨c, ?_, ?_, ?_⟩
    · intro u hu
      have hnot₁ : u ∉ treeSub hT r₀ v₁ := fun h1 => hu (treeSub_child_subset hT hv₁ h1)
      simp only [c, if_neg hnot₁]
      apply Finset.sum_eq_zero
      intro ⟨w, hw⟩ _
      exact hf_out w hw u (fun h => hu (treeSub_child_subset hT (Finset.mem_erase.mp hw).2 h))
    · rw [sum_treeSub hT r₀ x c, hc_x, zero_add, ← Finset.add_sum_erase _ _ hv₁]
      have hc₁_eq : ∑ u ∈ treeSub hT r₀ v₁, c u = ∑ u ∈ treeSub hT r₀ v₁, c₁ u :=
        Finset.sum_congr rfl (fun u hu => hc_on_v₁ u hu)
      rw [hc₁_eq]
      have hsum_oth : ∑ v ∈ (treeChildren hT r₀ x).erase v₁, ∑ u ∈ treeSub hT r₀ v, c u =
          ∑ v ∈ (treeChildren hT r₀ x).erase v₁,
            (treeLoss hT r₀ v + (2 ^ (treeHeight hT r₀ v + 1) - 1)) := by
        rw [← Finset.sum_attach ((treeChildren hT r₀ x).erase v₁)]
        rw [← Finset.sum_attach ((treeChildren hT r₀ x).erase v₁)]
        apply Finset.sum_congr rfl
        intro ⟨v, hv⟩ _
        dsimp only
        have hfv_eq : ∑ u ∈ treeSub hT r₀ v, c u = ∑ u ∈ treeSub hT r₀ v, f v hv u :=
          Finset.sum_congr rfl (fun u hu => hc_on_oth v hv u hu)
        rw [hfv_eq]
        have hv_s := hf_sum v hv
        have hpow : 2 ^ (treeHeight hT r₀ v + 1) = 2 * 2 ^ (treeHeight hT r₀ v) := by
          rw [pow_succ']
        rw [hpow]
        have hpos : 1 ≤ 2 ^ (treeHeight hT r₀ v) := Nat.one_le_two_pow
        omega
      rw [hsum_oth, treeLoss_eq_pref hT r₀ x v₁ hv₁ hh₁, hh₁]
      have hpow₁ : 2 ^ (treeHeight hT r₀ v₁ + 1) = 2 * 2 ^ (treeHeight hT r₀ v₁) := by
        rw [pow_succ']
      rw [hpow₁]
      have hmul : (k + 1) * (2 * 2 ^ treeHeight hT r₀ v₁) =
          (2 * k + 1 + 1) * 2 ^ treeHeight hT r₀ v₁ := by ring
      rw [hmul]
      omega
    · rw [treeCap_eq, hc_x, zero_add, ← Finset.add_sum_erase _ _ hv₁]
      rw [treeCap_congr_on_sub hT r₀ v₁ hc_on_v₁, hcap₁]
      have hzero : ∑ v ∈ (treeChildren hT r₀ x).erase v₁, treeCap hT r₀ c v / 2 = 0 := by
        rw [← Finset.sum_attach ((treeChildren hT r₀ x).erase v₁)]
        apply Finset.sum_eq_zero
        intro ⟨v, hv⟩ _
        rw [treeCap_congr_on_sub hT r₀ v (hc_on_oth v hv), hf_cap v hv]
        norm_num
      rw [hzero]
      omega
  · have hemp : treeChildren hT r₀ x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    let c : V → ℕ := fun u => if u = x then k else 0
    have hsub_eq : treeSub hT r₀ x = {x} := by
      rw [treeSub_eq_insert_biUnion, hemp]; simp
    refine ⟨c, ?_, ?_, ?_⟩
    · intro u hu
      have hux : u ≠ x := fun h => hu (h ▸ self_mem_treeSub hT r₀ x)
      simp [c, hux]
    · rw [hsub_eq, Finset.sum_singleton, treeHeight_of_empty hT r₀ x hemp,
        treeLoss_of_empty hT r₀ x hemp]
      simp [c]
    · rw [treeCap_eq, hemp]
      simp [c]
termination_by (treeSub hT r₀ x).card

private lemma tree_formula_le_pebblingNumber {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V) :
    2 ^ (treeHeight hT r₀ r₀) + treeLoss hT r₀ r₀ ≤ pebblingNumber T := by
  by_contra hlt
  have hle : pebblingNumber T ≤ 2 ^ (treeHeight hT r₀ r₀) + treeLoss hT r₀ r₀ - 1 := by omega
  obtain ⟨c, _, hsum, hcap⟩ := exists_treeBadCfg hT r₀ r₀ 0
  rw [treeSub_root_eq_univ] at hsum
  have hsum' : ∑ u : V, c u = 2 ^ (treeHeight hT r₀ r₀) + treeLoss hT r₀ r₀ - 1 := by omega
  have hsolv : SolvableK T c r₀ 1 := solvableK_one_of_ge hT.connected (by omega)
  obtain ⟨c', hreach, hr⟩ := hsolv
  have hmono := treeCap_monotone hT r₀ hreach
  have hcr_le : c' r₀ ≤ treeCap hT r₀ c' r₀ := by rw [treeCap_eq]; omega
  omega

private lemma treeCap_bound_sum_add_supp {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V) (c : V → ℕ) (x : V) :
    ∀ k : ℕ, treeCap hT r₀ c x ≤ k →
      (∑ u ∈ treeSub hT r₀ x, c u) + ((treeSub hT r₀ x).filter (fun u => 0 < c u)).card ≤
        (k + 1) * 2 ^ (treeHeight hT r₀ x) + 2 * treeLoss hT r₀ x := by
  intro k hcap
  by_cases hne : (treeChildren hT r₀ x).Nonempty
  · obtain ⟨v₁, hv₁, hh₁, hmax⟩ := exists_pref_child hT r₀ x hne
    rw [treeCap_eq] at hcap
    have hsum_val : ∑ u ∈ treeSub hT r₀ x, c u =
        c x + ∑ v ∈ treeChildren hT r₀ x, ∑ u ∈ treeSub hT r₀ v, c u :=
      sum_treeSub hT r₀ x c
    have hsupp_val : ((treeSub hT r₀ x).filter (fun u => 0 < c u)).card =
        (if 0 < c x then 1 else 0) +
        ∑ v ∈ treeChildren hT r₀ x, ((treeSub hT r₀ v).filter (fun u => 0 < c u)).card := by
      have h1 : ∀ S : Finset V, (S.filter (fun u => 0 < c u)).card =
          ∑ u ∈ S, (if 0 < c u then 1 else 0) := fun S => by simp [Finset.sum_boole]
      rw [h1, sum_treeSub hT r₀ x (fun u => if 0 < c u then 1 else 0)]
      congr 1
      exact Finset.sum_congr rfl (fun v _ => (h1 _).symm)
    rw [hsum_val, hsupp_val]
    have hih : ∀ v ∈ treeChildren hT r₀ x,
        (∑ u ∈ treeSub hT r₀ v, c u) + ((treeSub hT r₀ v).filter (fun u => 0 < c u)).card ≤
          (treeCap hT r₀ c v / 2 + 1) * 2 ^ (treeHeight hT r₀ v + 1) + 2 * treeLoss hT r₀ v := by
      intro v hv
      have := card_treeSub_lt hT hv
      have hb := treeCap_bound_sum_add_supp hT r₀ c v (2 * (treeCap hT r₀ c v / 2) + 1) (by omega)
      have hpow : 2 ^ (treeHeight hT r₀ v + 1) = 2 * 2 ^ (treeHeight hT r₀ v) := by rw [pow_succ']
      have heq : (2 * (treeCap hT r₀ c v / 2) + 1 + 1) * 2 ^ (treeHeight hT r₀ v) =
          (treeCap hT r₀ c v / 2 + 1) * 2 ^ (treeHeight hT r₀ v + 1) := by rw [hpow]; ring
      omega
    have hsum_all := Finset.sum_le_sum hih
    rw [Finset.sum_add_distrib] at hsum_all
    have hcx : c x + (if 0 < c x then 1 else 0) ≤ c x * 2 ^ (treeHeight hT r₀ x) := by
      have hpow : 2 ≤ 2 ^ (treeHeight hT r₀ x) := by
        rw [hh₁, pow_succ']; have : 1 ≤ 2 ^ treeHeight hT r₀ v₁ := Nat.one_le_two_pow; omega
      split_ifs with hpos
      · have : c x * 2 ≤ c x * 2 ^ (treeHeight hT r₀ x) := Nat.mul_le_mul_left (c x) hpow
        omega
      · simp [show c x = 0 by omega]
    have hsum_k : ∑ v ∈ treeChildren hT r₀ x,
          (treeCap hT r₀ c v / 2) * 2 ^ (treeHeight hT r₀ v + 1) ≤
        (∑ v ∈ treeChildren hT r₀ x, treeCap hT r₀ c v / 2) * 2 ^ (treeHeight hT r₀ x) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro v hv
      apply Nat.mul_le_mul_left
      rw [hh₁]
      exact Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (hmax v hv) 1)
    have hsum_split : ∑ v ∈ treeChildren hT r₀ x,
          ((treeCap hT r₀ c v / 2 + 1) * 2 ^ (treeHeight hT r₀ v + 1) + 2 * treeLoss hT r₀ v) =
        (∑ v ∈ treeChildren hT r₀ x, (treeCap hT r₀ c v / 2) * 2 ^ (treeHeight hT r₀ v + 1)) +
        ∑ v ∈ treeChildren hT r₀ x, (2 ^ (treeHeight hT r₀ v + 1) + 2 * treeLoss hT r₀ v) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [hsum_split] at hsum_all
    have hrest : ∑ v ∈ treeChildren hT r₀ x, (2 ^ (treeHeight hT r₀ v + 1) + 2 * treeLoss hT r₀ v) ≤
        2 ^ (treeHeight hT r₀ x) + 2 * treeLoss hT r₀ x := by
      rw [← Finset.add_sum_erase _ _ hv₁, treeLoss_eq_pref hT r₀ x v₁ hv₁ hh₁, hh₁]
      rw [mul_add, Finset.mul_sum]
      have hoth : ∑ v ∈ (treeChildren hT r₀ x).erase v₁,
            (2 ^ (treeHeight hT r₀ v + 1) + 2 * treeLoss hT r₀ v) ≤
          ∑ v ∈ (treeChildren hT r₀ x).erase v₁,
            2 * (treeLoss hT r₀ v + (2 ^ (treeHeight hT r₀ v + 1) - 1)) := by
        apply Finset.sum_le_sum
        intro v _
        have hpow : 2 ≤ 2 ^ (treeHeight hT r₀ v + 1) := by
          rw [pow_succ']; have : 1 ≤ 2 ^ treeHeight hT r₀ v := Nat.one_le_two_pow; omega
        omega
      omega
    have hmul_k : (c x + ∑ v ∈ treeChildren hT r₀ x, treeCap hT r₀ c v / 2) *
          2 ^ (treeHeight hT r₀ x) ≤ k * 2 ^ (treeHeight hT r₀ x) :=
      Nat.mul_le_mul_right _ hcap
    rw [add_mul] at hmul_k
    have hmul_k1 : (k + 1) * 2 ^ (treeHeight hT r₀ x) =
        k * 2 ^ (treeHeight hT r₀ x) + 2 ^ (treeHeight hT r₀ x) := by ring
    omega
  · have hemp : treeChildren hT r₀ x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hsub_eq : treeSub hT r₀ x = {x} := by
      rw [treeSub_eq_insert_biUnion, hemp]; simp
    rw [treeCap_eq, hemp, Finset.sum_empty, add_zero] at hcap
    rw [hsub_eq, Finset.sum_singleton, treeHeight_of_empty hT r₀ x hemp,
      treeLoss_of_empty hT r₀ x hemp]
    have hcard : ({x} : Finset V).filter (fun u => 0 < c u) ⊆ {x} := Finset.filter_subset _ _
    have hc_le : (({x} : Finset V).filter (fun u => 0 < c u)).card ≤ 1 := by
      simpa using Finset.card_le_card hcard
    omega
termination_by (treeSub hT r₀ x).card

private lemma tree_hasTwoPebbling {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) : HasTwoPebbling T := by
  intro c r₀ hbound
  have hcap2 : 2 ≤ treeCap hT r₀ c r₀ := by
    by_contra hlt
    have hle1 : treeCap hT r₀ c r₀ ≤ 1 := by omega
    have hb := treeCap_bound_sum_add_supp hT r₀ c r₀ 1 hle1
    rw [treeSub_root_eq_univ] at hb
    have hform := tree_formula_le_pebblingNumber hT r₀
    omega
  obtain ⟨c', hreach, hcr⟩ := treeCap_achievable hT r₀ c r₀
  exact ⟨c', moveIn_to_pebbleMove hreach, le_trans hcap2 hcr⟩

/-! ### Part 6: Moews's 1992 Tree-Product Theorem for `T □ H` with `HasTwoPebbling H` -/

private lemma fiber_lift_move {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {T : SimpleGraph V} {H : SimpleGraph W} (x : V) (S : Finset V) (hx : x ∈ S)
    {d d' : W → ℕ} (h : Relation.ReflTransGen (PebbleMove H) d d')
    (C : V × W → ℕ) (hagree : ∀ w : W, C (x, w) = d w) :
    ∃ C', Relation.ReflTransGen (MoveIn (T □ H) (S ×ˢ Finset.univ)) C C' ∧
      (∀ w : W, C' (x, w) = d' w) ∧ (∀ v w, v ≠ x → C' (v, w) = C (v, w)) := by
  induction h generalizing C with
  | refl => exact ⟨C, Relation.ReflTransGen.refl, hagree, fun _ _ _ => rfl⟩
  | @tail b e _ hstep ih =>
    obtain ⟨C₁, hreach₁, hfib₁, hoth₁⟩ := ih C hagree
    obtain ⟨w₁, w₂, hadj, hbw₁, rfl⟩ := hstep
    have hC₁w₁ : 2 ≤ C₁ (x, w₁) := by rw [hfib₁ w₁]; exact hbw₁
    let C₂ : V × W → ℕ :=
      Function.update (Function.update C₁ (x, w₁) (C₁ (x, w₁) - 2)) (x, w₂) (C₁ (x, w₂) + 1)
    have hstep' : MoveIn (T □ H) (S ×ˢ Finset.univ) C₁ C₂ :=
      ⟨(x, w₁), (x, w₂), Finset.mem_product.mpr ⟨hx, Finset.mem_univ w₁⟩,
        Finset.mem_product.mpr ⟨hx, Finset.mem_univ w₂⟩,
        SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hadj, rfl⟩), hC₁w₁, rfl⟩
    refine ⟨C₂, hreach₁.tail hstep', ?_, ?_⟩
    · intro w
      by_cases hw2 : w = w₂
      · subst w; simp [C₂, Function.update_self, hfib₁ w₂]
      · by_cases hw1 : w = w₁
        · subst w
          have hne : (x, w₁) ≠ (x, w₂) := fun h => H.ne_of_adj hadj (congrArg Prod.snd h)
          simp [C₂, Function.update_of_ne hne, Function.update_of_ne hw2, hfib₁ w₁]
        · have h1 : (x, w) ≠ (x, w₁) := fun h => hw1 (congrArg Prod.snd h)
          have h2 : (x, w) ≠ (x, w₂) := fun h => hw2 (congrArg Prod.snd h)
          simp [C₂, Function.update_of_ne h2, Function.update_of_ne h1,
            Function.update_of_ne hw2, Function.update_of_ne hw1, hfib₁ w]
    · intro v w hvx
      have h1 : (v, w) ≠ (x, w₁) := fun h => hvx (congrArg Prod.fst h)
      have h2 : (v, w) ≠ (x, w₂) := fun h => hvx (congrArg Prod.fst h)
      simp [C₂, Function.update_of_ne h2, Function.update_of_ne h1, hoth₁ v w hvx]

private lemma fiber_push_all_cols {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {T : SimpleGraph V} {H : SimpleGraph W} {S : Finset V} {v x : V}
    (hv : v ∈ S) (hx : x ∈ S) (hadj : T.Adj v x) (I : Finset W) (C : V × W → ℕ) :
    ∃ C', Relation.ReflTransGen (MoveIn (T □ H) (S ×ˢ Finset.univ)) C C' ∧
      (∀ w ∈ I, C' (x, w) = C (x, w) + C (v, w) / 2) ∧
      (∀ w ∉ I, C' (x, w) = C (x, w)) ∧
      (∀ u w, u ≠ v → u ≠ x → C' (u, w) = C (u, w)) := by
  induction I using Finset.induction_on generalizing C with
  | empty => exact ⟨C, Relation.ReflTransGen.refl, fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  | @insert w₀ s hw₀ ih =>
    have hstep_adj : (T □ H).Adj (v, w₀) (x, w₀) :=
      SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hadj, rfl⟩)
    obtain ⟨C₁, h₁, _, hC₁x, hoth₁⟩ := moveIn_step
      (Finset.mem_product.mpr ⟨hv, Finset.mem_univ w₀⟩)
      (Finset.mem_product.mpr ⟨hx, Finset.mem_univ w₀⟩)
      hstep_adj (C (v, w₀) / 2) C (by omega)
    obtain ⟨C₂, h₂, hin₂, hout₂, hoth₂⟩ := ih C₁
    refine ⟨C₂, h₁.trans h₂, ?_, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with hww₀ | hws
      · subst w
        rw [hout₂ w₀ hw₀, hC₁x]
      · have hw_ne : w ≠ w₀ := fun h => hw₀ (h ▸ hws)
        have h1 : (x, w) ≠ (v, w₀) := fun h => hw_ne (congrArg Prod.snd h)
        have h2 : (x, w) ≠ (x, w₀) := fun h => hw_ne (congrArg Prod.snd h)
        have h3 : (v, w) ≠ (v, w₀) := fun h => hw_ne (congrArg Prod.snd h)
        have h4 : (v, w) ≠ (x, w₀) := fun h => hw_ne (congrArg Prod.snd h)
        rw [hin₂ w hws, hoth₁ (x, w) h1 h2, hoth₁ (v, w) h3 h4]
    · intro w hw
      have hw_ne : w ≠ w₀ := fun h => hw (h ▸ Finset.mem_insert_self w₀ s)
      have hws : w ∉ s := fun h => hw (Finset.mem_insert_of_mem h)
      have h1 : (x, w) ≠ (v, w₀) := fun h => hw_ne (congrArg Prod.snd h)
      have h2 : (x, w) ≠ (x, w₀) := fun h => hw_ne (congrArg Prod.snd h)
      rw [hout₂ w hws, hoth₁ (x, w) h1 h2]
    · intro u w huv hux
      have h1 : (u, w) ≠ (v, w₀) := fun h => huv (congrArg Prod.fst h)
      have h2 : (u, w) ≠ (x, w₀) := fun h => hux (congrArg Prod.fst h)
      rw [hoth₂ u w huv hux, hoth₁ (u, w) h1 h2]

private lemma push_children_fibers {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {T : SimpleGraph V} {H : SimpleGraph W} {S : Finset V} {x : V} (hx : x ∈ S)
    (I : Finset V) (hI_sub : I ⊆ S) (hx_not : x ∉ I)
    (hadj : ∀ v ∈ I, T.Adj v x) (C : V × W → ℕ) :
    ∃ C', Relation.ReflTransGen (MoveIn (T □ H) (S ×ˢ Finset.univ)) C C' ∧
      ∑ w : W, C' (x, w) = (∑ w : W, C (x, w)) + ∑ v ∈ I, ∑ w : W, C (v, w) / 2 := by
  induction I using Finset.induction_on generalizing C with
  | empty => exact ⟨C, Relation.ReflTransGen.refl, by simp⟩
  | @insert v₀ s hv₀ ih =>
    have hv₀_in : v₀ ∈ S := hI_sub (Finset.mem_insert_self v₀ s)
    obtain ⟨C₁, h₁, hin₁, _, hoth₁⟩ := fiber_push_all_cols hv₀_in hx
      (hadj v₀ (Finset.mem_insert_self v₀ s)) Finset.univ C
    obtain ⟨C₂, h₂, hsum₂⟩ := ih
      (fun v hv => hI_sub (Finset.mem_insert_of_mem hv))
      (fun h => hx_not (Finset.mem_insert_of_mem h))
      (fun v hv => hadj v (Finset.mem_insert_of_mem hv))
      C₁
    refine ⟨C₂, h₁.trans h₂, ?_⟩
    rw [hsum₂, Finset.sum_insert hv₀]
    have hC₁x : ∑ w : W, C₁ (x, w) = (∑ w : W, C (x, w)) + ∑ w : W, C (v₀, w) / 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun w _ => hin₁ w (Finset.mem_univ w))
    have hC₁s : ∑ v ∈ s, ∑ w : W, C₁ (v, w) / 2 = ∑ v ∈ s, ∑ w : W, C (v, w) / 2 := by
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro w _
      have hvv₀ : v ≠ v₀ := fun h => hv₀ (h ▸ hv)
      have hvx : v ≠ x := fun h => hx_not (Finset.mem_insert_of_mem (h ▸ hv))
      rw [hoth₁ v w hvv₀ hvx]
    rw [hC₁x, hC₁s]
    omega

private lemma fiber_div_sum_bound {W : Type} [Fintype W] (d : W → ℕ) :
    ∑ w : W, d w ≤
      ((∑ w : W, d w) + (Finset.univ.filter (fun w : W => 0 < d w)).card) / 2 +
      ∑ w : W, d w / 2 := by
  have h1 : ∀ w : W, d w ≤ 2 * (d w / 2) + (if 0 < d w then 1 else 0) := by
    intro w; split_ifs <;> omega
  have h2 := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => h1 w)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  have h3 : ∑ w : W, (if 0 < d w then 1 else 0) =
      (Finset.univ.filter (fun w : W => 0 < d w)).card := by
    simp [Finset.sum_boole]
  rw [h3] at h2
  omega

private def SolvableKIn {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (T : SimpleGraph V) (H : SimpleGraph W) (S : Finset V) (C : V × W → ℕ)
    (x : V) (w₀ : W) (k : ℕ) : Prop :=
  ∃ C', Relation.ReflTransGen (MoveIn (T □ H) (S ×ˢ Finset.univ)) C C' ∧ k ≤ C' (x, w₀)

private lemma moews_transfer {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V)
    {H : SimpleGraph W} (hH : H.Connected) (h2 : HasTwoPebbling H) (w₀ : W) (x : V) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (C : V × W → ℕ),
      SolvableKIn T H (treeSub hT r₀ x) C x w₀ (2 * k) ∨
      ∃ C', Relation.ReflTransGen (MoveIn (T □ H) (treeSub hT r₀ x ×ˢ Finset.univ)) C C' ∧
        ∑ u ∈ treeSub hT r₀ x, ∑ w : W, C (u, w) ≤
          (k * (2 ^ (treeHeight hT r₀ x + 1) - 1) + treeLoss hT r₀ x) * pebblingNumber H +
          ∑ w : W, C' (x, w) / 2 := by
  classical
  intro k hk C
  let h := pebblingNumber H
  by_cases hne : (treeChildren hT r₀ x).Nonempty
  · obtain ⟨v₁, hv₁, hh₁, hmax⟩ := exists_pref_child hT r₀ x hne
    -- For each child v, let j(v) be the largest j ≤ 2*k such that subTree v can put 2*j on (v, w₀)
    let S_j : V → Finset ℕ := fun v =>
      (Finset.range (2 * k + 1)).filter
        (fun j : ℕ => SolvableKIn T H (treeSub hT r₀ v) C v w₀ (2 * j))
    have hSj_ne : ∀ v : V, (S_j v).Nonempty := fun v =>
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        ⟨C, Relation.ReflTransGen.refl, Nat.zero_le _⟩⟩⟩
    let jOf : V → ℕ := fun v => (S_j v).max' (hSj_ne v)
    have hj_solv : ∀ v ∈ treeChildren hT r₀ x,
        SolvableKIn T H (treeSub hT r₀ v) C v w₀ (2 * jOf v) := by
      intro v _
      exact (Finset.mem_filter.mp (Finset.max'_mem (S_j v) (hSj_ne v))).2
    have hj_max : ∀ v ∈ treeChildren hT r₀ x, ∀ j ≤ 2 * k,
        SolvableKIn T H (treeSub hT r₀ v) C v w₀ (2 * j) → j ≤ jOf v := by
      intro v _ j hj hsolv
      exact Finset.le_max' (S_j v) j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsolv⟩)
    by_cases hsum_j : 2 * k ≤ ∑ v ∈ treeChildren hT r₀ x, jOf v
    · left
      choose f hf_reach hf_val using hj_solv
      let f' : V → V × W → ℕ := fun v => if hv : v ∈ treeChildren hT r₀ x then f v hv else C
      obtain ⟨C₁, hreach₁, hin₁, _⟩ := moveIn_compose_disjoint
        (treeChildren hT r₀ x)
        (fun v => treeSub hT r₀ v ×ˢ Finset.univ)
        (treeSub hT r₀ x ×ˢ Finset.univ)
        (fun v hv => Finset.product_subset_product_left (treeSub_child_subset hT hv))
        (fun v₁ hv₁ v₂ hv₂ hne => by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact Finset.disjoint_left.mp (treeSub_children_disjoint hT hv₁ hv₂ hne)
            (Finset.mem_product.mp hp1).1 (Finset.mem_product.mp hp2).1)
        C f' (fun v hv => by simp [f', hv]; exact hf_reach v hv)
      -- Push jOf v pebbles from (v, w₀) to (x, w₀) for each child v
      let I_pts : Finset (V × W) := (treeChildren hT r₀ x).image (fun v => (v, w₀))
      have hI_sub : I_pts ⊆ treeSub hT r₀ x ×ˢ Finset.univ := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
        exact Finset.mem_product.mpr
          ⟨treeSub_child_subset hT hv (self_mem_treeSub hT r₀ v), Finset.mem_univ w₀⟩
      have hx_not : (x, w₀) ∉ I_pts := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨v, hv, heq⟩
        have hvx : v = x := congrArg Prod.fst heq
        subst hvx
        exact (T.loopless.irrefl v) ((mem_treeChildren_iff hT r₀ v v).mp hv).1
      have hadj_pts : ∀ p ∈ I_pts, (T □ H).Adj p (x, w₀) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
        exact SimpleGraph.boxProd_adj.mpr (Or.inl ⟨((mem_treeChildren_iff hT r₀ x v).mp hv).1.symm, rfl⟩)
      have hk_pts : ∀ p ∈ I_pts, 2 * jOf p.1 ≤ C₁ p := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
        rw [hin₁ v hv (v, w₀) (Finset.mem_product.mpr ⟨self_mem_treeSub hT r₀ v, Finset.mem_univ w₀⟩)]
        simp only [f', hv, dite_true]
        exact hf_val v hv
      obtain ⟨C₂, hreach₂, hC₂x, _⟩ := moveIn_push_list
        (Finset.mem_product.mpr ⟨self_mem_treeSub hT r₀ x, Finset.mem_univ w₀⟩)
        I_pts hI_sub hx_not hadj_pts (fun p => jOf p.1) C₁ hk_pts
      refine ⟨C₂, hreach₁.trans hreach₂, ?_⟩
      have hsum_eq : ∑ p ∈ I_pts, jOf p.1 = ∑ v ∈ treeChildren hT r₀ x, jOf v := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact congrArg Prod.fst hab
      rw [hC₂x, hsum_eq]
      omega
    · -- Case B: ∑ jOf v ≤ 2*k - 1, so every child v fails 2*(jOf v + 1)
      have hsum_lt : ∑ v ∈ treeChildren hT r₀ x, jOf v ≤ 2 * k - 1 := by omega
      have hchild_tr : ∀ v ∈ treeChildren hT r₀ x,
          ∃ Cv, Relation.ReflTransGen (MoveIn (T □ H) (treeSub hT r₀ v ×ˢ Finset.univ)) C Cv ∧
            ∑ u ∈ treeSub hT r₀ v, ∑ w : W, C (u, w) ≤
              ((jOf v + 1) * (2 ^ (treeHeight hT r₀ v + 1) - 1) + treeLoss hT r₀ v) * h +
              ∑ w : W, Cv (v, w) / 2 := by
        intro v hv
        have hj_lt : jOf v + 1 ≤ 2 * k := by
          have hv_le : jOf v ≤ ∑ u ∈ treeChildren hT r₀ x, jOf u :=
            Finset.single_le_sum (f := jOf) (fun _ _ => Nat.zero_le _) hv
          omega
        have hnot_s : ¬ SolvableKIn T H (treeSub hT r₀ v) C v w₀ (2 * (jOf v + 1)) := fun hs => by
          have := hj_max v hv (jOf v + 1) hj_lt hs
          omega
        have := card_treeSub_lt hT hv
        rcases moews_transfer hT r₀ hH h2 w₀ v (jOf v + 1) (by omega) C with hs | htr
        · exact absurd hs hnot_s
        · exact htr
      choose f hf_reach hf_bound using hchild_tr
      let f' : V → V × W → ℕ := fun v => if hv : v ∈ treeChildren hT r₀ x then f v hv else C
      obtain ⟨C₁, hreach₁, hin₁, hout₁⟩ := moveIn_compose_disjoint
        (treeChildren hT r₀ x)
        (fun v => treeSub hT r₀ v ×ˢ Finset.univ)
        (treeSub hT r₀ x ×ˢ Finset.univ)
        (fun v hv => Finset.product_subset_product_left (treeSub_child_subset hT hv))
        (fun v₁ hv₁ v₂ hv₂ hne => by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact Finset.disjoint_left.mp (treeSub_children_disjoint hT hv₁ hv₂ hne)
            (Finset.mem_product.mp hp1).1 (Finset.mem_product.mp hp2).1)
        C f' (fun v hv => by simp [f', hv]; exact hf_reach v hv)
      have hch_sub : treeChildren hT r₀ x ⊆ treeSub hT r₀ x :=
        fun v hv => treeSub_child_subset hT hv (self_mem_treeSub hT r₀ v)
      have hx_not_ch : x ∉ treeChildren hT r₀ x := fun hx =>
        (T.loopless.irrefl x) ((mem_treeChildren_iff hT r₀ x x).mp hx).1
      obtain ⟨C₂, hreach₂, hC₂_sum⟩ := push_children_fibers (H := H) (self_mem_treeSub hT r₀ x)
        (treeChildren hT r₀ x) hch_sub hx_not_ch
        (fun v hv => ((mem_treeChildren_iff hT r₀ x v).mp hv).1.symm) C₁
      have hC₁x : ∀ w : W, C₁ (x, w) = C (x, w) := by
        intro w
        apply hout₁ (x, w)
        intro v hv hmem
        exact not_mem_treeSub_child hT hv (Finset.mem_product.mp hmem).1
      have hC₁v : ∀ v (hv : v ∈ treeChildren hT r₀ x), ∀ w : W, C₁ (v, w) = f v hv (v, w) := by
        intro v hv w
        rw [hin₁ v hv (v, w) (Finset.mem_product.mpr ⟨self_mem_treeSub hT r₀ v, Finset.mem_univ w⟩)]
        simp [f', hv]
      -- Compute total loss across all children
      have hchildren_loss :
          ∑ v ∈ treeChildren hT r₀ x,
            ((jOf v + 1) * (2 ^ (treeHeight hT r₀ v + 1) - 1) + treeLoss hT r₀ v) ≤
          2 * k * (2 ^ (treeHeight hT r₀ x) - 1) + treeLoss hT r₀ x := by
        have hsplit : ∑ v ∈ treeChildren hT r₀ x,
              ((jOf v + 1) * (2 ^ (treeHeight hT r₀ v + 1) - 1) + treeLoss hT r₀ v) =
            (∑ v ∈ treeChildren hT r₀ x, jOf v * (2 ^ (treeHeight hT r₀ v + 1) - 1)) +
            ∑ v ∈ treeChildren hT r₀ x, (treeLoss hT r₀ v + (2 ^ (treeHeight hT r₀ v + 1) - 1)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro v _
          ring
        rw [hsplit]
        have hj_bound : ∑ v ∈ treeChildren hT r₀ x, jOf v * (2 ^ (treeHeight hT r₀ v + 1) - 1) ≤
            (2 * k - 1) * (2 ^ (treeHeight hT r₀ x) - 1) := by
          calc ∑ v ∈ treeChildren hT r₀ x, jOf v * (2 ^ (treeHeight hT r₀ v + 1) - 1)
              ≤ ∑ v ∈ treeChildren hT r₀ x, jOf v * (2 ^ (treeHeight hT r₀ x) - 1) := by
                apply Finset.sum_le_sum
                intro v hv
                apply Nat.mul_le_mul_left
                rw [hh₁]
                have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.add_le_add_right (hmax v hv) 1)
                omega
            _ = (∑ v ∈ treeChildren hT r₀ x, jOf v) * (2 ^ (treeHeight hT r₀ x) - 1) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ (2 * k - 1) * (2 ^ (treeHeight hT r₀ x) - 1) :=
                Nat.mul_le_mul_right _ hsum_lt
        have hrest_eq : ∑ v ∈ treeChildren hT r₀ x,
              (treeLoss hT r₀ v + (2 ^ (treeHeight hT r₀ v + 1) - 1)) =
            (2 ^ (treeHeight hT r₀ x) - 1) + treeLoss hT r₀ x := by
          rw [← Finset.add_sum_erase _ _ hv₁, treeLoss_eq_pref hT r₀ x v₁ hv₁ hh₁, hh₁]
          omega
        rw [hrest_eq]
        have hmul_eq : (2 * k - 1) * (2 ^ (treeHeight hT r₀ x) - 1) +
              (2 ^ (treeHeight hT r₀ x) - 1) =
            2 * k * (2 ^ (treeHeight hT r₀ x) - 1) := by
          have : 2 * k = (2 * k - 1) + 1 := by omega
          conv_rhs => rw [this, add_mul, one_mul]
        omega
      have htotal_C2 : ∑ u ∈ treeSub hT r₀ x, ∑ w : W, C (u, w) ≤
          (2 * k * (2 ^ (treeHeight hT r₀ x) - 1) + treeLoss hT r₀ x) * h +
          ∑ w : W, C₂ (x, w) := by
        rw [sum_treeSub hT r₀ x (fun u => ∑ w : W, C (u, w)), hC₂_sum]
        have h1 : ∑ w : W, C₁ (x, w) = ∑ w : W, C (x, w) :=
          Finset.sum_congr rfl (fun w _ => hC₁x w)
        rw [h1]
        have h2 : ∑ v ∈ treeChildren hT r₀ x, ∑ u ∈ treeSub hT r₀ v, ∑ w : W, C (u, w) ≤
            (∑ v ∈ treeChildren hT r₀ x,
              ((jOf v + 1) * (2 ^ (treeHeight hT r₀ v + 1) - 1) + treeLoss hT r₀ v)) * h +
            ∑ v ∈ treeChildren hT r₀ x, ∑ w : W, C₁ (v, w) / 2 := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          rw [← Finset.sum_attach (treeChildren hT r₀ x)]
          rw [← Finset.sum_attach (treeChildren hT r₀ x)]
          apply Finset.sum_le_sum
          intro ⟨v, hv⟩ _
          have hb := hf_bound v hv
          have hfv : ∑ w : W, C₁ (v, w) / 2 = ∑ w : W, f v hv (v, w) / 2 :=
            Finset.sum_congr rfl (fun w _ => by rw [hC₁v v hv w])
          rw [hfv]
          exact hb
        have h3 := Nat.mul_le_mul_right h hchildren_loss
        omega
      -- Now inspect the fiber {x} × W of C₂
      let d : W → ℕ := fun w => C₂ (x, w)
      by_cases hfib : 2 * k * h + 1 ≤
          (∑ w : W, d w) + (Finset.univ.filter (fun w : W => 0 < d w)).card
      · left
        obtain ⟨d', hd_reach, hd_val⟩ := solvableK_of_hasTwoPebbling hH h2 (2 * k) (by omega) d w₀ hfib
        obtain ⟨C₃, hreach₃, hC₃_fib, _⟩ :=
          fiber_lift_move x (treeSub hT r₀ x) (self_mem_treeSub hT r₀ x) hd_reach C₂ (fun _ => rfl)
        exact ⟨C₃, (hreach₁.trans hreach₂).trans hreach₃, by rw [hC₃_fib w₀]; exact hd_val⟩
      · right
        have hfib_le : (∑ w : W, d w) + (Finset.univ.filter (fun w : W => 0 < d w)).card ≤
            2 * (k * h) := by
          have : 2 * k * h = 2 * (k * h) := by ring
          omega
        have hdiv := fiber_div_sum_bound d
        have hhalf : ((∑ w : W, d w) + (Finset.univ.filter (fun w : W => 0 < d w)).card) / 2 ≤
            k * h := by omega
        refine ⟨C₂, hreach₁.trans hreach₂, ?_⟩
        have hpow : 2 ^ (treeHeight hT r₀ x + 1) = 2 * 2 ^ (treeHeight hT r₀ x) := by rw [pow_succ']
        have hpos : 1 ≤ 2 ^ (treeHeight hT r₀ x) := Nat.one_le_two_pow
        have halg : (2 * k * (2 ^ (treeHeight hT r₀ x) - 1) + treeLoss hT r₀ x) * h + k * h =
            (k * (2 ^ (treeHeight hT r₀ x + 1) - 1) + treeLoss hT r₀ x) * h := by
          rw [hpow]
          have h1 : 2 * k * (2 ^ (treeHeight hT r₀ x) - 1) + k =
              k * (2 * 2 ^ (treeHeight hT r₀ x) - 1) := by
            zify [hpos, show 1 ≤ 2 * 2 ^ (treeHeight hT r₀ x) by omega]
            ring
          calc (2 * k * (2 ^ (treeHeight hT r₀ x) - 1) + treeLoss hT r₀ x) * h + k * h
              = (2 * k * (2 ^ (treeHeight hT r₀ x) - 1) + k + treeLoss hT r₀ x) * h := by ring
            _ = (k * (2 * 2 ^ (treeHeight hT r₀ x) - 1) + treeLoss hT r₀ x) * h := by rw [h1]
        dsimp only [h, d] at htotal_C2 hdiv hhalf halg
        omega
  · -- Base case: x has no children (treeSub x = {x}, treeHeight = 0, treeLoss = 0)
    have hemp : treeChildren hT r₀ x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hsub_eq : treeSub hT r₀ x = {x} := by
      rw [treeSub_eq_insert_biUnion, hemp]; simp
    let d : W → ℕ := fun w => C (x, w)
    by_cases hfib : 2 * k * h + 1 ≤
        (∑ w : W, d w) + (Finset.univ.filter (fun w : W => 0 < d w)).card
    · left
      obtain ⟨d', hd_reach, hd_val⟩ := solvableK_of_hasTwoPebbling hH h2 (2 * k) (by omega) d w₀ hfib
      obtain ⟨C', hreach', hC'_fib, _⟩ :=
        fiber_lift_move x (treeSub hT r₀ x) (self_mem_treeSub hT r₀ x) hd_reach C (fun _ => rfl)
      exact ⟨C', hreach', by rw [hC'_fib w₀]; exact hd_val⟩
    · right
      have hfib_le : (∑ w : W, d w) + (Finset.univ.filter (fun w : W => 0 < d w)).card ≤
          2 * (k * h) := by
        have : 2 * k * h = 2 * (k * h) := by ring
        omega
      have hdiv := fiber_div_sum_bound d
      have hhalf : ((∑ w : W, d w) + (Finset.univ.filter (fun w : W => 0 < d w)).card) / 2 ≤
          k * h := by omega
      refine ⟨C, Relation.ReflTransGen.refl, ?_⟩
      rw [hsub_eq, Finset.sum_singleton, treeHeight_of_empty hT r₀ x hemp,
        treeLoss_of_empty hT r₀ x hemp]
      dsimp only [h, d] at hdiv hhalf
      simp only [zero_add, pow_one, Nat.reduceSub, mul_one, add_zero]
      omega
termination_by (treeSub hT r₀ x).card

private lemma moews_root_solvable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V)
    {H : SimpleGraph W} (hH : H.Connected) (h2 : HasTwoPebbling H) (w₀ : W)
    (C : V × W → ℕ)
    (hsum : (2 ^ (treeHeight hT r₀ r₀) + treeLoss hT r₀ r₀) * pebblingNumber H ≤
      ∑ p : V × W, C p) :
    SolvableK (T □ H) C (r₀, w₀) 1 := by
  classical
  let h := pebblingNumber H
  have hsum_split : ∑ u ∈ treeSub hT r₀ r₀, ∑ w : W, C (u, w) = ∑ p : V × W, C p := by
    rw [treeSub_root_eq_univ, Fintype.sum_prod_type]
  by_cases hne : (treeChildren hT r₀ r₀).Nonempty
  · obtain ⟨v₁, hv₁, hh₁, hmax⟩ := exists_pref_child hT r₀ r₀ hne
    by_cases hex : ∃ v ∈ treeChildren hT r₀ r₀,
        SolvableKIn T H (treeSub hT r₀ v) C v w₀ 2
    · obtain ⟨v, hv, C₁, hreach₁, hC₁v⟩ := hex
      have hstep_adj : (T □ H).Adj (v, w₀) (r₀, w₀) :=
        SimpleGraph.boxProd_adj.mpr (Or.inl ⟨((mem_treeChildren_iff hT r₀ r₀ v).mp hv).1.symm, rfl⟩)
      obtain ⟨C₂, hreach₂, _, hC₂r, _⟩ := pebble_moves_step hstep_adj 1 C₁ (by omega)
      exact ⟨C₂, (moveIn_to_pebbleMove hreach₁).trans hreach₂, by omega⟩
    · have hchild_tr : ∀ v ∈ treeChildren hT r₀ r₀,
          ∃ Cv, Relation.ReflTransGen (MoveIn (T □ H) (treeSub hT r₀ v ×ˢ Finset.univ)) C Cv ∧
            ∑ u ∈ treeSub hT r₀ v, ∑ w : W, C (u, w) ≤
              ((2 ^ (treeHeight hT r₀ v + 1) - 1) + treeLoss hT r₀ v) * h +
              ∑ w : W, Cv (v, w) / 2 := by
        intro v hv
        rcases moews_transfer hT r₀ hH h2 w₀ v 1 (by omega) C with hs | htr
        · exact absurd ⟨v, hv, by simpa using hs⟩ hex
        · simpa [one_mul] using htr
      choose f hf_reach hf_bound using hchild_tr
      let f' : V → V × W → ℕ := fun v => if hv : v ∈ treeChildren hT r₀ r₀ then f v hv else C
      obtain ⟨C₁, hreach₁, hin₁, hout₁⟩ := moveIn_compose_disjoint
        (treeChildren hT r₀ r₀)
        (fun v => treeSub hT r₀ v ×ˢ Finset.univ)
        (treeSub hT r₀ r₀ ×ˢ Finset.univ)
        (fun v hv => Finset.product_subset_product_left (treeSub_child_subset hT hv))
        (fun v₁ hv₁ v₂ hv₂ hne => by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact Finset.disjoint_left.mp (treeSub_children_disjoint hT hv₁ hv₂ hne)
            (Finset.mem_product.mp hp1).1 (Finset.mem_product.mp hp2).1)
        C f' (fun v hv => by simp [f', hv]; exact hf_reach v hv)
      have hch_sub : treeChildren hT r₀ r₀ ⊆ treeSub hT r₀ r₀ :=
        fun v hv => treeSub_child_subset hT hv (self_mem_treeSub hT r₀ v)
      have hr₀_not_ch : r₀ ∉ treeChildren hT r₀ r₀ := fun hx =>
        (T.loopless.irrefl r₀) ((mem_treeChildren_iff hT r₀ r₀ r₀).mp hx).1
      obtain ⟨C₂, hreach₂, hC₂_sum⟩ := push_children_fibers (self_mem_treeSub hT r₀ r₀)
        (treeChildren hT r₀ r₀) hch_sub hr₀_not_ch
        (fun v hv => ((mem_treeChildren_iff hT r₀ r₀ v).mp hv).1.symm) C₁
      have hC₁r : ∀ w : W, C₁ (r₀, w) = C (r₀, w) := by
        intro w
        apply hout₁ (r₀, w)
        intro v hv hmem
        exact not_mem_treeSub_child hT hv (Finset.mem_product.mp hmem).1
      have hC₁v : ∀ v (hv : v ∈ treeChildren hT r₀ r₀), ∀ w : W, C₁ (v, w) = f v hv (v, w) := by
        intro v hv w
        rw [hin₁ v hv (v, w) (Finset.mem_product.mpr ⟨self_mem_treeSub hT r₀ v, Finset.mem_univ w⟩)]
        simp [f', hv]
      have hloss_eq : ∑ v ∈ treeChildren hT r₀ r₀,
            ((2 ^ (treeHeight hT r₀ v + 1) - 1) + treeLoss hT r₀ v) =
          (2 ^ (treeHeight hT r₀ r₀) - 1) + treeLoss hT r₀ r₀ := by
        rw [← Finset.add_sum_erase _ _ hv₁, treeLoss_eq_pref hT r₀ r₀ v₁ hv₁ hh₁, hh₁]
        have hcomm : ∑ v ∈ (treeChildren hT r₀ r₀).erase v₁,
              ((2 ^ (treeHeight hT r₀ v + 1) - 1) + treeLoss hT r₀ v) =
            ∑ v ∈ (treeChildren hT r₀ r₀).erase v₁,
              (treeLoss hT r₀ v + (2 ^ (treeHeight hT r₀ v + 1) - 1)) :=
          Finset.sum_congr rfl (fun _ _ => by omega)
        rw [hcomm]
        omega
      have htotal_C2 : ∑ u ∈ treeSub hT r₀ r₀, ∑ w : W, C (u, w) ≤
          ((2 ^ (treeHeight hT r₀ r₀) - 1) + treeLoss hT r₀ r₀) * h +
          ∑ w : W, C₂ (r₀, w) := by
        rw [sum_treeSub hT r₀ r₀ (fun u => ∑ w : W, C (u, w)), hC₂_sum]
        have h1 : ∑ w : W, C₁ (r₀, w) = ∑ w : W, C (r₀, w) :=
          Finset.sum_congr rfl (fun w _ => hC₁r w)
        rw [h1]
        have h2 : ∑ v ∈ treeChildren hT r₀ r₀, ∑ u ∈ treeSub hT r₀ v, ∑ w : W, C (u, w) ≤
            (∑ v ∈ treeChildren hT r₀ r₀,
              ((2 ^ (treeHeight hT r₀ v + 1) - 1) + treeLoss hT r₀ v)) * h +
            ∑ v ∈ treeChildren hT r₀ r₀, ∑ w : W, C₁ (v, w) / 2 := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          rw [← Finset.sum_attach (treeChildren hT r₀ r₀)]
          rw [← Finset.sum_attach (treeChildren hT r₀ r₀)]
          apply Finset.sum_le_sum
          intro ⟨v, hv⟩ _
          have hb := hf_bound v hv
          have hfv : ∑ w : W, C₁ (v, w) / 2 = ∑ w : W, f v hv (v, w) / 2 :=
            Finset.sum_congr rfl (fun w _ => by rw [hC₁v v hv w])
          rw [hfv]
          exact hb
        rw [hloss_eq] at h2
        omega
      have hfib_ge : pebblingNumber H ≤ ∑ w : W, C₂ (r₀, w) := by
        have hpos : 1 ≤ 2 ^ (treeHeight hT r₀ r₀) := Nat.one_le_two_pow
        have h1 : (2 ^ (treeHeight hT r₀ r₀) + treeLoss hT r₀ r₀) * pebblingNumber H =
            ((2 ^ (treeHeight hT r₀ r₀) - 1) + treeLoss hT r₀ r₀) * pebblingNumber H +
              pebblingNumber H := by
          have : 2 ^ (treeHeight hT r₀ r₀) + treeLoss hT r₀ r₀ =
              ((2 ^ (treeHeight hT r₀ r₀) - 1) + treeLoss hT r₀ r₀) + 1 := by omega
          rw [this, add_mul, one_mul]
        dsimp only [h] at htotal_C2
        omega
      obtain ⟨d', hd_reach, hd_val⟩ := solvableK_one_of_ge hH hfib_ge (r := w₀)
      obtain ⟨C₃, hreach₃, hC₃_fib, _⟩ :=
        fiber_lift_move r₀ (treeSub hT r₀ r₀) (self_mem_treeSub hT r₀ r₀) hd_reach C₂ (fun _ => rfl)
      exact ⟨C₃, moveIn_to_pebbleMove ((hreach₁.trans hreach₂).trans hreach₃),
        by rw [hC₃_fib w₀]; exact hd_val⟩
  · have hemp : treeChildren hT r₀ r₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hsub_eq : treeSub hT r₀ r₀ = {r₀} := by
      rw [treeSub_eq_insert_biUnion, hemp]; simp
    rw [← hsum_split, hsub_eq, Finset.sum_singleton, treeHeight_of_empty hT r₀ r₀ hemp,
      treeLoss_of_empty hT r₀ r₀ hemp] at hsum
    simp only [pow_zero, add_zero, one_mul] at hsum
    obtain ⟨d', hd_reach, hd_val⟩ := solvableK_one_of_ge hH hsum (r := w₀)
    obtain ⟨C', hreach', hC'_fib, _⟩ :=
      fiber_lift_move r₀ (treeSub hT r₀ r₀) (self_mem_treeSub hT r₀ r₀) hd_reach C (fun _ => rfl)
    exact ⟨C', moveIn_to_pebbleMove hreach', by rw [hC'_fib w₀]; exact hd_val⟩

private lemma moews_tree_product {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {T : SimpleGraph V} {H : SimpleGraph W}
    (hT : T.IsTree) (hH : H.Connected) (h2 : HasTwoPebbling H) :
    pebblingNumber (T □ H) ≤ pebblingNumber T * pebblingNumber H := by
  apply Nat.sInf_le
  intro C hsum ⟨r₀, w₀⟩
  have hform := tree_formula_le_pebblingNumber hT r₀
  have hge : (2 ^ (treeHeight hT r₀ r₀) + treeLoss hT r₀ r₀) * pebblingNumber H ≤
      ∑ p : V × W, C p := by
    rw [hsum]
    exact Nat.mul_le_mul_right (pebblingNumber H) hform
  exact moews_root_solvable hT r₀ hH h2 w₀ C hge

/-! ### Part 7: Remaining non-2-pebbling hypotheses and main reduction -/

/-- Class 0 non-2-pebbling second factors (`pebblingNumber H = n`, Lemke-type graphs) paired
with a tree first factor `G`. -/
def H1 : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n →
    ∀ (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
      G.IsTree → H.Connected → ¬ H.IsTree → H ≠ ⊤ →
      pebblingNumber H = n →
      (¬ ∀ (c : Fin n → ℕ) (r : Fin n),
        2 * pebblingNumber H + 1 ≤
          (∑ v : Fin n, c v) + (Finset.univ.filter (fun v : Fin n => 0 < c v)).card →
        ∃ c' : Fin n → ℕ, Relation.ReflTransGen (PebbleMove H) c c' ∧ 2 ≤ c' r) →
      pebblingNumber (G □ H) ≤ pebblingNumber G * pebblingNumber H

/-- Class 1+ non-2-pebbling second factors (`n < pebblingNumber H`) paired with a tree first
factor `G`. -/
def H2 : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n →
    ∀ (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
      G.IsTree → H.Connected → ¬ H.IsTree → H ≠ ⊤ →
      n < pebblingNumber H →
      (¬ ∀ (c : Fin n → ℕ) (r : Fin n),
        2 * pebblingNumber H + 1 ≤
          (∑ v : Fin n, c v) + (Finset.univ.filter (fun v : Fin n => 0 < c v)).card →
        ∃ c' : Fin n → ℕ, Relation.ReflTransGen (PebbleMove H) c c' ∧ 2 ≤ c' r) →
      pebblingNumber (G □ H) ≤ pebblingNumber G * pebblingNumber H

theorem main : H1 → H2 →
    OMA.R_wp_graham_s_pebbling_conjecture_on_the_pebbling_number_of_cartesian_products_of_gra_R1.H1 := by
  intro h1 h2 m n hm hn G H hG hH
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  by_cases h2p : HasTwoPebbling H
  · exact moews_tree_product hG hH h2p
  · have hnot_tree : ¬ H.IsTree := fun ht => h2p (tree_hasTwoPebbling ht)
    have hnot_top : H ≠ ⊤ := fun htop => by
      subst htop
      exact h2p complete_hasTwoPebbling
    have hcard_le : n ≤ pebblingNumber H := by
      simpa [Fintype.card_fin] using card_le_pebblingNumber hH
    by_cases hcls0 : pebblingNumber H = n
    · exact h1 m n hm hn G H hG hH hnot_tree hnot_top hcls0 h2p
    · exact h2 m n hm hn G H hG hH hnot_tree hnot_top (by omega) h2p

end OMA.R_wp_graham_s_pebbling_conjecture_on_the_pebbling_number_of_cartesian_products_of_gra_R1_H1_R1
