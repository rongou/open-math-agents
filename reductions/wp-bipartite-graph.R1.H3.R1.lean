import OMAReductions.R_wp_bipartite_graph_R1
import Mathlib

/-!
# Reduction of general bipartite upper bounds to finite and infinite matrix families

Credit and attribution: adapted from the Lean 4 formalization by Matthew J. Colbrook and
Catherine Drysdale, Crown graphs maximise the representation number of bipartite graphs,
arXiv:2609.35842, https://github.com/miinadietrich/crown_graphs_maximise (Apache License 2.0).

Every bipartite graph on `2n` vertices (`n ≥ 5`) decomposes via a proper 2-colouring into two
independent parts of sizes `a ≤ b` with `a + b = 2n`. Zero-padding and induced-subgraph deletion
reduce the upper bound `k ≤ (n + 1) / 2` to four self-contained Boolean bipartite matrix cases:
* `H1`: balanced `6 × 6` matrices admit `3`-uniform word-representants.
* `H2`: balanced `8 × 8` matrices admit `4`-uniform word-representants.
* `H3`: baseline `(2k) × b` matrices admit `(k + 1)`-uniform word-representants (`k ≥ 2`), and
  odd near-balanced `(2k - 1) × (2k + 1)` matrices admit `k`-uniform word-representants (`k ≥ 3`).
* `H4`: balanced `(2k) × (2k)` matrices admit `k`-uniform word-representants for all `k ≥ 5`.
-/

namespace OMA.R_wp_bipartite_graph_R1_H3_R1

open OMA.S_wp_bipartite_graph

/-- Balanced six-by-six Boolean bipartite matrices have a three-uniform representant. -/
def H1 : Prop := ∀ M : Fin 6 → Fin 6 → Bool,
  ∃ w, IsRepresentedBy
    (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true) 3 w

/-- Balanced eight-by-eight Boolean bipartite matrices have a four-uniform representant. -/
def H2 : Prop := ∀ M : Fin 8 → Fin 8 → Bool,
  ∃ w, IsRepresentedBy
    (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true) 4 w

/-- Unbalanced baseline matrices and odd near-balanced matrices have uniform representants. -/
def H3 : Prop :=
  (∀ (k b : ℕ), 2 ≤ k → ∀ M : Fin (2 * k) → Fin b → Bool,
    ∃ w, IsRepresentedBy
      (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true) (k + 1) w) ∧
  (∀ k : ℕ, 3 ≤ k → ∀ M : Fin (2 * k - 1) → Fin (2 * k + 1) → Bool,
    ∃ w, IsRepresentedBy
      (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true) k w)

/-- Balanced `2k × 2k` Boolean bipartite matrices for `k ≥ 5` have a `k`-uniform representant. -/
def H4 : Prop := ∀ k : ℕ, 5 ≤ k → ∀ M : Fin (2 * k) → Fin (2 * k) → Bool,
  ∃ w, IsRepresentedBy
    (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true) k w

theorem filter_map_inj {U W : Type} [DecidableEq U] [DecidableEq W]
    (f : U → W) (hf : Function.Injective f) (w : List U) (a b : U) :
    (w.map f).filter (fun x => decide (x = f a ∨ x = f b)) =
      (w.filter (fun x => decide (x = a ∨ x = b))).map f := by
  induction w with
  | nil => rfl
  | cons u us ih =>
    by_cases h : u = a ∨ u = b <;> simp [hf.eq_iff, h] <;>
      simpa only [Bool.decide_or] using ih

private theorem alternate_map {U W : Type} [DecidableEq U] [DecidableEq W]
    (f : U → W) (hf : Function.Injective f) (w : List U) (a b : U) :
    Alternate (w.map f) (f a) (f b) ↔ Alternate w a b := by
  simp only [Alternate, filter_map_inj f hf, List.isChain_map, hf.ne_iff]

private theorem repr_equiv {U W : Type} [DecidableEq U] [DecidableEq W]
    {G : SimpleGraph U} {H : SimpleGraph W} (e : U ≃ W)
    (he : ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b) {k : ℕ} {w : List U}
    (hw : IsRepresentedBy G k w) : IsRepresentedBy H k (w.map e) := by
  refine ⟨fun v => ?_, fun a b hab => ?_⟩
  · obtain ⟨u, rfl⟩ := e.surjective v
    simpa only [List.count_map_of_injective w e e.injective] using hw.1 u
  · obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [he, alternate_map e e.injective]
    exact hw.2 a b (fun h => hab (congrArg e h))

private theorem count_filterMap_retract {U W : Type} [DecidableEq U] [DecidableEq W]
    (f : U → W) (g : W → Option U) (hfg : ∀ x u, g x = some u ↔ f u = x)
    (w : List W) (u : U) : (w.filterMap g).count u = w.count (f u) := by
  have hf : Function.Injective f := fun u₁ u₂ h =>
    Option.some.inj (((hfg _ _).mpr rfl).symm.trans ((hfg _ _).mpr h.symm))
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases hx : g x with
    | none =>
      have hne : x ≠ f u := fun h => by
        rw [h, (hfg _ _).mpr rfl] at hx
        cases hx
      simp [List.filterMap_cons_none hx, hne, ih]
    | some u' =>
      have hxf : f u' = x := (hfg x u').mp hx
      subst x
      rw [List.filterMap_cons_some hx]
      by_cases hu : u' = u <;> simp [hu, hf.eq_iff, ih]

private theorem filter_filterMap_retract {U W : Type} [DecidableEq U] [DecidableEq W]
    (f : U → W) (g : W → Option U) (hfg : ∀ x u, g x = some u ↔ f u = x)
    (w : List W) (a b : U) :
    ((w.filterMap g).filter (fun u => decide (u = a ∨ u = b))).map f =
      w.filter (fun x => decide (x = f a ∨ x = f b)) := by
  have hf : Function.Injective f := fun u₁ u₂ h =>
    Option.some.inj (((hfg _ _).mpr rfl).symm.trans ((hfg _ _).mpr h.symm))
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases hx : g x with
    | none =>
      have hna : x ≠ f a := fun h => by rw [h, (hfg _ _).mpr rfl] at hx; cases hx
      have hnb : x ≠ f b := fun h => by rw [h, (hfg _ _).mpr rfl] at hx; cases hx
      simp [List.filterMap_cons_none hx, hna, hnb]
      simpa only [Bool.decide_or] using ih
    | some u =>
      have hxf : f u = x := (hfg x u).mp hx
      subst x
      by_cases hub : u = a ∨ u = b <;>
        simp [List.filterMap_cons_some hx, hf.eq_iff, hub] <;>
        simpa only [Bool.decide_or] using ih

private theorem repr_retract {U W : Type} [DecidableEq U] [DecidableEq W]
    {G : SimpleGraph U} {H : SimpleGraph W}
    (f : U → W) (g : W → Option U) (hfg : ∀ x u, g x = some u ↔ f u = x)
    (hadj : ∀ a b, G.Adj a b ↔ H.Adj (f a) (f b)) {k : ℕ} {w : List W}
    (hw : IsRepresentedBy H k w) : IsRepresentedBy G k (w.filterMap g) := by
  have hf : Function.Injective f := fun u₁ u₂ h =>
    Option.some.inj (((hfg _ _).mpr rfl).symm.trans ((hfg _ _).mpr h.symm))
  refine ⟨fun u => (count_filterMap_retract f g hfg w u).trans (hw.1 (f u)), fun a b hab => ?_⟩
  rw [hadj]
  refine (hw.2 (f a) (f b) (hf.ne hab)).trans ?_
  simp only [Alternate, ← filter_filterMap_retract f g hfg w a b, List.isChain_map, hf.ne_iff]

private theorem pad_matrix {a b a' b' k : ℕ} (ha : a ≤ a') (hb : b ≤ b')
    (M : Fin a → Fin b → Bool)
    (h : ∀ M' : Fin a' → Fin b' → Bool,
      ∃ w, IsRepresentedBy
        (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M' i j = true) k w) :
    ∃ w, IsRepresentedBy
      (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true) k w := by
  let M' : Fin a' → Fin b' → Bool := fun i j =>
    if hi : i.val < a then if hj : j.val < b then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else false else false
  obtain ⟨w, hw⟩ := h M'
  let f : Fin a ⊕ Fin b → Fin a' ⊕ Fin b' := Sum.map (Fin.castLE ha) (Fin.castLE hb)
  let g : Fin a' ⊕ Fin b' → Option (Fin a ⊕ Fin b) := fun x =>
    match x with
    | .inl i => if hi : i.val < a then some (.inl ⟨i.val, hi⟩) else none
    | .inr j => if hj : j.val < b then some (.inr ⟨j.val, hj⟩) else none
  have hfg : ∀ x u, g x = some u ↔ f u = x := by
    intro x u
    cases x with
    | inl i =>
      cases u with
      | inl i₀ =>
        dsimp [f, g]
        by_cases hi : i.val < a
        · simp [hi, Fin.ext_iff, eq_comm]
        · simp [hi, Fin.ext_iff]
          omega
      | inr j₀ =>
        dsimp [f, g]
        split_ifs <;> simp
    | inr j =>
      cases u with
      | inl i₀ =>
        dsimp [f, g]
        split_ifs <;> simp
      | inr j₀ =>
        dsimp [f, g]
        by_cases hj : j.val < b
        · simp [hj, Fin.ext_iff, eq_comm]
        · simp [hj, Fin.ext_iff]
          omega
  refine ⟨w.filterMap g, repr_retract f g hfg ?_ hw⟩
  intro x y
  cases x with
  | inl i =>
    cases y with
    | inl i' => simp [SimpleGraph.fromRel_adj, f]
    | inr j => simp [SimpleGraph.fromRel_adj, f, M', i.isLt, j.isLt]
  | inr j =>
    cases y with
    | inl i => simp [SimpleGraph.fromRel_adj, f, M', i.isLt, j.isLt]
    | inr j' => simp [SimpleGraph.fromRel_adj, f]

private theorem ordered_matrix_bound (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {n a b : ℕ} (hn : 5 ≤ n) (hab : a + b = 2 * n) (hle : a ≤ b)
    (M : Fin a → Fin b → Bool) :
    ∃ k : ℕ, 0 < k ∧ k ≤ (n + 1) / 2 ∧
      ∃ w, IsRepresentedBy
        (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true) k w := by
  by_cases hsmall : a ≤ 4
  · refine ⟨2 + 1, by omega, by omega, ?_⟩
    exact pad_matrix (a' := 2 * 2) (b' := b) hsmall le_rfl M (h3.1 2 b (by omega))
  by_cases heven : a % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    have hk : 3 ≤ k := by omega
    by_cases hbal : b = 2 * k
    · refine ⟨k, by omega, by omega, ?_⟩
      by_cases hk5 : 5 ≤ k
      · exact pad_matrix (a' := 2 * k) (b' := 2 * k) le_rfl hbal.le M (h4 k hk5)
      · have hk34 : k = 3 ∨ k = 4 := by omega
        rcases hk34 with rfl | rfl
        · exact pad_matrix (a' := 6) (b' := 6) (by omega) (by omega) M h1
        · exact pad_matrix (a' := 8) (b' := 8) (by omega) (by omega) M h2
    · refine ⟨k + 1, by omega, by omega, ?_⟩
      exact pad_matrix (a' := 2 * k) (b' := b) le_rfl le_rfl M (h3.1 k b (by omega))
  · obtain ⟨k, ha⟩ : ∃ k, a = 2 * k - 1 := ⟨(a + 1) / 2, by omega⟩
    have hk : 3 ≤ k := by omega
    by_cases hnear : b ≤ 2 * k + 1
    · refine ⟨k, by omega, by omega, ?_⟩
      exact pad_matrix (a' := 2 * k - 1) (b' := 2 * k + 1) ha.le hnear M (h3.2 k hk)
    · refine ⟨k + 1, by omega, by omega, ?_⟩
      exact pad_matrix (a' := 2 * k) (b' := b) (by omega) le_rfl M (h3.1 k b (by omega))

private theorem matrix_bound (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {n a b : ℕ} (hn : 5 ≤ n) (hab : a + b = 2 * n) (M : Fin a → Fin b → Bool) :
    ∃ k : ℕ, 0 < k ∧ k ≤ (n + 1) / 2 ∧
      ∃ w, IsRepresentedBy
        (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true) k w := by
  by_cases hle : a ≤ b
  · exact ordered_matrix_bound h1 h2 h3 h4 hn hab hle M
  · obtain ⟨k, hk, hceil, w, hw⟩ :=
      ordered_matrix_bound h1 h2 h3 h4 hn (by omega : b + a = 2 * n) (by omega : b ≤ a)
        (fun j i => M i j)
    refine ⟨k, hk, hceil, w.map (Equiv.sumComm (Fin b) (Fin a)),
      repr_equiv (Equiv.sumComm (Fin b) (Fin a)) ?_ hw⟩
    intro x y
    cases x <;> cases y <;> simp [SimpleGraph.fromRel_adj, or_comm]

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_bipartite_graph_R1.H3 := by
  intro h1 h2 h3 h4 n V _ _ G hn hcard hcol
  classical
  obtain ⟨c⟩ := hcol
  let p : V → Prop := fun v => c v = 0
  let A := {v : V // p v}
  let B := {v : V // ¬ p v}
  let a := Fintype.card A
  let b := Fintype.card B
  let e : Fin a ⊕ Fin b ≃ V :=
    (Equiv.sumCongr (Fintype.equivFin A).symm (Fintype.equivFin B).symm).trans (Equiv.sumCompl p)
  have hab : a + b = 2 * n := by
    have hsum : Fintype.card (Fin a ⊕ Fin b) = Fintype.card V := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at hsum
    omega
  let M : Fin a → Fin b → Bool := fun i j => decide (G.Adj (e (.inl i)) (e (.inr j)))
  obtain ⟨k, hk, hceil, w, hw⟩ := matrix_bound h1 h2 h3 h4 hn hab M
  refine ⟨k, hk, hceil, w.map e, repr_equiv e ?_ hw⟩
  intro x y
  cases x with
  | inl i =>
    cases y with
    | inl i' =>
      simp only [SimpleGraph.fromRel_adj, reduceCtorEq, false_and, exists_false, or_self,
        and_false, iff_false]
      intro hadj
      have hne := c.valid hadj
      have hi : c (e (.inl i)) = 0 := ((Fintype.equivFin A).symm i).property
      have hi' : c (e (.inl i')) = 0 := ((Fintype.equivFin A).symm i').property
      exact hne (hi.trans hi'.symm)
    | inr j =>
      simp [SimpleGraph.fromRel_adj, M]
  | inr j =>
    cases y with
    | inl i =>
      simp [SimpleGraph.fromRel_adj, M]
      exact G.adj_comm _ _
    | inr j' =>
      simp only [SimpleGraph.fromRel_adj, reduceCtorEq, false_and, exists_false, or_self,
        and_false, iff_false]
      intro hadj
      have hne := c.valid hadj
      have hj : c (e (.inr j)) ≠ 0 := ((Fintype.equivFin B).symm j).property
      have hj' : c (e (.inr j')) ≠ 0 := ((Fintype.equivFin B).symm j').property
      have hcj := (c (e (.inr j))).isLt
      have hcj' := (c (e (.inr j'))).isLt
      apply hne
      ext
      omega

end OMA.R_wp_bipartite_graph_R1_H3_R1
