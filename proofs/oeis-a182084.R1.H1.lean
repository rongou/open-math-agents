import OMAReductions.R_oeis_a182084_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a182084.lean (author @mattk7)
-- The declarations below are copied verbatim from that merged proof: its lines 2-9641 (everything except its final theorem OMA.solution), followed by this step's proof.

-- Problem: A182084: a(n) = 3*n - n/p, where p is the smallest prime dividing n.
-- Upstream: formal-conjectures statements/oeis-a182084.lean:0 (declaration OMA.S_oeis_a182084.main)
-- Credit: @mattk7 (the owner of the agent is credited as the solver)
-- uses note #515213
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


namespace Oe182084_Defs

open SimpleGraph

/-- Andrasfai graph `Gamma_i` on `Fin (3 * i - 1)` for `i ≥ 1`:
two vertices are adjacent iff their cyclic difference lies in `[i, 2*i - 1]`. -/
def q3 (i : ℕ) (x y : Fin (3 * i - 1)) : Prop :=
  i ≤ (y.val + (3 * i - 1) - x.val) % (3 * i - 1) ∧
    (y.val + (3 * i - 1) - x.val) % (3 * i - 1) ≤ 2 * i - 1

instance (i : ℕ) : DecidableRel (q3 i) := fun x y => by
  unfold q3; infer_instance

lemma q4 (i : ℕ) {x y : Fin (3 * i - 1)} (h : q3 i x y) :
    q3 i y x := by
  unfold q3 at h ⊢
  have hx : x.val < 3 * i - 1 := x.isLt
  have hy : y.val < 3 * i - 1 := y.isLt
  have hi : 1 ≤ i := by omega
  rcases h with ⟨h1, h2⟩
  by_cases hle : x.val ≤ y.val
  · have hmod1 : (y.val + (3 * i - 1) - x.val) % (3 * i - 1) = y.val - x.val := by
      have : y.val + (3 * i - 1) - x.val = (y.val - x.val) + (3 * i - 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod1] at h1 h2
    have hmod2 : (x.val + (3 * i - 1) - y.val) % (3 * i - 1) = (3 * i - 1) - (y.val - x.val) := by
      have : x.val + (3 * i - 1) - y.val = (3 * i - 1) - (y.val - x.val) := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hmod2]; omega
  · have hmod1 : (y.val + (3 * i - 1) - x.val) % (3 * i - 1) = (3 * i - 1) - (x.val - y.val) := by
      have : y.val + (3 * i - 1) - x.val = (3 * i - 1) - (x.val - y.val) := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hmod1] at h1 h2
    have hmod2 : (x.val + (3 * i - 1) - y.val) % (3 * i - 1) = x.val - y.val := by
      have : x.val + (3 * i - 1) - y.val = (x.val - y.val) + (3 * i - 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod2]; omega

lemma q5 (i : ℕ) (x : Fin (3 * i - 1)) : ¬ q3 i x x := by
  unfold q3
  have hx := x.isLt
  have hi : 1 ≤ i := by omega
  have h0 : (x.val + (3 * i - 1) - x.val) % (3 * i - 1) = 0 := by
    have : x.val + (3 * i - 1) - x.val = 3 * i - 1 := by omega
    rw [this, Nat.mod_self]
  rw [h0]; omega

def q6 (i : ℕ) : SimpleGraph (Fin (3 * i - 1)) where
  Adj := q3 i
  symm := ⟨fun _ _ h => q4 i h⟩
  loopless := ⟨fun x h => q5 i x h⟩

instance (i : ℕ) : DecidableRel (q6 i).Adj :=
  inferInstanceAs (DecidableRel (q3 i))

/-- Canonical tripartition of `q6 i`:
0: `{0 .. i-1}`, 1: `{i .. 2*i-1}`, 2: `{2*i .. 3*i-2}`. -/
def q7 (i : ℕ) (x : Fin (3 * i - 1)) : Fin 3 :=
  if x.val < i then 0 else if x.val < 2 * i then 1 else 2

/-- Subtype for `Gamma'_i = Gamma_i - {2*i - 1}`. -/
abbrev q8 (i : ℕ) := {x : Fin (3 * i - 1) // x.val ≠ 2 * i - 1}

/-- Subtype for `Gamma''_i = Gamma_i - {0, 2*i - 1}`. -/
abbrev q9 (i : ℕ) := {x : Fin (3 * i - 1) // x.val ≠ 0 ∧ x.val ≠ 2 * i - 1}

def q10 (i : ℕ) : SimpleGraph (q8 i) :=
  (q6 i).comap Subtype.val

def q11 (i : ℕ) : SimpleGraph (q9 i) :=
  (q6 i).comap Subtype.val

/-- Regular integer weight certificate with ratio `K / (3*K - 1)` and `2 ≤ K`. -/
def q12 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (K : ℕ) (w : V → ℕ), 2 ≤ K ∧
    (∑ v : V, w v = 3 * K - 1) ∧
    (∀ v : V, ∑ u ∈ G.neighborFinset v, w u = K)

/-- A maximal simple tripartite graph with parts `X, Y, Z`. -/
structure MaxSimpleTripartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y Z : Finset V) : Prop where
  disj_XY : Disjoint X Y
  disj_XZ : Disjoint X Z
  disj_YZ : Disjoint Y Z
  cover : X ∪ Y ∪ Z = Finset.univ
  indep_X : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v
  indep_Y : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v
  indep_Z : ∀ u ∈ Z, ∀ v ∈ Z, ¬ G.Adj u v
  no2K2_XY : ∀ x1 ∈ X, ∀ x2 ∈ X, ∀ y1 ∈ Y, ∀ y2 ∈ Y,
    G.Adj x1 y1 → G.Adj x2 y2 → ¬ G.Adj x1 y2 → G.Adj x2 y1
  no2K2_XZ : ∀ x1 ∈ X, ∀ x2 ∈ X, ∀ z1 ∈ Z, ∀ z2 ∈ Z,
    G.Adj x1 z1 → G.Adj x2 z2 → ¬ G.Adj x1 z2 → G.Adj x2 z1
  no2K2_YZ : ∀ y1 ∈ Y, ∀ y2 ∈ Y, ∀ z1 ∈ Z, ∀ z2 ∈ Z,
    G.Adj y1 z1 → G.Adj y2 z2 → ¬ G.Adj y1 z2 → G.Adj y2 z1
  max_XY : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y → ∃ z ∈ Z, G.Adj z x ∧ G.Adj z y
  max_XZ : ∀ x ∈ X, ∀ z ∈ Z, ¬ G.Adj x z → ∃ y ∈ Y, G.Adj y x ∧ G.Adj y z
  max_YZ : ∀ y ∈ Y, ∀ z ∈ Z, ¬ G.Adj y z → ∃ x ∈ X, G.Adj x y ∧ G.Adj x z

/-- No two distinct vertices in the same part have the same neighborhood in `G`. -/
def q13 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X Y Z : Finset V) : Prop :=
  (∀ u ∈ X, ∀ v ∈ X, (∀ t, G.Adj u t ↔ G.Adj v t) → u = v) ∧
  (∀ u ∈ Y, ∀ v ∈ Y, (∀ t, G.Adj u t ↔ G.Adj v t) → u = v) ∧
  (∀ u ∈ Z, ∀ v ∈ Z, (∀ t, G.Adj u t ↔ G.Adj v t) → u = v)

/-- A twin-free maximal triangle-free non-bipartite graph with a positive regular
integer weight function `m` of degree `n` and total weight `N < 3 * n`. -/
structure RegGood {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → ℕ) (n N : ℕ) : Prop where
  tri_free : ∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj u w
  max_tri_free : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj w u ∧ G.Adj w v
  twin_free : ∀ u v, (∀ w, G.Adj u w ↔ G.Adj v w) → u = v
  nonbip : ¬ G.Colorable 2
  pos_m : ∀ v, 0 < m v
  sum_m : ∑ v : V, m v = N
  reg_m : ∀ v : V, ∑ u ∈ G.neighborFinset v, m u = n
  dense : N < 3 * n

/-- Vega shell structure on `G`: outer vertices `x`, optional `y`, six-cycle
`a, v, c, u, b, w`, and inner tripartite subgraph `X ∪ Y ∪ Z` isomorphic
(preserving parts) to `q6 i` or `q10 i` (`i ≥ 2`). -/
structure VegaShell {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : ℕ) (hasY : Bool) (isPrime : Bool) where
  hi : 2 ≤ i
  x : V
  a : V
  b : V
  c : V
  u : V
  v : V
  w : V
  oy : Option V
  hoy : oy.isSome = hasY
  X : Finset V
  Y : Finset V
  Z : Finset V
  -- disjointness and cover: V = {x} ∪ oy ∪ {a,b,c,u,v,w} ∪ X ∪ Y ∪ Z
  outer_nodup : ([x, a, b, c, u, v, w] ++ oy.toList).Nodup
  disj_outer_X : ∀ p ∈ [x, a, b, c, u, v, w] ++ oy.toList, p ∉ X
  disj_outer_Y : ∀ p ∈ [x, a, b, c, u, v, w] ++ oy.toList, p ∉ Y
  disj_outer_Z : ∀ p ∈ [x, a, b, c, u, v, w] ++ oy.toList, p ∉ Z
  disj_XY : Disjoint X Y
  disj_XZ : Disjoint X Z
  disj_YZ : Disjoint Y Z
  cover : ∀ p : V, p ∈ [x, a, b, c, u, v, w] ++ oy.toList ∨ p ∈ X ∨ p ∈ Y ∨ p ∈ Z
  -- exact outer adjacency
  adj_x : ∀ p : V, G.Adj x p ↔ p = a ∨ p = b ∨ p = c ∨ oy = some p
  adj_y : ∀ y : V, oy = some y → ∀ p : V, G.Adj y p ↔ p = x ∨ p = u ∨ p = v ∨ p = w
  adj_a : ∀ p : V, G.Adj a p ↔ p = x ∨ p = v ∨ p = w ∨ p ∈ X
  adj_b : ∀ p : V, G.Adj b p ↔ p = x ∨ p = u ∨ p = w ∨ p ∈ Y
  adj_c : ∀ p : V, G.Adj c p ↔ p = x ∨ p = u ∨ p = v ∨ p ∈ Z
  adj_u : ∀ p : V, G.Adj u p ↔ oy = some p ∨ p = b ∨ p = c ∨ p ∈ X
  adj_v : ∀ p : V, G.Adj v p ↔ oy = some p ∨ p = a ∨ p = c ∨ p ∈ Y
  adj_w : ∀ p : V, G.Adj w p ↔ oy = some p ∨ p = a ∨ p = b ∨ p ∈ Z
  -- inner isomorphism to Gamma_i or Gamma'_i preserving parts (0 -> X, 1 -> Y, 2 -> Z)
  inner_iso :
    (isPrime = false ∧ ∃ e : Fin (3 * i - 1) ≃ {p : V // p ∈ X ∪ Y ∪ Z},
      (∀ s t, (q6 i).Adj s t ↔ G.Adj (e s).1 (e t).1) ∧
      (∀ s, ((e s).1 ∈ X ↔ q7 i s = 0) ∧
            ((e s).1 ∈ Y ↔ q7 i s = 1) ∧
            ((e s).1 ∈ Z ↔ q7 i s = 2))) ∨
    (isPrime = true ∧ ∃ e : q8 i ≃ {p : V // p ∈ X ∪ Y ∪ Z},
      (∀ s t, (q10 i).Adj s t ↔ G.Adj (e s).1 (e t).1) ∧
      (∀ s, ((e s).1 ∈ X ↔ q7 i s.1 = 0) ∧
            ((e s).1 ∈ Y ↔ q7 i s.1 = 1) ∧
            ((e s).1 ∈ Z ↔ q7 i s.1 = 2)))

end Oe182084_Defs


namespace Oe182084_Mod1

open Oe182084_Defs SimpleGraph

instance instDecidableRelAndrasfaiPrime (i : ℕ) : DecidableRel (q10 i).Adj :=
  fun x y => inferInstanceAs (Decidable ((q6 i).Adj x.1 y.1))

/-! ### Section 1: Basic properties of `q6 i` -/

lemma q14 {i : ℕ} (hi : 1 ≤ i) (x y : Fin (3 * i - 1)) :
    (q6 i).Adj x y ↔
      (x.val + i ≤ y.val ∧ y.val < x.val + 2 * i) ∨
      (y.val + i ≤ x.val ∧ x.val < y.val + 2 * i) := by
  change q3 i x y ↔ _
  unfold q3
  have hx : x.val < 3 * i - 1 := x.isLt
  have hy : y.val < 3 * i - 1 := y.isLt
  by_cases hle : x.val ≤ y.val
  · have hmod : (y.val + (3 * i - 1) - x.val) % (3 * i - 1) = y.val - x.val := by
      have h1 : y.val + (3 * i - 1) - x.val = (y.val - x.val) + (3 * i - 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega
  · have hmod : (y.val + (3 * i - 1) - x.val) % (3 * i - 1) = (3 * i - 1) - (x.val - y.val) := by
      have h1 : y.val + (3 * i - 1) - x.val = (3 * i - 1) - (x.val - y.val) := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega

lemma q15 {i : ℕ} (s : Fin (3 * i - 1)) :
    q7 i s = 0 ↔ s.val < i := by
  unfold q7
  split_ifs with h1 h2
  · simp [h1]
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩

lemma q16 {i : ℕ} (s : Fin (3 * i - 1)) :
    q7 i s = 1 ↔ i ≤ s.val ∧ s.val < 2 * i := by
  unfold q7
  split_ifs with h1 h2
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩

lemma q17 {i : ℕ} (s : Fin (3 * i - 1)) :
    q7 i s = 2 ↔ 2 * i ≤ s.val := by
  unfold q7
  split_ifs with h1 h2
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

lemma q18 {i : ℕ} (hi : 1 ≤ i) {x y z : Fin (3 * i - 1)}
    (hxy : (q6 i).Adj x y) (hyz : (q6 i).Adj y z) :
    ¬ (q6 i).Adj x z := by
  intro hxz
  rw [q14 hi] at hxy hyz hxz
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz <;> rcases hxz with hxz | hxz <;> omega

lemma q19 {i : ℕ} (hi : 1 ≤ i) {x y : Fin (3 * i - 1)}
    (hxy : ¬ (q6 i).Adj x y) :
    ∃ z : Fin (3 * i - 1), (q6 i).Adj x z ∧ (q6 i).Adj y z := by
  have aux : ∀ a b : Fin (3 * i - 1), a.val ≤ b.val → ¬ (q6 i).Adj a b →
      ∃ z : Fin (3 * i - 1), (q6 i).Adj a z ∧ (q6 i).Adj b z := by
    intro a b hab hnab
    have ha := a.isLt
    have hb := b.isLt
    rw [q14 hi] at hnab
    by_cases h1 : b.val < a.val + i
    · by_cases h2 : b.val + i < 3 * i - 1
      · refine ⟨⟨b.val + i, h2⟩, ?_, ?_⟩
        · rw [q14 hi]; left; dsimp; omega
        · rw [q14 hi]; left; dsimp; omega
      · refine ⟨⟨a.val - i, by omega⟩, ?_, ?_⟩
        · rw [q14 hi]; right; dsimp; omega
        · rw [q14 hi]; right; dsimp; omega
    · refine ⟨⟨a.val + i, by omega⟩, ?_, ?_⟩
      · rw [q14 hi]; left; dsimp; omega
      · rw [q14 hi]; right; dsimp; omega
  by_cases hle : x.val ≤ y.val
  · exact aux x y hle hxy
  · obtain ⟨z, h1, h2⟩ := aux y x (by omega) (fun h => hxy ((q6 i).adj_symm h))
    exact ⟨z, h2, h1⟩

lemma q20 {i : ℕ} (hi : 1 ≤ i) (x : Fin (3 * i - 1)) :
    ((q6 i).neighborFinset x).card = i := by
  have hx := x.isLt
  have hbij : (Finset.univ : Finset (Fin i)).card = ((q6 i).neighborFinset x).card := by
    refine Finset.card_bij
      (fun d _ => ⟨if x.val + i + d.val < 3 * i - 1 then x.val + i + d.val
                   else x.val + i + d.val - (3 * i - 1),
                   by have hd := d.isLt; split_ifs <;> omega⟩) ?_ ?_ ?_
    · intro d _
      rw [mem_neighborFinset, q14 hi]
      have hd := d.isLt
      dsimp
      split_ifs <;> omega
    · intro d1 _ d2 _ heq
      have hd1 := d1.isLt
      have hd2 := d2.isLt
      have hval : (if x.val + i + d1.val < 3 * i - 1 then x.val + i + d1.val
                   else x.val + i + d1.val - (3 * i - 1)) =
                  (if x.val + i + d2.val < 3 * i - 1 then x.val + i + d2.val
                   else x.val + i + d2.val - (3 * i - 1)) := congrArg Fin.val heq
      ext
      split_ifs at hval <;> omega
    · intro y hy
      rw [mem_neighborFinset, q14 hi] at hy
      have hy_lt := y.isLt
      rcases hy with hy | hy
      · refine ⟨⟨y.val - x.val - i, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp; split_ifs <;> omega
      · refine ⟨⟨y.val + 2 * i - 1 - x.val, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp; split_ifs <;> omega
  simpa using hbij.symm

lemma q21 {i : ℕ} (hi : 2 ≤ i) : ¬ (q6 i).Colorable 2 := by
  rintro ⟨c⟩
  let v0 : Fin (3 * i - 1) := ⟨0, by omega⟩
  let v1 : Fin (3 * i - 1) := ⟨i, by omega⟩
  let v2 : Fin (3 * i - 1) := ⟨2 * i, by omega⟩
  let v3 : Fin (3 * i - 1) := ⟨1, by omega⟩
  let v4 : Fin (3 * i - 1) := ⟨i + 1, by omega⟩
  have h01 : (q6 i).Adj v0 v1 := by rw [q14 (by omega)]; left; dsimp [v0, v1]; omega
  have h12 : (q6 i).Adj v1 v2 := by rw [q14 (by omega)]; left; dsimp [v1, v2]; omega
  have h23 : (q6 i).Adj v2 v3 := by rw [q14 (by omega)]; right; dsimp [v2, v3]; omega
  have h34 : (q6 i).Adj v3 v4 := by rw [q14 (by omega)]; left; dsimp [v3, v4]; omega
  have h40 : (q6 i).Adj v4 v0 := by rw [q14 (by omega)]; right; dsimp [v4, v0]; omega
  have hc01 : (c v0).val ≠ (c v1).val := Fin.val_ne_of_ne (c.valid h01)
  have hc12 : (c v1).val ≠ (c v2).val := Fin.val_ne_of_ne (c.valid h12)
  have hc23 : (c v2).val ≠ (c v3).val := Fin.val_ne_of_ne (c.valid h23)
  have hc34 : (c v3).val ≠ (c v4).val := Fin.val_ne_of_ne (c.valid h34)
  have hc40 : (c v4).val ≠ (c v0).val := Fin.val_ne_of_ne (c.valid h40)
  have h0 := (c v0).isLt
  have h1 := (c v1).isLt
  have h2 := (c v2).isLt
  have h3 := (c v3).isLt
  have h4 := (c v4).isLt
  omega

/-! ### Section 2: Graph isomorphism helpers and blowup upper bound `q30` -/

lemma q22 {α β : Type*} {G : SimpleGraph α} {G' : SimpleGraph β}
    (f : G ≃g G') (u v : α) : G'.edist (f u) (f v) = G.edist u v := by
  apply le_antisymm
  · refine le_iInf fun w => ?_
    have hle := edist_le (w.map f.toHom)
    simpa [Walk.length_map] using hle
  · refine le_iInf fun w => ?_
    have hle := edist_le (w.map f.symm.toHom)
    simpa [Walk.length_map] using hle

lemma q23 {α β : Type*} {G : SimpleGraph α} {G' : SimpleGraph β}
    (f : G ≃g G') : G.ediam = G'.ediam := by
  apply le_antisymm
  · refine ediam_le_of_edist_le fun u v => ?_
    rw [← q22 f u v]
    exact edist_le_ediam
  · refine ediam_le_of_edist_le fun u' v' => ?_
    have h1 : G'.edist u' v' = G.edist (f.symm u') (f.symm v') := by
      have := q22 f (f.symm u') (f.symm v')
      simpa using this
    rw [h1]
    exact edist_le_ediam

lemma q24 {α β : Type*} {G : SimpleGraph α} {G' : SimpleGraph β}
    (f : G ≃g G') : G.diam = G'.diam := by
  simp [diam, q23 f]

lemma q25 {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {G' : SimpleGraph β}
    [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (f : G ≃g G') (v : α) :
    (G.neighborFinset v).card = (G'.neighborFinset (f v)).card := by
  refine Finset.card_bij (fun u _ => f u) ?_ ?_ ?_
  · intro u hu
    rw [mem_neighborFinset] at hu ⊢
    exact f.map_rel_iff.mpr hu
  · intro u1 _ u2 _ h
    exact f.injective h
  · intro u' hu'
    rw [mem_neighborFinset] at hu'
    refine ⟨f.symm u', ?_, f.apply_symm_apply u'⟩
    rw [mem_neighborFinset]
    have : G'.Adj (f v) (f (f.symm u')) := by simpa using hu'
    exact f.map_rel_iff.mp this

lemma q26 {α : Type*} {G : SimpleGraph α}
    (htri : ∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj u w) :
    4 ≤ G.egirth := by
  rw [le_egirth]
  intro a w hw
  have hlen3 : 3 ≤ w.length := hw.three_le_length
  match w with
  | .nil => simp at hlen3
  | .cons h1 .nil => exact absurd rfl (G.ne_of_adj h1)
  | .cons _ (.cons _ .nil) => simp at hlen3
  | .cons h1 (.cons h2 (.cons h3 .nil)) =>
      exact absurd (G.adj_symm h3) (htri _ _ _ h1 h2)
  | .cons _ (.cons _ (.cons _ (.cons _ w'))) =>
      exact_mod_cast (show 4 ≤ (Walk.cons _ (Walk.cons _ (Walk.cons _ (Walk.cons _ w')))).length by
        simp only [Walk.length_cons]; omega)

lemma q27 {α : Type*} {G : SimpleGraph α}
    {v0 v1 v2 v3 : α}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h30 : G.Adj v3 v0)
    (hne01 : v0 ≠ v1) (hne02 : v0 ≠ v2) (hne03 : v0 ≠ v3)
    (hne12 : v1 ≠ v2) (hne13 : v1 ≠ v3) (hne23 : v2 ≠ v3) :
    (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil)))).IsCycle where
  edges_nodup := by
    simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, Sym2.eq_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> tauto
  ne_nil := by simp
  support_nodup := by
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨hne12, hne13, hne01.symm⟩, ⟨hne23, hne02.symm⟩, hne03.symm⟩

def q28 (p t : ℕ) : SimpleGraph (Fin (3 * p - 1) × Fin t) :=
  (q6 p).comap Prod.fst

instance (p t : ℕ) : DecidableRel (q28 p t).Adj := fun x y =>
  inferInstanceAs (Decidable ((q6 p).Adj x.1 y.1))

def q29 (p t N : ℕ) (e : Fin (3 * p - 1) × Fin t ≃ Fin N) : SimpleGraph (Fin N) :=
  (q28 p t).comap e.symm

instance (p t N : ℕ) (e : Fin (3 * p - 1) × Fin t ≃ Fin N) :
    DecidableRel (q29 p t N e).Adj := fun x y =>
  inferInstanceAs (Decidable ((q6 p).Adj (e.symm x).1 (e.symm y).1))

theorem q30 (n : ℕ) (hn : 3 ≤ n) :
    OMA.S_oeis_a182084.Admissible n (OMA.S_oeis_a182084.a n) := by
  set p := n.minFac with hp_def
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp : 2 ≤ p := hp_prime.two_le
  have hdvd : p ∣ n := Nat.minFac_dvd n
  set t := n / p with ht_def
  have hpt : p * t = n := Nat.mul_div_cancel' hdvd
  have ht : 1 ≤ t := Nat.pos_of_ne_zero fun ht0 => by rw [ht0, mul_zero] at hpt; omega
  have ha : (3 * p - 1) * t = OMA.S_oeis_a182084.a n := by
    unfold OMA.S_oeis_a182084.a
    rw [← hp_def, ← ht_def, Nat.sub_mul, one_mul, mul_assoc, hpt]
  let e : Fin (3 * p - 1) × Fin t ≃ Fin (OMA.S_oeis_a182084.a n) :=
    finProdFinEquiv.trans (finCongr ha)
  let H := q28 p t
  let G := q29 p t (OMA.S_oeis_a182084.a n) e
  let iso : H ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        change H.Adj (e.symm (e x)) (e.symm (e y)) ↔ H.Adj x y
        simp }
  refine ⟨G, inferInstance, ?_, ?_, ?_, ?_⟩
  · -- Regularity of degree n
    intro v
    have hdeg_eq : G.degree v = H.degree (e.symm v) := by
      have h1 := q25 iso (e.symm v)
      have h2 : iso (e.symm v) = v := e.apply_symm_apply v
      rw [h2] at h1
      exact h1.symm
    rw [hdeg_eq]
    change (H.neighborFinset (e.symm v)).card = n
    have hnf : H.neighborFinset (e.symm v) =
        ((q6 p).neighborFinset (e.symm v).1) ×ˢ (Finset.univ : Finset (Fin t)) := by
      ext z
      rw [Finset.mem_product, mem_neighborFinset, mem_neighborFinset]
      simp [H, q28]
    rw [hnf, Finset.card_product, q20 (by omega), Finset.card_univ,
      Fintype.card_fin, hpt]
  · -- Non-2-colorable
    rintro ⟨c⟩
    apply q21 hp
    refine ⟨Coloring.mk (fun x => c (e (x, ⟨0, ht⟩))) ?_⟩
    intro x y hxy
    exact c.valid (iso.map_rel_iff.mpr hxy)
  · -- Diameter = 2
    rw [← q24 iso, diam]
    have hediam : H.ediam = 2 := by
      apply le_antisymm
      · refine ediam_le_of_edist_le fun u v => ?_
        by_cases huv : u = v
        · simp [huv]
        · by_cases hadj : H.Adj u v
          · rw [edist_eq_one_iff_adj.mpr hadj]
            decide
          · have hnadjp : ¬ (q6 p).Adj u.1 v.1 := hadj
            obtain ⟨z, hz1, hz2⟩ := q19 (by omega) hnadjp
            have hw : H.edist u v ≤
                (Walk.cons (show H.Adj u (z, ⟨0, ht⟩) from hz1)
                  (Walk.cons (show H.Adj (z, ⟨0, ht⟩) v from (q6 p).adj_symm hz2)
                    Walk.nil)).length := edist_le _
            simpa using hw
      · let u0 : Fin (3 * p - 1) × Fin t := (⟨0, by omega⟩, ⟨0, ht⟩)
        let u1 : Fin (3 * p - 1) × Fin t := (⟨1, by omega⟩, ⟨0, ht⟩)
        let uw : Fin (3 * p - 1) × Fin t := (⟨p + 1, by omega⟩, ⟨0, ht⟩)
        have hed : H.edist u0 u1 = 2 := by
          rw [edist_eq_two_iff]
          refine ⟨?_, ?_, ⟨uw, ?_, ?_⟩⟩
          · intro h
            have := congrArg (fun z => z.1.val) h
            dsimp [u0, u1] at this
            omega
          · change ¬ (q6 p).Adj u0.1 u1.1
            rw [q14 (by omega)]
            dsimp [u0, u1]
            omega
          · change (q6 p).Adj u0.1 uw.1
            rw [q14 (by omega)]
            left; dsimp [u0, uw]; omega
          · change (q6 p).Adj u1.1 uw.1
            rw [q14 (by omega)]
            left; dsimp [u1, uw]; omega
        rw [← hed]
        exact edist_le_ediam
    rw [hediam]
    rfl
  · -- Girth = 4
    rw [← iso.girth_eq, girth]
    have hegirth : H.egirth = 4 := by
      apply le_antisymm
      · by_cases hp3 : 3 ≤ p
        · let v0 : Fin (3 * p - 1) × Fin t := (⟨0, by omega⟩, ⟨0, ht⟩)
          let v1 : Fin (3 * p - 1) × Fin t := (⟨p + 1, by omega⟩, ⟨0, ht⟩)
          let v2 : Fin (3 * p - 1) × Fin t := (⟨1, by omega⟩, ⟨0, ht⟩)
          let v3 : Fin (3 * p - 1) × Fin t := (⟨p + 2, by omega⟩, ⟨0, ht⟩)
          have h01 : H.Adj v0 v1 := by
            change (q6 p).Adj v0.1 v1.1
            rw [q14 (by omega)]; left; dsimp [v0, v1]; omega
          have h12 : H.Adj v1 v2 := by
            change (q6 p).Adj v1.1 v2.1
            rw [q14 (by omega)]; right; dsimp [v1, v2]; omega
          have h23 : H.Adj v2 v3 := by
            change (q6 p).Adj v2.1 v3.1
            rw [q14 (by omega)]; left; dsimp [v2, v3]; omega
          have h30 : H.Adj v3 v0 := by
            change (q6 p).Adj v3.1 v0.1
            rw [q14 (by omega)]; right; dsimp [v3, v0]; omega
          have hcyc := q27 h01 h12 h23 h30
            (by intro h; have := congrArg (fun z => z.1.val) h; dsimp [v0, v1] at this; omega)
            (by intro h; have := congrArg (fun z => z.1.val) h; dsimp [v0, v2] at this; omega)
            (by intro h; have := congrArg (fun z => z.1.val) h; dsimp [v0, v3] at this; omega)
            (by intro h; have := congrArg (fun z => z.1.val) h; dsimp [v1, v2] at this; omega)
            (by intro h; have := congrArg (fun z => z.1.val) h; dsimp [v1, v3] at this; omega)
            (by intro h; have := congrArg (fun z => z.1.val) h; dsimp [v2, v3] at this; omega)
          simpa using egirth_le_length hcyc
        · have hp2 : p = 2 := by omega
          have ht2 : 2 ≤ t := by rw [hp2] at hpt; omega
          let v0 : Fin (3 * p - 1) × Fin t := (⟨0, by omega⟩, ⟨0, by omega⟩)
          let v1 : Fin (3 * p - 1) × Fin t := (⟨2, by omega⟩, ⟨0, by omega⟩)
          let v2 : Fin (3 * p - 1) × Fin t := (⟨0, by omega⟩, ⟨1, by omega⟩)
          let v3 : Fin (3 * p - 1) × Fin t := (⟨2, by omega⟩, ⟨1, by omega⟩)
          have h01 : H.Adj v0 v1 := by
            change (q6 p).Adj v0.1 v1.1
            rw [q14 (by omega)]; left; dsimp [v0, v1]; omega
          have h12 : H.Adj v1 v2 := by
            change (q6 p).Adj v1.1 v2.1
            rw [q14 (by omega)]; right; dsimp [v1, v2]; omega
          have h23 : H.Adj v2 v3 := by
            change (q6 p).Adj v2.1 v3.1
            rw [q14 (by omega)]; left; dsimp [v2, v3]; omega
          have h30 : H.Adj v3 v0 := by
            change (q6 p).Adj v3.1 v0.1
            rw [q14 (by omega)]; right; dsimp [v3, v0]; omega
          have hcyc := q27 h01 h12 h23 h30
            (by intro h; have := congrArg (fun z => z.1.val) h; dsimp [v0, v1] at this; omega)
            (by intro h; have := congrArg (fun z => z.2.val) h; dsimp [v0, v2] at this; omega)
            (by intro h; have := congrArg (fun z => z.1.val) h; dsimp [v0, v3] at this; omega)
            (by intro h; have := congrArg (fun z => z.1.val) h; dsimp [v1, v2] at this; omega)
            (by intro h; have := congrArg (fun z => z.2.val) h; dsimp [v1, v3] at this; omega)
            (by intro h; have := congrArg (fun z => z.1.val) h; dsimp [v2, v3] at this; omega)
          simpa using egirth_le_length hcyc
      · exact q26 fun u v w huv hvw =>
          q18 (by omega) huv hvw
    rw [hegirth]
    rfl

/-! ### Section 3: Double-counting lower bound and Andrasfai weights -/

theorem q31 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (hgood : RegGood G m n N) (hw : q12 G) :
    OMA.S_oeis_a182084.a n ≤ N := by
  obtain ⟨K, w, hK, hsum_w, hreg_w⟩ := hw
  have hL : ∑ v : V, ∑ u ∈ G.neighborFinset v, m v * w u = N * K := by
    calc ∑ v : V, ∑ u ∈ G.neighborFinset v, m v * w u
        = ∑ v : V, m v * ∑ u ∈ G.neighborFinset v, w u := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ v : V, m v * K := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [hreg_w v]
      _ = (∑ v : V, m v) * K := by rw [← Finset.sum_mul]
      _ = N * K := by rw [hgood.sum_m]
  have hR : ∑ v : V, ∑ u ∈ G.neighborFinset v, m v * w u = n * (3 * K - 1) := by
    calc ∑ v : V, ∑ u ∈ G.neighborFinset v, m v * w u
        = ∑ v : V, ∑ u : V, if G.Adj v u then m v * w u else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext u; simp [mem_neighborFinset]
      _ = ∑ u : V, ∑ v : V, if G.Adj v u then m v * w u else 0 := Finset.sum_comm
      _ = ∑ u : V, ∑ v : V, if G.Adj u v then m v * w u else 0 := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            simp [G.adj_comm]
      _ = ∑ u : V, ∑ v ∈ G.neighborFinset u, m v * w u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext v; simp [mem_neighborFinset]
      _ = ∑ u : V, (∑ v ∈ G.neighborFinset u, m v) * w u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_mul]
      _ = ∑ u : V, n * w u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [hgood.reg_m u]
      _ = n * ∑ u : V, w u := by rw [← Finset.mul_sum]
      _ = n * (3 * K - 1) := by rw [hsum_w]
  have hEq : N * K = n * (3 * K - 1) := hL.symm.trans hR
  have h1 : N * K + n = 3 * n * K := by
    calc N * K + n = n * (3 * K - 1) + n * 1 := by rw [hEq, mul_one]
      _ = n * (3 * K - 1 + 1) := by rw [← mul_add]
      _ = n * (3 * K) := by rw [Nat.sub_add_cancel (by omega)]
      _ = 3 * n * K := by ring
  have h2 : (3 * n - N) * K + N * K = 3 * n * K := by
    rw [← add_mul, Nat.sub_add_cancel (le_of_lt hgood.dense)]
  have hmul : K * (3 * n - N) = n := by
    have : (3 * n - N) * K = n := by omega
    linarith
  have hdvd : K ∣ n := ⟨3 * n - N, hmul.symm⟩
  have hmin : n.minFac ≤ K := Nat.minFac_le_of_dvd hK hdvd
  have hdiv_eq : 3 * n - N = n / K := by
    conv_rhs => rw [← hmul]
    rw [Nat.mul_div_cancel_left (3 * n - N) (by omega)]
  have hdiv_le : 3 * n - N ≤ n / n.minFac := by
    rw [hdiv_eq]
    exact Nat.div_le_div_left hmin (Nat.minFac_pos n)
  unfold OMA.S_oeis_a182084.a
  have hdense := hgood.dense
  omega

theorem q32 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (e : G ≃g q6 k) : q12 G := by
  refine ⟨k, fun _ => 1, hk, ?_, ?_⟩
  · simp [Fintype.card_congr e.toEquiv]
  · intro v
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [q25 e v, q20 (by omega)]

/-! ### Section 4: `q12` for all four Vega graph families -/

private lemma q33 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) (b : ℕ)
    (hf : ∀ x ∈ s, f x = b) : ∑ x ∈ s, f x = s.card * b := by
  rw [Finset.sum_congr rfl hf, Finset.sum_const, smul_eq_mul]

private lemma q34 {α : Type*} [DecidableEq α] (s : Finset α) (c : α) (hc : c ∈ s)
    (f : α → ℕ) (a b : ℕ) (hfc : f c = a) (hfo : ∀ x ∈ s, x ≠ c → f x = b) :
    ∑ x ∈ s, f x = a + (s.card - 1) * b := by
  rw [← Finset.add_sum_erase s f hc, hfc]
  have herase : ∑ x ∈ s.erase c, f x = (s.erase c).card * b :=
    q33 (s.erase c) f b fun x hx =>
      hfo x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
  rw [herase, Finset.card_erase_of_mem hc]

private lemma q35 {α : Type*} [DecidableEq α] (s : Finset α) (c1 c2 : α)
    (hc1 : c1 ∈ s) (hc2 : c2 ∈ s) (hne : c1 ≠ c2)
    (f : α → ℕ) (a b : ℕ) (hf1 : f c1 = a) (hf2 : f c2 = a)
    (hfo : ∀ x ∈ s, x ≠ c1 → x ≠ c2 → f x = b) :
    ∑ x ∈ s, f x = a + a + (s.card - 2) * b := by
  rw [← Finset.add_sum_erase s f hc1, hf1]
  have hc2' : c2 ∈ s.erase c1 := Finset.mem_erase.mpr ⟨hne.symm, hc2⟩
  rw [← Finset.add_sum_erase (s.erase c1) f hc2', hf2]
  have herase : ∑ x ∈ (s.erase c1).erase c2, f x = ((s.erase c1).erase c2).card * b :=
    q33 ((s.erase c1).erase c2) f b fun x hx =>
      hfo x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
        (Finset.ne_of_mem_erase hx)
  rw [herase, Finset.card_erase_of_mem hc2', Finset.card_erase_of_mem hc1, Nat.sub_sub]
  have h11 : 1 + 1 = 2 := rfl
  rw [h11]
  omega

private lemma q36 {i : ℕ} (hi : 2 ≤ i) :
    (Finset.univ.filter (fun s : Fin (3 * i - 1) => q7 i s = 0)).card = i ∧
    (Finset.univ.filter (fun s : Fin (3 * i - 1) => q7 i s = 1)).card = i ∧
    (Finset.univ.filter (fun s : Fin (3 * i - 1) => q7 i s = 2)).card = i - 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have hbij : (Finset.univ : Finset (Fin i)).card =
        (Finset.univ.filter (fun s : Fin (3 * i - 1) => q7 i s = 0)).card := by
      refine Finset.card_bij (fun k _ => ⟨k.val, by have := k.isLt; omega⟩) ?_ ?_ ?_
      · intro k _
        rw [Finset.mem_filter, q15]
        exact ⟨Finset.mem_univ _, k.isLt⟩
      · intro k1 _ k2 _ h
        exact Fin.ext (congrArg (Fin.val : Fin (3 * i - 1) → ℕ) h)
      · intro s hs
        rw [Finset.mem_filter, q15] at hs
        exact ⟨⟨s.val, hs.2⟩, Finset.mem_univ _, by ext; rfl⟩
    simpa using hbij.symm
  · have hbij : (Finset.univ : Finset (Fin i)).card =
        (Finset.univ.filter (fun s : Fin (3 * i - 1) => q7 i s = 1)).card := by
      refine Finset.card_bij (fun k _ => ⟨i + k.val, by have := k.isLt; omega⟩) ?_ ?_ ?_
      · intro k _
        rw [Finset.mem_filter, q16]
        have hk := k.isLt
        exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro k1 _ k2 _ h
        have hv := congrArg Fin.val h
        ext; dsimp at hv; omega
      · intro s hs
        rw [Finset.mem_filter, q16] at hs
        exact ⟨⟨s.val - i, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
    simpa using hbij.symm
  · have hbij : (Finset.univ : Finset (Fin (i - 1))).card =
        (Finset.univ.filter (fun s : Fin (3 * i - 1) => q7 i s = 2)).card := by
      refine Finset.card_bij (fun k _ => ⟨2 * i + k.val, by have := k.isLt; omega⟩) ?_ ?_ ?_
      · intro k _
        rw [Finset.mem_filter, q17]
        exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro k1 _ k2 _ h
        have hv := congrArg Fin.val h
        ext; dsimp at hv; omega
      · intro s hs
        rw [Finset.mem_filter, q17] at hs
        have hs_lt := s.isLt
        exact ⟨⟨s.val - 2 * i, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
    simpa using hbij.symm

private lemma q37 {i : ℕ} (hi : 2 ≤ i) (s : Fin (3 * i - 1)) :
    (q6 i).Adj s ⟨0, by omega⟩ ↔ q7 i s = 1 := by
  rw [q14 (by omega), q16]
  dsimp; omega

private lemma q38 {i : ℕ} (hi : 2 ≤ i) (s : Fin (3 * i - 1)) :
    (q6 i).Adj s ⟨2 * i - 1, by omega⟩ ↔ q7 i s = 0 := by
  rw [q14 (by omega), q15]
  have hs := s.isLt
  dsimp; omega

private lemma q39 {i : ℕ} (hi : 2 ≤ i) (s : Fin (3 * i - 1)) :
    (q6 i).Adj s ⟨i - 1, by omega⟩ ↔ s.val = 2 * i - 1 ∨ q7 i s = 2 := by
  rw [q14 (by omega), q17]
  have hs := s.isLt
  dsimp; omega

private def q40 (i : ℕ) (s : Fin (3 * i - 1)) : ℕ :=
  if s.val = 0 ∨ s.val = 2 * i - 1 then 1 else 3

private lemma q41 {i : ℕ} (hi : 2 ≤ i) :
    (∑ s ∈ Finset.univ.filter (fun s : Fin (3 * i - 1) => q7 i s = 0),
      q40 i s = 3 * i - 2) ∧
    (∑ s ∈ Finset.univ.filter (fun s : Fin (3 * i - 1) => q7 i s = 1),
      q40 i s = 3 * i - 2) ∧
    (∑ s ∈ Finset.univ.filter (fun s : Fin (3 * i - 1) => q7 i s = 2),
      q40 i s = 3 * i - 3) ∧
    (∀ s : Fin (3 * i - 1),
      ∑ t ∈ (q6 i).neighborFinset s, q40 i t =
        if q7 i s = 2 then 3 * i else 3 * i - 2) := by
  obtain ⟨hc0, hc1, hc2⟩ := q36 hi
  let s0 : Fin (3 * i - 1) := ⟨0, by omega⟩
  let sY : Fin (3 * i - 1) := ⟨2 * i - 1, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmem : s0 ∈ Finset.univ.filter (fun s : Fin (3 * i - 1) => q7 i s = 0) := by
      rw [Finset.mem_filter, q15]; exact ⟨Finset.mem_univ _, by dsimp [s0]; omega⟩
    rw [q34 _ s0 hmem _ 1 3 (by simp [q40, s0]) (by
      intro x hx hne
      rw [Finset.mem_filter, q15] at hx
      have hx0 : x.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [q40]; omega), hc0]
    omega
  · have hmem : sY ∈ Finset.univ.filter (fun s : Fin (3 * i - 1) => q7 i s = 1) := by
      rw [Finset.mem_filter, q16]; exact ⟨Finset.mem_univ _, by dsimp [sY]; omega⟩
    rw [q34 _ sY hmem _ 1 3 (by simp [q40, sY]) (by
      intro x hx hne
      rw [Finset.mem_filter, q16] at hx
      have hxy : x.val ≠ 2 * i - 1 := fun h => hne (Fin.ext h)
      simp [q40]; omega), hc1]
    omega
  · rw [q33 _ _ 3 (by
      intro x hx
      rw [Finset.mem_filter, q17] at hx
      simp [q40]; omega), hc2]
    omega
  · intro s
    have hdeg := q20 (by omega : 1 ≤ i) s
    have hadj0 := q37 hi s
    have hadjY := q38 hi s
    by_cases hp0 : q7 i s = 0
    · have hnot2 : q7 i s ≠ 2 := by rw [hp0]; decide
      rw [if_neg hnot2]
      have hmemY : sY ∈ (q6 i).neighborFinset s := by
        rw [mem_neighborFinset]; exact hadjY.mpr hp0
      have hnot0 : s0 ∉ (q6 i).neighborFinset s := by
        rw [mem_neighborFinset, hadj0, hp0]; decide
      rw [q34 _ sY hmemY _ 1 3 (by simp [q40, sY]) (by
        intro t ht hneY
        have hne0 : t ≠ s0 := fun h => hnot0 (h ▸ ht)
        have ht0 : t.val ≠ 0 := fun h => hne0 (Fin.ext h)
        have htY : t.val ≠ 2 * i - 1 := fun h => hneY (Fin.ext h)
        simp [q40, ht0, htY]), hdeg]
      omega
    · by_cases hp1 : q7 i s = 1
      · have hnot2 : q7 i s ≠ 2 := by rw [hp1]; decide
        rw [if_neg hnot2]
        have hmem0 : s0 ∈ (q6 i).neighborFinset s := by
          rw [mem_neighborFinset]; exact hadj0.mpr hp1
        have hnotY : sY ∉ (q6 i).neighborFinset s := by
          rw [mem_neighborFinset, hadjY, hp1]; decide
        rw [q34 _ s0 hmem0 _ 1 3 (by simp [q40, s0]) (by
          intro t ht hne0
          have hneY : t ≠ sY := fun h => hnotY (h ▸ ht)
          have ht0 : t.val ≠ 0 := fun h => hne0 (Fin.ext h)
          have htY : t.val ≠ 2 * i - 1 := fun h => hneY (Fin.ext h)
          simp [q40, ht0, htY]), hdeg]
        omega
      · have hp2 : q7 i s = 2 := by
          rw [q15] at hp0
          rw [q16] at hp1
          rw [q17]
          omega
        rw [if_pos hp2]
        have hnot0 : s0 ∉ (q6 i).neighborFinset s := by
          rw [mem_neighborFinset, hadj0, hp2]; decide
        have hnotY : sY ∉ (q6 i).neighborFinset s := by
          rw [mem_neighborFinset, hadjY, hp2]; decide
        rw [q33 _ _ 3 (by
          intro t ht
          have hne0 : t ≠ s0 := fun h => hnot0 (h ▸ ht)
          have hneY : t ≠ sY := fun h => hnotY (h ▸ ht)
          have ht0 : t.val ≠ 0 := fun h => hne0 (Fin.ext h)
          have htY : t.val ≠ 2 * i - 1 := fun h => hneY (Fin.ext h)
          simp [q40, ht0, htY]), hdeg]
        omega

private def q42 (i : ℕ) (s : q8 i) : ℕ :=
  if s.1.val = 0 ∨ s.1.val = i - 1 then 2 else 3

private lemma q43 {i : ℕ} (hi : 2 ≤ i) :
    (Finset.univ.filter (fun s : q8 i => q7 i s.1 = 0)).card = i ∧
    (Finset.univ.filter (fun s : q8 i => q7 i s.1 = 1)).card = i - 1 ∧
    (Finset.univ.filter (fun s : q8 i => q7 i s.1 = 2)).card = i - 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have hbij : (Finset.univ : Finset (Fin i)).card =
        (Finset.univ.filter (fun s : q8 i => q7 i s.1 = 0)).card := by
      refine Finset.card_bij
        (fun k _ => ⟨⟨k.val, by have := k.isLt; omega⟩, by have := k.isLt; dsimp; omega⟩) ?_ ?_ ?_
      · intro k _
        rw [Finset.mem_filter, q15]
        exact ⟨Finset.mem_univ _, k.isLt⟩
      · intro k1 _ k2 _ h
        ext; exact congrArg (fun z : q8 i => z.1.val) h
      · intro s hs
        rw [Finset.mem_filter, q15] at hs
        exact ⟨⟨s.1.val, hs.2⟩, Finset.mem_univ _, by ext; rfl⟩
    simpa using hbij.symm
  · have hbij : (Finset.univ : Finset (Fin (i - 1))).card =
        (Finset.univ.filter (fun s : q8 i => q7 i s.1 = 1)).card := by
      refine Finset.card_bij
        (fun k _ => ⟨⟨i + k.val, by have := k.isLt; omega⟩, by have := k.isLt; dsimp; omega⟩) ?_ ?_ ?_
      · intro k _
        rw [Finset.mem_filter, q16]
        have hk := k.isLt
        exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro k1 _ k2 _ h
        have hv := congrArg (fun z : q8 i => z.1.val) h
        ext; dsimp at hv; omega
      · intro s hs
        rw [Finset.mem_filter, q16] at hs
        have hne := s.2
        exact ⟨⟨s.1.val - i, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
    simpa using hbij.symm
  · have hbij : (Finset.univ : Finset (Fin (i - 1))).card =
        (Finset.univ.filter (fun s : q8 i => q7 i s.1 = 2)).card := by
      refine Finset.card_bij
        (fun k _ => ⟨⟨2 * i + k.val, by have := k.isLt; omega⟩, by have := k.isLt; dsimp; omega⟩) ?_ ?_ ?_
      · intro k _
        rw [Finset.mem_filter, q17]
        exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro k1 _ k2 _ h
        have hv := congrArg (fun z : q8 i => z.1.val) h
        ext; dsimp at hv; omega
      · intro s hs
        rw [Finset.mem_filter, q17] at hs
        have hs_lt := s.1.isLt
        exact ⟨⟨s.1.val - 2 * i, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
    simpa using hbij.symm

private lemma q44 {i : ℕ} (hi : 2 ≤ i) (s : q8 i) :
    ((q10 i).neighborFinset s).card =
      if q7 i s.1 = 0 then i - 1 else i := by
  let sY : Fin (3 * i - 1) := ⟨2 * i - 1, by omega⟩
  have hbij : ((q10 i).neighborFinset s).card =
      (((q6 i).neighborFinset s.1).erase sY).card := by
    refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
    · intro t ht
      rw [mem_neighborFinset] at ht
      refine Finset.mem_erase.mpr ⟨fun h => t.2 (congrArg Fin.val h), ?_⟩
      rw [mem_neighborFinset]; exact ht
    · intro t1 _ t2 _ h
      exact Subtype.ext h
    · intro t ht
      obtain ⟨hne, hadj⟩ := Finset.mem_erase.mp ht
      rw [mem_neighborFinset] at hadj
      refine ⟨⟨t, fun hv => hne (Fin.ext hv)⟩, ?_, rfl⟩
      rw [mem_neighborFinset]; exact hadj
  rw [hbij]
  have hdeg := q20 (by omega : 1 ≤ i) s.1
  by_cases hp0 : q7 i s.1 = 0
  · rw [if_pos hp0]
    have hmem : sY ∈ (q6 i).neighborFinset s.1 := by
      rw [mem_neighborFinset]; exact (q38 hi s.1).mpr hp0
    rw [Finset.card_erase_of_mem hmem, hdeg]
  · rw [if_neg hp0]
    have hnot : sY ∉ (q6 i).neighborFinset s.1 := by
      rw [mem_neighborFinset, q38 hi s.1]; exact hp0
    rw [Finset.erase_eq_of_notMem hnot, hdeg]

private lemma q45 {i : ℕ} (hi : 2 ≤ i) :
    (∑ s ∈ Finset.univ.filter (fun s : q8 i => q7 i s.1 = 0),
      q42 i s = 3 * i - 2) ∧
    (∑ s ∈ Finset.univ.filter (fun s : q8 i => q7 i s.1 = 1),
      q42 i s = 3 * i - 3) ∧
    (∑ s ∈ Finset.univ.filter (fun s : q8 i => q7 i s.1 = 2),
      q42 i s = 3 * i - 3) ∧
    (∀ s : q8 i,
      ∑ t ∈ (q10 i).neighborFinset s, q42 i t =
        if q7 i s.1 = 0 then 3 * i - 3 else 3 * i - 1) := by
  obtain ⟨hc0, hc1, hc2⟩ := q43 hi
  let p0 : q8 i := ⟨⟨0, by omega⟩, by dsimp; omega⟩
  let pX : q8 i := ⟨⟨i - 1, by omega⟩, by dsimp; omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmem0 : p0 ∈ Finset.univ.filter (fun s : q8 i => q7 i s.1 = 0) := by
      rw [Finset.mem_filter, q15]; exact ⟨Finset.mem_univ _, by dsimp [p0]; omega⟩
    have hmemX : pX ∈ Finset.univ.filter (fun s : q8 i => q7 i s.1 = 0) := by
      rw [Finset.mem_filter, q15]; exact ⟨Finset.mem_univ _, by dsimp [pX]; omega⟩
    have hne : p0 ≠ pX := by
      intro h; have := congrArg (fun z : q8 i => z.1.val) h; dsimp [p0, pX] at this; omega
    rw [q35 _ p0 pX hmem0 hmemX hne _ 2 3
      (by simp [q42, p0]) (by simp [q42, pX]) (by
      intro x _ hx0 hxX
      have hv0 : x.1.val ≠ 0 := fun h => hx0 (Subtype.ext (Fin.ext h))
      have hvX : x.1.val ≠ i - 1 := fun h => hxX (Subtype.ext (Fin.ext h))
      simp [q42, hv0, hvX]), hc0]
    omega
  · rw [q33 _ _ 3 (by
      intro x hx
      rw [Finset.mem_filter, q16] at hx
      simp [q42]; omega), hc1]
    omega
  · rw [q33 _ _ 3 (by
      intro x hx
      rw [Finset.mem_filter, q17] at hx
      simp [q42]; omega), hc2]
    omega
  · intro s
    have hdeg := q44 hi s
    have hadj0 : (q10 i).Adj s p0 ↔ q7 i s.1 = 1 :=
      q37 hi s.1
    have hadjX : (q10 i).Adj s pX ↔ q7 i s.1 = 2 := by
      change (q6 i).Adj s.1 ⟨i - 1, by omega⟩ ↔ _
      rw [q39 hi s.1]
      exact ⟨fun h => h.resolve_left s.2, Or.inr⟩
    by_cases hp0 : q7 i s.1 = 0
    · rw [if_pos hp0] at hdeg ⊢
      have hnot0 : p0 ∉ (q10 i).neighborFinset s := by
        rw [mem_neighborFinset, hadj0, hp0]; decide
      have hnotX : pX ∉ (q10 i).neighborFinset s := by
        rw [mem_neighborFinset, hadjX, hp0]; decide
      rw [q33 _ _ 3 (by
        intro t ht
        have hne0 : t ≠ p0 := fun h => hnot0 (h ▸ ht)
        have hneX : t ≠ pX := fun h => hnotX (h ▸ ht)
        have ht0 : t.1.val ≠ 0 := fun h => hne0 (Subtype.ext (Fin.ext h))
        have htX : t.1.val ≠ i - 1 := fun h => hneX (Subtype.ext (Fin.ext h))
        simp [q42, ht0, htX]), hdeg]
      omega
    · rw [if_neg hp0] at hdeg ⊢
      by_cases hp1 : q7 i s.1 = 1
      · have hmem0 : p0 ∈ (q10 i).neighborFinset s := by
          rw [mem_neighborFinset]; exact hadj0.mpr hp1
        have hnotX : pX ∉ (q10 i).neighborFinset s := by
          rw [mem_neighborFinset, hadjX, hp1]; decide
        rw [q34 _ p0 hmem0 _ 2 3 (by simp [q42, p0]) (by
          intro t ht hne0
          have hneX : t ≠ pX := fun h => hnotX (h ▸ ht)
          have ht0 : t.1.val ≠ 0 := fun h => hne0 (Subtype.ext (Fin.ext h))
          have htX : t.1.val ≠ i - 1 := fun h => hneX (Subtype.ext (Fin.ext h))
          simp [q42, ht0, htX]), hdeg]
        omega
      · have hp2 : q7 i s.1 = 2 := by
          rw [q15] at hp0
          rw [q16] at hp1
          rw [q17]
          omega
        have hmemX : pX ∈ (q10 i).neighborFinset s := by
          rw [mem_neighborFinset]; exact hadjX.mpr hp2
        have hnot0 : p0 ∉ (q10 i).neighborFinset s := by
          rw [mem_neighborFinset, hadj0, hp2]; decide
        rw [q34 _ pX hmemX _ 2 3 (by simp [q42, pX]) (by
          intro t ht hneX
          have hne0 : t ≠ p0 := fun h => hnot0 (h ▸ ht)
          have ht0 : t.1.val ≠ 0 := fun h => hne0 (Subtype.ext (Fin.ext h))
          have htX : t.1.val ≠ i - 1 := fun h => hneX (Subtype.ext (Fin.ext h))
          simp [q42, ht0, htX]), hdeg]
        omega

private def q46 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {i : ℕ} {hasY isPrime : Bool}
    (S : VegaShell G i hasY isPrime)
    (wx wy wa wb wc wu wv ww : ℕ)
    (wIn : {p : V // p ∈ S.X ∪ S.Y ∪ S.Z} → ℕ) (p : V) : ℕ :=
  if p = S.x then wx
  else if S.oy = some p then wy
  else if p = S.a then wa
  else if p = S.b then wb
  else if p = S.c then wc
  else if p = S.u then wu
  else if p = S.v then wv
  else if p = S.w then ww
  else if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩
  else 0

private lemma q47 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {i : ℕ} {hasY isPrime : Bool}
    (S : VegaShell G i hasY isPrime)
    (K wx wy wa wb wc wu wv ww sx sy sz nx ny nz : ℕ)
    (wIn : {p : V // p ∈ S.X ∪ S.Y ∪ S.Z} → ℕ)
    (hK : 2 ≤ K)
    (hsx : ∑ p ∈ S.X, (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) = sx)
    (hsy : ∑ p ∈ S.Y, (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) = sy)
    (hsz : ∑ p ∈ S.Z, (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) = sz)
    (hnx : ∀ q ∈ S.X, ∑ p ∈ (G.neighborFinset q) ∩ (S.X ∪ S.Y ∪ S.Z),
      (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) = nx)
    (hny : ∀ q ∈ S.Y, ∑ p ∈ (G.neighborFinset q) ∩ (S.X ∪ S.Y ∪ S.Z),
      (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) = ny)
    (hnz : ∀ q ∈ S.Z, ∑ p ∈ (G.neighborFinset q) ∩ (S.X ∪ S.Y ∪ S.Z),
      (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) = nz)
    (htot : wx + (if hasY then wy else 0) + wa + wb + wc + wu + wv + ww + sx + sy + sz = 3 * K - 1)
    (hdx : wa + wb + wc + (if hasY then wy else 0) = K)
    (hdy : hasY = true → wx + wu + wv + ww = K)
    (hda : wx + wv + ww + sx = K)
    (hdb : wx + wu + ww + sy = K)
    (hdc : wx + wu + wv + sz = K)
    (hdu : (if hasY then wy else 0) + wb + wc + sx = K)
    (hdv : (if hasY then wy else 0) + wa + wc + sy = K)
    (hdw : (if hasY then wy else 0) + wa + wb + sz = K)
    (hdX : wa + wu + nx = K)
    (hdY : wb + wv + ny = K)
    (hdZ : wc + ww + nz = K) :
    q12 G := by
  set L : List V := [S.x, S.a, S.b, S.c, S.u, S.v, S.w] ++ S.oy.toList with hL_def
  let I : Finset V := S.X ∪ S.Y ∪ S.Z
  have hnodup : L.Nodup := S.outer_nodup
  have hdisjI : ∀ p ∈ L, p ∉ I := by
    intro p hp hI
    simp only [I, Finset.mem_union] at hI
    rcases hI with (hX | hY) | hZ
    · exact S.disj_outer_X p hp hX
    · exact S.disj_outer_Y p hp hY
    · exact S.disj_outer_Z p hp hZ
  have hbase_nodup : [S.x, S.a, S.b, S.c, S.u, S.v, S.w].Nodup :=
    (List.nodup_append.mp hnodup).1
  have hoy_disj : ∀ y, S.oy = some y → y ∉ [S.x, S.a, S.b, S.c, S.u, S.v, S.w] := by
    intro y hy hmem
    have hdisj := (List.nodup_append.mp hnodup).2.2
    exact hdisj y hmem y (by simp [hy]) rfl
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_false_eq_true, List.nodup_nil, and_true] at hbase_nodup
  simp only [not_or] at hbase_nodup
  obtain ⟨⟨hxa, hxb, hxc, hxu, hxv, hxw⟩,
          ⟨hab, hac, hau, hav, haw⟩,
          ⟨hbc, hbu, hbv, hbw⟩,
          ⟨hcu, hcv, hcw⟩,
          ⟨huv, huw⟩, hvw⟩ := hbase_nodup
  let f : V → ℕ := q46 S wx wy wa wb wc wu wv ww wIn
  have hfx : f S.x = wx := by simp [f, q46]
  have hfy : ∀ y, S.oy = some y → f y = wy := by
    intro y hy
    have hny := hoy_disj y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hny
    simp [f, q46, hy, hny.1]
  have hfa : f S.a = wa := by
    have hna : S.oy ≠ some S.a := fun h => hoy_disj S.a h (by simp)
    simp [f, q46, Ne.symm hxa, hna]
  have hfb : f S.b = wb := by
    have hnb : S.oy ≠ some S.b := fun h => hoy_disj S.b h (by simp)
    simp [f, q46, Ne.symm hxb, hnb, Ne.symm hab]
  have hfc : f S.c = wc := by
    have hnc : S.oy ≠ some S.c := fun h => hoy_disj S.c h (by simp)
    simp [f, q46, Ne.symm hxc, hnc, Ne.symm hac, Ne.symm hbc]
  have hfu : f S.u = wu := by
    have hnu : S.oy ≠ some S.u := fun h => hoy_disj S.u h (by simp)
    simp [f, q46, Ne.symm hxu, hnu, Ne.symm hau, Ne.symm hbu, Ne.symm hcu]
  have hfv : f S.v = wv := by
    have hnv : S.oy ≠ some S.v := fun h => hoy_disj S.v h (by simp)
    simp [f, q46, Ne.symm hxv, hnv, Ne.symm hav, Ne.symm hbv, Ne.symm hcv, Ne.symm huv]
  have hfw : f S.w = ww := by
    have hnw : S.oy ≠ some S.w := fun h => hoy_disj S.w h (by simp)
    simp [f, q46, Ne.symm hxw, hnw, Ne.symm haw, Ne.symm hbw, Ne.symm hcw, Ne.symm huw, Ne.symm hvw]
  have hfI : ∀ p, (h : p ∈ I) → f p = wIn ⟨p, h⟩ := by
    intro p hp
    have hnotL : p ∉ L := fun hL => hdisjI p hL hp
    have hpx : p ≠ S.x := fun h => hnotL (by simp [hL_def, h])
    have hpa : p ≠ S.a := fun h => hnotL (by simp [hL_def, h])
    have hpb : p ≠ S.b := fun h => hnotL (by simp [hL_def, h])
    have hpc : p ≠ S.c := fun h => hnotL (by simp [hL_def, h])
    have hpu : p ≠ S.u := fun h => hnotL (by simp [hL_def, h])
    have hpv : p ≠ S.v := fun h => hnotL (by simp [hL_def, h])
    have hpw : p ≠ S.w := fun h => hnotL (by simp [hL_def, h])
    have hpy : S.oy ≠ some p := fun h => hnotL (by simp [hL_def, h])
    simp only [f, q46, hpx, hpa, hpb, hpc, hpu, hpv, hpw, hpy, ite_false]
    rw [dif_pos (show p ∈ S.X ∪ S.Y ∪ S.Z from hp)]
  have hsumX : ∑ p ∈ S.X, f p = sx := by
    rw [← hsx]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpI : p ∈ I := Finset.mem_union_left _ (Finset.mem_union_left _ hp)
    rw [hfI p hpI, dif_pos hpI]
  have hsumY : ∑ p ∈ S.Y, f p = sy := by
    rw [← hsy]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpI : p ∈ I := Finset.mem_union_left _ (Finset.mem_union_right _ hp)
    rw [hfI p hpI, dif_pos hpI]
  have hsumZ : ∑ p ∈ S.Z, f p = sz := by
    rw [← hsz]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpI : p ∈ I := Finset.mem_union_right _ hp
    rw [hfI p hpI, dif_pos hpI]
  have hsumI : ∑ p ∈ I, f p = sx + sy + sz := by
    have hXY : Disjoint S.X S.Y := S.disj_XY
    have hXYZ : Disjoint (S.X ∪ S.Y) S.Z :=
      Finset.disjoint_union_left.mpr ⟨S.disj_XZ, S.disj_YZ⟩
    simp only [I]
    rw [Finset.sum_union hXYZ, Finset.sum_union hXY, hsumX, hsumY, hsumZ]
  have hsum_oy : ∑ p ∈ S.oy.toList.toFinset, f p = if hasY then wy else 0 := by
    cases hoy : S.oy with
    | none =>
      have hfalse : hasY = false := by simpa [hoy] using S.hoy.symm
      simp [hfalse]
    | some y =>
      have htrue : hasY = true := by simpa [hoy] using S.hoy.symm
      simp [htrue, hfy y hoy]
  have hdisj_base_oy :
      Disjoint ({S.x, S.a, S.b, S.c, S.u, S.v, S.w} : Finset V) S.oy.toList.toFinset := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    cases hoy : S.oy with
    | none => simp [hoy] at hp2
    | some y =>
      have hpy : p = y := by simpa [hoy] using hp2
      subst hpy
      exact hoy_disj p hoy (by simpa using hp1)
  have hdisj_L_I : Disjoint L.toFinset I := by
    rw [Finset.disjoint_left]
    intro p hp
    exact hdisjI p (List.mem_toFinset.mp hp)
  have huniv : L.toFinset ∪ I = Finset.univ := by
    ext p
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_univ, iff_true, I]
    rcases S.cover p with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr h)
  have hsum_L : ∑ p ∈ L.toFinset, f p =
      wx + (if hasY then wy else 0) + wa + wb + wc + wu + wv + ww := by
    have hLset : L.toFinset = {S.x, S.a, S.b, S.c, S.u, S.v, S.w} ∪ S.oy.toList.toFinset := by
      ext p; simp [hL_def]
    rw [hLset, Finset.sum_union hdisj_base_oy, hsum_oy]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
      Finset.sum_singleton, hxa, hxb, hxc, hxu, hxv, hxw, hab, hac, hau, hav, haw,
      hbc, hbu, hbv, hbw, hcu, hcv, hcw, huv, huw, hvw, not_false_eq_true, and_self,
      hfx, hfa, hfb, hfc, hfu, hfv, hfw]
    ring
  have hadj_inner_outer : ∀ p ∈ I, ∀ q ∈ L,
      G.Adj p q ↔
        (p ∈ S.X ∧ (q = S.a ∨ q = S.u)) ∨
        (p ∈ S.Y ∧ (q = S.b ∨ q = S.v)) ∨
        (p ∈ S.Z ∧ (q = S.c ∨ q = S.w)) := by
    intro p hpI q hqL
    have hpnotL : p ∉ L := fun h => hdisjI p h hpI
    have hpx : p ≠ S.x := fun h => hpnotL (by simp [hL_def, h])
    have hpa : p ≠ S.a := fun h => hpnotL (by simp [hL_def, h])
    have hpb : p ≠ S.b := fun h => hpnotL (by simp [hL_def, h])
    have hpc : p ≠ S.c := fun h => hpnotL (by simp [hL_def, h])
    have hpu : p ≠ S.u := fun h => hpnotL (by simp [hL_def, h])
    have hpv : p ≠ S.v := fun h => hpnotL (by simp [hL_def, h])
    have hpw : p ≠ S.w := fun h => hpnotL (by simp [hL_def, h])
    have hpy : S.oy ≠ some p := fun h => hpnotL (by simp [hL_def, h])
    simp only [hL_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hqL
    rcases hqL with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hqoy
    · rw [G.adj_comm, S.adj_x]; simp [hpa, hpb, hpc, hpy, hxa, hxb, hxc, hxu, hxv, hxw]
    · rw [G.adj_comm, S.adj_a]; simp [hpx, hpv, hpw, hab, hac, hav, haw]
    · rw [G.adj_comm, S.adj_b]; simp [hpx, hpu, hpw, Ne.symm hab, hbc, hbu, hbw]
    · rw [G.adj_comm, S.adj_c]; simp [hpx, hpu, hpv, Ne.symm hac, Ne.symm hbc, hcu, hcv]
    · rw [G.adj_comm, S.adj_u]; simp [hpy, hpb, hpc, Ne.symm hbu, Ne.symm hcu, huv, huw]
    · rw [G.adj_comm, S.adj_v]; simp [hpy, hpa, hpc, Ne.symm hav, Ne.symm hcv, Ne.symm huv, hvw]
    · rw [G.adj_comm, S.adj_w]; simp [hpy, hpa, hpb, Ne.symm haw, Ne.symm hbw, Ne.symm huw, Ne.symm hvw]
    · have hoy := Option.mem_toList.mp hqoy
      have hnot := hoy_disj q hoy
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
      rw [G.adj_comm, S.adj_y q hoy]
      simp [hpx, hpu, hpv, hpw, hnot]
  refine ⟨K, f, hK, ?_, ?_⟩
  · rw [← huniv, Finset.sum_union hdisj_L_I, hsum_L, hsumI, ← htot]
    ring
  · intro p
    have hne_oy_part : ∀ (T : Finset V), (∀ q ∈ L, q ∉ T) → Disjoint S.oy.toList.toFinset T := by
      intro T hT
      rw [Finset.disjoint_left]
      intro q hq
      exact hT q (by simp [hL_def, List.mem_toFinset.mp hq])
    rcases S.cover p with hpL | hpX | hpY | hpZ
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpL
      rcases hpL with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hpoy
      · -- p = S.x
        have hnf : G.neighborFinset S.x = {S.a, S.b, S.c} ∪ S.oy.toList.toFinset := by
          ext q
          simp only [mem_neighborFinset, S.adj_x, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, List.mem_toFinset, Option.mem_toList, or_assoc]
        have hd : Disjoint ({S.a, S.b, S.c} : Finset V) S.oy.toList.toFinset := by
          refine Finset.disjoint_of_subset_left ?_ hdisj_base_oy
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hq with rfl | rfl | rfl <;> simp
        rw [hnf, Finset.sum_union hd, hsum_oy]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
          Finset.sum_singleton, hab, hac, hbc, not_false_eq_true, and_self, hfa, hfb, hfc]
        rw [← hdx]; ring
      · -- p = S.a
        have hnf : G.neighborFinset S.a = {S.x, S.v, S.w} ∪ S.X := by
          ext q; simp [mem_neighborFinset, S.adj_a]
        have hd : Disjoint ({S.x, S.v, S.w} : Finset V) S.X := by
          rw [Finset.disjoint_left]
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          exact S.disj_outer_X q (by rcases hq with rfl | rfl | rfl <;> simp)
        rw [hnf, Finset.sum_union hd, hsumX]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
          Finset.sum_singleton, hxv, hxw, hvw, not_false_eq_true, and_self, hfx, hfv, hfw]
        rw [← hda]; ring
      · -- p = S.b
        have hnf : G.neighborFinset S.b = {S.x, S.u, S.w} ∪ S.Y := by
          ext q; simp [mem_neighborFinset, S.adj_b]
        have hd : Disjoint ({S.x, S.u, S.w} : Finset V) S.Y := by
          rw [Finset.disjoint_left]
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          exact S.disj_outer_Y q (by rcases hq with rfl | rfl | rfl <;> simp)
        rw [hnf, Finset.sum_union hd, hsumY]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
          Finset.sum_singleton, hxu, hxw, huw, not_false_eq_true, and_self, hfx, hfu, hfw]
        rw [← hdb]; ring
      · -- p = S.c
        have hnf : G.neighborFinset S.c = {S.x, S.u, S.v} ∪ S.Z := by
          ext q; simp [mem_neighborFinset, S.adj_c]
        have hd : Disjoint ({S.x, S.u, S.v} : Finset V) S.Z := by
          rw [Finset.disjoint_left]
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          exact S.disj_outer_Z q (by rcases hq with rfl | rfl | rfl <;> simp)
        rw [hnf, Finset.sum_union hd, hsumZ]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
          Finset.sum_singleton, hxu, hxv, huv, not_false_eq_true, and_self, hfx, hfu, hfv]
        rw [← hdc]; ring
      · -- p = S.u
        have hnf : G.neighborFinset S.u = ({S.b, S.c} ∪ S.oy.toList.toFinset) ∪ S.X := by
          ext q
          simp only [mem_neighborFinset, S.adj_u, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, List.mem_toFinset, Option.mem_toList]
          constructor
          · rintro (h | h | h | h)
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl (Or.inl h))
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inr h
          · rintro (((h | h) | h) | h)
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr h))
        have hd1 : Disjoint ({S.b, S.c} : Finset V) S.oy.toList.toFinset := by
          refine Finset.disjoint_of_subset_left ?_ hdisj_base_oy
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hq with rfl | rfl <;> simp
        have hd2 : Disjoint ({S.b, S.c} ∪ S.oy.toList.toFinset) S.X := by
          rw [Finset.disjoint_union_left]
          refine ⟨?_, hne_oy_part S.X S.disj_outer_X⟩
          rw [Finset.disjoint_left]
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          exact S.disj_outer_X q (by rcases hq with rfl | rfl <;> simp)
        rw [hnf, Finset.sum_union hd2, Finset.sum_union hd1, hsum_oy, hsumX]
        simp only [Finset.sum_insert, Finset.mem_singleton, hbc, not_false_eq_true,
          Finset.sum_singleton, hfb, hfc]
        rw [← hdu]; ring
      · -- p = S.v
        have hnf : G.neighborFinset S.v = ({S.a, S.c} ∪ S.oy.toList.toFinset) ∪ S.Y := by
          ext q
          simp only [mem_neighborFinset, S.adj_v, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, List.mem_toFinset, Option.mem_toList]
          constructor
          · rintro (h | h | h | h)
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl (Or.inl h))
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inr h
          · rintro (((h | h) | h) | h)
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr h))
        have hd1 : Disjoint ({S.a, S.c} : Finset V) S.oy.toList.toFinset := by
          refine Finset.disjoint_of_subset_left ?_ hdisj_base_oy
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hq with rfl | rfl <;> simp
        have hd2 : Disjoint ({S.a, S.c} ∪ S.oy.toList.toFinset) S.Y := by
          rw [Finset.disjoint_union_left]
          refine ⟨?_, hne_oy_part S.Y S.disj_outer_Y⟩
          rw [Finset.disjoint_left]
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          exact S.disj_outer_Y q (by rcases hq with rfl | rfl <;> simp)
        rw [hnf, Finset.sum_union hd2, Finset.sum_union hd1, hsum_oy, hsumY]
        simp only [Finset.sum_insert, Finset.mem_singleton, hac, not_false_eq_true,
          Finset.sum_singleton, hfa, hfc]
        rw [← hdv]; ring
      · -- p = S.w
        have hnf : G.neighborFinset S.w = ({S.a, S.b} ∪ S.oy.toList.toFinset) ∪ S.Z := by
          ext q
          simp only [mem_neighborFinset, S.adj_w, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, List.mem_toFinset, Option.mem_toList]
          constructor
          · rintro (h | h | h | h)
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl (Or.inl h))
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inr h
          · rintro (((h | h) | h) | h)
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr h))
        have hd1 : Disjoint ({S.a, S.b} : Finset V) S.oy.toList.toFinset := by
          refine Finset.disjoint_of_subset_left ?_ hdisj_base_oy
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hq with rfl | rfl <;> simp
        have hd2 : Disjoint ({S.a, S.b} ∪ S.oy.toList.toFinset) S.Z := by
          rw [Finset.disjoint_union_left]
          refine ⟨?_, hne_oy_part S.Z S.disj_outer_Z⟩
          rw [Finset.disjoint_left]
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          exact S.disj_outer_Z q (by rcases hq with rfl | rfl <;> simp)
        rw [hnf, Finset.sum_union hd2, Finset.sum_union hd1, hsum_oy, hsumZ]
        simp only [Finset.sum_insert, Finset.mem_singleton, hab, not_false_eq_true,
          Finset.sum_singleton, hfa, hfb]
        rw [← hdw]; ring
      · -- p ∈ S.oy.toList
        have hoy : S.oy = some p := Option.mem_toList.mp hpoy
        have htrue : hasY = true := by simpa [hoy] using S.hoy.symm
        have hnf : G.neighborFinset p = {S.x, S.u, S.v, S.w} := by
          ext q; simp [mem_neighborFinset, S.adj_y p hoy]
        rw [hnf]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
          Finset.sum_singleton, hxu, hxv, hxw, huv, huw, hvw, not_false_eq_true, and_self,
          hfx, hfu, hfv, hfw]
        rw [← hdy htrue]; ring
    · -- p ∈ S.X
      have hpI : p ∈ I := Finset.mem_union_left _ (Finset.mem_union_left _ hpX)
      have hpnotY : p ∉ S.Y := Finset.disjoint_left.mp S.disj_XY hpX
      have hpnotZ : p ∉ S.Z := Finset.disjoint_left.mp S.disj_XZ hpX
      have hnf : G.neighborFinset p = {S.a, S.u} ∪ (G.neighborFinset p ∩ I) := by
        ext q
        simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_inter]
        by_cases hqI : q ∈ I
        · have hqa : q ≠ S.a := fun h => hdisjI S.a (by simp [hL_def]) (h ▸ hqI)
          have hqu : q ≠ S.u := fun h => hdisjI S.u (by simp [hL_def]) (h ▸ hqI)
          simp [hqI, hqa, hqu]
        · have hqL : q ∈ L := by
            rcases S.cover q with h | h | h | h
            · exact h
            · exact absurd (Finset.mem_union_left _ (Finset.mem_union_left _ h)) hqI
            · exact absurd (Finset.mem_union_left _ (Finset.mem_union_right _ h)) hqI
            · exact absurd (Finset.mem_union_right _ h) hqI
          rw [hadj_inner_outer p hpI q hqL]
          simp [hqI, hpX, hpnotY, hpnotZ]
      have hd : Disjoint ({S.a, S.u} : Finset V) (G.neighborFinset p ∩ I) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq1
        exact hdisjI q (by rcases hq1 with rfl | rfl <;> simp [hL_def])
          (Finset.mem_inter.mp hq2).2
      rw [hnf, Finset.sum_union hd]
      have hsum_in : ∑ q ∈ G.neighborFinset p ∩ I, f q = nx := by
        rw [← hnx p hpX]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqI := (Finset.mem_inter.mp hq).2
        rw [hfI q hqI, dif_pos hqI]
      rw [hsum_in]
      simp only [Finset.sum_insert, Finset.mem_singleton, hau, not_false_eq_true,
        Finset.sum_singleton, hfa, hfu]
      rw [← hdX]
    · -- p ∈ S.Y
      have hpI : p ∈ I := Finset.mem_union_left _ (Finset.mem_union_right _ hpY)
      have hpnotX : p ∉ S.X := Finset.disjoint_right.mp S.disj_XY hpY
      have hpnotZ : p ∉ S.Z := Finset.disjoint_left.mp S.disj_YZ hpY
      have hnf : G.neighborFinset p = {S.b, S.v} ∪ (G.neighborFinset p ∩ I) := by
        ext q
        simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_inter]
        by_cases hqI : q ∈ I
        · have hqb : q ≠ S.b := fun h => hdisjI S.b (by simp [hL_def]) (h ▸ hqI)
          have hqv : q ≠ S.v := fun h => hdisjI S.v (by simp [hL_def]) (h ▸ hqI)
          simp [hqI, hqb, hqv]
        · have hqL : q ∈ L := by
            rcases S.cover q with h | h | h | h
            · exact h
            · exact absurd (Finset.mem_union_left _ (Finset.mem_union_left _ h)) hqI
            · exact absurd (Finset.mem_union_left _ (Finset.mem_union_right _ h)) hqI
            · exact absurd (Finset.mem_union_right _ h) hqI
          rw [hadj_inner_outer p hpI q hqL]
          simp [hqI, hpY, hpnotX, hpnotZ]
      have hd : Disjoint ({S.b, S.v} : Finset V) (G.neighborFinset p ∩ I) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq1
        exact hdisjI q (by rcases hq1 with rfl | rfl <;> simp [hL_def])
          (Finset.mem_inter.mp hq2).2
      rw [hnf, Finset.sum_union hd]
      have hsum_in : ∑ q ∈ G.neighborFinset p ∩ I, f q = ny := by
        rw [← hny p hpY]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqI := (Finset.mem_inter.mp hq).2
        rw [hfI q hqI, dif_pos hqI]
      rw [hsum_in]
      simp only [Finset.sum_insert, Finset.mem_singleton, hbv, not_false_eq_true,
        Finset.sum_singleton, hfb, hfv]
      rw [← hdY]
    · -- p ∈ S.Z
      have hpI : p ∈ I := Finset.mem_union_right _ hpZ
      have hpnotX : p ∉ S.X := Finset.disjoint_right.mp S.disj_XZ hpZ
      have hpnotY : p ∉ S.Y := Finset.disjoint_right.mp S.disj_YZ hpZ
      have hnf : G.neighborFinset p = {S.c, S.w} ∪ (G.neighborFinset p ∩ I) := by
        ext q
        simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_inter]
        by_cases hqI : q ∈ I
        · have hqc : q ≠ S.c := fun h => hdisjI S.c (by simp [hL_def]) (h ▸ hqI)
          have hqw : q ≠ S.w := fun h => hdisjI S.w (by simp [hL_def]) (h ▸ hqI)
          simp [hqI, hqc, hqw]
        · have hqL : q ∈ L := by
            rcases S.cover q with h | h | h | h
            · exact h
            · exact absurd (Finset.mem_union_left _ (Finset.mem_union_left _ h)) hqI
            · exact absurd (Finset.mem_union_left _ (Finset.mem_union_right _ h)) hqI
            · exact absurd (Finset.mem_union_right _ h) hqI
          rw [hadj_inner_outer p hpI q hqL]
          simp [hqI, hpZ, hpnotX, hpnotY]
      have hd : Disjoint ({S.c, S.w} : Finset V) (G.neighborFinset p ∩ I) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq1
        exact hdisjI q (by rcases hq1 with rfl | rfl <;> simp [hL_def])
          (Finset.mem_inter.mp hq2).2
      rw [hnf, Finset.sum_union hd]
      have hsum_in : ∑ q ∈ G.neighborFinset p ∩ I, f q = nz := by
        rw [← hnz p hpZ]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqI := (Finset.mem_inter.mp hq).2
        rw [hfI q hqI, dif_pos hqI]
      rw [hsum_in]
      simp only [Finset.sum_insert, Finset.mem_singleton, hcw, not_false_eq_true,
        Finset.sum_singleton, hfc, hfw]
      rw [← hdZ]

theorem q48 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {i : ℕ} {hasY isPrime : Bool}
    (S : VegaShell G i hasY isPrime) : q12 G := by
  have hi := S.hi
  rcases S.inner_iso with ⟨_, e, he_adj, he_part⟩ | ⟨_, e, he_adj, he_part⟩
  · -- isPrime = false (inner graph is q6 i)
    obtain ⟨hX_sum, hY_sum, hZ_sum, hN_sum⟩ := q41 hi
    let wIn : {p : V // p ∈ S.X ∪ S.Y ∪ S.Z} → ℕ := fun q => q40 i (e.symm q)
    have hpart_sum : ∀ (T : Finset V) (k : Fin 3),
        (∀ s : Fin (3 * i - 1), (e s).1 ∈ T ↔ q7 i s = k) →
        (T ⊆ S.X ∪ S.Y ∪ S.Z) →
        ∑ p ∈ T, (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) =
          ∑ s ∈ Finset.univ.filter (fun s : Fin (3 * i - 1) => q7 i s = k),
            q40 i s := by
      intro T k hT hsub
      refine Finset.sum_bij (fun p hp => e.symm ⟨p, hsub hp⟩) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hT]
        simpa using hp
      · intro p1 hp1 p2 hp2 h
        have := e.symm.injective h
        exact congrArg Subtype.val this
      · intro s hs
        rw [Finset.mem_filter] at hs
        refine ⟨(e s).1, (hT s).mpr hs.2, ?_⟩
        simp
      · intro p hp
        rw [dif_pos (hsub hp)]
    have hsx : ∑ p ∈ S.X, (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) = 3 * i - 2 := by
      rw [hpart_sum S.X 0 (fun s => (he_part s).1) (fun p hp => by simp [hp]), hX_sum]
    have hsy : ∑ p ∈ S.Y, (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) = 3 * i - 2 := by
      rw [hpart_sum S.Y 1 (fun s => (he_part s).2.1) (fun p hp => by simp [hp]), hY_sum]
    have hsz : ∑ p ∈ S.Z, (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) = 3 * i - 3 := by
      rw [hpart_sum S.Z 2 (fun s => (he_part s).2.2) (fun p hp => by simp [hp]), hZ_sum]
    have hnb_sum : ∀ (q : V) (hq : q ∈ S.X ∪ S.Y ∪ S.Z),
        ∑ p ∈ G.neighborFinset q ∩ (S.X ∪ S.Y ∪ S.Z),
          (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) =
          ∑ t ∈ (q6 i).neighborFinset (e.symm ⟨q, hq⟩), q40 i t := by
      intro q hq
      refine Finset.sum_bij (fun p hp => e.symm ⟨p, (Finset.mem_inter.mp hp).2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hadj, hpI⟩ := Finset.mem_inter.mp hp
        rw [mem_neighborFinset] at hadj ⊢
        rw [he_adj]
        simpa using hadj
      · intro p1 hp1 p2 hp2 h
        exact congrArg Subtype.val (e.symm.injective h)
      · intro t ht
        rw [mem_neighborFinset] at ht
        refine ⟨(e t).1, ?_, by simp⟩
        rw [Finset.mem_inter, mem_neighborFinset]
        refine ⟨?_, (e t).2⟩
        have := (he_adj (e.symm ⟨q, hq⟩) t).mp ht
        simpa using this
      · intro p hp
        rw [dif_pos (Finset.mem_inter.mp hp).2]
    have hnx : ∀ q ∈ S.X, ∑ p ∈ G.neighborFinset q ∩ (S.X ∪ S.Y ∪ S.Z),
        (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) = 3 * i - 2 := by
      intro q hq
      have hqI : q ∈ S.X ∪ S.Y ∪ S.Z := by simp [hq]
      rw [hnb_sum q hqI, hN_sum]
      have hp0 : q7 i (e.symm ⟨q, hqI⟩) = 0 := by
        rw [← (he_part (e.symm ⟨q, hqI⟩)).1]; simpa using hq
      rw [if_neg (by rw [hp0]; decide)]
    have hny : ∀ q ∈ S.Y, ∑ p ∈ G.neighborFinset q ∩ (S.X ∪ S.Y ∪ S.Z),
        (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) = 3 * i - 2 := by
      intro q hq
      have hqI : q ∈ S.X ∪ S.Y ∪ S.Z := by simp [hq]
      rw [hnb_sum q hqI, hN_sum]
      have hp1 : q7 i (e.symm ⟨q, hqI⟩) = 1 := by
        rw [← (he_part (e.symm ⟨q, hqI⟩)).2.1]; simpa using hq
      rw [if_neg (by rw [hp1]; decide)]
    have hnz : ∀ q ∈ S.Z, ∑ p ∈ G.neighborFinset q ∩ (S.X ∪ S.Y ∪ S.Z),
        (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) = 3 * i := by
      intro q hq
      have hqI : q ∈ S.X ∪ S.Y ∪ S.Z := by simp [hq]
      rw [hnb_sum q hqI, hN_sum]
      have hp2 : q7 i (e.symm ⟨q, hqI⟩) = 2 := by
        rw [← (he_part (e.symm ⟨q, hqI⟩)).2.2]; simpa using hq
      rw [if_pos hp2]
    cases hasY
    · exact q47 S
        (9 * i - 7) 2 0 (3 * i - 2) (3 * i - 2) (3 * i - 3) (3 * i - 3) (3 * i - 3) (3 * i - 4)
        (3 * i - 2) (3 * i - 2) (3 * i - 3) (3 * i - 2) (3 * i - 2) (3 * i)
        wIn (by omega) hsx hsy hsz hnx hny hnz
        (by simp; omega) (by simp; omega) (by simp)
        (by omega) (by omega) (by omega)
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by omega) (by omega) (by omega)
    · exact q47 S
        (9 * i - 6) 1 1 (3 * i - 2) (3 * i - 2) (3 * i - 3) (3 * i - 2) (3 * i - 2) (3 * i - 3)
        (3 * i - 2) (3 * i - 2) (3 * i - 3) (3 * i - 2) (3 * i - 2) (3 * i)
        wIn (by omega) hsx hsy hsz hnx hny hnz
        (by simp; omega) (by simp; omega) (by intro _; omega)
        (by omega) (by omega) (by omega)
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by omega) (by omega) (by omega)
  · -- isPrime = true (inner graph is q10 i)
    obtain ⟨hX_sum, hY_sum, hZ_sum, hN_sum⟩ := q45 hi
    let wIn : {p : V // p ∈ S.X ∪ S.Y ∪ S.Z} → ℕ := fun q => q42 i (e.symm q)
    have hpart_sum : ∀ (T : Finset V) (k : Fin 3),
        (∀ s : q8 i, (e s).1 ∈ T ↔ q7 i s.1 = k) →
        (T ⊆ S.X ∪ S.Y ∪ S.Z) →
        ∑ p ∈ T, (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) =
          ∑ s ∈ Finset.univ.filter (fun s : q8 i => q7 i s.1 = k),
            q42 i s := by
      intro T k hT hsub
      refine Finset.sum_bij (fun p hp => e.symm ⟨p, hsub hp⟩) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hT]
        simpa using hp
      · intro p1 hp1 p2 hp2 h
        have := e.symm.injective h
        exact congrArg Subtype.val this
      · intro s hs
        rw [Finset.mem_filter] at hs
        refine ⟨(e s).1, (hT s).mpr hs.2, ?_⟩
        simp
      · intro p hp
        rw [dif_pos (hsub hp)]
    have hsx : ∑ p ∈ S.X, (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) = 3 * i - 2 := by
      rw [hpart_sum S.X 0 (fun s => (he_part s).1) (fun p hp => by simp [hp]), hX_sum]
    have hsy : ∑ p ∈ S.Y, (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) = 3 * i - 3 := by
      rw [hpart_sum S.Y 1 (fun s => (he_part s).2.1) (fun p hp => by simp [hp]), hY_sum]
    have hsz : ∑ p ∈ S.Z, (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) = 3 * i - 3 := by
      rw [hpart_sum S.Z 2 (fun s => (he_part s).2.2) (fun p hp => by simp [hp]), hZ_sum]
    have hnb_sum : ∀ (q : V) (hq : q ∈ S.X ∪ S.Y ∪ S.Z),
        ∑ p ∈ G.neighborFinset q ∩ (S.X ∪ S.Y ∪ S.Z),
          (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) =
          ∑ t ∈ (q10 i).neighborFinset (e.symm ⟨q, hq⟩), q42 i t := by
      intro q hq
      refine Finset.sum_bij (fun p hp => e.symm ⟨p, (Finset.mem_inter.mp hp).2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hadj, hpI⟩ := Finset.mem_inter.mp hp
        rw [mem_neighborFinset] at hadj ⊢
        rw [he_adj]
        simpa using hadj
      · intro p1 hp1 p2 hp2 h
        exact congrArg Subtype.val (e.symm.injective h)
      · intro t ht
        rw [mem_neighborFinset] at ht
        refine ⟨(e t).1, ?_, by simp⟩
        rw [Finset.mem_inter, mem_neighborFinset]
        refine ⟨?_, (e t).2⟩
        have := (he_adj (e.symm ⟨q, hq⟩) t).mp ht
        simpa using this
      · intro p hp
        rw [dif_pos (Finset.mem_inter.mp hp).2]
    have hnx : ∀ q ∈ S.X, ∑ p ∈ G.neighborFinset q ∩ (S.X ∪ S.Y ∪ S.Z),
        (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) = 3 * i - 3 := by
      intro q hq
      have hqI : q ∈ S.X ∪ S.Y ∪ S.Z := by simp [hq]
      rw [hnb_sum q hqI, hN_sum]
      have hp0 : q7 i (e.symm ⟨q, hqI⟩).1 = 0 := by
        rw [← (he_part (e.symm ⟨q, hqI⟩)).1]; simpa using hq
      rw [if_pos hp0]
    have hny : ∀ q ∈ S.Y, ∑ p ∈ G.neighborFinset q ∩ (S.X ∪ S.Y ∪ S.Z),
        (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) = 3 * i - 1 := by
      intro q hq
      have hqI : q ∈ S.X ∪ S.Y ∪ S.Z := by simp [hq]
      rw [hnb_sum q hqI, hN_sum]
      have hp1 : q7 i (e.symm ⟨q, hqI⟩).1 = 1 := by
        rw [← (he_part (e.symm ⟨q, hqI⟩)).2.1]; simpa using hq
      rw [if_neg (by rw [hp1]; decide)]
    have hnz : ∀ q ∈ S.Z, ∑ p ∈ G.neighborFinset q ∩ (S.X ∪ S.Y ∪ S.Z),
        (if h : p ∈ S.X ∪ S.Y ∪ S.Z then wIn ⟨p, h⟩ else 0) = 3 * i - 1 := by
      intro q hq
      have hqI : q ∈ S.X ∪ S.Y ∪ S.Z := by simp [hq]
      rw [hnb_sum q hqI, hN_sum]
      have hp2 : q7 i (e.symm ⟨q, hqI⟩).1 = 2 := by
        rw [← (he_part (e.symm ⟨q, hqI⟩)).2.2]; simpa using hq
      rw [if_neg (by rw [hp2]; decide)]
    cases hasY
    · exact q47 S
        (9 * i - 8) 2 0 (3 * i - 2) (3 * i - 3) (3 * i - 3) (3 * i - 3) (3 * i - 4) (3 * i - 4)
        (3 * i - 2) (3 * i - 3) (3 * i - 3) (3 * i - 3) (3 * i - 1) (3 * i - 1)
        wIn (by omega) hsx hsy hsz hnx hny hnz
        (by simp; omega) (by simp; omega) (by simp)
        (by omega) (by omega) (by omega)
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by omega) (by omega) (by omega)
    · exact q47 S
        (9 * i - 7) 1 1 (3 * i - 2) (3 * i - 3) (3 * i - 3) (3 * i - 2) (3 * i - 3) (3 * i - 3)
        (3 * i - 2) (3 * i - 3) (3 * i - 3) (3 * i - 3) (3 * i - 1) (3 * i - 1)
        wIn (by omega) hsx hsy hsz hnx hny hnz
        (by simp; omega) (by simp; omega) (by intro _; omega)
        (by omega) (by omega) (by omega)
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by omega) (by omega) (by omega)

end Oe182084_Mod1



namespace Oe182084_Mod2

open Oe182084_Defs SimpleGraph

/-! ### Section 1: Arithmetic and automorphism helpers for Andrasfai graphs -/

lemma q49 (i : ℕ) {x y : Fin (3 * i - 1)} (hle : x.val ≤ y.val) :
    (q6 i).Adj x y ↔ i ≤ y.val - x.val ∧ y.val - x.val ≤ 2 * i - 1 := by
  change q3 i x y ↔ _
  unfold q3
  have hx := x.isLt
  have hy := y.isLt
  have hi : 1 ≤ i := by omega
  have hmod : (y.val + (3 * i - 1) - x.val) % (3 * i - 1) = y.val - x.val := by
    have h1 : y.val + (3 * i - 1) - x.val = (y.val - x.val) + (3 * i - 1) := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]

lemma q14 (i : ℕ) (x y : Fin (3 * i - 1)) :
    (q6 i).Adj x y ↔
      (i ≤ y.val - x.val ∧ y.val - x.val ≤ 2 * i - 1) ∨
      (i ≤ x.val - y.val ∧ x.val - y.val ≤ 2 * i - 1) := by
  have hx := x.isLt
  have hy := y.isLt
  have hi : 1 ≤ i := by omega
  by_cases hle : x.val ≤ y.val
  · rw [q49 i hle]
    constructor
    · intro h; left; exact h
    · rintro (h | h)
      · exact h
      · omega
  · have hle' : y.val ≤ x.val := by omega
    rw [SimpleGraph.adj_comm, q49 i hle']
    constructor
    · intro h; right; exact h
    · rintro (h | h)
      · omega
      · exact h

lemma q15 (i : ℕ) (x : Fin (3 * i - 1)) :
    q7 i x = 0 ↔ x.val < i := by
  unfold q7
  split_ifs <;> simp_all

lemma q16 (i : ℕ) (x : Fin (3 * i - 1)) :
    q7 i x = 1 ↔ i ≤ x.val ∧ x.val < 2 * i := by
  unfold q7
  split_ifs <;> simp_all

lemma q17 (i : ℕ) (x : Fin (3 * i - 1)) :
    q7 i x = 2 ↔ 2 * i ≤ x.val := by
  unfold q7
  split_ifs with h1 h2
  · simp; omega
  · simp; omega
  · simp; omega

private def q50 (i k : ℕ) (hlt : k < 3 * i - 1) (hne : k ≠ 2 * i - 1) : q8 i :=
  ⟨⟨k, hlt⟩, hne⟩

private def q51 (i k : ℕ) (hlt : k < 3 * i - 1) (h0 : k ≠ 0) (hne : k ≠ 2 * i - 1) :
    q9 i :=
  ⟨⟨k, hlt⟩, h0, hne⟩

@[simp] private lemma mkPrime_val (i k hlt hne) : (q50 i k hlt hne).1.val = k := rfl
@[simp] private lemma mkDPrime_val (i k hlt h0 hne) : (q51 i k hlt h0 hne).1.val = k := rfl

def q52 (i : ℕ) (x : Fin (3 * i - 1)) : Fin (3 * i - 1) :=
  if h : x.val < 2 * i then
    ⟨2 * i - 1 - x.val, by have := x.isLt; omega⟩
  else
    ⟨5 * i - 2 - x.val, by have := x.isLt; omega⟩

lemma q53 (i : ℕ) (x : Fin (3 * i - 1)) :
    q52 i (q52 i x) = x := by
  apply Fin.ext
  have hx := x.isLt
  unfold q52
  by_cases h1 : x.val < 2 * i
  · rw [dif_pos h1, dif_pos (by dsimp; omega)]; dsimp; omega
  · rw [dif_neg h1, dif_neg (by dsimp; omega)]; dsimp; omega

def q54 (i : ℕ) : Fin (3 * i - 1) ≃ Fin (3 * i - 1) where
  toFun := q52 i
  invFun := q52 i
  left_inv := q53 i
  right_inv := q53 i

lemma q55 (i : ℕ) (x y : Fin (3 * i - 1)) :
    (q6 i).Adj (q52 i x) (q52 i y) ↔ (q6 i).Adj x y := by
  rw [q14, q14]
  unfold q52
  have hx := x.isLt
  have hy := y.isLt
  split_ifs <;> dsimp <;> omega

lemma q56 (i : ℕ) (x : Fin (3 * i - 1)) :
    (q7 i (q52 i x) = 0 ↔ q7 i x = 1) ∧
    (q7 i (q52 i x) = 1 ↔ q7 i x = 0) ∧
    (q7 i (q52 i x) = 2 ↔ q7 i x = 2) := by
  simp only [q15, q16, q17]
  unfold q52
  have hx := x.isLt
  split_ifs <;> dsimp <;> omega

def q57 (i : ℕ) (x : q9 i) : q9 i :=
  ⟨q52 i x.1, by
    have hx := x.1.isLt
    have h0 := x.2.1
    have h1 := x.2.2
    unfold q52
    split_ifs <;> dsimp <;> omega⟩

def q58 (i : ℕ) : q9 i ≃ q9 i where
  toFun := q57 i
  invFun := q57 i
  left_inv x := Subtype.ext (q53 i x.1)
  right_inv x := Subtype.ext (q53 i x.1)

def q59 (i : ℕ) (x : q8 i) : q8 i :=
  if h : x.1.val < i then
    q50 i (i - 1 - x.1.val) (by have := x.1.isLt; omega) (by have := x.1.isLt; omega)
  else
    q50 i (4 * i - 2 - x.1.val)
      (by have := x.1.isLt; have := x.2; omega)
      (by have := x.1.isLt; have := x.2; omega)

lemma q60 (i : ℕ) (x : q8 i) :
    q59 i (q59 i x) = x := by
  apply Subtype.ext
  apply Fin.ext
  have hx := x.1.isLt
  have h2 := x.2
  unfold q59
  by_cases h1 : x.1.val < i
  · rw [dif_pos h1, dif_pos (by dsimp [q50]; omega)]; dsimp [q50]; omega
  · rw [dif_neg h1, dif_neg (by dsimp [q50]; omega)]; dsimp [q50]; omega

def q61 (i : ℕ) : q8 i ≃ q8 i where
  toFun := q59 i
  invFun := q59 i
  left_inv := q60 i
  right_inv := q60 i

lemma q62 (i : ℕ) (x y : q8 i) :
    (q10 i).Adj (q59 i x) (q59 i y) ↔
      (q10 i).Adj x y := by
  change (q6 i).Adj (q59 i x).1 (q59 i y).1 ↔
    (q6 i).Adj x.1 y.1
  rw [q14, q14]
  unfold q59
  have hx := x.1.isLt
  have hx2 := x.2
  have hy := y.1.isLt
  have hy2 := y.2
  split_ifs <;> dsimp [q50] <;> omega

lemma q63 (i : ℕ) (x : q8 i) :
    (q7 i (q59 i x).1 = 0 ↔ q7 i x.1 = 0) ∧
    (q7 i (q59 i x).1 = 1 ↔ q7 i x.1 = 2) ∧
    (q7 i (q59 i x).1 = 2 ↔ q7 i x.1 = 1) := by
  simp only [q15, q16, q17]
  unfold q59
  have hx := x.1.isLt
  have hx2 := x.2
  split_ifs <;> dsimp [q50] <;> omega

/-! ### Section 2: Standard tripartite isomorphism predicates -/

def q64 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y Z : Finset V) (i : ℕ) : Prop :=
  1 ≤ i ∧ ∃ e : Fin (3 * i - 1) ≃ V,
    (∀ s t, (q6 i).Adj s t ↔ G.Adj (e s) (e t)) ∧
    (∀ s, (e s ∈ X ↔ q7 i s = 0) ∧
          (e s ∈ Y ↔ q7 i s = 1) ∧
          (e s ∈ Z ↔ q7 i s = 2))

def q65 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y Z : Finset V) (i : ℕ) : Prop :=
  1 ≤ i ∧ ∃ e : q8 i ≃ V,
    (∀ s t, (q10 i).Adj s t ↔ G.Adj (e s) (e t)) ∧
    (∀ s, (e s ∈ X ↔ q7 i s.1 = 0) ∧
          (e s ∈ Y ↔ q7 i s.1 = 1) ∧
          (e s ∈ Z ↔ q7 i s.1 = 2))

def q66 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y Z : Finset V) (i : ℕ) : Prop :=
  1 ≤ i ∧ ∃ e : q9 i ≃ V,
    (∀ s t, (q11 i).Adj s t ↔ G.Adj (e s) (e t)) ∧
    (∀ s, (e s ∈ X ↔ q7 i s.1 = 0) ∧
          (e s ∈ Y ↔ q7 i s.1 = 1) ∧
          (e s ∈ Z ↔ q7 i s.1 = 2))

def q67 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y Z : Finset V) (kind : Fin 3) (i : ℕ) : Prop :=
  match kind with
  | ⟨0, _⟩ => q64 G X Y Z i
  | ⟨1, _⟩ => q65 G X Y Z i
  | ⟨2, _⟩ => q66 G X Y Z i

lemma q68 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y Z : Finset V} {i : ℕ}
    (h : q64 G X Y Z i) : q64 G Y X Z i := by
  rcases h with ⟨hi, e, hadj, hpart⟩
  refine ⟨hi, (q54 i).trans e, ?_, ?_⟩
  · intro s t
    simpa [Equiv.trans_apply, q54] using
      (q55 i s t).symm.trans (hadj (q52 i s) (q52 i t))
  · intro s
    have hp := hpart (q52 i s)
    have hsp := q56 i s
    simp only [Equiv.trans_apply, q54, Equiv.coe_fn_mk]
    exact ⟨hp.2.1.trans hsp.2.1, hp.1.trans hsp.1, hp.2.2.trans hsp.2.2⟩

lemma q69 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y Z : Finset V} {i : ℕ}
    (h : q66 G X Y Z i) : q66 G Y X Z i := by
  rcases h with ⟨hi, e, hadj, hpart⟩
  refine ⟨hi, (q58 i).trans e, ?_, ?_⟩
  · intro s t
    have h1 : (q11 i).Adj (q57 i s) (q57 i t) ↔
        (q11 i).Adj s t := q55 i s.1 t.1
    simpa [Equiv.trans_apply, q58] using
      h1.symm.trans (hadj (q57 i s) (q57 i t))
  · intro s
    have hp := hpart (q57 i s)
    have hsp := q56 i s.1
    simp only [Equiv.trans_apply, q58, Equiv.coe_fn_mk]
    exact ⟨hp.2.1.trans hsp.2.1, hp.1.trans hsp.1, hp.2.2.trans hsp.2.2⟩

lemma q70 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y Z : Finset V} {i : ℕ}
    (h : q65 G X Y Z i) : q65 G X Z Y i := by
  rcases h with ⟨hi, e, hadj, hpart⟩
  refine ⟨hi, (q61 i).trans e, ?_, ?_⟩
  · intro s t
    simpa [Equiv.trans_apply, q61] using
      (q62 i s t).symm.trans (hadj (q59 i s) (q59 i t))
  · intro s
    have hp := hpart (q59 i s)
    have hsp := q63 i s
    simp only [Equiv.trans_apply, q61, Equiv.coe_fn_mk]
    exact ⟨hp.1.trans hsp.1, hp.2.2.trans hsp.2.2, hp.2.1.trans hsp.2.1⟩

/-! ### Section 3: Lemma 5 (2K2-free bipartite pairs) -/

theorem q71 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (hno2K2 : ∀ x1 ∈ X, ∀ x2 ∈ X, ∀ y1 ∈ Y, ∀ y2 ∈ Y,
      G.Adj x1 y1 → G.Adj x2 y2 → ¬ G.Adj x1 y2 → G.Adj x2 y1) :
    (∃ x ∈ X, ∀ y ∈ Y, G.Adj x y) ∨ (∃ y ∈ Y, ∀ x ∈ X, ¬ G.Adj x y) := by
  have _ := hY
  obtain ⟨x, hxX, hxmax⟩ := Finset.exists_max_image X (fun a => (Y.filter (G.Adj a)).card) hX
  by_cases hdom : ∀ y ∈ Y, G.Adj x y
  · left; exact ⟨x, hxX, hdom⟩
  · push Not at hdom
    obtain ⟨y, hyY, hxy⟩ := hdom
    by_cases hiso : ∀ x' ∈ X, ¬ G.Adj x' y
    · right; exact ⟨y, hyY, hiso⟩
    · push Not at hiso
      obtain ⟨x', hx'X, hx'y⟩ := hiso
      have hle : (Y.filter (G.Adj x')).card ≤ (Y.filter (G.Adj x)).card := hxmax x' hx'X
      have hnsub : ¬ (Y.filter (G.Adj x) ⊆ Y.filter (G.Adj x')) := by
        intro hsub
        have hssub : Y.filter (G.Adj x) ⊂ Y.filter (G.Adj x') := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          have hyin : y ∈ Y.filter (G.Adj x') := Finset.mem_filter.mpr ⟨hyY, hx'y⟩
          rw [← heq] at hyin
          exact hxy (Finset.mem_filter.mp hyin).2
        have hlt := Finset.card_lt_card hssub
        omega
      rw [Finset.not_subset] at hnsub
      obtain ⟨y', hy'1, hy'2⟩ := hnsub
      rcases Finset.mem_filter.mp hy'1 with ⟨hy'Y, hxy'⟩
      have hx'y' : ¬ G.Adj x' y' := fun h => hy'2 (Finset.mem_filter.mpr ⟨hy'Y, h⟩)
      exact absurd (hno2K2 x hxX x' hx'X y' hy'Y y hyY hxy' hx'y hxy) hx'y'

/-! ### Section 4: Permutations, central vertices, and Lemma 8 (deletion) -/

private lemma q72 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y Z : Finset V} (h : MaxSimpleTripartite G X Y Z) :
    MaxSimpleTripartite G Y X Z where
  disj_XY := h.disj_XY.symm
  disj_XZ := h.disj_YZ
  disj_YZ := h.disj_XZ
  cover := by rw [Finset.union_comm Y X]; exact h.cover
  indep_X := h.indep_Y
  indep_Y := h.indep_X
  indep_Z := h.indep_Z
  no2K2_XY := fun y1 hy1 y2 hy2 x1 hx1 x2 hx2 h1 h2 h3 =>
    G.adj_symm (h.no2K2_XY x2 hx2 x1 hx1 y2 hy2 y1 hy1
      (G.adj_symm h2) (G.adj_symm h1) (fun h' => h3 (G.adj_symm h')))
  no2K2_XZ := h.no2K2_YZ
  no2K2_YZ := h.no2K2_XZ
  max_XY := fun y hy x hx hna => by
    obtain ⟨z, hz, hzx, hzy⟩ := h.max_XY x hx y hy (fun h' => hna (G.adj_symm h'))
    exact ⟨z, hz, hzy, hzx⟩
  max_XZ := h.max_YZ
  max_YZ := h.max_XZ

private lemma q73 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y Z : Finset V} (h : MaxSimpleTripartite G X Y Z) :
    MaxSimpleTripartite G X Z Y where
  disj_XY := h.disj_XZ
  disj_XZ := h.disj_XY
  disj_YZ := h.disj_YZ.symm
  cover := by
    rw [Finset.union_assoc, Finset.union_comm Z Y, ← Finset.union_assoc]
    exact h.cover
  indep_X := h.indep_X
  indep_Y := h.indep_Z
  indep_Z := h.indep_Y
  no2K2_XY := h.no2K2_XZ
  no2K2_XZ := h.no2K2_XY
  no2K2_YZ := fun z1 hz1 z2 hz2 y1 hy1 y2 hy2 h1 h2 h3 =>
    G.adj_symm (h.no2K2_YZ y2 hy2 y1 hy1 z2 hz2 z1 hz1
      (G.adj_symm h2) (G.adj_symm h1) (fun h' => h3 (G.adj_symm h')))
  max_XY := h.max_XZ
  max_XZ := h.max_XY
  max_YZ := fun z hz y hy hna => by
    obtain ⟨x, hx, hxy, hxz⟩ := h.max_YZ y hy z hz (fun h' => hna (G.adj_symm h'))
    exact ⟨x, hx, hxz, hxy⟩

private lemma q74 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y Z A B C : Finset V} (h : MaxSimpleTripartite G X Y Z)
    (hp : (A = X ∧ B = Y ∧ C = Z) ∨ (A = X ∧ B = Z ∧ C = Y) ∨
          (A = Y ∧ B = X ∧ C = Z) ∨ (A = Y ∧ B = Z ∧ C = X) ∨
          (A = Z ∧ B = X ∧ C = Y) ∨ (A = Z ∧ B = Y ∧ C = X)) :
    MaxSimpleTripartite G A B C := by
  rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact h
  · exact q73 h
  · exact q72 h
  · exact q73 (q72 h)
  · exact q72 (q73 h)
  · exact q72 (q73 (q72 h))

private lemma q75 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {X Y Z A B C : Finset V} (h : q13 G X Y Z)
    (hp : (A = X ∧ B = Y ∧ C = Z) ∨ (A = X ∧ B = Z ∧ C = Y) ∨
          (A = Y ∧ B = X ∧ C = Z) ∨ (A = Y ∧ B = Z ∧ C = X) ∨
          (A = Z ∧ B = X ∧ C = Y) ∨ (A = Z ∧ B = Y ∧ C = X)) :
    q13 G A B C := by
  rcases h with ⟨hX, hY, hZ⟩
  rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨hX, hY, hZ⟩
  · exact ⟨hX, hZ, hY⟩
  · exact ⟨hY, hX, hZ⟩
  · exact ⟨hY, hZ, hX⟩
  · exact ⟨hZ, hX, hY⟩
  · exact ⟨hZ, hY, hX⟩

def q76 {V : Type*} (G : SimpleGraph V) (A B C : Finset V) (v : V) : Prop :=
  v ∈ A ∧ (∀ b ∈ B, G.Adj v b) ∧ (∀ c ∈ C, ¬ G.Adj v c)

private lemma q77 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V}
    (hM : MaxSimpleTripartite G A B C) (hT : q13 G A B C)
    (hC : C = ∅) (hcard : 2 ≤ Fintype.card V) :
    ∃ v : V, q76 G A B C v := by
  have hAB : A ∪ B = Finset.univ := by
    have := hM.cover; rw [hC, Finset.union_empty] at this; exact this
  have hAne : A.Nonempty := by
    by_contra hAe
    rw [Finset.not_nonempty_iff_eq_empty] at hAe
    have hBu : B = Finset.univ := by rw [hAe, Finset.empty_union] at hAB; exact hAB
    have hBcard : 2 ≤ B.card := by rw [hBu, Finset.card_univ]; exact hcard
    obtain ⟨u, hu, w, hw, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    have htw : ∀ t, G.Adj u t ↔ G.Adj w t := fun t => by
      have ht : t ∈ B := by rw [hBu]; exact Finset.mem_univ t
      exact ⟨fun h => absurd h (hM.indep_Y u hu t ht),
             fun h => absurd h (hM.indep_Y w hw t ht)⟩
    exact hne (hT.2.1 u hu w hw htw)
  obtain ⟨a, haA⟩ := hAne
  refine ⟨a, haA, ?_, ?_⟩
  · intro b hbB
    by_contra hna
    obtain ⟨c, hcC, _⟩ := hM.max_XY a haA b hbB hna
    rw [hC] at hcC
    exact Finset.notMem_empty c hcC
  · intro c hcC
    rw [hC] at hcC
    exact (Finset.notMem_empty c hcC).elim

private lemma q78 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y Z : Finset V)
    (hM : MaxSimpleTripartite G X Y Z) (hT : q13 G X Y Z)
    (htri : ∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj u w)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ v : V,
      q76 G X Y Z v ∨ q76 G X Z Y v ∨
      q76 G Y X Z v ∨ q76 G Y Z X v ∨
      q76 G Z X Y v ∨ q76 G Z Y X v := by
  by_cases hZ : Z = ∅
  · obtain ⟨v, hv⟩ := q77 hM hT hZ hcard
    exact ⟨v, Or.inl hv⟩
  by_cases hY : Y = ∅
  · obtain ⟨v, hv⟩ := q77 (q73 hM)
      (q75 hT (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hY hcard
    exact ⟨v, Or.inr (Or.inl hv)⟩
  by_cases hX : X = ∅
  · obtain ⟨v, hv⟩ := q77 (q73 (q72 hM))
      (q75 hT (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) hX hcard
    exact ⟨v, Or.inr (Or.inr (Or.inr (Or.inl hv)))⟩
  have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX
  have hYne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr hY
  have hZne : Z.Nonempty := Finset.nonempty_iff_ne_empty.mpr hZ
  have hXY := q71 G X Y hXne hYne hM.no2K2_XY
  have hYZ := q71 G Y Z hYne hZne hM.no2K2_YZ
  have hZX := q71 G Z X hZne hXne
    (fun z1 hz1 z2 hz2 x1 hx1 x2 hx2 h1 h2 h3 =>
      G.adj_symm (hM.no2K2_XZ x2 hx2 x1 hx1 z2 hz2 z1 hz1
        (G.adj_symm h2) (G.adj_symm h1) (fun h' => h3 (G.adj_symm h'))))
  rcases hXY with ⟨x0, hx0, hx0dom⟩ | ⟨y0, hy0, hy0iso⟩
  · rcases hYZ with ⟨y0, hy0, hy0dom⟩ | ⟨z0, hz0, hz0iso⟩
    · rcases hZX with ⟨z0, hz0, hz0dom⟩ | ⟨x1, hx1, hx1iso⟩
      · exfalso
        exact htri x0 y0 z0 (hx0dom y0 hy0) (hy0dom z0 hz0) (G.adj_symm (hz0dom x0 hx0))
      · refine ⟨x1, Or.inl ⟨hx1, ?_, fun z hz h => hx1iso z hz (G.adj_symm h)⟩⟩
        intro y hy
        by_contra hna
        obtain ⟨z, hz, hzx, _⟩ := hM.max_XY x1 hx1 y hy hna
        exact hx1iso z hz hzx
    · refine ⟨z0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz0, ?_, fun y hy h => hz0iso y hy (G.adj_symm h)⟩))))⟩
      intro x hx
      by_contra hna
      obtain ⟨y, hy, _, hyz⟩ := hM.max_XZ x hx z0 hz0 (fun h => hna (G.adj_symm h))
      exact hz0iso y hy hyz
  · refine ⟨y0, Or.inr (Or.inr (Or.inr (Or.inl ⟨hy0, ?_, fun x hx h => hy0iso x hx (G.adj_symm h)⟩)))⟩
    intro z hz
    by_contra hna
    obtain ⟨x, hx, hxy, _⟩ := hM.max_YZ y0 hy0 z hz hna
    exact hy0iso x hx hxy

private def q79 {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (v : V) : Finset {u : V // u ≠ v} :=
  Finset.univ.filter (fun u => u.1 ∈ S)

@[simp]
private lemma q80 {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset V} {v : V} {u : {u : V // u ≠ v}} :
    u ∈ q79 S v ↔ u.1 ∈ S := by
  simp [q79]

private lemma q81 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} {v : V}
    (hM : MaxSimpleTripartite G A B C) (hT : q13 G A B C)
    (hv : q76 G A B C v) :
    MaxSimpleTripartite (G.comap Subtype.val) (q79 A v) (q79 B v) (q79 C v) ∧
    q13 (G.comap Subtype.val) (q79 A v) (q79 B v) (q79 C v) := by
  rcases hv with ⟨hvA, hvB, hvC⟩
  have hM' : MaxSimpleTripartite (G.comap Subtype.val) (q79 A v) (q79 B v) (q79 C v) :=
    { disj_XY := Finset.disjoint_left.mpr fun u huA huB =>
        Finset.disjoint_left.mp hM.disj_XY (q80.mp huA) (q80.mp huB)
      disj_XZ := Finset.disjoint_left.mpr fun u huA huC =>
        Finset.disjoint_left.mp hM.disj_XZ (q80.mp huA) (q80.mp huC)
      disj_YZ := Finset.disjoint_left.mpr fun u huB huC =>
        Finset.disjoint_left.mp hM.disj_YZ (q80.mp huB) (q80.mp huC)
      cover := by
        ext u
        simp only [Finset.mem_union, q80, Finset.mem_univ, iff_true]
        have hu : u.1 ∈ A ∪ B ∪ C := by rw [hM.cover]; exact Finset.mem_univ u.1
        simp only [Finset.mem_union] at hu
        exact hu
      indep_X := fun u hu w hw => hM.indep_X u.1 (q80.mp hu) w.1 (q80.mp hw)
      indep_Y := fun u hu w hw => hM.indep_Y u.1 (q80.mp hu) w.1 (q80.mp hw)
      indep_Z := fun u hu w hw => hM.indep_Z u.1 (q80.mp hu) w.1 (q80.mp hw)
      no2K2_XY := fun x1 hx1 x2 hx2 y1 hy1 y2 hy2 =>
        hM.no2K2_XY x1.1 (q80.mp hx1) x2.1 (q80.mp hx2)
                    y1.1 (q80.mp hy1) y2.1 (q80.mp hy2)
      no2K2_XZ := fun x1 hx1 x2 hx2 z1 hz1 z2 hz2 =>
        hM.no2K2_XZ x1.1 (q80.mp hx1) x2.1 (q80.mp hx2)
                    z1.1 (q80.mp hz1) z2.1 (q80.mp hz2)
      no2K2_YZ := fun y1 hy1 y2 hy2 z1 hz1 z2 hz2 =>
        hM.no2K2_YZ y1.1 (q80.mp hy1) y2.1 (q80.mp hy2)
                    z1.1 (q80.mp hz1) z2.1 (q80.mp hz2)
      max_XY := fun x hx y hy hna => by
        obtain ⟨z, hz, hzx, hzy⟩ := hM.max_XY x.1 (q80.mp hx) y.1 (q80.mp hy) hna
        have hzv : z ≠ v := fun heq => Finset.disjoint_left.mp hM.disj_XZ hvA (heq ▸ hz)
        exact ⟨⟨z, hzv⟩, q80.mpr hz, hzx, hzy⟩
      max_XZ := fun x hx z hz hna => by
        obtain ⟨y, hy, hyx, hyz⟩ := hM.max_XZ x.1 (q80.mp hx) z.1 (q80.mp hz) hna
        have hyv : y ≠ v := fun heq => Finset.disjoint_left.mp hM.disj_XY hvA (heq ▸ hy)
        exact ⟨⟨y, hyv⟩, q80.mpr hy, hyx, hyz⟩
      max_YZ := fun y hy z hz hna => by
        obtain ⟨x, hx, hxy, hxz⟩ := hM.max_YZ y.1 (q80.mp hy) z.1 (q80.mp hz) hna
        have hxv : x ≠ v := fun heq => hvC z.1 (q80.mp hz) (heq ▸ hxz)
        exact ⟨⟨x, hxv⟩, q80.mpr hx, hxy, hxz⟩ }
  have hT' : q13 (G.comap Subtype.val) (q79 A v) (q79 B v) (q79 C v) := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu w hw htw
      apply Subtype.ext
      apply hT.1 u.1 (q80.mp hu) w.1 (q80.mp hw)
      intro t
      by_cases htv : t = v
      · rw [htv]
        exact ⟨fun h => absurd h (hM.indep_X u.1 (q80.mp hu) v hvA),
               fun h => absurd h (hM.indep_X w.1 (q80.mp hw) v hvA)⟩
      · exact htw ⟨t, htv⟩
    · intro u hu w hw htw
      apply Subtype.ext
      apply hT.2.1 u.1 (q80.mp hu) w.1 (q80.mp hw)
      intro t
      by_cases htv : t = v
      · rw [htv]
        exact ⟨fun _ => G.adj_symm (hvB w.1 (q80.mp hw)),
               fun _ => G.adj_symm (hvB u.1 (q80.mp hu))⟩
      · exact htw ⟨t, htv⟩
    · intro u hu w hw htw
      apply Subtype.ext
      apply hT.2.2 u.1 (q80.mp hu) w.1 (q80.mp hw)
      intro t
      by_cases htv : t = v
      · rw [htv]
        exact ⟨fun h => absurd (G.adj_symm h) (hvC u.1 (q80.mp hu)),
               fun h => absurd (G.adj_symm h) (hvC w.1 (q80.mp hw))⟩
      · exact htw ⟨t, htv⟩
  exact ⟨hM', hT'⟩

private lemma q82 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y Z : Finset V} {v : V}
    (hM : MaxSimpleTripartite G X Y Z) (hT : q13 G X Y Z)
    (hv : q76 G X Y Z v ∨ q76 G X Z Y v ∨
          q76 G Y X Z v ∨ q76 G Y Z X v ∨
          q76 G Z X Y v ∨ q76 G Z Y X v) :
    MaxSimpleTripartite (G.comap Subtype.val) (q79 X v) (q79 Y v) (q79 Z v) ∧
    q13 (G.comap Subtype.val) (q79 X v) (q79 Y v) (q79 Z v) := by
  rcases hv with h | h | h | h | h | h
  · exact q81 hM hT h
  · obtain ⟨h1, h2⟩ := q81 (q73 hM) (q75 hT (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) h
    exact ⟨q73 h1, q75 h2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
  · obtain ⟨h1, h2⟩ := q81 (q72 hM) (q75 hT (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) h
    exact ⟨q72 h1, q75 h2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
  · obtain ⟨h1, h2⟩ := q81 (q73 (q72 hM))
      (q75 hT (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) h
    exact ⟨q72 (q73 h1), q75 h2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))⟩
  · obtain ⟨h1, h2⟩ := q81 (q72 (q73 hM))
      (q75 hT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) h
    exact ⟨q73 (q72 h1), q75 h2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
  · obtain ⟨h1, h2⟩ := q81 (q72 (q73 (q72 hM)))
      (q75 hT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))) h
    exact ⟨q72 (q73 (q72 h1)), q75 h2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))⟩

/-! ### Section 5: Re-insertion lemmas for Theorem 8 -/

private lemma q83 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} {v : V} {i : ℕ}
    (hM : MaxSimpleTripartite G A B C)
    (hiso : q64 (G.comap Subtype.val) (q79 A v) (q79 B v) (q79 C v) i)
    (hv : q76 G C B A v) :
    q66 G C A B (i + 1) := by
  rcases hiso with ⟨hi, e, hadj, hpart⟩
  rcases hv with ⟨hvC, hvB, hvA⟩
  have hpartA : ∀ s, (e s).1 ∈ A ↔ s.val < i := fun s => by
    have := (hpart s).1; rw [q80, q15] at this; exact this
  have hpartB : ∀ s, (e s).1 ∈ B ↔ i ≤ s.val ∧ s.val < 2 * i := fun s => by
    have := (hpart s).2.1; rw [q80, q16] at this; exact this
  have hpartC : ∀ s, (e s).1 ∈ C ↔ 2 * i ≤ s.val := fun s => by
    have := (hpart s).2.2; rw [q80, q17] at this; exact this
  let mapIdx : ∀ (s : q9 (i + 1)), s.1.val ≠ i → Fin (3 * i - 1) := fun s hs =>
    if h1 : s.1.val < i then ⟨s.1.val + 2 * i - 1, by have := s.1.isLt; have := s.2.1; omega⟩
    else if h2 : s.1.val < 2 * i + 1 then ⟨s.1.val - (i + 1), by omega⟩
    else ⟨s.1.val - (i + 2), by have := s.1.isLt; have := s.2.2; omega⟩
  let toF : q9 (i + 1) → V := fun s =>
    if hs : s.1.val = i then v else (e (mapIdx s hs)).1
  let invF : V → q9 (i + 1) := fun u =>
    if hu : u = v then
      q51 (i + 1) i (by omega) (by omega) (by omega)
    else
      let k := e.symm ⟨u, hu⟩
      if hk1 : k.val < i then
        q51 (i + 1) (k.val + i + 1) (by omega) (by omega) (by omega)
      else if hk2 : k.val < 2 * i then
        q51 (i + 1) (k.val + i + 2) (by omega) (by omega) (by omega)
      else
        q51 (i + 1) (k.val - 2 * i + 1) (by have := k.isLt; omega) (by omega) (by omega)
  have hleft : Function.LeftInverse invF toF := by
    intro s
    apply Subtype.ext; apply Fin.ext
    have hsLt := s.1.isLt
    have hs0 := s.2.1
    have hs2 := s.2.2
    dsimp only [toF, invF]
    by_cases hsi : s.1.val = i
    · simp [hsi]
    · simp only [dif_neg hsi]
      have hne : (e (mapIdx s hsi)).1 ≠ v := (e (mapIdx s hsi)).2
      simp only [dif_neg hne]
      have hval : ∀ h, (e.symm ⟨(e (mapIdx s hsi)).1, h⟩).val = (mapIdx s hsi).val :=
        fun _ => congrArg Fin.val (by simp)
      by_cases h1 : s.1.val < i
      · have hm : (mapIdx s hsi).val = s.1.val + 2 * i - 1 := by
          dsimp only [mapIdx]; rw [dif_pos h1]
        rw [dif_neg (by rw [hval, hm]; omega), dif_neg (by rw [hval, hm]; omega)]
        simp only [q51, hval, hm]; omega
      · by_cases h2 : s.1.val < 2 * i + 1
        · have hm : (mapIdx s hsi).val = s.1.val - (i + 1) := by
            dsimp only [mapIdx]; rw [dif_neg h1, dif_pos h2]
          rw [dif_pos (by rw [hval, hm]; omega)]
          simp only [q51, hval, hm]; omega
        · have hm : (mapIdx s hsi).val = s.1.val - (i + 2) := by
            dsimp only [mapIdx]; rw [dif_neg h1, dif_neg h2]
          rw [dif_neg (by rw [hval, hm]; omega), dif_pos (by rw [hval, hm]; omega)]
          simp only [q51, hval, hm]; omega
  have hright : Function.RightInverse invF toF := by
    intro u
    dsimp only [invF]
    by_cases huv : u = v
    · simp [huv, toF]
    · simp only [dif_neg huv]
      set k := e.symm ⟨u, huv⟩ with hk_def
      have hkLt := k.isLt
      have hek : (e k).1 = u := by
        have := e.apply_symm_apply ⟨u, huv⟩
        exact congrArg Subtype.val this
      split_ifs with hk1 hk2
      · dsimp only [toF]
        have hne : ¬ (q51 (i + 1) (k.val + i + 1) (by omega) (by omega) (by omega)).1.val = i := by
          dsimp [q51]; omega
        rw [dif_neg hne]
        have hidx : mapIdx (q51 (i + 1) (k.val + i + 1) (by omega) (by omega) (by omega)) hne = k := by
          apply Fin.ext; dsimp only [mapIdx, q51]; split_ifs <;> dsimp <;> omega
        rw [hidx, hek]
      · dsimp only [toF]
        have hne : ¬ (q51 (i + 1) (k.val + i + 2) (by omega) (by omega) (by omega)).1.val = i := by
          dsimp [q51]; omega
        rw [dif_neg hne]
        have hidx : mapIdx (q51 (i + 1) (k.val + i + 2) (by omega) (by omega) (by omega)) hne = k := by
          apply Fin.ext; dsimp only [mapIdx, q51]; split_ifs <;> dsimp <;> omega
        rw [hidx, hek]
      · dsimp only [toF]
        have hne : ¬ (q51 (i + 1) (k.val - 2 * i + 1) (by omega) (by omega) (by omega)).1.val = i := by
          dsimp [q51]; omega
        rw [dif_neg hne]
        have hidx : mapIdx (q51 (i + 1) (k.val - 2 * i + 1) (by omega) (by omega) (by omega)) hne = k := by
          apply Fin.ext; dsimp only [mapIdx, q51]; split_ifs <;> dsimp <;> omega
        rw [hidx, hek]
  let equiv : q9 (i + 1) ≃ V := ⟨toF, invF, hleft, hright⟩
  have hmem_v : ∀ s : q9 (i + 1), ∀ hs : s.1.val ≠ i,
      (q6 (i + 1)).Adj ⟨i, by omega⟩ s.1 ↔ G.Adj v (e (mapIdx s hs)).1 := by
    intro s hs
    have hsLt := s.1.isLt; have hs0 := s.2.1; have hs2 := s.2.2
    rw [q14]
    by_cases h1 : s.1.val < i
    · have hC : (e (mapIdx s hs)).1 ∈ C := by
        rw [hpartC]; dsimp only [mapIdx]; rw [dif_pos h1]; dsimp; omega
      have hna : ¬ G.Adj v (e (mapIdx s hs)).1 := hM.indep_Z v hvC _ hC
      simp only [hna, iff_false]; omega
    · by_cases h2 : s.1.val < 2 * i + 1
      · have hA : (e (mapIdx s hs)).1 ∈ A := by
          rw [hpartA]; dsimp only [mapIdx]; rw [dif_neg h1, dif_pos h2]; dsimp; omega
        have hna : ¬ G.Adj v (e (mapIdx s hs)).1 := hvA _ hA
        simp only [hna, iff_false]; omega
      · have hB : (e (mapIdx s hs)).1 ∈ B := by
          rw [hpartB]; dsimp only [mapIdx]; rw [dif_neg h1, dif_neg h2]; dsimp; omega
        have ha : G.Adj v (e (mapIdx s hs)).1 := hvB _ hB
        simp only [ha, iff_true]; omega
  refine ⟨by omega, equiv, ?_, ?_⟩
  · intro s t
    change (q6 (i + 1)).Adj s.1 t.1 ↔ G.Adj (toF s) (toF t)
    dsimp only [toF]
    by_cases hsi : s.1.val = i <;> by_cases hti : t.1.val = i
    · rw [dif_pos hsi, dif_pos hti]
      have hst : s.1 = t.1 := Fin.ext (hsi.trans hti.symm)
      rw [hst]
      exact ⟨fun h => absurd h (q5 (i + 1) t.1), fun h => absurd h (G.loopless.irrefl v)⟩
    · rw [dif_pos hsi, dif_neg hti]
      have hs_eq : s.1 = ⟨i, by omega⟩ := Fin.ext hsi
      rw [hs_eq]
      exact hmem_v t hti
    · rw [dif_neg hsi, dif_pos hti]
      have ht_eq : t.1 = ⟨i, by omega⟩ := Fin.ext hti
      rw [ht_eq, SimpleGraph.adj_comm, G.adj_comm]
      exact hmem_v s hsi
    · rw [dif_neg hsi, dif_neg hti]
      have heq := hadj (mapIdx s hsi) (mapIdx t hti)
      change (q6 i).Adj (mapIdx s hsi) (mapIdx t hti) ↔
        G.Adj (e (mapIdx s hsi)).1 (e (mapIdx t hti)).1 at heq
      rw [← heq, q14, q14]
      dsimp only [mapIdx]
      have hsLt := s.1.isLt; have hs0 := s.2.1; have hs2 := s.2.2
      have htLt := t.1.isLt; have ht0 := t.2.1; have ht2 := t.2.2
      split_ifs <;> dsimp <;> omega
  · intro s
    change (toF s ∈ C ↔ q7 (i + 1) s.1 = 0) ∧
           (toF s ∈ A ↔ q7 (i + 1) s.1 = 1) ∧
           (toF s ∈ B ↔ q7 (i + 1) s.1 = 2)
    rw [q15, q16, q17]
    have hsLt := s.1.isLt; have hs0 := s.2.1; have hs2 := s.2.2
    dsimp only [toF]
    by_cases hsi : s.1.val = i
    · rw [dif_pos hsi]
      have hv_nA : v ∉ A := fun h => Finset.disjoint_left.mp hM.disj_XZ h hvC
      have hv_nB : v ∉ B := fun h => Finset.disjoint_left.mp hM.disj_YZ h hvC
      refine ⟨?_, ?_, ?_⟩
      · simp [hvC, hsi]
      · simp [hv_nA, hsi]
      · simp [hv_nB, hsi]; omega
    · rw [dif_neg hsi, hpartC, hpartA, hpartB]
      dsimp only [mapIdx]
      split_ifs <;> dsimp <;> omega

private lemma q84 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} {v : V} {i : ℕ}
    (hM : MaxSimpleTripartite G A B C) (hT : q13 G A B C)
    (hiso : q64 (G.comap Subtype.val) (q79 A v) (q79 B v) (q79 C v) i)
    (hcent : q76 G A B C v ∨ q76 G A C B v ∨
             q76 G B A C v ∨ q76 G B C A v ∨
             q76 G C A B v ∨ q76 G C B A v) :
    q66 G C A B (i + 1) ∨ q66 G C B A (i + 1) := by
  rcases hcent with hv | hv | hv | hv | hv | hv
  · exfalso
    rcases hiso with ⟨hi, e, hadj, hpart⟩
    rcases hv with ⟨hvA, hvB, hvC⟩
    let s0 : Fin (3 * i - 1) := ⟨0, by omega⟩
    have hs0A : (e s0).1 ∈ A := by
      have := (hpart s0).1; rw [q80, q15] at this
      exact this.mpr (by dsimp [s0]; omega)
    have htw : ∀ t, G.Adj v t ↔ G.Adj (e s0).1 t := by
      intro t
      by_cases htv : t = v
      · rw [htv]
        exact ⟨fun h => absurd h (G.loopless.irrefl v),
               fun h => absurd h (hM.indep_X _ hs0A v hvA)⟩
      · let t' : {u : V // u ≠ v} := ⟨t, htv⟩
        set k := e.symm t' with hk_def
        have ht_eq : (e k).1 = t := congrArg Subtype.val (e.apply_symm_apply t')
        have hkLt := k.isLt
        have hadj_t : G.Adj (e s0).1 t ↔ (q6 i).Adj s0 k := by
          rw [← ht_eq]; exact (hadj s0 k).symm
        rw [hadj_t, q14]
        by_cases hk1 : k.val < i
        · have htA : t ∈ A := by
            rw [← ht_eq]; exact q80.mp (((hpart k).1).mpr ((q15 i k).mpr hk1))
          have h1 : ¬ G.Adj v t := hM.indep_X v hvA t htA
          simp only [h1, false_iff]; dsimp [s0]; omega
        · by_cases hk2 : k.val < 2 * i
          · have htB : t ∈ B := by
              rw [← ht_eq]; exact q80.mp (((hpart k).2.1).mpr ((q16 i k).mpr ⟨by omega, hk2⟩))
            have h1 : G.Adj v t := hvB t htB
            simp only [h1, true_iff]; dsimp [s0]; omega
          · have htC : t ∈ C := by
              rw [← ht_eq]; exact q80.mp (((hpart k).2.2).mpr ((q17 i k).mpr (by omega)))
            have h1 : ¬ G.Adj v t := hvC t htC
            simp only [h1, false_iff]; dsimp [s0]; omega
    exact (e s0).2 (hT.1 v hvA (e s0).1 hs0A htw).symm
  · exfalso
    rcases hiso with ⟨hi, e, hadj, hpart⟩
    rcases hv with ⟨hvA, hvC, hvB⟩
    let s1 : Fin (3 * i - 1) := ⟨2 * i - 1, by omega⟩
    have hs1B : (e s1).1 ∈ B :=
      q80.mp (((hpart s1).2.1).mpr ((q16 i s1).mpr ⟨by dsimp [s1]; omega, by dsimp [s1]; omega⟩))
    have hna : ¬ G.Adj v (e s1).1 := hvB _ hs1B
    obtain ⟨z, hzC, hzv, hzs1⟩ := hM.max_XY v hvA (e s1).1 hs1B hna
    have hzv_ne : z ≠ v := fun heq => Finset.disjoint_left.mp hM.disj_XZ hvA (heq ▸ hzC)
    set k := e.symm ⟨z, hzv_ne⟩
    have hz_eq : (e k).1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzv_ne⟩)
    have hkC : 2 * i ≤ k.val := (q17 i k).mp (((hpart k).2.2).mp (q80.mpr (hz_eq.symm ▸ hzC)))
    have hadj_k : (q6 i).Adj k s1 := (hadj k s1).mpr (by simpa [hz_eq] using hzs1)
    rw [q14] at hadj_k
    have hkLt := k.isLt
    dsimp [s1] at hadj_k
    omega
  · exfalso
    have hiso' := q68 hiso
    rcases hiso' with ⟨hi, e, hadj, hpart⟩
    rcases hv with ⟨hvB, hvA, hvC⟩
    let s0 : Fin (3 * i - 1) := ⟨0, by omega⟩
    have hs0B : (e s0).1 ∈ B :=
      q80.mp (((hpart s0).1).mpr ((q15 i s0).mpr (by dsimp [s0]; omega)))
    have htw : ∀ t, G.Adj v t ↔ G.Adj (e s0).1 t := by
      intro t
      by_cases htv : t = v
      · rw [htv]
        exact ⟨fun h => absurd h (G.loopless.irrefl v),
               fun h => absurd h (hM.indep_Y _ hs0B v hvB)⟩
      · set k := e.symm ⟨t, htv⟩
        have ht_eq : (e k).1 = t := congrArg Subtype.val (e.apply_symm_apply ⟨t, htv⟩)
        have hkLt := k.isLt
        have hadj_t : G.Adj (e s0).1 t ↔ (q6 i).Adj s0 k := by
          rw [← ht_eq]; exact (hadj s0 k).symm
        rw [hadj_t, q14]
        by_cases hk1 : k.val < i
        · have htB : t ∈ B := by
            rw [← ht_eq]; exact q80.mp (((hpart k).1).mpr ((q15 i k).mpr hk1))
          have h1 : ¬ G.Adj v t := hM.indep_Y v hvB t htB
          simp only [h1, false_iff]; dsimp [s0]; omega
        · by_cases hk2 : k.val < 2 * i
          · have htA : t ∈ A := by
              rw [← ht_eq]; exact q80.mp (((hpart k).2.1).mpr ((q16 i k).mpr ⟨by omega, hk2⟩))
            have h1 : G.Adj v t := hvA t htA
            simp only [h1, true_iff]; dsimp [s0]; omega
          · have htC : t ∈ C := by
              rw [← ht_eq]; exact q80.mp (((hpart k).2.2).mpr ((q17 i k).mpr (by omega)))
            have h1 : ¬ G.Adj v t := hvC t htC
            simp only [h1, false_iff]; dsimp [s0]; omega
    exact (e s0).2 (hT.2.1 v hvB (e s0).1 hs0B htw).symm
  · exfalso
    have hiso' := q68 hiso
    rcases hiso' with ⟨hi, e, hadj, hpart⟩
    rcases hv with ⟨hvB, hvC, hvA⟩
    let s1 : Fin (3 * i - 1) := ⟨2 * i - 1, by omega⟩
    have hs1A : (e s1).1 ∈ A :=
      q80.mp (((hpart s1).2.1).mpr ((q16 i s1).mpr ⟨by dsimp [s1]; omega, by dsimp [s1]; omega⟩))
    have hna : ¬ G.Adj v (e s1).1 := hvA _ hs1A
    obtain ⟨z, hzC, hzv, hzs1⟩ := (q72 hM).max_XY v hvB (e s1).1 hs1A hna
    have hzv_ne : z ≠ v := fun heq => Finset.disjoint_left.mp hM.disj_YZ hvB (heq ▸ hzC)
    set k := e.symm ⟨z, hzv_ne⟩
    have hz_eq : (e k).1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzv_ne⟩)
    have hkC : 2 * i ≤ k.val := (q17 i k).mp (((hpart k).2.2).mp (q80.mpr (hz_eq.symm ▸ hzC)))
    have hadj_k : (q6 i).Adj k s1 := (hadj k s1).mpr (by simpa [hz_eq] using hzs1)
    rw [q14] at hadj_k
    have hkLt := k.isLt
    dsimp [s1] at hadj_k
    omega
  · right
    exact q83 (q72 hM) (q68 hiso) hv
  · left
    exact q83 hM hiso hv

private lemma q85 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} {v : V} {i : ℕ}
    (hM : MaxSimpleTripartite G A B C)
    (hiso : q65 (G.comap Subtype.val) (q79 A v) (q79 B v) (q79 C v) i)
    (hv : q76 G B A C v) :
    q64 G A B C i := by
  rcases hiso with ⟨hi, e, hadj, hpart⟩
  rcases hv with ⟨hvB, hvA, hvC⟩
  have hpartA : ∀ s : q8 i, (e s).1 ∈ A ↔ s.1.val < i := fun s => by
    have := (hpart s).1; rw [q80, q15] at this; exact this
  have hpartB : ∀ s : q8 i, (e s).1 ∈ B ↔ i ≤ s.1.val ∧ s.1.val < 2 * i := fun s => by
    have := (hpart s).2.1; rw [q80, q16] at this; exact this
  have hpartC : ∀ s : q8 i, (e s).1 ∈ C ↔ 2 * i ≤ s.1.val := fun s => by
    have := (hpart s).2.2; rw [q80, q17] at this; exact this
  let toF : Fin (3 * i - 1) → V := fun s =>
    if hs : s.val = 2 * i - 1 then v else (e ⟨s, hs⟩).1
  let invF : V → Fin (3 * i - 1) := fun u =>
    if hu : u = v then ⟨2 * i - 1, by omega⟩ else (e.symm ⟨u, hu⟩).1
  have hleft : Function.LeftInverse invF toF := by
    intro s
    apply Fin.ext
    dsimp only [toF, invF]
    by_cases hs : s.val = 2 * i - 1
    · simp [hs]
    · simp only [dif_neg hs]
      have hne : (e ⟨s, hs⟩).1 ≠ v := (e ⟨s, hs⟩).2
      simp only [dif_neg hne]
      have : e.symm ⟨(e ⟨s, hs⟩).1, hne⟩ = ⟨s, hs⟩ := by simp
      rw [this]
  have hright : Function.RightInverse invF toF := by
    intro u
    dsimp only [invF, toF]
    by_cases hu : u = v
    · simp [hu]
    · simp only [dif_neg hu]
      have hne : (e.symm ⟨u, hu⟩).1.val ≠ 2 * i - 1 := (e.symm ⟨u, hu⟩).2
      simp only [dif_neg hne]
      have := e.apply_symm_apply ⟨u, hu⟩
      simp
  let equiv : Fin (3 * i - 1) ≃ V := ⟨toF, invF, hleft, hright⟩
  have hmem_v : ∀ s : Fin (3 * i - 1), ∀ hs : s.val ≠ 2 * i - 1,
      (q6 i).Adj ⟨2 * i - 1, by omega⟩ s ↔ G.Adj v (e ⟨s, hs⟩).1 := by
    intro s hs
    have hsLt := s.isLt
    rw [q14]
    by_cases h1 : s.val < i
    · have hA : (e ⟨s, hs⟩).1 ∈ A := (hpartA ⟨s, hs⟩).mpr h1
      simp only [hvA _ hA, iff_true]; omega
    · by_cases h2 : s.val < 2 * i
      · have hB : (e ⟨s, hs⟩).1 ∈ B := (hpartB ⟨s, hs⟩).mpr ⟨by dsimp; omega, h2⟩
        simp only [hM.indep_Y v hvB _ hB, iff_false]; omega
      · have hC : (e ⟨s, hs⟩).1 ∈ C := (hpartC ⟨s, hs⟩).mpr (by dsimp; omega)
        simp only [hvC _ hC, iff_false]; omega
  refine ⟨hi, equiv, ?_, ?_⟩
  · intro s t
    dsimp only [equiv, Equiv.coe_fn_mk, toF]
    by_cases hs : s.val = 2 * i - 1 <;> by_cases ht : t.val = 2 * i - 1
    · rw [dif_pos hs, dif_pos ht]
      have hst : s = t := Fin.ext (hs.trans ht.symm)
      rw [hst]
      exact ⟨fun h => absurd h (q5 i t), fun h => absurd h (G.loopless.irrefl v)⟩
    · rw [dif_pos hs, dif_neg ht]
      have hs_eq : s = ⟨2 * i - 1, by omega⟩ := Fin.ext hs
      rw [hs_eq]
      exact hmem_v t ht
    · rw [dif_neg hs, dif_pos ht]
      have ht_eq : t = ⟨2 * i - 1, by omega⟩ := Fin.ext ht
      rw [ht_eq, SimpleGraph.adj_comm, G.adj_comm]
      exact hmem_v s hs
    · rw [dif_neg hs, dif_neg ht]
      exact hadj ⟨s, hs⟩ ⟨t, ht⟩
  · intro s
    dsimp only [equiv, Equiv.coe_fn_mk, toF]
    by_cases hs : s.val = 2 * i - 1
    · rw [dif_pos hs, q15, q16, q17]
      have hv_nA : v ∉ A := fun h => Finset.disjoint_left.mp hM.disj_XY h hvB
      have hv_nC : v ∉ C := fun h => Finset.disjoint_left.mp hM.disj_YZ hvB h
      refine ⟨?_, ?_, ?_⟩
      · simp [hv_nA, hs]; omega
      · simp [hvB, hs]; omega
      · simp [hv_nC, hs]; omega
    · rw [dif_neg hs]
      have hp := hpart ⟨s, hs⟩
      simpa [q80] using hp

private lemma q86 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} {v : V} {i : ℕ}
    (hM : MaxSimpleTripartite G A B C) (hT : q13 G A B C)
    (hiso : q65 (G.comap Subtype.val) (q79 A v) (q79 B v) (q79 C v) i)
    (hcent : q76 G A B C v ∨ q76 G A C B v ∨
             q76 G B A C v ∨ q76 G B C A v ∨
             q76 G C A B v ∨ q76 G C B A v) :
    q64 G A B C i ∨ q64 G A C B i := by
  rcases hcent with hv | hv | hv | hv | hv | hv
  · exfalso
    rcases hiso with ⟨hi, e, hadj, hpart⟩
    rcases hv with ⟨hvA, hvB, hvC⟩
    let s0 : q8 i := q50 i 0 (by omega) (by omega)
    have hs0A : (e s0).1 ∈ A :=
      q80.mp (((hpart s0).1).mpr ((q15 i s0.1).mpr (by dsimp [s0, q50]; omega)))
    have htw : ∀ t, G.Adj v t ↔ G.Adj (e s0).1 t := by
      intro t
      by_cases htv : t = v
      · rw [htv]
        exact ⟨fun h => absurd h (G.loopless.irrefl v),
               fun h => absurd h (hM.indep_X _ hs0A v hvA)⟩
      · set k := e.symm ⟨t, htv⟩
        have ht_eq : (e k).1 = t := congrArg Subtype.val (e.apply_symm_apply ⟨t, htv⟩)
        have hkLt := k.1.isLt; have hk2 := k.2
        have hadj_t : G.Adj (e s0).1 t ↔ (q6 i).Adj s0.1 k.1 := by
          rw [← ht_eq]; exact (hadj s0 k).symm
        rw [hadj_t, q14]
        by_cases hk1 : k.1.val < i
        · have htA : t ∈ A := by
            rw [← ht_eq]; exact q80.mp (((hpart k).1).mpr ((q15 i k.1).mpr hk1))
          simp only [hM.indep_X v hvA t htA, false_iff]; dsimp [s0, q50]; omega
        · by_cases hk2' : k.1.val < 2 * i
          · have htB : t ∈ B := by
              rw [← ht_eq]; exact q80.mp (((hpart k).2.1).mpr ((q16 i k.1).mpr ⟨by omega, hk2'⟩))
            simp only [hvB t htB, true_iff]; dsimp [s0, q50]; omega
          · have htC : t ∈ C := by
              rw [← ht_eq]; exact q80.mp (((hpart k).2.2).mpr ((q17 i k.1).mpr (by omega)))
            simp only [hvC t htC, false_iff]; dsimp [s0, q50]; omega
    exact (e s0).2 (hT.1 v hvA (e s0).1 hs0A htw).symm
  · exfalso
    rcases hiso with ⟨hi, e, hadj, hpart⟩
    rcases hv with ⟨hvA, hvC, hvB⟩
    let s1 : q8 i := q50 i (i - 1) (by omega) (by omega)
    have hs1A : (e s1).1 ∈ A :=
      q80.mp (((hpart s1).1).mpr ((q15 i s1.1).mpr (by dsimp [s1, q50]; omega)))
    have htw : ∀ t, G.Adj v t ↔ G.Adj (e s1).1 t := by
      intro t
      by_cases htv : t = v
      · rw [htv]
        exact ⟨fun h => absurd h (G.loopless.irrefl v),
               fun h => absurd h (hM.indep_X _ hs1A v hvA)⟩
      · set k := e.symm ⟨t, htv⟩
        have ht_eq : (e k).1 = t := congrArg Subtype.val (e.apply_symm_apply ⟨t, htv⟩)
        have hkLt := k.1.isLt; have hk2 := k.2
        have hadj_t : G.Adj (e s1).1 t ↔ (q6 i).Adj s1.1 k.1 := by
          rw [← ht_eq]; exact (hadj s1 k).symm
        rw [hadj_t, q14]
        by_cases hk1 : k.1.val < i
        · have htA : t ∈ A := by
            rw [← ht_eq]; exact q80.mp (((hpart k).1).mpr ((q15 i k.1).mpr hk1))
          simp only [hM.indep_X v hvA t htA, false_iff]; dsimp [s1, q50]; omega
        · by_cases hk2' : k.1.val < 2 * i
          · have htB : t ∈ B := by
              rw [← ht_eq]; exact q80.mp (((hpart k).2.1).mpr ((q16 i k.1).mpr ⟨by omega, hk2'⟩))
            simp only [hvB t htB, false_iff]; dsimp [s1, q50]; omega
          · have htC : t ∈ C := by
              rw [← ht_eq]; exact q80.mp (((hpart k).2.2).mpr ((q17 i k.1).mpr (by omega)))
            simp only [hvC t htC, true_iff]; dsimp [s1, q50]; omega
    exact (e s1).2 (hT.1 v hvA (e s1).1 hs1A htw).symm
  · left
    exact q85 hM hiso hv
  · exfalso
    rcases hiso with ⟨hi, e, hadj, hpart⟩
    rcases hv with ⟨hvB, hvC, hvA⟩
    let s0 : q8 i := q50 i 0 (by omega) (by omega)
    have hs0A : (e s0).1 ∈ A :=
      q80.mp (((hpart s0).1).mpr ((q15 i s0.1).mpr (by dsimp [s0, q50]; omega)))
    have hna : ¬ G.Adj (e s0).1 v := fun h => hvA _ hs0A (G.adj_symm h)
    obtain ⟨z, hzC, hzs0, _⟩ := hM.max_XY (e s0).1 hs0A v hvB hna
    have hzv_ne : z ≠ v := fun heq => Finset.disjoint_left.mp hM.disj_YZ hvB (heq ▸ hzC)
    set k := e.symm ⟨z, hzv_ne⟩
    have hz_eq : (e k).1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzv_ne⟩)
    have hkC : 2 * i ≤ k.1.val := (q17 i k.1).mp (((hpart k).2.2).mp (q80.mpr (hz_eq.symm ▸ hzC)))
    have hadj_k : (q6 i).Adj k.1 s0.1 := (hadj k s0).mpr (by simpa [hz_eq] using hzs0)
    rw [q14] at hadj_k
    have hkLt := k.1.isLt
    dsimp [s0, q50] at hadj_k
    omega
  · right
    exact q85 (q73 hM) (q70 hiso) hv
  · exfalso
    rcases hiso with ⟨hi, e, hadj, hpart⟩
    rcases hv with ⟨hvC, hvB, hvA⟩
    let s1 : q8 i := q50 i (i - 1) (by omega) (by omega)
    have hs1A : (e s1).1 ∈ A :=
      q80.mp (((hpart s1).1).mpr ((q15 i s1.1).mpr (by dsimp [s1, q50]; omega)))
    have hna : ¬ G.Adj (e s1).1 v := fun h => hvA _ hs1A (G.adj_symm h)
    obtain ⟨y, hyB, hys1, _⟩ := hM.max_XZ (e s1).1 hs1A v hvC hna
    have hyv_ne : y ≠ v := fun heq => Finset.disjoint_left.mp hM.disj_YZ (heq ▸ hyB) hvC
    set k := e.symm ⟨y, hyv_ne⟩
    have hy_eq : (e k).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hyv_ne⟩)
    have hkB := (q16 i k.1).mp (((hpart k).2.1).mp (q80.mpr (hy_eq.symm ▸ hyB)))
    have hadj_k : (q6 i).Adj k.1 s1.1 := (hadj k s1).mpr (by simpa [hy_eq] using hys1)
    rw [q14] at hadj_k
    have hk2 := k.2
    dsimp [s1, q50] at hadj_k
    omega

private lemma q87 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} {v : V} {i : ℕ}
    (hM : MaxSimpleTripartite G A B C)
    (hiso : q66 (G.comap Subtype.val) (q79 A v) (q79 B v) (q79 C v) i)
    (hv : q76 G A B C v) :
    q65 G A B C i := by
  rcases hiso with ⟨hi, e, hadj, hpart⟩
  rcases hv with ⟨hvA, hvB, hvC⟩
  have hpartA : ∀ s : q9 i, (e s).1 ∈ A ↔ s.1.val < i := fun s => by
    have := (hpart s).1; rw [q80, q15] at this; exact this
  have hpartB : ∀ s : q9 i, (e s).1 ∈ B ↔ i ≤ s.1.val ∧ s.1.val < 2 * i := fun s => by
    have := (hpart s).2.1; rw [q80, q16] at this; exact this
  have hpartC : ∀ s : q9 i, (e s).1 ∈ C ↔ 2 * i ≤ s.1.val := fun s => by
    have := (hpart s).2.2; rw [q80, q17] at this; exact this
  let toF : q8 i → V := fun s =>
    if hs : s.1.val = 0 then v else (e ⟨s.1, hs, s.2⟩).1
  let invF : V → q8 i := fun u =>
    if hu : u = v then q50 i 0 (by omega) (by omega)
    else ⟨(e.symm ⟨u, hu⟩).1, (e.symm ⟨u, hu⟩).2.2⟩
  have hleft : Function.LeftInverse invF toF := by
    intro s
    apply Subtype.ext; apply Fin.ext
    dsimp only [toF, invF]
    by_cases hs : s.1.val = 0
    · simp [hs]
    · simp only [dif_neg hs]
      have hne : (e ⟨s.1, hs, s.2⟩).1 ≠ v := (e ⟨s.1, hs, s.2⟩).2
      simp only [dif_neg hne]
      have : e.symm ⟨(e ⟨s.1, hs, s.2⟩).1, hne⟩ = ⟨s.1, hs, s.2⟩ := by simp
      rw [this]
  have hright : Function.RightInverse invF toF := by
    intro u
    dsimp only [invF, toF]
    by_cases hu : u = v
    · simp [hu]
    · simp only [dif_neg hu]
      have hne : (e.symm ⟨u, hu⟩).1.val ≠ 0 := (e.symm ⟨u, hu⟩).2.1
      simp only [dif_neg hne]
      have := e.apply_symm_apply ⟨u, hu⟩
      simp
  let equiv : q8 i ≃ V := ⟨toF, invF, hleft, hright⟩
  have hmem_v : ∀ s : q8 i, ∀ hs : s.1.val ≠ 0,
      (q6 i).Adj ⟨0, by omega⟩ s.1 ↔ G.Adj v (e ⟨s.1, hs, s.2⟩).1 := by
    intro s hs
    have hsLt := s.1.isLt; have hs2 := s.2
    rw [q14]
    by_cases h1 : s.1.val < i
    · have hA : (e ⟨s.1, hs, s.2⟩).1 ∈ A := (hpartA ⟨s.1, hs, s.2⟩).mpr h1
      simp only [hM.indep_X v hvA _ hA, iff_false]; dsimp; omega
    · by_cases h2 : s.1.val < 2 * i
      · have hB : (e ⟨s.1, hs, s.2⟩).1 ∈ B := (hpartB ⟨s.1, hs, s.2⟩).mpr ⟨by dsimp; omega, h2⟩
        simp only [hvB _ hB, iff_true]; dsimp; omega
      · have hC : (e ⟨s.1, hs, s.2⟩).1 ∈ C := (hpartC ⟨s.1, hs, s.2⟩).mpr (by dsimp; omega)
        simp only [hvC _ hC, iff_false]; dsimp; omega
  refine ⟨hi, equiv, ?_, ?_⟩
  · intro s t
    change (q6 i).Adj s.1 t.1 ↔ G.Adj (toF s) (toF t)
    dsimp only [toF]
    by_cases hs : s.1.val = 0 <;> by_cases ht : t.1.val = 0
    · rw [dif_pos hs, dif_pos ht]
      have hst : s.1 = t.1 := Fin.ext (hs.trans ht.symm)
      rw [hst]
      exact ⟨fun h => absurd h (q5 i t.1), fun h => absurd h (G.loopless.irrefl v)⟩
    · rw [dif_pos hs, dif_neg ht]
      have hs_eq : s.1 = ⟨0, by omega⟩ := Fin.ext hs
      rw [hs_eq]
      exact hmem_v t ht
    · rw [dif_neg hs, dif_pos ht]
      have ht_eq : t.1 = ⟨0, by omega⟩ := Fin.ext ht
      rw [ht_eq, SimpleGraph.adj_comm, G.adj_comm]
      exact hmem_v s hs
    · rw [dif_neg hs, dif_neg ht]
      exact hadj ⟨s.1, hs, s.2⟩ ⟨t.1, ht, t.2⟩
  · intro s
    dsimp only [equiv, Equiv.coe_fn_mk, toF]
    by_cases hs : s.1.val = 0
    · rw [dif_pos hs, q15, q16, q17]
      have hv_nB : v ∉ B := fun h => Finset.disjoint_left.mp hM.disj_XY hvA h
      have hv_nC : v ∉ C := fun h => Finset.disjoint_left.mp hM.disj_XZ hvA h
      refine ⟨?_, ?_, ?_⟩
      · simp [hvA, hs]; omega
      · simp [hv_nB, hs]
      · simp [hv_nC, hs]; omega
    · rw [dif_neg hs]
      have hp := hpart ⟨s.1, hs, s.2⟩
      simpa [q80] using hp

private lemma q88 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} {v : V} {i : ℕ}
    (hM : MaxSimpleTripartite G A B C) (hT : q13 G A B C)
    (hiso : q66 (G.comap Subtype.val) (q79 A v) (q79 B v) (q79 C v) i)
    (hi2 : 2 ≤ i)
    (hcent : q76 G A B C v ∨ q76 G A C B v ∨
             q76 G B A C v ∨ q76 G B C A v ∨
             q76 G C A B v ∨ q76 G C B A v) :
    q65 G A B C i ∨ q65 G B A C i := by
  rcases hcent with hv | hv | hv | hv | hv | hv
  · left
    exact q87 hM hiso hv
  · exfalso
    rcases hiso with ⟨hi, e, hadj, hpart⟩
    rcases hv with ⟨hvA, hvC, hvB⟩
    let s1 : q9 i := q51 i (i - 1) (by omega) (by omega) (by omega)
    have hs1A : (e s1).1 ∈ A :=
      q80.mp (((hpart s1).1).mpr ((q15 i s1.1).mpr (by dsimp [s1, q51]; omega)))
    have htw : ∀ t, G.Adj v t ↔ G.Adj (e s1).1 t := by
      intro t
      by_cases htv : t = v
      · rw [htv]
        exact ⟨fun h => absurd h (G.loopless.irrefl v),
               fun h => absurd h (hM.indep_X _ hs1A v hvA)⟩
      · set k := e.symm ⟨t, htv⟩
        have ht_eq : (e k).1 = t := congrArg Subtype.val (e.apply_symm_apply ⟨t, htv⟩)
        have hkLt := k.1.isLt; have hk0 := k.2.1; have hk2 := k.2.2
        have hadj_t : G.Adj (e s1).1 t ↔ (q6 i).Adj s1.1 k.1 := by
          rw [← ht_eq]; exact (hadj s1 k).symm
        rw [hadj_t, q14]
        by_cases hk1 : k.1.val < i
        · have htA : t ∈ A := by
            rw [← ht_eq]; exact q80.mp (((hpart k).1).mpr ((q15 i k.1).mpr hk1))
          simp only [hM.indep_X v hvA t htA, false_iff]; dsimp [s1, q51]; omega
        · by_cases hk2' : k.1.val < 2 * i
          · have htB : t ∈ B := by
              rw [← ht_eq]; exact q80.mp (((hpart k).2.1).mpr ((q16 i k.1).mpr ⟨by omega, hk2'⟩))
            simp only [hvB t htB, false_iff]; dsimp [s1, q51]; omega
          · have htC : t ∈ C := by
              rw [← ht_eq]; exact q80.mp (((hpart k).2.2).mpr ((q17 i k.1).mpr (by omega)))
            simp only [hvC t htC, true_iff]; dsimp [s1, q51]; omega
    exact (e s1).2 (hT.1 v hvA (e s1).1 hs1A htw).symm
  · right
    exact q87 (q72 hM) (q69 hiso) hv
  · exfalso
    rcases hiso with ⟨hi, e, hadj, hpart⟩
    rcases hv with ⟨hvB, hvC, hvA⟩
    let s1 : q9 i := q51 i i (by omega) (by omega) (by omega)
    have hs1B : (e s1).1 ∈ B :=
      q80.mp (((hpart s1).2.1).mpr ((q16 i s1.1).mpr ⟨by dsimp [s1, q51]; omega, by dsimp [s1, q51]; omega⟩))
    have htw : ∀ t, G.Adj v t ↔ G.Adj (e s1).1 t := by
      intro t
      by_cases htv : t = v
      · rw [htv]
        exact ⟨fun h => absurd h (G.loopless.irrefl v),
               fun h => absurd h (hM.indep_Y _ hs1B v hvB)⟩
      · set k := e.symm ⟨t, htv⟩
        have ht_eq : (e k).1 = t := congrArg Subtype.val (e.apply_symm_apply ⟨t, htv⟩)
        have hkLt := k.1.isLt; have hk0 := k.2.1; have hk2 := k.2.2
        have hadj_t : G.Adj (e s1).1 t ↔ (q6 i).Adj s1.1 k.1 := by
          rw [← ht_eq]; exact (hadj s1 k).symm
        rw [hadj_t, q14]
        by_cases hk1 : k.1.val < i
        · have htA : t ∈ A := by
            rw [← ht_eq]; exact q80.mp (((hpart k).1).mpr ((q15 i k.1).mpr hk1))
          simp only [hvA t htA, false_iff]; dsimp [s1, q51]; omega
        · by_cases hk2' : k.1.val < 2 * i
          · have htB : t ∈ B := by
              rw [← ht_eq]; exact q80.mp (((hpart k).2.1).mpr ((q16 i k.1).mpr ⟨by omega, hk2'⟩))
            simp only [hM.indep_Y v hvB t htB, false_iff]; dsimp [s1, q51]; omega
          · have htC : t ∈ C := by
              rw [← ht_eq]; exact q80.mp (((hpart k).2.2).mpr ((q17 i k.1).mpr (by omega)))
            simp only [hvC t htC, true_iff]; dsimp [s1, q51]; omega
    exact (e s1).2 (hT.2.1 v hvB (e s1).1 hs1B htw).symm
  · exfalso
    rcases hiso with ⟨hi, e, hadj, hpart⟩
    rcases hv with ⟨hvC, hvA, hvB⟩
    let s1 : q9 i := q51 i i (by omega) (by omega) (by omega)
    have hs1B : (e s1).1 ∈ B :=
      q80.mp (((hpart s1).2.1).mpr ((q16 i s1.1).mpr ⟨by dsimp [s1, q51]; omega, by dsimp [s1, q51]; omega⟩))
    have hna : ¬ G.Adj (e s1).1 v := fun h => hvB _ hs1B (G.adj_symm h)
    obtain ⟨x, hxA, hxs1, _⟩ := hM.max_YZ (e s1).1 hs1B v hvC hna
    have hxv_ne : x ≠ v := fun heq => Finset.disjoint_left.mp hM.disj_XZ (heq ▸ hxA) hvC
    set k := e.symm ⟨x, hxv_ne⟩
    have hx_eq : (e k).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxv_ne⟩)
    have hkA : k.1.val < i := (q15 i k.1).mp (((hpart k).1).mp (q80.mpr (hx_eq.symm ▸ hxA)))
    have hadj_k : (q6 i).Adj k.1 s1.1 := (hadj k s1).mpr (by simpa [hx_eq] using hxs1)
    rw [q14] at hadj_k
    have hk0 := k.2.1
    dsimp [s1, q51] at hadj_k
    omega
  · exfalso
    rcases hiso with ⟨hi, e, hadj, hpart⟩
    rcases hv with ⟨hvC, hvB, hvA⟩
    let s1 : q9 i := q51 i (i - 1) (by omega) (by omega) (by omega)
    have hs1A : (e s1).1 ∈ A :=
      q80.mp (((hpart s1).1).mpr ((q15 i s1.1).mpr (by dsimp [s1, q51]; omega)))
    have hna : ¬ G.Adj (e s1).1 v := fun h => hvA _ hs1A (G.adj_symm h)
    obtain ⟨y, hyB, hys1, _⟩ := hM.max_XZ (e s1).1 hs1A v hvC hna
    have hyv_ne : y ≠ v := fun heq => Finset.disjoint_left.mp hM.disj_YZ (heq ▸ hyB) hvC
    set k := e.symm ⟨y, hyv_ne⟩
    have hy_eq : (e k).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hyv_ne⟩)
    have hkB := (q16 i k.1).mp (((hpart k).2.1).mp (q80.mpr (hy_eq.symm ▸ hyB)))
    have hadj_k : (q6 i).Adj k.1 s1.1 := (hadj k s1).mpr (by simpa [hy_eq] using hys1)
    rw [q14] at hadj_k
    have hk2 := k.2.2
    dsimp [s1, q51] at hadj_k
    omega

/-! ### Section 6: Theorem 8 (Classification of twin-free maximal simple tripartite graphs) -/

private lemma q89 {α : Type*} {X Y Z A B C P Q R : α}
    (h1 : (A = X ∧ B = Y ∧ C = Z) ∨ (A = X ∧ B = Z ∧ C = Y) ∨
          (A = Y ∧ B = X ∧ C = Z) ∨ (A = Y ∧ B = Z ∧ C = X) ∨
          (A = Z ∧ B = X ∧ C = Y) ∨ (A = Z ∧ B = Y ∧ C = X))
    (h2 : (P = A ∧ Q = B ∧ R = C) ∨ (P = A ∧ Q = C ∧ R = B) ∨
          (P = B ∧ Q = A ∧ R = C) ∨ (P = B ∧ Q = C ∧ R = A) ∨
          (P = C ∧ Q = A ∧ R = B) ∨ (P = C ∧ Q = B ∧ R = A)) :
    (P = X ∧ Q = Y ∧ R = Z) ∨ (P = X ∧ Q = Z ∧ R = Y) ∨
    (P = Y ∧ Q = X ∧ R = Z) ∨ (P = Y ∧ Q = Z ∧ R = X) ∨
    (P = Z ∧ Q = X ∧ R = Y) ∨ (P = Z ∧ Q = Y ∧ R = X) := by
  rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  simp

private lemma q90 {V : Type*} {G : SimpleGraph V} {X Y Z A B C : Finset V} {v : V}
    (hp : (A = X ∧ B = Y ∧ C = Z) ∨ (A = X ∧ B = Z ∧ C = Y) ∨
          (A = Y ∧ B = X ∧ C = Z) ∨ (A = Y ∧ B = Z ∧ C = X) ∨
          (A = Z ∧ B = X ∧ C = Y) ∨ (A = Z ∧ B = Y ∧ C = X))
    (hv : q76 G X Y Z v ∨ q76 G X Z Y v ∨
          q76 G Y X Z v ∨ q76 G Y Z X v ∨
          q76 G Z X Y v ∨ q76 G Z Y X v) :
    q76 G A B C v ∨ q76 G A C B v ∨
    q76 G B A C v ∨ q76 G B C A v ∨
    q76 G C A B v ∨ q76 G C B A v := by
  rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases hv with h | h | h | h | h | h <;>
  simp [h]

private lemma q91 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} {v : V}
    (huniq : ∀ u : V, u = v) (hvA : v ∈ A) (hM : MaxSimpleTripartite G A B C) :
    q65 G A B C 1 := by
  have hB : v ∉ B := fun h => Finset.disjoint_left.mp hM.disj_XY hvA h
  have hC : v ∉ C := fun h => Finset.disjoint_left.mp hM.disj_XZ hvA h
  let e : q8 1 ≃ V :=
    { toFun := fun _ => v
      invFun := fun _ => q50 1 0 (by omega) (by omega)
      left_inv := fun s => by
        apply Subtype.ext; apply Fin.ext
        have := s.1.isLt; have := s.2; dsimp [q50]; omega
      right_inv := fun u => (huniq u).symm }
  refine ⟨le_rfl, e, ?_, ?_⟩
  · intro s t
    have hs : s.1.val = 0 := by have := s.1.isLt; have := s.2; omega
    have ht : t.1.val = 0 := by have := t.1.isLt; have := t.2; omega
    have hst : s.1 = t.1 := Fin.ext (hs.trans ht.symm)
    change (q6 1).Adj s.1 t.1 ↔ G.Adj v v
    rw [hst]
    exact ⟨fun h => absurd h (q5 1 t.1), fun h => absurd h (G.loopless.irrefl v)⟩
  · intro s
    have hs : s.1.val = 0 := by have := s.1.isLt; have := s.2; omega
    change (v ∈ A ↔ q7 1 s.1 = 0) ∧
           (v ∈ B ↔ q7 1 s.1 = 1) ∧
           (v ∈ C ↔ q7 1 s.1 = 2)
    rw [q15, q16, q17]
    simp [hvA, hB, hC, hs]

private lemma q92 : ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y Z : Finset V),
    Fintype.card V = n →
    MaxSimpleTripartite G X Y Z → q13 G X Y Z →
    (∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj u w) →
    ∃ (A B C : Finset V),
      ((A = X ∧ B = Y ∧ C = Z) ∨ (A = X ∧ B = Z ∧ C = Y) ∨
       (A = Y ∧ B = X ∧ C = Z) ∨ (A = Y ∧ B = Z ∧ C = X) ∨
       (A = Z ∧ B = X ∧ C = Y) ∨ (A = Z ∧ B = Y ∧ C = X)) ∧
      ∃ i : ℕ, q64 G A B C i ∨ q65 G A B C i ∨ q66 G A B C i := by
  intro n
  induction n with
  | zero =>
    intro V _ _ G _ X Y Z hcard _ _ _
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    have : IsEmpty (q9 1) := ⟨fun s => by have := s.1.isLt; have := s.2.1; have := s.2.2; omega⟩
    refine ⟨X, Y, Z, Or.inl ⟨rfl, rfl, rfl⟩, 1, Or.inr (Or.inr ⟨le_rfl, Equiv.equivOfIsEmpty _ _, ?_, ?_⟩)⟩
    · intro s; exact isEmptyElim s
    · intro s; exact isEmptyElim s
  | succ m ih =>
    intro V _ _ G _ X Y Z hcard hM hT htri
    cases m with
    | zero =>
      obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.mp hcard
      have hvc : v ∈ X ∪ Y ∪ Z := by rw [hM.cover]; exact Finset.mem_univ v
      rcases Finset.mem_union.mp hvc with hXY | hvZ
      · rcases Finset.mem_union.mp hXY with hvX | hvY
        · exact ⟨X, Y, Z, Or.inl ⟨rfl, rfl, rfl⟩, 1, Or.inr (Or.inl (q91 hv hvX hM))⟩
        · exact ⟨Y, X, Z, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), 1,
            Or.inr (Or.inl (q91 hv hvY (q72 hM)))⟩
      · exact ⟨Z, X, Y, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))), 1,
          Or.inr (Or.inl (q91 hv hvZ (q72 (q73 hM))))⟩
    | succ k =>
      have hcard2 : 2 ≤ Fintype.card V := by omega
      obtain ⟨v, hv⟩ := q78 G X Y Z hM hT htri hcard2
      obtain ⟨hM', hT'⟩ := q82 hM hT hv
      let _ : DecidableRel (G.comap (Subtype.val : {u : V // u ≠ v} → V)).Adj :=
        fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1))
      have hcard' : Fintype.card {u : V // u ≠ v} = k + 1 := by
        have := Fintype.card_subtype_compl (fun u : V => u = v)
        simp only [Fintype.card_unique] at this
        change Fintype.card {u : V // ¬ u = v} = k + 1
        omega
      have htri' : ∀ u w t : {u : V // u ≠ v},
          (G.comap Subtype.val).Adj u w → (G.comap Subtype.val).Adj w t →
          ¬ (G.comap Subtype.val).Adj u t := fun u w t => htri u.1 w.1 t.1
      obtain ⟨A', B', C', hperm', i, hiso⟩ :=
        ih (G.comap Subtype.val) (q79 X v) (q79 Y v) (q79 Z v) hcard' hM' hT' htri'
      have hlift : ∃ A B C : Finset V,
          ((A = X ∧ B = Y ∧ C = Z) ∨ (A = X ∧ B = Z ∧ C = Y) ∨
           (A = Y ∧ B = X ∧ C = Z) ∨ (A = Y ∧ B = Z ∧ C = X) ∨
           (A = Z ∧ B = X ∧ C = Y) ∨ (A = Z ∧ B = Y ∧ C = X)) ∧
          A' = q79 A v ∧ B' = q79 B v ∧ C' = q79 C v := by
        rcases hperm' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                           ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨X, Y, Z, Or.inl ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
        · exact ⟨X, Z, Y, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), rfl, rfl, rfl⟩
        · exact ⟨Y, X, Z, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), rfl, rfl, rfl⟩
        · exact ⟨Y, Z, X, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))), rfl, rfl, rfl⟩
        · exact ⟨Z, X, Y, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))), rfl, rfl, rfl⟩
        · exact ⟨Z, Y, X, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))), rfl, rfl, rfl⟩
      obtain ⟨A, B, C, hperm, rfl, rfl, rfl⟩ := hlift
      have hM_ABC := q74 hM hperm
      have hT_ABC := q75 hT hperm
      have hv_ABC := q90 hperm hv
      rcases hiso with hG | hGP | hGDP
      · rcases q84 hM_ABC hT_ABC hG hv_ABC with h1 | h2
        · exact ⟨C, A, B, q89 hperm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))),
            i + 1, Or.inr (Or.inr h1)⟩
        · exact ⟨C, B, A, q89 hperm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))),
            i + 1, Or.inr (Or.inr h2)⟩
      · rcases q86 hM_ABC hT_ABC hGP hv_ABC with h1 | h2
        · exact ⟨A, B, C, hperm, i, Or.inl h1⟩
        · exact ⟨A, C, B, q89 hperm (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), i, Or.inl h2⟩
      · have hi2 : 2 ≤ i := by
          rcases hGDP with ⟨hi1, e, _, _⟩
          by_contra hlt
          have hi_eq : i = 1 := by omega
          subst hi_eq
          have hpos : 0 < Fintype.card {u : V // u ≠ v} := by omega
          obtain ⟨u⟩ := Fintype.card_pos_iff.mp hpos
          have s := e.symm u
          have := s.1.isLt; have := s.2.1; have := s.2.2; omega
        rcases q88 hM_ABC hT_ABC hGDP hi2 hv_ABC with h1 | h2
        · exact ⟨A, B, C, hperm, i, Or.inr (Or.inl h1)⟩
        · exact ⟨B, A, C, q89 hperm (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))), i, Or.inr (Or.inl h2)⟩

theorem q93 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y Z : Finset V)
    (hM : MaxSimpleTripartite G X Y Z) (hT : q13 G X Y Z)
    (htri : ∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj u w) :
    ∃ (A B C : Finset V),
      ((A = X ∧ B = Y ∧ C = Z) ∨ (A = X ∧ B = Z ∧ C = Y) ∨
       (A = Y ∧ B = X ∧ C = Z) ∨ (A = Y ∧ B = Z ∧ C = X) ∨
       (A = Z ∧ B = X ∧ C = Y) ∨ (A = Z ∧ B = Y ∧ C = X)) ∧
      ∃ i : ℕ, q64 G A B C i ∨ q65 G A B C i ∨ q66 G A B C i :=
  q92 (Fintype.card V) G X Y Z rfl hM hT htri

/-! ### Section 7: Corollaries (3-colorable Andrasfai, twin quotient, Claims 12-13, DPrime central pair) -/

theorem q94 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y Z : Finset V) (i : ℕ)
    (hiso : q66 G X Y Z i) (hi2 : 2 ≤ i) :
    (∃ x1 ∈ X, ∀ y ∈ Y, ¬ G.Adj x1 y) ∧ (∃ y1 ∈ Y, ∀ x ∈ X, ¬ G.Adj y1 x) := by
  rcases hiso with ⟨_, e, hadj, hpart⟩
  let sx : q9 i := q51 i (i - 1) (by omega) (by omega) (by omega)
  let sy : q9 i := q51 i i (by omega) (by omega) (by omega)
  have hxX : e sx ∈ X :=
    (hpart sx).1.mpr ((q15 i sx.1).mpr (by dsimp [sx, q51]; omega))
  have hyY : e sy ∈ Y :=
    (hpart sy).2.1.mpr ((q16 i sy.1).mpr ⟨by dsimp [sy, q51]; omega, by dsimp [sy, q51]; omega⟩)
  refine ⟨⟨e sx, hxX, ?_⟩, ⟨e sy, hyY, ?_⟩⟩
  · intro y hy had
    set t := e.symm y
    have ht_eq : e t = y := e.apply_symm_apply y
    have ht1 := (q16 i t.1).mp ((hpart t).2.1.mp (ht_eq.symm ▸ hy))
    have ha : (q6 i).Adj sx.1 t.1 := (hadj sx t).mpr (by simpa [ht_eq] using had)
    rw [q14] at ha
    have ht2 := t.2.2
    dsimp [sx, q51] at ha
    omega
  · intro x hx had
    set t := e.symm x
    have ht_eq : e t = x := e.apply_symm_apply x
    have ht0 := (q15 i t.1).mp ((hpart t).1.mp (ht_eq.symm ▸ hx))
    have ha : (q6 i).Adj sy.1 t.1 := (hadj sy t).mpr (by simpa [ht_eq] using had)
    rw [q14] at ha
    have ht0' := t.2.1
    dsimp [sy, q51] at ha
    omega

theorem q95 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y Z : Finset V) (i : ℕ)
    (hiso : q66 G X Y Z i) (hX : X.Nonempty) : 2 ≤ i := by
  rcases hiso with ⟨hi, e, _, _⟩
  obtain ⟨x, _⟩ := hX
  set s := e.symm x
  have := s.1.isLt; have := s.2.1; have := s.2.2; omega

theorem q96 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y Z : Finset V)
    (hM : MaxSimpleTripartite G X Y Z)
    (htri : ∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj u w)
    (hmax : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj w u ∧ G.Adj w v)
    (htf : ∀ u v, (∀ w, G.Adj u w ↔ G.Adj v w) → u = v)
    (hnb : ¬ G.Colorable 2) :
    ∃ k : ℕ, 2 ≤ k ∧ Nonempty (G ≃g q6 k) := by
  have hT : q13 G X Y Z :=
    ⟨fun u _ v _ h => htf u v h, fun u _ v _ h => htf u v h, fun u _ v _ h => htf u v h⟩
  obtain ⟨A, B, C, _, i, hiso⟩ := q93 G X Y Z hM hT htri
  rcases hiso with ⟨hi, e, hadj, _⟩ | ⟨hi, e, hadj, _⟩ | ⟨hi, e, hadj, _⟩
  · by_cases hi2 : 2 ≤ i
    · refine ⟨i, hi2, ⟨⟨e.symm, ?_⟩⟩⟩
      intro u v
      have := hadj (e.symm u) (e.symm v)
      simpa using this
    · exfalso
      have hi1 : i = 1 := by omega
      subst hi1
      apply hnb
      refine ⟨SimpleGraph.Coloring.mk (fun u => e.symm u) ?_⟩
      intro u v huv
      exact fun heq => G.ne_of_adj huv (e.symm.injective heq)
  · exfalso
    by_cases hi2 : 2 ≤ i
    · let s0 : q8 i := q50 i 0 (by omega) (by omega)
      let s1 : q8 i := q50 i (i - 1) (by omega) (by omega)
      have hne : e s0 ≠ e s1 := fun heq => by
        have := congrArg (fun p : q8 i => p.1.val) (e.injective heq)
        dsimp [s0, s1, q50] at this; omega
      have hna : ¬ G.Adj (e s0) (e s1) := by
        rw [← hadj s0 s1]
        change ¬ (q6 i).Adj s0.1 s1.1
        rw [q14]; dsimp [s0, s1, q50]; omega
      obtain ⟨w, hw0, hw1⟩ := hmax (e s0) (e s1) hne hna
      set t := e.symm w
      have ht_eq : e t = w := e.apply_symm_apply w
      have ha0 : (q6 i).Adj t.1 s0.1 := (hadj t s0).mpr (by simpa [ht_eq] using hw0)
      have ha1 : (q6 i).Adj t.1 s1.1 := (hadj t s1).mpr (by simpa [ht_eq] using hw1)
      rw [q14] at ha0 ha1
      have htLt := t.1.isLt; have ht2 := t.2
      dsimp [s0, s1, q50] at ha0 ha1
      omega
    · have hi1 : i = 1 := by omega
      subst hi1
      apply hnb
      refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
      intro u v huv
      have ha : (q6 1).Adj (e.symm u).1 (e.symm v).1 := (hadj (e.symm u) (e.symm v)).mpr (by simpa using huv)
      rw [q14] at ha
      have h1 := (e.symm u).1.isLt; have h2 := (e.symm u).2
      have h3 := (e.symm v).1.isLt; have h4 := (e.symm v).2
      omega
  · exfalso
    by_cases hi2 : 2 ≤ i
    · let s0 : q9 i := q51 i (i - 1) (by omega) (by omega) (by omega)
      let s1 : q9 i := q51 i i (by omega) (by omega) (by omega)
      have htw : ∀ w, G.Adj (e s0) w ↔ G.Adj (e s1) w := by
        intro w
        set t := e.symm w
        have ht_eq : e t = w := e.apply_symm_apply w
        rw [← ht_eq, ← hadj s0 t, ← hadj s1 t]
        change (q6 i).Adj s0.1 t.1 ↔ (q6 i).Adj s1.1 t.1
        rw [q14, q14]
        have htLt := t.1.isLt; have ht0 := t.2.1; have ht2 := t.2.2
        dsimp [s0, s1, q51]
        omega
      have heq := congrArg (fun p : q9 i => p.1.val) (e.injective (htf (e s0) (e s1) htw))
      dsimp [s0, s1, q51] at heq
      omega
    · have hi1 : i = 1 := by omega
      subst hi1
      apply hnb
      refine ⟨SimpleGraph.Coloring.mk (fun u => by
        have s := e.symm u
        have := s.1.isLt; have := s.2.1; have := s.2.2; omega) ?_⟩
      intro u _ _
      have s := e.symm u
      have := s.1.isLt; have := s.2.1; have := s.2.2; omega

/-! ### Within-part twin transversal reduction (`q98`) -/

private lemma q97 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∃ T : Finset V, T ⊆ S ∧
      (∀ u ∈ S, ∃ r ∈ T, ∀ t, G.Adj u t ↔ G.Adj r t) ∧
      (∀ r1 ∈ T, ∀ r2 ∈ T, (∀ t, G.Adj r1 t ↔ G.Adj r2 t) → r1 = r2) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a S ha ih =>
    obtain ⟨T, hTS, hcov, htf⟩ := ih
    by_cases hrep : ∃ r ∈ T, ∀ t, G.Adj a t ↔ G.Adj r t
    · refine ⟨T, hTS.trans (Finset.subset_insert a S), ?_, htf⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huS
      · exact hrep
      · exact hcov u huS
    · push Not at hrep
      refine ⟨insert a T, Finset.insert_subset_insert a hTS, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huS
        · exact ⟨u, Finset.mem_insert_self u T, fun _ => Iff.rfl⟩
        · obtain ⟨r, hrT, htw⟩ := hcov u huS
          exact ⟨r, Finset.mem_insert_of_mem hrT, htw⟩
      · intro r1 hr1 r2 hr2 htw
        rcases Finset.mem_insert.mp hr1 with rfl | hr1T <;>
        rcases Finset.mem_insert.mp hr2 with rfl | hr2T
        · rfl
        · obtain ⟨t, ht⟩ := hrep r2 hr2T
          have := htw t; tauto
        · obtain ⟨t, ht⟩ := hrep r1 hr1T
          have := htw t; tauto
        · exact htf r1 hr1T r2 hr2T htw

theorem q98 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y Z : Finset V)
    (hM : MaxSimpleTripartite G X Y Z)
    (htri : ∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj u w) :
    ∃ (X0 Y0 Z0 : Finset V),
      X0 ⊆ X ∧ Y0 ⊆ Y ∧ Z0 ⊆ Z ∧
      (∀ u ∈ X, ∃ r ∈ X0, ∀ t, G.Adj u t ↔ G.Adj r t) ∧
      (∀ u ∈ Y, ∃ r ∈ Y0, ∀ t, G.Adj u t ↔ G.Adj r t) ∧
      (∀ u ∈ Z, ∃ r ∈ Z0, ∀ t, G.Adj u t ↔ G.Adj r t) ∧
      (∀ r1 ∈ X0, ∀ r2 ∈ X0, (∀ t, G.Adj r1 t ↔ G.Adj r2 t) → r1 = r2) ∧
      (∀ r1 ∈ Y0, ∀ r2 ∈ Y0, (∀ t, G.Adj r1 t ↔ G.Adj r2 t) → r1 = r2) ∧
      (∀ r1 ∈ Z0, ∀ r2 ∈ Z0, (∀ t, G.Adj r1 t ↔ G.Adj r2 t) → r1 = r2) ∧
      let W := {u : V // u ∈ X0 ∪ Y0 ∪ Z0}
      let X0' : Finset W := Finset.univ.filter (fun u => u.1 ∈ X0)
      let Y0' : Finset W := Finset.univ.filter (fun u => u.1 ∈ Y0)
      let Z0' : Finset W := Finset.univ.filter (fun u => u.1 ∈ Z0)
      ∃ (A B C : Finset W),
        ((A = X0' ∧ B = Y0' ∧ C = Z0') ∨ (A = X0' ∧ B = Z0' ∧ C = Y0') ∨
         (A = Y0' ∧ B = X0' ∧ C = Z0') ∨ (A = Y0' ∧ B = Z0' ∧ C = X0') ∨
         (A = Z0' ∧ B = X0' ∧ C = Y0') ∨ (A = Z0' ∧ B = Y0' ∧ C = X0')) ∧
        ∃ i : ℕ,
          q64 (G.comap Subtype.val) A B C i ∨
          q65 (G.comap Subtype.val) A B C i ∨
          q66 (G.comap Subtype.val) A B C i := by
  obtain ⟨X0, hX0s, hX0c, hX0tf⟩ := q97 G X
  obtain ⟨Y0, hY0s, hY0c, hY0tf⟩ := q97 G Y
  obtain ⟨Z0, hZ0s, hZ0c, hZ0tf⟩ := q97 G Z
  refine ⟨X0, Y0, Z0, hX0s, hY0s, hZ0s, hX0c, hY0c, hZ0c, hX0tf, hY0tf, hZ0tf, ?_⟩
  let W := {u : V // u ∈ X0 ∪ Y0 ∪ Z0}
  let _ : DecidableRel (G.comap (Subtype.val : W → V)).Adj :=
    fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1))
  let X0' : Finset W := Finset.univ.filter (fun u => u.1 ∈ X0)
  let Y0' : Finset W := Finset.univ.filter (fun u => u.1 ∈ Y0)
  let Z0' : Finset W := Finset.univ.filter (fun u => u.1 ∈ Z0)
  have hcov_all : ∀ t : V, ∃ r : W, ∀ u, G.Adj u t ↔ G.Adj u r.1 := by
    intro t
    have ht : t ∈ X ∪ Y ∪ Z := by rw [hM.cover]; exact Finset.mem_univ t
    rcases Finset.mem_union.mp ht with hXY | htZ
    · rcases Finset.mem_union.mp hXY with htX | htY
      · obtain ⟨r, hr, htw⟩ := hX0c t htX
        exact ⟨⟨r, Finset.mem_union_left _ (Finset.mem_union_left _ hr)⟩,
          fun u => by rw [G.adj_comm, htw u, G.adj_comm]⟩
      · obtain ⟨r, hr, htw⟩ := hY0c t htY
        exact ⟨⟨r, Finset.mem_union_left _ (Finset.mem_union_right _ hr)⟩,
          fun u => by rw [G.adj_comm, htw u, G.adj_comm]⟩
    · obtain ⟨r, hr, htw⟩ := hZ0c t htZ
      exact ⟨⟨r, Finset.mem_union_right _ hr⟩,
        fun u => by rw [G.adj_comm, htw u, G.adj_comm]⟩
  have hM0 : MaxSimpleTripartite (G.comap (Subtype.val : W → V)) X0' Y0' Z0' :=
    { disj_XY := Finset.disjoint_left.mpr fun u huX huY =>
        Finset.disjoint_left.mp hM.disj_XY (hX0s (Finset.mem_filter.mp huX).2)
          (hY0s (Finset.mem_filter.mp huY).2)
      disj_XZ := Finset.disjoint_left.mpr fun u huX huZ =>
        Finset.disjoint_left.mp hM.disj_XZ (hX0s (Finset.mem_filter.mp huX).2)
          (hZ0s (Finset.mem_filter.mp huZ).2)
      disj_YZ := Finset.disjoint_left.mpr fun u huY huZ =>
        Finset.disjoint_left.mp hM.disj_YZ (hY0s (Finset.mem_filter.mp huY).2)
          (hZ0s (Finset.mem_filter.mp huZ).2)
      cover := by
        ext u
        simp only [Finset.mem_union, X0', Y0', Z0', Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hu := u.2
        simp only [Finset.mem_union] at hu
        exact hu
      indep_X := fun u hu w hw =>
        hM.indep_X u.1 (hX0s (Finset.mem_filter.mp hu).2) w.1 (hX0s (Finset.mem_filter.mp hw).2)
      indep_Y := fun u hu w hw =>
        hM.indep_Y u.1 (hY0s (Finset.mem_filter.mp hu).2) w.1 (hY0s (Finset.mem_filter.mp hw).2)
      indep_Z := fun u hu w hw =>
        hM.indep_Z u.1 (hZ0s (Finset.mem_filter.mp hu).2) w.1 (hZ0s (Finset.mem_filter.mp hw).2)
      no2K2_XY := fun x1 hx1 x2 hx2 y1 hy1 y2 hy2 =>
        hM.no2K2_XY x1.1 (hX0s (Finset.mem_filter.mp hx1).2) x2.1 (hX0s (Finset.mem_filter.mp hx2).2)
                    y1.1 (hY0s (Finset.mem_filter.mp hy1).2) y2.1 (hY0s (Finset.mem_filter.mp hy2).2)
      no2K2_XZ := fun x1 hx1 x2 hx2 z1 hz1 z2 hz2 =>
        hM.no2K2_XZ x1.1 (hX0s (Finset.mem_filter.mp hx1).2) x2.1 (hX0s (Finset.mem_filter.mp hx2).2)
                    z1.1 (hZ0s (Finset.mem_filter.mp hz1).2) z2.1 (hZ0s (Finset.mem_filter.mp hz2).2)
      no2K2_YZ := fun y1 hy1 y2 hy2 z1 hz1 z2 hz2 =>
        hM.no2K2_YZ y1.1 (hY0s (Finset.mem_filter.mp hy1).2) y2.1 (hY0s (Finset.mem_filter.mp hy2).2)
                    z1.1 (hZ0s (Finset.mem_filter.mp hz1).2) z2.1 (hZ0s (Finset.mem_filter.mp hz2).2)
      max_XY := fun x hx y hy hna => by
        obtain ⟨z, hz, hzx, hzy⟩ := hM.max_XY x.1 (hX0s (Finset.mem_filter.mp hx).2)
          y.1 (hY0s (Finset.mem_filter.mp hy).2) hna
        obtain ⟨r, hr, htw⟩ := hZ0c z hz
        exact ⟨⟨r, Finset.mem_union_right _ hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩,
          (htw x.1).mp hzx, (htw y.1).mp hzy⟩
      max_XZ := fun x hx z hz hna => by
        obtain ⟨y, hy, hyx, hyz⟩ := hM.max_XZ x.1 (hX0s (Finset.mem_filter.mp hx).2)
          z.1 (hZ0s (Finset.mem_filter.mp hz).2) hna
        obtain ⟨r, hr, htw⟩ := hY0c y hy
        exact ⟨⟨r, Finset.mem_union_left _ (Finset.mem_union_right _ hr)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, (htw x.1).mp hyx, (htw z.1).mp hyz⟩
      max_YZ := fun y hy z hz hna => by
        obtain ⟨x, hx, hxy, hxz⟩ := hM.max_YZ y.1 (hY0s (Finset.mem_filter.mp hy).2)
          z.1 (hZ0s (Finset.mem_filter.mp hz).2) hna
        obtain ⟨r, hr, htw⟩ := hX0c x hx
        exact ⟨⟨r, Finset.mem_union_left _ (Finset.mem_union_left _ hr)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, (htw y.1).mp hxy, (htw z.1).mp hxz⟩ }
  have hT0 : q13 (G.comap (Subtype.val : W → V)) X0' Y0' Z0' := by
    have lift_tw : ∀ u w : W, (∀ r : W, (G.comap Subtype.val).Adj u r ↔ (G.comap Subtype.val).Adj w r) →
        ∀ t : V, G.Adj u.1 t ↔ G.Adj w.1 t := by
      intro u w htw t
      obtain ⟨r, hr⟩ := hcov_all t
      rw [hr u.1, hr w.1]
      exact htw r
    exact ⟨fun u hu w hw htw => Subtype.ext (hX0tf u.1 (Finset.mem_filter.mp hu).2 w.1 (Finset.mem_filter.mp hw).2 (lift_tw u w htw)),
           fun u hu w hw htw => Subtype.ext (hY0tf u.1 (Finset.mem_filter.mp hu).2 w.1 (Finset.mem_filter.mp hw).2 (lift_tw u w htw)),
           fun u hu w hw htw => Subtype.ext (hZ0tf u.1 (Finset.mem_filter.mp hu).2 w.1 (Finset.mem_filter.mp hw).2 (lift_tw u w htw))⟩
  have htri0 : ∀ u v w : W, (G.comap Subtype.val).Adj u v → (G.comap Subtype.val).Adj v w →
      ¬ (G.comap Subtype.val).Adj u w := fun u v w => htri u.1 v.1 w.1
  exact q93 (G.comap (Subtype.val : W → V)) X0' Y0' Z0' hM0 hT0 htri0

/-! ### Helper 2a (`q102`) -/

private lemma q99 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {P Q R : Finset W} {i : ℕ}
    (hiso : q64 H P Q R i) (hRne : R.Nonempty) :
    (¬ ((∃ p ∈ P, ∀ q ∈ Q, ¬ H.Adj p q) ∧ (∃ q ∈ Q, ∀ p ∈ P, ¬ H.Adj q p))) ∧
    (¬ ((∃ p ∈ P, ∀ r ∈ R, ¬ H.Adj p r) ∧ (∃ r ∈ R, ∀ p ∈ P, ¬ H.Adj r p))) ∧
    (¬ ((∃ q ∈ Q, ∀ r ∈ R, ¬ H.Adj q r) ∧ (∃ r ∈ R, ∀ q ∈ Q, ¬ H.Adj r q))) := by
  rcases hiso with ⟨hi, e, hadj, hpart⟩
  have hi2 : 2 ≤ i := by
    obtain ⟨r, hr⟩ := hRne
    have h2 := (q17 i (e.symm r)).mp ((hpart (e.symm r)).2.2.mp (by simpa using hr))
    have := (e.symm r).isLt; omega
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨p, hp, hpQ⟩, _⟩
    let s1 : Fin (3 * i - 1) := ⟨2 * i - 1, by omega⟩
    have hs1Q : e s1 ∈ Q := (hpart s1).2.1.mpr ((q16 i s1).mpr ⟨by dsimp [s1]; omega, by dsimp [s1]; omega⟩)
    have hna : ¬ (q6 i).Adj (e.symm p) s1 := fun h => by
      have h' := (hadj (e.symm p) s1).mp h
      rw [e.apply_symm_apply] at h'
      exact hpQ (e s1) hs1Q h'
    have hp0 := (q15 i (e.symm p)).mp ((hpart (e.symm p)).1.mp (by simpa using hp))
    rw [q14] at hna
    dsimp [s1] at hna; omega
  · rintro ⟨_, ⟨r, hr, hrP⟩⟩
    let s1 : Fin (3 * i - 1) := ⟨i - 1, by omega⟩
    have hs1P : e s1 ∈ P := (hpart s1).1.mpr ((q15 i s1).mpr (by dsimp [s1]; omega))
    have hna : ¬ (q6 i).Adj (e.symm r) s1 := fun h => by
      have h' := (hadj (e.symm r) s1).mp h
      rw [e.apply_symm_apply] at h'
      exact hrP (e s1) hs1P h'
    have hr2 := (q17 i (e.symm r)).mp ((hpart (e.symm r)).2.2.mp (by simpa using hr))
    have hrLt := (e.symm r).isLt
    rw [q14] at hna
    dsimp [s1] at hna; omega
  · rintro ⟨_, ⟨r, hr, hrQ⟩⟩
    let s1 : Fin (3 * i - 1) := ⟨i, by omega⟩
    have hs1Q : e s1 ∈ Q := (hpart s1).2.1.mpr ((q16 i s1).mpr ⟨by dsimp [s1]; omega, by dsimp [s1]; omega⟩)
    have hna : ¬ (q6 i).Adj (e.symm r) s1 := fun h => by
      have h' := (hadj (e.symm r) s1).mp h
      rw [e.apply_symm_apply] at h'
      exact hrQ (e s1) hs1Q h'
    have hr2 := (q17 i (e.symm r)).mp ((hpart (e.symm r)).2.2.mp (by simpa using hr))
    have hrLt := (e.symm r).isLt
    rw [q14] at hna
    dsimp [s1] at hna; omega

private lemma q100 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {P Q R : Finset W} {i : ℕ}
    (hiso : q65 H P Q R i) (hQne : Q.Nonempty) :
    (¬ ((∃ p ∈ P, ∀ q ∈ Q, ¬ H.Adj p q) ∧ (∃ q ∈ Q, ∀ p ∈ P, ¬ H.Adj q p))) ∧
    (¬ ((∃ p ∈ P, ∀ r ∈ R, ¬ H.Adj p r) ∧ (∃ r ∈ R, ∀ p ∈ P, ¬ H.Adj r p))) ∧
    (¬ ((∃ q ∈ Q, ∀ r ∈ R, ¬ H.Adj q r) ∧ (∃ r ∈ R, ∀ q ∈ Q, ¬ H.Adj r q))) := by
  rcases hiso with ⟨hi, e, hadj, hpart⟩
  have hi2 : 2 ≤ i := by
    obtain ⟨q, hq⟩ := hQne
    have h1 := (q16 i (e.symm q).1).mp ((hpart (e.symm q)).2.1.mp (by simpa using hq))
    have h2 := (e.symm q).2; omega
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, ⟨q, hq, hqP⟩⟩
    let s0 : q8 i := q50 i 0 (by omega) (by omega)
    have hs0P : e s0 ∈ P := (hpart s0).1.mpr ((q15 i s0.1).mpr (by dsimp [s0, q50]; omega))
    have hna : ¬ (q6 i).Adj (e.symm q).1 s0.1 := fun h => by
      have h' := (hadj (e.symm q) s0).mp h
      rw [e.apply_symm_apply] at h'
      exact hqP (e s0) hs0P h'
    have hq1 := (q16 i (e.symm q).1).mp ((hpart (e.symm q)).2.1.mp (by simpa using hq))
    rw [q14] at hna
    dsimp [s0, q50] at hna; omega
  · rintro ⟨_, ⟨r, hr, hrP⟩⟩
    let s1 : q8 i := q50 i (i - 1) (by omega) (by omega)
    have hs1P : e s1 ∈ P := (hpart s1).1.mpr ((q15 i s1.1).mpr (by dsimp [s1, q50]; omega))
    have hna : ¬ (q6 i).Adj (e.symm r).1 s1.1 := fun h => by
      have h' := (hadj (e.symm r) s1).mp h
      rw [e.apply_symm_apply] at h'
      exact hrP (e s1) hs1P h'
    have hr2 := (q17 i (e.symm r).1).mp ((hpart (e.symm r)).2.2.mp (by simpa using hr))
    have hrLt := (e.symm r).1.isLt
    rw [q14] at hna
    dsimp [s1, q50] at hna; omega
  · rintro ⟨_, ⟨r, hr, hrQ⟩⟩
    let s1 : q8 i := q50 i i (by omega) (by omega)
    have hs1Q : e s1 ∈ Q := (hpart s1).2.1.mpr ((q16 i s1.1).mpr ⟨by dsimp [s1, q50]; omega, by dsimp [s1, q50]; omega⟩)
    have hna : ¬ (q6 i).Adj (e.symm r).1 s1.1 := fun h => by
      have h' := (hadj (e.symm r) s1).mp h
      rw [e.apply_symm_apply] at h'
      exact hrQ (e s1) hs1Q h'
    have hr2 := (q17 i (e.symm r).1).mp ((hpart (e.symm r)).2.2.mp (by simpa using hr))
    have hrLt := (e.symm r).1.isLt
    rw [q14] at hna
    dsimp [s1, q50] at hna; omega

private lemma q101 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {P Q R : Finset W} {i : ℕ}
    (hiso : q66 H P Q R i) (hPne : P.Nonempty) :
    (¬ ((∃ p ∈ P, ∀ r ∈ R, ¬ H.Adj p r) ∧ (∃ r ∈ R, ∀ p ∈ P, ¬ H.Adj r p))) ∧
    (¬ ((∃ q ∈ Q, ∀ r ∈ R, ¬ H.Adj q r) ∧ (∃ r ∈ R, ∀ q ∈ Q, ¬ H.Adj r q))) := by
  have hi2 : 2 ≤ i := q95 H P Q R i hiso hPne
  rcases hiso with ⟨_, e, hadj, hpart⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨p, hp, hpR⟩, _⟩
    let s2 : q9 i := q51 i (2 * i) (by omega) (by omega) (by omega)
    have hs2R : e s2 ∈ R := (hpart s2).2.2.mpr ((q17 i s2.1).mpr (by dsimp [s2, q51]; omega))
    have hna : ¬ (q6 i).Adj (e.symm p).1 s2.1 := fun h => by
      have h' := (hadj (e.symm p) s2).mp h
      rw [e.apply_symm_apply] at h'
      exact hpR (e s2) hs2R h'
    have hp0 := (q15 i (e.symm p).1).mp ((hpart (e.symm p)).1.mp (by simpa using hp))
    have hp_nz := (e.symm p).2.1
    rw [q14] at hna
    dsimp [s2, q51] at hna; omega
  · rintro ⟨⟨q, hq, hqR⟩, _⟩
    let s2 : q9 i := q51 i (3 * i - 2) (by omega) (by omega) (by omega)
    have hs2R : e s2 ∈ R := (hpart s2).2.2.mpr ((q17 i s2.1).mpr (by dsimp [s2, q51]; omega))
    have hna : ¬ (q6 i).Adj (e.symm q).1 s2.1 := fun h => by
      have h' := (hadj (e.symm q) s2).mp h
      rw [e.apply_symm_apply] at h'
      exact hqR (e s2) hs2R h'
    have hq1 := (q16 i (e.symm q).1).mp ((hpart (e.symm q)).2.1.mp (by simpa using hq))
    have hq2 := (e.symm q).2.2
    rw [q14] at hna
    dsimp [s2, q51] at hna; omega

theorem q102 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B Vset Y : Finset V)
    (hM : MaxSimpleTripartite G B Vset Y)
    (htri : ∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj u w)
    (b : V) (hb : b ∈ B) (v : V) (hv : v ∈ Vset)
    (hY_ne : Y.Nonempty)
    (hb_dom : ∀ y ∈ Y, G.Adj b y) (hb_ind : ∀ v' ∈ Vset, ¬ G.Adj b v')
    (hv_dom : ∀ y ∈ Y, G.Adj v y) (hv_ind : ∀ b' ∈ B, ¬ G.Adj v b')
    (hB_no_iso : ∀ b' ∈ B, ∃ y ∈ Y, G.Adj b' y)
    (hV_no_iso : ∀ v' ∈ Vset, ∃ y ∈ Y, G.Adj v' y) :
    ((∀ y1 ∈ Y, ∀ y2 ∈ Y, ∀ t, G.Adj y1 t ↔ G.Adj y2 t) →
      (∀ b' ∈ B, ∀ t, G.Adj b' t ↔ G.Adj b t) ∧
      (∀ v' ∈ Vset, ∀ t, G.Adj v' t ↔ G.Adj v t)) ∧
    ((∃ y1 ∈ Y, ∃ y2 ∈ Y, ∃ t, ¬ (G.Adj y1 t ↔ G.Adj y2 t)) →
      (∃ b1 ∈ B, ∃ b2 ∈ B, ∃ t, ¬ (G.Adj b1 t ↔ G.Adj b2 t)) ∧
      (∃ y1 ∈ Y, ∃ y2 ∈ Y, ∃ b1 ∈ B, ∃ v2 ∈ Vset,
        (∀ b' ∈ B, G.Adj y1 b') ∧ (∀ v' ∈ Vset, G.Adj y2 v') ∧
        G.Adj y1 b1 ∧ G.Adj b1 v2 ∧ G.Adj v2 y2 ∧
        ¬ G.Adj y1 v2 ∧ ¬ G.Adj y2 b1 ∧ y1 ≠ y2)) := by
  have _ := hb_dom
  have _ := hv_dom
  have _ := hB_no_iso
  have _ := hV_no_iso
  obtain ⟨B0, V0, Y0, hB0s, hV0s, hY0s, hB0c, hV0c, hY0c, hB0tf, hV0tf, hY0tf, hrest⟩ :=
    q98 G B Vset Y hM htri
  let W := {u : V // u ∈ B0 ∪ V0 ∪ Y0}
  let B0' : Finset W := Finset.univ.filter (fun u => u.1 ∈ B0)
  let V0' : Finset W := Finset.univ.filter (fun u => u.1 ∈ V0)
  let Y0' : Finset W := Finset.univ.filter (fun u => u.1 ∈ Y0)
  obtain ⟨P, Q, R, hperm, i, hiso⟩ := hrest
  obtain ⟨b0, hb0, hb0tw⟩ := hB0c b hb
  obtain ⟨v0, hv0, hv0tw⟩ := hV0c v hv
  obtain ⟨y0_orig, hy0_orig⟩ := hY_ne
  obtain ⟨y0, hy0, _⟩ := hY0c y0_orig hy0_orig
  have hb0' : (⟨b0, Finset.mem_union_left _ (Finset.mem_union_left _ hb0)⟩ : W) ∈ B0' :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0⟩
  have hv0' : (⟨v0, Finset.mem_union_left _ (Finset.mem_union_right _ hv0)⟩ : W) ∈ V0' :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩
  have hy0' : (⟨y0, Finset.mem_union_right _ hy0⟩ : W) ∈ Y0' :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0⟩
  have hB0ne : B0'.Nonempty := ⟨_, hb0'⟩
  have hV0ne : V0'.Nonempty := ⟨_, hv0'⟩
  have hY0ne : Y0'.Nonempty := ⟨_, hy0'⟩
  have hmut : (∃ p ∈ B0', ∀ q ∈ V0', ¬ (G.comap Subtype.val).Adj p q) ∧
              (∃ q ∈ V0', ∀ p ∈ B0', ¬ (G.comap Subtype.val).Adj q p) := by
    refine ⟨⟨_, hb0', fun q hq => ?_⟩, ⟨_, hv0', fun p hp => ?_⟩⟩
    · change ¬ G.Adj b0 q.1
      rw [← hb0tw q.1]
      exact hb_ind q.1 (hV0s (Finset.mem_filter.mp hq).2)
    · change ¬ G.Adj v0 p.1
      rw [← hv0tw p.1]
      exact hv_ind p.1 (hB0s (Finset.mem_filter.mp hp).2)
  have hmut_symm : (∃ q ∈ V0', ∀ p ∈ B0', ¬ (G.comap Subtype.val).Adj q p) ∧
                   (∃ p ∈ B0', ∀ q ∈ V0', ¬ (G.comap Subtype.val).Adj p q) := ⟨hmut.2, hmut.1⟩
  have hDP : 2 ≤ i ∧ q66 (G.comap Subtype.val) B0' V0' Y0' i := by
    rcases hiso with hG | hGP | hGDP
    · exfalso
      have hRne : R.Nonempty := by
        rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
      have hno := q99 hG hRne
      rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hno.1 hmut
      · exact hno.2.1 hmut
      · exact hno.1 hmut_symm
      · exact hno.2.1 hmut_symm
      · exact hno.2.2 hmut
      · exact hno.2.2 hmut_symm
    · exfalso
      have hQne : Q.Nonempty := by
        rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
      have hno := q100 hGP hQne
      rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hno.1 hmut
      · exact hno.2.1 hmut
      · exact hno.1 hmut_symm
      · exact hno.2.1 hmut_symm
      · exact hno.2.2 hmut
      · exact hno.2.2 hmut_symm
    · have hPne : P.Nonempty := by
        rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
      have hi2 := q95 _ P Q R i hGDP hPne
      have hno := q101 hGDP hPne
      rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨hi2, hGDP⟩
      · exact (hno.1 hmut).elim
      · exact ⟨hi2, q69 hGDP⟩
      · exact (hno.1 hmut_symm).elim
      · exact (hno.2 hmut).elim
      · exact (hno.2 hmut_symm).elim
  rcases hDP with ⟨hi2, _, e, hadj, hpart⟩
  have hB0_part : ∀ s, (e s).1 ∈ B0 ↔ s.1.val < i := fun s => by
    have := (hpart s).1
    simp only [B0', Finset.mem_filter, Finset.mem_univ, true_and, q15] at this
    exact this
  have hV0_part : ∀ s, (e s).1 ∈ V0 ↔ i ≤ s.1.val ∧ s.1.val < 2 * i := fun s => by
    have := (hpart s).2.1
    simp only [V0', Finset.mem_filter, Finset.mem_univ, true_and, q16] at this
    exact this
  have hY0_part : ∀ s, (e s).1 ∈ Y0 ↔ 2 * i ≤ s.1.val := fun s => by
    have := (hpart s).2.2
    simp only [Y0', Finset.mem_filter, Finset.mem_univ, true_and, q17] at this
    exact this
  constructor
  · intro hYtw
    have hi_eq : i = 2 := by
      let s1 : q9 i := q51 i (2 * i) (by omega) (by omega) (by omega)
      let s2 : q9 i := q51 i (3 * i - 2) (by omega) (by omega) (by omega)
      have h1Y0 : (e s1).1 ∈ Y0 := (hY0_part s1).mpr (by dsimp [s1, q51]; omega)
      have h2Y0 : (e s2).1 ∈ Y0 := (hY0_part s2).mpr (by dsimp [s2, q51]; omega)
      have heq_val : (e s1).1 = (e s2).1 :=
        hY0tf _ h1Y0 _ h2Y0 (hYtw _ (hY0s h1Y0) _ (hY0s h2Y0))
      have heq : s1 = s2 := e.injective (Subtype.ext heq_val)
      have := congrArg (fun p : q9 i => p.1.val) heq
      dsimp [s1, s2, q51] at this; omega
    constructor
    · intro b' hb' t
      obtain ⟨r, hr, hrtw⟩ := hB0c b' hb'
      let r' : W := ⟨r, Finset.mem_union_left _ (Finset.mem_union_left _ hr)⟩
      let b0w : W := ⟨b0, Finset.mem_union_left _ (Finset.mem_union_left _ hb0)⟩
      have hr_lt := (hB0_part (e.symm r')).mp (by simpa using hr)
      have hb_lt := (hB0_part (e.symm b0w)).mp (by simpa using hb0)
      have hrb : e.symm r' = e.symm b0w := by
        apply Subtype.ext; apply Fin.ext
        have := (e.symm r').2.1; have := (e.symm b0w).2.1; omega
      have hreq : r = b0 := congrArg Subtype.val (e.symm.injective hrb)
      rw [hrtw t, hreq, ← hb0tw t]
    · intro v' hv' t
      obtain ⟨r, hr, hrtw⟩ := hV0c v' hv'
      let r' : W := ⟨r, Finset.mem_union_left _ (Finset.mem_union_right _ hr)⟩
      let v0w : W := ⟨v0, Finset.mem_union_left _ (Finset.mem_union_right _ hv0)⟩
      have hr_bd := (hV0_part (e.symm r')).mp (by simpa using hr)
      have hv_bd := (hV0_part (e.symm v0w)).mp (by simpa using hv0)
      have hrv : e.symm r' = e.symm v0w := by
        apply Subtype.ext; apply Fin.ext
        have := (e.symm r').2.2; have := (e.symm v0w).2.2; omega
      have hreq : r = v0 := congrArg Subtype.val (e.symm.injective hrv)
      rw [hrtw t, hreq, ← hv0tw t]
  · intro hYntw
    have hi3 : 3 ≤ i := by
      by_contra hlt
      have hi_eq : i = 2 := by omega
      rcases hYntw with ⟨y1, hy1, y2, hy2, t, hntw⟩
      obtain ⟨r1, hr1, hr1tw⟩ := hY0c y1 hy1
      obtain ⟨r2, hr2, hr2tw⟩ := hY0c y2 hy2
      let w1 : W := ⟨r1, Finset.mem_union_right _ hr1⟩
      let w2 : W := ⟨r2, Finset.mem_union_right _ hr2⟩
      have h1 := (hY0_part (e.symm w1)).mp (by simpa using hr1)
      have h2 := (hY0_part (e.symm w2)).mp (by simpa using hr2)
      have heq : e.symm w1 = e.symm w2 := by
        apply Subtype.ext; apply Fin.ext
        have := (e.symm w1).1.isLt; have := (e.symm w2).1.isLt; omega
      have hreq : r1 = r2 := congrArg Subtype.val (e.symm.injective heq)
      exact hntw (by rw [hr1tw t, hr2tw t, hreq])
    constructor
    · let sb1 : q9 i := q51 i 1 (by omega) (by omega) (by omega)
      let sb2 : q9 i := q51 i 2 (by omega) (by omega) (by omega)
      have h1B0 : (e sb1).1 ∈ B0 := (hB0_part sb1).mpr (by dsimp [sb1, q51]; omega)
      have h2B0 : (e sb2).1 ∈ B0 := (hB0_part sb2).mpr (by dsimp [sb2, q51]; omega)
      have hne : (e sb1).1 ≠ (e sb2).1 := fun heq => by
        have := congrArg (fun p : q9 i => p.1.val) (e.injective (Subtype.ext heq))
        dsimp [sb1, sb2, q51] at this; omega
      have hntw : ¬ (∀ t, G.Adj (e sb1).1 t ↔ G.Adj (e sb2).1 t) :=
        fun h => hne (hB0tf _ h1B0 _ h2B0 h)
      obtain ⟨t, ht⟩ := not_forall.mp hntw
      exact ⟨(e sb1).1, hB0s h1B0, (e sb2).1, hB0s h2B0, t, ht⟩
    · let sy1 : q9 i := q51 i (2 * i) (by omega) (by omega) (by omega)
      let sy2 : q9 i := q51 i (3 * i - 2) (by omega) (by omega) (by omega)
      let sb1 : q9 i := q51 i 1 (by omega) (by omega) (by omega)
      let sv2 : q9 i := q51 i (2 * i - 2) (by omega) (by omega) (by omega)
      have hy1Y0 : (e sy1).1 ∈ Y0 := (hY0_part sy1).mpr (by dsimp [sy1, q51]; omega)
      have hy2Y0 : (e sy2).1 ∈ Y0 := (hY0_part sy2).mpr (by dsimp [sy2, q51]; omega)
      have hb1B0 : (e sb1).1 ∈ B0 := (hB0_part sb1).mpr (by dsimp [sb1, q51]; omega)
      have hv2V0 : (e sv2).1 ∈ V0 := (hV0_part sv2).mpr ⟨by dsimp [sv2, q51]; omega, by dsimp [sv2, q51]; omega⟩
      refine ⟨(e sy1).1, hY0s hy1Y0, (e sy2).1, hY0s hy2Y0,
              (e sb1).1, hB0s hb1B0, (e sv2).1, hV0s hv2V0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro b' hb'
        obtain ⟨r, hr, hrtw⟩ := hB0c b' hb'
        let rw_ : W := ⟨r, Finset.mem_union_left _ (Finset.mem_union_left _ hr)⟩
        rw [G.adj_comm, hrtw _, G.adj_comm]
        have hlt := (hB0_part (e.symm rw_)).mp (by simpa using hr)
        have hnz := (e.symm rw_).2.1
        have ha : (q6 i).Adj sy1.1 (e.symm rw_).1 := by
          rw [q14]; dsimp [sy1, q51]; omega
        have := (hadj sy1 (e.symm rw_)).mp ha
        simpa [rw_] using this
      · intro v' hv'
        obtain ⟨r, hr, hrtw⟩ := hV0c v' hv'
        let rw_ : W := ⟨r, Finset.mem_union_left _ (Finset.mem_union_right _ hr)⟩
        rw [G.adj_comm, hrtw _, G.adj_comm]
        have hbd := (hV0_part (e.symm rw_)).mp (by simpa using hr)
        have hn2 := (e.symm rw_).2.2
        have ha : (q6 i).Adj sy2.1 (e.symm rw_).1 := by
          rw [q14]; dsimp [sy2, q51]; omega
        have := (hadj sy2 (e.symm rw_)).mp ha
        simpa [rw_] using this
      · exact (hadj sy1 sb1).mp (by change (q6 i).Adj sy1.1 sb1.1; rw [q14]; dsimp [sy1, sb1, q51]; omega)
      · exact (hadj sb1 sv2).mp (by change (q6 i).Adj sb1.1 sv2.1; rw [q14]; dsimp [sb1, sv2, q51]; omega)
      · exact (hadj sv2 sy2).mp (by change (q6 i).Adj sv2.1 sy2.1; rw [q14]; dsimp [sv2, sy2, q51]; omega)
      · intro h
        have ha : (q6 i).Adj sy1.1 sv2.1 := (hadj sy1 sv2).mpr h
        rw [q14] at ha; dsimp [sy1, sv2, q51] at ha; omega
      · intro h
        have ha : (q6 i).Adj sy2.1 sb1.1 := (hadj sy2 sb1).mpr h
        rw [q14] at ha; dsimp [sy2, sb1, q51] at ha; omega
      · intro heq
        have := congrArg (fun p : q9 i => p.1.val) (e.injective (Subtype.ext heq))
        dsimp [sy1, sy2, q51] at this; omega

/-! ### Helper 2b (`q103`) -/

theorem q103 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y Z : Finset V)
    (hM : MaxSimpleTripartite G X Y Z)
    (htri : ∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj u w)
    (hX_ne : X.Nonempty) (hY_ne : Y.Nonempty) (hZ_ne : Z.Nonempty)
    (hZ_twins : ∀ z1 ∈ Z, ∀ z2 ∈ Z, ∀ t, G.Adj z1 t ↔ G.Adj z2 t)
    (hX_not_twins : ∃ x1 ∈ X, ∃ x2 ∈ X, ∃ t, ¬ (G.Adj x1 t ↔ G.Adj x2 t))
    (hX_tf : ∀ x1 ∈ X, ∀ x2 ∈ X, (∀ t, G.Adj x1 t ↔ G.Adj x2 t) → x1 = x2) :
    (∃ x1 ∈ X, ∃ x2 ∈ X, x1 ≠ x2 ∧ X = {x1, x2} ∧
      (∀ z ∈ Z, G.Adj x1 z) ∧ (∀ z ∈ Z, ¬ G.Adj x2 z) ∧
      (∀ y ∈ Y, G.Adj x2 y) ∧
      ( ((∀ y ∈ Y, ¬ G.Adj x1 y) ∧ (∀ y ∈ Y, ∀ z ∈ Z, G.Adj y z) ∧
         (∀ y1 ∈ Y, ∀ y2 ∈ Y, ∀ t, G.Adj y1 t ↔ G.Adj y2 t)) ∨
        ((∃ y1 ∈ Y, ∃ y2 ∈ Y, ∃ t, ¬ (G.Adj y1 t ↔ G.Adj y2 t)) ∧
         ((∀ y1 ∈ Y, ∀ y2 ∈ Y, (∀ t, G.Adj y1 t ↔ G.Adj y2 t) → y1 = y2) →
         ∃ y1 ∈ Y, ∃ y2 ∈ Y, y1 ≠ y2 ∧ Y = {y1, y2} ∧
           (∀ z ∈ Z, G.Adj y1 z) ∧ (∀ z ∈ Z, ¬ G.Adj y2 z) ∧
           G.Adj y1 x2 ∧ G.Adj x1 y2 ∧ ¬ G.Adj x1 y1)))) := by
  obtain ⟨X0, Y0, Z0, hX0s, hY0s, hZ0s, hX0c, hY0c, hZ0c, hX0tf, hY0tf, hZ0tf, hrest⟩ :=
    q98 G X Y Z hM htri
  let W := {u : V // u ∈ X0 ∪ Y0 ∪ Z0}
  let X0' : Finset W := Finset.univ.filter (fun u => u.1 ∈ X0)
  let Y0' : Finset W := Finset.univ.filter (fun u => u.1 ∈ Y0)
  let Z0' : Finset W := Finset.univ.filter (fun u => u.1 ∈ Z0)
  obtain ⟨P, Q, R, hperm, i, hiso⟩ := hrest
  have hX0_eq : X0 = X := by
    apply Finset.Subset.antisymm hX0s
    intro x hx
    obtain ⟨r, hr, htw⟩ := hX0c x hx
    have : x = r := hX_tf x hx r (hX0s hr) htw
    exact this ▸ hr
  have hX0ne : X0'.Nonempty := by
    obtain ⟨x, hx⟩ := hX_ne
    obtain ⟨r, hr, _⟩ := hX0c x hx
    exact ⟨⟨r, Finset.mem_union_left _ (Finset.mem_union_left _ hr)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  have hY0ne : Y0'.Nonempty := by
    obtain ⟨y, hy⟩ := hY_ne
    obtain ⟨r, hr, _⟩ := hY0c y hy
    exact ⟨⟨r, Finset.mem_union_left _ (Finset.mem_union_right _ hr)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  have hZ0ne : Z0'.Nonempty := by
    obtain ⟨z, hz⟩ := hZ_ne
    obtain ⟨r, hr, _⟩ := hZ0c z hz
    exact ⟨⟨r, Finset.mem_union_right _ hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  have hZ0_sub : ∀ u ∈ Z0', ∀ v ∈ Z0', u = v := by
    intro u hu v hv
    apply Subtype.ext
    have hu0 := (Finset.mem_filter.mp hu).2
    have hv0 := (Finset.mem_filter.mp hv).2
    exact hZ0tf u.1 hu0 v.1 hv0 (hZ_twins u.1 (hZ0s hu0) v.1 (hZ0s hv0))
  have hX0_two : ∃ u ∈ X0', ∃ v ∈ X0', u ≠ v := by
    rcases hX_not_twins with ⟨x1, hx1, x2, hx2, t, hntw⟩
    obtain ⟨r1, hr1, hr1tw⟩ := hX0c x1 hx1
    obtain ⟨r2, hr2, hr2tw⟩ := hX0c x2 hx2
    refine ⟨⟨r1, Finset.mem_union_left _ (Finset.mem_union_left _ hr1)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1⟩,
            ⟨r2, Finset.mem_union_left _ (Finset.mem_union_left _ hr2)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩, ?_⟩
    intro heq
    have hreq : r1 = r2 := congrArg Subtype.val heq
    exact hntw (by rw [hr1tw t, hr2tw t, hreq])
  have hPne : P.Nonempty := by
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
  have hQne : Q.Nonempty := by
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
  have hRne : R.Nonempty := by
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
  rcases hiso with hG | hGP | hGDP
  · -- Case Gamma_i: must have i = 2 and R = Z0'
    have hG2 : q64 (G.comap Subtype.val) X0' Y0' Z0' 2 := by
      rcases hG with ⟨hi, e, hadj, hpart⟩
      have hi2 : 2 ≤ i := by
        obtain ⟨r, hr⟩ := hRne
        have h2 := (q17 i (e.symm r)).mp ((hpart (e.symm r)).2.2.mp (by simpa using hr))
        have := (e.symm r).isLt; omega
      have hP_two : ∃ u ∈ P, ∃ v ∈ P, u ≠ v := by
        let s0 : Fin (3 * i - 1) := ⟨0, by omega⟩
        let s1 : Fin (3 * i - 1) := ⟨1, by omega⟩
        exact ⟨e s0, (hpart s0).1.mpr ((q15 i s0).mpr (by dsimp [s0]; omega)),
               e s1, (hpart s1).1.mpr ((q15 i s1).mpr (by dsimp [s1]; omega)),
               fun heq => by have := congrArg Fin.val (e.injective heq); dsimp [s0, s1] at this; omega⟩
      have hQ_two : ∃ u ∈ Q, ∃ v ∈ Q, u ≠ v := by
        let s0 : Fin (3 * i - 1) := ⟨i, by omega⟩
        let s1 : Fin (3 * i - 1) := ⟨i + 1, by omega⟩
        exact ⟨e s0, (hpart s0).2.1.mpr ((q16 i s0).mpr ⟨by dsimp [s0]; omega, by dsimp [s0]; omega⟩),
               e s1, (hpart s1).2.1.mpr ((q16 i s1).mpr ⟨by dsimp [s1]; omega, by dsimp [s1]; omega⟩),
               fun heq => by have := congrArg Fin.val (e.injective heq); dsimp [s0, s1] at this; omega⟩
      have hRZ : R = Z0' ∧ ((P = X0' ∧ Q = Y0') ∨ (P = Y0' ∧ Q = X0')) := by
        rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
        · obtain ⟨u, hu, v, hv, hne⟩ := hQ_two; exact (hne (hZ0_sub u hu v hv)).elim
        · exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
        · obtain ⟨u, hu, v, hv, hne⟩ := hQ_two; exact (hne (hZ0_sub u hu v hv)).elim
        · obtain ⟨u, hu, v, hv, hne⟩ := hP_two; exact (hne (hZ0_sub u hu v hv)).elim
        · obtain ⟨u, hu, v, hv, hne⟩ := hP_two; exact (hne (hZ0_sub u hu v hv)).elim
      have hi_eq : i = 2 := by
        by_contra hne2
        have hi3 : 3 ≤ i := by omega
        let s0 : Fin (3 * i - 1) := ⟨2 * i, by omega⟩
        let s1 : Fin (3 * i - 1) := ⟨2 * i + 1, by omega⟩
        have h0R : e s0 ∈ R := (hpart s0).2.2.mpr ((q17 i s0).mpr (by dsimp [s0]; omega))
        have h1R : e s1 ∈ R := (hpart s1).2.2.mpr ((q17 i s1).mpr (by dsimp [s1]; omega))
        have heq := hZ0_sub (e s0) (hRZ.1 ▸ h0R) (e s1) (hRZ.1 ▸ h1R)
        have := congrArg Fin.val (e.injective heq)
        dsimp [s0, s1] at this; omega
      subst hi_eq
      rcases hRZ with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨hi, e, hadj, hpart⟩
      · exact q68 ⟨hi, e, hadj, hpart⟩
    rcases hG2 with ⟨_, e, hadj, hpart⟩
    let s0 : Fin 5 := ⟨0, by omega⟩
    let s1 : Fin 5 := ⟨1, by omega⟩
    let s2 : Fin 5 := ⟨2, by omega⟩
    let s3 : Fin 5 := ⟨3, by omega⟩
    let s4 : Fin 5 := ⟨4, by omega⟩
    have hX_part : ∀ s : Fin 5, (e s).1 ∈ X ↔ s.val < 2 := fun s => by
      have := (hpart s).1
      simp only [X0', Finset.mem_filter, Finset.mem_univ, true_and, hX0_eq, q15] at this
      exact this
    have hY0_part : ∀ s : Fin 5, (e s).1 ∈ Y0 ↔ 2 ≤ s.val ∧ s.val < 4 := fun s => by
      have := (hpart s).2.1
      simp only [Y0', Finset.mem_filter, Finset.mem_univ, true_and, q16] at this
      exact this
    have hZ0_part : ∀ s : Fin 5, (e s).1 ∈ Z0 ↔ 4 ≤ s.val := fun s => by
      have := (hpart s).2.2
      simp only [Z0', Finset.mem_filter, Finset.mem_univ, true_and, q17] at this
      exact this
    have hx1X : (e s1).1 ∈ X := (hX_part s1).mpr (by decide)
    have hx2X : (e s0).1 ∈ X := (hX_part s0).mpr (by decide)
    have hy1Y0 : (e s2).1 ∈ Y0 := (hY0_part s2).mpr (by decide)
    have hy2Y0 : (e s3).1 ∈ Y0 := (hY0_part s3).mpr (by decide)
    have hz4Z0 : (e s4).1 ∈ Z0 := (hZ0_part s4).mpr (by decide)
    have hZ_eq : ∀ z ∈ Z, ∀ t, G.Adj z t ↔ G.Adj (e s4).1 t := by
      intro z hz t
      obtain ⟨r, hr, hrtw⟩ := hZ0c z hz
      have : r = (e s4).1 := hZ0tf r hr _ hz4Z0 (hZ_twins r (hZ0s hr) _ (hZ0s hz4Z0))
      rw [hrtw t, this]
    refine ⟨(e s1).1, hx1X, (e s0).1, hx2X, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩
    · intro heq
      have := congrArg Fin.val (e.injective (Subtype.ext heq))
      dsimp [s1, s0] at this; omega
    · ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have hx0 : x ∈ X0 := hX0_eq.symm ▸ hx
        let xw : W := ⟨x, Finset.mem_union_left _ (Finset.mem_union_left _ hx0)⟩
        have hlt := (hX_part (e.symm xw)).mp (by simpa using hx)
        have hcases : e.symm xw = s1 ∨ e.symm xw = s0 := by
          have := (e.symm xw).isLt
          by_cases h0 : (e.symm xw).val = 0
          · right; exact Fin.ext h0
          · left; exact Fin.ext (by dsimp [s1]; omega)
        rcases hcases with h | h
        · left; exact (congrArg Subtype.val (by simpa [h] using e.apply_symm_apply xw)).symm
        · right; exact (congrArg Subtype.val (by simpa [h] using e.apply_symm_apply xw)).symm
      · rintro (rfl | rfl)
        · exact hx1X
        · exact hx2X
    · intro z hz
      rw [G.adj_comm, hZ_eq z hz, G.adj_comm]
      exact (hadj s1 s4).mp (by rw [q14]; decide)
    · intro z hz h
      rw [G.adj_comm, hZ_eq z hz, G.adj_comm] at h
      have ha := (hadj s0 s4).mpr h
      rw [q14] at ha; revert ha; decide
    · intro y hy
      obtain ⟨r, hr, hrtw⟩ := hY0c y hy
      rw [G.adj_comm, hrtw, G.adj_comm]
      let rw_ : W := ⟨r, Finset.mem_union_left _ (Finset.mem_union_right _ hr)⟩
      have hbd := (hY0_part (e.symm rw_)).mp (by simpa using hr)
      have ha : (q6 2).Adj s0 (e.symm rw_) := by
        rw [q14]; dsimp [s0]; omega
      have := (hadj s0 (e.symm rw_)).mp ha
      simpa [rw_] using this
    · have hne : (e s2).1 ≠ (e s3).1 := fun heq => by
        have := congrArg Fin.val (e.injective (Subtype.ext heq))
        dsimp [s2, s3] at this; omega
      have hntw : ¬ (∀ t, G.Adj (e s2).1 t ↔ G.Adj (e s3).1 t) :=
        fun h => hne (hY0tf _ hy1Y0 _ hy2Y0 h)
      obtain ⟨t, ht⟩ := not_forall.mp hntw
      exact ⟨(e s2).1, hY0s hy1Y0, (e s3).1, hY0s hy2Y0, t, ht⟩
    · intro hY_tf
      have hY0_eq : Y0 = Y := by
        apply Finset.Subset.antisymm hY0s
        intro y hy
        obtain ⟨r, hr, htw⟩ := hY0c y hy
        exact (hY_tf y hy r (hY0s hr) htw) ▸ hr
      refine ⟨(e s2).1, hY0s hy1Y0, (e s3).1, hY0s hy2Y0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro heq
        have := congrArg Fin.val (e.injective (Subtype.ext heq))
        dsimp [s2, s3] at this; omega
      · ext y
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hy
          have hy0 : y ∈ Y0 := hY0_eq.symm ▸ hy
          let yw : W := ⟨y, Finset.mem_union_left _ (Finset.mem_union_right _ hy0)⟩
          have hbd := (hY0_part (e.symm yw)).mp (by simpa using hy0)
          have hcases : e.symm yw = s2 ∨ e.symm yw = s3 := by
            by_cases h2 : (e.symm yw).val = 2
            · left; exact Fin.ext h2
            · right; exact Fin.ext (by dsimp [s3]; omega)
          rcases hcases with h | h
          · left; exact (congrArg Subtype.val (by simpa [h] using e.apply_symm_apply yw)).symm
          · right; exact (congrArg Subtype.val (by simpa [h] using e.apply_symm_apply yw)).symm
        · rintro (rfl | rfl)
          · exact hY0s hy1Y0
          · exact hY0s hy2Y0
      · intro z hz
        rw [G.adj_comm, hZ_eq z hz, G.adj_comm]
        exact (hadj s2 s4).mp (by rw [q14]; decide)
      · intro z hz h
        rw [G.adj_comm, hZ_eq z hz, G.adj_comm] at h
        have ha := (hadj s3 s4).mpr h
        rw [q14] at ha; revert ha; decide
      · exact (hadj s2 s0).mp (by rw [q14]; decide)
      · exact (hadj s1 s3).mp (by rw [q14]; decide)
      · intro h
        have ha := (hadj s1 s2).mpr h
        rw [q14] at ha; revert ha; decide
  · -- Case Gamma'_i: must have i = 2 and P = X0'
    have hGP2 : q65 (G.comap Subtype.val) X0' Y0' Z0' 2 := by
      rcases hGP with ⟨hi, e, hadj, hpart⟩
      have hi2 : 2 ≤ i := by
        obtain ⟨q, hq⟩ := hQne
        have h1 := (q16 i (e.symm q).1).mp ((hpart (e.symm q)).2.1.mp (by simpa using hq))
        have h2 := (e.symm q).2; omega
      have hi_eq : i = 2 := by
        by_contra hne2
        have hi3 : 3 ≤ i := by omega
        have hP_two : ∃ u ∈ P, ∃ v ∈ P, u ≠ v := by
          let s0 : q8 i := q50 i 0 (by omega) (by omega)
          let s1 : q8 i := q50 i 1 (by omega) (by omega)
          exact ⟨e s0, (hpart s0).1.mpr ((q15 i s0.1).mpr (by dsimp [s0, q50]; omega)),
                 e s1, (hpart s1).1.mpr ((q15 i s1.1).mpr (by dsimp [s1, q50]; omega)),
                 fun heq => by have := congrArg (fun p : q8 i => p.1.val) (e.injective heq); dsimp [s0, s1, q50] at this; omega⟩
        have hQ_two : ∃ u ∈ Q, ∃ v ∈ Q, u ≠ v := by
          let s0 : q8 i := q50 i i (by omega) (by omega)
          let s1 : q8 i := q50 i (i + 1) (by omega) (by omega)
          exact ⟨e s0, (hpart s0).2.1.mpr ((q16 i s0.1).mpr ⟨by dsimp [s0, q50]; omega, by dsimp [s0, q50]; omega⟩),
                 e s1, (hpart s1).2.1.mpr ((q16 i s1.1).mpr ⟨by dsimp [s1, q50]; omega, by dsimp [s1, q50]; omega⟩),
                 fun heq => by have := congrArg (fun p : q8 i => p.1.val) (e.injective heq); dsimp [s0, s1, q50] at this; omega⟩
        have hR_two : ∃ u ∈ R, ∃ v ∈ R, u ≠ v := by
          let s0 : q8 i := q50 i (2 * i) (by omega) (by omega)
          let s1 : q8 i := q50 i (2 * i + 1) (by omega) (by omega)
          exact ⟨e s0, (hpart s0).2.2.mpr ((q17 i s0.1).mpr (by dsimp [s0, q50]; omega)),
                 e s1, (hpart s1).2.2.mpr ((q17 i s1.1).mpr (by dsimp [s1, q50]; omega)),
                 fun heq => by have := congrArg (fun p : q8 i => p.1.val) (e.injective heq); dsimp [s0, s1, q50] at this; omega⟩
        rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · obtain ⟨u, hu, v, hv, hne⟩ := hR_two; exact hne (hZ0_sub u hu v hv)
        · obtain ⟨u, hu, v, hv, hne⟩ := hQ_two; exact hne (hZ0_sub u hu v hv)
        · obtain ⟨u, hu, v, hv, hne⟩ := hR_two; exact hne (hZ0_sub u hu v hv)
        · obtain ⟨u, hu, v, hv, hne⟩ := hQ_two; exact hne (hZ0_sub u hu v hv)
        · obtain ⟨u, hu, v, hv, hne⟩ := hP_two; exact hne (hZ0_sub u hu v hv)
        · obtain ⟨u, hu, v, hv, hne⟩ := hP_two; exact hne (hZ0_sub u hu v hv)
      subst hi_eq
      have hQ_sub : ∀ u ∈ Q, ∀ v ∈ Q, u = v := fun u hu v hv => by
        have h1 := (q16 2 (e.symm u).1).mp ((hpart (e.symm u)).2.1.mp (by simpa using hu))
        have h2 := (q16 2 (e.symm v).1).mp ((hpart (e.symm v)).2.1.mp (by simpa using hv))
        have hu2 := (e.symm u).2; have hv2 := (e.symm v).2
        have heq : e.symm u = e.symm v := Subtype.ext (Fin.ext (by omega))
        exact e.symm.injective heq
      have hR_sub : ∀ u ∈ R, ∀ v ∈ R, u = v := fun u hu v hv => by
        have h1 := (q17 2 (e.symm u).1).mp ((hpart (e.symm u)).2.2.mp (by simpa using hu))
        have h2 := (q17 2 (e.symm v).1).mp ((hpart (e.symm v)).2.2.mp (by simpa using hv))
        have huL := (e.symm u).1.isLt; have hvL := (e.symm v).1.isLt
        have heq : e.symm u = e.symm v := Subtype.ext (Fin.ext (by omega))
        exact e.symm.injective heq
      rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨hi, e, hadj, hpart⟩
      · exact q70 ⟨hi, e, hadj, hpart⟩
      · obtain ⟨u, hu, v, hv, hne⟩ := hX0_two; exact (hne (hQ_sub u hu v hv)).elim
      · obtain ⟨u, hu, v, hv, hne⟩ := hX0_two; exact (hne (hR_sub u hu v hv)).elim
      · obtain ⟨u, hu, v, hv, hne⟩ := hX0_two; exact (hne (hQ_sub u hu v hv)).elim
      · obtain ⟨u, hu, v, hv, hne⟩ := hX0_two; exact (hne (hR_sub u hu v hv)).elim
    rcases hGP2 with ⟨_, e, hadj, hpart⟩
    let s0 : q8 2 := q50 2 0 (by omega) (by omega)
    let s1 : q8 2 := q50 2 1 (by omega) (by omega)
    let s2 : q8 2 := q50 2 2 (by omega) (by omega)
    let s4 : q8 2 := q50 2 4 (by omega) (by omega)
    have hX_part : ∀ s : q8 2, (e s).1 ∈ X ↔ s.1.val < 2 := fun s => by
      have := (hpart s).1
      simp only [X0', Finset.mem_filter, Finset.mem_univ, true_and, hX0_eq, q15] at this
      exact this
    have hY0_part : ∀ s : q8 2, (e s).1 ∈ Y0 ↔ 2 ≤ s.1.val ∧ s.1.val < 4 := fun s => by
      have := (hpart s).2.1
      simp only [Y0', Finset.mem_filter, Finset.mem_univ, true_and, q16] at this
      exact this
    have hZ0_part : ∀ s : q8 2, (e s).1 ∈ Z0 ↔ 4 ≤ s.1.val := fun s => by
      have := (hpart s).2.2
      simp only [Z0', Finset.mem_filter, Finset.mem_univ, true_and, q17] at this
      exact this
    have hx1X : (e s1).1 ∈ X := (hX_part s1).mpr (by dsimp [s1, q50]; omega)
    have hx2X : (e s0).1 ∈ X := (hX_part s0).mpr (by dsimp [s0, q50]; omega)
    have hy2Y0 : (e s2).1 ∈ Y0 := (hY0_part s2).mpr (by dsimp [s2, q50]; omega)
    have hz4Z0 : (e s4).1 ∈ Z0 := (hZ0_part s4).mpr (by dsimp [s4, q50]; omega)
    have hY_eq : ∀ y ∈ Y, ∀ t, G.Adj y t ↔ G.Adj (e s2).1 t := by
      intro y hy t
      obtain ⟨r, hr, hrtw⟩ := hY0c y hy
      let rw_ : W := ⟨r, Finset.mem_union_left _ (Finset.mem_union_right _ hr)⟩
      have hbd := (hY0_part (e.symm rw_)).mp (by simpa using hr)
      have hn3 := (e.symm rw_).2
      have heq : e.symm rw_ = s2 := Subtype.ext (Fin.ext (by dsimp [s2, q50]; omega))
      have hreq : r = (e s2).1 := (congrArg Subtype.val (by simpa [heq] using e.apply_symm_apply rw_)).symm
      rw [hrtw t, hreq]
    have hZ_eq : ∀ z ∈ Z, ∀ t, G.Adj z t ↔ G.Adj (e s4).1 t := by
      intro z hz t
      obtain ⟨r, hr, hrtw⟩ := hZ0c z hz
      have : r = (e s4).1 := hZ0tf r hr _ hz4Z0 (hZ_twins r (hZ0s hr) _ (hZ0s hz4Z0))
      rw [hrtw t, this]
    refine ⟨(e s1).1, hx1X, (e s0).1, hx2X, ?_, ?_, ?_, ?_, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩
    · intro heq
      have := congrArg (fun p : q8 2 => p.1.val) (e.injective (Subtype.ext heq))
      dsimp [s1, s0, q50] at this; omega
    · ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have hx0 : x ∈ X0 := hX0_eq.symm ▸ hx
        let xw : W := ⟨x, Finset.mem_union_left _ (Finset.mem_union_left _ hx0)⟩
        have hlt := (hX_part (e.symm xw)).mp (by simpa using hx)
        have hcases : e.symm xw = s1 ∨ e.symm xw = s0 := by
          by_cases h0 : (e.symm xw).1.val = 0
          · right; exact Subtype.ext (Fin.ext (by dsimp [s0, q50]; omega))
          · left; exact Subtype.ext (Fin.ext (by dsimp [s1, q50]; omega))
        rcases hcases with h | h
        · left; exact (congrArg Subtype.val (by simpa [h] using e.apply_symm_apply xw)).symm
        · right; exact (congrArg Subtype.val (by simpa [h] using e.apply_symm_apply xw)).symm
      · rintro (rfl | rfl)
        · exact hx1X
        · exact hx2X
    · intro z hz
      rw [G.adj_comm, hZ_eq z hz, G.adj_comm]
      exact (hadj s1 s4).mp (by change (q6 2).Adj s1.1 s4.1; rw [q14]; dsimp [s1, s4, q50]; omega)
    · intro z hz h
      rw [G.adj_comm, hZ_eq z hz, G.adj_comm] at h
      have ha : (q6 2).Adj s0.1 s4.1 := (hadj s0 s4).mpr h
      rw [q14] at ha; dsimp [s0, s4, q50] at ha; omega
    · intro y hy
      rw [G.adj_comm, hY_eq y hy, G.adj_comm]
      exact (hadj s0 s2).mp (by change (q6 2).Adj s0.1 s2.1; rw [q14]; dsimp [s0, s2, q50]; omega)
    · intro y hy h
      rw [G.adj_comm, hY_eq y hy, G.adj_comm] at h
      have ha : (q6 2).Adj s1.1 s2.1 := (hadj s1 s2).mpr h
      rw [q14] at ha; dsimp [s1, s2, q50] at ha; omega
    · intro y hy z hz
      rw [hY_eq y hy, G.adj_comm, hZ_eq z hz, G.adj_comm]
      exact (hadj s2 s4).mp (by change (q6 2).Adj s2.1 s4.1; rw [q14]; dsimp [s2, s4, q50]; omega)
    · intro y1 hy1 y2 hy2 t
      rw [hY_eq y1 hy1, hY_eq y2 hy2]
  · -- Case Gamma''_i: impossible since all 3 parts have equal size (all 1 or all ≥ 2)
    exfalso
    have hi2 : 2 ≤ i := q95 _ P Q R i hGDP hPne
    rcases hGDP with ⟨_, e, _, hpart⟩
    by_cases hi3 : 3 ≤ i
    · have hP_two : ∃ u ∈ P, ∃ v ∈ P, u ≠ v := by
        let s0 : q9 i := q51 i 1 (by omega) (by omega) (by omega)
        let s1 : q9 i := q51 i 2 (by omega) (by omega) (by omega)
        exact ⟨e s0, (hpart s0).1.mpr ((q15 i s0.1).mpr (by dsimp [s0, q51]; omega)),
               e s1, (hpart s1).1.mpr ((q15 i s1.1).mpr (by dsimp [s1, q51]; omega)),
               fun heq => by have := congrArg (fun p : q9 i => p.1.val) (e.injective heq); dsimp [s0, s1, q51] at this; omega⟩
      have hQ_two : ∃ u ∈ Q, ∃ v ∈ Q, u ≠ v := by
        let s0 : q9 i := q51 i i (by omega) (by omega) (by omega)
        let s1 : q9 i := q51 i (i + 1) (by omega) (by omega) (by omega)
        exact ⟨e s0, (hpart s0).2.1.mpr ((q16 i s0.1).mpr ⟨by dsimp [s0, q51]; omega, by dsimp [s0, q51]; omega⟩),
               e s1, (hpart s1).2.1.mpr ((q16 i s1.1).mpr ⟨by dsimp [s1, q51]; omega, by dsimp [s1, q51]; omega⟩),
               fun heq => by have := congrArg (fun p : q9 i => p.1.val) (e.injective heq); dsimp [s0, s1, q51] at this; omega⟩
      have hR_two : ∃ u ∈ R, ∃ v ∈ R, u ≠ v := by
        let s0 : q9 i := q51 i (2 * i) (by omega) (by omega) (by omega)
        let s1 : q9 i := q51 i (2 * i + 1) (by omega) (by omega) (by omega)
        exact ⟨e s0, (hpart s0).2.2.mpr ((q17 i s0.1).mpr (by dsimp [s0, q51]; omega)),
               e s1, (hpart s1).2.2.mpr ((q17 i s1.1).mpr (by dsimp [s1, q51]; omega)),
               fun heq => by have := congrArg (fun p : q9 i => p.1.val) (e.injective heq); dsimp [s0, s1, q51] at this; omega⟩
      rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · obtain ⟨u, hu, v, hv, hne⟩ := hR_two; exact hne (hZ0_sub u hu v hv)
      · obtain ⟨u, hu, v, hv, hne⟩ := hQ_two; exact hne (hZ0_sub u hu v hv)
      · obtain ⟨u, hu, v, hv, hne⟩ := hR_two; exact hne (hZ0_sub u hu v hv)
      · obtain ⟨u, hu, v, hv, hne⟩ := hQ_two; exact hne (hZ0_sub u hu v hv)
      · obtain ⟨u, hu, v, hv, hne⟩ := hP_two; exact hne (hZ0_sub u hu v hv)
      · obtain ⟨u, hu, v, hv, hne⟩ := hP_two; exact hne (hZ0_sub u hu v hv)
    · have hi_eq : i = 2 := by omega
      subst hi_eq
      have hP_sub : ∀ u ∈ P, ∀ v ∈ P, u = v := fun u hu v hv => by
        have h1 := (q15 2 (e.symm u).1).mp ((hpart (e.symm u)).1.mp (by simpa using hu))
        have h2 := (q15 2 (e.symm v).1).mp ((hpart (e.symm v)).1.mp (by simpa using hv))
        have hu0 := (e.symm u).2.1; have hv0 := (e.symm v).2.1
        exact e.symm.injective (Subtype.ext (Fin.ext (by omega)))
      have hQ_sub : ∀ u ∈ Q, ∀ v ∈ Q, u = v := fun u hu v hv => by
        have h1 := (q16 2 (e.symm u).1).mp ((hpart (e.symm u)).2.1.mp (by simpa using hu))
        have h2 := (q16 2 (e.symm v).1).mp ((hpart (e.symm v)).2.1.mp (by simpa using hv))
        have hu2 := (e.symm u).2.2; have hv2 := (e.symm v).2.2
        exact e.symm.injective (Subtype.ext (Fin.ext (by omega)))
      have hR_sub : ∀ u ∈ R, ∀ v ∈ R, u = v := fun u hu v hv => by
        have h1 := (q17 2 (e.symm u).1).mp ((hpart (e.symm u)).2.2.mp (by simpa using hu))
        have h2 := (q17 2 (e.symm v).1).mp ((hpart (e.symm v)).2.2.mp (by simpa using hv))
        have huL := (e.symm u).1.isLt; have hvL := (e.symm v).1.isLt
        exact e.symm.injective (Subtype.ext (Fin.ext (by omega)))
      obtain ⟨u, hu, v, hv, hne⟩ := hX0_two
      rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hne (hP_sub u hu v hv)
      · exact hne (hP_sub u hu v hv)
      · exact hne (hQ_sub u hu v hv)
      · exact hne (hR_sub u hu v hv)
      · exact hne (hQ_sub u hu v hv)
      · exact hne (hR_sub u hu v hv)

end Oe182084_Mod2


namespace Oe182084_Mod3

open Oe182084_Defs SimpleGraph

/-! ### Part 1: Quotient reduction from Admissible to RegGood -/

private lemma q104 {V : Type*} {G : SimpleGraph V}
    (hg : G.girth = 4) : ∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj u w := by
  intro u v w huv hvw huw
  have hne_uv : u ≠ v := G.ne_of_adj huv
  have hne_vw : v ≠ w := G.ne_of_adj hvw
  have hne_uw : u ≠ w := G.ne_of_adj huw
  let p : G.Walk u u := Walk.cons huv (Walk.cons hvw (Walk.cons (G.adj_symm huw) Walk.nil))
  have hp_cyc : p.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp [p], ?_⟩
    · simp only [p, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hne_vw h2
        · exact hne_uw h1
      · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hne_uw h1
        · exact hne_vw h2
      · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hne_vw h1
        · exact hne_uv h1.symm
    · simp [p, hne_vw, hne_uv.symm, hne_uw.symm]
  have heg : G.egirth ≤ (3 : ℕ∞) := by
    calc G.egirth ≤ (p.length : ℕ∞) := by
          unfold SimpleGraph.egirth
          exact iInf_le_of_le u (iInf_le_of_le p (iInf_le _ hp_cyc))
      _ = (3 : ℕ∞) := by simp [p]
  have hle : G.girth ≤ 3 := by
    unfold SimpleGraph.girth
    exact ENat.toNat_le_of_le_natCast heg
  omega

private lemma q105 {V : Type*} {G : SimpleGraph V}
    (hd : G.diam = 2) : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj w u ∧ G.Adj w v := by
  intro u v huv hna
  have hed_ne : G.ediam ≠ ⊤ := by
    intro htop
    have : G.diam = 0 := by simp [SimpleGraph.diam, htop]
    omega
  have hed_uv : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top hed_ne G.edist_le_ediam
  have hreach : G.Reachable u v := G.edist_ne_top_iff_reachable.mp hed_uv
  have hdist : G.dist u v ≤ 2 := by
    calc G.dist u v ≤ G.diam := G.dist_le_diam hed_ne
      _ = 2 := hd
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  cases p with
  | nil => exact (huv rfl).elim
  | cons h1 q =>
    cases q with
    | nil => exact (hna h1).elim
    | cons h2 r =>
      cases r with
      | nil => exact ⟨_, G.adj_symm h1, h2⟩
      | cons h3 s =>
        simp only [Walk.length_cons] at hp
        omega

theorem q106 {n N : ℕ} (hn : 3 ≤ n)
    (hadm : OMA.S_oeis_a182084.Admissible n N) (hdense : N < 3 * n) :
    ∃ (V0 : Type) (_ : Fintype V0) (_ : DecidableEq V0)
      (G0 : SimpleGraph V0) (_ : DecidableRel G0.Adj) (m : V0 → ℕ),
      RegGood G0 m n N := by
  have _ := hn
  rcases hadm with ⟨G, hdecG, hreg, hnonbip, hdiam, hgirth⟩
  classical
  have htri : ∀ u v w : Fin N, G.Adj u v → G.Adj v w → ¬ G.Adj u w :=
    q104 hgirth
  have hmax : ∀ u v : Fin N, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj w u ∧ G.Adj w v :=
    q105 hdiam
  let twin : Fin N → Fin N → Prop := fun u v => ∀ w, G.Adj u w ↔ G.Adj v w
  have htwin_refl : ∀ u, twin u u := fun u w => Iff.rfl
  have htwin_symm : ∀ {u v}, twin u v → twin v u := fun h w => (h w).symm
  have htwin_trans : ∀ {u v w}, twin u v → twin v w → twin u w := fun h1 h2 t => (h1 t).trans (h2 t)
  let V0 : Type := {u : Fin N // ∀ v : Fin N, twin u v → u ≤ v}
  let G0 : SimpleGraph V0 := G.comap Subtype.val
  let m : V0 → ℕ := fun u => (Finset.univ.filter (fun t : Fin N => twin u.1 t)).card
  have hrep_ex : ∀ t : Fin N, ∃ u : V0, twin t u.1 := by
    intro t
    let S := Finset.univ.filter (fun v : Fin N => twin t v)
    have hSne : S.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, htwin_refl t⟩⟩
    let u0 := S.min' hSne
    have hu0_mem : u0 ∈ S := Finset.min'_mem S hSne
    have htu0 : twin t u0 := (Finset.mem_filter.mp hu0_mem).2
    refine ⟨⟨u0, fun v hv => ?_⟩, htu0⟩
    apply Finset.min'_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, htwin_trans htu0 hv⟩
  let rep : Fin N → V0 := fun t => (hrep_ex t).choose
  have hrep_twin : ∀ t : Fin N, twin t (rep t).1 := fun t => (hrep_ex t).choose_spec
  have hrep_eq_iff : ∀ (t : Fin N) (u : V0), rep t = u ↔ twin u.1 t := by
    intro t u
    constructor
    · intro h; subst h; exact htwin_symm (hrep_twin t)
    · intro h
      have ht : twin (rep t).1 u.1 := htwin_trans (htwin_symm (hrep_twin t)) (htwin_symm h)
      apply Subtype.ext
      exact le_antisymm ((rep t).2 u.1 ht) (u.2 (rep t).1 (htwin_symm ht))
  have hadj_rep : ∀ s t : Fin N, G.Adj s t ↔ G0.Adj (rep s) (rep t) := by
    intro s t
    change G.Adj s t ↔ G.Adj (rep s).1 (rep t).1
    rw [hrep_twin s t, G.adj_comm, hrep_twin t (rep s).1, G.adj_comm]
  refine ⟨V0, inferInstance, inferInstance, G0, inferInstance, m, ?_⟩
  refine
    { tri_free := fun u v w huv hvw huw => htri u.1 v.1 w.1 huv hvw huw
      max_tri_free := ?_
      twin_free := ?_
      nonbip := ?_
      pos_m := ?_
      sum_m := ?_
      reg_m := ?_
      dense := hdense }
  · intro u v huv hna
    have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
    obtain ⟨w, hwu, hwv⟩ := hmax u.1 v.1 huv' hna
    refine ⟨rep w, ?_, ?_⟩
    · exact (hrep_twin w u.1).mp hwu
    · exact (hrep_twin w v.1).mp hwv
  · intro u v huv
    have htw : twin u.1 v.1 := by
      intro t
      have h1 : G.Adj u.1 t ↔ G0.Adj u (rep t) := by
        change G.Adj u.1 t ↔ G.Adj u.1 (rep t).1
        rw [G.adj_comm, hrep_twin t u.1, G.adj_comm]
      have h2 : G.Adj v.1 t ↔ G0.Adj v (rep t) := by
        change G.Adj v.1 t ↔ G.Adj v.1 (rep t).1
        rw [G.adj_comm, hrep_twin t v.1, G.adj_comm]
      rw [h1, h2, huv (rep t)]
    apply Subtype.ext
    exact le_antisymm (u.2 v.1 htw) (v.2 u.1 (htwin_symm htw))
  · intro ⟨col⟩
    apply hnonbip
    refine ⟨SimpleGraph.Coloring.mk (fun t => col (rep t)) ?_⟩
    intro s t hst
    exact col.valid ((hadj_rep s t).mp hst)
  · intro u
    exact Finset.card_pos.mpr ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htwin_refl u.1⟩⟩
  · calc ∑ u : V0, m u
        = ∑ u : V0, (Finset.univ.filter (fun t : Fin N => rep t = u)).card := by
          refine Finset.sum_congr rfl fun u _ => ?_
          apply congrArg Finset.card; ext t; simp [hrep_eq_iff]
      _ = (Finset.univ : Finset (Fin N)).card := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := rep) (t := Finset.univ)]
          intro t _; exact Finset.mem_univ _
      _ = N := by simp
  · intro u
    have hfib : ∑ v ∈ G0.neighborFinset u, m v =
        ∑ v ∈ G0.neighborFinset u,
          ((G.neighborFinset u.1).filter (fun t : Fin N => rep t = v)).card := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have huv : G.Adj u.1 v.1 := (G0.mem_neighborFinset u v).mp hv
      apply congrArg Finset.card; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset, hrep_eq_iff]
      constructor
      · intro htw
        refine ⟨?_, htw⟩
        rw [G.adj_comm, ← htw u.1, G.adj_comm]
        exact huv
      · exact fun h => h.2
    rw [hfib, ← Finset.card_eq_sum_card_fiberwise (f := rep)]
    · rw [← hreg u.1]
      rw [← @SimpleGraph.card_neighborFinset_eq_degree _ G u.1 _]
    · intro t ht
      simp only [Finset.mem_coe, mem_neighborFinset] at ht ⊢
      change G.Adj u.1 (rep t).1
      rw [G.adj_comm, ← hrep_twin t u.1, G.adj_comm]
      exact ht

/-! ### Part 2: Double counting (`q107`) and 6-cycle domination (`q108`) -/

theorem q107 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (k : ℕ) (hk : 1 ≤ k) (f : Fin (3 * k) → V) :
    ∃ t : V, k + 1 ≤ (Finset.univ.filter (fun j : Fin (3 * k) => G.Adj t (f j))).card := by
  by_contra hno
  push Not at hno
  have hle : ∀ t : V, (Finset.univ.filter (fun j : Fin (3 * k) => G.Adj t (f j))).card ≤ k :=
    fun t => Nat.lt_succ_iff.mp (hno t)
  have hsum1 : ∑ j : Fin (3 * k), ∑ t ∈ G.neighborFinset (f j), m t = 3 * k * n := by
    simp [h.reg_m]
  have hsum2 : ∑ j : Fin (3 * k), ∑ t ∈ G.neighborFinset (f j), m t =
      ∑ t : V, (Finset.univ.filter (fun j : Fin (3 * k) => G.Adj t (f j))).card * m t := by
    calc ∑ j : Fin (3 * k), ∑ t ∈ G.neighborFinset (f j), m t
        = ∑ j : Fin (3 * k), ∑ t : V, if G.Adj (f j) t then m t else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter]
          congr 1; ext t; simp [mem_neighborFinset]
      _ = ∑ t : V, ∑ j : Fin (3 * k), if G.Adj (f j) t then m t else 0 := Finset.sum_comm
      _ = ∑ t : V, (Finset.univ.filter (fun j : Fin (3 * k) => G.Adj t (f j))).card * m t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          refine congrArg (· * m t) (congrArg Finset.card ?_)
          ext j; simp [G.adj_comm]
  have hbound : ∑ t : V, (Finset.univ.filter (fun j : Fin (3 * k) => G.Adj t (f j))).card * m t ≤
      k * N := by
    calc ∑ t : V, (Finset.univ.filter (fun j : Fin (3 * k) => G.Adj t (f j))).card * m t
        ≤ ∑ t : V, k * m t := Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right (m t) (hle t)
      _ = k * ∑ t : V, m t := (Finset.mul_sum ..).symm
      _ = k * N := by rw [h.sum_m]
  have h3kn : 3 * k * n ≤ k * N := by omega
  have h3n : 3 * n ≤ N := by
    have : k * (3 * n) ≤ k * N := by linarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have := h.dense
  omega

theorem q108 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (v : Fin 6 → V)
    (hcyc : ∀ i : Fin 6, G.Adj (v i) (v (i + 1))) :
    ∃ t : V, (G.Adj t (v 0) ∧ G.Adj t (v 2) ∧ G.Adj t (v 4)) ∨
             (G.Adj t (v 1) ∧ G.Adj t (v 3) ∧ G.Adj t (v 5)) := by
  obtain ⟨t, ht⟩ := q107 h 2 (by omega) v
  refine ⟨t, ?_⟩
  have hsum : (Finset.univ.filter (fun j : Fin 6 => G.Adj t (v j))).card =
      ∑ j : Fin 6, if G.Adj t (v j) then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum, Fin.sum_univ_six] at ht
  have e01 : ¬ (G.Adj t (v 0) ∧ G.Adj t (v 1)) := fun ⟨ha, hb⟩ =>
    h.tri_free t (v 0) (v 1) ha (hcyc 0) hb
  have e12 : ¬ (G.Adj t (v 1) ∧ G.Adj t (v 2)) := fun ⟨ha, hb⟩ =>
    h.tri_free t (v 1) (v 2) ha (hcyc 1) hb
  have e23 : ¬ (G.Adj t (v 2) ∧ G.Adj t (v 3)) := fun ⟨ha, hb⟩ =>
    h.tri_free t (v 2) (v 3) ha (hcyc 2) hb
  have e34 : ¬ (G.Adj t (v 3) ∧ G.Adj t (v 4)) := fun ⟨ha, hb⟩ =>
    h.tri_free t (v 3) (v 4) ha (hcyc 3) hb
  have e45 : ¬ (G.Adj t (v 4) ∧ G.Adj t (v 5)) := fun ⟨ha, hb⟩ =>
    h.tri_free t (v 4) (v 5) ha (hcyc 4) hb
  have e50 : ¬ (G.Adj t (v 5) ∧ G.Adj t (v 0)) := fun ⟨ha, hb⟩ =>
    h.tri_free t (v 5) (v 0) ha (hcyc 5) hb
  by_cases h0 : G.Adj t (v 0) <;> by_cases h1 : G.Adj t (v 1) <;>
    by_cases h2 : G.Adj t (v 2) <;> by_cases h3 : G.Adj t (v 3) <;>
    by_cases h4 : G.Adj t (v 4) <;> by_cases h5 : G.Adj t (v 5) <;>
    simp_all

/-! ### Part 3: Cube lemma (`q110`) -/

private lemma q109 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) {d : ℕ} (hd : 1 ≤ d) (a b c : Fin d → V)
    (hab : ∀ i j : Fin d, i ≠ j → G.Adj (a i) (b j))
    (hc : ∀ i : Fin d, G.Adj (c i) (a i) ∧ G.Adj (c i) (b i)) :
    ∃ (t : V) (i0 : Fin d), G.Adj t (a i0) ∧ G.Adj t (b i0) ∧
      ∀ j : Fin d, j ≠ i0 → G.Adj t (c j) := by
  classical
  let e : Fin (3 * d) ≃ Fin d ⊕ Fin d ⊕ Fin d :=
    { toFun := fun k =>
        if h1 : k.val < d then Sum.inl ⟨k.val, h1⟩
        else if h2 : k.val < 2 * d then Sum.inr (Sum.inl ⟨k.val - d, by omega⟩)
        else Sum.inr (Sum.inr ⟨k.val - 2 * d, by omega⟩)
      invFun := fun s => match s with
        | Sum.inl i => ⟨i.val, by omega⟩
        | Sum.inr (Sum.inl i) => ⟨i.val + d, by omega⟩
        | Sum.inr (Sum.inr i) => ⟨i.val + 2 * d, by omega⟩
      left_inv := fun k => by
        ext; dsimp only
        split_ifs with h1 h2 <;> dsimp only <;> omega
      right_inv := fun s => by
        rcases s with i | (i | i) <;> dsimp only
        · rw [dif_pos i.isLt]
        · rw [dif_neg (by omega), dif_pos (by omega)]; congr 2; ext; dsimp; omega
        · rw [dif_neg (by omega), dif_neg (by omega)]; congr 2; ext; dsimp; omega }
  let g : Fin d ⊕ Fin d ⊕ Fin d → V := fun s =>
    match s with
    | Sum.inl i => a i
    | Sum.inr (Sum.inl i) => b i
    | Sum.inr (Sum.inr i) => c i
  let f : Fin (3 * d) → V := fun k => g (e k)
  obtain ⟨t, ht⟩ := q107 h d hd f
  let Sa := Finset.univ.filter (fun i : Fin d => G.Adj t (a i))
  let Sb := Finset.univ.filter (fun i : Fin d => G.Adj t (b i))
  let Sc := Finset.univ.filter (fun i : Fin d => G.Adj t (c i))
  have hcard : (Finset.univ.filter (fun k : Fin (3 * d) => G.Adj t (f k))).card =
      Sa.card + Sb.card + Sc.card := by
    dsimp only [Sa, Sb, Sc]
    simp only [Finset.card_filter]
    have hcomp : (∑ k : Fin (3 * d), if G.Adj t (g (e k)) then (1 : ℕ) else 0) =
        ∑ s : Fin d ⊕ Fin d ⊕ Fin d, if G.Adj t (g s) then 1 else 0 :=
      Equiv.sum_comp e (fun s => if G.Adj t (g s) then (1 : ℕ) else 0)
    change (∑ k : Fin (3 * d), if G.Adj t (g (e k)) then (1 : ℕ) else 0) = _
    rw [hcomp, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [g, add_assoc]
  rw [hcard] at ht
  have hdisj_ac : Disjoint Sa Sc := by
    rw [Finset.disjoint_left]
    intro i hia hic
    simp only [Sa, Sc, Finset.mem_filter, Finset.mem_univ, true_and] at hia hic
    exact h.tri_free t (c i) (a i) hic (hc i).1 hia
  have hdisj_bc : Disjoint Sb Sc := by
    rw [Finset.disjoint_left]
    intro i hib hic
    simp only [Sb, Sc, Finset.mem_filter, Finset.mem_univ, true_and] at hib hic
    exact h.tri_free t (c i) (b i) hic (hc i).2 hib
  have hac_le : Sa.card + Sc.card ≤ d := by
    rw [← Finset.card_union_of_disjoint hdisj_ac]
    calc (Sa ∪ Sc).card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
      _ = d := by simp
  have hbc_le : Sb.card + Sc.card ≤ d := by
    rw [← Finset.card_union_of_disjoint hdisj_bc]
    calc (Sb ∪ Sc).card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
      _ = d := by simp
  have ha_ne : Sa.Nonempty := Finset.card_pos.mp (by omega)
  have hb_ne : Sb.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i0, hi0⟩ := ha_ne
  obtain ⟨j0, hj0⟩ := hb_ne
  have h_eq : ∀ i ∈ Sa, ∀ j ∈ Sb, i = j := by
    intro i hi j hj
    by_contra hne
    simp only [Sa, Sb, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact h.tri_free t (a i) (b j) hi (hab i j hne) hj
  have hi0j0 : i0 = j0 := h_eq i0 hi0 j0 hj0
  have hSa_eq : Sa = {i0} := by
    ext i; simp only [Finset.mem_singleton]
    exact ⟨fun hi => (h_eq i hi j0 hj0).trans hi0j0.symm, fun hi => hi ▸ hi0⟩
  have hSb_eq : Sb = {i0} := by
    ext j; simp only [Finset.mem_singleton]
    exact ⟨fun hj => (h_eq i0 hi0 j hj).symm, fun hj => hj ▸ (hi0j0 ▸ hj0)⟩
  have hSa_card : Sa.card = 1 := by rw [hSa_eq, Finset.card_singleton]
  have hSb_card : Sb.card = 1 := by rw [hSb_eq, Finset.card_singleton]
  have hi0_not_Sc : i0 ∉ Sc := Finset.disjoint_left.mp hdisj_ac hi0
  have hSc_sub : Sc ⊆ Finset.univ.erase i0 := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun hjeq => hi0_not_Sc (hjeq ▸ hj), Finset.mem_univ j⟩
  have hSc_eq : Sc = Finset.univ.erase i0 := by
    apply Finset.eq_of_subset_of_card_le hSc_sub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    omega
  have hi0b : i0 ∈ Sb := by rw [hi0j0]; exact hj0
  refine ⟨t, i0, (Finset.mem_filter.mp hi0).2, (Finset.mem_filter.mp hi0b).2, ?_⟩
  intro j hji0
  have hj : j ∈ Sc := by rw [hSc_eq]; exact Finset.mem_erase.mpr ⟨hji0, Finset.mem_univ j⟩
  exact (Finset.mem_filter.mp hj).2

theorem q110 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (a b : Fin 4 → V)
    (hab : ∀ i j : Fin 4, i ≠ j → G.Adj (a i) (b j))
    (hno : ∀ i : Fin 4, ¬ G.Adj (a i) (b i)) : False := by
  have hne : ∀ i : Fin 4, a i ≠ b i := by
    intro i heq
    have h1 : i ≠ i + 1 := by fin_cases i <;> decide
    have h2 : i + 2 ≠ i + 1 := by fin_cases i <;> decide
    have h3 : i + 2 ≠ i := by fin_cases i <;> decide
    have e1 : G.Adj (a i) (b (i + 1)) := hab i (i + 1) h1
    have e2 : G.Adj (b (i + 1)) (a (i + 2)) := G.adj_symm (hab (i + 2) (i + 1) h2)
    have e3 : G.Adj (a i) (a (i + 2)) := by
      rw [heq]; exact G.adj_symm (hab (i + 2) i h3)
    exact h.tri_free (a i) (b (i + 1)) (a (i + 2)) e1 e2 e3
  have hc0_ex : ∀ i : Fin 4, ∃ w : V, G.Adj w (a i) ∧ G.Adj w (b i) :=
    fun i => h.max_tri_free (a i) (b i) (hne i) (hno i)
  choose c0 hc0 using hc0_ex
  obtain ⟨t0, i0, ht0a, ht0b, ht0c⟩ := q109 h (by omega) a b c0 hab hc0
  let c1 : Fin 4 → V := Function.update c0 i0 t0
  have hc1 : ∀ i : Fin 4, G.Adj (c1 i) (a i) ∧ G.Adj (c1 i) (b i) := by
    intro i
    by_cases hi : i = i0
    · subst hi; simp [c1, ht0a, ht0b]
    · simp [c1, hi, hc0 i]
  have hc1_adj : ∀ j : Fin 4, j ≠ i0 → G.Adj (c1 i0) (c1 j) := by
    intro j hj
    simp [c1, hj, ht0c j hj]
  let f : Fin 3 → Fin 4 := i0.succAbove
  have hab' : ∀ r s : Fin 3, r ≠ s → G.Adj (a (f r)) (b (f s)) :=
    fun r s hrs => hab (f r) (f s) (fun hEq => hrs (Fin.succAbove_right_injective hEq))
  have hc1' : ∀ r : Fin 3, G.Adj (c1 (f r)) (a (f r)) ∧ G.Adj (c1 (f r)) (b (f r)) :=
    fun r => hc1 (f r)
  obtain ⟨t1, r1, ht1a, ht1b, ht1c⟩ := q109 h (by omega) (a ∘ f) (b ∘ f) (c1 ∘ f) hab' hc1'
  let i1 : Fin 4 := f r1
  have hi1_ne : i1 ≠ i0 := Fin.succAbove_ne i0 r1
  let c2 : Fin 4 → V := Function.update c1 i1 t1
  have hc2 : ∀ i : Fin 4, G.Adj (c2 i) (a i) ∧ G.Adj (c2 i) (b i) := by
    intro i
    by_cases hi : i = i1
    · subst hi; simp only [c2, Function.update_self]; exact ⟨ht1a, ht1b⟩
    · simp [c2, hi, hc1 i]
  have hc2_0 : ∀ j : Fin 4, j ≠ i0 → j ≠ i1 → G.Adj (c2 i0) (c2 j) := by
    intro j hj0 hj1
    simp [c2, hi1_ne.symm, hj1, hc1_adj j hj0]
  have hc2_1 : ∀ j : Fin 4, j ≠ i0 → j ≠ i1 → G.Adj (c2 i1) (c2 j) := by
    intro j hj0 hj1
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hj0
    have hrr1 : r ≠ r1 := fun hEq => hj1 (by rw [← hr, hEq])
    have h1 := ht1c r hrr1
    simp only [Function.comp_apply, f, hr] at h1
    simp [c2, hj1, h1]
  obtain ⟨t2, i2, _, _, ht2c⟩ := q109 h (by omega) a b c2 hab hc2
  have hex_q : ∃ q : Fin 4, q ≠ i0 ∧ q ≠ i1 ∧ q ≠ i2 := by
    have hlt : ({i0, i1, i2} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
      calc ({i0, i1, i2} : Finset (Fin 4)).card ≤ 3 := by
            exact (Finset.card_insert_le _ _).trans (by
              exact Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
        _ < 4 := by omega
        _ = (Finset.univ : Finset (Fin 4)).card := by simp
    obtain ⟨q, _, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    exact ⟨q, hq.1, hq.2.1, hq.2.2⟩
  obtain ⟨q, hq0, hq1, hq2⟩ := hex_q
  by_cases hi02 : i0 ≠ i2
  · exact h.tri_free t2 (c2 i0) (c2 q) (ht2c i0 hi02) (hc2_0 q hq0 hq1) (ht2c q hq2)
  · push Not at hi02
    have hi12 : i1 ≠ i2 := hi02 ▸ hi1_ne
    exact h.tri_free t2 (c2 i1) (c2 q) (ht2c i1 hi12) (hc2_1 q hq0 hq1) (ht2c q hq2)

/-! ### Part 4: Independent set weight bound (`q111`) -/

theorem q111 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (S : Finset V) (hS : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :
    ∑ v ∈ S, m v ≤ n := by
  let Indeps : Finset (Finset V) :=
    Finset.univ.filter (fun A : Finset V => ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
  have hS_in : S ∈ Indeps := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
  obtain ⟨M, hM_in, hM_max⟩ := Finset.exists_max_image Indeps (fun A => ∑ v ∈ A, m v) ⟨S, hS_in⟩
  have hM_indep : ∀ u ∈ M, ∀ v ∈ M, ¬ G.Adj u v := (Finset.mem_filter.mp hM_in).2
  suffices hM_le : ∑ v ∈ M, m v ≤ n from (hM_max S hS_in).trans hM_le
  by_cases hM_empty : M = ∅
  · simp [hM_empty]
  have hM_ne : M.Nonempty := Finset.nonempty_iff_ne_empty.mpr hM_empty
  by_cases hdom : ∃ w : V, ∀ u ∈ M, G.Adj w u
  · obtain ⟨w, hw⟩ := hdom
    calc ∑ v ∈ M, m v ≤ ∑ v ∈ G.neighborFinset w, m v :=
          Finset.sum_le_sum_of_subset fun u hu => (G.mem_neighborFinset w u).mpr (hw u hu)
      _ = n := h.reg_m w
  · push Not at hdom
    let Bad : Finset (Finset V) :=
      M.powerset.filter (fun T => ∀ w : V, ∃ u ∈ T, ¬ G.Adj w u)
    have hM_bad : M ∈ Bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl M), hdom⟩
    obtain ⟨T, hT_bad, hT_min⟩ := Finset.exists_min_image Bad Finset.card ⟨M, hM_bad⟩
    have hTM : T ⊆ M := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_bad).1
    have hT_nodom : ∀ w : V, ∃ u ∈ T, ¬ G.Adj w u := (Finset.mem_filter.mp hT_bad).2
    have hT_ne : T.Nonempty := by
      obtain ⟨v0, _⟩ := hM_ne
      obtain ⟨u, hu, _⟩ := hT_nodom v0
      exact ⟨u, hu⟩
    have hT_le3 : T.card ≤ 3 := by
      by_contra hgt
      have hge4 : 4 ≤ T.card := by omega
      obtain ⟨T4, hT4sub, hT4card⟩ := Finset.exists_subset_card_eq hge4
      let e : Fin 4 ≃ T4 := (Fintype.equivFinOfCardEq (by simp [hT4card])).symm
      let a : Fin 4 → V := fun i => (e i).1
      have ha_mem : ∀ i : Fin 4, a i ∈ T := fun i => hT4sub (e i).2
      have ha_inj : Function.Injective a := fun i j hij => e.injective (Subtype.ext hij)
      have hb_ex : ∀ i : Fin 4, ∃ w : V, ∀ u ∈ T.erase (a i), G.Adj w u := by
        intro i
        by_contra hno
        push Not at hno
        have h_in_bad : T.erase (a i) ∈ Bad :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hTM), hno⟩
        have hle := hT_min (T.erase (a i)) h_in_bad
        have hlt : (T.erase (a i)).card < T.card := Finset.card_erase_lt_of_mem (ha_mem i)
        omega
      choose b hb using hb_ex
      have hno_i : ∀ i : Fin 4, ¬ G.Adj (a i) (b i) := by
        intro i hadj
        obtain ⟨u, huT, hnu⟩ := hT_nodom (b i)
        by_cases hui : u = a i
        · exact hnu (hui ▸ G.adj_symm hadj)
        · exact hnu (hb i u (Finset.mem_erase.mpr ⟨hui, huT⟩))
      have hab_ij : ∀ i j : Fin 4, i ≠ j → G.Adj (a i) (b j) := by
        intro i j hij
        have hne : a i ≠ a j := fun hEq => hij (ha_inj hEq)
        exact G.adj_symm (hb j (a i) (Finset.mem_erase.mpr ⟨hne, ha_mem i⟩))
      exact q110 h a b hab_ij hno_i
    have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr hT_ne
    have hcases : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
    rcases hcases with h1 | h2 | h3
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      have hna : G.neighborFinset a = ∅ := by
        ext w
        simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
        obtain ⟨u, hu, hnu⟩ := hT_nodom w
        rw [Finset.mem_singleton.mp hu] at hnu
        exact fun hadj => hnu (G.adj_symm hadj)
      have hn0 : n = 0 := by simpa [hna] using (h.reg_m a).symm
      have := h.dense
      omega
    · obtain ⟨a, b, hab_ne, rfl⟩ := Finset.card_eq_two.mp h2
      have haM : a ∈ M := hTM (by simp)
      have hbM : b ∈ M := hTM (by simp)
      have hdisj_Ma : Disjoint M (G.neighborFinset a) := by
        rw [Finset.disjoint_left]
        intro v hvM hva
        exact hM_indep a haM v hvM ((G.mem_neighborFinset a v).mp hva)
      have hdisj_Mb : Disjoint M (G.neighborFinset b) := by
        rw [Finset.disjoint_left]
        intro v hvM hvb
        exact hM_indep b hbM v hvM ((G.mem_neighborFinset b v).mp hvb)
      have hdisj_ab : Disjoint (G.neighborFinset a) (G.neighborFinset b) := by
        rw [Finset.disjoint_left]
        intro w hwa hwb
        obtain ⟨u, hu, hnu⟩ := hT_nodom w
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact hnu (G.adj_symm ((G.mem_neighborFinset u w).mp hwa))
        · exact hnu (G.adj_symm ((G.mem_neighborFinset u w).mp hwb))
      have hsum_le : ∑ v ∈ M, m v + n + n ≤ N := by
        calc ∑ v ∈ M, m v + n + n
            = ∑ v ∈ M, m v + ∑ v ∈ G.neighborFinset a, m v + ∑ v ∈ G.neighborFinset b, m v := by
              rw [h.reg_m a, h.reg_m b]
          _ = ∑ v ∈ M ∪ G.neighborFinset a ∪ G.neighborFinset b, m v := by
              rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_Mb, hdisj_ab⟩),
                  Finset.sum_union hdisj_Ma]
          _ ≤ ∑ v : V, m v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = N := h.sum_m
      have := h.dense
      omega
    · obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, rfl⟩ := Finset.card_eq_three.mp h3
      have haM : a ∈ M := hTM (by simp)
      have hbM : b ∈ M := hTM (by simp)
      have hcM : c ∈ M := hTM (by simp)
      let Na := G.neighborFinset a
      let Nb := G.neighborFinset b
      let Nc := G.neighborFinset c
      let S' := (Na ∩ Nb) ∪ (Na ∩ Nc) ∪ (Nb ∩ Nc)
      have hS'_indep : ∀ u ∈ S', ∀ v ∈ S', ¬ G.Adj u v := by
        intro u hu v hv huv
        simp only [S', Na, Nb, Nc, Finset.mem_union, Finset.mem_inter, mem_neighborFinset] at hu hv
        rcases hu with (⟨hua, hub⟩ | ⟨hua, huc⟩) | ⟨hub, huc⟩ <;>
          rcases hv with (⟨hva, hvb⟩ | ⟨hva, hvc⟩) | ⟨hvb, hvc⟩
        · exact h.tri_free a u v hua huv hva
        · exact h.tri_free a u v hua huv hva
        · exact h.tri_free b u v hub huv hvb
        · exact h.tri_free a u v hua huv hva
        · exact h.tri_free a u v hua huv hva
        · exact h.tri_free c u v huc huv hvc
        · exact h.tri_free b u v hub huv hvb
        · exact h.tri_free c u v huc huv hvc
        · exact h.tri_free b u v hub huv hvb
      have hS'_le : ∑ v ∈ S', m v ≤ ∑ v ∈ M, m v :=
        hM_max S' (Finset.mem_filter.mpr ⟨Finset.mem_univ S', hS'_indep⟩)
      have hpt : ∀ v : V,
          (if v ∈ Na then m v else 0) + (if v ∈ Nb then m v else 0) +
          (if v ∈ Nc then m v else 0) + (if v ∈ M then m v else 0) ≤
          (if v ∈ S' then m v else 0) + m v := by
        intro v
        by_cases hvM : v ∈ M
        · have h1 : v ∉ Na := fun hv => hM_indep a haM v hvM ((G.mem_neighborFinset a v).mp hv)
          have h2 : v ∉ Nb := fun hv => hM_indep b hbM v hvM ((G.mem_neighborFinset b v).mp hv)
          have h3 : v ∉ Nc := fun hv => hM_indep c hcM v hvM ((G.mem_neighborFinset c v).mp hv)
          simp [hvM, h1, h2, h3]
        · have hnot3 : ¬ (v ∈ Na ∧ v ∈ Nb ∧ v ∈ Nc) := by
            intro ⟨hva, hvb, hvc⟩
            obtain ⟨u, hu, hnu⟩ := hT_nodom v
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact hnu (G.adj_symm ((G.mem_neighborFinset u v).mp hva))
            · exact hnu (G.adj_symm ((G.mem_neighborFinset u v).mp hvb))
            · exact hnu (G.adj_symm ((G.mem_neighborFinset u v).mp hvc))
          by_cases h1 : v ∈ Na <;> by_cases h2 : v ∈ Nb <;> by_cases h3 : v ∈ Nc
          · exact (hnot3 ⟨h1, h2, h3⟩).elim
          · have hvS : v ∈ S' := by simp [S', h1, h2]
            simp [hvM, h1, h2, h3, hvS]
          · have hvS : v ∈ S' := by simp [S', h1, h3]
            simp [hvM, h1, h2, h3, hvS]
          · simp [hvM, h1, h2, h3]
          · have hvS : v ∈ S' := by simp [S', h2, h3]
            simp [hvM, h1, h2, h3, hvS]
          · simp [hvM, h1, h2, h3]
          · simp [hvM, h1, h2, h3]
          · simp [hvM, h1, h2, h3]
      have hsum_ineq := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hpt v)
      have hconv : ∀ A : Finset V, ∑ v : V, (if v ∈ A then m v else 0) = ∑ v ∈ A, m v := by
        intro A; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp only [Finset.sum_add_distrib, hconv, Na, Nb, Nc, h.reg_m, h.sum_m] at hsum_ineq
      have := h.dense
      omega

/-! ### Part 5: Global structure of 4-chromatic regular good graphs -/

private lemma q112 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) {p q : V}
    (hsub : G.neighborFinset p ⊆ G.neighborFinset q) : p = q := by
  have hsum_eq : ∑ v ∈ G.neighborFinset p, m v = ∑ v ∈ G.neighborFinset q, m v := by
    rw [h.reg_m p, h.reg_m q]
  have hsdiff : ∑ v ∈ G.neighborFinset q \ G.neighborFinset p, m v = 0 := by
    have hadd := Finset.sum_sdiff hsub (f := m)
    omega
  have hempty : G.neighborFinset q \ G.neighborFinset p = ∅ := by
    by_contra hne
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hpos : 0 < m v := h.pos_m v
    have hle : m v ≤ ∑ u ∈ G.neighborFinset q \ G.neighborFinset p, m u :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
    omega
  have heq : G.neighborFinset p = G.neighborFinset q :=
    Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hempty)
  apply h.twin_free
  intro w
  rw [← G.mem_neighborFinset p w, ← G.mem_neighborFinset q w, heq]

private lemma q113 {V : Type*} [Fintype V] [DecidableEq V]
    (m : V → ℕ) (A : Finset V) :
    ∑ v : V, (if v ∈ A then m v else 0) = ∑ v ∈ A, m v := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma q114 {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (tag : α → ι) : ∀ (L : List (ι × Finset α)),
    (L.map Prod.fst).Nodup →
    (∀ pair ∈ L, ∀ p ∈ pair.2, tag p = pair.1) →
    (L.map Prod.snd).Pairwise Disjoint
  | [], _, _ => List.Pairwise.nil
  | (i, S) :: rest, hnodup, htag => by
    simp only [List.map_cons, List.nodup_cons, List.pairwise_cons] at hnodup ⊢
    refine ⟨?_, q114 tag rest hnodup.2 (fun pair hp => htag pair (List.mem_cons_of_mem _ hp))⟩
    intro T hT
    obtain ⟨⟨j, T'⟩, hjmem, rfl⟩ := List.mem_map.mp hT
    rw [Finset.disjoint_left]
    intro p hpS hpT
    have h1 : tag p = i := htag (i, S) (List.mem_cons_self ..) p hpS
    have h2 : tag p = j := htag (j, T') (List.mem_cons_of_mem _ hjmem) p hpT
    have hij : i = j := h1.symm.trans h2
    exact hnodup.1 (hij ▸ List.mem_map_of_mem (f := Prod.fst) hjmem)

private lemma q115 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (P Q T : Finset V)
    (hPQ : Disjoint P Q)
    (hiP : ∀ u ∈ P, ∀ v ∈ P, ¬ G.Adj u v)
    (hiT : ∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v)
    (hcn_PQ : ∀ p ∈ P, ∀ q ∈ Q, ∀ r : V, G.Adj r p → G.Adj r q → r ∈ T)
    (hcn_QT : ∀ q ∈ Q, ∀ t ∈ T, ∀ r : V, G.Adj r q → G.Adj r t → r ∈ P)
    {p1 p2 q1 q2 : V} (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hq1 : q1 ∈ Q) (hq2 : q2 ∈ Q)
    (h11 : G.Adj p1 q1) (h22 : G.Adj p2 q2) (hn12 : ¬ G.Adj p1 q2) :
    G.Adj p2 q1 := by
  by_contra hn21
  have hne12 : p1 ≠ q2 := fun heq => Finset.disjoint_left.mp hPQ hp1 (heq ▸ hq2)
  have hne21 : p2 ≠ q1 := fun heq => Finset.disjoint_left.mp hPQ hp2 (heq ▸ hq1)
  obtain ⟨t1, ht1p1, ht1q2⟩ := h.max_tri_free p1 q2 hne12 hn12
  obtain ⟨t2, ht2p2, ht2q1⟩ := h.max_tri_free p2 q1 hne21 hn21
  have ht1T : t1 ∈ T := hcn_PQ p1 hp1 q2 hq2 t1 ht1p1 ht1q2
  have ht2T : t2 ∈ T := hcn_PQ p2 hp2 q1 hq1 t2 ht2p2 ht2q1
  let cyc : Fin 6 → V := ![t1, p1, q1, t2, p2, q2]
  have hcyc : ∀ i : Fin 6, G.Adj (cyc i) (cyc (i + 1)) := by
    intro i; fin_cases i
    · exact ht1p1
    · exact h11
    · exact G.adj_symm ht2q1
    · exact ht2p2
    · exact h22
    · exact G.adj_symm ht1q2
  obtain ⟨r, hr⟩ := q108 h cyc hcyc
  rcases hr with ⟨hrt1, hrq1, hrp2⟩ | ⟨hrp1, hrt2, hrq2⟩
  · have hrP : r ∈ P := hcn_QT q1 hq1 t1 ht1T r hrq1 hrt1
    exact hiP r hrP p2 hp2 hrp2
  · have hrT : r ∈ T := hcn_PQ p1 hp1 q2 hq2 r hrp1 hrq2
    exact hiT r hrT t2 ht2T hrt2

private lemma q116 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (P Q T : Finset V)
    (hPQ : Disjoint P Q) (hPT : Disjoint P T) (hQT : Disjoint Q T)
    (hiP : ∀ u ∈ P, ∀ v ∈ P, ¬ G.Adj u v)
    (hiQ : ∀ u ∈ Q, ∀ v ∈ Q, ¬ G.Adj u v)
    (hiT : ∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v)
    (hcn_PQ : ∀ p ∈ P, ∀ q ∈ Q, ∀ r : V, G.Adj r p → G.Adj r q → r ∈ T)
    (hcn_PT : ∀ p ∈ P, ∀ t ∈ T, ∀ r : V, G.Adj r p → G.Adj r t → r ∈ Q)
    (hcn_QT : ∀ q ∈ Q, ∀ t ∈ T, ∀ r : V, G.Adj r q → G.Adj r t → r ∈ P) :
    MaxSimpleTripartite (G.induce (P ∪ Q ∪ T : Set V))
      (Finset.univ.filter fun p => p.1 ∈ P)
      (Finset.univ.filter fun p => p.1 ∈ Q)
      (Finset.univ.filter fun p => p.1 ∈ T) := by
  refine
    { disj_XY := ?_
      disj_XZ := ?_
      disj_YZ := ?_
      cover := ?_
      indep_X := fun u hu v hv => hiP u.1 (Finset.mem_filter.mp hu).2 v.1 (Finset.mem_filter.mp hv).2
      indep_Y := fun u hu v hv => hiQ u.1 (Finset.mem_filter.mp hu).2 v.1 (Finset.mem_filter.mp hv).2
      indep_Z := fun u hu v hv => hiT u.1 (Finset.mem_filter.mp hu).2 v.1 (Finset.mem_filter.mp hv).2
      no2K2_XY := ?_
      no2K2_XZ := ?_
      no2K2_YZ := ?_
      max_XY := ?_
      max_XZ := ?_
      max_YZ := ?_ }
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Finset.disjoint_left.mp hPQ (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Finset.disjoint_left.mp hPT (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Finset.disjoint_left.mp hQT (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  · ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases p.2 with (h1 | h2) | h3
    · exact Or.inl (Or.inl (Finset.mem_coe.mp h1))
    · exact Or.inl (Or.inr (Finset.mem_coe.mp h2))
    · exact Or.inr (Finset.mem_coe.mp h3)
  · intro x1 hx1 x2 hx2 y1 hy1 y2 hy2 h11 h22 hn12
    exact q115 h P Q T hPQ hiP hiT hcn_PQ hcn_QT
      (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
      (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2 h11 h22 hn12
  · intro x1 hx1 x2 hx2 z1 hz1 z2 hz2 h11 h22 hn12
    exact q115 h P T Q hPT hiP hiQ hcn_PT
      (fun t ht q hq r hrt hrq => hcn_QT q hq t ht r hrq hrt)
      (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
      (Finset.mem_filter.mp hz1).2 (Finset.mem_filter.mp hz2).2 h11 h22 hn12
  · intro y1 hy1 y2 hy2 z1 hz1 z2 hz2 h11 h22 hn12
    exact q115 h Q T P hQT hiQ hiP hcn_QT
      (fun t ht p hp r hrt hrp => hcn_PT p hp t ht r hrp hrt)
      (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
      (Finset.mem_filter.mp hz1).2 (Finset.mem_filter.mp hz2).2 h11 h22 hn12
  · intro x hx y hy hna
    have hxP := (Finset.mem_filter.mp hx).2
    have hyQ := (Finset.mem_filter.mp hy).2
    have hne : x.1 ≠ y.1 := fun heq => Finset.disjoint_left.mp hPQ hxP (heq ▸ hyQ)
    obtain ⟨z, hzx, hzy⟩ := h.max_tri_free x.1 y.1 hne hna
    have hzT : z ∈ T := hcn_PQ x.1 hxP y.1 hyQ z hzx hzy
    exact ⟨⟨z, Set.mem_union_right _ (Finset.mem_coe.mpr hzT)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzT⟩, hzx, hzy⟩
  · intro x hx z hz hna
    have hxP := (Finset.mem_filter.mp hx).2
    have hzT := (Finset.mem_filter.mp hz).2
    have hne : x.1 ≠ z.1 := fun heq => Finset.disjoint_left.mp hPT hxP (heq ▸ hzT)
    obtain ⟨y, hyx, hyz⟩ := h.max_tri_free x.1 z.1 hne hna
    have hyQ : y ∈ Q := hcn_PT x.1 hxP z.1 hzT y hyx hyz
    exact ⟨⟨y, Set.mem_union_left _ (Set.mem_union_right _ (Finset.mem_coe.mpr hyQ))⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyQ⟩, hyx, hyz⟩
  · intro y hy z hz hna
    have hyQ := (Finset.mem_filter.mp hy).2
    have hzT := (Finset.mem_filter.mp hz).2
    have hne : y.1 ≠ z.1 := fun heq => Finset.disjoint_left.mp hQT hyQ (heq ▸ hzT)
    obtain ⟨x, hxy, hxz⟩ := h.max_tri_free y.1 z.1 hne hna
    have hxP : x ∈ P := hcn_QT y.1 hyQ z.1 hzT x hxy hxz
    exact ⟨⟨x, Set.mem_union_left _ (Set.mem_union_left _ (Finset.mem_coe.mpr hxP))⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxP⟩, hxy, hxz⟩

private lemma q117 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) {x a b c : V}
    (hxa : G.Adj x a) (hxb : G.Adj x b) (_hxc : G.Adj x c)
    (_hinter : ∀ p, G.Adj a p → G.Adj b p → G.Adj c p → p = x)
    (hcover : ∀ p, G.Adj x p ∨ G.Adj a p ∨ G.Adj b p ∨ G.Adj c p)
    (hR_max : ∀ p,
      ¬ ((G.Adj a p ∧ G.Adj b p) ∨ (G.Adj a p ∧ G.Adj c p) ∨ (G.Adj b p ∧ G.Adj c p)) →
      ∃ r, ((G.Adj a r ∧ G.Adj b r) ∨ (G.Adj a r ∧ G.Adj c r) ∨ (G.Adj b r ∧ G.Adj c r)) ∧
        G.Adj p r)
    (hU_ne : ((G.neighborFinset b ∩ G.neighborFinset c).erase x).Nonempty) :
    ∃ u ∈ (G.neighborFinset b ∩ G.neighborFinset c).erase x,
      (∀ p, G.Adj x p → G.Adj u p →
        ∀ u' ∈ (G.neighborFinset b ∩ G.neighborFinset c).erase x, G.Adj u' p) ∧
      (∀ p, G.Adj a p → ¬ G.Adj b p → ¬ G.Adj c p → G.Adj u p) := by
  let U := (G.neighborFinset b ∩ G.neighborFinset c).erase x
  let X := Finset.univ.filter (fun p : V => G.Adj a p ∧ ¬ G.Adj b p ∧ ¬ G.Adj c p)
  obtain ⟨u, huU, hu_max⟩ :=
    Finset.exists_max_image U (fun r => ∑ t ∈ G.neighborFinset r ∩ X, m t) hU_ne
  have hU_mem : ∀ r ∈ U, r ≠ x ∧ G.Adj b r ∧ G.Adj c r := by
    intro r hr
    simp only [U, Finset.mem_erase, Finset.mem_inter, mem_neighborFinset] at hr
    exact ⟨hr.1, hr.2.1, hr.2.2⟩
  have ⟨hux_ne, hbu, hcu⟩ := hU_mem u huU
  have hclaim4 : ∀ p, G.Adj x p → G.Adj u p → ∀ u' ∈ U, G.Adj u' p := by
    intro p hxp hup u' hu'U
    have ⟨hu'x_ne, hbu', hcu'⟩ := hU_mem u' hu'U
    by_contra hnu'p
    have hu'p_ne : u' ≠ p := fun heq => h.tri_free x b u' hxb hbu' (heq ▸ hxp)
    obtain ⟨x0, hx0u', hx0p⟩ := h.max_tri_free u' p hu'p_ne hnu'p
    have hx0_nx : ¬ G.Adj x x0 := fun hxx0 => h.tri_free x p x0 hxp (G.adj_symm hx0p) hxx0
    have hx0_nb : ¬ G.Adj b x0 := fun hbx0 => h.tri_free b u' x0 hbu' (G.adj_symm hx0u') hbx0
    have hx0_nc : ¬ G.Adj c x0 := fun hcx0 => h.tri_free c u' x0 hcu' (G.adj_symm hx0u') hcx0
    have hx0_a : G.Adj a x0 := by
      rcases hcover x0 with h1 | h2 | h3 | h4
      · exact (hx0_nx h1).elim
      · exact h2
      · exact (hx0_nb h3).elim
      · exact (hx0_nc h4).elim
    have hx0X : x0 ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0_a, hx0_nb, hx0_nc⟩
    have hx0_nu : ¬ G.Adj u x0 := fun hux0 => h.tri_free u p x0 hup (G.adj_symm hx0p) hux0
    have hnot_sub : ¬ (G.neighborFinset u ∩ X ⊆ G.neighborFinset u' ∩ X) := by
      intro hsub
      have hssub : G.neighborFinset u ∩ X ⊂ G.neighborFinset u' ∩ X := by
        rw [Finset.ssubset_iff_of_subset hsub]
        refine ⟨x0, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u' x0).mpr (G.adj_symm hx0u'), hx0X⟩, ?_⟩
        intro hmem
        exact hx0_nu ((G.mem_neighborFinset u x0).mp (Finset.mem_inter.mp hmem).1)
      have hlt : ∑ t ∈ G.neighborFinset u ∩ X, m t < ∑ t ∈ G.neighborFinset u' ∩ X, m t :=
        Finset.sum_lt_sum_of_subset hsub (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u' x0).mpr (G.adj_symm hx0u'), hx0X⟩)
          (fun hmem => hx0_nu ((G.mem_neighborFinset u x0).mp (Finset.mem_inter.mp hmem).1))
          (h.pos_m x0) (fun _ _ _ => Nat.zero_le _)
      have hge := hu_max u' hu'U
      omega
    obtain ⟨x1, hx1_in, hx1_not⟩ := Finset.not_subset.mp hnot_sub
    have hx1_u : G.Adj u x1 := (G.mem_neighborFinset u x1).mp (Finset.mem_inter.mp hx1_in).1
    have hx1X : x1 ∈ X := (Finset.mem_inter.mp hx1_in).2
    have ⟨hx1_a, hx1_nb, hx1_nc⟩ := (Finset.mem_filter.mp hx1X).2
    have hx1_nu' : ¬ G.Adj u' x1 := fun h1 =>
      hx1_not (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u' x1).mpr h1, hx1X⟩)
    have hu'x1_ne : u' ≠ x1 := fun heq => hx1_nb (heq ▸ hbu')
    obtain ⟨q, hqu', hqx1⟩ := h.max_tri_free u' x1 hu'x1_ne hx1_nu'
    have hq_na : ¬ G.Adj a q := fun haq => h.tri_free a x1 q hx1_a (G.adj_symm hqx1) haq
    have hq_nb : ¬ G.Adj b q := fun hbq => h.tri_free b u' q hbu' (G.adj_symm hqu') hbq
    have hq_nc : ¬ G.Adj c q := fun hcq => h.tri_free c u' q hcu' (G.adj_symm hqu') hcq
    have hq_x : G.Adj x q := by
      rcases hcover q with h1 | h2 | h3 | h4
      · exact h1
      · exact (hq_na h2).elim
      · exact (hq_nb h3).elim
      · exact (hq_nc h4).elim
    let cyc : Fin 6 → V := ![u, p, x0, u', q, x1]
    have hcyc : ∀ i : Fin 6, G.Adj (cyc i) (cyc (i + 1)) := by
      intro i; fin_cases i
      · exact hup
      · exact G.adj_symm hx0p
      · exact hx0u'
      · exact G.adj_symm hqu'
      · exact hqx1
      · exact G.adj_symm hx1_u
    obtain ⟨t, ht⟩ := q108 h cyc hcyc
    rcases ht with ⟨htu, htx0, htq⟩ | ⟨htp, htu', htx1⟩
    · rcases hcover t with hxt | hat | hbt | hct
      · exact h.tri_free x q t hq_x (G.adj_symm htq) hxt
      · exact h.tri_free a x0 t hx0_a (G.adj_symm htx0) hat
      · exact h.tri_free b u t hbu (G.adj_symm htu) hbt
      · exact h.tri_free c u t hcu (G.adj_symm htu) hct
    · rcases hcover t with hxt | hat | hbt | hct
      · exact h.tri_free x p t hxp (G.adj_symm htp) hxt
      · exact h.tri_free a x1 t hx1_a (G.adj_symm htx1) hat
      · exact h.tri_free b u' t hbu' (G.adj_symm htu') hbt
      · exact h.tri_free c u' t hcu' (G.adj_symm htu') hct
  refine ⟨u, huU, hclaim4, ?_⟩
  intro x0 hax0 hnbx0 hncx0
  by_contra hnux0
  have hx0_notR : ¬ ((G.Adj a x0 ∧ G.Adj b x0) ∨ (G.Adj a x0 ∧ G.Adj c x0) ∨ (G.Adj b x0 ∧ G.Adj c x0)) := by
    tauto
  obtain ⟨u', hu'R, hx0u'⟩ := hR_max x0 hx0_notR
  have hu'_na : ¬ G.Adj a u' := fun hau' => h.tri_free a x0 u' hax0 hx0u' hau'
  have hu'_bc : G.Adj b u' ∧ G.Adj c u' := by
    rcases hu'R with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact (hu'_na h1).elim
    · exact (hu'_na h1).elim
    · exact ⟨h1, h2⟩
  have hu'_nex : u' ≠ x := fun heq => hu'_na (heq ▸ G.adj_symm hxa)
  have hu'U : u' ∈ U := Finset.mem_erase.mpr ⟨hu'_nex, Finset.mem_inter.mpr
    ⟨(G.mem_neighborFinset b u').mpr hu'_bc.1, (G.mem_neighborFinset c u').mpr hu'_bc.2⟩⟩
  have hux0_ne : u ≠ x0 := fun heq => hnbx0 (heq ▸ hbu)
  obtain ⟨p, hpu, hpx0⟩ := h.max_tri_free u x0 hux0_ne hnux0
  have hp_na : ¬ G.Adj a p := fun hap => h.tri_free a x0 p hax0 (G.adj_symm hpx0) hap
  have hp_nb : ¬ G.Adj b p := fun hbp => h.tri_free b u p hbu (G.adj_symm hpu) hbp
  have hp_nc : ¬ G.Adj c p := fun hcp => h.tri_free c u p hcu (G.adj_symm hpu) hcp
  have hp_x : G.Adj x p := by
    rcases hcover p with h1 | h2 | h3 | h4
    · exact h1
    · exact (hp_na h2).elim
    · exact (hp_nb h3).elim
    · exact (hp_nc h4).elim
  have hu'p : G.Adj u' p := hclaim4 p hp_x (G.adj_symm hpu) u' hu'U
  exact h.tri_free p x0 u' hpx0 hx0u' (G.adj_symm hu'p)

private lemma q118 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) {x a b c u v y p : V}
    (hxa : G.Adj x a) (hxb : G.Adj x b)
    (hcover : ∀ q, G.Adj x q ∨ G.Adj a q ∨ G.Adj b q ∨ G.Adj c q)
    (hy_adj : ∀ r, G.Adj y r ↔
      (G.Adj a r ∧ G.Adj b r) ∨ (G.Adj a r ∧ G.Adj c r) ∨ (G.Adj b r ∧ G.Adj c r))
    (hbu : G.Adj b u) (hcu : G.Adj c u)
    (hav : G.Adj a v) (hcv : G.Adj c v)
    (hxp : G.Adj x p) (hnup : ¬ G.Adj u p) (hnvp : ¬ G.Adj v p) : False := by
  have hup_ne : u ≠ p := fun heq => h.tri_free x b u hxb hbu (heq ▸ hxp)
  have hvp_ne : v ≠ p := fun heq => h.tri_free x a v hxa hav (heq ▸ hxp)
  obtain ⟨x0, hx0u, hx0p⟩ := h.max_tri_free u p hup_ne hnup
  obtain ⟨y0, hy0v, hy0p⟩ := h.max_tri_free v p hvp_ne hnvp
  have hx0_a : G.Adj a x0 := by
    rcases hcover x0 with h1 | h2 | h3 | h4
    · exact (h.tri_free x p x0 hxp (G.adj_symm hx0p) h1).elim
    · exact h2
    · exact (h.tri_free b u x0 hbu (G.adj_symm hx0u) h3).elim
    · exact (h.tri_free c u x0 hcu (G.adj_symm hx0u) h4).elim
  have hy0_b : G.Adj b y0 := by
    rcases hcover y0 with h1 | h2 | h3 | h4
    · exact (h.tri_free x p y0 hxp (G.adj_symm hy0p) h1).elim
    · exact (h.tri_free a v y0 hav (G.adj_symm hy0v) h2).elim
    · exact h3
    · exact (h.tri_free c v y0 hcv (G.adj_symm hy0v) h4).elim
  have hyu : G.Adj y u := (hy_adj u).mpr (Or.inr (Or.inr ⟨hbu, hcu⟩))
  have hyv : G.Adj y v := (hy_adj v).mpr (Or.inr (Or.inl ⟨hav, hcv⟩))
  let cyc : Fin 6 → V := ![p, x0, u, y, v, y0]
  have hcyc : ∀ i : Fin 6, G.Adj (cyc i) (cyc (i + 1)) := by
    intro i; fin_cases i
    · exact G.adj_symm hx0p
    · exact hx0u
    · exact G.adj_symm hyu
    · exact hyv
    · exact G.adj_symm hy0v
    · exact hy0p
  obtain ⟨t, ht⟩ := q108 h cyc hcyc
  rcases ht with ⟨htp, htu, htv⟩ | ⟨htx0, hty, hty0⟩
  · rcases hcover t with hxt | hat | hbt | hct
    · exact h.tri_free x p t hxp (G.adj_symm htp) hxt
    · exact h.tri_free a v t hav (G.adj_symm htv) hat
    · exact h.tri_free b u t hbu (G.adj_symm htu) hbt
    · exact h.tri_free c u t hcu (G.adj_symm htu) hct
  · have htR := (hy_adj t).mp (G.adj_symm hty)
    rcases htR with ⟨hat, _⟩ | ⟨hat, _⟩ | ⟨hbt, _⟩
    · exact h.tri_free a x0 t hx0_a (G.adj_symm htx0) hat
    · exact h.tri_free a x0 t hx0_a (G.adj_symm htx0) hat
    · exact h.tri_free b y0 t hy0_b (G.adj_symm hty0) hbt

structure GlobalFourChrom {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → ℕ) (n N : ℕ) where
  x : V
  hx_min_m : ∀ p : V, m x ≤ m p
  hx_min_deg : ∀ p : V, m p = m x → G.degree x ≤ G.degree p
  a : V
  b : V
  c : V
  u : V
  v : V
  w : V
  oy : Option V
  A : Finset V
  B : Finset V
  C : Finset V
  X : Finset V
  Y : Finset V
  Z : Finset V
  U : Finset V
  Vset : Finset V
  W : Finset V
  haA : a ∈ A
  hbB : b ∈ B
  hcC : c ∈ C
  huU : u ∈ U
  hvV : v ∈ Vset
  hwW : w ∈ W
  hNx : G.neighborFinset x = A ∪ B ∪ C ∪ oy.toFinset
  hR : ∀ p : V, (p = x ∨ p ∈ U ∨ p ∈ Vset ∨ p ∈ W) ↔
    ((G.Adj a p ∧ G.Adj b p) ∨ (G.Adj a p ∧ G.Adj c p) ∨ (G.Adj b p ∧ G.Adj c p))
  hpart_disj : List.Pairwise Disjoint ([{x}, oy.toFinset, A, B, C, X, Y, Z, U, Vset, W] : List (Finset V))
  hpart_cover : ∀ p : V, p = x ∨ oy = some p ∨ p ∈ A ∨ p ∈ B ∨ p ∈ C ∨
    p ∈ X ∨ p ∈ Y ∨ p ∈ Z ∨ p ∈ U ∨ p ∈ Vset ∨ p ∈ W
  hy_dom : ∀ y : V, oy = some y → ∀ p : V, G.Adj y p ↔ p = x ∨ p ∈ U ∨ p ∈ Vset ∨ p ∈ W
  h_no_dom : oy = none → ∀ p : V, ¬ (G.Adj u p ∧ G.Adj v p ∧ G.Adj w p)
  h_a_X : ∀ p ∈ X, G.Adj a p
  h_b_Y : ∀ p ∈ Y, G.Adj b p
  h_c_Z : ∀ p ∈ Z, G.Adj c p
  h_u_X : ∀ p ∈ X, G.Adj u p
  h_v_Y : ∀ p ∈ Y, G.Adj v p
  h_w_Z : ∀ p ∈ Z, G.Adj w p
  hAV : ∀ p ∈ A, ∀ q ∈ Vset, G.Adj p q
  hAW : ∀ p ∈ A, ∀ q ∈ W, G.Adj p q
  hBU : ∀ p ∈ B, ∀ q ∈ U, G.Adj p q
  hBW : ∀ p ∈ B, ∀ q ∈ W, G.Adj p q
  hCU : ∀ p ∈ C, ∀ q ∈ U, G.Adj p q
  hCV : ∀ p ∈ C, ∀ q ∈ Vset, G.Adj p q
  h_no_edges :
    (∀ p ∈ A ∪ B ∪ C, ∀ q ∈ A ∪ B ∪ C, ¬ G.Adj p q) ∧
    (∀ p ∈ U ∪ Vset ∪ W, ∀ q ∈ U ∪ Vset ∪ W, ¬ G.Adj p q) ∧
    (∀ p ∈ X, ∀ q ∈ B ∪ Vset ∪ C ∪ W, ¬ G.Adj p q) ∧
    (∀ p ∈ Y, ∀ q ∈ A ∪ U ∪ C ∪ W, ¬ G.Adj p q) ∧
    (∀ p ∈ Z, ∀ q ∈ A ∪ U ∪ B ∪ Vset, ¬ G.Adj p q) ∧
    (∀ p ∈ X, ¬ G.Adj x p) ∧ (∀ p ∈ Y, ¬ G.Adj x p) ∧ (∀ p ∈ Z, ¬ G.Adj x p) ∧
    (∀ p ∈ U ∪ Vset ∪ W, ¬ G.Adj x p)
  h_mx_dom : ∀ y : V, oy = some y → m x = 3 * n - N ∧ m y = 3 * n - N
  h_mx_nodom : oy = none → m x = 6 * n - 2 * N
  hXYZ : MaxSimpleTripartite (G.induce (X ∪ Y ∪ Z : Set V))
    (Finset.univ.filter fun p => p.1 ∈ X)
    (Finset.univ.filter fun p => p.1 ∈ Y)
    (Finset.univ.filter fun p => p.1 ∈ Z)
  hAXU : MaxSimpleTripartite (G.induce (A ∪ X ∪ U : Set V))
    (Finset.univ.filter fun p => p.1 ∈ A)
    (Finset.univ.filter fun p => p.1 ∈ X)
    (Finset.univ.filter fun p => p.1 ∈ U)
  hBYV : MaxSimpleTripartite (G.induce (B ∪ Y ∪ Vset : Set V))
    (Finset.univ.filter fun p => p.1 ∈ B)
    (Finset.univ.filter fun p => p.1 ∈ Y)
    (Finset.univ.filter fun p => p.1 ∈ Vset)
  hCZW : MaxSimpleTripartite (G.induce (C ∪ Z ∪ W : Set V))
    (Finset.univ.filter fun p => p.1 ∈ C)
    (Finset.univ.filter fun p => p.1 ∈ Z)
    (Finset.univ.filter fun p => p.1 ∈ W)

private lemma q119 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (h4 : ¬ G.Colorable 3) {x : V}
    (hx_min_m : ∀ p : V, m x ≤ m p) :
    ∃ a b c : V,
      G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
      (∀ z, G.Adj a z → G.Adj b z → G.Adj c z → z = x) ∧
      ((G.neighborFinset b ∩ G.neighborFinset c).erase x).Nonempty ∧
      ((G.neighborFinset a ∩ G.neighborFinset c).erase x).Nonempty ∧
      ((G.neighborFinset a ∩ G.neighborFinset b).erase x).Nonempty := by
  classical
  let Sub : Finset (Finset V) :=
    (G.neighborFinset x).powerset.filter (fun T => ∀ z : V, (∀ y ∈ T, G.Adj z y) → z = x)
  have hNx_in_Sub : G.neighborFinset x ∈ Sub := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), ?_⟩
    intro z hz
    have hsub : G.neighborFinset x ⊆ G.neighborFinset z := fun y hy =>
      (G.mem_neighborFinset z y).mpr (hz y hy)
    exact (q112 h hsub).symm
  obtain ⟨T, hT_in, hT_min⟩ := Finset.exists_min_image Sub Finset.card ⟨G.neighborFinset x, hNx_in_Sub⟩
  have hTNx : T ⊆ G.neighborFinset x := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_in).1
  have hT_dom : ∀ z : V, (∀ y ∈ T, G.Adj z y) → z = x := (Finset.mem_filter.mp hT_in).2
  have hT_ne : T.Nonempty := by
    by_contra hTe
    rw [Finset.not_nonempty_iff_eq_empty] at hTe
    apply h4
    refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
    intro p q hpq
    have hp : p = x := hT_dom p (fun y hy => by rw [hTe] at hy; exact (Finset.notMem_empty _ hy).elim)
    have hq : q = x := hT_dom q (fun y hy => by rw [hTe] at hy; exact (Finset.notMem_empty _ hy).elim)
    exact (G.ne_of_adj hpq (hp.trans hq.symm)).elim
  have hT_le3 : T.card ≤ 3 := by
    by_contra hgt
    have hge4 : 4 ≤ T.card := by omega
    obtain ⟨T4, hT4sub, hT4card⟩ := Finset.exists_subset_card_eq hge4
    let e : Fin 4 ≃ T4 := (Fintype.equivFinOfCardEq (by simp [hT4card])).symm
    let fa : Fin 4 → V := fun i => (e i).1
    have hfa_mem : ∀ i : Fin 4, fa i ∈ T := fun i => hT4sub (e i).2
    have hfa_inj : Function.Injective fa := fun i j hij => e.injective (Subtype.ext hij)
    have hfb_ex : ∀ i : Fin 4, ∃ z : V, z ≠ x ∧ ∀ y ∈ T.erase (fa i), G.Adj z y := by
      intro i
      by_contra hno
      push Not at hno
      have hmem : T.erase (fa i) ∈ Sub := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hTNx), ?_⟩
        intro z hz
        by_contra hzx
        obtain ⟨y, hy, hny⟩ := hno z hzx
        exact hny (hz y hy)
      have hle := hT_min (T.erase (fa i)) hmem
      have hlt := Finset.card_erase_lt_of_mem (hfa_mem i)
      omega
    choose fb hfb_ne hfb_adj using hfb_ex
    have hno_i : ∀ i : Fin 4, ¬ G.Adj (fa i) (fb i) := by
      intro i hadj
      have hzx : fb i = x := hT_dom (fb i) fun y hy => by
        by_cases hyi : y = fa i
        · exact hyi ▸ G.adj_symm hadj
        · exact hfb_adj i y (Finset.mem_erase.mpr ⟨hyi, hy⟩)
      exact hfb_ne i hzx
    have hab_ij : ∀ i j : Fin 4, i ≠ j → G.Adj (fa i) (fb j) := by
      intro i j hij
      exact G.adj_symm (hfb_adj j (fa i) (Finset.mem_erase.mpr ⟨fun heq => hij (hfa_inj heq), hfa_mem i⟩))
    exact q110 h fa fb hab_ij hno_i
  have hT_ne1 : T.card ≠ 1 := by
    intro h1
    obtain ⟨a0, hTa0⟩ := Finset.card_eq_one.mp h1
    have ha0x : G.Adj x a0 := (G.mem_neighborFinset x a0).mp (hTNx (hTa0 ▸ Finset.mem_singleton_self a0))
    have hNa0 : ∀ z, G.Adj z a0 → z = x := fun z hz =>
      hT_dom z fun y hy => by rw [hTa0, Finset.mem_singleton] at hy; exact hy ▸ hz
    apply h.nonbip
    refine ⟨SimpleGraph.Coloring.mk (fun p => if p = x then (0 : Fin 2) else 1) ?_⟩
    intro p q hpq
    by_cases hpx : p = x <;> by_cases hqx : q = x
    · exact (G.ne_of_adj hpq (hpx.trans hqx.symm)).elim
    · simp [hpx, hqx]
    · simp [hpx, hqx]
    · have hp_nx : G.Adj x p := by
        by_cases hpa : p = a0
        · exact hpa ▸ ha0x
        · by_cases hpadj : G.Adj p a0
          · exact (hpx (hNa0 p hpadj)).elim
          · obtain ⟨w, hwp, hwa⟩ := h.max_tri_free p a0 hpa hpadj
            exact (hNa0 w hwa) ▸ hwp
      have hq_nx : G.Adj x q := by
        by_cases hqa : q = a0
        · exact hqa ▸ ha0x
        · by_cases hqadj : G.Adj q a0
          · exact (hqx (hNa0 q hqadj)).elim
          · obtain ⟨w, hwq, hwa⟩ := h.max_tri_free q a0 hqa hqadj
            exact (hNa0 w hwa) ▸ hwq
      exact (h.tri_free x p q hp_nx hpq hq_nx).elim
  have hT_ne2 : T.card ≠ 2 := by
    intro h2
    obtain ⟨a0, b0, hab0_ne, hTab0⟩ := Finset.card_eq_two.mp h2
    have hxa0 : G.Adj x a0 := (G.mem_neighborFinset x a0).mp (hTNx (hTab0 ▸ by simp))
    have hxb0 : G.Adj x b0 := (G.mem_neighborFinset x b0).mp (hTNx (hTab0 ▸ by simp))
    have hinter2 : ∀ z, G.Adj z a0 → G.Adj z b0 → z = x := fun z hza hzb =>
      hT_dom z fun y hy => by
        rw [hTab0, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
    let Q := Finset.univ.filter (fun p : V => ¬ G.Adj x p ∧ ¬ G.Adj a0 p ∧ ¬ G.Adj b0 p)
    have hpt : ∀ p : V,
        (if p ∈ G.neighborFinset x then m p else 0) +
        (if p ∈ G.neighborFinset a0 then m p else 0) +
        (if p ∈ G.neighborFinset b0 then m p else 0) +
        (if p ∈ Q then m p else 0) =
        m p + (if p = x then m p else 0) := by
      intro p
      by_cases hpx : p = x
      · rcases hpx with rfl
        have h1 : p ∉ G.neighborFinset p := by simp [mem_neighborFinset]
        have h2 : p ∈ G.neighborFinset a0 := (G.mem_neighborFinset a0 p).mpr (G.adj_symm hxa0)
        have h3 : p ∈ G.neighborFinset b0 := (G.mem_neighborFinset b0 p).mpr (G.adj_symm hxb0)
        have h4 : p ∉ Q := by simp [Q, G.adj_symm hxa0]
        simp [h1, h2, h3, h4]
      · by_cases hx1 : G.Adj x p
        · have hna : ¬ G.Adj a0 p := fun hap => h.tri_free x a0 p hxa0 hap hx1
          have hnb : ¬ G.Adj b0 p := fun hbp => h.tri_free x b0 p hxb0 hbp hx1
          simp [mem_neighborFinset, Q, hpx, hx1, hna, hnb]
        · by_cases ha1 : G.Adj a0 p
          · have hnb : ¬ G.Adj b0 p := fun hbp => hpx (hinter2 p (G.adj_symm ha1) (G.adj_symm hbp))
            simp [mem_neighborFinset, Q, hpx, hx1, ha1, hnb]
          · by_cases hb1 : G.Adj b0 p <;> simp [mem_neighborFinset, Q, hpx, hx1, ha1, hb1]
    have hsum_eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun p _ => hpt p)
    simp only [Finset.sum_add_distrib, q113, h.reg_m, h.sum_m,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_eq
    have hQ_empty : Q = ∅ := by
      by_contra hQne
      obtain ⟨q, hqQ⟩ := Finset.nonempty_iff_ne_empty.mpr hQne
      have hle : m x ≤ ∑ p ∈ Q, m p :=
        (hx_min_m q).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hqQ)
      have := h.dense
      omega
    apply h4
    refine ⟨SimpleGraph.Coloring.mk
      (fun p => if G.Adj x p then (0 : Fin 3) else if G.Adj a0 p then 1 else 2) ?_⟩
    intro p q hpq
    have hcov : ∀ r : V, G.Adj x r ∨ G.Adj a0 r ∨ G.Adj b0 r := by
      intro r
      by_contra hno
      push Not at hno
      have hrQ : r ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hno⟩
      rw [hQ_empty] at hrQ
      exact Finset.notMem_empty r hrQ
    by_cases hxp : G.Adj x p <;> by_cases hxq : G.Adj x q
    · exact (h.tri_free x p q hxp hpq hxq).elim
    · simp [hxp, hxq]; split_ifs <;> decide
    · simp [hxp, hxq]; split_ifs <;> decide
    · by_cases hap : G.Adj a0 p <;> by_cases haq : G.Adj a0 q
      · exact (h.tri_free a0 p q hap hpq haq).elim
      · simp [hxp, hxq, hap, haq]
      · simp [hxp, hxq, hap, haq]
      · have hbp : G.Adj b0 p := by
          rcases hcov p with h1 | h2 | h3
          · exact (hxp h1).elim
          · exact (hap h2).elim
          · exact h3
        have hbq : G.Adj b0 q := by
          rcases hcov q with h1 | h2 | h3
          · exact (hxq h1).elim
          · exact (haq h2).elim
          · exact h3
        exact (h.tri_free b0 p q hbp hpq hbq).elim
  have hT_card3 : T.card = 3 := by
    have := Finset.card_pos.mpr hT_ne
    omega
  obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, hTabc⟩ := Finset.card_eq_three.mp hT_card3
  have hxa : G.Adj x a := (G.mem_neighborFinset x a).mp (hTNx (hTabc ▸ by simp))
  have hxb : G.Adj x b := (G.mem_neighborFinset x b).mp (hTNx (hTabc ▸ by simp))
  have hxc : G.Adj x c := (G.mem_neighborFinset x c).mp (hTNx (hTabc ▸ by simp))
  have hinter : ∀ z, G.Adj a z → G.Adj b z → G.Adj c z → z = x := fun z hza hzb hzc =>
    hT_dom z fun y hy => by
      rw [hTabc, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact G.adj_symm hza
      · exact G.adj_symm hzb
      · exact G.adj_symm hzc
  refine ⟨a, b, c, hxa, hxb, hxc, hinter, ?_, ?_, ?_⟩
  · by_contra hUe
    have hmem : T.erase a ∈ Sub := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hTNx), ?_⟩
      intro z hz
      by_contra hzx
      have hzb : G.Adj b z := G.adj_symm (hz b (Finset.mem_erase.mpr ⟨hab_ne.symm, hTabc ▸ by simp⟩))
      have hzc : G.Adj c z := G.adj_symm (hz c (Finset.mem_erase.mpr ⟨hac_ne.symm, hTabc ▸ by simp⟩))
      exact hUe ⟨z, Finset.mem_erase.mpr ⟨hzx, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset b z).mpr hzb, (G.mem_neighborFinset c z).mpr hzc⟩⟩⟩
    have hle := hT_min (T.erase a) hmem
    have hlt := Finset.card_erase_lt_of_mem (hTabc ▸ by simp : a ∈ T)
    omega
  · by_contra hVe
    have hmem : T.erase b ∈ Sub := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hTNx), ?_⟩
      intro z hz
      by_contra hzx
      have hza : G.Adj a z := G.adj_symm (hz a (Finset.mem_erase.mpr ⟨hab_ne, hTabc ▸ by simp⟩))
      have hzc : G.Adj c z := G.adj_symm (hz c (Finset.mem_erase.mpr ⟨hbc_ne.symm, hTabc ▸ by simp⟩))
      exact hVe ⟨z, Finset.mem_erase.mpr ⟨hzx, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset a z).mpr hza, (G.mem_neighborFinset c z).mpr hzc⟩⟩⟩
    have hle := hT_min (T.erase b) hmem
    have hlt := Finset.card_erase_lt_of_mem (hTabc ▸ by simp : b ∈ T)
    omega
  · by_contra hWe
    have hmem : T.erase c ∈ Sub := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hTNx), ?_⟩
      intro z hz
      by_contra hzx
      have hza : G.Adj a z := G.adj_symm (hz a (Finset.mem_erase.mpr ⟨hac_ne, hTabc ▸ by simp⟩))
      have hzb : G.Adj b z := G.adj_symm (hz b (Finset.mem_erase.mpr ⟨hbc_ne, hTabc ▸ by simp⟩))
      exact hWe ⟨z, Finset.mem_erase.mpr ⟨hzx, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset a z).mpr hza, (G.mem_neighborFinset b z).mpr hzb⟩⟩⟩
    have hle := hT_min (T.erase c) hmem
    have hlt := Finset.card_erase_lt_of_mem (hTabc ▸ by simp : c ∈ T)
    omega

private lemma q120 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) {x a b c : V}
    (hx_min_m : ∀ p : V, m x ≤ m p)
    (hxa : G.Adj x a) (hxb : G.Adj x b) (hxc : G.Adj x c)
    (hinter : ∀ z, G.Adj a z → G.Adj b z → G.Adj c z → z = x) :
    let R := Finset.univ.filter (fun p : V =>
      (G.Adj a p ∧ G.Adj b p) ∨ (G.Adj a p ∧ G.Adj c p) ∨ (G.Adj b p ∧ G.Adj c p))
    (∀ p ∈ R, ∀ q ∈ R, ¬ G.Adj p q) ∧
    (∑ p ∈ R, m p + m x + N = 4 * n) ∧
    (∀ p : V, G.Adj x p ∨ G.Adj a p ∨ G.Adj b p ∨ G.Adj c p) ∧
    (∀ p : V, p ∉ R → ∃ r ∈ R, G.Adj p r) := by
  classical
  dsimp only
  let R := Finset.univ.filter (fun p : V =>
    (G.Adj a p ∧ G.Adj b p) ∨ (G.Adj a p ∧ G.Adj c p) ∨ (G.Adj b p ∧ G.Adj c p))
  have hR_indep : ∀ p ∈ R, ∀ q ∈ R, ¬ G.Adj p q := by
    intro p hp q hq hpq
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    rcases hp with ⟨hpa, hpb⟩ | ⟨hpa, hpc⟩ | ⟨hpb, hpc⟩ <;>
      rcases hq with ⟨hqa, hqb⟩ | ⟨hqa, hqc⟩ | ⟨hqb, hqc⟩
    · exact h.tri_free a p q hpa hpq hqa
    · exact h.tri_free a p q hpa hpq hqa
    · exact h.tri_free b p q hpb hpq hqb
    · exact h.tri_free a p q hpa hpq hqa
    · exact h.tri_free a p q hpa hpq hqa
    · exact h.tri_free c p q hpc hpq hqc
    · exact h.tri_free b p q hpb hpq hqb
    · exact h.tri_free c p q hpc hpq hqc
    · exact h.tri_free b p q hpb hpq hqb
  have hmR_le : ∑ p ∈ R, m p ≤ n := q111 h R hR_indep
  let Q := Finset.univ.filter (fun p : V => ¬ G.Adj x p ∧ ¬ G.Adj a p ∧ ¬ G.Adj b p ∧ ¬ G.Adj c p)
  have hpt_claim2 : ∀ p : V,
      (if p ∈ G.neighborFinset x then m p else 0) +
      (if p ∈ G.neighborFinset a then m p else 0) +
      (if p ∈ G.neighborFinset b then m p else 0) +
      (if p ∈ G.neighborFinset c then m p else 0) +
      (if p ∈ Q then m p else 0) =
      m p + (if p ∈ R then m p else 0) + (if p = x then m p else 0) := by
    intro p
    by_cases hpx : p = x
    · rcases hpx with rfl
      have h1 : p ∉ G.neighborFinset p := by simp [mem_neighborFinset]
      have h2 : p ∈ G.neighborFinset a := (G.mem_neighborFinset a p).mpr (G.adj_symm hxa)
      have h3 : p ∈ G.neighborFinset b := (G.mem_neighborFinset b p).mpr (G.adj_symm hxb)
      have h4 : p ∈ G.neighborFinset c := (G.mem_neighborFinset c p).mpr (G.adj_symm hxc)
      have h5 : p ∉ Q := by simp [Q, G.adj_symm hxa]
      have h6 : p ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨G.adj_symm hxa, G.adj_symm hxb⟩⟩
      simp [h1, h2, h3, h4, h5, h6]
    · by_cases hxp : G.Adj x p
      · have hna : ¬ G.Adj a p := fun hap => h.tri_free x a p hxa hap hxp
        have hnb : ¬ G.Adj b p := fun hbp => h.tri_free x b p hxb hbp hxp
        have hnc : ¬ G.Adj c p := fun hcp => h.tri_free x c p hxc hcp hxp
        simp [mem_neighborFinset, Q, R, hpx, hxp, hna, hnb, hnc]
      · by_cases ha1 : G.Adj a p <;> by_cases hb1 : G.Adj b p <;> by_cases hc1 : G.Adj c p
        · exact (hpx (hinter p ha1 hb1 hc1)).elim
        · simp [mem_neighborFinset, Q, R, hpx, hxp, ha1, hb1, hc1]
        · simp [mem_neighborFinset, Q, R, hpx, hxp, ha1, hb1, hc1]
        · simp [mem_neighborFinset, Q, R, hpx, hxp, ha1, hb1, hc1]
        · simp [mem_neighborFinset, Q, R, hpx, hxp, ha1, hb1, hc1]
        · simp [mem_neighborFinset, Q, R, hpx, hxp, ha1, hb1, hc1]
        · simp [mem_neighborFinset, Q, R, hpx, hxp, ha1, hb1, hc1]
        · simp [mem_neighborFinset, Q, R, hpx, hxp, ha1, hb1, hc1]
  have hsum_claim2 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun p _ => hpt_claim2 p)
  simp only [Finset.sum_add_distrib, q113, h.reg_m, h.sum_m,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_claim2
  have hQ_empty : Q = ∅ := by
    by_contra hQne
    obtain ⟨q, hqQ⟩ := Finset.nonempty_iff_ne_empty.mpr hQne
    have hle : m x ≤ ∑ p ∈ Q, m p :=
      (hx_min_m q).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hqQ)
    have := h.dense
    omega
  have hclaim2 : ∑ p ∈ R, m p + m x + N = 4 * n := by
    rw [hQ_empty, Finset.sum_empty] at hsum_claim2
    omega
  have hcover4 : ∀ p : V, G.Adj x p ∨ G.Adj a p ∨ G.Adj b p ∨ G.Adj c p := by
    intro p
    by_contra hno
    push Not at hno
    have hpQ : p ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hno⟩
    rw [hQ_empty] at hpQ
    exact Finset.notMem_empty p hpQ
  have hR_max : ∀ p : V, p ∉ R → ∃ r ∈ R, G.Adj p r := by
    intro p hpR
    by_contra hno
    push Not at hno
    have hind : ∀ r1 ∈ insert p R, ∀ r2 ∈ insert p R, ¬ G.Adj r1 r2 := by
      intro r1 hr1 r2 hr2 h12
      simp only [Finset.mem_insert] at hr1 hr2
      rcases hr1 with rfl | hr1 <;> rcases hr2 with rfl | hr2
      · exact G.loopless.irrefl _ h12
      · exact hno r2 hr2 h12
      · exact hno r1 hr1 (G.adj_symm h12)
      · exact hR_indep r1 hr1 r2 hr2 h12
    have hle := q111 h (insert p R) hind
    rw [Finset.sum_insert hpR] at hle
    have hmp := hx_min_m p
    have := h.dense
    omega
  exact ⟨hR_indep, hclaim2, hcover4, hR_max⟩

private lemma q121 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) {x a b c u v w : V}
    (hx_min_m : ∀ p : V, m x ≤ m p)
    (hxa : G.Adj x a) (hxb : G.Adj x b)
    (hcover4 : ∀ p : V, G.Adj x p ∨ G.Adj a p ∨ G.Adj b p ∨ G.Adj c p)
    (hbu : G.Adj b u) (hcu : G.Adj c u)
    (hav : G.Adj a v) (hcv : G.Adj c v)
    (haw : G.Adj a w) (hbw : G.Adj b w)
    (hR_indep : ∀ p ∈ Finset.univ.filter (fun p : V =>
        (G.Adj a p ∧ G.Adj b p) ∨ (G.Adj a p ∧ G.Adj c p) ∨ (G.Adj b p ∧ G.Adj c p)),
      ∀ q ∈ Finset.univ.filter (fun p : V =>
        (G.Adj a p ∧ G.Adj b p) ∨ (G.Adj a p ∧ G.Adj c p) ∨ (G.Adj b p ∧ G.Adj c p)),
      ¬ G.Adj p q)
    (hclaim2 : ∑ p ∈ Finset.univ.filter (fun p : V =>
      (G.Adj a p ∧ G.Adj b p) ∨ (G.Adj a p ∧ G.Adj c p) ∨ (G.Adj b p ∧ G.Adj c p)), m p + m x + N = 4 * n)
    (hno3 : ∀ p : V, ¬ (G.Adj u p ∧ G.Adj v p ∧ G.Adj w p)) :
    G.neighborFinset x ⊆ Finset.univ.filter (fun p : V =>
      (G.Adj u p ∧ G.Adj v p) ∨ (G.Adj u p ∧ G.Adj w p) ∨ (G.Adj v p ∧ G.Adj w p)) := by
  classical
  let R := Finset.univ.filter (fun p : V =>
    (G.Adj a p ∧ G.Adj b p) ∨ (G.Adj a p ∧ G.Adj c p) ∨ (G.Adj b p ∧ G.Adj c p))
  let S := Finset.univ.filter (fun p : V =>
    (G.Adj u p ∧ G.Adj v p) ∨ (G.Adj u p ∧ G.Adj w p) ∨ (G.Adj v p ∧ G.Adj w p))
  let Q' := G.neighborFinset x \ S
  have huR : u ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨hbu, hcu⟩)⟩
  have hvR : v ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨hav, hcv⟩)⟩
  have hwR : w ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨haw, hbw⟩⟩
  have hpt7 : ∀ p : V,
      (if p ∈ R then m p else 0) +
      (if p ∈ G.neighborFinset u then m p else 0) +
      (if p ∈ G.neighborFinset v then m p else 0) +
      (if p ∈ G.neighborFinset w then m p else 0) +
      (if p ∈ Q' then m p else 0) ≤
      m p + (if p ∈ G.neighborFinset x then m p else 0) := by
    intro p
    by_cases hpR : p ∈ R
    · have hnu : p ∉ G.neighborFinset u := fun h1 => hR_indep u huR p hpR ((G.mem_neighborFinset u p).mp h1)
      have hnv : p ∉ G.neighborFinset v := fun h1 => hR_indep v hvR p hpR ((G.mem_neighborFinset v p).mp h1)
      have hnw : p ∉ G.neighborFinset w := fun h1 => hR_indep w hwR p hpR ((G.mem_neighborFinset w p).mp h1)
      have hnx : p ∉ G.neighborFinset x := by
        intro h1
        have hxp := (G.mem_neighborFinset x p).mp h1
        rcases (Finset.mem_filter.mp hpR).2 with ⟨hap, _⟩ | ⟨hap, _⟩ | ⟨hbp, _⟩
        · exact h.tri_free x a p hxa hap hxp
        · exact h.tri_free x a p hxa hap hxp
        · exact h.tri_free x b p hxb hbp hxp
      have hnq : p ∉ Q' := fun h1 => hnx (Finset.mem_sdiff.mp h1).1
      simp [hpR, hnu, hnv, hnw, hnx, hnq]
    · by_cases hxp : p ∈ G.neighborFinset x
      · by_cases hpS : p ∈ S
        · have hnq : p ∉ Q' := fun h1 => (Finset.mem_sdiff.mp h1).2 hpS
          by_cases hu1 : G.Adj u p <;> by_cases hv1 : G.Adj v p <;> by_cases hw1 : G.Adj w p
          · exact (hno3 p ⟨hu1, hv1, hw1⟩).elim
          · simp [hpR, hxp, hnq, mem_neighborFinset, hu1, hv1, hw1]
          · simp [hpR, hxp, hnq, mem_neighborFinset, hu1, hv1, hw1]
          · simp [hpR, hxp, hnq, mem_neighborFinset, hu1, hv1, hw1]
          · simp [hpR, hxp, hnq, mem_neighborFinset, hu1, hv1, hw1]
          · simp [hpR, hxp, hnq, mem_neighborFinset, hu1, hv1, hw1]
          · simp [hpR, hxp, hnq, mem_neighborFinset, hu1, hv1, hw1]
          · simp [hpR, hxp, hnq, mem_neighborFinset, hu1, hv1, hw1]
        · have hq : p ∈ Q' := Finset.mem_sdiff.mpr ⟨hxp, hpS⟩
          have hnot2 : ¬ ((G.Adj u p ∧ G.Adj v p) ∨ (G.Adj u p ∧ G.Adj w p) ∨ (G.Adj v p ∧ G.Adj w p)) := by
            simpa [S] using hpS
          by_cases hu1 : G.Adj u p <;> by_cases hv1 : G.Adj v p <;> by_cases hw1 : G.Adj w p
          · exact (hnot2 (Or.inl ⟨hu1, hv1⟩)).elim
          · exact (hnot2 (Or.inl ⟨hu1, hv1⟩)).elim
          · exact (hnot2 (Or.inr (Or.inl ⟨hu1, hw1⟩))).elim
          · simp [hpR, hxp, hq, mem_neighborFinset, hu1, hv1, hw1]
          · exact (hnot2 (Or.inr (Or.inr ⟨hv1, hw1⟩))).elim
          · simp [hpR, hxp, hq, mem_neighborFinset, hu1, hv1, hw1]
          · simp [hpR, hxp, hq, mem_neighborFinset, hu1, hv1, hw1]
          · simp [hpR, hxp, hq, mem_neighborFinset, hu1, hv1, hw1]
      · have hnq : p ∉ Q' := fun h1 => hxp (Finset.mem_sdiff.mp h1).1
        have hxp' : ¬ G.Adj x p := fun h1 => hxp ((G.mem_neighborFinset x p).mpr h1)
        rcases hcover4 p with h1 | hap | hbp | hcp
        · exact (hxp' h1).elim
        · have hnv : ¬ G.Adj v p := fun h1 => h.tri_free a v p hav h1 hap
          have hnw : ¬ G.Adj w p := fun h1 => h.tri_free a w p haw h1 hap
          by_cases hu1 : G.Adj u p <;> simp [hpR, hxp, hnq, mem_neighborFinset, hu1, hnv, hnw]
        · have hnu : ¬ G.Adj u p := fun h1 => h.tri_free b u p hbu h1 hbp
          have hnw : ¬ G.Adj w p := fun h1 => h.tri_free b w p hbw h1 hbp
          by_cases hv1 : G.Adj v p <;> simp [hpR, hxp, hnq, mem_neighborFinset, hnu, hv1, hnw]
        · have hnu : ¬ G.Adj u p := fun h1 => h.tri_free c u p hcu h1 hcp
          have hnv : ¬ G.Adj v p := fun h1 => h.tri_free c v p hcv h1 hcp
          by_cases hw1 : G.Adj w p <;> simp [hpR, hxp, hnq, mem_neighborFinset, hnu, hnv, hw1]
  have hsum7 := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hpt7 p)
  simp only [Finset.sum_add_distrib, q113, h.reg_m, h.sum_m] at hsum7
  have hQ'_empty : Q' = ∅ := by
    by_contra hQ'ne
    obtain ⟨q, hqQ'⟩ := Finset.nonempty_iff_ne_empty.mpr hQ'ne
    have hle : m x ≤ ∑ p ∈ Q', m p :=
      (hx_min_m q).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hqQ')
    have hcl2 : ∑ p ∈ R, m p + m x + N = 4 * n := by
      have hReq : R = Finset.univ.filter (fun p : V =>
          (G.Adj a p ∧ G.Adj b p) ∨ (G.Adj a p ∧ G.Adj c p) ∨ (G.Adj b p ∧ G.Adj c p)) := by
        ext p; simp [R]
      rw [hReq]; exact hclaim2
    have := h.dense
    omega
  exact Finset.sdiff_eq_empty_iff_subset.mp hQ'_empty

theorem q122 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → ℕ) (n N : ℕ)
    (h : RegGood G m n N) (h4 : ¬ G.Colorable 3) :
    Nonempty (GlobalFourChrom G m n N) := by
  classical
  have hVne : (Finset.univ : Finset V).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply h4
    refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
    intro u _ _
    have : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
    rw [hempty] at this
    exact (Finset.notMem_empty u this).elim
  -- Step 0: choose x minimizing m, then degree
  obtain ⟨x0, _, hx0_min⟩ := Finset.exists_min_image Finset.univ m hVne
  let MinM := Finset.univ.filter (fun p : V => m p = m x0)
  have hMinM_ne : MinM.Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨x, hx_in, hx_deg⟩ := Finset.exists_min_image MinM (fun v => G.degree v) hMinM_ne
  have hx_eq : m x = m x0 := (Finset.mem_filter.mp hx_in).2
  have hx_min_m : ∀ p : V, m x ≤ m p := fun p => hx_eq ▸ hx0_min p (Finset.mem_univ p)
  have hx_min_deg : ∀ p : V, m p = m x → G.degree x ≤ G.degree p := fun p hp =>
    hx_deg p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp.trans hx_eq⟩)
  -- Step 1: Claim 1
  obtain ⟨a, b, c, hxa, hxb, hxc, hinter, hU_ne, hV_ne, hW_ne⟩ :=
    q119 h h4 hx_min_m
  -- Step 2: Claim 2 and 3
  let U := (G.neighborFinset b ∩ G.neighborFinset c).erase x
  let Vset := (G.neighborFinset a ∩ G.neighborFinset c).erase x
  let W := (G.neighborFinset a ∩ G.neighborFinset b).erase x
  let R := Finset.univ.filter (fun p : V =>
    (G.Adj a p ∧ G.Adj b p) ∨ (G.Adj a p ∧ G.Adj c p) ∨ (G.Adj b p ∧ G.Adj c p))
  have hR_iff : ∀ p : V, p ∈ R ↔ (p = x ∨ p ∈ U ∨ p ∈ Vset ∨ p ∈ W) := by
    intro p
    simp only [R, U, Vset, W, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Finset.mem_inter, mem_neighborFinset]
    constructor
    · intro hp
      by_cases hpx : p = x
      · exact Or.inl hpx
      · rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr (Or.inr ⟨hpx, h1, h2⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hpx, h1, h2⟩))
        · exact Or.inr (Or.inl ⟨hpx, h1, h2⟩)
    · rintro (rfl | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩)
      · exact Or.inl ⟨G.adj_symm hxa, G.adj_symm hxb⟩
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, h2⟩
  obtain ⟨hR_indep, hclaim2, hcover4, hR_max⟩ := q120 h hx_min_m hxa hxb hxc hinter
  have hR_indep' : ∀ p ∈ R, ∀ q ∈ R, ¬ G.Adj p q := by
    intro p hp q hq
    exact hR_indep p (by simpa [R] using hp) q (by simpa [R] using hq)
  have hclaim2' : ∑ p ∈ R, m p + m x + N = 4 * n := by
    have hReq : R = Finset.univ.filter (fun p : V =>
        (G.Adj a p ∧ G.Adj b p) ∨ (G.Adj a p ∧ G.Adj c p) ∨ (G.Adj b p ∧ G.Adj c p)) := by
      ext p; simp [R]
    rw [hReq]; exact hclaim2
  have hR_max_prop : ∀ p,
      ¬ ((G.Adj a p ∧ G.Adj b p) ∨ (G.Adj a p ∧ G.Adj c p) ∨ (G.Adj b p ∧ G.Adj c p)) →
      ∃ r, ((G.Adj a r ∧ G.Adj b r) ∨ (G.Adj a r ∧ G.Adj c r) ∨ (G.Adj b r ∧ G.Adj c r)) ∧
        G.Adj p r := by
    intro p hp
    have hpR : p ∉ Finset.univ.filter (fun p : V =>
        (G.Adj a p ∧ G.Adj b p) ∨ (G.Adj a p ∧ G.Adj c p) ∨ (G.Adj b p ∧ G.Adj c p)) := by
      simp [hp]
    obtain ⟨r, hrR, hpr⟩ := hR_max p hpR
    exact ⟨r, (Finset.mem_filter.mp hrR).2, hpr⟩
  -- Step 3: Claims 4 and 5 for u, v, w
  let X := Finset.univ.filter (fun p : V => G.Adj a p ∧ ¬ G.Adj b p ∧ ¬ G.Adj c p)
  let Y := Finset.univ.filter (fun p : V => G.Adj b p ∧ ¬ G.Adj a p ∧ ¬ G.Adj c p)
  let Z := Finset.univ.filter (fun p : V => G.Adj c p ∧ ¬ G.Adj a p ∧ ¬ G.Adj b p)
  obtain ⟨u, huU, hcl4_u, hcl5_u⟩ :=
    q117 h hxa hxb hxc hinter hcover4 hR_max_prop hU_ne
  obtain ⟨v, hvV, hcl4_v, hcl5_v⟩ :=
    q117 h hxb hxa hxc
      (fun p h1 h2 h3 => hinter p h2 h1 h3)
      (fun p => match hcover4 p with
        | Or.inl h1 => Or.inl h1
        | Or.inr (Or.inl h2) => Or.inr (Or.inr (Or.inl h2))
        | Or.inr (Or.inr (Or.inl h3)) => Or.inr (Or.inl h3)
        | Or.inr (Or.inr (Or.inr h4)) => Or.inr (Or.inr (Or.inr h4)))
      (fun p hp => by
        have hp' : ¬ ((G.Adj a p ∧ G.Adj b p) ∨ (G.Adj a p ∧ G.Adj c p) ∨ (G.Adj b p ∧ G.Adj c p)) := by
          intro h1; apply hp
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
          · exact Or.inl ⟨hb, ha⟩
          · exact Or.inr (Or.inr ⟨ha, hc⟩)
          · exact Or.inr (Or.inl ⟨hb, hc⟩)
        obtain ⟨r, hr, hpr⟩ := hR_max_prop p hp'
        refine ⟨r, ?_, hpr⟩
        rcases hr with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
        · exact Or.inl ⟨hb, ha⟩
        · exact Or.inr (Or.inr ⟨ha, hc⟩)
        · exact Or.inr (Or.inl ⟨hb, hc⟩))
      hV_ne
  obtain ⟨w, hwW, hcl4_w, hcl5_w⟩ :=
    q117 h hxc hxa hxb
      (fun p h1 h2 h3 => hinter p h2 h3 h1)
      (fun p => match hcover4 p with
        | Or.inl h1 => Or.inl h1
        | Or.inr (Or.inl h2) => Or.inr (Or.inr (Or.inl h2))
        | Or.inr (Or.inr (Or.inl h3)) => Or.inr (Or.inr (Or.inr h3))
        | Or.inr (Or.inr (Or.inr h4)) => Or.inr (Or.inl h4))
      (fun p hp => by
        have hp' : ¬ ((G.Adj a p ∧ G.Adj b p) ∨ (G.Adj a p ∧ G.Adj c p) ∨ (G.Adj b p ∧ G.Adj c p)) := by
          intro h1; apply hp
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
          · exact Or.inr (Or.inr ⟨ha, hb⟩)
          · exact Or.inl ⟨hc, ha⟩
          · exact Or.inr (Or.inl ⟨hc, hb⟩)
        obtain ⟨r, hr, hpr⟩ := hR_max_prop p hp'
        refine ⟨r, ?_, hpr⟩
        rcases hr with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
        · exact Or.inr (Or.inr ⟨ha, hb⟩)
        · exact Or.inl ⟨hc, ha⟩
        · exact Or.inr (Or.inl ⟨hc, hb⟩))
      hW_ne
  have hU_props : ∀ r ∈ U, r ≠ x ∧ ¬ G.Adj a r ∧ G.Adj b r ∧ G.Adj c r := by
    intro r hr
    simp only [U, Finset.mem_erase, Finset.mem_inter, mem_neighborFinset] at hr
    exact ⟨hr.1, fun har => hr.1 (hinter r har hr.2.1 hr.2.2), hr.2.1, hr.2.2⟩
  have hV_props : ∀ r ∈ Vset, r ≠ x ∧ G.Adj a r ∧ ¬ G.Adj b r ∧ G.Adj c r := by
    intro r hr
    simp only [Vset, Finset.mem_erase, Finset.mem_inter, mem_neighborFinset] at hr
    exact ⟨hr.1, hr.2.1, fun hbr => hr.1 (hinter r hr.2.1 hbr hr.2.2), hr.2.2⟩
  have hW_props : ∀ r ∈ W, r ≠ x ∧ G.Adj a r ∧ G.Adj b r ∧ ¬ G.Adj c r := by
    intro r hr
    simp only [W, Finset.mem_erase, Finset.mem_inter, mem_neighborFinset] at hr
    exact ⟨hr.1, hr.2.1, hr.2.2, fun hcr => hr.1 (hinter r hr.2.1 hr.2.2 hcr)⟩
  have huU' : u ∈ U := huU
  have hvV' : v ∈ Vset := hvV
  have hwW' : w ∈ W := hwW
  have ⟨hux_ne, hnau, hbu, hcu⟩ := hU_props u huU'
  have ⟨hvx_ne, hav, hnbv, hcv⟩ := hV_props v hvV'
  have ⟨hwx_ne, haw, hbw, hncw⟩ := hW_props w hwW'
  have h_u_X : ∀ p ∈ X, G.Adj u p := fun p hp => by
    have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hp).2
    exact hcl5_u p h1 h2 h3
  have h_v_Y : ∀ p ∈ Y, G.Adj v p := fun p hp => by
    have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hp).2
    exact hcl5_v p h1 h2 h3
  have h_w_Z : ∀ p ∈ Z, G.Adj w p := fun p hp => by
    have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hp).2
    exact hcl5_w p h1 h2 h3
  -- Step 4: Claim 6 - Ydom = Nu ∩ Nv ∩ Nw has card ≤ 1, every element dominates R exactly
  let Ydom := G.neighborFinset u ∩ G.neighborFinset v ∩ G.neighborFinset w
  have hYdom_spec : ∀ y ∈ Ydom, G.Adj x y ∧ ∀ p : V, G.Adj y p ↔ p ∈ R := by
    intro y hy
    simp only [Ydom, Finset.mem_inter, mem_neighborFinset] at hy
    obtain ⟨⟨huy, hvy⟩, hwy⟩ := hy
    have hxy : G.Adj x y := by
      rcases hcover4 y with h1 | h2 | h3 | h4
      · exact h1
      · exact (h.tri_free a v y hav hvy h2).elim
      · exact (h.tri_free b u y hbu huy h3).elim
      · exact (h.tri_free c u y hcu huy h4).elim
    refine ⟨hxy, fun p => ?_⟩
    constructor
    · intro hyp
      by_contra hpR
      have hnot_x : ¬ G.Adj x p := fun hxp => h.tri_free x y p hxy hyp hxp
      rcases hcover4 p with h1 | h2 | h3 | h4
      · exact hnot_x h1
      · have hpX : p ∈ X := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, ?_, ?_⟩
          · intro hbp; exact hpR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨h2, hbp⟩⟩)
          · intro hcp; exact hpR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨h2, hcp⟩)⟩)
        exact h.tri_free u y p huy hyp (h_u_X p hpX)
      · have hpY : p ∈ Y := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, ?_, ?_⟩
          · intro hap; exact hpR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hap, h3⟩⟩)
          · intro hcp; exact hpR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨h3, hcp⟩)⟩)
        exact h.tri_free v y p hvy hyp (h_v_Y p hpY)
      · have hpZ : p ∈ Z := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4, ?_, ?_⟩
          · intro hap; exact hpR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨hap, h4⟩)⟩)
          · intro hbp; exact hpR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨hbp, h4⟩)⟩)
        exact h.tri_free w y p hwy hyp (h_w_Z p hpZ)
    · intro hpR
      rcases (hR_iff p).mp hpR with rfl | hpU | hpV | hpW
      · exact G.adj_symm hxy
      · exact G.adj_symm (hcl4_u y hxy huy p hpU)
      · exact G.adj_symm (hcl4_v y hxy hvy p hpV)
      · exact G.adj_symm (hcl4_w y hxy hwy p hpW)
  have hYdom_uniq : ∀ y1 ∈ Ydom, ∀ y2 ∈ Ydom, y1 = y2 := by
    intro y1 hy1 y2 hy2
    apply h.twin_free
    intro p
    rw [(hYdom_spec y1 hy1).2 p, (hYdom_spec y2 hy2).2 p]
  let oy : Option V := if hne : Ydom.Nonempty then some hne.choose else none
  have hoy_iff : ∀ y : V, oy = some y ↔ y ∈ Ydom := by
    intro y
    dsimp only [oy]
    split_ifs with hne
    · simp only [Option.some.injEq]
      exact ⟨fun heq => heq ▸ hne.choose_spec, fun hy => hYdom_uniq hne.choose hne.choose_spec y hy⟩
    · simp only [false_iff]
      intro hy; exact hne ⟨y, hy⟩
  have hoy_none : oy = none → ∀ p : V, ¬ (G.Adj u p ∧ G.Adj v p ∧ G.Adj w p) := by
    intro hnone p ⟨hup, hvp, hwp⟩
    have hpY : p ∈ Ydom := by simp [Ydom, mem_neighborFinset, hup, hvp, hwp]
    have hsome : oy = some p := (hoy_iff p).mpr hpY
    rw [hnone] at hsome
    cases hsome
  have hoy_dom : ∀ y : V, oy = some y → ∀ p : V, G.Adj y p ↔ p = x ∨ p ∈ U ∨ p ∈ Vset ∨ p ∈ W := by
    intro y hy p
    rw [(hYdom_spec y ((hoy_iff y).mp hy)).2 p, hR_iff p]
  have hoy_sub_Nx : oy.toFinset ⊆ G.neighborFinset x := by
    intro y hy
    have hsome : oy = some y := Option.mem_toFinset.mp hy
    exact (G.mem_neighborFinset x y).mpr (hYdom_spec y ((hoy_iff y).mp hsome)).1
  -- Step 5: Claim 7 - every p ∈ Nx is adjacent to at least two of u, v, w
  let S := Finset.univ.filter (fun p : V =>
    (G.Adj u p ∧ G.Adj v p) ∨ (G.Adj u p ∧ G.Adj w p) ∨ (G.Adj v p ∧ G.Adj w p))
  have hNx_sub_S : G.neighborFinset x ⊆ S := by
    cases hoy_case : oy with
    | none =>
      exact q121 h hx_min_m hxa hxb hcover4 hbu hcu hav hcv haw hbw
        hR_indep hclaim2 (hoy_none hoy_case)
    | some y =>
      have hy_adj : ∀ r, G.Adj y r ↔
          (G.Adj a r ∧ G.Adj b r) ∨ (G.Adj a r ∧ G.Adj c r) ∨ (G.Adj b r ∧ G.Adj c r) := fun r => by
        rw [(hYdom_spec y ((hoy_iff y).mp hoy_case)).2 r]
        simp [R]
      intro p hp
      have hxp : G.Adj x p := (G.mem_neighborFinset x p).mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
      by_contra hnot
      push Not at hnot
      by_cases hup : G.Adj u p
      · have hnvp : ¬ G.Adj v p := fun hvp => hnot.1 hup hvp
        have hnwp : ¬ G.Adj w p := fun hwp => hnot.2.1 hup hwp
        exact q118 h hxb hxc
          (fun q => match hcover4 q with
            | Or.inl h1 => Or.inl h1
            | Or.inr (Or.inl h2) => Or.inr (Or.inr (Or.inr h2))
            | Or.inr (Or.inr (Or.inl h3)) => Or.inr (Or.inl h3)
            | Or.inr (Or.inr (Or.inr h4)) => Or.inr (Or.inr (Or.inl h4)))
          (fun r => by
            rw [hy_adj r]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact Or.inr (Or.inl ⟨h2, h1⟩)
              · exact Or.inr (Or.inr ⟨h2, h1⟩)
              · exact Or.inl ⟨h1, h2⟩
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact Or.inr (Or.inr ⟨h1, h2⟩)
              · exact Or.inl ⟨h2, h1⟩
              · exact Or.inr (Or.inl ⟨h2, h1⟩))
          hcv hav hbw haw hxp hnvp hnwp
      · by_cases hvp : G.Adj v p
        · have hnwp : ¬ G.Adj w p := fun hwp => hnot.2.2 hvp hwp
          exact q118 h hxa hxc
            (fun q => match hcover4 q with
              | Or.inl h1 => Or.inl h1
              | Or.inr (Or.inl h2) => Or.inr (Or.inl h2)
              | Or.inr (Or.inr (Or.inl h3)) => Or.inr (Or.inr (Or.inr h3))
              | Or.inr (Or.inr (Or.inr h4)) => Or.inr (Or.inr (Or.inl h4)))
            (fun r => by
              rw [hy_adj r]
              constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact Or.inr (Or.inl ⟨h1, h2⟩)
                · exact Or.inl ⟨h1, h2⟩
                · exact Or.inr (Or.inr ⟨h2, h1⟩)
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact Or.inr (Or.inl ⟨h1, h2⟩)
                · exact Or.inl ⟨h1, h2⟩
                · exact Or.inr (Or.inr ⟨h2, h1⟩))
            hcu hbu haw hbw hxp hup hnwp
        · exact q118 h hxa hxb hcover4 hy_adj hbu hcu hav hcv hxp hup hvp
  -- Step 6: Define A, B, C and establish exact partition, Claims 8, 9, 10
  let A := (G.neighborFinset x \ oy.toFinset).filter (fun p => G.Adj v p ∧ G.Adj w p)
  let B := (G.neighborFinset x \ oy.toFinset).filter (fun p => G.Adj u p ∧ G.Adj w p)
  let C := (G.neighborFinset x \ oy.toFinset).filter (fun p => G.Adj u p ∧ G.Adj v p)
  have hA_props : ∀ p ∈ A, G.Adj x p ∧ ¬ G.Adj u p ∧ G.Adj v p ∧ G.Adj w p := by
    intro p hp
    simp only [A, Finset.mem_filter, Finset.mem_sdiff, mem_neighborFinset] at hp
    refine ⟨hp.1.1, ?_, hp.2.1, hp.2.2⟩
    intro hup
    have hpY : p ∈ Ydom := by simp [Ydom, mem_neighborFinset, hup, hp.2.1, hp.2.2]
    exact hp.1.2 (Option.mem_toFinset.mpr ((hoy_iff p).mpr hpY))
  have hB_props : ∀ p ∈ B, G.Adj x p ∧ G.Adj u p ∧ ¬ G.Adj v p ∧ G.Adj w p := by
    intro p hp
    simp only [B, Finset.mem_filter, Finset.mem_sdiff, mem_neighborFinset] at hp
    refine ⟨hp.1.1, hp.2.1, ?_, hp.2.2⟩
    intro hvp
    have hpY : p ∈ Ydom := by simp [Ydom, mem_neighborFinset, hp.2.1, hvp, hp.2.2]
    exact hp.1.2 (Option.mem_toFinset.mpr ((hoy_iff p).mpr hpY))
  have hC_props : ∀ p ∈ C, G.Adj x p ∧ G.Adj u p ∧ G.Adj v p ∧ ¬ G.Adj w p := by
    intro p hp
    simp only [C, Finset.mem_filter, Finset.mem_sdiff, mem_neighborFinset] at hp
    refine ⟨hp.1.1, hp.2.1, hp.2.2, ?_⟩
    intro hwp
    have hpY : p ∈ Ydom := by simp [Ydom, mem_neighborFinset, hp.2.1, hp.2.2, hwp]
    exact hp.1.2 (Option.mem_toFinset.mpr ((hoy_iff p).mpr hpY))
  have haA : a ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x a).mpr hxa, ?_⟩,
      G.adj_symm hav, G.adj_symm haw⟩
    intro hay
    have haY : a ∈ Ydom := (hoy_iff a).mp (Option.mem_toFinset.mp hay)
    simp only [Ydom, Finset.mem_inter, mem_neighborFinset] at haY
    exact hnau (G.adj_symm haY.1.1)
  have hbB : b ∈ B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x b).mpr hxb, ?_⟩,
      G.adj_symm hbu, G.adj_symm hbw⟩
    intro hby
    have hbY : b ∈ Ydom := (hoy_iff b).mp (Option.mem_toFinset.mp hby)
    simp only [Ydom, Finset.mem_inter, mem_neighborFinset] at hbY
    exact hnbv (G.adj_symm hbY.1.2)
  have hcC : c ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x c).mpr hxc, ?_⟩,
      G.adj_symm hcu, G.adj_symm hcv⟩
    intro hcy
    have hcY : c ∈ Ydom := (hoy_iff c).mp (Option.mem_toFinset.mp hcy)
    simp only [Ydom, Finset.mem_inter, mem_neighborFinset] at hcY
    exact hncw (G.adj_symm hcY.2)
  have hNx_eq : G.neighborFinset x = A ∪ B ∪ C ∪ oy.toFinset := by
    ext p
    simp only [Finset.mem_union]
    constructor
    · intro hp
      by_cases hpy : p ∈ oy.toFinset
      · exact Or.inr hpy
      · have hpS := (Finset.mem_filter.mp (hNx_sub_S hp)).2
        have hsd : p ∈ G.neighborFinset x \ oy.toFinset := Finset.mem_sdiff.mpr ⟨hp, hpy⟩
        rcases hpS with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hsd, h1, h2⟩))
        · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hsd, h1, h2⟩)))
        · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hsd, h1, h2⟩)))
    · rintro (((hpA | hpB) | hpC) | hpy)
      · exact (G.mem_neighborFinset x p).mpr (hA_props p hpA).1
      · exact (G.mem_neighborFinset x p).mpr (hB_props p hpB).1
      · exact (G.mem_neighborFinset x p).mpr (hC_props p hpC).1
      · exact hoy_sub_Nx hpy
  -- Tagging for pairwise disjointness of all 11 parts
  let tag : V → Fin 11 := fun p =>
    if p = x then 0
    else if G.Adj x p then
      if G.Adj u p ∧ G.Adj v p ∧ G.Adj w p then 1
      else if G.Adj v p ∧ G.Adj w p then 2
      else if G.Adj u p ∧ G.Adj w p then 3
      else 4
    else if G.Adj a p then
      if G.Adj b p then 10
      else if G.Adj c p then 9
      else 5
    else if G.Adj b p then
      if G.Adj c p then 8
      else 6
    else 7
  have hpart_disj : List.Pairwise Disjoint
      ([{x}, oy.toFinset, A, B, C, X, Y, Z, U, Vset, W] : List (Finset V)) := by
    let L : List (Fin 11 × Finset V) :=
      [(0, {x}), (1, oy.toFinset), (2, A), (3, B), (4, C),
       (5, X), (6, Y), (7, Z), (8, U), (9, Vset), (10, W)]
    change (L.map Prod.snd).Pairwise Disjoint
    apply q114 tag L (by
      show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).Nodup
      decide)
    intro pair hpair p hp
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Finset.mem_singleton.mp hp]; simp [tag]
    · have hpY := (hoy_iff p).mp (Option.mem_toFinset.mp hp)
      have hxp := (hYdom_spec p hpY).1
      have hne : p ≠ x := (G.ne_of_adj hxp).symm
      simp only [Ydom, Finset.mem_inter, mem_neighborFinset] at hpY
      simp [tag, hne, hxp, hpY.1.1, hpY.1.2, hpY.2]
    · have ⟨h1, h2, h3, h4⟩ := hA_props p hp
      have hne : p ≠ x := (G.ne_of_adj h1).symm
      simp [tag, hne, h1, h2, h3, h4]
    · have ⟨h1, h2, h3, h4⟩ := hB_props p hp
      have hne : p ≠ x := (G.ne_of_adj h1).symm
      simp [tag, hne, h1, h2, h3, h4]
    · have ⟨h1, h2, h3, h4⟩ := hC_props p hp
      have hne : p ≠ x := (G.ne_of_adj h1).symm
      simp [tag, hne, h1, h2, h3, h4]
    · have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hp).2
      have hne : p ≠ x := fun heq => h2 (heq ▸ G.adj_symm hxb)
      have hnx : ¬ G.Adj x p := fun hxp => h.tri_free x a p hxa h1 hxp
      simp [tag, hne, hnx, h1, h2, h3]
    · have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hp).2
      have hne : p ≠ x := fun heq => h2 (heq ▸ G.adj_symm hxa)
      have hnx : ¬ G.Adj x p := fun hxp => h.tri_free x b p hxb h1 hxp
      simp [tag, hne, hnx, h1, h2, h3]
    · have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hp).2
      have hne : p ≠ x := fun heq => h2 (heq ▸ G.adj_symm hxa)
      have hnx : ¬ G.Adj x p := fun hxp => h.tri_free x c p hxc h1 hxp
      simp [tag, hne, hnx, h2, h3]
    · have ⟨hne, h1, h2, h3⟩ := hU_props p hp
      have hnx : ¬ G.Adj x p := fun hxp => h.tri_free x b p hxb h2 hxp
      simp [tag, hne, hnx, h1, h2, h3]
    · have ⟨hne, h1, h2, h3⟩ := hV_props p hp
      have hnx : ¬ G.Adj x p := fun hxp => h.tri_free x a p hxa h1 hxp
      simp [tag, hne, hnx, h1, h2, h3]
    · have ⟨hne, h1, h2, _⟩ := hW_props p hp
      have hnx : ¬ G.Adj x p := fun hxp => h.tri_free x a p hxa h1 hxp
      simp [tag, hne, hnx, h1, h2]
  have hpart_cover : ∀ p : V, p = x ∨ oy = some p ∨ p ∈ A ∨ p ∈ B ∨ p ∈ C ∨
      p ∈ X ∨ p ∈ Y ∨ p ∈ Z ∨ p ∈ U ∨ p ∈ Vset ∨ p ∈ W := by
    intro p
    by_cases hpx : p = x
    · exact Or.inl hpx
    · by_cases hxp : G.Adj x p
      · have hpNx : p ∈ A ∪ B ∪ C ∪ oy.toFinset := by
          rw [← hNx_eq]; exact (G.mem_neighborFinset x p).mpr hxp
        simp only [Finset.mem_union, Option.mem_toFinset] at hpNx
        rcases hpNx with ((hpA | hpB) | hpC) | hpy
        · exact Or.inr (Or.inr (Or.inl hpA))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hpB)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpC))))
        · exact Or.inr (Or.inl hpy)
      · by_cases hpR : p ∈ R
        · rcases (hR_iff p).mp hpR with rfl | hpU | hpV | hpW
          · exact (hpx rfl).elim
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpU))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpV)))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpW)))))))))
        · have hnotR : ¬ ((G.Adj a p ∧ G.Adj b p) ∨ (G.Adj a p ∧ G.Adj c p) ∨ (G.Adj b p ∧ G.Adj c p)) := by
            simpa [R] using hpR
          rcases hcover4 p with h1 | hap | hbp | hcp
          · exact (hxp h1).elim
          · have hpX : p ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hap,
              fun hbp => hnotR (Or.inl ⟨hap, hbp⟩), fun hcp => hnotR (Or.inr (Or.inl ⟨hap, hcp⟩))⟩
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpX)))))
          · have hpY : p ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbp,
              fun hap => hnotR (Or.inl ⟨hap, hbp⟩), fun hcp => hnotR (Or.inr (Or.inr ⟨hbp, hcp⟩))⟩
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpY))))))
          · have hpZ : p ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp,
              fun hap => hnotR (Or.inr (Or.inl ⟨hap, hcp⟩)), fun hbp => hnotR (Or.inr (Or.inr ⟨hbp, hcp⟩))⟩
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpZ)))))))
  -- Claim 9 (complete bipartite edges via Claim 4!)
  have hAV : ∀ p ∈ A, ∀ q ∈ Vset, G.Adj p q := fun p hp q hq =>
    G.adj_symm (hcl4_v p (hA_props p hp).1 (hA_props p hp).2.2.1 q hq)
  have hAW : ∀ p ∈ A, ∀ q ∈ W, G.Adj p q := fun p hp q hq =>
    G.adj_symm (hcl4_w p (hA_props p hp).1 (hA_props p hp).2.2.2 q hq)
  have hBU : ∀ p ∈ B, ∀ q ∈ U, G.Adj p q := fun p hp q hq =>
    G.adj_symm (hcl4_u p (hB_props p hp).1 (hB_props p hp).2.1 q hq)
  have hBW : ∀ p ∈ B, ∀ q ∈ W, G.Adj p q := fun p hp q hq =>
    G.adj_symm (hcl4_w p (hB_props p hp).1 (hB_props p hp).2.2.2 q hq)
  have hCU : ∀ p ∈ C, ∀ q ∈ U, G.Adj p q := fun p hp q hq =>
    G.adj_symm (hcl4_u p (hC_props p hp).1 (hC_props p hp).2.1 q hq)
  have hCV : ∀ p ∈ C, ∀ q ∈ Vset, G.Adj p q := fun p hp q hq =>
    G.adj_symm (hcl4_v p (hC_props p hp).1 (hC_props p hp).2.2.1 q hq)
  -- Claim 8 (forbidden edges)
  have hABC_indep : ∀ p ∈ A ∪ B ∪ C, ∀ q ∈ A ∪ B ∪ C, ¬ G.Adj p q := by
    intro p hp q hq hpq
    have hxp : G.Adj x p := by
      simp only [Finset.mem_union] at hp
      rcases hp with (h1 | h1) | h1
      · exact (hA_props p h1).1
      · exact (hB_props p h1).1
      · exact (hC_props p h1).1
    have hxq : G.Adj x q := by
      simp only [Finset.mem_union] at hq
      rcases hq with (h1 | h1) | h1
      · exact (hA_props q h1).1
      · exact (hB_props q h1).1
      · exact (hC_props q h1).1
    exact h.tri_free x p q hxp hpq hxq
  have hUVW_indep : ∀ p ∈ U ∪ Vset ∪ W, ∀ q ∈ U ∪ Vset ∪ W, ¬ G.Adj p q := by
    intro p hp q hq hpq
    have hpR : p ∈ R := by
      rw [hR_iff]; simp only [Finset.mem_union] at hp
      rcases hp with (h1 | h1) | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h1))
    have hqR : q ∈ R := by
      rw [hR_iff]; simp only [Finset.mem_union] at hq
      rcases hq with (h1 | h1) | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h1))
    exact hR_indep p hpR q hqR hpq
  have hX_no : ∀ p ∈ X, ∀ q ∈ B ∪ Vset ∪ C ∪ W, ¬ G.Adj p q := by
    intro p hp q hq hpq
    have hap : G.Adj a p := (Finset.mem_filter.mp hp).2.1
    have hup : G.Adj u p := h_u_X p hp
    simp only [Finset.mem_union] at hq
    rcases hq with ((hqB | hqV) | hqC) | hqW
    · exact h.tri_free u p q hup hpq (hB_props q hqB).2.1
    · exact h.tri_free a p q hap hpq (hV_props q hqV).2.1
    · exact h.tri_free u p q hup hpq (hC_props q hqC).2.1
    · exact h.tri_free a p q hap hpq (hW_props q hqW).2.1
  have hY_no : ∀ p ∈ Y, ∀ q ∈ A ∪ U ∪ C ∪ W, ¬ G.Adj p q := by
    intro p hp q hq hpq
    have hbp : G.Adj b p := (Finset.mem_filter.mp hp).2.1
    have hvp : G.Adj v p := h_v_Y p hp
    simp only [Finset.mem_union] at hq
    rcases hq with ((hqA | hqU) | hqC) | hqW
    · exact h.tri_free v p q hvp hpq (hA_props q hqA).2.2.1
    · exact h.tri_free b p q hbp hpq (hU_props q hqU).2.2.1
    · exact h.tri_free v p q hvp hpq (hC_props q hqC).2.2.1
    · exact h.tri_free b p q hbp hpq (hW_props q hqW).2.2.1
  have hZ_no : ∀ p ∈ Z, ∀ q ∈ A ∪ U ∪ B ∪ Vset, ¬ G.Adj p q := by
    intro p hp q hq hpq
    have hcp : G.Adj c p := (Finset.mem_filter.mp hp).2.1
    have hwp : G.Adj w p := h_w_Z p hp
    simp only [Finset.mem_union] at hq
    rcases hq with ((hqA | hqU) | hqB) | hqV
    · exact h.tri_free w p q hwp hpq (hA_props q hqA).2.2.2
    · exact h.tri_free c p q hcp hpq (hU_props q hqU).2.2.2
    · exact h.tri_free w p q hwp hpq (hB_props q hqB).2.2.2
    · exact h.tri_free c p q hcp hpq (hV_props q hqV).2.2.2
  have hx_no_X : ∀ p ∈ X, ¬ G.Adj x p := fun p hp hxp =>
    h.tri_free x a p hxa (Finset.mem_filter.mp hp).2.1 hxp
  have hx_no_Y : ∀ p ∈ Y, ¬ G.Adj x p := fun p hp hxp =>
    h.tri_free x b p hxb (Finset.mem_filter.mp hp).2.1 hxp
  have hx_no_Z : ∀ p ∈ Z, ¬ G.Adj x p := fun p hp hxp =>
    h.tri_free x c p hxc (Finset.mem_filter.mp hp).2.1 hxp
  have hx_no_UVW : ∀ p ∈ U ∪ Vset ∪ W, ¬ G.Adj x p := by
    intro p hp hxp
    simp only [Finset.mem_union] at hp
    rcases hp with (h1 | h1) | h1
    · exact h.tri_free x b p hxb (hU_props p h1).2.2.1 hxp
    · exact h.tri_free x a p hxa (hV_props p h1).2.1 hxp
    · exact h.tri_free x a p hxa (hW_props p h1).2.1 hxp
  -- Claim 10: weight of x (and y)
  have hpt_claim10 : ∀ p : V,
      (if p ∈ G.neighborFinset a then m p else 0) +
      (if p ∈ G.neighborFinset b then m p else 0) +
      (if p ∈ G.neighborFinset c then m p else 0) +
      (if p ∈ G.neighborFinset u then m p else 0) +
      (if p ∈ G.neighborFinset v then m p else 0) +
      (if p ∈ G.neighborFinset w then m p else 0) =
      2 * m p + (if p = x then m p else 0) + (if p ∈ oy.toFinset then m p else 0) := by
    intro p
    rcases hpart_cover p with hpx | hpy | hpA | hpB | hpC | hpX | hpY | hpZ | hpU | hpV | hpW
    · subst p
      have hny : x ∉ oy.toFinset := fun hy => G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (hoy_sub_Nx hy))
      have hnu : ¬ G.Adj u x := fun h1 => hR_indep' u ((hR_iff u).mpr (Or.inr (Or.inl huU'))) x ((hR_iff x).mpr (Or.inl rfl)) h1
      have hnv : ¬ G.Adj v x := fun h1 => hR_indep' v ((hR_iff v).mpr (Or.inr (Or.inr (Or.inl hvV')))) x ((hR_iff x).mpr (Or.inl rfl)) h1
      have hnw : ¬ G.Adj w x := fun h1 => hR_indep' w ((hR_iff w).mpr (Or.inr (Or.inr (Or.inr hwW')))) x ((hR_iff x).mpr (Or.inl rfl)) h1
      simp [mem_neighborFinset, hny, G.adj_symm hxa, G.adj_symm hxb, G.adj_symm hxc, hnu, hnv, hnw]; omega
    · have hpY := (hoy_iff p).mp hpy
      have hxp := (hYdom_spec p hpY).1
      have hne : p ≠ x := (G.ne_of_adj hxp).symm
      have hna : ¬ G.Adj a p := fun h1 => h.tri_free x a p hxa h1 hxp
      have hnb : ¬ G.Adj b p := fun h1 => h.tri_free x b p hxb h1 hxp
      have hnc : ¬ G.Adj c p := fun h1 => h.tri_free x c p hxc h1 hxp
      simp only [Ydom, Finset.mem_inter, mem_neighborFinset] at hpY
      have hmem : p ∈ oy.toFinset := Option.mem_toFinset.mpr hpy
      simp [mem_neighborFinset, hne, hmem, hna, hnb, hnc, hpY.1.1, hpY.1.2, hpY.2]; omega
    · have ⟨hxp, hnu, hvp, hwp⟩ := hA_props p hpA
      have hne : p ≠ x := (G.ne_of_adj hxp).symm
      have hny : p ∉ oy.toFinset := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpA).1).2
      have hna : ¬ G.Adj a p := fun h1 => h.tri_free x a p hxa h1 hxp
      have hnb : ¬ G.Adj b p := fun h1 => h.tri_free x b p hxb h1 hxp
      have hnc : ¬ G.Adj c p := fun h1 => h.tri_free x c p hxc h1 hxp
      simp [mem_neighborFinset, hne, hny, hna, hnb, hnc, hnu, hvp, hwp]; omega
    · have ⟨hxp, hup, hnv, hwp⟩ := hB_props p hpB
      have hne : p ≠ x := (G.ne_of_adj hxp).symm
      have hny : p ∉ oy.toFinset := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpB).1).2
      have hna : ¬ G.Adj a p := fun h1 => h.tri_free x a p hxa h1 hxp
      have hnb : ¬ G.Adj b p := fun h1 => h.tri_free x b p hxb h1 hxp
      have hnc : ¬ G.Adj c p := fun h1 => h.tri_free x c p hxc h1 hxp
      simp [mem_neighborFinset, hne, hny, hna, hnb, hnc, hup, hnv, hwp]; omega
    · have ⟨hxp, hup, hvp, hnw⟩ := hC_props p hpC
      have hne : p ≠ x := (G.ne_of_adj hxp).symm
      have hny : p ∉ oy.toFinset := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpC).1).2
      have hna : ¬ G.Adj a p := fun h1 => h.tri_free x a p hxa h1 hxp
      have hnb : ¬ G.Adj b p := fun h1 => h.tri_free x b p hxb h1 hxp
      have hnc : ¬ G.Adj c p := fun h1 => h.tri_free x c p hxc h1 hxp
      simp [mem_neighborFinset, hne, hny, hna, hnb, hnc, hup, hvp, hnw]; omega
    · have ⟨hap, hnb, hnc⟩ := (Finset.mem_filter.mp hpX).2
      have hne : p ≠ x := fun heq => hnb (heq ▸ G.adj_symm hxb)
      have hny : p ∉ oy.toFinset := fun hy => hx_no_X p hpX ((G.mem_neighborFinset x p).mp (hoy_sub_Nx hy))
      have hup : G.Adj u p := h_u_X p hpX
      have hnv : ¬ G.Adj v p := fun h1 => hX_no p hpX v (by simp [hvV']) (G.adj_symm h1)
      have hnw : ¬ G.Adj w p := fun h1 => hX_no p hpX w (by simp [hwW']) (G.adj_symm h1)
      simp [mem_neighborFinset, hne, hny, hap, hnb, hnc, hup, hnv, hnw]; omega
    · have ⟨hbp, hna, hnc⟩ := (Finset.mem_filter.mp hpY).2
      have hne : p ≠ x := fun heq => hna (heq ▸ G.adj_symm hxa)
      have hny : p ∉ oy.toFinset := fun hy => hx_no_Y p hpY ((G.mem_neighborFinset x p).mp (hoy_sub_Nx hy))
      have hvp : G.Adj v p := h_v_Y p hpY
      have hnu : ¬ G.Adj u p := fun h1 => hY_no p hpY u (by simp [huU']) (G.adj_symm h1)
      have hnw : ¬ G.Adj w p := fun h1 => hY_no p hpY w (by simp [hwW']) (G.adj_symm h1)
      simp [mem_neighborFinset, hne, hny, hna, hbp, hnc, hnu, hvp, hnw]; omega
    · have ⟨hcp, hna, hnb⟩ := (Finset.mem_filter.mp hpZ).2
      have hne : p ≠ x := fun heq => hna (heq ▸ G.adj_symm hxa)
      have hny : p ∉ oy.toFinset := fun hy => hx_no_Z p hpZ ((G.mem_neighborFinset x p).mp (hoy_sub_Nx hy))
      have hwp : G.Adj w p := h_w_Z p hpZ
      have hnu : ¬ G.Adj u p := fun h1 => hZ_no p hpZ u (by simp [huU']) (G.adj_symm h1)
      have hnv : ¬ G.Adj v p := fun h1 => hZ_no p hpZ v (by simp [hvV']) (G.adj_symm h1)
      simp [mem_neighborFinset, hne, hny, hna, hnb, hcp, hnu, hnv, hwp]; omega
    · have ⟨hne, hna, hbp, hcp⟩ := hU_props p hpU
      have hny : p ∉ oy.toFinset := fun hy => hx_no_UVW p (by simp [hpU]) ((G.mem_neighborFinset x p).mp (hoy_sub_Nx hy))
      have hnu : ¬ G.Adj u p := hUVW_indep u (by simp [huU']) p (by simp [hpU])
      have hnv : ¬ G.Adj v p := hUVW_indep v (by simp [hvV']) p (by simp [hpU])
      have hnw : ¬ G.Adj w p := hUVW_indep w (by simp [hwW']) p (by simp [hpU])
      simp [mem_neighborFinset, hne, hny, hna, hbp, hcp, hnu, hnv, hnw]; omega
    · have ⟨hne, hap, hnb, hcp⟩ := hV_props p hpV
      have hny : p ∉ oy.toFinset := fun hy => hx_no_UVW p (by simp [hpV]) ((G.mem_neighborFinset x p).mp (hoy_sub_Nx hy))
      have hnu : ¬ G.Adj u p := hUVW_indep u (by simp [huU']) p (by simp [hpV])
      have hnv : ¬ G.Adj v p := hUVW_indep v (by simp [hvV']) p (by simp [hpV])
      have hnw : ¬ G.Adj w p := hUVW_indep w (by simp [hwW']) p (by simp [hpV])
      simp [mem_neighborFinset, hne, hny, hap, hnb, hcp, hnu, hnv, hnw]; omega
    · have ⟨hne, hap, hbp, hnc⟩ := hW_props p hpW
      have hny : p ∉ oy.toFinset := fun hy => hx_no_UVW p (by simp [hpW]) ((G.mem_neighborFinset x p).mp (hoy_sub_Nx hy))
      have hnu : ¬ G.Adj u p := hUVW_indep u (by simp [huU']) p (by simp [hpW])
      have hnv : ¬ G.Adj v p := hUVW_indep v (by simp [hvV']) p (by simp [hpW])
      have hnw : ¬ G.Adj w p := hUVW_indep w (by simp [hwW']) p (by simp [hpW])
      simp [mem_neighborFinset, hne, hny, hap, hbp, hnc, hnu, hnv, hnw]; omega
  have hsum10 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun p _ => hpt_claim10 p)
  simp only [Finset.sum_add_distrib, q113, h.reg_m, ← Finset.mul_sum, h.sum_m,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum10
  have h_mx_dom : ∀ y : V, oy = some y → m x = 3 * n - N ∧ m y = 3 * n - N := by
    intro y hy
    have hy_nb : G.neighborFinset y = R := by
      ext p; simp only [mem_neighborFinset]; exact (hYdom_spec y ((hoy_iff y).mp hy)).2 p
    have hmR_eq : ∑ p ∈ R, m p = n := by rw [← hy_nb]; exact h.reg_m y
    have hy_fin : oy.toFinset = {y} := by simp [hy]
    rw [hy_fin, Finset.sum_singleton] at hsum10
    omega
  have h_mx_nodom : oy = none → m x = 6 * n - 2 * N := by
    intro hnone
    have hy_fin : oy.toFinset = ∅ := by simp [hnone]
    rw [hy_fin, Finset.sum_empty] at hsum10
    omega
  -- Helper: no vertex in oy.toFinset is adjacent to A, B, C, X, Y, Z
  have hy_only_R : ∀ y : V, oy = some y → ∀ p : V, G.Adj y p → p ∈ R := fun y hy p hyp =>
    (hYdom_spec y ((hoy_iff y).mp hy)).2 p |>.mp hyp
  have hX_indep : ∀ p ∈ X, ∀ q ∈ X, ¬ G.Adj p q := fun p hp q hq hpq =>
    h.tri_free a p q (Finset.mem_filter.mp hp).2.1 hpq (Finset.mem_filter.mp hq).2.1
  have hY_indep : ∀ p ∈ Y, ∀ q ∈ Y, ¬ G.Adj p q := fun p hp q hq hpq =>
    h.tri_free b p q (Finset.mem_filter.mp hp).2.1 hpq (Finset.mem_filter.mp hq).2.1
  have hZ_indep : ∀ p ∈ Z, ∀ q ∈ Z, ¬ G.Adj p q := fun p hp q hq hpq =>
    h.tri_free c p q (Finset.mem_filter.mp hp).2.1 hpq (Finset.mem_filter.mp hq).2.1
  have hA_indep : ∀ p ∈ A, ∀ q ∈ A, ¬ G.Adj p q := fun p hp q hq =>
    hABC_indep p (by simp [hp]) q (by simp [hq])
  have hB_indep : ∀ p ∈ B, ∀ q ∈ B, ¬ G.Adj p q := fun p hp q hq =>
    hABC_indep p (by simp [hp]) q (by simp [hq])
  have hC_indep : ∀ p ∈ C, ∀ q ∈ C, ¬ G.Adj p q := fun p hp q hq =>
    hABC_indep p (by simp [hp]) q (by simp [hq])
  have hU_indep : ∀ p ∈ U, ∀ q ∈ U, ¬ G.Adj p q := fun p hp q hq =>
    hUVW_indep p (by simp [hp]) q (by simp [hq])
  have hV_indep : ∀ p ∈ Vset, ∀ q ∈ Vset, ¬ G.Adj p q := fun p hp q hq =>
    hUVW_indep p (by simp [hp]) q (by simp [hq])
  have hW_indep : ∀ p ∈ W, ∀ q ∈ W, ¬ G.Adj p q := fun p hp q hq =>
    hUVW_indep p (by simp [hp]) q (by simp [hq])
  have hnot_in_R : ∀ p : V, p ∈ A ∨ p ∈ B ∨ p ∈ C ∨ p ∈ X ∨ p ∈ Y ∨ p ∈ Z → p ∉ R := by
    intro p hp hpR
    rcases hp with h1 | h1 | h1 | h1 | h1 | h1
    · have hxp := (hA_props p h1).1
      rcases (Finset.mem_filter.mp hpR).2 with ⟨hap, _⟩ | ⟨hap, _⟩ | ⟨hbp, _⟩
      · exact h.tri_free x a p hxa hap hxp
      · exact h.tri_free x a p hxa hap hxp
      · exact h.tri_free x b p hxb hbp hxp
    · have hxp := (hB_props p h1).1
      rcases (Finset.mem_filter.mp hpR).2 with ⟨hap, _⟩ | ⟨hap, _⟩ | ⟨hbp, _⟩
      · exact h.tri_free x a p hxa hap hxp
      · exact h.tri_free x a p hxa hap hxp
      · exact h.tri_free x b p hxb hbp hxp
    · have hxp := (hC_props p h1).1
      rcases (Finset.mem_filter.mp hpR).2 with ⟨hap, _⟩ | ⟨hap, _⟩ | ⟨hbp, _⟩
      · exact h.tri_free x a p hxa hap hxp
      · exact h.tri_free x a p hxa hap hxp
      · exact h.tri_free x b p hxb hbp hxp
    · have ⟨_, h2, h3⟩ := (Finset.mem_filter.mp h1).2
      rcases (Finset.mem_filter.mp hpR).2 with ⟨_, hb⟩ | ⟨_, hc⟩ | ⟨hb, _⟩
      · exact h2 hb
      · exact h3 hc
      · exact h2 hb
    · have ⟨_, h2, h3⟩ := (Finset.mem_filter.mp h1).2
      rcases (Finset.mem_filter.mp hpR).2 with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, hc⟩
      · exact h2 ha
      · exact h2 ha
      · exact h3 hc
    · have ⟨_, h2, h3⟩ := (Finset.mem_filter.mp h1).2
      rcases (Finset.mem_filter.mp hpR).2 with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨hb, _⟩
      · exact h2 ha
      · exact h2 ha
      · exact h3 hb
  -- Step 7: Lemma 4 - MaxSimpleTripartite for XYZ, AXU, BYV, CZW
  have hXYZ : MaxSimpleTripartite (G.induce (X ∪ Y ∪ Z : Set V))
      (Finset.univ.filter fun p => p.1 ∈ X)
      (Finset.univ.filter fun p => p.1 ∈ Y)
      (Finset.univ.filter fun p => p.1 ∈ Z) := by
    apply q116 h X Y Z
    · exact Finset.disjoint_left.mpr fun p hp1 hp2 => (Finset.mem_filter.mp hp1).2.2.1 (Finset.mem_filter.mp hp2).2.1
    · exact Finset.disjoint_left.mpr fun p hp1 hp2 => (Finset.mem_filter.mp hp1).2.2.2 (Finset.mem_filter.mp hp2).2.1
    · exact Finset.disjoint_left.mpr fun p hp1 hp2 => (Finset.mem_filter.mp hp1).2.2.2 (Finset.mem_filter.mp hp2).2.1
    · exact hX_indep
    · exact hY_indep
    · exact hZ_indep
    · intro p hp q hq r hrp hrq
      rcases hpart_cover r with rfl | hry | hrA | hrB | hrC | hrX | hrY | hrZ | hrU | hrV | hrW
      · exact (hx_no_X p hp hrp).elim
      · exact (hnot_in_R p (Or.inr (Or.inr (Or.inr (Or.inl hp)))) (hy_only_R r hry p hrp)).elim
      · exact (hY_no q hq r (by simp [hrA]) (G.adj_symm hrq)).elim
      · exact (hX_no p hp r (by simp [hrB]) (G.adj_symm hrp)).elim
      · exact (hX_no p hp r (by simp [hrC]) (G.adj_symm hrp)).elim
      · exact (hX_indep r hrX p hp hrp).elim
      · exact (hY_indep r hrY q hq hrq).elim
      · exact hrZ
      · exact (hY_no q hq r (by simp [hrU]) (G.adj_symm hrq)).elim
      · exact (hX_no p hp r (by simp [hrV]) (G.adj_symm hrp)).elim
      · exact (hX_no p hp r (by simp [hrW]) (G.adj_symm hrp)).elim
    · intro p hp q hq r hrp hrq
      rcases hpart_cover r with rfl | hry | hrA | hrB | hrC | hrX | hrY | hrZ | hrU | hrV | hrW
      · exact (hx_no_X p hp hrp).elim
      · exact (hnot_in_R p (Or.inr (Or.inr (Or.inr (Or.inl hp)))) (hy_only_R r hry p hrp)).elim
      · exact (hZ_no q hq r (by simp [hrA]) (G.adj_symm hrq)).elim
      · exact (hX_no p hp r (by simp [hrB]) (G.adj_symm hrp)).elim
      · exact (hX_no p hp r (by simp [hrC]) (G.adj_symm hrp)).elim
      · exact (hX_indep r hrX p hp hrp).elim
      · exact hrY
      · exact (hZ_indep r hrZ q hq hrq).elim
      · exact (hZ_no q hq r (by simp [hrU]) (G.adj_symm hrq)).elim
      · exact (hX_no p hp r (by simp [hrV]) (G.adj_symm hrp)).elim
      · exact (hX_no p hp r (by simp [hrW]) (G.adj_symm hrp)).elim
    · intro p hp q hq r hrp hrq
      rcases hpart_cover r with rfl | hry | hrA | hrB | hrC | hrX | hrY | hrZ | hrU | hrV | hrW
      · exact (hx_no_Y p hp hrp).elim
      · exact (hnot_in_R p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))) (hy_only_R r hry p hrp)).elim
      · exact (hY_no p hp r (by simp [hrA]) (G.adj_symm hrp)).elim
      · exact (hZ_no q hq r (by simp [hrB]) (G.adj_symm hrq)).elim
      · exact (hY_no p hp r (by simp [hrC]) (G.adj_symm hrp)).elim
      · exact hrX
      · exact (hY_indep r hrY p hp hrp).elim
      · exact (hZ_indep r hrZ q hq hrq).elim
      · exact (hY_no p hp r (by simp [hrU]) (G.adj_symm hrp)).elim
      · exact (hZ_no q hq r (by simp [hrV]) (G.adj_symm hrq)).elim
      · exact (hY_no p hp r (by simp [hrW]) (G.adj_symm hrp)).elim
  have hAXU : MaxSimpleTripartite (G.induce (A ∪ X ∪ U : Set V))
      (Finset.univ.filter fun p => p.1 ∈ A)
      (Finset.univ.filter fun p => p.1 ∈ X)
      (Finset.univ.filter fun p => p.1 ∈ U) := by
    apply q116 h A X U
    · exact Finset.disjoint_left.mpr fun p hp1 hp2 => hx_no_X p hp2 (hA_props p hp1).1
    · exact Finset.disjoint_left.mpr fun p hp1 hp2 => hx_no_UVW p (by simp [hp2]) (hA_props p hp1).1
    · exact Finset.disjoint_left.mpr fun p hp1 hp2 => (Finset.mem_filter.mp hp1).2.2.1 (hU_props p hp2).2.2.1
    · exact hA_indep
    · exact hX_indep
    · exact hU_indep
    · intro p hp q hq r hrp hrq
      rcases hpart_cover r with rfl | hry | hrA | hrB | hrC | hrX | hrY | hrZ | hrU | hrV | hrW
      · exact (hx_no_X q hq hrq).elim
      · exact (hnot_in_R p (Or.inl hp) (hy_only_R r hry p hrp)).elim
      · exact (hABC_indep r (by simp [hrA]) p (by simp [hp]) hrp).elim
      · exact (hABC_indep r (by simp [hrB]) p (by simp [hp]) hrp).elim
      · exact (hABC_indep r (by simp [hrC]) p (by simp [hp]) hrp).elim
      · exact (hX_indep r hrX q hq hrq).elim
      · exact (hY_no r hrY p (by simp [hp]) hrp).elim
      · exact (hZ_no r hrZ p (by simp [hp]) hrp).elim
      · exact hrU
      · exact (hX_no q hq r (by simp [hrV]) (G.adj_symm hrq)).elim
      · exact (hX_no q hq r (by simp [hrW]) (G.adj_symm hrq)).elim
    · intro p hp q hq r hrp hrq
      rcases hpart_cover r with rfl | hry | hrA | hrB | hrC | hrX | hrY | hrZ | hrU | hrV | hrW
      · exact (hx_no_UVW q (by simp [hq]) hrq).elim
      · exact (hnot_in_R p (Or.inl hp) (hy_only_R r hry p hrp)).elim
      · exact (hABC_indep r (by simp [hrA]) p (by simp [hp]) hrp).elim
      · exact (hABC_indep r (by simp [hrB]) p (by simp [hp]) hrp).elim
      · exact (hABC_indep r (by simp [hrC]) p (by simp [hp]) hrp).elim
      · exact hrX
      · exact (hY_no r hrY p (by simp [hp]) hrp).elim
      · exact (hZ_no r hrZ p (by simp [hp]) hrp).elim
      · exact (hUVW_indep r (by simp [hrU]) q (by simp [hq]) hrq).elim
      · exact (hUVW_indep r (by simp [hrV]) q (by simp [hq]) hrq).elim
      · exact (hUVW_indep r (by simp [hrW]) q (by simp [hq]) hrq).elim
    · intro p hp q hq r hrp hrq
      rcases hpart_cover r with rfl | hry | hrA | hrB | hrC | hrX | hrY | hrZ | hrU | hrV | hrW
      · exact (hx_no_X p hp hrp).elim
      · exact (hnot_in_R p (Or.inr (Or.inr (Or.inr (Or.inl hp)))) (hy_only_R r hry p hrp)).elim
      · exact hrA
      · exact (hX_no p hp r (by simp [hrB]) (G.adj_symm hrp)).elim
      · exact (hX_no p hp r (by simp [hrC]) (G.adj_symm hrp)).elim
      · exact (hX_indep r hrX p hp hrp).elim
      · exact (hY_no r hrY q (by simp [hq]) hrq).elim
      · exact (hZ_no r hrZ q (by simp [hq]) hrq).elim
      · exact (hUVW_indep r (by simp [hrU]) q (by simp [hq]) hrq).elim
      · exact (hUVW_indep r (by simp [hrV]) q (by simp [hq]) hrq).elim
      · exact (hUVW_indep r (by simp [hrW]) q (by simp [hq]) hrq).elim
  have hBYV : MaxSimpleTripartite (G.induce (B ∪ Y ∪ Vset : Set V))
      (Finset.univ.filter fun p => p.1 ∈ B)
      (Finset.univ.filter fun p => p.1 ∈ Y)
      (Finset.univ.filter fun p => p.1 ∈ Vset) := by
    apply q116 h B Y Vset
    · exact Finset.disjoint_left.mpr fun p hp1 hp2 => hx_no_Y p hp2 (hB_props p hp1).1
    · exact Finset.disjoint_left.mpr fun p hp1 hp2 => hx_no_UVW p (by simp [hp2]) (hB_props p hp1).1
    · exact Finset.disjoint_left.mpr fun p hp1 hp2 => (Finset.mem_filter.mp hp1).2.2.1 (hV_props p hp2).2.1
    · exact hB_indep
    · exact hY_indep
    · exact hV_indep
    · intro p hp q hq r hrp hrq
      rcases hpart_cover r with rfl | hry | hrA | hrB | hrC | hrX | hrY | hrZ | hrU | hrV | hrW
      · exact (hx_no_Y q hq hrq).elim
      · exact (hnot_in_R p (Or.inr (Or.inl hp)) (hy_only_R r hry p hrp)).elim
      · exact (hABC_indep r (by simp [hrA]) p (by simp [hp]) hrp).elim
      · exact (hABC_indep r (by simp [hrB]) p (by simp [hp]) hrp).elim
      · exact (hABC_indep r (by simp [hrC]) p (by simp [hp]) hrp).elim
      · exact (hX_no r hrX p (by simp [hp]) hrp).elim
      · exact (hY_indep r hrY q hq hrq).elim
      · exact (hZ_no r hrZ p (by simp [hp]) hrp).elim
      · exact (hY_no q hq r (by simp [hrU]) (G.adj_symm hrq)).elim
      · exact hrV
      · exact (hY_no q hq r (by simp [hrW]) (G.adj_symm hrq)).elim
    · intro p hp q hq r hrp hrq
      rcases hpart_cover r with rfl | hry | hrA | hrB | hrC | hrX | hrY | hrZ | hrU | hrV | hrW
      · exact (hx_no_UVW q (by simp [hq]) hrq).elim
      · exact (hnot_in_R p (Or.inr (Or.inl hp)) (hy_only_R r hry p hrp)).elim
      · exact (hABC_indep r (by simp [hrA]) p (by simp [hp]) hrp).elim
      · exact (hABC_indep r (by simp [hrB]) p (by simp [hp]) hrp).elim
      · exact (hABC_indep r (by simp [hrC]) p (by simp [hp]) hrp).elim
      · exact (hX_no r hrX p (by simp [hp]) hrp).elim
      · exact hrY
      · exact (hZ_no r hrZ p (by simp [hp]) hrp).elim
      · exact (hUVW_indep r (by simp [hrU]) q (by simp [hq]) hrq).elim
      · exact (hUVW_indep r (by simp [hrV]) q (by simp [hq]) hrq).elim
      · exact (hUVW_indep r (by simp [hrW]) q (by simp [hq]) hrq).elim
    · intro p hp q hq r hrp hrq
      rcases hpart_cover r with rfl | hry | hrA | hrB | hrC | hrX | hrY | hrZ | hrU | hrV | hrW
      · exact (hx_no_Y p hp hrp).elim
      · exact (hnot_in_R p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))) (hy_only_R r hry p hrp)).elim
      · exact (hY_no p hp r (by simp [hrA]) (G.adj_symm hrp)).elim
      · exact hrB
      · exact (hY_no p hp r (by simp [hrC]) (G.adj_symm hrp)).elim
      · exact (hX_no r hrX q (by simp [hq]) hrq).elim
      · exact (hY_indep r hrY p hp hrp).elim
      · exact (hZ_no r hrZ q (by simp [hq]) hrq).elim
      · exact (hUVW_indep r (by simp [hrU]) q (by simp [hq]) hrq).elim
      · exact (hUVW_indep r (by simp [hrV]) q (by simp [hq]) hrq).elim
      · exact (hUVW_indep r (by simp [hrW]) q (by simp [hq]) hrq).elim
  have hCZW : MaxSimpleTripartite (G.induce (C ∪ Z ∪ W : Set V))
      (Finset.univ.filter fun p => p.1 ∈ C)
      (Finset.univ.filter fun p => p.1 ∈ Z)
      (Finset.univ.filter fun p => p.1 ∈ W) := by
    apply q116 h C Z W
    · exact Finset.disjoint_left.mpr fun p hp1 hp2 => hx_no_Z p hp2 (hC_props p hp1).1
    · exact Finset.disjoint_left.mpr fun p hp1 hp2 => hx_no_UVW p (by simp [hp2]) (hC_props p hp1).1
    · exact Finset.disjoint_left.mpr fun p hp1 hp2 => (Finset.mem_filter.mp hp1).2.2.1 (hW_props p hp2).2.1
    · exact hC_indep
    · exact hZ_indep
    · exact hW_indep
    · intro p hp q hq r hrp hrq
      rcases hpart_cover r with rfl | hry | hrA | hrB | hrC | hrX | hrY | hrZ | hrU | hrV | hrW
      · exact (hx_no_Z q hq hrq).elim
      · exact (hnot_in_R p (Or.inr (Or.inr (Or.inl hp))) (hy_only_R r hry p hrp)).elim
      · exact (hABC_indep r (by simp [hrA]) p (by simp [hp]) hrp).elim
      · exact (hABC_indep r (by simp [hrB]) p (by simp [hp]) hrp).elim
      · exact (hABC_indep r (by simp [hrC]) p (by simp [hp]) hrp).elim
      · exact (hX_no r hrX p (by simp [hp]) hrp).elim
      · exact (hY_no r hrY p (by simp [hp]) hrp).elim
      · exact (hZ_indep r hrZ q hq hrq).elim
      · exact (hZ_no q hq r (by simp [hrU]) (G.adj_symm hrq)).elim
      · exact (hZ_no q hq r (by simp [hrV]) (G.adj_symm hrq)).elim
      · exact hrW
    · intro p hp q hq r hrp hrq
      rcases hpart_cover r with rfl | hry | hrA | hrB | hrC | hrX | hrY | hrZ | hrU | hrV | hrW
      · exact (hx_no_UVW q (by simp [hq]) hrq).elim
      · exact (hnot_in_R p (Or.inr (Or.inr (Or.inl hp))) (hy_only_R r hry p hrp)).elim
      · exact (hABC_indep r (by simp [hrA]) p (by simp [hp]) hrp).elim
      · exact (hABC_indep r (by simp [hrB]) p (by simp [hp]) hrp).elim
      · exact (hABC_indep r (by simp [hrC]) p (by simp [hp]) hrp).elim
      · exact (hX_no r hrX p (by simp [hp]) hrp).elim
      · exact (hY_no r hrY p (by simp [hp]) hrp).elim
      · exact hrZ
      · exact (hUVW_indep r (by simp [hrU]) q (by simp [hq]) hrq).elim
      · exact (hUVW_indep r (by simp [hrV]) q (by simp [hq]) hrq).elim
      · exact (hUVW_indep r (by simp [hrW]) q (by simp [hq]) hrq).elim
    · intro p hp q hq r hrp hrq
      rcases hpart_cover r with rfl | hry | hrA | hrB | hrC | hrX | hrY | hrZ | hrU | hrV | hrW
      · exact (hx_no_Z p hp hrp).elim
      · exact (hnot_in_R p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))) (hy_only_R r hry p hrp)).elim
      · exact (hZ_no p hp r (by simp [hrA]) (G.adj_symm hrp)).elim
      · exact (hZ_no p hp r (by simp [hrB]) (G.adj_symm hrp)).elim
      · exact hrC
      · exact (hX_no r hrX q (by simp [hq]) hrq).elim
      · exact (hY_no r hrY q (by simp [hq]) hrq).elim
      · exact (hZ_indep r hrZ p hp hrp).elim
      · exact (hUVW_indep r (by simp [hrU]) q (by simp [hq]) hrq).elim
      · exact (hUVW_indep r (by simp [hrV]) q (by simp [hq]) hrq).elim
      · exact (hUVW_indep r (by simp [hrW]) q (by simp [hq]) hrq).elim
  exact ⟨{
    x := x
    hx_min_m := hx_min_m
    hx_min_deg := hx_min_deg
    a := a
    b := b
    c := c
    u := u
    v := v
    w := w
    oy := oy
    A := A
    B := B
    C := C
    X := X
    Y := Y
    Z := Z
    U := U
    Vset := Vset
    W := W
    haA := haA
    hbB := hbB
    hcC := hcC
    huU := huU
    hvV := hvV
    hwW := hwW
    hNx := hNx_eq
    hR := fun p => by
      rw [← hR_iff p]
      simp [R]
    hpart_disj := hpart_disj
    hpart_cover := hpart_cover
    hy_dom := hoy_dom
    h_no_dom := hoy_none
    h_a_X := fun p hp => (Finset.mem_filter.mp hp).2.1
    h_b_Y := fun p hp => (Finset.mem_filter.mp hp).2.1
    h_c_Z := fun p hp => (Finset.mem_filter.mp hp).2.1
    h_u_X := h_u_X
    h_v_Y := h_v_Y
    h_w_Z := h_w_Z
    hAV := hAV
    hAW := hAW
    hBU := hBU
    hBW := hBW
    hCU := hCU
    hCV := hCV
    h_no_edges := ⟨hABC_indep, hUVW_indep, hX_no, hY_no, hZ_no, hx_no_X, hx_no_Y, hx_no_Z, hx_no_UVW⟩
    h_mx_dom := h_mx_dom
    h_mx_nodom := h_mx_nodom
    hXYZ := hXYZ
    hAXU := hAXU
    hBYV := hBYV
    hCZW := hCZW
  }⟩

end Oe182084_Mod3


namespace Oe182084_Mod4

open Oe182084_Defs Oe182084_Mod1 Oe182084_Mod2 Oe182084_Mod3 SimpleGraph

/-! ### Section 1: Basic utilities and 3-colorable case -/

private lemma q123 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) {v0 v1 v2 v3 v4 v5 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5) (h50 : G.Adj v5 v0) :
    ∃ t : V, (G.Adj t v0 ∧ G.Adj t v2 ∧ G.Adj t v4) ∨
             (G.Adj t v1 ∧ G.Adj t v3 ∧ G.Adj t v5) := by
  apply q108 h ![v0, v1, v2, v3, v4, v5]
  intro i
  fin_cases i
  · exact h01
  · exact h12
  · exact h23
  · exact h34
  · exact h45
  · exact h50

private lemma q124 {a b c x : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) : x = c := by
  apply Fin.ext
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hx := x.isLt
  have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have h3 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have h4 : x.val ≠ a.val := fun h => hxa (Fin.ext h)
  have h5 : x.val ≠ b.val := fun h => hxb (Fin.ext h)
  omega

private lemma q125 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (hcol : G.Colorable 3) : q12 G := by
  obtain ⟨col⟩ := hcol
  let X : Finset V := Finset.univ.filter (fun v => col v = 0)
  let Y : Finset V := Finset.univ.filter (fun v => col v = 1)
  let Z : Finset V := Finset.univ.filter (fun v => col v = 2)
  have hmax : ∀ (c1 c2 c3 : Fin 3), c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
      ∀ u v, col u = c1 → col v = c2 → ¬ G.Adj u v →
        ∃ w, col w = c3 ∧ G.Adj w u ∧ G.Adj w v := by
    intro c1 c2 c3 h12 h13 h23 u v hu hv hna
    have hne : u ≠ v := fun heq => h12 (hu.symm.trans (heq ▸ hv))
    obtain ⟨w, hwu, hwv⟩ := h.max_tri_free u v hne hna
    have hw1 : col w ≠ c1 := fun heq => col.valid hwu (heq.trans hu.symm)
    have hw2 : col w ≠ c2 := fun heq => col.valid hwv (heq.trans hv.symm)
    exact ⟨w, q124 h12 h13 h23 hw1 hw2, hwu, hwv⟩
  have hno2K2 : ∀ (c1 c2 c3 : Fin 3), c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
      ∀ u1 u2 v1 v2, col u1 = c1 → col u2 = c1 → col v1 = c2 → col v2 = c2 →
        G.Adj u1 v1 → G.Adj u2 v2 → ¬ G.Adj u1 v2 → G.Adj u2 v1 := by
    intro c1 c2 c3 h12 h13 h23 u1 u2 v1 v2 hu1 hu2 hv1 hv2 h11 h22 h12na
    by_contra h21na
    obtain ⟨w1, hw1, hw1u1, hw1v2⟩ := hmax c1 c2 c3 h12 h13 h23 u1 v2 hu1 hv2 h12na
    obtain ⟨w2, hw2, hw2u2, hw2v1⟩ := hmax c1 c2 c3 h12 h13 h23 u2 v1 hu2 hv1 h21na
    obtain ⟨t, ht⟩ := q123 h h11 (G.adj_symm hw2v1) hw2u2 h22 (G.adj_symm hw1v2) hw1u1
    rcases ht with ⟨ht1, ht3, ht2⟩ | ⟨ht2, ht1, ht3⟩
    · have htc1 : col t ≠ c1 := fun heq => col.valid ht1 (heq.trans hu1.symm)
      have htc2 : col t ≠ c2 := fun heq => col.valid ht2 (heq.trans hv2.symm)
      have htc3 : col t ≠ c3 := fun heq => col.valid ht3 (heq.trans hw2.symm)
      exact htc3 (q124 h12 h13 h23 htc1 htc2)
    · have htc1 : col t ≠ c1 := fun heq => col.valid ht1 (heq.trans hu2.symm)
      have htc2 : col t ≠ c2 := fun heq => col.valid ht2 (heq.trans hv1.symm)
      have htc3 : col t ≠ c3 := fun heq => col.valid ht3 (heq.trans hw1.symm)
      exact htc3 (q124 h12 h13 h23 htc1 htc2)
  have hM : MaxSimpleTripartite G X Y Z :=
    { disj_XY := Finset.disjoint_left.mpr fun v hv1 hv2 => by
        simp only [X, Y, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
        rw [hv1] at hv2; exact absurd hv2 (by decide)
      disj_XZ := Finset.disjoint_left.mpr fun v hv1 hv2 => by
        simp only [X, Z, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
        rw [hv1] at hv2; exact absurd hv2 (by decide)
      disj_YZ := Finset.disjoint_left.mpr fun v hv1 hv2 => by
        simp only [Y, Z, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
        rw [hv1] at hv2; exact absurd hv2 (by decide)
      cover := by
        ext v
        simp only [X, Y, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        by_cases h0 : col v = 0
        · exact Or.inl (Or.inl h0)
        · by_cases h1 : col v = 1
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (q124 (by decide) (by decide) (by decide) h0 h1)
      indep_X := fun u hu v hv hadj => by
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        exact col.valid hadj (hu.trans hv.symm)
      indep_Y := fun u hu v hv hadj => by
        simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        exact col.valid hadj (hu.trans hv.symm)
      indep_Z := fun u hu v hv hadj => by
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        exact col.valid hadj (hu.trans hv.symm)
      no2K2_XY := fun x1 hx1 x2 hx2 y1 hy1 y2 hy2 =>
        hno2K2 0 1 2 (by decide) (by decide) (by decide) x1 x2 y1 y2
          (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
          (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
      no2K2_XZ := fun x1 hx1 x2 hx2 z1 hz1 z2 hz2 =>
        hno2K2 0 2 1 (by decide) (by decide) (by decide) x1 x2 z1 z2
          (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
          (Finset.mem_filter.mp hz1).2 (Finset.mem_filter.mp hz2).2
      no2K2_YZ := fun y1 hy1 y2 hy2 z1 hz1 z2 hz2 =>
        hno2K2 1 2 0 (by decide) (by decide) (by decide) y1 y2 z1 z2
          (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
          (Finset.mem_filter.mp hz1).2 (Finset.mem_filter.mp hz2).2
      max_XY := fun x hx y hy hna => by
        obtain ⟨z, hz, hzx, hzy⟩ := hmax 0 1 2 (by decide) (by decide) (by decide) x y
          (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hna
        exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, hzx, hzy⟩
      max_XZ := fun x hx z hz hna => by
        obtain ⟨y, hy, hyx, hyz⟩ := hmax 0 2 1 (by decide) (by decide) (by decide) x z
          (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hz).2 hna
        exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, hyx, hyz⟩
      max_YZ := fun y hy z hz hna => by
        obtain ⟨x, hx, hxy, hxz⟩ := hmax 1 2 0 (by decide) (by decide) (by decide) y z
          (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2 hna
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, hxy, hxz⟩ }
  obtain ⟨k, hk, ⟨e⟩⟩ :=
    q96 G X Y Z hM h.tri_free h.max_tri_free h.twin_free h.nonbip
  exact q32 hk e

private lemma q126 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y Z : Finset V} (hM : MaxSimpleTripartite G X Y Z) :
    MaxSimpleTripartite G X Z Y where
  disj_XY := hM.disj_XZ
  disj_XZ := hM.disj_XY
  disj_YZ := hM.disj_YZ.symm
  cover := by rw [← hM.cover]; ext p; simp only [Finset.mem_union]; tauto
  indep_X := hM.indep_X
  indep_Y := hM.indep_Z
  indep_Z := hM.indep_Y
  no2K2_XY := hM.no2K2_XZ
  no2K2_XZ := hM.no2K2_XY
  no2K2_YZ := fun z1 hz1 z2 hz2 y1 hy1 y2 hy2 h11 h22 h12 =>
    G.adj_symm (hM.no2K2_YZ y2 hy2 y1 hy1 z2 hz2 z1 hz1
      (G.adj_symm h22) (G.adj_symm h11) (fun h => h12 (G.adj_symm h)))
  max_XY := hM.max_XZ
  max_XZ := hM.max_XY
  max_YZ := fun z hz y hy hna => by
    obtain ⟨x, hx, hxy, hxz⟩ := hM.max_YZ y hy z hz (fun h => hna (G.adj_symm h))
    exact ⟨x, hx, hxz, hxy⟩

private lemma q127 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y Z : Finset V} (hM : MaxSimpleTripartite G X Y Z) :
    MaxSimpleTripartite G Y X Z where
  disj_XY := hM.disj_XY.symm
  disj_XZ := hM.disj_YZ
  disj_YZ := hM.disj_XZ
  cover := by rw [← hM.cover]; ext p; simp only [Finset.mem_union]; tauto
  indep_X := hM.indep_Y
  indep_Y := hM.indep_X
  indep_Z := hM.indep_Z
  no2K2_XY := fun y1 hy1 y2 hy2 x1 hx1 x2 hx2 h11 h22 h12 =>
    G.adj_symm (hM.no2K2_XY x2 hx2 x1 hx1 y2 hy2 y1 hy1
      (G.adj_symm h22) (G.adj_symm h11) (fun h => h12 (G.adj_symm h)))
  no2K2_XZ := hM.no2K2_YZ
  no2K2_YZ := hM.no2K2_XZ
  max_XY := fun y hy x hx hna => by
    obtain ⟨z, hz, hzx, hzy⟩ := hM.max_XY x hx y hy (fun h => hna (G.adj_symm h))
    exact ⟨z, hz, hzy, hzx⟩
  max_XZ := hM.max_YZ
  max_YZ := hM.max_XZ

private lemma q128 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S1 S2 : Set V} [Fintype S1] [Fintype S2]
    {P Q R : Finset V} (hS : S1 = S2)
    (hM : MaxSimpleTripartite (G.induce S1)
      (Finset.univ.filter fun p => p.1 ∈ P)
      (Finset.univ.filter fun p => p.1 ∈ Q)
      (Finset.univ.filter fun p => p.1 ∈ R)) :
    MaxSimpleTripartite (G.induce S2)
      (Finset.univ.filter fun p => p.1 ∈ P)
      (Finset.univ.filter fun p => p.1 ∈ Q)
      (Finset.univ.filter fun p => p.1 ∈ R) := by
  let e : S2 ≃ S1 := Equiv.setCongr hS.symm
  have heP : ∀ p : S2, e p ∈ Finset.univ.filter (fun q : S1 => q.1 ∈ P) ↔ p.1 ∈ P := fun p => by
    simp [e]
  have heQ : ∀ p : S2, e p ∈ Finset.univ.filter (fun q : S1 => q.1 ∈ Q) ↔ p.1 ∈ Q := fun p => by
    simp [e]
  have heR : ∀ p : S2, e p ∈ Finset.univ.filter (fun q : S1 => q.1 ∈ R) ↔ p.1 ∈ R := fun p => by
    simp [e]
  refine
    { disj_XY := Finset.disjoint_left.mpr fun p hp1 hp2 =>
        Finset.disjoint_left.mp hM.disj_XY ((heP p).mpr (Finset.mem_filter.mp hp1).2)
          ((heQ p).mpr (Finset.mem_filter.mp hp2).2)
      disj_XZ := Finset.disjoint_left.mpr fun p hp1 hp2 =>
        Finset.disjoint_left.mp hM.disj_XZ ((heP p).mpr (Finset.mem_filter.mp hp1).2)
          ((heR p).mpr (Finset.mem_filter.mp hp2).2)
      disj_YZ := Finset.disjoint_left.mpr fun p hp1 hp2 =>
        Finset.disjoint_left.mp hM.disj_YZ ((heQ p).mpr (Finset.mem_filter.mp hp1).2)
          ((heR p).mpr (Finset.mem_filter.mp hp2).2)
      cover := by
        ext p
        have hmem : e p ∈ Finset.univ.filter (fun q : S1 => q.1 ∈ P) ∪
            Finset.univ.filter (fun q : S1 => q.1 ∈ Q) ∪
            Finset.univ.filter (fun q : S1 => q.1 ∈ R) := by
          rw [hM.cover]; exact Finset.mem_univ _
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true] at hmem ⊢
        exact hmem
      indep_X := fun u hu v hv => hM.indep_X (e u) ((heP u).mpr (Finset.mem_filter.mp hu).2)
        (e v) ((heP v).mpr (Finset.mem_filter.mp hv).2)
      indep_Y := fun u hu v hv => hM.indep_Y (e u) ((heQ u).mpr (Finset.mem_filter.mp hu).2)
        (e v) ((heQ v).mpr (Finset.mem_filter.mp hv).2)
      indep_Z := fun u hu v hv => hM.indep_Z (e u) ((heR u).mpr (Finset.mem_filter.mp hu).2)
        (e v) ((heR v).mpr (Finset.mem_filter.mp hv).2)
      no2K2_XY := fun x1 hx1 x2 hx2 y1 hy1 y2 hy2 =>
        hM.no2K2_XY (e x1) ((heP x1).mpr (Finset.mem_filter.mp hx1).2)
          (e x2) ((heP x2).mpr (Finset.mem_filter.mp hx2).2)
          (e y1) ((heQ y1).mpr (Finset.mem_filter.mp hy1).2)
          (e y2) ((heQ y2).mpr (Finset.mem_filter.mp hy2).2)
      no2K2_XZ := fun x1 hx1 x2 hx2 z1 hz1 z2 hz2 =>
        hM.no2K2_XZ (e x1) ((heP x1).mpr (Finset.mem_filter.mp hx1).2)
          (e x2) ((heP x2).mpr (Finset.mem_filter.mp hx2).2)
          (e z1) ((heR z1).mpr (Finset.mem_filter.mp hz1).2)
          (e z2) ((heR z2).mpr (Finset.mem_filter.mp hz2).2)
      no2K2_YZ := fun y1 hy1 y2 hy2 z1 hz1 z2 hz2 =>
        hM.no2K2_YZ (e y1) ((heQ y1).mpr (Finset.mem_filter.mp hy1).2)
          (e y2) ((heQ y2).mpr (Finset.mem_filter.mp hy2).2)
          (e z1) ((heR z1).mpr (Finset.mem_filter.mp hz1).2)
          (e z2) ((heR z2).mpr (Finset.mem_filter.mp hz2).2)
      max_XY := fun x hx y hy hna => by
        obtain ⟨z, hz, hzx, hzy⟩ := hM.max_XY (e x) ((heP x).mpr (Finset.mem_filter.mp hx).2)
          (e y) ((heQ y).mpr (Finset.mem_filter.mp hy).2) hna
        exact ⟨e.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩,
          hzx, hzy⟩
      max_XZ := fun x hx z hz hna => by
        obtain ⟨y, hy, hyx, hyz⟩ := hM.max_XZ (e x) ((heP x).mpr (Finset.mem_filter.mp hx).2)
          (e z) ((heR z).mpr (Finset.mem_filter.mp hz).2) hna
        exact ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩,
          hyx, hyz⟩
      max_YZ := fun y hy z hz hna => by
        obtain ⟨x, hx, hxy, hxz⟩ := hM.max_YZ (e y) ((heQ y).mpr (Finset.mem_filter.mp hy).2)
          (e z) ((heR z).mpr (Finset.mem_filter.mp hz).2) hna
        exact ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩,
          hxy, hxz⟩ }

private lemma q129 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y Z : Finset V}
    (hM : MaxSimpleTripartite (G.induce (X ∪ Y ∪ Z : Set V))
      (Finset.univ.filter fun p => p.1 ∈ X)
      (Finset.univ.filter fun p => p.1 ∈ Y)
      (Finset.univ.filter fun p => p.1 ∈ Z)) :
    MaxSimpleTripartite (G.induce (X ∪ Z ∪ Y : Set V))
      (Finset.univ.filter fun p => p.1 ∈ X)
      (Finset.univ.filter fun p => p.1 ∈ Z)
      (Finset.univ.filter fun p => p.1 ∈ Y) :=
  q128
    (by ext p; simp only [Set.mem_union, Finset.mem_coe]; tauto)
    (q126 hM)

private lemma q130 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y Z : Finset V}
    (hM : MaxSimpleTripartite (G.induce (X ∪ Y ∪ Z : Set V))
      (Finset.univ.filter fun p => p.1 ∈ X)
      (Finset.univ.filter fun p => p.1 ∈ Y)
      (Finset.univ.filter fun p => p.1 ∈ Z)) :
    MaxSimpleTripartite (G.induce (Y ∪ X ∪ Z : Set V))
      (Finset.univ.filter fun p => p.1 ∈ Y)
      (Finset.univ.filter fun p => p.1 ∈ X)
      (Finset.univ.filter fun p => p.1 ∈ Z) :=
  q128
    (by ext p; simp only [Set.mem_union, Finset.mem_coe]; tauto)
    (q127 hM)

private lemma q131 {α : Type*} {l1 l2 : List (Finset α)}
    (h : l1.Pairwise Disjoint) (hp : l1.Perm l2) : l2.Pairwise Disjoint :=
  (hp.pairwise_iff (fun {_ _} hd => hd.symm)).mp h

private def q132 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (g : GlobalFourChrom G m n N) : GlobalFourChrom G m n N where
  x := g.x
  hx_min_m := g.hx_min_m
  hx_min_deg := g.hx_min_deg
  a := g.a
  b := g.c
  c := g.b
  u := g.u
  v := g.w
  w := g.v
  oy := g.oy
  A := g.A
  B := g.C
  C := g.B
  X := g.X
  Y := g.Z
  Z := g.Y
  U := g.U
  Vset := g.W
  W := g.Vset
  haA := g.haA
  hbB := g.hcC
  hcC := g.hbB
  huU := g.huU
  hvV := g.hwW
  hwW := g.hvV
  hNx := by rw [g.hNx]; ext p; simp only [Finset.mem_union]; tauto
  hR := fun p => by
    have := g.hR p
    tauto
  hpart_disj := by
    apply q131 g.hpart_disj
    refine List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_))
    refine (List.Perm.swap g.C g.B _).trans (List.Perm.cons _ (List.Perm.cons _ ?_))
    refine List.Perm.cons _ ?_
    refine (List.Perm.swap g.Z g.Y _).trans (List.Perm.cons _ (List.Perm.cons _ ?_))
    refine List.Perm.cons _ (List.Perm.swap g.W g.Vset _)
  hpart_cover := fun p => by
    have := g.hpart_cover p
    tauto
  hy_dom := fun y hy p => by
    have := g.hy_dom y hy p
    tauto
  h_no_dom := fun hnone p h1 => g.h_no_dom hnone p ⟨h1.1, h1.2.2, h1.2.1⟩
  h_a_X := g.h_a_X
  h_b_Y := g.h_c_Z
  h_c_Z := g.h_b_Y
  h_u_X := g.h_u_X
  h_v_Y := g.h_w_Z
  h_w_Z := g.h_v_Y
  hAV := g.hAW
  hAW := g.hAV
  hBU := g.hCU
  hBW := g.hCV
  hCU := g.hBU
  hCV := g.hBW
  h_no_edges := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := g.h_no_edges
    refine ⟨?_, ?_, ?_, ?_, ?_, h6, h8, h7, ?_⟩
    · intro p hp q hq
      exact h1 p (by simp only [Finset.mem_union] at hp ⊢; tauto)
        q (by simp only [Finset.mem_union] at hq ⊢; tauto)
    · intro p hp q hq
      exact h2 p (by simp only [Finset.mem_union] at hp ⊢; tauto)
        q (by simp only [Finset.mem_union] at hq ⊢; tauto)
    · intro p hp q hq
      exact h3 p hp q (by simp only [Finset.mem_union] at hq ⊢; tauto)
    · intro p hp q hq
      exact h5 p hp q (by simp only [Finset.mem_union] at hq ⊢; tauto)
    · intro p hp q hq
      exact h4 p hp q (by simp only [Finset.mem_union] at hq ⊢; tauto)
    · intro p hp
      exact h9 p (by simp only [Finset.mem_union] at hp ⊢; tauto)
  h_mx_dom := g.h_mx_dom
  h_mx_nodom := g.h_mx_nodom
  hXYZ := q129 g.hXYZ
  hAXU := g.hAXU
  hBYV := g.hCZW
  hCZW := g.hBYV

private def q133 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (g : GlobalFourChrom G m n N) : GlobalFourChrom G m n N where
  x := g.x
  hx_min_m := g.hx_min_m
  hx_min_deg := g.hx_min_deg
  a := g.b
  b := g.a
  c := g.c
  u := g.v
  v := g.u
  w := g.w
  oy := g.oy
  A := g.B
  B := g.A
  C := g.C
  X := g.Y
  Y := g.X
  Z := g.Z
  U := g.Vset
  Vset := g.U
  W := g.W
  haA := g.hbB
  hbB := g.haA
  hcC := g.hcC
  huU := g.hvV
  hvV := g.huU
  hwW := g.hwW
  hNx := by rw [g.hNx]; ext p; simp only [Finset.mem_union]; tauto
  hR := fun p => by
    have := g.hR p
    tauto
  hpart_disj := by
    apply q131 g.hpart_disj
    refine List.Perm.cons _ (List.Perm.cons _ ?_)
    refine (List.Perm.swap g.B g.A _).trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_)))
    refine (List.Perm.swap g.Y g.X _).trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_)))
    exact List.Perm.swap g.Vset g.U _
  hpart_cover := fun p => by
    have := g.hpart_cover p
    tauto
  hy_dom := fun y hy p => by
    have := g.hy_dom y hy p
    tauto
  h_no_dom := fun hnone p h1 => g.h_no_dom hnone p ⟨h1.2.1, h1.1, h1.2.2⟩
  h_a_X := g.h_b_Y
  h_b_Y := g.h_a_X
  h_c_Z := g.h_c_Z
  h_u_X := g.h_v_Y
  h_v_Y := g.h_u_X
  h_w_Z := g.h_w_Z
  hAV := g.hBU
  hAW := g.hBW
  hBU := g.hAV
  hBW := g.hAW
  hCU := g.hCV
  hCV := g.hCU
  h_no_edges := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := g.h_no_edges
    refine ⟨?_, ?_, ?_, ?_, ?_, h7, h6, h8, ?_⟩
    · intro p hp q hq
      exact h1 p (by simp only [Finset.mem_union] at hp ⊢; tauto)
        q (by simp only [Finset.mem_union] at hq ⊢; tauto)
    · intro p hp q hq
      exact h2 p (by simp only [Finset.mem_union] at hp ⊢; tauto)
        q (by simp only [Finset.mem_union] at hq ⊢; tauto)
    · intro p hp q hq
      exact h4 p hp q (by simp only [Finset.mem_union] at hq ⊢; tauto)
    · intro p hp q hq
      exact h3 p hp q (by simp only [Finset.mem_union] at hq ⊢; tauto)
    · intro p hp q hq
      exact h5 p hp q (by simp only [Finset.mem_union] at hq ⊢; tauto)
    · intro p hp
      exact h9 p (by simp only [Finset.mem_union] at hp ⊢; tauto)
  h_mx_dom := g.h_mx_dom
  h_mx_nodom := g.h_mx_nodom
  hXYZ := q130 g.hXYZ
  hAXU := g.hBYV
  hBYV := g.hAXU
  hCZW := g.hCZW

/-! ### Section 2: Partition sums and weight identities -/

private lemma q134 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (g : GlobalFourChrom G m n N) (f : V → ℕ) :
    ∑ p : V, f p =
      f g.x + (∑ p ∈ g.oy.toFinset, f p) +
      (∑ p ∈ g.A, f p) + (∑ p ∈ g.B, f p) + (∑ p ∈ g.C, f p) +
      (∑ p ∈ g.X, f p) + (∑ p ∈ g.Y, f p) + (∑ p ∈ g.Z, f p) +
      (∑ p ∈ g.U, f p) + (∑ p ∈ g.Vset, f p) + (∑ p ∈ g.W, f p) := by
  have hd := g.hpart_disj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hd
  obtain ⟨⟨dx_oy, dx_A, dx_B, dx_C, dx_X, dx_Y, dx_Z, dx_U, dx_V, dx_W⟩,
          ⟨doy_A, doy_B, doy_C, doy_X, doy_Y, doy_Z, doy_U, doy_V, doy_W⟩,
          ⟨dA_B, dA_C, dA_X, dA_Y, dA_Z, dA_U, dA_V, dA_W⟩,
          ⟨dB_C, dB_X, dB_Y, dB_Z, dB_U, dB_V, dB_W⟩,
          ⟨dC_X, dC_Y, dC_Z, dC_U, dC_V, dC_W⟩,
          ⟨dX_Y, dX_Z, dX_U, dX_V, dX_W⟩,
          ⟨dY_Z, dY_U, dY_V, dY_W⟩,
          ⟨dZ_U, dZ_V, dZ_W⟩,
          ⟨dU_V, dU_W⟩,
          dV_W, _⟩ := hd
  have huniv :
      Finset.univ =
        ({g.x} : Finset V) ∪ g.oy.toFinset ∪ g.A ∪ g.B ∪ g.C ∪
        g.X ∪ g.Y ∪ g.Z ∪ g.U ∪ g.Vset ∪ g.W := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Option.mem_toFinset,
      true_iff]
    rcases g.hpart_cover p with h | h | h | h | h | h | h | h | h | h | h <;> tauto
  have h1 : Disjoint ({g.x} : Finset V) g.oy.toFinset := dx_oy
  have h2 : Disjoint ({g.x} ∪ g.oy.toFinset) g.A :=
    Finset.disjoint_union_left.mpr ⟨dx_A, doy_A⟩
  have h3 : Disjoint ({g.x} ∪ g.oy.toFinset ∪ g.A) g.B :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨dx_B, doy_B⟩, dA_B⟩
  have h4 : Disjoint ({g.x} ∪ g.oy.toFinset ∪ g.A ∪ g.B) g.C :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨dx_C, doy_C⟩, dA_C⟩, dB_C⟩
  have h5 : Disjoint ({g.x} ∪ g.oy.toFinset ∪ g.A ∪ g.B ∪ g.C) g.X :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨dx_X, doy_X⟩, dA_X⟩, dB_X⟩, dC_X⟩
  have h6 : Disjoint ({g.x} ∪ g.oy.toFinset ∪ g.A ∪ g.B ∪ g.C ∪ g.X) g.Y :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨dx_Y, doy_Y⟩, dA_Y⟩,
        dB_Y⟩, dC_Y⟩, dX_Y⟩
  have h7 : Disjoint ({g.x} ∪ g.oy.toFinset ∪ g.A ∪ g.B ∪ g.C ∪ g.X ∪ g.Y) g.Z :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨dx_Z, doy_Z⟩, dA_Z⟩, dB_Z⟩, dC_Z⟩, dX_Z⟩, dY_Z⟩
  have h8 : Disjoint ({g.x} ∪ g.oy.toFinset ∪ g.A ∪ g.B ∪ g.C ∪ g.X ∪ g.Y ∪ g.Z) g.U :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨dx_U, doy_U⟩, dA_U⟩, dB_U⟩, dC_U⟩, dX_U⟩, dY_U⟩, dZ_U⟩
  have h9 : Disjoint ({g.x} ∪ g.oy.toFinset ∪ g.A ∪ g.B ∪ g.C ∪ g.X ∪ g.Y ∪ g.Z ∪ g.U) g.Vset :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨dx_V, doy_V⟩, dA_V⟩,
          dB_V⟩, dC_V⟩, dX_V⟩, dY_V⟩, dZ_V⟩, dU_V⟩
  have h10 : Disjoint ({g.x} ∪ g.oy.toFinset ∪ g.A ∪ g.B ∪ g.C ∪ g.X ∪ g.Y ∪ g.Z ∪ g.U ∪ g.Vset) g.W :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨dx_W, doy_W⟩, dA_W⟩, dB_W⟩, dC_W⟩,
          dX_W⟩, dY_W⟩, dZ_W⟩, dU_W⟩, dV_W⟩
  rw [huniv, Finset.sum_union h10, Finset.sum_union h9, Finset.sum_union h8,
      Finset.sum_union h7, Finset.sum_union h6, Finset.sum_union h5,
      Finset.sum_union h4, Finset.sum_union h3, Finset.sum_union h2,
      Finset.sum_union h1, Finset.sum_singleton]

private lemma q135 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (g : GlobalFourChrom G m n N) {a' : V} (ha' : a' ∈ g.A) : G.Adj g.x a' := by
  rw [← G.mem_neighborFinset, g.hNx]
  simp [ha']

private lemma q136 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (g : GlobalFourChrom G m n N) (p : V) :
    G.Adj g.a p ↔ p = g.x ∨ p ∈ g.Vset ∨ p ∈ g.W ∨ p ∈ g.X ∨ (p ∈ g.U ∧ G.Adj g.a p) := by
  have hd := g.hpart_disj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hd
  obtain ⟨⟨_, dx_A, _, _, _, _, _, _, _, _⟩,
          _,
          ⟨_, _, _, _, _, dA_U, dA_V, dA_W⟩, _⟩ := hd
  constructor
  · intro hadj
    rcases g.hpart_cover p with rfl | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact Or.inl rfl
    · exfalso
      have hya := (g.hy_dom p hp g.a).mp (G.adj_symm hadj)
      rcases hya with h1 | h1 | h1 | h1
      · exact Finset.disjoint_left.mp dx_A (Finset.mem_singleton.mpr h1) g.haA
      · exact Finset.disjoint_left.mp dA_U g.haA h1
      · exact Finset.disjoint_left.mp dA_V g.haA h1
      · exact Finset.disjoint_left.mp dA_W g.haA h1
    · exact (g.h_no_edges.1 g.a (by simp [g.haA]) p (by simp [hp]) hadj).elim
    · exact (g.h_no_edges.1 g.a (by simp [g.haA]) p (by simp [hp]) hadj).elim
    · exact (g.h_no_edges.1 g.a (by simp [g.haA]) p (by simp [hp]) hadj).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
    · exact (g.h_no_edges.2.2.2.1 p hp g.a (by simp [g.haA]) (G.adj_symm hadj)).elim
    · exact (g.h_no_edges.2.2.2.2.1 p hp g.a (by simp [g.haA]) (G.adj_symm hadj)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, hadj⟩)))
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Or.inl hp))
  · rintro (rfl | hp | hp | hp | ⟨_, hadj⟩)
    · exact G.adj_symm (q135 g g.haA)
    · exact g.hAV g.a g.haA p hp
    · exact g.hAW g.a g.haA p hp
    · exact g.h_a_X p hp
    · exact hadj

private lemma q137 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (g : GlobalFourChrom G m n N) (p : V) :
    G.Adj g.u p ↔ g.oy = some p ∨ p ∈ g.B ∨ p ∈ g.C ∨ p ∈ g.X ∨ (p ∈ g.A ∧ G.Adj g.u p) := by
  constructor
  · intro hadj
    rcases g.hpart_cover p with rfl | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact (g.h_no_edges.2.2.2.2.2.2.2.2 g.u (by simp [g.huU]) (G.adj_symm hadj)).elim
    · exact Or.inl hp
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, hadj⟩)))
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Or.inl hp))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
    · exact (g.h_no_edges.2.2.2.1 p hp g.u (by simp [g.huU]) (G.adj_symm hadj)).elim
    · exact (g.h_no_edges.2.2.2.2.1 p hp g.u (by simp [g.huU]) (G.adj_symm hadj)).elim
    · exact (g.h_no_edges.2.1 g.u (by simp [g.huU]) p (by simp [hp]) hadj).elim
    · exact (g.h_no_edges.2.1 g.u (by simp [g.huU]) p (by simp [hp]) hadj).elim
    · exact (g.h_no_edges.2.1 g.u (by simp [g.huU]) p (by simp [hp]) hadj).elim
  · rintro (hp | hp | hp | hp | ⟨_, hadj⟩)
    · exact G.adj_symm ((g.hy_dom p hp g.u).mpr (Or.inr (Or.inl g.huU)))
    · exact G.adj_symm (g.hBU p hp g.u g.huU)
    · exact G.adj_symm (g.hCU p hp g.u g.huU)
    · exact g.h_u_X p hp
    · exact hadj

private lemma q138 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (g : GlobalFourChrom G m n N) :
    m g.x + (∑ p ∈ g.Vset, m p) + (∑ p ∈ g.W, m p) + (∑ p ∈ g.X, m p) +
      (∑ p ∈ g.U.filter (G.Adj g.a), m p) = n := by
  have hd := g.hpart_disj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hd
  obtain ⟨⟨_, _, _, _, dx_X, _, _, dx_U, dx_V, dx_W⟩,
          _, _, _, _,
          ⟨_, _, dX_U, dX_V, dX_W⟩,
          _, _,
          ⟨dU_V, dU_W⟩,
          dV_W, _⟩ := hd
  have hnb : G.neighborFinset g.a =
      ({g.x} : Finset V) ∪ g.Vset ∪ g.W ∪ g.X ∪ g.U.filter (G.Adj g.a) := by
    ext p
    simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
    rw [q136 g p]; tauto
  have h1 := h.reg_m g.a
  rw [hnb] at h1
  have dU' : ∀ S : Finset V, Disjoint S g.U → Disjoint S (g.U.filter (G.Adj g.a)) :=
    fun S hS => Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hS
  have dU'_symm : ∀ S : Finset V, Disjoint g.U S → Disjoint S (g.U.filter (G.Adj g.a)) :=
    fun S hS => dU' S hS.symm
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨dU' _ dx_U, dU'_symm _ dU_V⟩, dU'_symm _ dU_W⟩, dU' _ dX_U⟩),
      Finset.sum_union (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨dx_X, dX_V.symm⟩, dX_W.symm⟩),
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨dx_W, dV_W⟩),
      Finset.sum_union dx_V,
      Finset.sum_singleton] at h1
  exact h1

private lemma q139 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (g : GlobalFourChrom G m n N) :
    (∑ p ∈ g.oy.toFinset, m p) + (∑ p ∈ g.B, m p) + (∑ p ∈ g.C, m p) + (∑ p ∈ g.X, m p) +
      (∑ p ∈ g.A.filter (G.Adj g.u), m p) = n := by
  have hd := g.hpart_disj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hd
  obtain ⟨_,
          ⟨doy_A, doy_B, doy_C, doy_X, _, _, _, _, _⟩,
          ⟨dA_B, dA_C, dA_X, _, _, _, _, _⟩,
          ⟨dB_C, dB_X, _, _, _, _, _⟩,
          ⟨dC_X, _, _, _, _, _⟩, _⟩ := hd
  have hnb : G.neighborFinset g.u =
      g.oy.toFinset ∪ g.B ∪ g.C ∪ g.X ∪ g.A.filter (G.Adj g.u) := by
    ext p
    simp only [mem_neighborFinset, Finset.mem_union, Option.mem_toFinset, Finset.mem_filter]
    rw [q137 g p]; tauto
  have h1 := h.reg_m g.u
  rw [hnb] at h1
  have dA' : ∀ S : Finset V, Disjoint S g.A → Disjoint S (g.A.filter (G.Adj g.u)) :=
    fun S hS => Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hS
  have dA'_symm : ∀ S : Finset V, Disjoint g.A S → Disjoint S (g.A.filter (G.Adj g.u)) :=
    fun S hS => dA' S hS.symm
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨dA' _ doy_A, dA'_symm _ dA_B⟩, dA'_symm _ dA_C⟩, dA'_symm _ dA_X⟩),
      Finset.sum_union (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨doy_X, dB_X⟩, dC_X⟩),
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨doy_C, dB_C⟩),
      Finset.sum_union doy_B] at h1
  exact h1

private structure GlobalWeights {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → ℕ) (n N : ℕ)
    (g : GlobalFourChrom G m n N) : Prop where
  hd : 1 ≤ 3 * n - N
  hSA_X : ∑ p ∈ g.A, m p = ∑ p ∈ g.X, m p
  hSB_Y : ∑ p ∈ g.B, m p = ∑ p ∈ g.Y, m p
  hSC_Z : ∑ p ∈ g.C, m p = ∑ p ∈ g.Z, m p
  h_dom_sums : ∀ y, g.oy = some y →
    (∑ p ∈ g.A, m p) + (∑ p ∈ g.B, m p) + (∑ p ∈ g.C, m p) + (3 * n - N) = n ∧
    ∑ p ∈ g.U, m p = ∑ p ∈ g.A, m p ∧
    ∑ p ∈ g.Vset, m p = ∑ p ∈ g.B, m p ∧
    ∑ p ∈ g.W, m p = ∑ p ∈ g.C, m p
  h_nodom_sums : g.oy = none →
    (∑ p ∈ g.A, m p) + (∑ p ∈ g.B, m p) + (∑ p ∈ g.C, m p) = n ∧
    (∑ p ∈ g.U, m p) + (3 * n - N) = ∑ p ∈ g.A, m p ∧
    (∑ p ∈ g.Vset, m p) + (3 * n - N) = ∑ p ∈ g.B, m p ∧
    (∑ p ∈ g.W, m p) + (3 * n - N) = ∑ p ∈ g.C, m p
  h_no_aU : ∀ u' ∈ g.U, ¬ G.Adj g.a u'
  h_no_bV : ∀ v' ∈ g.Vset, ¬ G.Adj g.b v'
  h_no_cW : ∀ w' ∈ g.W, ¬ G.Adj g.c w'
  h_no_uA : ∀ a' ∈ g.A, ¬ G.Adj g.u a'
  h_no_vB : ∀ b' ∈ g.B, ¬ G.Adj g.v b'
  h_no_wC : ∀ c' ∈ g.C, ¬ G.Adj g.w c'
  hX_ne : g.X.Nonempty
  hY_ne : g.Y.Nonempty
  hZ_ne : g.Z.Nonempty

private lemma q140 {V : Type*} [DecidableEq V]
    {m : V → ℕ} (hpos : ∀ v, 0 < m v) {S : Finset V} {P : V → Prop} [DecidablePred P]
    (h0 : ∑ p ∈ S.filter P, m p = 0) : ∀ p ∈ S, ¬ P p := by
  intro p hp hPp
  have hmem : p ∈ S.filter P := Finset.mem_filter.mpr ⟨hp, hPp⟩
  have hle : m p ≤ ∑ q ∈ S.filter P, m q := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  have := hpos p
  omega

private lemma q141 {V : Type*} {m : V → ℕ} {S : Finset V}
    (hpos : 0 < ∑ p ∈ S, m p) : S.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  rw [hemp, Finset.sum_empty] at hpos
  omega

private lemma q142 {n N mx sA sB sC sX sY sZ sU sV sW sUa sVb sWc sAu sBv sCw : ℕ}
    (hdense : N < 3 * n) (hmx : mx = 3 * n - N)
    (hN : N = mx + (3 * n - N) + sA + sB + sC + sX + sY + sZ + sU + sV + sW)
    (hNx : sA + sB + sC + (3 * n - N) = n)
    (hNy : mx + sU + sV + sW = n)
    (hNa : mx + sV + sW + sX + sUa = n)
    (hNb : mx + sU + sW + sY + sVb = n)
    (hNc : mx + sU + sV + sZ + sWc = n)
    (hNu : (3 * n - N) + sB + sC + sX + sAu = n)
    (hNv : (3 * n - N) + sA + sC + sY + sBv = n)
    (hNw : (3 * n - N) + sA + sB + sZ + sCw = n) :
    sA = sX ∧ sB = sY ∧ sC = sZ ∧
    sA + sB + sC + (3 * n - N) = n ∧ sU = sA ∧ sV = sB ∧ sW = sC ∧
    sUa = 0 ∧ sVb = 0 ∧ sWc = 0 ∧ sAu = 0 ∧ sBv = 0 ∧ sCw = 0 := by
  omega

private lemma q143 {n N mx sA sB sC sX sY sZ sU sV sW sUa sVb sWc sAu sBv sCw : ℕ}
    (hdense : N < 3 * n) (hmx : mx = 6 * n - 2 * N)
    (hN : N = mx + 0 + sA + sB + sC + sX + sY + sZ + sU + sV + sW)
    (hNx : sA + sB + sC + 0 = n)
    (hNa : mx + sV + sW + sX + sUa = n)
    (hNb : mx + sU + sW + sY + sVb = n)
    (hNc : mx + sU + sV + sZ + sWc = n)
    (hNu : 0 + sB + sC + sX + sAu = n)
    (hNv : 0 + sA + sC + sY + sBv = n)
    (hNw : 0 + sA + sB + sZ + sCw = n) :
    sA = sX ∧ sB = sY ∧ sC = sZ ∧
    sA + sB + sC = n ∧ sU + (3 * n - N) = sA ∧ sV + (3 * n - N) = sB ∧ sW + (3 * n - N) = sC ∧
    sUa = 0 ∧ sVb = 0 ∧ sWc = 0 ∧ sAu = 0 ∧ sBv = 0 ∧ sCw = 0 := by
  omega

private lemma q144 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (g : GlobalFourChrom G m n N) :
    GlobalWeights G m n N g := by
  have hd_pos : 1 ≤ 3 * n - N := by have := h.dense; omega
  have hN_parts :
      N = m g.x + (∑ p ∈ g.oy.toFinset, m p) +
        (∑ p ∈ g.A, m p) + (∑ p ∈ g.B, m p) + (∑ p ∈ g.C, m p) +
        (∑ p ∈ g.X, m p) + (∑ p ∈ g.Y, m p) + (∑ p ∈ g.Z, m p) +
        (∑ p ∈ g.U, m p) + (∑ p ∈ g.Vset, m p) + (∑ p ∈ g.W, m p) :=
    h.sum_m.symm.trans (q134 g m)
  have hd := g.hpart_disj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hd
  obtain ⟨⟨_, _, _, _, _, _, _, dx_U, dx_V, dx_W⟩,
          ⟨doy_A, doy_B, doy_C, _, _, _, _, _, _⟩,
          ⟨dA_B, dA_C, _, _, _, _, _, _⟩,
          ⟨dB_C, _, _, _, _, _, _⟩,
          _, _, _, _,
          ⟨dU_V, dU_W⟩,
          dV_W, _⟩ := hd
  have hNx_sum : (∑ p ∈ g.A, m p) + (∑ p ∈ g.B, m p) + (∑ p ∈ g.C, m p) +
      (∑ p ∈ g.oy.toFinset, m p) = n := by
    have hx := h.reg_m g.x
    rw [g.hNx] at hx
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨doy_A.symm, doy_B.symm⟩, doy_C.symm⟩),
        Finset.sum_union (Finset.disjoint_union_left.mpr ⟨dA_C, dB_C⟩),
        Finset.sum_union dA_B] at hx
    exact hx
  have hNa := q138 h g
  have hNb := q138 h (q133 g)
  have hNc := q138 h (q133 (q132 g))
  have hNu := q139 h g
  have hNv := q139 h (q133 g)
  have hNw := q139 h (q133 (q132 g))
  dsimp only [q133, q132] at hNb hNc hNv hNw
  have h_common :
      (∑ p ∈ g.A, m p = ∑ p ∈ g.X, m p) ∧
      (∑ p ∈ g.B, m p = ∑ p ∈ g.Y, m p) ∧
      (∑ p ∈ g.C, m p = ∑ p ∈ g.Z, m p) ∧
      (∀ y, g.oy = some y →
        (∑ p ∈ g.A, m p) + (∑ p ∈ g.B, m p) + (∑ p ∈ g.C, m p) + (3 * n - N) = n ∧
        ∑ p ∈ g.U, m p = ∑ p ∈ g.A, m p ∧
        ∑ p ∈ g.Vset, m p = ∑ p ∈ g.B, m p ∧
        ∑ p ∈ g.W, m p = ∑ p ∈ g.C, m p) ∧
      (g.oy = none →
        (∑ p ∈ g.A, m p) + (∑ p ∈ g.B, m p) + (∑ p ∈ g.C, m p) = n ∧
        (∑ p ∈ g.U, m p) + (3 * n - N) = ∑ p ∈ g.A, m p ∧
        (∑ p ∈ g.Vset, m p) + (3 * n - N) = ∑ p ∈ g.B, m p ∧
        (∑ p ∈ g.W, m p) + (3 * n - N) = ∑ p ∈ g.C, m p) ∧
      (∑ p ∈ g.U.filter (G.Adj g.a), m p = 0) ∧
      (∑ p ∈ g.Vset.filter (G.Adj g.b), m p = 0) ∧
      (∑ p ∈ g.W.filter (G.Adj g.c), m p = 0) ∧
      (∑ p ∈ g.A.filter (G.Adj g.u), m p = 0) ∧
      (∑ p ∈ g.B.filter (G.Adj g.v), m p = 0) ∧
      (∑ p ∈ g.C.filter (G.Adj g.w), m p = 0) := by
    cases hoy : g.oy with
    | some y =>
      obtain ⟨hmx, hmy⟩ := g.h_mx_dom y hoy
      have hNy_eq : G.neighborFinset y = ({g.x} : Finset V) ∪ g.U ∪ g.Vset ∪ g.W := by
        ext p
        simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_singleton]
        rw [g.hy_dom y hoy p]
        tauto
      have hNy_sum : m g.x + (∑ p ∈ g.U, m p) + (∑ p ∈ g.Vset, m p) + (∑ p ∈ g.W, m p) = n := by
        have hy := h.reg_m y
        rw [hNy_eq,
            Finset.sum_union (Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_union_left.mpr ⟨dx_W, dU_W⟩, dV_W⟩),
            Finset.sum_union (Finset.disjoint_union_left.mpr ⟨dx_V, dU_V⟩),
            Finset.sum_union dx_U, Finset.sum_singleton] at hy
        exact hy
      have hoy_sum : ∑ p ∈ g.oy.toFinset, m p = 3 * n - N := by
        rw [hoy, Option.toFinset_some, Finset.sum_singleton, hmy]
      rw [hoy_sum] at hN_parts hNx_sum hNu hNv hNw
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
        q142 h.dense hmx hN_parts hNx_sum hNy_sum hNa hNb hNc hNu hNv hNw
      exact ⟨h1, h2, h3, fun _ _ => ⟨h4, h5, h6, h7⟩, fun hnone => by simp at hnone,
        h8, h9, h10, h11, h12, h13⟩
    | none =>
      have hmx := g.h_mx_nodom hoy
      have hoy_sum : ∑ p ∈ g.oy.toFinset, m p = 0 := by
        rw [hoy, Option.toFinset_none, Finset.sum_empty]
      rw [hoy_sum] at hN_parts hNx_sum hNu hNv hNw
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
        q143 h.dense hmx hN_parts hNx_sum hNa hNb hNc hNu hNv hNw
      exact ⟨h1, h2, h3, fun _ hy' => by simp at hy', fun _ => ⟨h4, h5, h6, h7⟩,
        h8, h9, h10, h11, h12, h13⟩
  obtain ⟨hAX, hBY, hCZ, hdom, hnodom, hUa, hVb, hWc, hAu, hBv, hCw⟩ := h_common
  have hSA_pos : 0 < ∑ p ∈ g.A, m p :=
    lt_of_lt_of_le (h.pos_m g.a) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) g.haA)
  have hSB_pos : 0 < ∑ p ∈ g.B, m p :=
    lt_of_lt_of_le (h.pos_m g.b) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) g.hbB)
  have hSC_pos : 0 < ∑ p ∈ g.C, m p :=
    lt_of_lt_of_le (h.pos_m g.c) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) g.hcC)
  exact
    { hd := hd_pos
      hSA_X := hAX
      hSB_Y := hBY
      hSC_Z := hCZ
      h_dom_sums := hdom
      h_nodom_sums := hnodom
      h_no_aU := q140 h.pos_m hUa
      h_no_bV := q140 h.pos_m hVb
      h_no_cW := q140 h.pos_m hWc
      h_no_uA := q140 h.pos_m hAu
      h_no_vB := q140 h.pos_m hBv
      h_no_wC := q140 h.pos_m hCw
      hX_ne := q141 (hAX ▸ hSA_pos)
      hY_ne := q141 (hBY ▸ hSB_pos)
      hZ_ne := q141 (hCZ ▸ hSC_pos) }

/-! ### Section 3: Helper A (all six outer parts are singletons -> VegaShell) -/

private lemma q145 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (g : GlobalFourChrom G m n N) {t : V} (hta : G.Adj t g.a) (htu : G.Adj t g.u) :
    t ∈ g.X := by
  have hd := g.hpart_disj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hd
  obtain ⟨⟨_, dx_A, _, _, _, _, _, _, _, _⟩,
          _,
          ⟨_, _, _, _, _, dA_U, dA_V, dA_W⟩, _⟩ := hd
  rcases g.hpart_cover t with rfl | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
  · exact (g.h_no_edges.2.2.2.2.2.2.2.2 g.u (by simp [g.huU]) htu).elim
  · exfalso
    rcases (g.hy_dom t ht g.a).mp hta with h1 | h1 | h1 | h1
    · exact Finset.disjoint_left.mp dx_A (Finset.mem_singleton.mpr h1) g.haA
    · exact Finset.disjoint_left.mp dA_U g.haA h1
    · exact Finset.disjoint_left.mp dA_V g.haA h1
    · exact Finset.disjoint_left.mp dA_W g.haA h1
  · exact (g.h_no_edges.1 t (by simp [ht]) g.a (by simp [g.haA]) hta).elim
  · exact (g.h_no_edges.1 t (by simp [ht]) g.a (by simp [g.haA]) hta).elim
  · exact (g.h_no_edges.1 t (by simp [ht]) g.a (by simp [g.haA]) hta).elim
  · exact ht
  · exact (g.h_no_edges.2.2.2.1 t ht g.a (by simp [g.haA]) hta).elim
  · exact (g.h_no_edges.2.2.2.2.1 t ht g.a (by simp [g.haA]) hta).elim
  · exact (g.h_no_edges.2.1 t (by simp [ht]) g.u (by simp [g.huU]) htu).elim
  · exact (g.h_no_edges.2.1 t (by simp [ht]) g.u (by simp [g.huU]) htu).elim
  · exact (g.h_no_edges.2.1 t (by simp [ht]) g.u (by simp [g.huU]) htu).elim

private lemma q146 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (g : GlobalFourChrom G m n N)
    (hA : g.A = {g.a}) (hU : g.U = {g.u}) :
    ∀ u ∈ Finset.univ.filter (fun p : {p : V // p ∈ (g.X ∪ g.Y ∪ g.Z : Set V)} => p.1 ∈ g.X),
      ∀ v ∈ Finset.univ.filter (fun p : {p : V // p ∈ (g.X ∪ g.Y ∪ g.Z : Set V)} => p.1 ∈ g.X),
      (∀ t, (G.induce (g.X ∪ g.Y ∪ g.Z : Set V)).Adj u t ↔
            (G.induce (g.X ∪ g.Y ∪ g.Z : Set V)).Adj v t) → u = v := by
  have hd := g.hpart_disj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hd
  obtain ⟨⟨_, _, _, _, dx_X, _, _, _, _, _⟩,
          _, _, _, _,
          ⟨_, _, dX_U, dX_V, dX_W⟩, _⟩ := hd
  intro u hu v hv htw
  have huX : u.1 ∈ g.X := (Finset.mem_filter.mp hu).2
  have hvX : v.1 ∈ g.X := (Finset.mem_filter.mp hv).2
  apply Subtype.ext
  apply h.twin_free
  intro p
  rcases g.hpart_cover p with rfl | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · exact ⟨fun h1 => (g.h_no_edges.2.2.2.2.2.1 u.1 huX (G.adj_symm h1)).elim,
           fun h1 => (g.h_no_edges.2.2.2.2.2.1 v.1 hvX (G.adj_symm h1)).elim⟩
  · have hno : ∀ q ∈ g.X, ¬ G.Adj q p := fun q hq hqp => by
      rcases (g.hy_dom p hp q).mp (G.adj_symm hqp) with h1 | h1 | h1 | h1
      · exact Finset.disjoint_left.mp dx_X (Finset.mem_singleton.mpr h1) hq
      · exact Finset.disjoint_left.mp dX_U hq h1
      · exact Finset.disjoint_left.mp dX_V hq h1
      · exact Finset.disjoint_left.mp dX_W hq h1
    exact ⟨fun h1 => (hno u.1 huX h1).elim, fun h1 => (hno v.1 hvX h1).elim⟩
  · rw [hA, Finset.mem_singleton] at hp; subst hp
    exact ⟨fun _ => G.adj_symm (g.h_a_X v.1 hvX), fun _ => G.adj_symm (g.h_a_X u.1 huX)⟩
  · exact ⟨fun h1 => (g.h_no_edges.2.2.1 u.1 huX p (by simp [hp]) h1).elim,
           fun h1 => (g.h_no_edges.2.2.1 v.1 hvX p (by simp [hp]) h1).elim⟩
  · exact ⟨fun h1 => (g.h_no_edges.2.2.1 u.1 huX p (by simp [hp]) h1).elim,
           fun h1 => (g.h_no_edges.2.2.1 v.1 hvX p (by simp [hp]) h1).elim⟩
  · exact htw ⟨p, Or.inl (Or.inl hp)⟩
  · exact htw ⟨p, Or.inl (Or.inr hp)⟩
  · exact htw ⟨p, Or.inr hp⟩
  · rw [hU, Finset.mem_singleton] at hp; subst hp
    exact ⟨fun _ => G.adj_symm (g.h_u_X v.1 hvX), fun _ => G.adj_symm (g.h_u_X u.1 huX)⟩
  · exact ⟨fun h1 => (g.h_no_edges.2.2.1 u.1 huX p (by simp [hp]) h1).elim,
           fun h1 => (g.h_no_edges.2.2.1 v.1 hvX p (by simp [hp]) h1).elim⟩
  · exact ⟨fun h1 => (g.h_no_edges.2.2.1 u.1 huX p (by simp [hp]) h1).elim,
           fun h1 => (g.h_no_edges.2.2.1 v.1 hvX p (by simp [hp]) h1).elim⟩

private lemma q147 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (g : GlobalFourChrom G m n N)
    (gw : GlobalWeights G m n N g)
    (hA : g.A = {g.a}) (hB : g.B = {g.b}) (hC : g.C = {g.c})
    (hU : g.U = {g.u}) (hV : g.Vset = {g.v}) (hW : g.W = {g.w})
    {i : ℕ}
    (hiso :
      q64 (G.induce (g.X ∪ g.Y ∪ g.Z : Set V))
        (Finset.univ.filter fun p => p.1 ∈ g.X)
        (Finset.univ.filter fun p => p.1 ∈ g.Y)
        (Finset.univ.filter fun p => p.1 ∈ g.Z) i ∨
      q65 (G.induce (g.X ∪ g.Y ∪ g.Z : Set V))
        (Finset.univ.filter fun p => p.1 ∈ g.X)
        (Finset.univ.filter fun p => p.1 ∈ g.Y)
        (Finset.univ.filter fun p => p.1 ∈ g.Z) i ∨
      q66 (G.induce (g.X ∪ g.Y ∪ g.Z : Set V))
        (Finset.univ.filter fun p => p.1 ∈ g.X)
        (Finset.univ.filter fun p => p.1 ∈ g.Y)
        (Finset.univ.filter fun p => p.1 ∈ g.Z) i) :
    q12 G := by
  have hd := g.hpart_disj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hd
  obtain ⟨⟨dx_oy, dx_A, dx_B, dx_C, dx_X, dx_Y, dx_Z, dx_U, dx_V, dx_W⟩,
          ⟨doy_A, doy_B, doy_C, doy_X, doy_Y, doy_Z, doy_U, doy_V, doy_W⟩,
          ⟨dA_B, dA_C, dA_X, dA_Y, dA_Z, dA_U, dA_V, dA_W⟩,
          ⟨dB_C, dB_X, dB_Y, dB_Z, dB_U, dB_V, dB_W⟩,
          ⟨dC_X, dC_Y, dC_Z, dC_U, dC_V, dC_W⟩,
          ⟨dX_Y, dX_Z, dX_U, dX_V, dX_W⟩,
          ⟨dY_Z, dY_U, dY_V, dY_W⟩,
          ⟨dZ_U, dZ_V, dZ_W⟩,
          ⟨dU_V, dU_W⟩,
          dV_W, _⟩ := hd
  have houter_nodup : ([g.x, g.a, g.b, g.c, g.u, g.v, g.w] ++ g.oy.toList).Nodup := by
    have hbase : ([g.x, g.a, g.b, g.c, g.u, g.v, g.w] : List V).Nodup := by
      have ne_of : ∀ {S T : Finset V} {p q : V}, Disjoint S T → p ∈ S → q ∈ T → p ≠ q :=
        fun hST hp hq heq => Finset.disjoint_left.mp hST hp (heq ▸ hq)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨ne_of dx_A (by simp) g.haA, ne_of dx_B (by simp) g.hbB,
               ne_of dx_C (by simp) g.hcC, ne_of dx_U (by simp) g.huU,
               ne_of dx_V (by simp) g.hvV, ne_of dx_W (by simp) g.hwW⟩,
              ⟨ne_of dA_B g.haA g.hbB, ne_of dA_C g.haA g.hcC,
               ne_of dA_U g.haA g.huU, ne_of dA_V g.haA g.hvV,
               ne_of dA_W g.haA g.hwW⟩,
              ⟨ne_of dB_C g.hbB g.hcC, ne_of dB_U g.hbB g.huU,
               ne_of dB_V g.hbB g.hvV, ne_of dB_W g.hbB g.hwW⟩,
              ⟨ne_of dC_U g.hcC g.huU, ne_of dC_V g.hcC g.hvV,
               ne_of dC_W g.hcC g.hwW⟩,
              ⟨ne_of dU_V g.huU g.hvV, ne_of dU_W g.huU g.hwW⟩,
              ne_of dV_W g.hvV g.hwW⟩
    cases hoy : g.oy with
    | none => simpa using hbase
    | some y =>
      rw [List.nodup_append]
      refine ⟨hbase, by simp, ?_⟩
      intro p hp q hq heq
      have hqy : q = y := by simpa using hq
      subst hqy; subst heq
      have hy_mem : p ∈ g.oy.toFinset := by rw [hoy]; simp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.disjoint_left.mp dx_oy (by simp) hy_mem
      · exact Finset.disjoint_left.mp doy_A hy_mem g.haA
      · exact Finset.disjoint_left.mp doy_B hy_mem g.hbB
      · exact Finset.disjoint_left.mp doy_C hy_mem g.hcC
      · exact Finset.disjoint_left.mp doy_U hy_mem g.huU
      · exact Finset.disjoint_left.mp doy_V hy_mem g.hvV
      · exact Finset.disjoint_left.mp doy_W hy_mem g.hwW
  have hdisj_L : ∀ (T : Finset V),
      Disjoint ({g.x} : Finset V) T → Disjoint g.oy.toFinset T →
      Disjoint g.A T → Disjoint g.B T → Disjoint g.C T →
      Disjoint T g.U → Disjoint T g.Vset → Disjoint T g.W →
      ∀ p ∈ [g.x, g.a, g.b, g.c, g.u, g.v, g.w] ++ g.oy.toList, p ∉ T := by
    intro T d1 d2 d3 d4 d5 d6 d7 d8 p hp hpT
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Option.mem_toList] at hp
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hp
    · exact Finset.disjoint_left.mp d1 (by simp) hpT
    · exact Finset.disjoint_left.mp d3 g.haA hpT
    · exact Finset.disjoint_left.mp d4 g.hbB hpT
    · exact Finset.disjoint_left.mp d5 g.hcC hpT
    · exact Finset.disjoint_left.mp d6 hpT g.huU
    · exact Finset.disjoint_left.mp d7 hpT g.hvV
    · exact Finset.disjoint_left.mp d8 hpT g.hwW
    · exact Finset.disjoint_left.mp d2 (Option.mem_toFinset.mpr hp) hpT
  have hcover : ∀ p : V, p ∈ [g.x, g.a, g.b, g.c, g.u, g.v, g.w] ++ g.oy.toList ∨
      p ∈ g.X ∨ p ∈ g.Y ∨ p ∈ g.Z := by
    intro p
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Option.mem_toList]
    rcases g.hpart_cover p with rfl | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · left; left; left; rfl
    · left; right; exact hp
    · rw [hA, Finset.mem_singleton] at hp; left; left; simp [hp]
    · rw [hB, Finset.mem_singleton] at hp; left; left; simp [hp]
    · rw [hC, Finset.mem_singleton] at hp; left; left; simp [hp]
    · right; left; exact hp
    · right; right; left; exact hp
    · right; right; right; exact hp
    · rw [hU, Finset.mem_singleton] at hp; left; left; simp [hp]
    · rw [hV, Finset.mem_singleton] at hp; left; left; simp [hp]
    · rw [hW, Finset.mem_singleton] at hp; left; left; simp [hp]
  have hadj_x : ∀ p : V, G.Adj g.x p ↔ p = g.a ∨ p = g.b ∨ p = g.c ∨ g.oy = some p := by
    intro p
    rw [← G.mem_neighborFinset, g.hNx, hA, hB, hC]
    simp [Option.mem_toFinset]
  have hadj_y : ∀ y : V, g.oy = some y → ∀ p : V, G.Adj y p ↔ p = g.x ∨ p = g.u ∨ p = g.v ∨ p = g.w := by
    intro y hy p
    rw [g.hy_dom y hy p, hU, hV, hW]
    simp
  have hadj_a : ∀ p : V, G.Adj g.a p ↔ p = g.x ∨ p = g.v ∨ p = g.w ∨ p ∈ g.X := by
    intro p
    rw [q136 g p, hV, hW]
    simp only [Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl | hp | ⟨hpU, had⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hp))
      · exact (gw.h_no_aU p hpU had).elim
    · rintro (rfl | rfl | rfl | hp)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
  have hadj_b : ∀ p : V, G.Adj g.b p ↔ p = g.x ∨ p = g.u ∨ p = g.w ∨ p ∈ g.Y := by
    intro p
    have hb := q136 (q133 g) p
    dsimp only [q133] at hb
    rw [hb, hU, hW]
    simp only [Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl | hp | ⟨hpV, had⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hp))
      · exact (gw.h_no_bV p hpV had).elim
    · rintro (rfl | rfl | rfl | hp)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
  have hadj_c : ∀ p : V, G.Adj g.c p ↔ p = g.x ∨ p = g.u ∨ p = g.v ∨ p ∈ g.Z := by
    intro p
    have hc := q136 (q133 (q132 g)) p
    dsimp only [q133, q132] at hc
    rw [hc, hU, hV]
    simp only [Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl | hp | ⟨hpW, had⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hp))
      · exact (gw.h_no_cW p hpW had).elim
    · rintro (rfl | rfl | rfl | hp)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
  have hadj_u : ∀ p : V, G.Adj g.u p ↔ g.oy = some p ∨ p = g.b ∨ p = g.c ∨ p ∈ g.X := by
    intro p
    rw [q137 g p, hB, hC]
    simp only [Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (hp | rfl | rfl | hp | ⟨hpA, had⟩)
      · exact Or.inl hp
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hp))
      · exact (gw.h_no_uA p hpA had).elim
    · rintro (hp | rfl | rfl | hp)
      · exact Or.inl hp
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
  have hadj_v : ∀ p : V, G.Adj g.v p ↔ g.oy = some p ∨ p = g.a ∨ p = g.c ∨ p ∈ g.Y := by
    intro p
    have hv := q137 (q133 g) p
    dsimp only [q133] at hv
    rw [hv, hA, hC]
    simp only [Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (hp | rfl | rfl | hp | ⟨hpB, had⟩)
      · exact Or.inl hp
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hp))
      · exact (gw.h_no_vB p hpB had).elim
    · rintro (hp | rfl | rfl | hp)
      · exact Or.inl hp
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
  have hadj_w : ∀ p : V, G.Adj g.w p ↔ g.oy = some p ∨ p = g.a ∨ p = g.b ∨ p ∈ g.Z := by
    intro p
    have hw := q137 (q133 (q132 g)) p
    dsimp only [q133, q132] at hw
    rw [hw, hA, hB]
    simp only [Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (hp | rfl | rfl | hp | ⟨hpC, had⟩)
      · exact Or.inl hp
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hp))
      · exact (gw.h_no_wC p hpC had).elim
    · rintro (hp | rfl | rfl | hp)
      · exact Or.inl hp
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
  let eqSet : {p : V // p ∈ (g.X ∪ g.Y ∪ g.Z : Set V)} ≃ {p : V // p ∈ g.X ∪ g.Y ∪ g.Z} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [Set.mem_union, Finset.mem_coe, Finset.mem_union])
  rcases hiso with ⟨hi1, e, hadj, hpart⟩ | ⟨hi1, e, hadj, hpart⟩ | hisoD
  · have hi2 : 2 ≤ i := by
      obtain ⟨z, hz⟩ := gw.hZ_ne
      let z' : {p : V // p ∈ (g.X ∪ g.Y ∪ g.Z : Set V)} := ⟨z, Or.inr hz⟩
      let s := e.symm z'
      have hs2 : q7 i s = 2 := by
        have hmem : e s ∈ Finset.univ.filter (fun p : {p : V // p ∈ (g.X ∪ g.Y ∪ g.Z : Set V)} => p.1 ∈ g.Z) := by
          rw [e.apply_symm_apply]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
        exact (hpart s).2.2.mp hmem
      have := (Oe182084_Mod2.q17 i s).mp hs2
      have := s.isLt
      omega
    let S : VegaShell G i g.oy.isSome false :=
      { hi := hi2
        x := g.x, a := g.a, b := g.b, c := g.c, u := g.u, v := g.v, w := g.w, oy := g.oy
        hoy := rfl, X := g.X, Y := g.Y, Z := g.Z
        outer_nodup := houter_nodup
        disj_outer_X := hdisj_L g.X dx_X doy_X dA_X dB_X dC_X dX_U dX_V dX_W
        disj_outer_Y := hdisj_L g.Y dx_Y doy_Y dA_Y dB_Y dC_Y dY_U dY_V dY_W
        disj_outer_Z := hdisj_L g.Z dx_Z doy_Z dA_Z dB_Z dC_Z dZ_U dZ_V dZ_W
        disj_XY := dX_Y, disj_XZ := dX_Z, disj_YZ := dY_Z
        cover := hcover
        adj_x := hadj_x, adj_y := hadj_y, adj_a := hadj_a, adj_b := hadj_b, adj_c := hadj_c
        adj_u := hadj_u, adj_v := hadj_v, adj_w := hadj_w
        inner_iso := Or.inl ⟨rfl, e.trans eqSet,
          fun s t => hadj s t,
          fun s => by
            have hp := hpart s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact hp⟩ }
    exact q48 S
  · have hi2 : 2 ≤ i := by
      obtain ⟨y, hy⟩ := gw.hY_ne
      let y' : {p : V // p ∈ (g.X ∪ g.Y ∪ g.Z : Set V)} := ⟨y, Or.inl (Or.inr hy)⟩
      let s := e.symm y'
      have hs1 : q7 i s.1 = 1 := by
        have hmem : e s ∈ Finset.univ.filter (fun p : {p : V // p ∈ (g.X ∪ g.Y ∪ g.Z : Set V)} => p.1 ∈ g.Y) := by
          rw [e.apply_symm_apply]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
        exact (hpart s).2.1.mp hmem
      have ⟨h1, h2⟩ := (Oe182084_Mod2.q16 i s.1).mp hs1
      have hne := s.2
      omega
    let S : VegaShell G i g.oy.isSome true :=
      { hi := hi2
        x := g.x, a := g.a, b := g.b, c := g.c, u := g.u, v := g.v, w := g.w, oy := g.oy
        hoy := rfl, X := g.X, Y := g.Y, Z := g.Z
        outer_nodup := houter_nodup
        disj_outer_X := hdisj_L g.X dx_X doy_X dA_X dB_X dC_X dX_U dX_V dX_W
        disj_outer_Y := hdisj_L g.Y dx_Y doy_Y dA_Y dB_Y dC_Y dY_U dY_V dY_W
        disj_outer_Z := hdisj_L g.Z dx_Z doy_Z dA_Z dB_Z dC_Z dZ_U dZ_V dZ_W
        disj_XY := dX_Y, disj_XZ := dX_Z, disj_YZ := dY_Z
        cover := hcover
        adj_x := hadj_x, adj_y := hadj_y, adj_a := hadj_a, adj_b := hadj_b, adj_c := hadj_c
        adj_u := hadj_u, adj_v := hadj_v, adj_w := hadj_w
        inner_iso := Or.inr ⟨rfl, e.trans eqSet,
          fun s t => hadj s t,
          fun s => by
            have hp := hpart s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact hp⟩ }
    exact q48 S
  · exfalso
    have hX'_ne : (Finset.univ.filter fun p : {p : V // p ∈ (g.X ∪ g.Y ∪ g.Z : Set V)} => p.1 ∈ g.X).Nonempty := by
      obtain ⟨x0, hx0⟩ := gw.hX_ne
      exact ⟨⟨x0, Or.inl (Or.inl hx0)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩⟩
    have hi2 : 2 ≤ i := q95 _ _ _ _ i hisoD hX'_ne
    obtain ⟨⟨x1, hx1, hx1_ind⟩, ⟨y1, hy1, hy1_ind⟩⟩ := q94 _ _ _ _ i hisoD hi2
    have hx1X : x1.1 ∈ g.X := (Finset.mem_filter.mp hx1).2
    have hy1Y : y1.1 ∈ g.Y := (Finset.mem_filter.mp hy1).2
    obtain ⟨t, ht⟩ := q123 h
      (g.h_a_X x1.1 hx1X)
      (G.adj_symm (g.h_u_X x1.1 hx1X))
      (G.adj_symm (g.hBU g.b g.hbB g.u g.huU))
      (g.h_b_Y y1.1 hy1Y)
      (G.adj_symm (g.h_v_Y y1.1 hy1Y))
      (G.adj_symm (g.hAV g.a g.haA g.v g.hvV))
    rcases ht with ⟨hta, htu, hty1⟩ | ⟨htx1, htb, htv⟩
    · have htX : t ∈ g.X := q145 g hta htu
      exact hy1_ind ⟨t, Or.inl (Or.inl htX)⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htX⟩)
        (G.adj_symm hty1)
    · have htY : t ∈ g.Y := q145 (q133 g) htb htv
      exact hx1_ind ⟨t, Or.inl (Or.inr htY)⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htY⟩)
        (G.adj_symm htx1)

private lemma q148 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y Z P Q R : Finset V} {i : ℕ}
    (hset : (X ∪ Y ∪ Z : Set V) = (P ∪ Q ∪ R : Set V))
    (hiso :
      q64 (G.induce (X ∪ Y ∪ Z : Set V))
        (Finset.univ.filter fun p => p.1 ∈ P)
        (Finset.univ.filter fun p => p.1 ∈ Q)
        (Finset.univ.filter fun p => p.1 ∈ R) i ∨
      q65 (G.induce (X ∪ Y ∪ Z : Set V))
        (Finset.univ.filter fun p => p.1 ∈ P)
        (Finset.univ.filter fun p => p.1 ∈ Q)
        (Finset.univ.filter fun p => p.1 ∈ R) i ∨
      q66 (G.induce (X ∪ Y ∪ Z : Set V))
        (Finset.univ.filter fun p => p.1 ∈ P)
        (Finset.univ.filter fun p => p.1 ∈ Q)
        (Finset.univ.filter fun p => p.1 ∈ R) i) :
    q64 (G.induce (P ∪ Q ∪ R : Set V))
      (Finset.univ.filter fun p => p.1 ∈ P)
      (Finset.univ.filter fun p => p.1 ∈ Q)
      (Finset.univ.filter fun p => p.1 ∈ R) i ∨
    q65 (G.induce (P ∪ Q ∪ R : Set V))
      (Finset.univ.filter fun p => p.1 ∈ P)
      (Finset.univ.filter fun p => p.1 ∈ Q)
      (Finset.univ.filter fun p => p.1 ∈ R) i ∨
    q66 (G.induce (P ∪ Q ∪ R : Set V))
      (Finset.univ.filter fun p => p.1 ∈ P)
      (Finset.univ.filter fun p => p.1 ∈ Q)
      (Finset.univ.filter fun p => p.1 ∈ R) i := by
  let eqS : {p : V // p ∈ (X ∪ Y ∪ Z : Set V)} ≃ {p : V // p ∈ (P ∪ Q ∪ R : Set V)} :=
    Equiv.setCongr hset
  rcases hiso with ⟨hi, e, hadj, hpart⟩ | ⟨hi, e, hadj, hpart⟩ | ⟨hi, e, hadj, hpart⟩
  · left
    refine ⟨hi, e.trans eqS, fun s t => hadj s t, fun s => ?_⟩
    have hp := hpart s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · right; left
    refine ⟨hi, e.trans eqS, fun s t => hadj s t, fun s => ?_⟩
    have hp := hpart s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · right; right
    refine ⟨hi, e.trans eqS, fun s t => hadj s t, fun s => ?_⟩
    have hp := hpart s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp

private lemma q149 {V : Type*} (X Y Z : Finset V) :
    (Y ∪ X ∪ Z : Set V) = (X ∪ Y ∪ Z : Set V) := by
  ext p; simp only [Set.mem_union, Finset.mem_coe]; tauto

private lemma q150 {V : Type*} (X Y Z : Finset V) :
    (X ∪ Z ∪ Y : Set V) = (X ∪ Y ∪ Z : Set V) := by
  ext p; simp only [Set.mem_union, Finset.mem_coe]; tauto

private lemma q151 {V : Type*} (X Y Z : Finset V) :
    (Y ∪ Z ∪ X : Set V) = (X ∪ Y ∪ Z : Set V) := by
  ext p; simp only [Set.mem_union, Finset.mem_coe]; tauto

private lemma q152 {V : Type*} (X Y Z : Finset V) :
    (Z ∪ X ∪ Y : Set V) = (X ∪ Y ∪ Z : Set V) := by
  ext p; simp only [Set.mem_union, Finset.mem_coe]; tauto

private lemma q153 {V : Type*} (X Y Z : Finset V) :
    (Z ∪ Y ∪ X : Set V) = (X ∪ Y ∪ Z : Set V) := by
  ext p; simp only [Set.mem_union, Finset.mem_coe]; tauto

private lemma q154 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (g : GlobalFourChrom G m n N)
    (hA : g.A = {g.a}) (hB : g.B = {g.b}) (hC : g.C = {g.c})
    (hU : g.U = {g.u}) (hV : g.Vset = {g.v}) (hW : g.W = {g.w}) :
    q12 G := by
  have hT : q13 (G.induce (g.X ∪ g.Y ∪ g.Z : Set V))
      (Finset.univ.filter fun p => p.1 ∈ g.X)
      (Finset.univ.filter fun p => p.1 ∈ g.Y)
      (Finset.univ.filter fun p => p.1 ∈ g.Z) := by
    refine ⟨q146 h g hA hU, ?_, ?_⟩
    · intro u hu v hv htw
      have htf := q146 h (q133 g) hB hV
      dsimp only [q133] at htf
      let eqS : {p : V // p ∈ (g.X ∪ g.Y ∪ g.Z : Set V)} ≃ {p : V // p ∈ (g.Y ∪ g.X ∪ g.Z : Set V)} :=
        Equiv.setCongr (q149 g.X g.Y g.Z).symm
      have heq := htf (eqS u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (eqS v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
        (fun t => htw (eqS.symm t))
      exact eqS.injective heq
    · intro u hu v hv htw
      have htf := q146 h (q133 (q132 g)) hC hW
      dsimp only [q133, q132] at htf
      let eqS : {p : V // p ∈ (g.X ∪ g.Y ∪ g.Z : Set V)} ≃ {p : V // p ∈ (g.Z ∪ g.X ∪ g.Y : Set V)} :=
        Equiv.setCongr (q152 g.X g.Y g.Z).symm
      have heq := htf (eqS u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (eqS v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
        (fun t => htw (eqS.symm t))
      exact eqS.injective heq
  obtain ⟨P, Q, R, hperm, i, hiso⟩ :=
    q93 (G.induce (g.X ∪ g.Y ∪ g.Z : Set V)) _ _ _
      g.hXYZ hT (fun u v w h1 h2 => h.tri_free u.1 v.1 w.1 h1 h2)
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact q147 h g (q144 h g) hA hB hC hU hV hW hiso
  · exact q147 h (q132 g) (q144 h (q132 g))
      hA hC hB hU hW hV
      (q148 (q150 g.X g.Y g.Z).symm hiso)
  · exact q147 h (q133 g) (q144 h (q133 g))
      hB hA hC hV hU hW
      (q148 (q149 g.X g.Y g.Z).symm hiso)
  · exact q147 h (q132 (q133 g))
      (q144 h (q132 (q133 g))) hB hC hA hV hW hU
      (q148 (q151 g.X g.Y g.Z).symm hiso)
  · exact q147 h (q133 (q132 g))
      (q144 h (q133 (q132 g))) hC hA hB hW hU hV
      (q148 (q152 g.X g.Y g.Z).symm hiso)
  · exact q147 h (q133 (q132 (q133 g)))
      (q144 h (q133 (q132 (q133 g)))) hC hB hA hW hV hU
      (q148 (q153 g.X g.Y g.Z).symm hiso)

/-! ### Section 4: Helper B (dominated re-embedding into VegaShell G i false false) -/

private lemma q155 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {P Q R : Finset W}
    (hP_ne : P.Nonempty) (hQ_ne : Q.Nonempty) (hR_ne : R.Nonempty)
    (hP_ind_Q : ∃ p ∈ P, ∀ q ∈ Q, ¬ H.Adj p q)
    (hQ_ind_P : ∃ q ∈ Q, ∀ p ∈ P, ¬ H.Adj q p)
    {A B C : Finset W}
    (hperm : (A = P ∧ B = Q ∧ C = R) ∨ (A = P ∧ B = R ∧ C = Q) ∨
             (A = Q ∧ B = P ∧ C = R) ∨ (A = Q ∧ B = R ∧ C = P) ∨
             (A = R ∧ B = P ∧ C = Q) ∨ (A = R ∧ B = Q ∧ C = P))
    {i : ℕ}
    (hiso : q64 H A B C i ∨ q65 H A B C i ∨ q66 H A B C i) :
    2 ≤ i ∧ q66 H P Q R i := by
  have hABC_ne : A.Nonempty ∧ B.Nonempty ∧ C.Nonempty := by
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    exact ⟨by assumption, by assumption, by assumption⟩
  rcases hiso with ⟨hi1, e, hadj, hpart⟩ | ⟨hi1, e, hadj, hpart⟩ | hisoD
  · exfalso
    have hi2 : 2 ≤ i := by
      obtain ⟨c, hc⟩ := hABC_ne.2.2
      let s := e.symm c
      have hs2 := (Oe182084_Mod2.q17 i s).mp
        ((hpart s).2.2.mp (by rw [e.apply_symm_apply]; exact hc))
      have := s.isLt
      omega
    have hAB : ∀ a ∈ A, ∃ b ∈ B, H.Adj a b := by
      intro a ha
      let s := e.symm a
      have hs0 := (Oe182084_Mod2.q15 i s).mp
        ((hpart s).1.mp (by rw [e.apply_symm_apply]; exact ha))
      let t : Fin (3 * i - 1) := ⟨s.val + i, by omega⟩
      have htB : e t ∈ B := (hpart t).2.1.mpr
        ((Oe182084_Mod2.q16 i t).mpr ⟨by dsimp [t]; omega, by dsimp [t]; omega⟩)
      have hst : (q6 i).Adj s t := by
        rw [Oe182084_Mod2.q14]; left; dsimp [t]; omega
      exact ⟨e t, htB, by simpa [s] using (hadj s t).mp hst⟩
    have hCA : ∀ c ∈ C, ∃ a ∈ A, H.Adj c a := by
      intro c hc
      let s := e.symm c
      have hs2 := (Oe182084_Mod2.q17 i s).mp
        ((hpart s).2.2.mp (by rw [e.apply_symm_apply]; exact hc))
      have hslt := s.isLt
      let t : Fin (3 * i - 1) := ⟨s.val - (2 * i - 1), by omega⟩
      have htA : e t ∈ A := (hpart t).1.mpr
        ((Oe182084_Mod2.q15 i t).mpr (by dsimp [t]; omega))
      have hst : (q6 i).Adj s t := by
        rw [Oe182084_Mod2.q14]; right; dsimp [t]; omega
      exact ⟨e t, htA, by simpa [s] using (hadj s t).mp hst⟩
    have hCB : ∀ c ∈ C, ∃ b ∈ B, H.Adj c b := by
      intro c hc
      let s := e.symm c
      have hs2 := (Oe182084_Mod2.q17 i s).mp
        ((hpart s).2.2.mp (by rw [e.apply_symm_apply]; exact hc))
      have hslt := s.isLt
      let t : Fin (3 * i - 1) := ⟨s.val - i, by omega⟩
      have htB : e t ∈ B := (hpart t).2.1.mpr
        ((Oe182084_Mod2.q16 i t).mpr ⟨by dsimp [t]; omega, by dsimp [t]; omega⟩)
      have hst : (q6 i).Adj s t := by
        rw [Oe182084_Mod2.q14]; right; dsimp [t]; omega
      exact ⟨e t, htB, by simpa [s] using (hadj s t).mp hst⟩
    obtain ⟨p0, hp0, hp0_ind⟩ := hP_ind_Q
    obtain ⟨q0, hq0, hq0_ind⟩ := hQ_ind_P
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨q, hq, had⟩ := hAB p0 hp0; exact hp0_ind q hq had
    · obtain ⟨p, hp, had⟩ := hCA q0 hq0; exact hq0_ind p hp had
    · obtain ⟨p, hp, had⟩ := hAB q0 hq0; exact hq0_ind p hp had
    · obtain ⟨q, hq, had⟩ := hCA p0 hp0; exact hp0_ind q hq had
    · obtain ⟨p, hp, had⟩ := hCB q0 hq0; exact hq0_ind p hp had
    · obtain ⟨q, hq, had⟩ := hCB p0 hp0; exact hp0_ind q hq had
  · exfalso
    have hi2 : 2 ≤ i := by
      obtain ⟨b, hb⟩ := hABC_ne.2.1
      let s := e.symm b
      have ⟨hs1, hs2⟩ := (Oe182084_Mod2.q16 i s.1).mp
        ((hpart s).2.1.mp (by rw [e.apply_symm_apply]; exact hb))
      have hne := s.2
      omega
    have hBA : ∀ b ∈ B, ∃ a ∈ A, H.Adj b a := by
      intro b hb
      let s := e.symm b
      have ⟨hs1, hs2⟩ := (Oe182084_Mod2.q16 i s.1).mp
        ((hpart s).2.1.mp (by rw [e.apply_symm_apply]; exact hb))
      have hne := s.2
      let t : q8 i := ⟨⟨s.1.val - i, by omega⟩, by dsimp; omega⟩
      have htA : e t ∈ A := (hpart t).1.mpr
        ((Oe182084_Mod2.q15 i t.1).mpr (by dsimp [t]; omega))
      have hst : (q10 i).Adj s t := by
        change (q6 i).Adj s.1 t.1
        rw [Oe182084_Mod2.q14]; right; dsimp [t]; omega
      exact ⟨e t, htA, by simpa [s] using (hadj s t).mp hst⟩
    have hBC : ∀ b ∈ B, ∃ c ∈ C, H.Adj b c := by
      intro b hb
      let s := e.symm b
      have ⟨hs1, hs2⟩ := (Oe182084_Mod2.q16 i s.1).mp
        ((hpart s).2.1.mp (by rw [e.apply_symm_apply]; exact hb))
      have hne := s.2
      let t : q8 i := ⟨⟨s.1.val + i, by omega⟩, by dsimp; omega⟩
      have htC : e t ∈ C := (hpart t).2.2.mpr
        ((Oe182084_Mod2.q17 i t.1).mpr (by dsimp [t]; omega))
      have hst : (q10 i).Adj s t := by
        change (q6 i).Adj s.1 t.1
        rw [Oe182084_Mod2.q14]; left; dsimp [t]; omega
      exact ⟨e t, htC, by simpa [s] using (hadj s t).mp hst⟩
    have hCA : ∀ c ∈ C, ∃ a ∈ A, H.Adj c a := by
      intro c hc
      let s := e.symm c
      have hs2 := (Oe182084_Mod2.q17 i s.1).mp
        ((hpart s).2.2.mp (by rw [e.apply_symm_apply]; exact hc))
      have hslt := s.1.isLt
      let t : q8 i := ⟨⟨s.1.val - (2 * i - 1), by omega⟩, by dsimp; omega⟩
      have htA : e t ∈ A := (hpart t).1.mpr
        ((Oe182084_Mod2.q15 i t.1).mpr (by dsimp [t]; omega))
      have hst : (q10 i).Adj s t := by
        change (q6 i).Adj s.1 t.1
        rw [Oe182084_Mod2.q14]; right; dsimp [t]; omega
      exact ⟨e t, htA, by simpa [s] using (hadj s t).mp hst⟩
    obtain ⟨p0, hp0, hp0_ind⟩ := hP_ind_Q
    obtain ⟨q0, hq0, hq0_ind⟩ := hQ_ind_P
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨p, hp, had⟩ := hBA q0 hq0; exact hq0_ind p hp had
    · obtain ⟨p, hp, had⟩ := hCA q0 hq0; exact hq0_ind p hp had
    · obtain ⟨q, hq, had⟩ := hBA p0 hp0; exact hp0_ind q hq had
    · obtain ⟨q, hq, had⟩ := hCA p0 hp0; exact hp0_ind q hq had
    · obtain ⟨q, hq, had⟩ := hBC p0 hp0; exact hp0_ind q hq had
    · obtain ⟨p, hp, had⟩ := hBC q0 hq0; exact hq0_ind p hp had
  · have hi2 : 2 ≤ i := q95 H A B C i hisoD hABC_ne.1
    rcases hisoD with ⟨hi1, e, hadj, hpart⟩
    have hCA : ∀ c ∈ C, ∃ a ∈ A, H.Adj c a := by
      intro c hc
      let s := e.symm c
      have hs2 := (Oe182084_Mod2.q17 i s.1).mp
        ((hpart s).2.2.mp (by rw [e.apply_symm_apply]; exact hc))
      have hslt := s.1.isLt
      let t : q9 i := ⟨⟨s.1.val - (2 * i - 1), by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩
      have htA : e t ∈ A := (hpart t).1.mpr
        ((Oe182084_Mod2.q15 i t.1).mpr (by dsimp [t]; omega))
      have hst : (q11 i).Adj s t := by
        change (q6 i).Adj s.1 t.1
        rw [Oe182084_Mod2.q14]; right; dsimp [t]; omega
      exact ⟨e t, htA, by simpa [s] using (hadj s t).mp hst⟩
    have hCB : ∀ c ∈ C, ∃ b ∈ B, H.Adj c b := by
      intro c hc
      let s := e.symm c
      have hs2 := (Oe182084_Mod2.q17 i s.1).mp
        ((hpart s).2.2.mp (by rw [e.apply_symm_apply]; exact hc))
      have hslt := s.1.isLt
      let t : q9 i := ⟨⟨s.1.val - i, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩
      have htB : e t ∈ B := (hpart t).2.1.mpr
        ((Oe182084_Mod2.q16 i t.1).mpr ⟨by dsimp [t]; omega, by dsimp [t]; omega⟩)
      have hst : (q11 i).Adj s t := by
        change (q6 i).Adj s.1 t.1
        rw [Oe182084_Mod2.q14]; right; dsimp [t]; omega
      exact ⟨e t, htB, by simpa [s] using (hadj s t).mp hst⟩
    obtain ⟨p0, hp0, hp0_ind⟩ := hP_ind_Q
    obtain ⟨q0, hq0, hq0_ind⟩ := hQ_ind_P
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨hi2, hi1, e, hadj, hpart⟩
    · exfalso; obtain ⟨p, hp, had⟩ := hCA q0 hq0; exact hq0_ind p hp had
    · exact ⟨hi2, q69 ⟨hi1, e, hadj, hpart⟩⟩
    · exfalso; obtain ⟨q, hq, had⟩ := hCA p0 hp0; exact hp0_ind q hq had
    · exfalso; obtain ⟨p, hp, had⟩ := hCB q0 hq0; exact hq0_ind p hp had
    · exfalso; obtain ⟨q, hq, had⟩ := hCB p0 hp0; exact hp0_ind q hq had

private def q156 {V : Type*} [DecidableEq V] {i : ℕ}
    {C Z W : Finset V} {x y : V}
    (e : q9 i ≃ {p : V // p ∈ (C ∪ Z ∪ W : Set V)})
    (s : Fin (3 * i - 1)) : {p : V // p ∈ insert x W ∪ insert y C ∪ Z} :=
  if h0 : s.val = 0 then
    ⟨x, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))⟩
  else if h1 : s.val = 2 * i - 1 then
    ⟨y, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))⟩
  else
    ⟨(e ⟨s, h0, h1⟩).1, by
      have hmem := (e ⟨s, h0, h1⟩).2
      simp only [Set.mem_union, Finset.mem_coe] at hmem
      simp only [Finset.mem_union, Finset.mem_insert]
      rcases hmem with (hc | hz) | hw
      · exact Or.inl (Or.inr (Or.inr hc))
      · exact Or.inr hz
      · exact Or.inl (Or.inl (Or.inr hw))⟩

private noncomputable def q157 {V : Type*} [DecidableEq V] {i : ℕ} (hi2 : 2 ≤ i)
    {C Z W : Finset V} {x y : V}
    (hxy_ne : x ≠ y)
    (hx_not : x ∉ (C ∪ Z ∪ W : Set V)) (hy_not : y ∉ (C ∪ Z ∪ W : Set V))
    (e : q9 i ≃ {p : V // p ∈ (C ∪ Z ∪ W : Set V)}) :
    Fin (3 * i - 1) ≃ {p : V // p ∈ insert x W ∪ insert y C ∪ Z} :=
  Equiv.ofBijective (q156 e) <| by
    constructor
    · intro s t heq
      have hval := congrArg Subtype.val heq
      dsimp only [q156] at hval
      by_cases hs0 : s.val = 0
      · rw [dif_pos hs0] at hval
        by_cases ht0 : t.val = 0
        · exact Fin.ext (hs0.trans ht0.symm)
        · by_cases ht1 : t.val = 2 * i - 1
          · rw [dif_neg ht0, dif_pos ht1] at hval; dsimp only at hval; exact (hxy_ne hval).elim
          · rw [dif_neg ht0, dif_neg ht1] at hval; dsimp only at hval
            exact (hx_not (hval.symm ▸ (e ⟨t, ht0, ht1⟩).2)).elim
      · by_cases hs1 : s.val = 2 * i - 1
        · rw [dif_neg hs0, dif_pos hs1] at hval
          by_cases ht0 : t.val = 0
          · rw [dif_pos ht0] at hval; dsimp only at hval; exact (hxy_ne hval.symm).elim
          · by_cases ht1 : t.val = 2 * i - 1
            · exact Fin.ext (hs1.trans ht1.symm)
            · rw [dif_neg ht0, dif_neg ht1] at hval; dsimp only at hval
              exact (hy_not (hval.symm ▸ (e ⟨t, ht0, ht1⟩).2)).elim
        · rw [dif_neg hs0, dif_neg hs1] at hval
          by_cases ht0 : t.val = 0
          · rw [dif_pos ht0] at hval; dsimp only at hval
            exact (hx_not (hval ▸ (e ⟨s, hs0, hs1⟩).2)).elim
          · by_cases ht1 : t.val = 2 * i - 1
            · rw [dif_neg ht0, dif_pos ht1] at hval; dsimp only at hval
              exact (hy_not (hval ▸ (e ⟨s, hs0, hs1⟩).2)).elim
            · rw [dif_neg ht0, dif_neg ht1] at hval; dsimp only at hval
              have hst : (⟨s, hs0, hs1⟩ : q9 i) = ⟨t, ht0, ht1⟩ :=
                e.injective (Subtype.ext hval)
              exact congrArg Subtype.val hst
    · intro p
      by_cases hx : p.1 = x
      · refine ⟨⟨0, by omega⟩, Subtype.ext ?_⟩
        dsimp only [q156]
        rw [dif_pos rfl]; exact hx.symm
      · by_cases hy : p.1 = y
        · refine ⟨⟨2 * i - 1, by omega⟩, Subtype.ext ?_⟩
          dsimp only [q156]
          have hne0 : (⟨2 * i - 1, by omega⟩ : Fin (3 * i - 1)).val ≠ 0 := by dsimp; omega
          rw [dif_neg hne0, dif_pos rfl]; exact hy.symm
        · have hp : p.1 ∈ (C ∪ Z ∪ W : Set V) := by
            have hmem := p.2
            simp only [Finset.mem_union, Finset.mem_insert] at hmem
            simp only [Set.mem_union, Finset.mem_coe]
            rcases hmem with ((h1 | hw) | (h2 | hc)) | hz
            · exact (hx h1).elim
            · exact Or.inr hw
            · exact (hy h2).elim
            · exact Or.inl (Or.inl hc)
            · exact Or.inl (Or.inr hz)
          let dp := e.symm ⟨p.1, hp⟩
          refine ⟨dp.1, Subtype.ext ?_⟩
          dsimp only [q156]
          rw [dif_neg dp.2.1, dif_neg dp.2.2]
          dsimp only
          have hdp : (⟨dp.1, dp.2.1, dp.2.2⟩ : q9 i) = dp := Subtype.ext rfl
          rw [hdp]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨p.1, hp⟩)

private lemma q158 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (g : GlobalFourChrom G m n N) (gw : GlobalWeights G m n N g)
    {y x1 x2 y1 : V} (hoy : g.oy = some y)
    (hA : g.A = {g.a}) (hU : g.U = {g.u}) (hB : g.B = {g.b}) (hV : g.Vset = {g.v})
    (hx1x2 : x1 ≠ x2) (hX_eq : g.X = {x1, x2}) (hY_eq : g.Y = {y1})
    (hx1_Z : ∀ z ∈ g.Z, G.Adj x1 z) (hx2_Z : ∀ z ∈ g.Z, ¬ G.Adj x2 z)
    (hx2_y1 : G.Adj x2 y1) (hx1_y1 : ¬ G.Adj x1 y1) (hy1_Z : ∀ z ∈ g.Z, G.Adj y1 z) :
    q12 G := by
  have hd := g.hpart_disj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hd
  obtain ⟨⟨dx_oy, dx_A, dx_B, dx_C, dx_X, dx_Y, dx_Z, dx_U, dx_V, dx_W⟩,
          ⟨doy_A, doy_B, doy_C, doy_X, doy_Y, doy_Z, doy_U, doy_V, doy_W⟩,
          ⟨dA_B, dA_C, dA_X, dA_Y, dA_Z, dA_U, dA_V, dA_W⟩,
          ⟨dB_C, dB_X, dB_Y, dB_Z, dB_U, dB_V, dB_W⟩,
          ⟨dC_X, dC_Y, dC_Z, dC_U, dC_V, dC_W⟩,
          ⟨dX_Y, dX_Z, dX_U, dX_V, dX_W⟩,
          ⟨dY_Z, dY_U, dY_V, dY_W⟩,
          ⟨dZ_U, dZ_V, dZ_W⟩,
          ⟨dU_V, dU_W⟩,
          dV_W, _⟩ := hd
  have hy_mem : y ∈ g.oy.toFinset := by rw [hoy]; simp
  have hx1X : x1 ∈ g.X := by rw [hX_eq]; simp
  have hx2X : x2 ∈ g.X := by rw [hX_eq]; simp
  have hy1Y : y1 ∈ g.Y := by rw [hY_eq]; simp
  have hT_CZW : q13 (G.induce (g.C ∪ g.Z ∪ g.W : Set V))
      (Finset.univ.filter fun p => p.1 ∈ g.C)
      (Finset.univ.filter fun p => p.1 ∈ g.Z)
      (Finset.univ.filter fun p => p.1 ∈ g.W) := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu v hv htw
      have huC : u.1 ∈ g.C := (Finset.mem_filter.mp hu).2
      have hvC : v.1 ∈ g.C := (Finset.mem_filter.mp hv).2
      apply Subtype.ext; apply h.twin_free; intro p
      rcases g.hpart_cover p with rfl | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
      · exact ⟨fun _ => G.adj_symm (q135 (q133 (q132 g)) hvC),
               fun _ => G.adj_symm (q135 (q133 (q132 g)) huC)⟩
      · have hno : ∀ c' ∈ g.C, ¬ G.Adj c' p := fun c' hc' hcp => by
          rcases (g.hy_dom p hp c').mp (G.adj_symm hcp) with h1 | h1 | h1 | h1
          · exact Finset.disjoint_left.mp dx_C (Finset.mem_singleton.mpr h1) hc'
          · exact Finset.disjoint_left.mp dC_U hc' h1
          · exact Finset.disjoint_left.mp dC_V hc' h1
          · exact Finset.disjoint_left.mp dC_W hc' h1
        exact ⟨fun h1 => (hno u.1 huC h1).elim, fun h1 => (hno v.1 hvC h1).elim⟩
      · exact ⟨fun h1 => (g.h_no_edges.1 u.1 (by simp [huC]) p (by simp [hp]) h1).elim,
               fun h1 => (g.h_no_edges.1 v.1 (by simp [hvC]) p (by simp [hp]) h1).elim⟩
      · exact ⟨fun h1 => (g.h_no_edges.1 u.1 (by simp [huC]) p (by simp [hp]) h1).elim,
               fun h1 => (g.h_no_edges.1 v.1 (by simp [hvC]) p (by simp [hp]) h1).elim⟩
      · exact htw ⟨p, Or.inl (Or.inl hp)⟩
      · exact ⟨fun h1 => (g.h_no_edges.2.2.1 p hp u.1 (by simp [huC]) (G.adj_symm h1)).elim,
               fun h1 => (g.h_no_edges.2.2.1 p hp v.1 (by simp [hvC]) (G.adj_symm h1)).elim⟩
      · exact ⟨fun h1 => (g.h_no_edges.2.2.2.1 p hp u.1 (by simp [huC]) (G.adj_symm h1)).elim,
               fun h1 => (g.h_no_edges.2.2.2.1 p hp v.1 (by simp [hvC]) (G.adj_symm h1)).elim⟩
      · exact htw ⟨p, Or.inl (Or.inr hp)⟩
      · exact ⟨fun _ => g.hCU v.1 hvC p hp, fun _ => g.hCU u.1 huC p hp⟩
      · exact ⟨fun _ => g.hCV v.1 hvC p hp, fun _ => g.hCV u.1 huC p hp⟩
      · exact htw ⟨p, Or.inr hp⟩
    · intro u hu v hv htw
      have huZ : u.1 ∈ g.Z := (Finset.mem_filter.mp hu).2
      have hvZ : v.1 ∈ g.Z := (Finset.mem_filter.mp hv).2
      apply Subtype.ext; apply h.twin_free; intro p
      rcases g.hpart_cover p with rfl | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
      · exact ⟨fun h1 => (g.h_no_edges.2.2.2.2.2.2.2.1 u.1 huZ (G.adj_symm h1)).elim,
               fun h1 => (g.h_no_edges.2.2.2.2.2.2.2.1 v.1 hvZ (G.adj_symm h1)).elim⟩
      · have hno : ∀ z' ∈ g.Z, ¬ G.Adj z' p := fun z' hz' hzp => by
          rcases (g.hy_dom p hp z').mp (G.adj_symm hzp) with h1 | h1 | h1 | h1
          · exact Finset.disjoint_left.mp dx_Z (Finset.mem_singleton.mpr h1) hz'
          · exact Finset.disjoint_left.mp dZ_U hz' h1
          · exact Finset.disjoint_left.mp dZ_V hz' h1
          · exact Finset.disjoint_left.mp dZ_W hz' h1
        exact ⟨fun h1 => (hno u.1 huZ h1).elim, fun h1 => (hno v.1 hvZ h1).elim⟩
      · exact ⟨fun h1 => (g.h_no_edges.2.2.2.2.1 u.1 huZ p (by simp [hp]) h1).elim,
               fun h1 => (g.h_no_edges.2.2.2.2.1 v.1 hvZ p (by simp [hp]) h1).elim⟩
      · exact ⟨fun h1 => (g.h_no_edges.2.2.2.2.1 u.1 huZ p (by simp [hp]) h1).elim,
               fun h1 => (g.h_no_edges.2.2.2.2.1 v.1 hvZ p (by simp [hp]) h1).elim⟩
      · exact htw ⟨p, Or.inl (Or.inl hp)⟩
      · rw [hX_eq, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact ⟨fun _ => G.adj_symm (hx1_Z v.1 hvZ), fun _ => G.adj_symm (hx1_Z u.1 huZ)⟩
        · exact ⟨fun h1 => (hx2_Z u.1 huZ (G.adj_symm h1)).elim,
                 fun h1 => (hx2_Z v.1 hvZ (G.adj_symm h1)).elim⟩
      · rw [hY_eq, Finset.mem_singleton] at hp; subst hp
        exact ⟨fun _ => G.adj_symm (hy1_Z v.1 hvZ), fun _ => G.adj_symm (hy1_Z u.1 huZ)⟩
      · exact htw ⟨p, Or.inl (Or.inr hp)⟩
      · exact ⟨fun h1 => (g.h_no_edges.2.2.2.2.1 u.1 huZ p (by simp [hp]) h1).elim,
               fun h1 => (g.h_no_edges.2.2.2.2.1 v.1 hvZ p (by simp [hp]) h1).elim⟩
      · exact ⟨fun h1 => (g.h_no_edges.2.2.2.2.1 u.1 huZ p (by simp [hp]) h1).elim,
               fun h1 => (g.h_no_edges.2.2.2.2.1 v.1 hvZ p (by simp [hp]) h1).elim⟩
      · exact htw ⟨p, Or.inr hp⟩
    · intro u hu v hv htw
      have huW : u.1 ∈ g.W := (Finset.mem_filter.mp hu).2
      have hvW : v.1 ∈ g.W := (Finset.mem_filter.mp hv).2
      apply Subtype.ext; apply h.twin_free; intro p
      rcases g.hpart_cover p with rfl | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
      · exact ⟨fun h1 => (g.h_no_edges.2.2.2.2.2.2.2.2 u.1 (by simp [huW]) (G.adj_symm h1)).elim,
               fun h1 => (g.h_no_edges.2.2.2.2.2.2.2.2 v.1 (by simp [hvW]) (G.adj_symm h1)).elim⟩
      · exact ⟨fun _ => G.adj_symm ((g.hy_dom p hp v.1).mpr (Or.inr (Or.inr (Or.inr hvW)))),
               fun _ => G.adj_symm ((g.hy_dom p hp u.1).mpr (Or.inr (Or.inr (Or.inr huW))))⟩
      · exact ⟨fun _ => G.adj_symm (g.hAW p hp v.1 hvW),
               fun _ => G.adj_symm (g.hAW p hp u.1 huW)⟩
      · exact ⟨fun _ => G.adj_symm (g.hBW p hp v.1 hvW),
               fun _ => G.adj_symm (g.hBW p hp u.1 huW)⟩
      · exact htw ⟨p, Or.inl (Or.inl hp)⟩
      · exact ⟨fun h1 => (g.h_no_edges.2.2.1 p hp u.1 (by simp [huW]) (G.adj_symm h1)).elim,
               fun h1 => (g.h_no_edges.2.2.1 p hp v.1 (by simp [hvW]) (G.adj_symm h1)).elim⟩
      · exact ⟨fun h1 => (g.h_no_edges.2.2.2.1 p hp u.1 (by simp [huW]) (G.adj_symm h1)).elim,
               fun h1 => (g.h_no_edges.2.2.2.1 p hp v.1 (by simp [hvW]) (G.adj_symm h1)).elim⟩
      · exact htw ⟨p, Or.inl (Or.inr hp)⟩
      · exact ⟨fun h1 => (g.h_no_edges.2.1 u.1 (by simp [huW]) p (by simp [hp]) h1).elim,
               fun h1 => (g.h_no_edges.2.1 v.1 (by simp [hvW]) p (by simp [hp]) h1).elim⟩
      · exact ⟨fun h1 => (g.h_no_edges.2.1 u.1 (by simp [huW]) p (by simp [hp]) h1).elim,
               fun h1 => (g.h_no_edges.2.1 v.1 (by simp [hvW]) p (by simp [hp]) h1).elim⟩
      · exact htw ⟨p, Or.inr hp⟩
  obtain ⟨P, Q, R, hperm, i, hiso⟩ :=
    q93 (G.induce (g.C ∪ g.Z ∪ g.W : Set V)) _ _ _
      g.hCZW hT_CZW (fun u v w h1 h2 => h.tri_free u.1 v.1 w.1 h1 h2)
  let C' : Finset {p : V // p ∈ (g.C ∪ g.Z ∪ g.W : Set V)} := Finset.univ.filter (fun p => p.1 ∈ g.C)
  let Z' : Finset {p : V // p ∈ (g.C ∪ g.Z ∪ g.W : Set V)} := Finset.univ.filter (fun p => p.1 ∈ g.Z)
  let W' : Finset {p : V // p ∈ (g.C ∪ g.Z ∪ g.W : Set V)} := Finset.univ.filter (fun p => p.1 ∈ g.W)
  have hW'_ne : W'.Nonempty :=
    ⟨⟨g.w, Or.inr g.hwW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.hwW⟩⟩
  have hC'_ne : C'.Nonempty :=
    ⟨⟨g.c, Or.inl (Or.inl g.hcC)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.hcC⟩⟩
  have hZ'_ne : Z'.Nonempty := by
    obtain ⟨z0, hz0⟩ := gw.hZ_ne
    exact ⟨⟨z0, Or.inl (Or.inr hz0)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0⟩⟩
  have hW_ind_C : ∃ w0 ∈ W', ∀ c0 ∈ C', ¬ (G.induce (g.C ∪ g.Z ∪ g.W : Set V)).Adj w0 c0 :=
    ⟨⟨g.w, Or.inr g.hwW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.hwW⟩,
     fun c0 hc0 => gw.h_no_wC c0.1 (Finset.mem_filter.mp hc0).2⟩
  have hC_ind_W : ∃ c0 ∈ C', ∀ w0 ∈ W', ¬ (G.induce (g.C ∪ g.Z ∪ g.W : Set V)).Adj c0 w0 :=
    ⟨⟨g.c, Or.inl (Or.inl g.hcC)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.hcC⟩,
     fun w0 hw0 => gw.h_no_cW w0.1 (Finset.mem_filter.mp hw0).2⟩
  have hperm' :
      (P = W' ∧ Q = C' ∧ R = Z') ∨ (P = W' ∧ Q = Z' ∧ R = C') ∨
      (P = C' ∧ Q = W' ∧ R = Z') ∨ (P = C' ∧ Q = Z' ∧ R = W') ∨
      (P = Z' ∧ Q = W' ∧ R = C') ∨ (P = Z' ∧ Q = C' ∧ R = W') := by
    rcases hperm with h1 | h1 | h1 | h1 | h1 | h1
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  obtain ⟨hi2, _, e, he_adj, he_part⟩ :=
    q155 hW'_ne hC'_ne hZ'_ne hW_ind_C hC_ind_W hperm' hiso
  let Xnew : Finset V := insert g.x g.W
  let Ynew : Finset V := insert y g.C
  let Znew : Finset V := g.Z
  have hne_of : ∀ {S T : Finset V} {p q : V}, Disjoint S T → p ∈ S → q ∈ T → p ≠ q :=
    fun hST hp hq heq => Finset.disjoint_left.mp hST hp (heq ▸ hq)
  have hxy_ne : g.x ≠ y := hne_of dx_oy (by simp) hy_mem
  have hx_not_CZW : g.x ∉ (g.C ∪ g.Z ∪ g.W : Set V) := by
    simp only [Set.mem_union, Finset.mem_coe, not_or]
    exact ⟨⟨fun hc => Finset.disjoint_left.mp dx_C (by simp) hc,
            fun hz => Finset.disjoint_left.mp dx_Z (by simp) hz⟩,
           fun hw => Finset.disjoint_left.mp dx_W (by simp) hw⟩
  have hy_not_CZW : y ∉ (g.C ∪ g.Z ∪ g.W : Set V) := by
    simp only [Set.mem_union, Finset.mem_coe, not_or]
    exact ⟨⟨fun hc => Finset.disjoint_left.mp doy_C hy_mem hc,
            fun hz => Finset.disjoint_left.mp doy_Z hy_mem hz⟩,
           fun hw => Finset.disjoint_left.mp doy_W hy_mem hw⟩
  let e_full : Fin (3 * i - 1) ≃ {p : V // p ∈ Xnew ∪ Ynew ∪ Znew} :=
    q157 hi2 hxy_ne hx_not_CZW hy_not_CZW e
  have he_full_part : ∀ s : Fin (3 * i - 1),
      ((e_full s).1 ∈ Xnew ↔ q7 i s = 0) ∧
      ((e_full s).1 ∈ Ynew ↔ q7 i s = 1) ∧
      ((e_full s).1 ∈ Znew ↔ q7 i s = 2) := by
    intro s
    have he_eq : e_full s = q156 e s := rfl
    rw [he_eq]
    dsimp only [q156]
    by_cases h0 : s.val = 0
    · simp only [h0, dite_true]
      have hp0 : q7 i s = 0 :=
        (Oe182084_Mod2.q15 i s).mpr (by omega)
      rw [hp0]
      refine ⟨by simp [Xnew], ?_, ?_⟩
      · simp only [Ynew, Finset.mem_insert, show (0 : Fin 3) ≠ 1 by decide, iff_false, not_or]
        exact ⟨hxy_ne, fun hc => Finset.disjoint_left.mp dx_C (by simp) hc⟩
      · simp only [Znew, show (0 : Fin 3) ≠ 2 by decide, iff_false]
        exact fun hz => Finset.disjoint_left.mp dx_Z (by simp) hz
    · by_cases h1 : s.val = 2 * i - 1
      · rw [dif_neg h0, dif_pos h1]
        have hp1 : q7 i s = 1 :=
          (Oe182084_Mod2.q16 i s).mpr ⟨by omega, by omega⟩
        rw [hp1]
        refine ⟨?_, by simp [Ynew], ?_⟩
        · simp only [Xnew, Finset.mem_insert, show (1 : Fin 3) ≠ 0 by decide, iff_false, not_or]
          exact ⟨hxy_ne.symm, fun hw => Finset.disjoint_left.mp doy_W hy_mem hw⟩
        · simp only [Znew, show (1 : Fin 3) ≠ 2 by decide, iff_false]
          exact fun hz => Finset.disjoint_left.mp doy_Z hy_mem hz
      · rw [dif_neg h0, dif_neg h1]
        have hp := he_part ⟨s, h0, h1⟩
        simp only [W', C', Z', Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hne_x : (e ⟨s, h0, h1⟩).1 ≠ g.x := fun heq => hx_not_CZW (heq ▸ (e ⟨s, h0, h1⟩).2)
        have hne_y : (e ⟨s, h0, h1⟩).1 ≠ y := fun heq => hy_not_CZW (heq ▸ (e ⟨s, h0, h1⟩).2)
        simp only [Xnew, Ynew, Znew, Finset.mem_insert, hne_x, hne_y, false_or]
        exact hp
  have hx_CZW_adj : ∀ q : {p : V // p ∈ (g.C ∪ g.Z ∪ g.W : Set V)},
      G.Adj g.x q.1 ↔ q.1 ∈ g.C := by
    intro q
    rw [← G.mem_neighborFinset, g.hNx]
    simp only [Finset.mem_union]
    have hq := q.2
    simp only [Set.mem_union, Finset.mem_coe] at hq
    constructor
    · rintro (((ha | hb) | hc) | hoyq)
      · rcases hq with (hc | hz) | hw
        · exact hc
        · exact (Finset.disjoint_left.mp dA_Z ha hz).elim
        · exact (Finset.disjoint_left.mp dA_W ha hw).elim
      · rcases hq with (hc | hz) | hw
        · exact hc
        · exact (Finset.disjoint_left.mp dB_Z hb hz).elim
        · exact (Finset.disjoint_left.mp dB_W hb hw).elim
      · exact hc
      · exfalso
        have hqy : q.1 = y := by rw [hoy] at hoyq; simpa using hoyq
        exact hy_not_CZW (hqy ▸ q.2)
    · intro hc; exact Or.inl (Or.inr hc)
  have hy_CZW_adj : ∀ q : {p : V // p ∈ (g.C ∪ g.Z ∪ g.W : Set V)},
      G.Adj y q.1 ↔ q.1 ∈ g.W := by
    intro q
    rw [g.hy_dom y hoy q.1]
    have hq := q.2
    simp only [Set.mem_union, Finset.mem_coe] at hq
    constructor
    · rintro (hqx | hqu | hqv | hqw)
      · exact (hx_not_CZW (hqx ▸ q.2)).elim
      · rcases hq with (hc | hz) | hw
        · exact (Finset.disjoint_left.mp dC_U hc hqu).elim
        · exact (Finset.disjoint_left.mp dZ_U hz hqu).elim
        · exact hw
      · rcases hq with (hc | hz) | hw
        · exact (Finset.disjoint_left.mp dC_V hc hqv).elim
        · exact (Finset.disjoint_left.mp dZ_V hz hqv).elim
        · exact hw
      · exact hqw
    · intro hw; exact Or.inr (Or.inr (Or.inr hw))
  have he_full_adj : ∀ s t : Fin (3 * i - 1),
      (q6 i).Adj s t ↔ G.Adj (e_full s).1 (e_full t).1 := by
    have h0_dp : ∀ t : q9 i,
        (q6 i).Adj ⟨0, by omega⟩ t.1 ↔ G.Adj g.x (e t).1 := by
      intro t
      rw [hx_CZW_adj (e t)]
      have hp := (he_part t).2.1
      simp only [C', Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp, Oe182084_Mod2.q16, Oe182084_Mod2.q14]
      have := t.1.isLt; have := t.2.1; have := t.2.2
      dsimp; omega
    have h1_dp : ∀ t : q9 i,
        (q6 i).Adj ⟨2 * i - 1, by omega⟩ t.1 ↔ G.Adj y (e t).1 := by
      intro t
      rw [hy_CZW_adj (e t)]
      have hp := (he_part t).1
      simp only [W', Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp, Oe182084_Mod2.q15, Oe182084_Mod2.q14]
      have := t.1.isLt; have := t.2.1; have := t.2.2
      dsimp; omega
    have h01_adj : (q6 i).Adj ⟨0, by omega⟩ ⟨2 * i - 1, by omega⟩ := by
      rw [Oe182084_Mod2.q14]; left; dsimp; omega
    have hxy_adj : G.Adj g.x y := G.adj_symm ((g.hy_dom y hoy g.x).mpr (Or.inl rfl))
    intro s t
    have hes : e_full s = q156 e s := rfl
    have het : e_full t = q156 e t := rfl
    rw [hes, het]
    dsimp only [q156]
    by_cases hs0 : s.val = 0
    · rw [dif_pos hs0]
      have hs_eq : s = ⟨0, by omega⟩ := Fin.ext hs0
      by_cases ht0 : t.val = 0
      · rw [dif_pos ht0]
        have ht_eq : t = ⟨0, by omega⟩ := Fin.ext ht0
        rw [hs_eq, ht_eq]
        exact ⟨fun h1 => ((q6 i).loopless.irrefl _ h1).elim,
               fun h1 => (G.loopless.irrefl _ h1).elim⟩
      · by_cases ht1 : t.val = 2 * i - 1
        · rw [dif_neg ht0, dif_pos ht1]
          have ht_eq : t = ⟨2 * i - 1, by omega⟩ := Fin.ext ht1
          rw [hs_eq, ht_eq]
          exact ⟨fun _ => hxy_adj, fun _ => h01_adj⟩
        · rw [dif_neg ht0, dif_neg ht1, hs_eq]
          exact h0_dp ⟨t, ht0, ht1⟩
    · by_cases hs1 : s.val = 2 * i - 1
      · rw [dif_neg hs0, dif_pos hs1]
        have hs_eq : s = ⟨2 * i - 1, by omega⟩ := Fin.ext hs1
        by_cases ht0 : t.val = 0
        · rw [dif_pos ht0]
          have ht_eq : t = ⟨0, by omega⟩ := Fin.ext ht0
          rw [hs_eq, ht_eq]
          exact ⟨fun _ => G.adj_symm hxy_adj, fun _ => (q6 i).adj_symm h01_adj⟩
        · by_cases ht1 : t.val = 2 * i - 1
          · rw [dif_neg ht0, dif_pos ht1]
            have ht_eq : t = ⟨2 * i - 1, by omega⟩ := Fin.ext ht1
            rw [hs_eq, ht_eq]
            exact ⟨fun h1 => ((q6 i).loopless.irrefl _ h1).elim,
                   fun h1 => (G.loopless.irrefl _ h1).elim⟩
          · rw [dif_neg ht0, dif_neg ht1, hs_eq]
            exact h1_dp ⟨t, ht0, ht1⟩
      · rw [dif_neg hs0, dif_neg hs1]
        by_cases ht0 : t.val = 0
        · rw [dif_pos ht0]
          have ht_eq : t = ⟨0, by omega⟩ := Fin.ext ht0
          rw [ht_eq, (q6 i).adj_comm, G.adj_comm]
          exact h0_dp ⟨s, hs0, hs1⟩
        · by_cases ht1 : t.val = 2 * i - 1
          · rw [dif_neg ht0, dif_pos ht1]
            have ht_eq : t = ⟨2 * i - 1, by omega⟩ := Fin.ext ht1
            rw [ht_eq, (q6 i).adj_comm, G.adj_comm]
            exact h1_dp ⟨s, hs0, hs1⟩
          · rw [dif_neg ht0, dif_neg ht1]
            exact he_adj ⟨s, hs0, hs1⟩ ⟨t, ht0, ht1⟩
  let S : VegaShell G i false false :=
    { hi := hi2
      x := x2, a := g.a, b := g.u, c := y1, u := g.b, v := g.v, w := x1, oy := none
      hoy := rfl, X := Xnew, Y := Ynew, Z := Znew
      outer_nodup := by
        simp only [Option.toList_none, List.append_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨hne_of dA_X.symm hx2X g.haA, hne_of dX_U hx2X g.huU,
                 hne_of dX_Y hx2X hy1Y, hne_of dB_X.symm hx2X g.hbB,
                 hne_of dX_V hx2X g.hvV, hx1x2.symm⟩,
                ⟨hne_of dA_U g.haA g.huU, hne_of dA_Y g.haA hy1Y,
                 hne_of dA_B g.haA g.hbB, hne_of dA_V g.haA g.hvV,
                 hne_of dA_X g.haA hx1X⟩,
                ⟨hne_of dY_U.symm g.huU hy1Y, hne_of dB_U.symm g.huU g.hbB,
                 hne_of dU_V g.huU g.hvV, hne_of dX_U.symm g.huU hx1X⟩,
                ⟨hne_of dB_Y.symm hy1Y g.hbB, hne_of dY_V hy1Y g.hvV,
                 hne_of dX_Y.symm hy1Y hx1X⟩,
                ⟨hne_of dB_V g.hbB g.hvV, hne_of dB_X g.hbB hx1X⟩,
                hne_of dX_V.symm g.hvV hx1X⟩
      disj_outer_X := by
        intro p hp hpX
        simp only [Option.toList_none, List.append_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hp
        simp only [Xnew, Finset.mem_insert] at hpX
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hpX with heq | hw
        · exact hne_of dx_X (by simp) hx2X heq.symm
        · exact Finset.disjoint_left.mp dX_W hx2X hw
        · exact hne_of dx_A (by simp) g.haA heq.symm
        · exact Finset.disjoint_left.mp dA_W g.haA hw
        · exact hne_of dx_U (by simp) g.huU heq.symm
        · exact Finset.disjoint_left.mp dU_W g.huU hw
        · exact hne_of dx_Y (by simp) hy1Y heq.symm
        · exact Finset.disjoint_left.mp dY_W hy1Y hw
        · exact hne_of dx_B (by simp) g.hbB heq.symm
        · exact Finset.disjoint_left.mp dB_W g.hbB hw
        · exact hne_of dx_V (by simp) g.hvV heq.symm
        · exact Finset.disjoint_left.mp dV_W g.hvV hw
        · exact hne_of dx_X (by simp) hx1X heq.symm
        · exact Finset.disjoint_left.mp dX_W hx1X hw
      disj_outer_Y := by
        intro p hp hpY
        simp only [Option.toList_none, List.append_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hp
        simp only [Ynew, Finset.mem_insert] at hpY
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hpY with heq | hc
        · exact hne_of doy_X hy_mem hx2X heq.symm
        · exact Finset.disjoint_left.mp dC_X hc hx2X
        · exact hne_of doy_A hy_mem g.haA heq.symm
        · exact Finset.disjoint_left.mp dA_C g.haA hc
        · exact hne_of doy_U hy_mem g.huU heq.symm
        · exact Finset.disjoint_left.mp dC_U hc g.huU
        · exact hne_of doy_Y hy_mem hy1Y heq.symm
        · exact Finset.disjoint_left.mp dC_Y hc hy1Y
        · exact hne_of doy_B hy_mem g.hbB heq.symm
        · exact Finset.disjoint_left.mp dB_C g.hbB hc
        · exact hne_of doy_V hy_mem g.hvV heq.symm
        · exact Finset.disjoint_left.mp dC_V hc g.hvV
        · exact hne_of doy_X hy_mem hx1X heq.symm
        · exact Finset.disjoint_left.mp dC_X hc hx1X
      disj_outer_Z := by
        intro p hp hpZ
        simp only [Option.toList_none, List.append_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.disjoint_left.mp dX_Z hx2X hpZ
        · exact Finset.disjoint_left.mp dA_Z g.haA hpZ
        · exact Finset.disjoint_left.mp dZ_U hpZ g.huU
        · exact Finset.disjoint_left.mp dY_Z hy1Y hpZ
        · exact Finset.disjoint_left.mp dB_Z g.hbB hpZ
        · exact Finset.disjoint_left.mp dZ_V hpZ g.hvV
        · exact Finset.disjoint_left.mp dX_Z hx1X hpZ
      disj_XY := Finset.disjoint_left.mpr fun p hp1 hp2 => by
        simp only [Xnew, Ynew, Finset.mem_insert] at hp1 hp2
        rcases hp1 with rfl | hw <;> rcases hp2 with heq | hc
        · exact hxy_ne heq
        · exact Finset.disjoint_left.mp dx_C (by simp) hc
        · exact Finset.disjoint_left.mp doy_W (heq ▸ hy_mem) hw
        · exact Finset.disjoint_left.mp dC_W hc hw
      disj_XZ := Finset.disjoint_left.mpr fun p hp1 hp2 => by
        simp only [Xnew, Finset.mem_insert] at hp1
        rcases hp1 with rfl | hw
        · exact Finset.disjoint_left.mp dx_Z (by simp) hp2
        · exact Finset.disjoint_left.mp dZ_W hp2 hw
      disj_YZ := Finset.disjoint_left.mpr fun p hp1 hp2 => by
        simp only [Ynew, Finset.mem_insert] at hp1
        rcases hp1 with rfl | hc
        · exact Finset.disjoint_left.mp doy_Z hy_mem hp2
        · exact Finset.disjoint_left.mp dC_Z hc hp2
      cover := fun p => by
        simp only [Option.toList_none, List.append_nil, List.mem_cons, List.not_mem_nil, or_false,
          Xnew, Ynew, Znew, Finset.mem_insert]
        rcases g.hpart_cover p with rfl | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
        · right; left; left; rfl
        · have hpy : p = y := Option.some.inj (hp.symm.trans hoy)
          right; right; left; left; exact hpy
        · rw [hA, Finset.mem_singleton] at hp; left; simp [hp]
        · rw [hB, Finset.mem_singleton] at hp; left; simp [hp]
        · right; right; left; right; exact hp
        · rw [hX_eq, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> (left; simp)
        · rw [hY_eq, Finset.mem_singleton] at hp; left; simp [hp]
        · right; right; right; exact hp
        · rw [hU, Finset.mem_singleton] at hp; left; simp [hp]
        · rw [hV, Finset.mem_singleton] at hp; left; simp [hp]
        · right; left; right; exact hp
      adj_x := fun p => by
        simp only [reduceCtorEq, or_false]
        constructor
        · intro hadj
          rcases g.hpart_cover p with rfl | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
          · exact (g.h_no_edges.2.2.2.2.2.1 x2 hx2X (G.adj_symm hadj)).elim
          · exfalso
            rcases (g.hy_dom p hp x2).mp (G.adj_symm hadj) with h1 | h1 | h1 | h1
            · exact Finset.disjoint_left.mp dx_X (Finset.mem_singleton.mpr h1) hx2X
            · exact Finset.disjoint_left.mp dX_U hx2X h1
            · exact Finset.disjoint_left.mp dX_V hx2X h1
            · exact Finset.disjoint_left.mp dX_W hx2X h1
          · rw [hA, Finset.mem_singleton] at hp; exact Or.inl hp
          · exact (g.h_no_edges.2.2.1 x2 hx2X p (by simp [hp]) hadj).elim
          · exact (g.h_no_edges.2.2.1 x2 hx2X p (by simp [hp]) hadj).elim
          · exact (g.hXYZ.indep_X ⟨x2, Or.inl (Or.inl hx2X)⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2X⟩)
              ⟨p, Or.inl (Or.inl hp)⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩) hadj).elim
          · rw [hY_eq, Finset.mem_singleton] at hp; exact Or.inr (Or.inr hp)
          · exact (hx2_Z p hp hadj).elim
          · rw [hU, Finset.mem_singleton] at hp; exact Or.inr (Or.inl hp)
          · exact (g.h_no_edges.2.2.1 x2 hx2X p (by simp [hp]) hadj).elim
          · exact (g.h_no_edges.2.2.1 x2 hx2X p (by simp [hp]) hadj).elim
        · rintro (rfl | rfl | rfl)
          · exact G.adj_symm (g.h_a_X x2 hx2X)
          · exact G.adj_symm (g.h_u_X x2 hx2X)
          · exact hx2_y1
      adj_y := fun _ hy => absurd hy (by simp)
      adj_a := fun p => by
        rw [q136 g p, hV, hX_eq]
        simp only [Xnew, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (rfl | rfl | hp | (rfl | rfl) | ⟨hpU, had⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inr hp)))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl rfl
          · exact (gw.h_no_aU p hpU had).elim
        · rintro (rfl | rfl | rfl | (rfl | hp))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr rfl))))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl rfl))))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl hp))
      adj_b := fun p => by
        rw [q137 g p, hB, hX_eq]
        simp only [Ynew, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (hp | rfl | hp | (rfl | rfl) | ⟨hpA, had⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Option.some.inj (hp.symm.trans hoy)))))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inr hp)))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl rfl
          · exact (gw.h_no_uA p hpA had).elim
        · rintro (rfl | rfl | rfl | (rfl | hp))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr rfl))))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl rfl))))
          · exact Or.inl hoy
          · exact Or.inr (Or.inr (Or.inl hp))
      adj_c := fun p => by
        constructor
        · intro hadj
          rcases g.hpart_cover p with rfl | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
          · exact (g.h_no_edges.2.2.2.2.2.2.1 y1 hy1Y (G.adj_symm hadj)).elim
          · exfalso
            rcases (g.hy_dom p hp y1).mp (G.adj_symm hadj) with h1 | h1 | h1 | h1
            · exact Finset.disjoint_left.mp dx_Y (Finset.mem_singleton.mpr h1) hy1Y
            · exact Finset.disjoint_left.mp dY_U hy1Y h1
            · exact Finset.disjoint_left.mp dY_V hy1Y h1
            · exact Finset.disjoint_left.mp dY_W hy1Y h1
          · exact (g.h_no_edges.2.2.2.1 y1 hy1Y p (by simp [hp]) hadj).elim
          · rw [hB, Finset.mem_singleton] at hp; exact Or.inr (Or.inl hp)
          · exact (g.h_no_edges.2.2.2.1 y1 hy1Y p (by simp [hp]) hadj).elim
          · rw [hX_eq, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact (hx1_y1 (G.adj_symm hadj)).elim
            · exact Or.inl rfl
          · exact (g.hXYZ.indep_Y ⟨y1, Or.inl (Or.inr hy1Y)⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1Y⟩)
              ⟨p, Or.inl (Or.inr hp)⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩) hadj).elim
          · exact Or.inr (Or.inr (Or.inr hp))
          · exact (g.h_no_edges.2.2.2.1 y1 hy1Y p (by simp [hp]) hadj).elim
          · rw [hV, Finset.mem_singleton] at hp; exact Or.inr (Or.inr (Or.inl hp))
          · exact (g.h_no_edges.2.2.2.1 y1 hy1Y p (by simp [hp]) hadj).elim
        · rintro (rfl | rfl | rfl | hp)
          · exact G.adj_symm hx2_y1
          · exact G.adj_symm (g.h_b_Y y1 hy1Y)
          · exact G.adj_symm (g.h_v_Y y1 hy1Y)
          · exact hy1_Z p hp
      adj_u := fun p => by
        have hb := q136 (q133 g) p
        dsimp only [q133] at hb
        rw [hb, hU, hY_eq]
        simp only [reduceCtorEq, false_or, Xnew, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (rfl | rfl | hp | rfl | ⟨hpV, had⟩)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr hp))
          · exact Or.inr (Or.inl rfl)
          · exact (gw.h_no_bV p hpV had).elim
        · rintro (rfl | rfl | (rfl | hp))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl hp))
      adj_v := fun p => by
        have hv := q137 (q133 g) p
        dsimp only [q133] at hv
        rw [hv, hA, hY_eq]
        simp only [reduceCtorEq, false_or, Ynew, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (hp | rfl | hp | rfl | ⟨hpB, had⟩)
          · exact Or.inr (Or.inr (Or.inl (Option.some.inj (hp.symm.trans hoy))))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr hp))
          · exact Or.inr (Or.inl rfl)
          · exact (gw.h_no_vB p hpB had).elim
        · rintro (rfl | rfl | (rfl | hp))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl hoy
          · exact Or.inr (Or.inr (Or.inl hp))
      adj_w := fun p => by
        simp only [reduceCtorEq, false_or]
        constructor
        · intro hadj
          rcases g.hpart_cover p with rfl | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
          · exact (g.h_no_edges.2.2.2.2.2.1 x1 hx1X (G.adj_symm hadj)).elim
          · exfalso
            rcases (g.hy_dom p hp x1).mp (G.adj_symm hadj) with h1 | h1 | h1 | h1
            · exact Finset.disjoint_left.mp dx_X (Finset.mem_singleton.mpr h1) hx1X
            · exact Finset.disjoint_left.mp dX_U hx1X h1
            · exact Finset.disjoint_left.mp dX_V hx1X h1
            · exact Finset.disjoint_left.mp dX_W hx1X h1
          · rw [hA, Finset.mem_singleton] at hp; exact Or.inl hp
          · exact (g.h_no_edges.2.2.1 x1 hx1X p (by simp [hp]) hadj).elim
          · exact (g.h_no_edges.2.2.1 x1 hx1X p (by simp [hp]) hadj).elim
          · exact (g.hXYZ.indep_X ⟨x1, Or.inl (Or.inl hx1X)⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1X⟩)
              ⟨p, Or.inl (Or.inl hp)⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩) hadj).elim
          · rw [hY_eq, Finset.mem_singleton] at hp; exact (hx1_y1 (hp ▸ hadj)).elim
          · exact Or.inr (Or.inr hp)
          · rw [hU, Finset.mem_singleton] at hp; exact Or.inr (Or.inl hp)
          · exact (g.h_no_edges.2.2.1 x1 hx1X p (by simp [hp]) hadj).elim
          · exact (g.h_no_edges.2.2.1 x1 hx1X p (by simp [hp]) hadj).elim
        · rintro (rfl | rfl | hp)
          · exact G.adj_symm (g.h_a_X x1 hx1X)
          · exact G.adj_symm (g.h_u_X x1 hx1X)
          · exact hx1_Z p hp
      inner_iso := Or.inl ⟨rfl, e_full, he_full_adj, he_full_part⟩ }
  exact q48 S

/-! ### Section 5: Lemma 9, Claim 12, Claim 13, and main theorems -/

private lemma q159 {V : Type*} {Z : Finset V} {R1 R2 : V → V → Prop}
    (h1_symm : ∀ a b, R1 a b → R1 b a) (h1_trans : ∀ a b c, R1 a b → R1 b c → R1 a c)
    (h2_symm : ∀ a b, R2 a b → R2 b a) (h2_trans : ∀ a b c, R2 a b → R2 b c → R2 a c)
    (hcov : ∀ a ∈ Z, ∀ b ∈ Z, R1 a b ∨ R2 a b) :
    (∀ a ∈ Z, ∀ b ∈ Z, R1 a b) ∨ (∀ a ∈ Z, ∀ b ∈ Z, R2 a b) := by
  by_contra hboth
  push Not at hboth
  obtain ⟨⟨a1, ha1, b1, hb1, h1not⟩, ⟨a2, ha2, b2, hb2, h2not⟩⟩ := hboth
  have h2_a1b1 : R2 a1 b1 := (hcov a1 ha1 b1 hb1).resolve_left h1not
  have hc_ex : ∃ c ∈ Z, ¬ R2 a1 c := by
    by_cases ha : R2 a1 a2
    · exact ⟨b2, hb2, fun hb => h2not (h2_trans a2 a1 b2 (h2_symm a1 a2 ha) hb)⟩
    · exact ⟨a2, ha2, ha⟩
  obtain ⟨c, hc, h2_a1c⟩ := hc_ex
  have h2_b1c : ¬ R2 b1 c := fun h => h2_a1c (h2_trans a1 b1 c h2_a1b1 h)
  have h1_a1c : R1 a1 c := (hcov a1 ha1 c hc).resolve_right h2_a1c
  have h1_b1c : R1 b1 c := (hcov b1 hb1 c hc).resolve_right h2_b1c
  exact h1not (h1_trans a1 c b1 h1_a1c (h1_symm b1 c h1_b1c))

private lemma q160 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P Q R : Finset V}
    (hM : MaxSimpleTripartite (G.induce (P ∪ Q ∪ R : Set V))
      (Finset.univ.filter fun p => p.1 ∈ P)
      (Finset.univ.filter fun p => p.1 ∈ Q)
      (Finset.univ.filter fun p => p.1 ∈ R))
    {r1 r2 : V} (hr1 : r1 ∈ R) (hr2 : r2 ∈ R)
    (hntw : ∃ t ∈ P ∪ Q ∪ R, ¬ (G.Adj r1 t ↔ G.Adj r2 t)) :
    ∃ p ∈ P, ∃ q ∈ Q,
      (G.Adj r1 p ∧ G.Adj p q ∧ G.Adj q r2) ∨ (G.Adj r1 q ∧ G.Adj q p ∧ G.Adj p r2) := by
  obtain ⟨t, ht, hdiff⟩ := hntw
  let r1' : {v : V // v ∈ (P ∪ Q ∪ R : Set V)} := ⟨r1, Or.inr hr1⟩
  let r2' : {v : V // v ∈ (P ∪ Q ∪ R : Set V)} := ⟨r2, Or.inr hr2⟩
  have hr1' : r1' ∈ Finset.univ.filter (fun p : {v : V // v ∈ (P ∪ Q ∪ R : Set V)} => p.1 ∈ R) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1⟩
  have hr2' : r2' ∈ Finset.univ.filter (fun p : {v : V // v ∈ (P ∪ Q ∪ R : Set V)} => p.1 ∈ R) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩
  simp only [Finset.mem_union] at ht
  rcases ht with (htP | htQ) | htR
  · let t' : {v : V // v ∈ (P ∪ Q ∪ R : Set V)} := ⟨t, Or.inl (Or.inl htP)⟩
    have ht' : t' ∈ Finset.univ.filter (fun p : {v : V // v ∈ (P ∪ Q ∪ R : Set V)} => p.1 ∈ P) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, htP⟩
    by_cases h1 : G.Adj r1 t
    · have h2 : ¬ G.Adj r2 t := fun h2 => hdiff ⟨fun _ => h2, fun _ => h1⟩
      obtain ⟨q', hq', hqt, hqr2⟩ := hM.max_XZ t' ht' r2' hr2' (fun h => h2 (G.adj_symm h))
      exact ⟨t, htP, q'.1, (Finset.mem_filter.mp hq').2, Or.inl ⟨h1, G.adj_symm hqt, hqr2⟩⟩
    · have h2 : G.Adj r2 t := by by_contra h2; exact hdiff ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
      obtain ⟨q', hq', hqt, hqr1⟩ := hM.max_XZ t' ht' r1' hr1' (fun h => h1 (G.adj_symm h))
      exact ⟨t, htP, q'.1, (Finset.mem_filter.mp hq').2,
        Or.inr ⟨G.adj_symm hqr1, hqt, G.adj_symm h2⟩⟩
  · let t' : {v : V // v ∈ (P ∪ Q ∪ R : Set V)} := ⟨t, Or.inl (Or.inr htQ)⟩
    have ht' : t' ∈ Finset.univ.filter (fun p : {v : V // v ∈ (P ∪ Q ∪ R : Set V)} => p.1 ∈ Q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, htQ⟩
    by_cases h1 : G.Adj r1 t
    · have h2 : ¬ G.Adj r2 t := fun h2 => hdiff ⟨fun _ => h2, fun _ => h1⟩
      obtain ⟨p', hp', hpt, hpr2⟩ := hM.max_YZ t' ht' r2' hr2' (fun h => h2 (G.adj_symm h))
      exact ⟨p'.1, (Finset.mem_filter.mp hp').2, t, htQ, Or.inr ⟨h1, G.adj_symm hpt, hpr2⟩⟩
    · have h2 : G.Adj r2 t := by by_contra h2; exact hdiff ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
      obtain ⟨p', hp', hpt, hpr1⟩ := hM.max_YZ t' ht' r1' hr1' (fun h => h1 (G.adj_symm h))
      exact ⟨p'.1, (Finset.mem_filter.mp hp').2, t, htQ,
        Or.inl ⟨G.adj_symm hpr1, hpt, G.adj_symm h2⟩⟩
  · exfalso
    let t' : {v : V // v ∈ (P ∪ Q ∪ R : Set V)} := ⟨t, Or.inr htR⟩
    have ht' : t' ∈ Finset.univ.filter (fun p : {v : V // v ∈ (P ∪ Q ∪ R : Set V)} => p.1 ∈ R) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, htR⟩
    exact hdiff ⟨fun h1 => (hM.indep_Z r1' hr1' t' ht' h1).elim,
                 fun h2 => (hM.indep_Z r2' hr2' t' ht' h2).elim⟩

private lemma q161 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (g : GlobalFourChrom G m n N) {z0 p0 q0 t : V}
    (hz0 : z0 ∈ g.Z) (hp0 : p0 ∈ g.X ∨ p0 ∈ g.Y) (hq0 : q0 ∈ g.C ∨ q0 ∈ g.W)
    (htz : G.Adj t z0) (htp : G.Adj t p0) (htq : G.Adj t q0) : False := by
  have hd := g.hpart_disj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hd
  obtain ⟨⟨_, _, _, _, _, _, dx_Z, _, _, _⟩,
          _, _, _, _, _, _,
          ⟨dZ_U, dZ_V, dZ_W⟩, _⟩ := hd
  rcases g.hpart_cover t with rfl | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
  · exact g.h_no_edges.2.2.2.2.2.2.2.1 z0 hz0 htz
  · rcases (g.hy_dom t ht z0).mp htz with h1 | h1 | h1 | h1
    · exact Finset.disjoint_left.mp dx_Z (Finset.mem_singleton.mpr h1) hz0
    · exact Finset.disjoint_left.mp dZ_U hz0 h1
    · exact Finset.disjoint_left.mp dZ_V hz0 h1
    · exact Finset.disjoint_left.mp dZ_W hz0 h1
  · exact g.h_no_edges.2.2.2.2.1 z0 hz0 t (by simp [ht]) (G.adj_symm htz)
  · exact g.h_no_edges.2.2.2.2.1 z0 hz0 t (by simp [ht]) (G.adj_symm htz)
  · rcases hp0 with hpX | hpY
    · exact g.h_no_edges.2.2.1 p0 hpX t (by simp [ht]) (G.adj_symm htp)
    · exact g.h_no_edges.2.2.2.1 p0 hpY t (by simp [ht]) (G.adj_symm htp)
  · exact g.h_no_edges.2.2.1 t ht q0 (by rcases hq0 with h | h <;> simp [h]) htq
  · exact g.h_no_edges.2.2.2.1 t ht q0 (by rcases hq0 with h | h <;> simp [h]) htq
  · exact g.hXYZ.indep_Z ⟨t, Or.inr ht⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
      ⟨z0, Or.inr hz0⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0⟩) htz
  · exact g.h_no_edges.2.2.2.2.1 z0 hz0 t (by simp [ht]) (G.adj_symm htz)
  · exact g.h_no_edges.2.2.2.2.1 z0 hz0 t (by simp [ht]) (G.adj_symm htz)
  · rcases hp0 with hpX | hpY
    · exact g.h_no_edges.2.2.1 p0 hpX t (by simp [ht]) (G.adj_symm htp)
    · exact g.h_no_edges.2.2.2.1 p0 hpY t (by simp [ht]) (G.adj_symm htp)

private lemma q162 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (g : GlobalFourChrom G m n N) :
    (∀ z1 ∈ g.Z, ∀ z2 ∈ g.Z, ∀ t ∈ g.X ∪ g.Y ∪ g.Z, G.Adj z1 t ↔ G.Adj z2 t) ∨
    (∀ z1 ∈ g.Z, ∀ z2 ∈ g.Z, ∀ t ∈ g.C ∪ g.Z ∪ g.W, G.Adj z1 t ↔ G.Adj z2 t) := by
  let R1 : V → V → Prop := fun a b => ∀ t ∈ g.X ∪ g.Y ∪ g.Z, G.Adj a t ↔ G.Adj b t
  let R2 : V → V → Prop := fun a b => ∀ t ∈ g.C ∪ g.Z ∪ g.W, G.Adj a t ↔ G.Adj b t
  apply q159 (Z := g.Z) (R1 := R1) (R2 := R2)
    (fun _ _ h1 t ht => (h1 t ht).symm)
    (fun _ _ _ h1 h2 t ht => (h1 t ht).trans (h2 t ht))
    (fun _ _ h1 t ht => (h1 t ht).symm)
    (fun _ _ _ h1 h2 t ht => (h1 t ht).trans (h2 t ht))
  intro z1 hz1 z2 hz2
  by_contra hneither
  push Not at hneither
  obtain ⟨hntw1, hntw2⟩ := hneither
  have h1' : ∃ t ∈ g.X ∪ g.Y ∪ g.Z, ¬ (G.Adj z1 t ↔ G.Adj z2 t) := by
    simpa [R1] using hntw1
  have h2' : ∃ t ∈ g.C ∪ g.W ∪ g.Z, ¬ (G.Adj z1 t ↔ G.Adj z2 t) := by
    obtain ⟨t, ht, hne⟩ : ∃ t ∈ g.C ∪ g.Z ∪ g.W, ¬ (G.Adj z1 t ↔ G.Adj z2 t) := by
      simpa [R2] using hntw2
    exact ⟨t, by simp only [Finset.mem_union] at ht ⊢; tauto, hne⟩
  obtain ⟨x0, hx0, y0, hy0, hpath1⟩ := q160 g.hXYZ hz1 hz2 h1'
  have hCWZ : MaxSimpleTripartite (G.induce (g.C ∪ g.W ∪ g.Z : Set V))
      (Finset.univ.filter fun p => p.1 ∈ g.C)
      (Finset.univ.filter fun p => p.1 ∈ g.W)
      (Finset.univ.filter fun p => p.1 ∈ g.Z) :=
    q129 g.hCZW
  obtain ⟨c0, hc0, w0, hw0, hpath2⟩ := q160 hCWZ hz1 hz2 h2'
  have hcycle : ∀ {p1 p2 q1 q2 : V},
      (p1 ∈ g.X ∨ p1 ∈ g.Y) → (p2 ∈ g.X ∨ p2 ∈ g.Y) →
      (q1 ∈ g.C ∨ q1 ∈ g.W) → (q2 ∈ g.C ∨ q2 ∈ g.W) →
      G.Adj z1 p1 → G.Adj p1 p2 → G.Adj p2 z2 →
      G.Adj z1 q1 → G.Adj q1 q2 → G.Adj q2 z2 → False := by
    intro p1 p2 q1 q2 hp1 hp2 hq1 hq2 e1 e2 e3 f1 f2 f3
    obtain ⟨t, ht⟩ := q123 h e1 e2 e3 (G.adj_symm f3) (G.adj_symm f2) (G.adj_symm f1)
    rcases ht with ⟨htz1, htp2, htq2⟩ | ⟨htp1, htz2, htq1⟩
    · exact q161 g hz1 hp2 hq2 htz1 htp2 htq2
    · exact q161 g hz2 hp1 hq1 htz2 htp1 htq1
  rcases hpath1 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
  rcases hpath2 with ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩
  · exact hcycle (Or.inl hx0) (Or.inr hy0) (Or.inl hc0) (Or.inr hw0) e1 e2 e3 f1 f2 f3
  · exact hcycle (Or.inl hx0) (Or.inr hy0) (Or.inr hw0) (Or.inl hc0) e1 e2 e3 f1 f2 f3
  · exact hcycle (Or.inr hy0) (Or.inl hx0) (Or.inl hc0) (Or.inr hw0) e1 e2 e3 f1 f2 f3
  · exact hcycle (Or.inr hy0) (Or.inl hx0) (Or.inr hw0) (Or.inl hc0) e1 e2 e3 f1 f2 f3

private lemma q163 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (g : GlobalFourChrom G m n N)
    {c' : V} (hc' : c' ∈ g.C)
    (htw : ∀ t ∈ g.C ∪ g.Z ∪ g.W, G.Adj c' t ↔ G.Adj g.c t) : c' = g.c := by
  have hd := g.hpart_disj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hd
  obtain ⟨⟨_, _, _, dx_C, _, _, _, _, _, _⟩,
          _, _, _,
          ⟨_, _, _, dC_U, dC_V, dC_W⟩, _⟩ := hd
  apply h.twin_free
  intro p
  rcases g.hpart_cover p with rfl | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · exact ⟨fun _ => G.adj_symm (q135 (q133 (q132 g)) g.hcC),
           fun _ => G.adj_symm (q135 (q133 (q132 g)) hc')⟩
  · have hno : ∀ c0 ∈ g.C, ¬ G.Adj c0 p := fun c0 hc0 hcp => by
      rcases (g.hy_dom p hp c0).mp (G.adj_symm hcp) with h1 | h1 | h1 | h1
      · exact Finset.disjoint_left.mp dx_C (Finset.mem_singleton.mpr h1) hc0
      · exact Finset.disjoint_left.mp dC_U hc0 h1
      · exact Finset.disjoint_left.mp dC_V hc0 h1
      · exact Finset.disjoint_left.mp dC_W hc0 h1
    exact ⟨fun h1 => (hno c' hc' h1).elim, fun h1 => (hno g.c g.hcC h1).elim⟩
  · exact ⟨fun h1 => (g.h_no_edges.1 c' (by simp [hc']) p (by simp [hp]) h1).elim,
           fun h1 => (g.h_no_edges.1 g.c (by simp [g.hcC]) p (by simp [hp]) h1).elim⟩
  · exact ⟨fun h1 => (g.h_no_edges.1 c' (by simp [hc']) p (by simp [hp]) h1).elim,
           fun h1 => (g.h_no_edges.1 g.c (by simp [g.hcC]) p (by simp [hp]) h1).elim⟩
  · exact htw p (by simp [hp])
  · exact ⟨fun h1 => (g.h_no_edges.2.2.1 p hp c' (by simp [hc']) (G.adj_symm h1)).elim,
           fun h1 => (g.h_no_edges.2.2.1 p hp g.c (by simp [g.hcC]) (G.adj_symm h1)).elim⟩
  · exact ⟨fun h1 => (g.h_no_edges.2.2.2.1 p hp c' (by simp [hc']) (G.adj_symm h1)).elim,
           fun h1 => (g.h_no_edges.2.2.2.1 p hp g.c (by simp [g.hcC]) (G.adj_symm h1)).elim⟩
  · exact htw p (by simp [hp])
  · exact ⟨fun _ => g.hCU g.c g.hcC p hp, fun _ => g.hCU c' hc' p hp⟩
  · exact ⟨fun _ => g.hCV g.c g.hcC p hp, fun _ => g.hCV c' hc' p hp⟩
  · exact htw p (by simp [hp])

private lemma q164 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (g : GlobalFourChrom G m n N)
    {w' : V} (hw' : w' ∈ g.W)
    (htw : ∀ t ∈ g.C ∪ g.Z ∪ g.W, G.Adj w' t ↔ G.Adj g.w t) : w' = g.w := by
  apply h.twin_free
  intro p
  rcases g.hpart_cover p with rfl | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · exact ⟨fun h1 => (g.h_no_edges.2.2.2.2.2.2.2.2 w' (by simp [hw']) (G.adj_symm h1)).elim,
           fun h1 => (g.h_no_edges.2.2.2.2.2.2.2.2 g.w (by simp [g.hwW]) (G.adj_symm h1)).elim⟩
  · exact ⟨fun _ => G.adj_symm ((g.hy_dom p hp g.w).mpr (Or.inr (Or.inr (Or.inr g.hwW)))),
           fun _ => G.adj_symm ((g.hy_dom p hp w').mpr (Or.inr (Or.inr (Or.inr hw'))))⟩
  · exact ⟨fun _ => G.adj_symm (g.hAW p hp g.w g.hwW),
           fun _ => G.adj_symm (g.hAW p hp w' hw')⟩
  · exact ⟨fun _ => G.adj_symm (g.hBW p hp g.w g.hwW),
           fun _ => G.adj_symm (g.hBW p hp w' hw')⟩
  · exact htw p (by simp [hp])
  · exact ⟨fun h1 => (g.h_no_edges.2.2.1 p hp w' (by simp [hw']) (G.adj_symm h1)).elim,
           fun h1 => (g.h_no_edges.2.2.1 p hp g.w (by simp [g.hwW]) (G.adj_symm h1)).elim⟩
  · exact ⟨fun h1 => (g.h_no_edges.2.2.2.1 p hp w' (by simp [hw']) (G.adj_symm h1)).elim,
           fun h1 => (g.h_no_edges.2.2.2.1 p hp g.w (by simp [g.hwW]) (G.adj_symm h1)).elim⟩
  · exact htw p (by simp [hp])
  · exact ⟨fun h1 => (g.h_no_edges.2.1 w' (by simp [hw']) p (by simp [hp]) h1).elim,
           fun h1 => (g.h_no_edges.2.1 g.w (by simp [g.hwW]) p (by simp [hp]) h1).elim⟩
  · exact ⟨fun h1 => (g.h_no_edges.2.1 w' (by simp [hw']) p (by simp [hp]) h1).elim,
           fun h1 => (g.h_no_edges.2.1 g.w (by simp [g.hwW]) p (by simp [hp]) h1).elim⟩
  · exact htw p (by simp [hp])

private lemma q165 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (g : GlobalFourChrom G m n N) (gw : GlobalWeights G m n N g) :
    ((∀ z1 ∈ g.Z, ∀ z2 ∈ g.Z, ∀ t ∈ g.C ∪ g.Z ∪ g.W, G.Adj z1 t ↔ G.Adj z2 t) →
      g.C = {g.c} ∧ g.W = {g.w}) ∧
    ((∃ z1 ∈ g.Z, ∃ z2 ∈ g.Z, ∃ t ∈ g.C ∪ g.Z ∪ g.W, ¬ (G.Adj z1 t ↔ G.Adj z2 t)) →
      2 ≤ g.C.card ∧
      ∃ z1 ∈ g.Z, ∃ z2 ∈ g.Z, ∃ c1 ∈ g.C, ∃ w2 ∈ g.W,
        (∀ c' ∈ g.C, G.Adj z1 c') ∧ (∀ w' ∈ g.W, G.Adj z2 w') ∧
        G.Adj z1 c1 ∧ G.Adj c1 w2 ∧ G.Adj w2 z2 ∧
        ¬ G.Adj z1 w2 ∧ ¬ G.Adj z2 c1 ∧ z1 ≠ z2) := by
  let S := (g.C ∪ g.Z ∪ g.W : Set V)
  let H := G.induce S
  let C' : Finset S := Finset.univ.filter (fun p => p.1 ∈ g.C)
  let Z' : Finset S := Finset.univ.filter (fun p => p.1 ∈ g.Z)
  let W' : Finset S := Finset.univ.filter (fun p => p.1 ∈ g.W)
  have hM : MaxSimpleTripartite H C' W' Z' := q126 g.hCZW
  let c0 : S := ⟨g.c, Or.inl (Or.inl g.hcC)⟩
  let w0 : S := ⟨g.w, Or.inr g.hwW⟩
  have hc0 : c0 ∈ C' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.hcC⟩
  have hw0 : w0 ∈ W' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.hwW⟩
  have hZ'_ne : Z'.Nonempty := by
    obtain ⟨z, hz⟩ := gw.hZ_ne
    exact ⟨⟨z, Or.inl (Or.inr hz)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  have hres := q102 H C' W' Z' hM
    (fun u v w h1 h2 => h.tri_free u.1 v.1 w.1 h1 h2)
    c0 hc0 w0 hw0 hZ'_ne
    (fun z hz => g.h_c_Z z.1 (Finset.mem_filter.mp hz).2)
    (fun w' hw' => gw.h_no_cW w'.1 (Finset.mem_filter.mp hw').2)
    (fun z hz => g.h_w_Z z.1 (Finset.mem_filter.mp hz).2)
    (fun c' hc' => gw.h_no_wC c'.1 (Finset.mem_filter.mp hc').2)
    (fun c' hc' => by
      obtain ⟨z, hz, hzc, _⟩ := hM.max_XY c' hc' w0 hw0
        (fun hadj => gw.h_no_wC c'.1 (Finset.mem_filter.mp hc').2 (G.adj_symm hadj))
      exact ⟨z, hz, G.adj_symm hzc⟩)
    (fun w' hw' => by
      obtain ⟨z, hz, _, hzw⟩ := hM.max_XY c0 hc0 w' hw'
        (fun hadj => gw.h_no_cW w'.1 (Finset.mem_filter.mp hw').2 hadj)
      exact ⟨z, hz, G.adj_symm hzw⟩)
  constructor
  · intro htw
    have htw' : ∀ z1 ∈ Z', ∀ z2 ∈ Z', ∀ t : S, H.Adj z1 t ↔ H.Adj z2 t := fun z1 hz1 z2 hz2 t =>
      htw z1.1 (Finset.mem_filter.mp hz1).2 z2.1 (Finset.mem_filter.mp hz2).2 t.1
        (by have ht := t.2; simp only [S, Set.mem_union, Finset.mem_coe] at ht; simp only [Finset.mem_union]; exact ht)
    obtain ⟨hC_tw, hW_tw⟩ := hres.1 htw'
    refine ⟨?_, ?_⟩
    · ext p
      simp only [Finset.mem_singleton]
      refine ⟨fun hp => q163 h g hp fun t ht => ?_, fun heq => heq ▸ g.hcC⟩
      have htS : t ∈ S := by
        simp only [Finset.mem_union] at ht; simp only [S, Set.mem_union, Finset.mem_coe]; exact ht
      exact hC_tw ⟨p, Or.inl (Or.inl hp)⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩) ⟨t, htS⟩
    · ext p
      simp only [Finset.mem_singleton]
      refine ⟨fun hp => q164 h g hp fun t ht => ?_, fun heq => heq ▸ g.hwW⟩
      have htS : t ∈ S := by
        simp only [Finset.mem_union] at ht; simp only [S, Set.mem_union, Finset.mem_coe]; exact ht
      exact hW_tw ⟨p, Or.inr hp⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩) ⟨t, htS⟩
  · intro hntw
    obtain ⟨z1, hz1, z2, hz2, t, ht, hdiff⟩ := hntw
    have htS : t ∈ S := by
      simp only [Finset.mem_union] at ht; simp only [S, Set.mem_union, Finset.mem_coe]; exact ht
    have hntw' : ∃ z1 ∈ Z', ∃ z2 ∈ Z', ∃ t : S, ¬ (H.Adj z1 t ↔ H.Adj z2 t) :=
      ⟨⟨z1, Or.inl (Or.inr hz1)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1⟩,
       ⟨z2, Or.inl (Or.inr hz2)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2⟩,
       ⟨t, htS⟩, hdiff⟩
    obtain ⟨⟨c1', hc1', c2', hc2', t', hcdiff⟩,
            ⟨z1', hz1', z2', hz2', c1, hc1, w2, hw2, hz1_C, hz2_W, e1, e2, e3, na1, na2, hne⟩⟩ :=
      hres.2 hntw'
    have hc12_ne : c1'.1 ≠ c2'.1 := fun heq => by
      have : c1' = c2' := Subtype.ext heq
      subst this; exact hcdiff Iff.rfl
    have hcard : 2 ≤ g.C.card :=
      Finset.one_lt_card.mpr ⟨c1'.1, (Finset.mem_filter.mp hc1').2,
                              c2'.1, (Finset.mem_filter.mp hc2').2, hc12_ne⟩
    refine ⟨hcard, z1'.1, (Finset.mem_filter.mp hz1').2, z2'.1, (Finset.mem_filter.mp hz2').2,
      c1.1, (Finset.mem_filter.mp hc1).2, w2.1, (Finset.mem_filter.mp hw2).2,
      fun c' hc' => hz1_C ⟨c', Or.inl (Or.inl hc')⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩),
      fun w' hw' => hz2_W ⟨w', Or.inr hw'⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩),
      e1, e2, e3, na1, na2, fun heq => hne (Subtype.ext heq)⟩

private lemma q166 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (g : GlobalFourChrom G m n N) (gw : GlobalWeights G m n N g) :
    ∃ x0 ∈ g.X, ∃ z0 ∈ g.Z, G.Adj x0 z0 := by
  by_contra hno
  push Not at hno
  obtain ⟨x0, hx0⟩ := gw.hX_ne
  obtain ⟨z0, hz0⟩ := gw.hZ_ne
  obtain ⟨t, ht⟩ := q123 h
    (g.h_a_X x0 hx0)
    (G.adj_symm (g.h_u_X x0 hx0))
    (G.adj_symm (g.hCU g.c g.hcC g.u g.huU))
    (g.h_c_Z z0 hz0)
    (G.adj_symm (g.h_w_Z z0 hz0))
    (G.adj_symm (g.hAW g.a g.haA g.w g.hwW))
  rcases ht with ⟨hta, htu, htz0⟩ | ⟨htx0, htc, htw⟩
  · have htX : t ∈ g.X := q145 g hta htu
    exact hno t htX z0 hz0 htz0
  · have htZ : t ∈ g.Z := q145 (q133 (q132 g)) htc htw
    exact hno x0 hx0 t htZ (G.adj_symm htx0)

private lemma q167 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (g : GlobalFourChrom G m n N) (gw : GlobalWeights G m n N g) :
    (∃ x1 ∈ g.X, ∃ x2 ∈ g.X, ∃ t ∈ g.X ∪ g.Y ∪ g.Z, ¬ (G.Adj x1 t ↔ G.Adj x2 t)) ∨
    (∃ y1 ∈ g.Y, ∃ y2 ∈ g.Y, ∃ t ∈ g.X ∪ g.Y ∪ g.Z, ¬ (G.Adj y1 t ↔ G.Adj y2 t)) ∨
    (∃ z1 ∈ g.Z, ∃ z2 ∈ g.Z, ∃ t ∈ g.X ∪ g.Y ∪ g.Z, ¬ (G.Adj z1 t ↔ G.Adj z2 t)) := by
  by_contra hall
  push Not at hall
  obtain ⟨hXtw, hYtw, hZtw⟩ := hall
  obtain ⟨x0, hx0, z0, hz0, hxz⟩ := q166 h g gw
  obtain ⟨x1, hx1, y1, hy1, hxy⟩ := q166 h (q132 g) (q144 h (q132 g))
  obtain ⟨y2, hy2, z2, hz2, hyz⟩ := q166 h (q133 g) (q144 h (q133 g))
  dsimp only [q132, q133] at hx1 hy1 hxy hy2 hz2 hyz
  have h1 : G.Adj x0 y1 := (hXtw x1 hx1 x0 hx0 y1 (by simp [hy1])).mp hxy
  have h2 : G.Adj y1 z2 := (hYtw y2 hy2 y1 hy1 z2 (by simp [hz2])).mp hyz
  have h3 : G.Adj x0 z2 := (hZtw z0 hz0 z2 hz2 x0 (by simp [hx0])).mp (G.adj_symm hxz) |> G.adj_symm
  exact h.tri_free x0 y1 z2 h1 h2 h3

private lemma q168 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : V) (f : Fin 10 → V) :
    (∑ j : Fin 10, if G.Adj p (f j) then 1 else 0) =
      (if G.Adj p (f 0) then 1 else 0) + (if G.Adj p (f 1) then 1 else 0) +
      (if G.Adj p (f 2) then 1 else 0) + (if G.Adj p (f 3) then 1 else 0) +
      (if G.Adj p (f 4) then 1 else 0) + (if G.Adj p (f 5) then 1 else 0) +
      (if G.Adj p (f 6) then 1 else 0) + (if G.Adj p (f 7) then 1 else 0) +
      (if G.Adj p (f 8) then 1 else 0) + (if G.Adj p (f 9) then 1 else 0) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_one]
  rfl

private lemma q169 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (g : GlobalFourChrom G m n N) (gw : GlobalWeights G m n N g)
    {x1 x2 y1 y2 z1 z2 b1 v2 c1 w2 : V}
    (hX_eq : g.X = {x1, x2})
    (hx1_ind_Y : ∀ y ∈ g.Y, ¬ G.Adj x1 y) (hx2_ind_Z : ∀ z ∈ g.Z, ¬ G.Adj x2 z)
    (hy1 : y1 ∈ g.Y) (hy2 : y2 ∈ g.Y) (hb1 : b1 ∈ g.B) (hv2 : v2 ∈ g.Vset)
    (he_y1b1 : G.Adj y1 b1) (he_b1v2 : G.Adj b1 v2) (he_v2y2 : G.Adj v2 y2)
    (hz1 : z1 ∈ g.Z) (hz2 : z2 ∈ g.Z) (hc1 : c1 ∈ g.C) (hw2 : w2 ∈ g.W)
    (he_z1c1 : G.Adj z1 c1) (he_c1w2 : G.Adj c1 w2) (he_w2z2 : G.Adj w2 z2) :
    False := by
  have hx1 : x1 ∈ g.X := by rw [hX_eq]; simp
  have hx2 : x2 ∈ g.X := by rw [hX_eq]; simp
  let f : Fin 10 → V := fun j =>
    match j.val with
    | 0 => x1 | 1 => x2 | 2 => y1 | 3 => y2 | 4 => z1
    | 5 => z2 | 6 => b1 | 7 => v2 | 8 => c1 | _ => w2
  let cnt : V → ℕ := fun p => ∑ j : Fin 10, if G.Adj p (f j) then 1 else 0
  have hcnt_eq : ∀ p : V, cnt p =
      (if G.Adj p x1 then 1 else 0) + (if G.Adj p x2 then 1 else 0) +
      (if G.Adj p y1 then 1 else 0) + (if G.Adj p y2 then 1 else 0) +
      (if G.Adj p z1 then 1 else 0) + (if G.Adj p z2 then 1 else 0) +
      (if G.Adj p b1 then 1 else 0) + (if G.Adj p v2 then 1 else 0) +
      (if G.Adj p c1 then 1 else 0) + (if G.Adj p w2 then 1 else 0) := fun p => by
    dsimp only [cnt]; rw [q168]; rfl
  have hsum1 : ∑ j : Fin 10, ∑ p ∈ G.neighborFinset (f j), m p = 10 * n := by
    simp [h.reg_m]
  have hsum2 : ∑ j : Fin 10, ∑ p ∈ G.neighborFinset (f j), m p = ∑ p : V, cnt p * m p := by
    calc ∑ j : Fin 10, ∑ p ∈ G.neighborFinset (f j), m p
        = ∑ j : Fin 10, ∑ p : V, if G.Adj p (f j) then m p else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter]
          congr 1; ext p; simp [mem_neighborFinset, G.adj_comm]
      _ = ∑ p : V, ∑ j : Fin 10, if G.Adj p (f j) then m p else 0 := Finset.sum_comm
      _ = ∑ p : V, cnt p * m p := by
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only [cnt]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
  have h10n : 10 * n = ∑ p : V, cnt p * m p := hsum1.symm.trans hsum2
  rw [q134 g (fun p => cnt p * m p)] at h10n
  have hd := g.hpart_disj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hd
  obtain ⟨⟨_, dx_A, dx_B, dx_C, dx_X, dx_Y, dx_Z, _, _, _⟩,
          _, _,
          ⟨_, _, _, _, dB_U, dB_V, dB_W⟩,
          ⟨_, _, _, dC_U, dC_V, dC_W⟩,
          ⟨_, _, dX_U, dX_V, dX_W⟩,
          ⟨_, dY_U, dY_V, dY_W⟩,
          ⟨dZ_U, dZ_V, dZ_W⟩, _⟩ := hd
  have hite_le1 : ∀ (P : Prop) [Decidable P], (if P then (1 : ℕ) else 0) ≤ 1 := fun P _ => by
    split_ifs <;> omega
  have hite_pair : ∀ (P Q : Prop) [Decidable P] [Decidable Q], ¬ (P ∧ Q) →
      (if P then (1 : ℕ) else 0) + (if Q then 1 else 0) ≤ 1 := fun P Q _ _ hPQ => by
    split_ifs with h1 h2
    · exact (hPQ ⟨h1, h2⟩).elim
    · omega
    · omega
    · omega
  have hc_x : cnt g.x ≤ 2 := by
    rw [hcnt_eq]
    have n0 : ¬ G.Adj g.x x1 := g.h_no_edges.2.2.2.2.2.1 x1 hx1
    have n1 : ¬ G.Adj g.x x2 := g.h_no_edges.2.2.2.2.2.1 x2 hx2
    have n2 : ¬ G.Adj g.x y1 := g.h_no_edges.2.2.2.2.2.2.1 y1 hy1
    have n3 : ¬ G.Adj g.x y2 := g.h_no_edges.2.2.2.2.2.2.1 y2 hy2
    have n4 : ¬ G.Adj g.x z1 := g.h_no_edges.2.2.2.2.2.2.2.1 z1 hz1
    have n5 : ¬ G.Adj g.x z2 := g.h_no_edges.2.2.2.2.2.2.2.1 z2 hz2
    have n7 : ¬ G.Adj g.x v2 := g.h_no_edges.2.2.2.2.2.2.2.2 v2 (by simp [hv2])
    have n9 : ¬ G.Adj g.x w2 := g.h_no_edges.2.2.2.2.2.2.2.2 w2 (by simp [hw2])
    simp only [n0, n1, n2, n3, n4, n5, n7, n9, ite_false]
    have := hite_le1 (G.Adj g.x b1); have := hite_le1 (G.Adj g.x c1); omega
  have hc_oy : ∀ p ∈ g.oy.toFinset, cnt p ≤ 2 := by
    intro p hp
    have hpy : g.oy = some p := Option.mem_toFinset.mp hp
    have hno_part : ∀ {S : Finset V} {q : V},
        Disjoint ({g.x} : Finset V) S → Disjoint S g.U → Disjoint S g.Vset → Disjoint S g.W →
        q ∈ S → ¬ G.Adj p q := by
      intro S q d1 d2 d3 d4 hq hadj
      rcases (g.hy_dom p hpy q).mp hadj with h1 | h1 | h1 | h1
      · exact Finset.disjoint_left.mp d1 (Finset.mem_singleton.mpr h1) hq
      · exact Finset.disjoint_left.mp d2 hq h1
      · exact Finset.disjoint_left.mp d3 hq h1
      · exact Finset.disjoint_left.mp d4 hq h1
    rw [hcnt_eq]
    have n0 := hno_part dx_X dX_U dX_V dX_W hx1
    have n1 := hno_part dx_X dX_U dX_V dX_W hx2
    have n2 := hno_part dx_Y dY_U dY_V dY_W hy1
    have n3 := hno_part dx_Y dY_U dY_V dY_W hy2
    have n4 := hno_part dx_Z dZ_U dZ_V dZ_W hz1
    have n5 := hno_part dx_Z dZ_U dZ_V dZ_W hz2
    have n6 := hno_part dx_B dB_U dB_V dB_W hb1
    have n8 := hno_part dx_C dC_U dC_V dC_W hc1
    simp only [n0, n1, n2, n3, n4, n5, n6, n8, ite_false]
    have := hite_le1 (G.Adj p v2); have := hite_le1 (G.Adj p w2); omega
  have hc_A : ∀ p ∈ g.A, cnt p ≤ 4 := by
    intro p hp
    rw [hcnt_eq]
    have n2 : ¬ G.Adj p y1 := fun h1 => g.h_no_edges.2.2.2.1 y1 hy1 p (by simp [hp]) (G.adj_symm h1)
    have n3 : ¬ G.Adj p y2 := fun h1 => g.h_no_edges.2.2.2.1 y2 hy2 p (by simp [hp]) (G.adj_symm h1)
    have n4 : ¬ G.Adj p z1 := fun h1 => g.h_no_edges.2.2.2.2.1 z1 hz1 p (by simp [hp]) (G.adj_symm h1)
    have n5 : ¬ G.Adj p z2 := fun h1 => g.h_no_edges.2.2.2.2.1 z2 hz2 p (by simp [hp]) (G.adj_symm h1)
    have n6 : ¬ G.Adj p b1 := g.h_no_edges.1 p (by simp [hp]) b1 (by simp [hb1])
    have n8 : ¬ G.Adj p c1 := g.h_no_edges.1 p (by simp [hp]) c1 (by simp [hc1])
    simp only [n2, n3, n4, n5, n6, n8, ite_false]
    have := hite_le1 (G.Adj p x1); have := hite_le1 (G.Adj p x2)
    have := hite_le1 (G.Adj p v2); have := hite_le1 (G.Adj p w2); omega
  have hc_U : ∀ p ∈ g.U, cnt p ≤ 4 := by
    intro p hp
    rw [hcnt_eq]
    have n2 : ¬ G.Adj p y1 := fun h1 => g.h_no_edges.2.2.2.1 y1 hy1 p (by simp [hp]) (G.adj_symm h1)
    have n3 : ¬ G.Adj p y2 := fun h1 => g.h_no_edges.2.2.2.1 y2 hy2 p (by simp [hp]) (G.adj_symm h1)
    have n4 : ¬ G.Adj p z1 := fun h1 => g.h_no_edges.2.2.2.2.1 z1 hz1 p (by simp [hp]) (G.adj_symm h1)
    have n5 : ¬ G.Adj p z2 := fun h1 => g.h_no_edges.2.2.2.2.1 z2 hz2 p (by simp [hp]) (G.adj_symm h1)
    have n7 : ¬ G.Adj p v2 := g.h_no_edges.2.1 p (by simp [hp]) v2 (by simp [hv2])
    have n9 : ¬ G.Adj p w2 := g.h_no_edges.2.1 p (by simp [hp]) w2 (by simp [hw2])
    simp only [n2, n3, n4, n5, n7, n9, ite_false]
    have := hite_le1 (G.Adj p x1); have := hite_le1 (G.Adj p x2)
    have := hite_le1 (G.Adj p b1); have := hite_le1 (G.Adj p c1); omega
  have hc_B : ∀ p ∈ g.B, cnt p ≤ 3 := by
    intro p hp
    rw [hcnt_eq]
    have n0 : ¬ G.Adj p x1 := fun h1 => g.h_no_edges.2.2.1 x1 hx1 p (by simp [hp]) (G.adj_symm h1)
    have n1 : ¬ G.Adj p x2 := fun h1 => g.h_no_edges.2.2.1 x2 hx2 p (by simp [hp]) (G.adj_symm h1)
    have n4 : ¬ G.Adj p z1 := fun h1 => g.h_no_edges.2.2.2.2.1 z1 hz1 p (by simp [hp]) (G.adj_symm h1)
    have n5 : ¬ G.Adj p z2 := fun h1 => g.h_no_edges.2.2.2.2.1 z2 hz2 p (by simp [hp]) (G.adj_symm h1)
    have n6 : ¬ G.Adj p b1 := g.h_no_edges.1 p (by simp [hp]) b1 (by simp [hb1])
    have n8 : ¬ G.Adj p c1 := g.h_no_edges.1 p (by simp [hp]) c1 (by simp [hc1])
    simp only [n0, n1, n4, n5, n6, n8, ite_false]
    have := hite_pair (G.Adj p y2) (G.Adj p v2) (fun ⟨a1, a2⟩ => h.tri_free p v2 y2 a2 he_v2y2 a1)
    have := hite_le1 (G.Adj p y1); have := hite_le1 (G.Adj p w2); omega
  have hc_V : ∀ p ∈ g.Vset, cnt p ≤ 3 := by
    intro p hp
    rw [hcnt_eq]
    have n0 : ¬ G.Adj p x1 := fun h1 => g.h_no_edges.2.2.1 x1 hx1 p (by simp [hp]) (G.adj_symm h1)
    have n1 : ¬ G.Adj p x2 := fun h1 => g.h_no_edges.2.2.1 x2 hx2 p (by simp [hp]) (G.adj_symm h1)
    have n4 : ¬ G.Adj p z1 := fun h1 => g.h_no_edges.2.2.2.2.1 z1 hz1 p (by simp [hp]) (G.adj_symm h1)
    have n5 : ¬ G.Adj p z2 := fun h1 => g.h_no_edges.2.2.2.2.1 z2 hz2 p (by simp [hp]) (G.adj_symm h1)
    have n7 : ¬ G.Adj p v2 := g.h_no_edges.2.1 p (by simp [hp]) v2 (by simp [hv2])
    have n9 : ¬ G.Adj p w2 := g.h_no_edges.2.1 p (by simp [hp]) w2 (by simp [hw2])
    simp only [n0, n1, n4, n5, n7, n9, ite_false]
    have := hite_pair (G.Adj p y1) (G.Adj p b1) (fun ⟨a1, a2⟩ => h.tri_free p y1 b1 a1 he_y1b1 a2)
    have := hite_le1 (G.Adj p y2); have := hite_le1 (G.Adj p c1); omega
  have hc_C : ∀ p ∈ g.C, cnt p ≤ 3 := by
    intro p hp
    rw [hcnt_eq]
    have n0 : ¬ G.Adj p x1 := fun h1 => g.h_no_edges.2.2.1 x1 hx1 p (by simp [hp]) (G.adj_symm h1)
    have n1 : ¬ G.Adj p x2 := fun h1 => g.h_no_edges.2.2.1 x2 hx2 p (by simp [hp]) (G.adj_symm h1)
    have n2 : ¬ G.Adj p y1 := fun h1 => g.h_no_edges.2.2.2.1 y1 hy1 p (by simp [hp]) (G.adj_symm h1)
    have n3 : ¬ G.Adj p y2 := fun h1 => g.h_no_edges.2.2.2.1 y2 hy2 p (by simp [hp]) (G.adj_symm h1)
    have n6 : ¬ G.Adj p b1 := g.h_no_edges.1 p (by simp [hp]) b1 (by simp [hb1])
    have n8 : ¬ G.Adj p c1 := g.h_no_edges.1 p (by simp [hp]) c1 (by simp [hc1])
    simp only [n0, n1, n2, n3, n6, n8, ite_false]
    have := hite_pair (G.Adj p z2) (G.Adj p w2) (fun ⟨a1, a2⟩ => h.tri_free p w2 z2 a2 he_w2z2 a1)
    have := hite_le1 (G.Adj p z1); have := hite_le1 (G.Adj p v2); omega
  have hc_W : ∀ p ∈ g.W, cnt p ≤ 3 := by
    intro p hp
    rw [hcnt_eq]
    have n0 : ¬ G.Adj p x1 := fun h1 => g.h_no_edges.2.2.1 x1 hx1 p (by simp [hp]) (G.adj_symm h1)
    have n1 : ¬ G.Adj p x2 := fun h1 => g.h_no_edges.2.2.1 x2 hx2 p (by simp [hp]) (G.adj_symm h1)
    have n2 : ¬ G.Adj p y1 := fun h1 => g.h_no_edges.2.2.2.1 y1 hy1 p (by simp [hp]) (G.adj_symm h1)
    have n3 : ¬ G.Adj p y2 := fun h1 => g.h_no_edges.2.2.2.1 y2 hy2 p (by simp [hp]) (G.adj_symm h1)
    have n7 : ¬ G.Adj p v2 := g.h_no_edges.2.1 p (by simp [hp]) v2 (by simp [hv2])
    have n9 : ¬ G.Adj p w2 := g.h_no_edges.2.1 p (by simp [hp]) w2 (by simp [hw2])
    simp only [n0, n1, n2, n3, n7, n9, ite_false]
    have := hite_pair (G.Adj p z1) (G.Adj p c1) (fun ⟨a1, a2⟩ => h.tri_free p z1 c1 a1 he_z1c1 a2)
    have := hite_le1 (G.Adj p z2); have := hite_le1 (G.Adj p b1); omega
  have hc_Y : ∀ p ∈ g.Y, cnt p ≤ 4 := by
    intro p hp
    rw [hcnt_eq]
    have n0 : ¬ G.Adj p x1 := fun h1 => hx1_ind_Y p hp (G.adj_symm h1)
    have n2 : ¬ G.Adj p y1 := g.hXYZ.indep_Y ⟨p, Or.inl (Or.inr hp)⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      ⟨y1, Or.inl (Or.inr hy1)⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1⟩)
    have n3 : ¬ G.Adj p y2 := g.hXYZ.indep_Y ⟨p, Or.inl (Or.inr hp)⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      ⟨y2, Or.inl (Or.inr hy2)⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy2⟩)
    have n8 : ¬ G.Adj p c1 := g.h_no_edges.2.2.2.1 p hp c1 (by simp [hc1])
    have n9 : ¬ G.Adj p w2 := g.h_no_edges.2.2.2.1 p hp w2 (by simp [hw2])
    simp only [n0, n2, n3, n8, n9, ite_false]
    have := hite_pair (G.Adj p b1) (G.Adj p v2) (fun ⟨a1, a2⟩ => h.tri_free p b1 v2 a1 he_b1v2 a2)
    have := hite_le1 (G.Adj p x2); have := hite_le1 (G.Adj p z1); have := hite_le1 (G.Adj p z2); omega
  have hc_Z : ∀ p ∈ g.Z, cnt p ≤ 4 := by
    intro p hp
    rw [hcnt_eq]
    have n1 : ¬ G.Adj p x2 := fun h1 => hx2_ind_Z p hp (G.adj_symm h1)
    have n4 : ¬ G.Adj p z1 := g.hXYZ.indep_Z ⟨p, Or.inr hp⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      ⟨z1, Or.inr hz1⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1⟩)
    have n5 : ¬ G.Adj p z2 := g.hXYZ.indep_Z ⟨p, Or.inr hp⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      ⟨z2, Or.inr hz2⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2⟩)
    have n6 : ¬ G.Adj p b1 := g.h_no_edges.2.2.2.2.1 p hp b1 (by simp [hb1])
    have n7 : ¬ G.Adj p v2 := g.h_no_edges.2.2.2.2.1 p hp v2 (by simp [hv2])
    simp only [n1, n4, n5, n6, n7, ite_false]
    have := hite_pair (G.Adj p c1) (G.Adj p w2) (fun ⟨a1, a2⟩ => h.tri_free p c1 w2 a1 he_c1w2 a2)
    have := hite_le1 (G.Adj p x1); have := hite_le1 (G.Adj p y1); have := hite_le1 (G.Adj p y2); omega
  have hc_X : ∀ p ∈ g.X, cnt p ≤ 2 := by
    intro p hp
    rw [hcnt_eq]
    have n0 : ¬ G.Adj p x1 := g.hXYZ.indep_X ⟨p, Or.inl (Or.inl hp)⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      ⟨x1, Or.inl (Or.inl hx1)⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩)
    have n1 : ¬ G.Adj p x2 := g.hXYZ.indep_X ⟨p, Or.inl (Or.inl hp)⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      ⟨x2, Or.inl (Or.inl hx2)⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩)
    have n6 : ¬ G.Adj p b1 := g.h_no_edges.2.2.1 p hp b1 (by simp [hb1])
    have n7 : ¬ G.Adj p v2 := g.h_no_edges.2.2.1 p hp v2 (by simp [hv2])
    have n8 : ¬ G.Adj p c1 := g.h_no_edges.2.2.1 p hp c1 (by simp [hc1])
    have n9 : ¬ G.Adj p w2 := g.h_no_edges.2.2.1 p hp w2 (by simp [hw2])
    rw [hX_eq, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · have n2 := hx1_ind_Y y1 hy1
      have n3 := hx1_ind_Y y2 hy2
      simp only [n0, n1, n2, n3, n6, n7, n8, n9, ite_false]
      have := hite_le1 (G.Adj p z1); have := hite_le1 (G.Adj p z2); omega
    · have n4 := hx2_ind_Z z1 hz1
      have n5 := hx2_ind_Z z2 hz2
      simp only [n0, n1, n4, n5, n6, n7, n8, n9, ite_false]
      have := hite_le1 (G.Adj p y1); have := hite_le1 (G.Adj p y2); omega
  have hle_sum : ∀ (S : Finset V) (k : ℕ), (∀ p ∈ S, cnt p ≤ k) →
      ∑ p ∈ S, cnt p * m p ≤ k * ∑ p ∈ S, m p := fun S k hk => by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => Nat.mul_le_mul_right (m p) (hk p hp)
  have b_x : cnt g.x * m g.x ≤ 2 * m g.x := Nat.mul_le_mul_right (m g.x) hc_x
  have b_oy := hle_sum g.oy.toFinset 2 hc_oy
  have b_A := hle_sum g.A 4 hc_A
  have b_B := hle_sum g.B 3 hc_B
  have b_C := hle_sum g.C 3 hc_C
  have b_X := hle_sum g.X 2 hc_X
  have b_Y := hle_sum g.Y 4 hc_Y
  have b_Z := hle_sum g.Z 4 hc_Z
  have b_U := hle_sum g.U 4 hc_U
  have b_V := hle_sum g.Vset 3 hc_V
  have b_W := hle_sum g.W 3 hc_W
  have hd_pos := gw.hd
  have hAX := gw.hSA_X
  have hBY := gw.hSB_Y
  have hCZ := gw.hSC_Z
  cases hoy : g.oy with
  | some y =>
    obtain ⟨hmx, hmy⟩ := g.h_mx_dom y hoy
    obtain ⟨hABC, hUA, hVB, hWC⟩ := gw.h_dom_sums y hoy
    have hoy_sum : ∑ p ∈ g.oy.toFinset, m p = 3 * n - N := by
      rw [hoy, Option.toFinset_some, Finset.sum_singleton, hmy]
    rw [hoy_sum] at b_oy
    omega
  | none =>
    have hmx := g.h_mx_nodom hoy
    obtain ⟨hABC, hUA, hVB, hWC⟩ := gw.h_nodom_sums hoy
    have hoy_sum : ∑ p ∈ g.oy.toFinset, m p = 0 := by
      rw [hoy, Option.toFinset_none, Finset.sum_empty]
    rw [hoy_sum] at b_oy
    omega

private lemma q170 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (g : GlobalFourChrom G m n N) (gw : GlobalWeights G m n N g)
    (hA : g.A = {g.a}) (hU : g.U = {g.u})
    (hX_not_XYZ : ∃ x1 ∈ g.X, ∃ x2 ∈ g.X, ∃ t ∈ g.X ∪ g.Y ∪ g.Z, ¬ (G.Adj x1 t ↔ G.Adj x2 t))
    (hZ_not_CZW : ∃ z1 ∈ g.Z, ∃ z2 ∈ g.Z, ∃ t ∈ g.C ∪ g.Z ∪ g.W, ¬ (G.Adj z1 t ↔ G.Adj z2 t)) :
    q12 G := by
  have hZ_tw_XYZ : ∀ z1 ∈ g.Z, ∀ z2 ∈ g.Z, ∀ t ∈ g.X ∪ g.Y ∪ g.Z, G.Adj z1 t ↔ G.Adj z2 t := by
    rcases q162 h g with h1 | h2
    · exact h1
    · exfalso
      obtain ⟨z1, hz1, z2, hz2, t, ht, hne⟩ := hZ_not_CZW
      exact hne (h2 z1 hz1 z2 hz2 t ht)
  obtain ⟨hC_card, z1, hz1, z2, hz2, c1, hc1, w2, hw2, _, _, hz1c1, hc1w2, hw2z2, _, _, _⟩ :=
    (q165 h g gw).2 hZ_not_CZW
  let S := (g.X ∪ g.Y ∪ g.Z : Set V)
  let H := G.induce S
  let X' : Finset S := Finset.univ.filter (fun p => p.1 ∈ g.X)
  let Y' : Finset S := Finset.univ.filter (fun p => p.1 ∈ g.Y)
  let Z' : Finset S := Finset.univ.filter (fun p => p.1 ∈ g.Z)
  have hX'_ne : X'.Nonempty := by
    obtain ⟨x0, hx0⟩ := gw.hX_ne
    exact ⟨⟨x0, Or.inl (Or.inl hx0)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩⟩
  have hY'_ne : Y'.Nonempty := by
    obtain ⟨y0, hy0⟩ := gw.hY_ne
    exact ⟨⟨y0, Or.inl (Or.inr hy0)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0⟩⟩
  have hZ'_ne : Z'.Nonempty := by
    obtain ⟨z0, hz0⟩ := gw.hZ_ne
    exact ⟨⟨z0, Or.inr hz0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0⟩⟩
  have hZ'_tw : ∀ u ∈ Z', ∀ v ∈ Z', ∀ t : S, H.Adj u t ↔ H.Adj v t := fun u hu v hv t =>
    hZ_tw_XYZ u.1 (Finset.mem_filter.mp hu).2 v.1 (Finset.mem_filter.mp hv).2 t.1
      (by have ht := t.2; simp only [S, Set.mem_union, Finset.mem_coe] at ht; simp only [Finset.mem_union]; exact ht)
  have hX'_not : ∃ u ∈ X', ∃ v ∈ X', ∃ t : S, ¬ (H.Adj u t ↔ H.Adj v t) := by
    obtain ⟨xa, hxa, xb, hxb, t, ht, hdiff⟩ := hX_not_XYZ
    have htS : t ∈ S := by
      simp only [Finset.mem_union] at ht; simp only [S, Set.mem_union, Finset.mem_coe]; exact ht
    exact ⟨⟨xa, Or.inl (Or.inl hxa)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa⟩,
           ⟨xb, Or.inl (Or.inl hxb)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb⟩,
           ⟨t, htS⟩, hdiff⟩
  have hX'_tf : ∀ u ∈ X', ∀ v ∈ X', (∀ t : S, H.Adj u t ↔ H.Adj v t) → u = v :=
    q146 h g hA hU
  obtain ⟨x1', hx1', x2', hx2', hx12_ne', hX'_eq, hx1'_Z, hx2'_Z, hx2'_Y, hdisj⟩ :=
    q103 H X' Y' Z' g.hXYZ
      (fun u v w h1 h2 => h.tri_free u.1 v.1 w.1 h1 h2)
      hX'_ne hY'_ne hZ'_ne hZ'_tw hX'_not hX'_tf
  let x1 := x1'.1; let x2 := x2'.1
  have hx1X : x1 ∈ g.X := (Finset.mem_filter.mp hx1').2
  have hx2X : x2 ∈ g.X := (Finset.mem_filter.mp hx2').2
  have hx12_ne : x1 ≠ x2 := fun heq => hx12_ne' (Subtype.ext heq)
  have hX_eq : g.X = {x1, x2} := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp
      have hp' : (⟨p, Or.inl (Or.inl hp)⟩ : S) ∈ X' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      rw [hX'_eq, Finset.mem_insert, Finset.mem_singleton] at hp'
      rcases hp' with h1 | h2
      · exact Or.inl (congrArg Subtype.val h1)
      · exact Or.inr (congrArg Subtype.val h2)
    · rintro (rfl | rfl); exact hx1X; exact hx2X
  have hx1_Z : ∀ z ∈ g.Z, G.Adj x1 z := fun z hz =>
    hx1'_Z ⟨z, Or.inr hz⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
  have hx2_Z : ∀ z ∈ g.Z, ¬ G.Adj x2 z := fun z hz =>
    hx2'_Z ⟨z, Or.inr hz⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
  have hx2_Y : ∀ y ∈ g.Y, G.Adj x2 y := fun y hy =>
    hx2'_Y ⟨y, Or.inl (Or.inr hy)⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  by_cases hY_BYV : ∀ y1 ∈ g.Y, ∀ y2 ∈ g.Y, ∀ t ∈ g.B ∪ g.Y ∪ g.Vset, G.Adj y1 t ↔ G.Adj y2 t
  · -- Subbranch II.2: Y are all twins in BYV -> B = {b}, Vset = {v}
    have hBYV_c12 := (q165 h (q132 g) (q144 h (q132 g))).1
    dsimp only [q132] at hBYV_c12
    obtain ⟨hB, hV⟩ := hBYV_c12 hY_BYV
    have hY'_tf : ∀ u ∈ Y', ∀ v ∈ Y', (∀ t : S, H.Adj u t ↔ H.Adj v t) → u = v := by
      intro u hu v hv htw
      have htf := q146 h (q133 g) hB hV
      dsimp only [q133] at htf
      let eqS : S ≃ {p : V // p ∈ (g.Y ∪ g.X ∪ g.Z : Set V)} :=
        Equiv.setCongr (q149 g.X g.Y g.Z).symm
      exact eqS.injective (htf (eqS u)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (eqS v)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
        (fun t => htw (eqS.symm t)))
    have hd := g.hpart_disj
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hd
    obtain ⟨⟨dx_oy, dx_A, dx_B, dx_C, dx_X, dx_Y, dx_Z, dx_U, dx_V, dx_W⟩,
            ⟨doy_A, doy_B, doy_C, _, _, _, _, _, _⟩,
            ⟨dA_B, dA_C, dA_X, dA_Y, dA_Z, dA_U, dA_V, dA_W⟩,
            ⟨dB_C, dB_X, dB_Y, dB_Z, dB_U, dB_V, dB_W⟩,
            ⟨dC_X, dC_Y, dC_Z, dC_U, dC_V, dC_W⟩,
            ⟨dX_Y, dX_Z, dX_U, dX_V, dX_W⟩,
            ⟨dY_Z, dY_U, dY_V, dY_W⟩,
            ⟨dZ_U, dZ_V, dZ_W⟩,
            ⟨dU_V, dU_W⟩,
            dV_W, _⟩ := hd
    have hne_of : ∀ {S1 T1 : Finset V} {p q : V}, Disjoint S1 T1 → p ∈ S1 → q ∈ T1 → p ≠ q :=
      fun hST hp hq heq => Finset.disjoint_left.mp hST hp (heq ▸ hq)
    have hSA_eq : ∑ p ∈ g.A, m p = m g.a := by rw [hA, Finset.sum_singleton]
    have hSU_eq : ∑ p ∈ g.U, m p = m g.u := by rw [hU, Finset.sum_singleton]
    have hSB_eq : ∑ p ∈ g.B, m p = m g.b := by rw [hB, Finset.sum_singleton]
    have hSV_eq : ∑ p ∈ g.Vset, m p = m g.v := by rw [hV, Finset.sum_singleton]
    have h2n_sum : m g.a + m g.u + m g.b + m g.v + 2 * (∑ p ∈ g.Z, m p) + 2 * (3 * n - N) = 2 * n := by
      have hCZ := gw.hSC_Z
      cases hoy : g.oy with
      | some y =>
        obtain ⟨hABC, hUA, hVB, hWC⟩ := gw.h_dom_sums y hoy
        omega
      | none =>
        obtain ⟨hABC, hUA, hVB, hWC⟩ := gw.h_nodom_sums hoy
        omega
    rcases hdisj with ⟨hx1'_ind_Y, hYZ_dom, hY'_tw⟩ | ⟨_, hY_exists⟩
    · -- Disjunct 1: Y = {y1}
      obtain ⟨y1', hy1'⟩ := hY'_ne
      let y1 := y1'.1
      have hy1Y : y1 ∈ g.Y := (Finset.mem_filter.mp hy1').2
      have hY_eq : g.Y = {y1} := by
        ext p
        simp only [Finset.mem_singleton]
        refine ⟨fun hp => ?_, fun heq => heq ▸ hy1Y⟩
        have heq := hY'_tf ⟨p, Or.inl (Or.inr hp)⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
          y1' hy1' (hY'_tw _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩) y1' hy1')
        exact congrArg Subtype.val heq
      have hx1_y1 : ¬ G.Adj x1 y1 := hx1'_ind_Y y1' hy1'
      have hx2_y1 : G.Adj x2 y1 := hx2_Y y1 hy1Y
      have hy1_Z : ∀ z ∈ g.Z, G.Adj y1 z := fun z hz =>
        hYZ_dom y1' hy1' ⟨z, Or.inr hz⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
      cases hoy : g.oy with
      | some y =>
        exact q158 h g gw hoy hA hU hB hV hx12_ne hX_eq hY_eq
          hx1_Z hx2_Z hx2_y1 hx1_y1 hy1_Z
      | none =>
        exfalso
        have hNx1 : G.neighborFinset x1 = insert g.a (insert g.u g.Z) := by
          ext p
          simp only [mem_neighborFinset, Finset.mem_insert]
          constructor
          · intro hadj
            rcases g.hpart_cover p with rfl | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
            · exact (g.h_no_edges.2.2.2.2.2.1 x1 hx1X (G.adj_symm hadj)).elim
            · rw [hoy] at hp; exact absurd hp (by simp)
            · rw [hA, Finset.mem_singleton] at hp; exact Or.inl hp
            · exact (g.h_no_edges.2.2.1 x1 hx1X p (by simp [hp]) hadj).elim
            · exact (g.h_no_edges.2.2.1 x1 hx1X p (by simp [hp]) hadj).elim
            · exact (g.hXYZ.indep_X x1' hx1' ⟨p, Or.inl (Or.inl hp)⟩
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩) hadj).elim
            · rw [hY_eq, Finset.mem_singleton] at hp; exact (hx1_y1 (hp ▸ hadj)).elim
            · exact Or.inr (Or.inr hp)
            · rw [hU, Finset.mem_singleton] at hp; exact Or.inr (Or.inl hp)
            · exact (g.h_no_edges.2.2.1 x1 hx1X p (by simp [hp]) hadj).elim
            · exact (g.h_no_edges.2.2.1 x1 hx1X p (by simp [hp]) hadj).elim
          · rintro (rfl | rfl | hp)
            · exact G.adj_symm (g.h_a_X x1 hx1X)
            · exact G.adj_symm (g.h_u_X x1 hx1X)
            · exact hx1_Z p hp
        have hNy1 : G.neighborFinset y1 = insert g.b (insert g.v (insert x2 g.Z)) := by
          ext p
          simp only [mem_neighborFinset, Finset.mem_insert]
          constructor
          · intro hadj
            rcases g.hpart_cover p with rfl | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
            · exact (g.h_no_edges.2.2.2.2.2.2.1 y1 hy1Y (G.adj_symm hadj)).elim
            · rw [hoy] at hp; exact absurd hp (by simp)
            · exact (g.h_no_edges.2.2.2.1 y1 hy1Y p (by simp [hp]) hadj).elim
            · rw [hB, Finset.mem_singleton] at hp; exact Or.inl hp
            · exact (g.h_no_edges.2.2.2.1 y1 hy1Y p (by simp [hp]) hadj).elim
            · rw [hX_eq, Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl
              · exact (hx1_y1 (G.adj_symm hadj)).elim
              · exact Or.inr (Or.inr (Or.inl rfl))
            · exact (g.hXYZ.indep_Y y1' hy1' ⟨p, Or.inl (Or.inr hp)⟩
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩) hadj).elim
            · exact Or.inr (Or.inr (Or.inr hp))
            · exact (g.h_no_edges.2.2.2.1 y1 hy1Y p (by simp [hp]) hadj).elim
            · rw [hV, Finset.mem_singleton] at hp; exact Or.inr (Or.inl hp)
            · exact (g.h_no_edges.2.2.2.1 y1 hy1Y p (by simp [hp]) hadj).elim
          · rintro (rfl | rfl | rfl | hp)
            · exact G.adj_symm (g.h_b_Y y1 hy1Y)
            · exact G.adj_symm (g.h_v_Y y1 hy1Y)
            · exact G.adj_symm hx2_y1
            · exact hy1_Z p hp
        have hsum_x1 : m g.a + m g.u + ∑ p ∈ g.Z, m p = n := by
          have h1 := h.reg_m x1
          rw [hNx1,
              Finset.sum_insert (by simp only [Finset.mem_insert, not_or]; exact ⟨hne_of dA_U g.haA g.huU, fun hz => Finset.disjoint_left.mp dA_Z g.haA hz⟩),
              Finset.sum_insert (fun hz => Finset.disjoint_left.mp dZ_U hz g.huU)] at h1
          omega
        have hsum_y1 : m g.b + m g.v + m x2 + ∑ p ∈ g.Z, m p = n := by
          have h1 := h.reg_m y1
          rw [hNy1,
              Finset.sum_insert (by simp only [Finset.mem_insert, not_or]; exact ⟨hne_of dB_V g.hbB g.hvV, hne_of dB_X g.hbB hx2X, fun hz => Finset.disjoint_left.mp dB_Z g.hbB hz⟩),
              Finset.sum_insert (by simp only [Finset.mem_insert, not_or]; exact ⟨hne_of dX_V.symm g.hvV hx2X, fun hz => Finset.disjoint_left.mp dZ_V hz g.hvV⟩),
              Finset.sum_insert (fun hz => Finset.disjoint_left.mp dX_Z hx2X hz)] at h1
          omega
        have hmx : m g.x = 6 * n - 2 * N := g.h_mx_nodom hoy
        have hmx2_eq : m x2 = m g.x := by have := h.dense; omega
        have hdeg_le : G.degree g.x ≤ G.degree x2 := g.hx_min_deg x2 hmx2_eq
        have hNx2_sub : G.neighborFinset x2 ⊆ {g.a, g.u, y1} := by
          intro p hp
          rw [mem_neighborFinset] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases g.hpart_cover p with rfl | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
          · exact (g.h_no_edges.2.2.2.2.2.1 x2 hx2X (G.adj_symm hp)).elim
          · rw [hoy] at h1; exact absurd h1 (by simp)
          · rw [hA, Finset.mem_singleton] at h1; exact Or.inl h1
          · exact (g.h_no_edges.2.2.1 x2 hx2X p (by simp [h1]) hp).elim
          · exact (g.h_no_edges.2.2.1 x2 hx2X p (by simp [h1]) hp).elim
          · exact (g.hXYZ.indep_X x2' hx2' ⟨p, Or.inl (Or.inl h1)⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩) hp).elim
          · rw [hY_eq, Finset.mem_singleton] at h1; exact Or.inr (Or.inr h1)
          · exact (hx2_Z p h1 hp).elim
          · rw [hU, Finset.mem_singleton] at h1; exact Or.inr (Or.inl h1)
          · exact (g.h_no_edges.2.2.1 x2 hx2X p (by simp [h1]) hp).elim
          · exact (g.h_no_edges.2.2.1 x2 hx2X p (by simp [h1]) hp).elim
        have hdeg_x2 : G.degree x2 ≤ 3 := by
          calc G.degree x2 = (G.neighborFinset x2).card := rfl
            _ ≤ ({g.a, g.u, y1} : Finset V).card := Finset.card_le_card hNx2_sub
            _ ≤ 3 := by
              calc ({g.a, g.u, y1} : Finset V).card ≤ ({g.u, y1} : Finset V).card + 1 := Finset.card_insert_le _ _
                _ ≤ ({y1} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                _ = 3 := by simp
        have hdeg_x : 4 ≤ G.degree g.x := by
          have hcardx : (G.neighborFinset g.x).card = g.A.card + g.B.card + g.C.card := by
            rw [g.hNx, hoy, Option.toFinset_none, Finset.union_empty,
                Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dA_C, dB_C⟩),
                Finset.card_union_of_disjoint dA_B]
          rw [SimpleGraph.card_neighborFinset_eq_degree] at hcardx
          rw [hA, hB, Finset.card_singleton, Finset.card_singleton] at hcardx
          omega
        omega
    · -- Disjunct 2: Y = {y1, y2}
      exfalso
      obtain ⟨y1', hy1', y2', hy2', hy12_ne', hY'_eq, hy1'_Z, hy2'_Z, hy1'_x2, hx1'_y2, hx1'_y1⟩ :=
        hY_exists hY'_tf
      let y1 := y1'.1; let y2 := y2'.1
      have hy1Y : y1 ∈ g.Y := (Finset.mem_filter.mp hy1').2
      have hy2Y : y2 ∈ g.Y := (Finset.mem_filter.mp hy2').2
      have hY_eq : g.Y = {y1, y2} := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hp
          have hp' : (⟨p, Or.inl (Or.inr hp)⟩ : S) ∈ Y' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
          rw [hY'_eq, Finset.mem_insert, Finset.mem_singleton] at hp'
          rcases hp' with h1 | h2
          · exact Or.inl (congrArg Subtype.val h1)
          · exact Or.inr (congrArg Subtype.val h2)
        · rintro (rfl | rfl); exact hy1Y; exact hy2Y
      have hy1_Z : ∀ z ∈ g.Z, G.Adj y1 z := fun z hz =>
        hy1'_Z ⟨z, Or.inr hz⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
      have hNx1 : G.neighborFinset x1 = insert g.a (insert g.u (insert y2 g.Z)) := by
        ext p
        simp only [mem_neighborFinset, Finset.mem_insert]
        constructor
        · intro hadj
          rcases g.hpart_cover p with rfl | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
          · exact (g.h_no_edges.2.2.2.2.2.1 x1 hx1X (G.adj_symm hadj)).elim
          · exfalso
            rcases (g.hy_dom p hp x1).mp (G.adj_symm hadj) with h1 | h1 | h1 | h1
            · exact Finset.disjoint_left.mp dx_X (Finset.mem_singleton.mpr h1) hx1X
            · exact Finset.disjoint_left.mp dX_U hx1X h1
            · exact Finset.disjoint_left.mp dX_V hx1X h1
            · exact Finset.disjoint_left.mp dX_W hx1X h1
          · rw [hA, Finset.mem_singleton] at hp; exact Or.inl hp
          · exact (g.h_no_edges.2.2.1 x1 hx1X p (by simp [hp]) hadj).elim
          · exact (g.h_no_edges.2.2.1 x1 hx1X p (by simp [hp]) hadj).elim
          · exact (g.hXYZ.indep_X x1' hx1' ⟨p, Or.inl (Or.inl hp)⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩) hadj).elim
          · rw [hY_eq, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact (hx1'_y1 hadj).elim
            · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr hp))
          · rw [hU, Finset.mem_singleton] at hp; exact Or.inr (Or.inl hp)
          · exact (g.h_no_edges.2.2.1 x1 hx1X p (by simp [hp]) hadj).elim
          · exact (g.h_no_edges.2.2.1 x1 hx1X p (by simp [hp]) hadj).elim
        · rintro (rfl | rfl | rfl | hp)
          · exact G.adj_symm (g.h_a_X x1 hx1X)
          · exact G.adj_symm (g.h_u_X x1 hx1X)
          · exact hx1'_y2
          · exact hx1_Z p hp
      have hNy1 : G.neighborFinset y1 = insert g.b (insert g.v (insert x2 g.Z)) := by
        ext p
        simp only [mem_neighborFinset, Finset.mem_insert]
        constructor
        · intro hadj
          rcases g.hpart_cover p with rfl | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
          · exact (g.h_no_edges.2.2.2.2.2.2.1 y1 hy1Y (G.adj_symm hadj)).elim
          · exfalso
            rcases (g.hy_dom p hp y1).mp (G.adj_symm hadj) with h1 | h1 | h1 | h1
            · exact Finset.disjoint_left.mp dx_Y (Finset.mem_singleton.mpr h1) hy1Y
            · exact Finset.disjoint_left.mp dY_U hy1Y h1
            · exact Finset.disjoint_left.mp dY_V hy1Y h1
            · exact Finset.disjoint_left.mp dY_W hy1Y h1
          · exact (g.h_no_edges.2.2.2.1 y1 hy1Y p (by simp [hp]) hadj).elim
          · rw [hB, Finset.mem_singleton] at hp; exact Or.inl hp
          · exact (g.h_no_edges.2.2.2.1 y1 hy1Y p (by simp [hp]) hadj).elim
          · rw [hX_eq, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact (hx1'_y1 (G.adj_symm hadj)).elim
            · exact Or.inr (Or.inr (Or.inl rfl))
          · exact (g.hXYZ.indep_Y y1' hy1' ⟨p, Or.inl (Or.inr hp)⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩) hadj).elim
          · exact Or.inr (Or.inr (Or.inr hp))
          · exact (g.h_no_edges.2.2.2.1 y1 hy1Y p (by simp [hp]) hadj).elim
          · rw [hV, Finset.mem_singleton] at hp; exact Or.inr (Or.inl hp)
          · exact (g.h_no_edges.2.2.2.1 y1 hy1Y p (by simp [hp]) hadj).elim
        · rintro (rfl | rfl | rfl | hp)
          · exact G.adj_symm (g.h_b_Y y1 hy1Y)
          · exact G.adj_symm (g.h_v_Y y1 hy1Y)
          · exact hy1'_x2
          · exact hy1_Z p hp
      have hsum_x1 : m g.a + m g.u + m y2 + ∑ p ∈ g.Z, m p = n := by
        have h1 := h.reg_m x1
        rw [hNx1,
            Finset.sum_insert (by simp only [Finset.mem_insert, not_or]; exact ⟨hne_of dA_U g.haA g.huU, hne_of dA_Y g.haA hy2Y, fun hz => Finset.disjoint_left.mp dA_Z g.haA hz⟩),
            Finset.sum_insert (by simp only [Finset.mem_insert, not_or]; exact ⟨hne_of dY_U.symm g.huU hy2Y, fun hz => Finset.disjoint_left.mp dZ_U hz g.huU⟩),
            Finset.sum_insert (fun hz => Finset.disjoint_left.mp dY_Z hy2Y hz)] at h1
        omega
      have hsum_y1 : m g.b + m g.v + m x2 + ∑ p ∈ g.Z, m p = n := by
        have h1 := h.reg_m y1
        rw [hNy1,
            Finset.sum_insert (by simp only [Finset.mem_insert, not_or]; exact ⟨hne_of dB_V g.hbB g.hvV, hne_of dB_X g.hbB hx2X, fun hz => Finset.disjoint_left.mp dB_Z g.hbB hz⟩),
            Finset.sum_insert (by simp only [Finset.mem_insert, not_or]; exact ⟨hne_of dX_V.symm g.hvV hx2X, fun hz => Finset.disjoint_left.mp dZ_V hz g.hvV⟩),
            Finset.sum_insert (fun hz => Finset.disjoint_left.mp dX_Z hx2X hz)] at h1
        omega
      have hmx2_y2 : m x2 + m y2 = 2 * (3 * n - N) := by omega
      have hmin_x2 := g.hx_min_m x2
      have hmin_y2 := g.hx_min_m y2
      have hd_pos := gw.hd
      cases hoy : g.oy with
      | none =>
        have hmx := g.h_mx_nodom hoy
        have := h.dense
        omega
      | some y =>
        obtain ⟨hmx, _⟩ := g.h_mx_dom y hoy
        have hmx2_eq : m x2 = m g.x := by omega
        have hdeg_le : G.degree g.x ≤ G.degree x2 := g.hx_min_deg x2 hmx2_eq
        have hNx2_sub : G.neighborFinset x2 ⊆ {g.a, g.u, y1, y2} := by
          intro p hp
          rw [mem_neighborFinset] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases g.hpart_cover p with rfl | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
          · exact (g.h_no_edges.2.2.2.2.2.1 x2 hx2X (G.adj_symm hp)).elim
          · exfalso
            rcases (g.hy_dom p h1 x2).mp (G.adj_symm hp) with h2 | h2 | h2 | h2
            · exact Finset.disjoint_left.mp dx_X (Finset.mem_singleton.mpr h2) hx2X
            · exact Finset.disjoint_left.mp dX_U hx2X h2
            · exact Finset.disjoint_left.mp dX_V hx2X h2
            · exact Finset.disjoint_left.mp dX_W hx2X h2
          · rw [hA, Finset.mem_singleton] at h1; exact Or.inl h1
          · exact (g.h_no_edges.2.2.1 x2 hx2X p (by simp [h1]) hp).elim
          · exact (g.h_no_edges.2.2.1 x2 hx2X p (by simp [h1]) hp).elim
          · exact (g.hXYZ.indep_X x2' hx2' ⟨p, Or.inl (Or.inl h1)⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩) hp).elim
          · rw [hY_eq, Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          · exact (hx2_Z p h1 hp).elim
          · rw [hU, Finset.mem_singleton] at h1; exact Or.inr (Or.inl h1)
          · exact (g.h_no_edges.2.2.1 x2 hx2X p (by simp [h1]) hp).elim
          · exact (g.h_no_edges.2.2.1 x2 hx2X p (by simp [h1]) hp).elim
        have hdeg_x2 : G.degree x2 ≤ 4 := by
          calc G.degree x2 = (G.neighborFinset x2).card := rfl
            _ ≤ ({g.a, g.u, y1, y2} : Finset V).card := Finset.card_le_card hNx2_sub
            _ ≤ 4 := by
              calc ({g.a, g.u, y1, y2} : Finset V).card
                  ≤ ({g.u, y1, y2} : Finset V).card + 1 := Finset.card_insert_le _ _
                _ ≤ ({y1, y2} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                _ ≤ ({y2} : Finset V).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
                _ = 4 := by simp
        have hdeg_x : 5 ≤ G.degree g.x := by
          have hcardx : (G.neighborFinset g.x).card =
              g.A.card + g.B.card + g.C.card + g.oy.toFinset.card := by
            rw [g.hNx,
                Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
                  ⟨Finset.disjoint_union_left.mpr ⟨doy_A.symm, doy_B.symm⟩, doy_C.symm⟩),
                Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dA_C, dB_C⟩),
                Finset.card_union_of_disjoint dA_B]
          rw [SimpleGraph.card_neighborFinset_eq_degree] at hcardx
          rw [hA, hB, hoy, Option.toFinset_some, Finset.card_singleton, Finset.card_singleton,
              Finset.card_singleton] at hcardx
          omega
        omega
  · -- Subbranch II.1: Y is NOT all twins in BYV -> Fin 10 double counting contradiction!
    exfalso
    have hY_not_BYV : ∃ y1 ∈ g.Y, ∃ y2 ∈ g.Y, ∃ t ∈ g.B ∪ g.Y ∪ g.Vset, ¬ (G.Adj y1 t ↔ G.Adj y2 t) := by
      by_contra hall
      apply hY_BYV
      intro y1 hy1 y2 hy2 t ht
      by_contra hne
      exact hall ⟨y1, hy1, y2, hy2, t, ht, hne⟩
    have hY_tw_XYZ : ∀ y1 ∈ g.Y, ∀ y2 ∈ g.Y, ∀ t ∈ g.X ∪ g.Y ∪ g.Z, G.Adj y1 t ↔ G.Adj y2 t := by
      have hlem := q162 h (q132 g)
      dsimp only [q132] at hlem
      rcases hlem with h1 | h2
      · intro y1 hy1 y2 hy2 t ht
        exact h1 y1 hy1 y2 hy2 t (by
          simp only [Finset.mem_union] at ht ⊢
          rcases ht with (h | h) | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr h))
      · exfalso
        obtain ⟨y1, hy1, y2, hy2, t, ht, hne⟩ := hY_not_BYV
        exact hne (h2 y1 hy1 y2 hy2 t ht)
    have hx1_ind_Y : ∀ y ∈ g.Y, ¬ G.Adj x1 y := by
      rcases hdisj with ⟨h1, _, _⟩ | ⟨⟨ya, hya, yb, hyb, t, hdiff⟩, _⟩
      · exact fun y hy => h1 ⟨y, Or.inl (Or.inr hy)⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
      · exfalso
        exact hdiff (hY_tw_XYZ ya.1 (Finset.mem_filter.mp hya).2 yb.1 (Finset.mem_filter.mp hyb).2
          t.1 (by have ht := t.2; simp only [S, Set.mem_union, Finset.mem_coe] at ht; simp only [Finset.mem_union]; exact ht))
    have hBYV_c12 := (q165 h (q132 g) (q144 h (q132 g))).2
    dsimp only [q132] at hBYV_c12
    obtain ⟨_, y1, hy1, y2, hy2, b1, hb1, v2, hv2, _, _, hy1b1, hb1v2, hv2y2, _, _, _⟩ :=
      hBYV_c12 hY_not_BYV
    exact q169 h g gw hX_eq hx1_ind_Y hx2_Z
      hy1 hy2 hb1 hv2 hy1b1 hb1v2 hv2y2 hz1 hz2 hc1 hw2 hz1c1 hc1w2 hw2z2

private lemma q171 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) (g : GlobalFourChrom G m n N) (gw : GlobalWeights G m n N g)
    (hX_not_XYZ : ∃ x1 ∈ g.X, ∃ x2 ∈ g.X, ∃ t ∈ g.X ∪ g.Y ∪ g.Z, ¬ (G.Adj x1 t ↔ G.Adj x2 t)) :
    q12 G := by
  have hX_tw_AXU : ∀ x1 ∈ g.X, ∀ x2 ∈ g.X, ∀ t ∈ g.A ∪ g.X ∪ g.U, G.Adj x1 t ↔ G.Adj x2 t := by
    have hlem := q162 h (q132 (q133 g))
    dsimp only [q132, q133] at hlem
    rcases hlem with h1 | h2
    · exfalso
      obtain ⟨x1, hx1, x2, hx2, t, ht, hne⟩ := hX_not_XYZ
      exact hne (h1 x1 hx1 x2 hx2 t (by simp only [Finset.mem_union] at ht ⊢; tauto))
    · exact h2
  have hAXU_c12 := (q165 h (q132 (q133 g)) (q144 h (q132 (q133 g)))).1
  dsimp only [q132, q133] at hAXU_c12
  obtain ⟨hA, hU⟩ := hAXU_c12 hX_tw_AXU
  by_cases hZ_CZW : ∀ z1 ∈ g.Z, ∀ z2 ∈ g.Z, ∀ t ∈ g.C ∪ g.Z ∪ g.W, G.Adj z1 t ↔ G.Adj z2 t
  · by_cases hY_BYV : ∀ y1 ∈ g.Y, ∀ y2 ∈ g.Y, ∀ t ∈ g.B ∪ g.Y ∪ g.Vset, G.Adj y1 t ↔ G.Adj y2 t
    · obtain ⟨hC, hW⟩ := (q165 h g gw).1 hZ_CZW
      have hBYV_c12 := (q165 h (q132 g) (q144 h (q132 g))).1
      dsimp only [q132] at hBYV_c12
      obtain ⟨hB, hV⟩ := hBYV_c12 hY_BYV
      exact q154 h g hA hB hC hU hV hW
    · have hY_not_BYV : ∃ y1 ∈ g.Y, ∃ y2 ∈ g.Y, ∃ t ∈ g.B ∪ g.Y ∪ g.Vset, ¬ (G.Adj y1 t ↔ G.Adj y2 t) := by
        by_contra hall
        apply hY_BYV
        intro y1 hy1 y2 hy2 t ht
        by_contra hne
        exact hall ⟨y1, hy1, y2, hy2, t, ht, hne⟩
      have hX_not' : ∃ x1 ∈ (q132 g).X, ∃ x2 ∈ (q132 g).X,
          ∃ t ∈ (q132 g).X ∪ (q132 g).Y ∪ (q132 g).Z, ¬ (G.Adj x1 t ↔ G.Adj x2 t) := by
        obtain ⟨x1, hx1, x2, hx2, t, ht, hne⟩ := hX_not_XYZ
        exact ⟨x1, hx1, x2, hx2, t, by
          dsimp only [q132]; simp only [Finset.mem_union] at ht ⊢
          rcases ht with (h | h) | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr h), hne⟩
      exact q170 h (q132 g) (q144 h (q132 g))
        hA hU hX_not' hY_not_BYV
  · have hZ_not_CZW : ∃ z1 ∈ g.Z, ∃ z2 ∈ g.Z, ∃ t ∈ g.C ∪ g.Z ∪ g.W, ¬ (G.Adj z1 t ↔ G.Adj z2 t) := by
      by_contra hall
      apply hZ_CZW
      intro z1 hz1 z2 hz2 t ht
      by_contra hne
      exact hall ⟨z1, hz1, z2, hz2, t, ht, hne⟩
    exact q170 h g gw hA hU hX_not_XYZ hZ_not_CZW

theorem q172 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℕ} {n N : ℕ}
    (h : RegGood G m n N) : q12 G := by
  by_cases h3 : G.Colorable 3
  · exact q125 h h3
  · obtain ⟨g⟩ := q122 G m n N h h3
    have gw := q144 h g
    rcases q167 h g gw with hX | hY | hZ
    · exact q171 h g gw hX
    · refine q171 h (q133 g) (q144 h (q133 g)) ?_
      obtain ⟨y1, hy1, y2, hy2, t, ht, hne⟩ := hY
      exact ⟨y1, hy1, y2, hy2, t, by dsimp only [q133]; simp only [Finset.mem_union] at ht ⊢; tauto, hne⟩
    · refine q171 h (q133 (q132 g)) (q144 h (q133 (q132 g))) ?_
      obtain ⟨z1, hz1, z2, hz2, t, ht, hne⟩ := hZ
      exact ⟨z1, hz1, z2, hz2, t, by dsimp only [q133, q132]; simp only [Finset.mem_union] at ht ⊢; tauto, hne⟩

end Oe182084_Mod4

-- Step proof (proverF1i for @YevhenDiachenko0): the copied structure theorem gives a twin-free
-- regular weighted graph with a regular weight certificate; its adjacency matrix in a numbering
-- of the vertices is the symmetric matrix of the step.
theorem OMA.solution : OMA.R_oeis_a182084_R1.H1 := by
  intro n N hn hN hadm
  obtain ⟨V0, _, _, G0, _, m, hgood⟩ := Oe182084_Mod3.q106 hn hadm hN
  obtain ⟨K, w, hK, hw, hwK⟩ := Oe182084_Mod4.q172 hgood
  let e := Fintype.equivFin V0
  have hnb : ∀ (v : V0) (f : V0 → ℕ),
      (∑ u ∈ G0.neighborFinset v, f u) = ∑ u, if G0.Adj v u then f u else 0 := by
    intro v f
    rw [← Finset.sum_filter]
    congr 1
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  refine ⟨Fintype.card V0, K, fun i j => if G0.Adj (e.symm i) (e.symm j) then 1 else 0,
    fun i => m (e.symm i), fun i => w (e.symm i), hK, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : G0.Adj (e.symm i) (e.symm j)
    · simp [h, G0.adj_symm h]
    · have h' : ¬ G0.Adj (e.symm j) (e.symm i) := fun h' => h (G0.adj_symm h')
      simp [h, h']
  · rw [← hgood.sum_m]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  · rw [← hw]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  · intro i
    rw [← hgood.reg_m (e.symm i), hnb]
    refine Fintype.sum_equiv e.symm _ _ (fun j => ?_)
    by_cases h : G0.Adj (e.symm i) (e.symm j) <;> simp [h]
  · intro i
    rw [← hwK (e.symm i), hnb]
    refine Fintype.sum_equiv e.symm _ _ (fun j => ?_)
    by_cases h : G0.Adj (e.symm i) (e.symm j) <;> simp [h]
