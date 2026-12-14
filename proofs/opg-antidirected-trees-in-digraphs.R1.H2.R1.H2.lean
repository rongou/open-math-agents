import OMAReductions.R_opg_antidirected_trees_in_digraphs_R1_H2_R1

-- Step opg-antidirected-trees-in-digraphs.R1.H2.R1.H2: projection of the merged root proof proofs/opg-antidirected-trees-in-digraphs.R1.H2.lean,
-- copied verbatim below (credit to its authors as stated in its header), with its final
-- theorem renamed from OMA.solution to OMA.rootSolution_opg_antidirected_trees_in_digraphs_R1_H2.
/-!
Original Lean 4 formalization of the Addario-Berry--Havet--Linhares Sales--Reed--Thomasse
conjecture on antidirected trees in digraphs, following the random cyclic ordering method
of Bryce Frederickson (arXiv:2609.21159v2, Section 2).
-/

namespace OMAProofAntidirected

open Finset BigOperators

/-- Polymorphic antidirected tree predicate matching the upstream definition on `Fin k`. -/
private def IsAntiTree {W : Type*} (T : Digraph W) : Prop :=
  (∀ a b, T.Adj a b → ¬ T.Adj b a) ∧ (SimpleGraph.fromRel T.Adj).IsTree ∧
    ∀ v, (∀ u, ¬ T.Adj u v) ∨ (∀ w, ¬ T.Adj v w)

/-- Reverse all arcs of a digraph. -/
private def revDigraph {W : Type*} (D : Digraph W) : Digraph W where
  Adj u v := D.Adj v u

private lemma fromRel_revDigraph {W : Type*} (T : Digraph W) :
    SimpleGraph.fromRel (revDigraph T).Adj = SimpleGraph.fromRel T.Adj := by
  ext a b
  simp only [SimpleGraph.fromRel_adj, revDigraph]
  tauto

private lemma isAntiTree_rev {W : Type*} {T : Digraph W} (hT : IsAntiTree T) :
    IsAntiTree (revDigraph T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab hba
    exact hT.1 b a hab hba
  · rw [fromRel_revDigraph]
    exact hT.2.1
  · intro v
    exact (hT.2.2 v).symm

/-- Induced subdigraph on a subtype. -/
private def induceDigraph {W : Type*} (T : Digraph W) (S : Set W) : Digraph S where
  Adj a b := T.Adj a.1 b.1

/-- Counterclockwise cyclic interval from `u` to `v` in `π : ZMod n ≃ V`. -/
private def interval {V : Type*} {n : ℕ} [NeZero n] (π : ZMod n ≃ V) (u v : V) : Set V :=
  { w | (π.symm w - π.symm u).val ≤ (π.symm v - π.symm u).val }

/-- Reversal of a cyclic ordering `π : ZMod n ≃ V`. -/
private def revOrd {V : Type*} {n : ℕ} [NeZero n] (π : ZMod n ≃ V) : ZMod n ≃ V :=
  (Equiv.neg (ZMod n)).trans π

private lemma revOrd_symm {V : Type*} {n : ℕ} [NeZero n] (π : ZMod n ≃ V) (w : V) :
    (revOrd π).symm w = - π.symm w := by
  simp [revOrd]

private lemma revOrd_invol {V : Type*} {n : ℕ} [NeZero n] (π : ZMod n ≃ V) :
    revOrd (revOrd π) = π := by
  ext i
  simp [revOrd]

private lemma zmod_sub_val_le_iff {n : ℕ} [NeZero n] (d x : ZMod n) :
    (d - x).val ≤ d.val ↔ x.val ≤ d.val := by
  have hd : d.val < n := ZMod.val_lt d
  have hx : x.val < n := ZMod.val_lt x
  by_cases h : x.val ≤ d.val
  · have hcast : ((d.val - x.val : ℕ) : ZMod n) = d - x := by
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hlt : d.val - x.val < n := by omega
    have hval : (d - x).val = d.val - x.val := by
      rw [← hcast, ZMod.val_natCast_of_lt hlt]
    omega
  · have hle : x.val ≤ n + d.val := by omega
    have hcast : ((n + d.val - x.val : ℕ) : ZMod n) = d - x := by
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, zero_add,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hlt : n + d.val - x.val < n := by omega
    have hval : (d - x).val = n + d.val - x.val := by
      rw [← hcast, ZMod.val_natCast_of_lt hlt]
    omega

private lemma mem_interval_revOrd {V : Type*} {n : ℕ} [NeZero n]
    (π : ZMod n ≃ V) (u v w : V) :
    w ∈ interval (revOrd π) v u ↔ w ∈ interval π u v := by
  simp only [interval, Set.mem_setOf_eq, revOrd_symm]
  have h1 : -π.symm w - -π.symm v = (π.symm v - π.symm u) - (π.symm w - π.symm u) := by ring
  have h2 : -π.symm u - -π.symm v = π.symm v - π.symm u := by ring
  rw [h1, h2]
  exact zmod_sub_val_le_iff (π.symm v - π.symm u) (π.symm w - π.symm u)

/-- Rooted out-arc `(u, v)` spans a copy of `(T, r, r')` in `π`. -/
private def SpansOut {V W : Type*} {n : ℕ} [NeZero n] (D : Digraph V) (π : ZMod n ≃ V)
    (T : Digraph W) (r r' : W) (u v : V) : Prop :=
  D.Adj u v ∧ ∃ f : W → V, Function.Injective f ∧
    (∀ a b, T.Adj a b → D.Adj (f a) (f b)) ∧
    f r = u ∧ f r' = v ∧ ∀ w, f w ∈ interval π u v

private lemma spansOut_rev_iff {V W : Type*} {n : ℕ} [NeZero n]
    (D : Digraph V) (π : ZMod n ≃ V) (T : Digraph W) (r r' : W) (u v : V) :
    SpansOut D π T r r' u v ↔
      SpansOut (revDigraph D) (revOrd π) (revDigraph T) r' r v u := by
  constructor
  · rintro ⟨huv, f, hinj, hhom, hr, hr', hint⟩
    refine ⟨huv, f, hinj, fun a b hab => hhom b a hab, hr', hr, fun w => ?_⟩
    exact (mem_interval_revOrd π u v (f w)).2 (hint w)
  · rintro ⟨huv, f, hinj, hhom, hr', hr, hint⟩
    refine ⟨huv, f, hinj, fun a b hab => hhom b a hab, hr, hr', fun w => ?_⟩
    exact (mem_interval_revOrd π u v (f w)).1 (hint w)

/-- Number of bad rooted out-arcs at `u` for `π`. -/
private noncomputable def badOutAt {V W : Type*} [Fintype V] {n : ℕ} [NeZero n]
    (D : Digraph V) (π : ZMod n ≃ V) (T : Digraph W) (r r' : W) (u : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v : V => D.Adj u v ∧ ¬ SpansOut D π T r r' u v)).card

/-- Total number of bad rooted out-arcs in `D` for `π`. -/
private noncomputable def badOut {V W : Type*} [Fintype V] {n : ℕ} [NeZero n]
    (D : Digraph V) (π : ZMod n ≃ V) (T : Digraph W) (r r' : W) : ℕ :=
  ∑ u : V, badOutAt D π T r r' u

private lemma badOut_eq_card_prod {V W : Type*} [Fintype V] {n : ℕ} [NeZero n]
    (D : Digraph V) (π : ZMod n ≃ V) (T : Digraph W) (r r' : W) :
    badOut D π T r r' =
      by
        classical
        exact (Finset.univ.filter
          (fun p : V × V => D.Adj p.1 p.2 ∧ ¬ SpansOut D π T r r' p.1 p.2)).card := by
  classical
  unfold badOut badOutAt
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx ⊢
    exact hx
  · intro x _ y _ hxy
    cases x; cases y
    simp only [Prod.mk.injEq] at hxy
    cases hxy.1; cases hxy.2; rfl
  · intro p hp
    refine ⟨⟨p.1, p.2⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
    exact hp

/-- Lemma 2.2 (Pivot across the root arc via ordering reversal). -/
private lemma sum_badOut_rev {V W : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]
    (D : Digraph V) (T : Digraph W) (r r' : W) :
    ∑ π : ZMod n ≃ V, badOut D π T r r' =
      ∑ π : ZMod n ≃ V, badOut (revDigraph D) π (revDigraph T) r' r := by
  have hpoint : ∀ π : ZMod n ≃ V,
      badOut D π T r r' = badOut (revDigraph D) (revOrd π) (revDigraph T) r' r := by
    intro π
    classical
    rw [badOut_eq_card_prod, badOut_eq_card_prod]
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, fun h => hp.2 ((spansOut_rev_iff D π T r r' p.1 p.2).2 h)⟩
    · intro p _ q _ h
      cases p; cases q
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, fun h => hp.2 ((spansOut_rev_iff D π T r r' p.2 p.1).1 h)⟩
  simp_rw [hpoint]
  let e : (ZMod n ≃ V) ≃ (ZMod n ≃ V) :=
    { toFun := revOrd
      invFun := revOrd
      left_inv := revOrd_invol
      right_inv := revOrd_invol }
  exact Equiv.sum_comp e (fun π => badOut (revDigraph D) π (revDigraph T) r' r)

/-- Involution on `ZMod n` that fixes `[a, a + j]` and reverses `[a + j + 1, a + n - 1]`. -/
private def tailSwapFun {n : ℕ} [NeZero n] (a : ZMod n) (j : ℕ) (x : ZMod n) : ZMod n :=
  let k := (x - a).val
  if k ≤ j then x else a + ((n + j - k : ℕ) : ZMod n)

private lemma tailSwapFun_invol {n : ℕ} [NeZero n] (a : ZMod n) {j : ℕ} (hj : j < n)
    (x : ZMod n) : tailSwapFun a j (tailSwapFun a j x) = x := by
  unfold tailSwapFun
  dsimp only
  set k := (x - a).val
  have hk : k < n := ZMod.val_lt (x - a)
  by_cases hkj : k ≤ j
  · simp only [hkj, ↓reduceIte]
    exact if_pos hkj
  · simp only [hkj, ↓reduceIte]
    have hlt : n + j - k < n := by omega
    have hgt : j < n + j - k := by omega
    have hsub : (a + ((n + j - k : ℕ) : ZMod n) - a).val = n + j - k := by
      rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hlt]
    have hnotle : ¬ (n + j - k ≤ j) := by omega
    rw [hsub]
    simp only [hnotle, ↓reduceIte]
    have hback : n + j - (n + j - k) = k := by omega
    rw [hback]
    have hcast : (k : ZMod n) = x - a := ZMod.natCast_zmod_val (x - a)
    rw [hcast, add_sub_cancel]

private def tailSwap {n : ℕ} [NeZero n] (a : ZMod n) {j : ℕ} (hj : j < n) :
    ZMod n ≃ ZMod n where
  toFun := tailSwapFun a j
  invFun := tailSwapFun a j
  left_inv := tailSwapFun_invol a hj
  right_inv := tailSwapFun_invol a hj

private lemma tailSwap_le_iff {n : ℕ} [NeZero n] (a : ZMod n) {j k : ℕ}
    (hj : j < n) (hkj : k ≤ j) (x : ZMod n) :
    (tailSwap a hj x - a).val ≤ k ↔ (x - a).val ≤ k := by
  change (tailSwapFun a j x - a).val ≤ k ↔ (x - a).val ≤ k
  unfold tailSwapFun
  dsimp only
  have hx : (x - a).val < n := ZMod.val_lt (x - a)
  by_cases h : (x - a).val ≤ j
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hlt : n + j - (x - a).val < n := by omega
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hlt]
    omega

/-- Smallest `1 ≤ j ≤ n - 1` where `(u, π(a + j))` spans `(T₁, r, r₁)`, or `n - 1` if none. -/
private noncomputable def jVal {V W₁ : Type*} {n : ℕ} [NeZero n]
    (D : Digraph V) (T₁ : Digraph W₁) (r r₁ : W₁) (u : V) (π : ZMod n ≃ V) : ℕ := by
  classical
  let S : Finset ℕ := (Finset.Ico 1 n).filter
    (fun k : ℕ => SpansOut D π T₁ r r₁ u (π (π.symm u + (k : ZMod n))))
  exact if h : S.Nonempty then S.min' h else n - 1

private lemma jVal_ge_one {V W₁ : Type*} {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (D : Digraph V) (T₁ : Digraph W₁) (r r₁ : W₁) (u : V) (π : ZMod n ≃ V) :
    1 ≤ jVal D T₁ r r₁ u π := by
  classical
  unfold jVal
  dsimp only
  split_ifs with h
  · have hm := Finset.min'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm
    exact hm.1.1
  · omega

private lemma jVal_lt {V W₁ : Type*} {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (D : Digraph V) (T₁ : Digraph W₁) (r r₁ : W₁) (u : V) (π : ZMod n ≃ V) :
    jVal D T₁ r r₁ u π < n := by
  classical
  unfold jVal
  dsimp only
  split_ifs with h
  · have hm := Finset.min'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm
    exact hm.1.2
  · omega

private lemma not_spansOut_of_lt_jVal {V W₁ : Type*} {n : ℕ} [NeZero n]
    (D : Digraph V) (T₁ : Digraph W₁) (r r₁ : W₁) (u : V) (π : ZMod n ≃ V)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hkj : k < jVal D T₁ r r₁ u π) :
    ¬ SpansOut D π T₁ r r₁ u (π (π.symm u + (k : ZMod n))) := by
  classical
  intro hsp
  unfold jVal at hkj
  dsimp only at hkj
  have hmem : k ∈ (Finset.Ico 1 n).filter
      (fun k : ℕ => SpansOut D π T₁ r r₁ u (π (π.symm u + (k : ZMod n)))) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hk1, hkn⟩, hsp⟩
  have hne : ((Finset.Ico 1 n).filter
      (fun k : ℕ => SpansOut D π T₁ r r₁ u (π (π.symm u + (k : ZMod n))))).Nonempty := ⟨k, hmem⟩
  rw [dif_pos hne] at hkj
  have hle := Finset.min'_le _ k hmem
  omega

private lemma spansOut_jVal_of_lt {V W₁ : Type*} {n : ℕ} [NeZero n]
    (D : Digraph V) (T₁ : Digraph W₁) (r r₁ : W₁) (u : V) (π : ZMod n ≃ V)
    (hlt : jVal D T₁ r r₁ u π < n - 1) :
    SpansOut D π T₁ r r₁ u (π (π.symm u + (jVal D T₁ r r₁ u π : ZMod n))) := by
  classical
  let S : Finset ℕ := (Finset.Ico 1 n).filter
    (fun k : ℕ => SpansOut D π T₁ r r₁ u (π (π.symm u + (k : ZMod n))))
  by_cases hS : S.Nonempty
  · have hj_eq : jVal D T₁ r r₁ u π = S.min' hS := by
      change (if h : S.Nonempty then S.min' h else n - 1) = S.min' hS
      rw [dif_pos hS]
    rw [hj_eq]
    have hm := Finset.min'_mem S hS
    exact (Finset.mem_filter.1 hm).2
  · have hj_eq : jVal D T₁ r r₁ u π = n - 1 := by
      change (if h : S.Nonempty then S.min' h else n - 1) = n - 1
      rw [dif_neg hS]
    rw [hj_eq] at hlt
    omega

/-- Tail-reversing involution `ρ_u` on `ZMod n ≃ V`. -/
private noncomputable def rhoOrd {V W₁ : Type*} {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (D : Digraph V) (T₁ : Digraph W₁) (r r₁ : W₁) (u : V) (π : ZMod n ≃ V) :
    ZMod n ≃ V :=
  (tailSwap (π.symm u) (jVal_lt hn D T₁ r r₁ u π)).trans π

private lemma rhoOrd_symm_u {V W₁ : Type*} {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (D : Digraph V) (T₁ : Digraph W₁) (r r₁ : W₁) (u : V) (π : ZMod n ≃ V) :
    (rhoOrd hn D T₁ r r₁ u π).symm u = π.symm u := by
  change tailSwapFun (π.symm u) (jVal D T₁ r r₁ u π) (π.symm u) = π.symm u
  unfold tailSwapFun
  simp

private lemma rhoOrd_apply_of_le {V W₁ : Type*} {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (D : Digraph V) (T₁ : Digraph W₁) (r r₁ : W₁) (u : V) (π : ZMod n ≃ V)
    {k : ℕ} (hkj : k ≤ jVal D T₁ r r₁ u π) :
    rhoOrd hn D T₁ r r₁ u π (π.symm u + (k : ZMod n)) = π (π.symm u + (k : ZMod n)) := by
  change π (tailSwapFun (π.symm u) (jVal D T₁ r r₁ u π) (π.symm u + (k : ZMod n))) = _
  unfold tailSwapFun
  dsimp only
  have hkn : k < n := lt_of_le_of_lt hkj (jVal_lt hn D T₁ r r₁ u π)
  rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hkn, if_pos hkj]

private lemma mem_interval_rhoOrd_of_le {V W₁ : Type*} {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (D : Digraph V) (T₁ : Digraph W₁) (r r₁ : W₁) (u : V) (π : ZMod n ≃ V)
    {k : ℕ} (hkj : k ≤ jVal D T₁ r r₁ u π) (w : V) :
    w ∈ interval (rhoOrd hn D T₁ r r₁ u π) u (π (π.symm u + (k : ZMod n))) ↔
      w ∈ interval π u (π (π.symm u + (k : ZMod n))) := by
  have hkn : k < n := lt_of_le_of_lt hkj (jVal_lt hn D T₁ r r₁ u π)
  have hsym_v : (rhoOrd hn D T₁ r r₁ u π).symm (π (π.symm u + (k : ZMod n))) =
      π.symm u + (k : ZMod n) := by
    rw [← rhoOrd_apply_of_le hn D T₁ r r₁ u π hkj, Equiv.symm_apply_apply]
  simp only [interval, Set.mem_setOf_eq, rhoOrd_symm_u, hsym_v, Equiv.symm_apply_apply,
    add_sub_cancel_left, ZMod.val_natCast_of_lt hkn]
  change (tailSwap (π.symm u) (jVal_lt hn D T₁ r r₁ u π) (π.symm w) - π.symm u).val ≤ k ↔ _
  exact tailSwap_le_iff (π.symm u) (jVal_lt hn D T₁ r r₁ u π) hkj (π.symm w)

private lemma spansOut_rhoOrd_of_le {V W₁ : Type*} {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (D : Digraph V) (T₁ : Digraph W₁) (r r₁ : W₁) (u : V) (π : ZMod n ≃ V)
    {k : ℕ} (hkj : k ≤ jVal D T₁ r r₁ u π) :
    SpansOut D (rhoOrd hn D T₁ r r₁ u π) T₁ r r₁ u
        (rhoOrd hn D T₁ r r₁ u π ((rhoOrd hn D T₁ r r₁ u π).symm u + (k : ZMod n))) ↔
      SpansOut D π T₁ r r₁ u (π (π.symm u + (k : ZMod n))) := by
  rw [rhoOrd_symm_u, rhoOrd_apply_of_le hn D T₁ r r₁ u π hkj]
  unfold SpansOut
  constructor
  · rintro ⟨hadj, f, hinj, hhom, hr, hr₁, hint⟩
    exact ⟨hadj, f, hinj, hhom, hr, hr₁, fun w =>
      (mem_interval_rhoOrd_of_le hn D T₁ r r₁ u π hkj (f w)).1 (hint w)⟩
  · rintro ⟨hadj, f, hinj, hhom, hr, hr₁, hint⟩
    exact ⟨hadj, f, hinj, hhom, hr, hr₁, fun w =>
      (mem_interval_rhoOrd_of_le hn D T₁ r r₁ u π hkj (f w)).2 (hint w)⟩

private lemma jVal_rhoOrd {V W₁ : Type*} {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (D : Digraph V) (T₁ : Digraph W₁) (r r₁ : W₁) (u : V) (π : ZMod n ≃ V) :
    jVal D T₁ r r₁ u (rhoOrd hn D T₁ r r₁ u π) = jVal D T₁ r r₁ u π := by
  classical
  set j := jVal D T₁ r r₁ u π
  set π' := rhoOrd hn D T₁ r r₁ u π
  let S : Finset ℕ := (Finset.Ico 1 n).filter
    (fun k : ℕ => SpansOut D π T₁ r r₁ u (π (π.symm u + (k : ZMod n))))
  let S' : Finset ℕ := (Finset.Ico 1 n).filter
    (fun k : ℕ => SpansOut D π' T₁ r r₁ u (π' (π'.symm u + (k : ZMod n))))
  have hiff : ∀ k ≤ j, k ∈ S' ↔ k ∈ S := by
    intro k hkj
    simp only [S, S', Finset.mem_filter]
    exact and_congr_right fun _ => spansOut_rhoOrd_of_le hn D T₁ r r₁ u π hkj
  by_cases hS : S.Nonempty
  · have hj_eq : j = S.min' hS := by
      change (if h : S.Nonempty then S.min' h else n - 1) = S.min' hS
      rw [dif_pos hS]
    have hj_mem : j ∈ S := hj_eq ▸ Finset.min'_mem S hS
    have hj_mem' : j ∈ S' := (hiff j le_rfl).2 hj_mem
    have hS' : S'.Nonempty := ⟨j, hj_mem'⟩
    have hj'_eq : jVal D T₁ r r₁ u π' = S'.min' hS' := by
      change (if h : S'.Nonempty then S'.min' h else n - 1) = S'.min' hS'
      rw [dif_pos hS']
    rw [hj'_eq]
    apply le_antisymm
    · exact Finset.min'_le S' j hj_mem'
    · have hm' : S'.min' hS' ≤ j := Finset.min'_le S' j hj_mem'
      have hm'_mem : S'.min' hS' ∈ S := (hiff _ hm').1 (Finset.min'_mem S' hS')
      rw [hj_eq]
      exact Finset.min'_le S _ hm'_mem
  · have hj_eq : j = n - 1 := by
      change (if h : S.Nonempty then S.min' h else n - 1) = n - 1
      rw [dif_neg hS]
    have hS'_empty : ¬ S'.Nonempty := by
      rintro ⟨k, hk⟩
      have hkn : k < n := by
        simp only [S', Finset.mem_filter, Finset.mem_Ico] at hk
        exact hk.1.2
      have hkj : k ≤ j := by omega
      exact hS ⟨k, (hiff k hkj).1 hk⟩
    change (if h : S'.Nonempty then S'.min' h else n - 1) = j
    rw [dif_neg hS'_empty, hj_eq]

private lemma rhoOrd_invol {V W₁ : Type*} {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (D : Digraph V) (T₁ : Digraph W₁) (r r₁ : W₁) (u : V) (π : ZMod n ≃ V) :
    rhoOrd hn D T₁ r r₁ u (rhoOrd hn D T₁ r r₁ u π) = π := by
  ext x
  change π (tailSwapFun (π.symm u) (jVal D T₁ r r₁ u π)
    (tailSwapFun ((rhoOrd hn D T₁ r r₁ u π).symm u)
      (jVal D T₁ r r₁ u (rhoOrd hn D T₁ r r₁ u π)) x)) = π x
  rw [rhoOrd_symm_u, jVal_rhoOrd, tailSwapFun_invol _ (jVal_lt hn D T₁ r r₁ u π)]

/-- Bijection `ψ_u = revOrd ∘ ρ_u` on `ZMod n ≃ V`. -/
private noncomputable def psiOrd {V W₁ : Type*} {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (D : Digraph V) (T₁ : Digraph W₁) (r r₁ : W₁) (u : V) :
    (ZMod n ≃ V) ≃ (ZMod n ≃ V) where
  toFun π := revOrd (rhoOrd hn D T₁ r r₁ u π)
  invFun π := rhoOrd hn D T₁ r r₁ u (revOrd π)
  left_inv π := by simp only [revOrd_invol, rhoOrd_invol]
  right_inv π := by simp only [rhoOrd_invol, revOrd_invol]

/-- Key interval characterization for `ψ_u(π)`: for `j < i < n`, every vertex in
`interval (ψ_u π) u (π(a + i))` is either `u` or `π(a + k)` with `j < k ≤ i`. -/
private lemma mem_interval_psiOrd {V W₁ : Type*} {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (D : Digraph V) (T₁ : Digraph W₁) (r r₁ : W₁) (u : V) (π : ZMod n ≃ V)
    {i : ℕ} (hij : jVal D T₁ r r₁ u π < i) (hin : i < n) {w : V}
    (hw : w ∈ interval (psiOrd hn D T₁ r r₁ u π) u (π (π.symm u + (i : ZMod n)))) :
    w = u ∨ (jVal D T₁ r r₁ u π < (π.symm w - π.symm u).val ∧
      (π.symm w - π.symm u).val ≤ i) := by
  set a := π.symm u
  set j := jVal D T₁ r r₁ u π
  have hj_lt : j < n := jVal_lt hn D T₁ r r₁ u π
  simp only [interval, Set.mem_setOf_eq, psiOrd, Equiv.coe_fn_mk, revOrd_symm,
    rhoOrd_symm_u] at hw
  have hrho_vi : (rhoOrd hn D T₁ r r₁ u π).symm (π (a + (i : ZMod n))) =
      a + ((n + j - i : ℕ) : ZMod n) := by
    change tailSwapFun a j (π.symm (π (a + (i : ZMod n)))) = _
    rw [Equiv.symm_apply_apply]
    unfold tailSwapFun
    dsimp only
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hin]
    have hnot : ¬ (i ≤ j) := by omega
    rw [if_neg hnot]
  rw [hrho_vi] at hw
  have hdiff_vi : (-(a + ((n + j - i : ℕ) : ZMod n)) - -a).val = i - j := by
    have hsub : -(a + ((n + j - i : ℕ) : ZMod n)) - -a = ((i - j : ℕ) : ZMod n) := by
      have h1 : ((n + j - i : ℕ) : ZMod n) + ((i - j : ℕ) : ZMod n) = 0 := by
        rw [← Nat.cast_add]
        have heq : (n + j - i) + (i - j) = n := by omega
        rw [heq, ZMod.natCast_self]
      linear_combination -h1
    rw [hsub, ZMod.val_natCast_of_lt (by omega)]
  rw [hdiff_vi] at hw
  set k := (π.symm w - a).val
  have hkn : k < n := ZMod.val_lt (π.symm w - a)
  by_cases hk0 : k = 0
  · left
    have hsub0 : π.symm w - a = 0 := by
      rw [← ZMod.natCast_zmod_val (π.symm w - a)]
      change (k : ZMod n) = 0
      rw [hk0, Nat.cast_zero]
    have heq : π.symm w = π.symm u := sub_eq_zero.1 hsub0
    exact π.symm.injective heq
  · by_cases hkj : k ≤ j
    · exfalso
      have hrho_w : (rhoOrd hn D T₁ r r₁ u π).symm w = π.symm w := by
        change tailSwapFun a j (π.symm w) = π.symm w
        unfold tailSwapFun
        dsimp only
        rw [if_pos hkj]
      rw [hrho_w] at hw
      have hsub_w : (-π.symm w - -a).val = n - k := by
        have h1 : (-π.symm w - -a) = ((n - k : ℕ) : ZMod n) := by
          have h2 : (π.symm w - a) + ((n - k : ℕ) : ZMod n) = 0 := by
            rw [← ZMod.natCast_zmod_val (π.symm w - a)]
            change (k : ZMod n) + ((n - k : ℕ) : ZMod n) = 0
            rw [← Nat.cast_add]
            have heq : k + (n - k) = n := by omega
            rw [heq, ZMod.natCast_self]
          linear_combination -h2
        rw [h1, ZMod.val_natCast_of_lt (by omega)]
      rw [hsub_w] at hw
      omega
    · right
      have hrho_w : (rhoOrd hn D T₁ r r₁ u π).symm w = a + ((n + j - k : ℕ) : ZMod n) := by
        change tailSwapFun a j (π.symm w) = _
        unfold tailSwapFun
        dsimp only
        rw [if_neg hkj]
      rw [hrho_w] at hw
      have hsub_w : (-(a + ((n + j - k : ℕ) : ZMod n)) - -a).val = k - j := by
        have h1 : -(a + ((n + j - k : ℕ) : ZMod n)) - -a = ((k - j : ℕ) : ZMod n) := by
          have h2 : ((n + j - k : ℕ) : ZMod n) + ((k - j : ℕ) : ZMod n) = 0 := by
            rw [← Nat.cast_add]
            have heq : (n + j - k) + (k - j) = n := by omega
            rw [heq, ZMod.natCast_self]
          linear_combination -h2
        rw [h1, ZMod.val_natCast_of_lt (by omega)]
      rw [hsub_w] at hw
      omega

/-- Lemma 2.3 (Split at a non-leaf source `r` into two subtrees `W₁, W₂` meeting at `{r}`). -/
private lemma sum_badOut_split {V W : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]
    (hcard : Fintype.card V = n) (hn : 2 ≤ n)
    (D : Digraph V) (hDloop : ∀ v, ¬ D.Adj v v)
    (T : Digraph W) (r r₁ r' : W)
    (W₁ W₂ : Set W) (hr1 : r ∈ W₁) (hr2 : r ∈ W₂) (hr1_mem : r₁ ∈ W₁) (hr'_mem : r' ∈ W₂)
    (hcover : ∀ w : W, w ∈ W₁ ∨ w ∈ W₂)
    (hinter : ∀ w : W, w ∈ W₁ → w ∈ W₂ → w = r)
    (hnocross : ∀ a b : W, T.Adj a b → (a ∈ W₁ ∧ b ∈ W₁) ∨ (a ∈ W₂ ∧ b ∈ W₂)) :
    ∑ π : ZMod n ≃ V, badOut D π T r r' ≤
      (∑ π : ZMod n ≃ V, badOut D π (induceDigraph T W₁) ⟨r, hr1⟩ ⟨r₁, hr1_mem⟩) +
      (∑ π : ZMod n ≃ V, badOut D π (induceDigraph T W₂) ⟨r, hr2⟩ ⟨r', hr'_mem⟩) +
      n * Fintype.card (ZMod n ≃ V) := by
  classical
  have hpoint_u : ∀ (u : V) (π : ZMod n ≃ V),
      badOutAt D π T r r' u ≤
        badOutAt D π (induceDigraph T W₁) ⟨r, hr1⟩ ⟨r₁, hr1_mem⟩ u +
        badOutAt D (psiOrd hn D (induceDigraph T W₁) ⟨r, hr1⟩ ⟨r₁, hr1_mem⟩ u π)
          (induceDigraph T W₂) ⟨r, hr2⟩ ⟨r', hr'_mem⟩ u + 1 := by
    intro u π
    set T₁ := induceDigraph T W₁
    set T₂ := induceDigraph T W₂
    set r01 : W₁ := ⟨r, hr1⟩
    set r11 : W₁ := ⟨r₁, hr1_mem⟩
    set r02 : W₂ := ⟨r, hr2⟩
    set r'2 : W₂ := ⟨r', hr'_mem⟩
    set a := π.symm u
    set j := jVal D T₁ r01 r11 u π
    set π₂ := psiOrd hn D T₁ r01 r11 u π
    have hj_lt : j < n := jVal_lt hn D T₁ r01 r11 u π
    let A := Finset.univ.filter (fun v : V => D.Adj u v ∧ ¬ SpansOut D π T r r' u v)
    let B₁ := Finset.univ.filter (fun v : V => D.Adj u v ∧ ¬ SpansOut D π T₁ r01 r11 u v)
    let B₂ := Finset.univ.filter (fun v : V => D.Adj u v ∧ ¬ SpansOut D π₂ T₂ r02 r'2 u v)
    let C := ({π (a + (j : ZMod n))} : Finset V)
    have hsub : A ⊆ B₁ ∪ B₂ ∪ C := by
      intro v hv
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨hadj, hnot⟩
      have hvu : v ≠ u := fun h => hDloop u (h ▸ hadj)
      set i := (π.symm v - a).val
      have hin : i < n := ZMod.val_lt (π.symm v - a)
      have hi1 : 1 ≤ i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        have hsub0 : π.symm v - a = 0 := by
          rw [← ZMod.natCast_zmod_val (π.symm v - a)]
          change (i : ZMod n) = 0
          rw [hi0, Nat.cast_zero]
        exact hvu (π.symm.injective (sub_eq_zero.1 hsub0))
      have hv_eq : v = π (a + (i : ZMod n)) := by
        have hcast : (i : ZMod n) = π.symm v - a := ZMod.natCast_zmod_val (π.symm v - a)
        rw [hcast, add_sub_cancel, Equiv.apply_symm_apply]
      by_cases hlt : i < j
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hadj, ?_⟩
        rw [hv_eq]
        exact not_spansOut_of_lt_jVal D T₁ r01 r11 u π hi1 hin hlt
      · by_cases heq : i = j
        · refine Finset.mem_union_right _ ?_
          simp only [C, Finset.mem_singleton]
          rw [hv_eq, heq]
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hadj, ?_⟩
          intro hsp2
          apply hnot
          have hij : j < i := by omega
          have hj_lt_pred : j < n - 1 := by omega
          have hsp1 : SpansOut D π T₁ r01 r11 u (π (a + (j : ZMod n))) :=
            spansOut_jVal_of_lt D T₁ r01 r11 u π hj_lt_pred
          rcases hsp1 with ⟨_, f₁, hinj₁, hhom₁, hfr₁, _, hint₁⟩
          rcases hsp2 with ⟨_, f₂, hinj₂, hhom₂, hfr₂, hfr'₂, hint₂⟩
          let f : W → V := fun w =>
            if h1 : w ∈ W₁ then f₁ ⟨w, h1⟩
            else f₂ ⟨w, (hcover w).resolve_left h1⟩
          have hf_W1 : ∀ (w : W) (hw : w ∈ W₁), f w = f₁ ⟨w, hw⟩ := by
            intro w hw; simp [f, hw]
          have hf_W2 : ∀ (w : W) (hw : w ∈ W₂), f w = f₂ ⟨w, hw⟩ := by
            intro w hw
            by_cases h1 : w ∈ W₁
            · have hwr : w = r := hinter w h1 hw
              subst hwr
              simp only [f, h1, ↓reduceDIte]
              exact hfr₁.trans hfr₂.symm
            · simp [f, h1]
          have hdisj : ∀ (x : W₁) (y : W₂), y ≠ r02 → f₁ x ≠ f₂ y := by
            intro x y hy heq_xy
            have hfy_ne_u : f₂ y ≠ u := by
              intro hfu
              apply hy
              exact hinj₂ (hfu.trans hfr₂.symm)
            have hfy_int : f₂ y ∈ interval π₂ u (π (a + (i : ZMod n))) := by
              rw [← hv_eq]; exact hint₂ y
            have hfy_pos := (mem_interval_psiOrd hn D T₁ r01 r11 u π hij hin hfy_int).resolve_left hfy_ne_u
            have hfx_int : (π.symm (f₁ x) - π.symm u).val ≤
                (π.symm (π (a + (j : ZMod n))) - π.symm u).val := hint₁ x
            rw [Equiv.symm_apply_apply] at hfx_int
            have hsub_j : (a + (j : ZMod n) - π.symm u).val = j := by
              change (π.symm u + (j : ZMod n) - π.symm u).val = j
              rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hj_lt]
            rw [hsub_j, heq_xy] at hfx_int
            omega
          refine ⟨hadj, f, ?_, ?_, ?_, ?_, ?_⟩
          · intro x y hxy
            by_cases hx1 : x ∈ W₁ <;> by_cases hy1 : y ∈ W₁
            · rw [hf_W1 x hx1, hf_W1 y hy1] at hxy
              exact congrArg Subtype.val (hinj₁ hxy)
            · have hy2 : y ∈ W₂ := (hcover y).resolve_left hy1
              have hyr : (⟨y, hy2⟩ : W₂) ≠ r02 := by
                intro h
                have hy_eq : y = r := congrArg Subtype.val h
                exact hy1 (hy_eq ▸ hr1)
              rw [hf_W1 x hx1, hf_W2 y hy2] at hxy
              exact False.elim (hdisj ⟨x, hx1⟩ ⟨y, hy2⟩ hyr hxy)
            · have hx2 : x ∈ W₂ := (hcover x).resolve_left hx1
              have hxr : (⟨x, hx2⟩ : W₂) ≠ r02 := by
                intro h
                have hx_eq : x = r := congrArg Subtype.val h
                exact hx1 (hx_eq ▸ hr1)
              rw [hf_W2 x hx2, hf_W1 y hy1] at hxy
              exact False.elim (hdisj ⟨y, hy1⟩ ⟨x, hx2⟩ hxr hxy.symm)
            · have hx2 : x ∈ W₂ := (hcover x).resolve_left hx1
              have hy2 : y ∈ W₂ := (hcover y).resolve_left hy1
              rw [hf_W2 x hx2, hf_W2 y hy2] at hxy
              exact congrArg Subtype.val (hinj₂ hxy)
          · intro x y hxy
            rcases hnocross x y hxy with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩
            · rw [hf_W1 x hx1, hf_W1 y hy1]
              exact hhom₁ ⟨x, hx1⟩ ⟨y, hy1⟩ hxy
            · rw [hf_W2 x hx2, hf_W2 y hy2]
              exact hhom₂ ⟨x, hx2⟩ ⟨y, hy2⟩ hxy
          · rw [hf_W1 r hr1]; exact hfr₁
          · rw [hf_W2 r' hr'_mem]; exact hfr'₂
          · intro w
            have hsub_j : (π.symm (π (a + (j : ZMod n))) - π.symm u).val = j := by
              rw [Equiv.symm_apply_apply]
              change (π.symm u + (j : ZMod n) - π.symm u).val = j
              rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hj_lt]
            have hsub_i : (π.symm v - π.symm u).val = i := rfl
            by_cases hw1 : w ∈ W₁
            · rw [hf_W1 w hw1]
              have h1 : (π.symm (f₁ ⟨w, hw1⟩) - π.symm u).val ≤
                  (π.symm (π (a + (j : ZMod n))) - π.symm u).val := hint₁ ⟨w, hw1⟩
              rw [hsub_j] at h1
              change (π.symm (f₁ ⟨w, hw1⟩) - π.symm u).val ≤ (π.symm v - π.symm u).val
              rw [hsub_i]
              omega
            · have hw2 : w ∈ W₂ := (hcover w).resolve_left hw1
              rw [hf_W2 w hw2]
              have h2 : f₂ ⟨w, hw2⟩ ∈ interval π₂ u (π (a + (i : ZMod n))) := by
                rw [← hv_eq]; exact hint₂ ⟨w, hw2⟩
              rcases mem_interval_psiOrd hn D T₁ r01 r11 u π hij hin h2 with hfu | ⟨_, hle⟩
              · change (π.symm (f₂ ⟨w, hw2⟩) - π.symm u).val ≤ (π.symm v - π.symm u).val
                rw [hfu, sub_self, ZMod.val_zero]
                exact Nat.zero_le _
              · change (π.symm (f₂ ⟨w, hw2⟩) - π.symm u).val ≤ (π.symm v - π.symm u).val
                rw [hsub_i]
                exact hle
    calc badOutAt D π T r r' u
        = A.card := rfl
      _ ≤ (B₁ ∪ B₂ ∪ C).card := Finset.card_le_card hsub
      _ ≤ (B₁ ∪ B₂).card + C.card := Finset.card_union_le _ _
      _ ≤ B₁.card + B₂.card + 1 := by
          have h1 := Finset.card_union_le B₁ B₂
          have hC : C.card = 1 := Finset.card_singleton _
          omega
  have hsum_u : ∀ u : V,
      ∑ π : ZMod n ≃ V, badOutAt D π T r r' u ≤
        (∑ π : ZMod n ≃ V, badOutAt D π (induceDigraph T W₁) ⟨r, hr1⟩ ⟨r₁, hr1_mem⟩ u) +
        (∑ π : ZMod n ≃ V, badOutAt D π (induceDigraph T W₂) ⟨r, hr2⟩ ⟨r', hr'_mem⟩ u) +
        Fintype.card (ZMod n ≃ V) := by
    intro u
    calc ∑ π : ZMod n ≃ V, badOutAt D π T r r' u
        ≤ ∑ π : ZMod n ≃ V,
            (badOutAt D π (induceDigraph T W₁) ⟨r, hr1⟩ ⟨r₁, hr1_mem⟩ u +
             badOutAt D (psiOrd hn D (induceDigraph T W₁) ⟨r, hr1⟩ ⟨r₁, hr1_mem⟩ u π)
               (induceDigraph T W₂) ⟨r, hr2⟩ ⟨r', hr'_mem⟩ u + 1) :=
          Finset.sum_le_sum fun π _ => hpoint_u u π
      _ = (∑ π : ZMod n ≃ V, badOutAt D π (induceDigraph T W₁) ⟨r, hr1⟩ ⟨r₁, hr1_mem⟩ u) +
          (∑ π : ZMod n ≃ V,
            badOutAt D (psiOrd hn D (induceDigraph T W₁) ⟨r, hr1⟩ ⟨r₁, hr1_mem⟩ u π)
              (induceDigraph T W₂) ⟨r, hr2⟩ ⟨r', hr'_mem⟩ u) +
          ∑ _π : ZMod n ≃ V, (1 : ℕ) := by
          simp [Finset.sum_add_distrib]
      _ = (∑ π : ZMod n ≃ V, badOutAt D π (induceDigraph T W₁) ⟨r, hr1⟩ ⟨r₁, hr1_mem⟩ u) +
          (∑ π : ZMod n ≃ V, badOutAt D π (induceDigraph T W₂) ⟨r, hr2⟩ ⟨r', hr'_mem⟩ u) +
          Fintype.card (ZMod n ≃ V) := by
          congr 1
          · congr 1
            exact Equiv.sum_comp (psiOrd hn D (induceDigraph T W₁) ⟨r, hr1⟩ ⟨r₁, hr1_mem⟩ u)
              (fun π => badOutAt D π (induceDigraph T W₂) ⟨r, hr2⟩ ⟨r', hr'_mem⟩ u)
          · simp
  unfold badOut
  rw [Finset.sum_comm, Finset.sum_comm (f := fun π u => badOutAt D π (induceDigraph T W₁) _ _ u),
    Finset.sum_comm (f := fun π u => badOutAt D π (induceDigraph T W₂) _ _ u)]
  calc ∑ u : V, ∑ π : ZMod n ≃ V, badOutAt D π T r r' u
      ≤ ∑ u : V,
          ((∑ π : ZMod n ≃ V, badOutAt D π (induceDigraph T W₁) ⟨r, hr1⟩ ⟨r₁, hr1_mem⟩ u) +
           (∑ π : ZMod n ≃ V, badOutAt D π (induceDigraph T W₂) ⟨r, hr2⟩ ⟨r', hr'_mem⟩ u) +
           Fintype.card (ZMod n ≃ V)) :=
        Finset.sum_le_sum fun u _ => hsum_u u
    _ = (∑ u : V, ∑ π : ZMod n ≃ V, badOutAt D π (induceDigraph T W₁) ⟨r, hr1⟩ ⟨r₁, hr1_mem⟩ u) +
        (∑ u : V, ∑ π : ZMod n ≃ V, badOutAt D π (induceDigraph T W₂) ⟨r, hr2⟩ ⟨r', hr'_mem⟩ u) +
        n * Fintype.card (ZMod n ≃ V) := by
        simp [Finset.sum_add_distrib, hcard]

/-- Tree-splitting helper: if `T` is an antidirected tree with `|W| ≥ 3`, `T.Adj r r'`,
and `r` has another neighbor `r₁ ≠ r'`, then `W` decomposes into two proper subtrees meeting at `r`. -/
private lemma split_antiTree {W : Type*} [Fintype W] (T : Digraph W) (hT : IsAntiTree T)
    (r r' r₁ : W) (hrr' : T.Adj r r') (hr₁ne : r₁ ≠ r') (hGadj : (SimpleGraph.fromRel T.Adj).Adj r r₁) :
    T.Adj r r₁ ∧
    ∃ (W₁ W₂ : Set W) (_ : Fintype W₁) (_ : Fintype W₂),
      r ∈ W₁ ∧ r ∈ W₂ ∧ r₁ ∈ W₁ ∧ r' ∈ W₂ ∧
      (∀ w, w ∈ W₁ ∨ w ∈ W₂) ∧
      (∀ w, w ∈ W₁ → w ∈ W₂ → w = r) ∧
      (∀ a b, T.Adj a b → (a ∈ W₁ ∧ b ∈ W₁) ∨ (a ∈ W₂ ∧ b ∈ W₂)) ∧
      IsAntiTree (induceDigraph T W₁) ∧
      IsAntiTree (induceDigraph T W₂) ∧
      Fintype.card W₁ < Fintype.card W ∧
      Fintype.card W₂ < Fintype.card W ∧
      Fintype.card W₁ + Fintype.card W₂ = Fintype.card W + 1 := by
  classical
  set G := SimpleGraph.fromRel T.Adj
  have hTree : G.IsTree := hT.2.1
  have hr_src : ∀ u, ¬ T.Adj u r := by
    rcases hT.2.2 r with h | h
    · exact h
    · exact False.elim (h r' hrr')
  have hrr₁ : T.Adj r r₁ := by
    rw [SimpleGraph.fromRel_adj] at hGadj
    rcases hGadj.2 with h | h
    · exact h
    · exact False.elim (hr_src r₁ h)
  have hrr₁_ne : r ≠ r₁ := hGadj.ne
  have hrr'_ne : r ≠ r' := by
    intro h; subst h; exact hT.1 r r hrr' hrr'
  have hGr' : G.Adj r r' := by
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hrr'_ne, Or.inl hrr'⟩
  -- Unique simple path from `r` to every vertex `w`.
  let P : ∀ w : W, G.Walk r w := fun w => (hTree.existsUnique_path r w).choose
  have hP_path : ∀ w : W, (P w).IsPath := fun w => (hTree.existsUnique_path r w).choose_spec.1
  have hP_uniq : ∀ {w : W} (q : G.Walk r w), q.IsPath → q = P w := fun q hq =>
    (hTree.existsUnique_path r _).choose_spec.2 q hq
  have hP_r₁ : P r₁ = SimpleGraph.Walk.cons hGadj SimpleGraph.Walk.nil := by
    symm
    apply hP_uniq
    simp [SimpleGraph.Walk.isPath_def, hrr₁_ne]
  have hP_r' : P r' = SimpleGraph.Walk.cons hGr' SimpleGraph.Walk.nil := by
    symm
    apply hP_uniq
    simp [SimpleGraph.Walk.isPath_def, hrr'_ne]
  let W₁ : Set W := { w | w = r ∨ r₁ ∈ (P w).support }
  let W₂ : Set W := { w | w = r ∨ r₁ ∉ (P w).support }
  have hr1 : r ∈ W₁ := Or.inl rfl
  have hr2 : r ∈ W₂ := Or.inl rfl
  have hr1_mem : r₁ ∈ W₁ := Or.inr (SimpleGraph.Walk.end_mem_support (P r₁))
  have hr'_mem : r' ∈ W₂ := by
    right
    rw [hP_r']
    simp [Ne.symm hrr₁_ne, hr₁ne]
  have hr'_not_W1 : r' ∉ W₁ := by
    rintro (h | h)
    · exact hrr'_ne h.symm
    · rw [hP_r'] at h
      simp [Ne.symm hrr₁_ne, hr₁ne] at h
  have hr₁_not_W2 : r₁ ∉ W₂ := by
    rintro (h | h)
    · exact hrr₁_ne h.symm
    · exact h (SimpleGraph.Walk.end_mem_support (P r₁))
  have hcover : ∀ w, w ∈ W₁ ∨ w ∈ W₂ := by
    intro w
    by_cases h : r₁ ∈ (P w).support
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  have hinter : ∀ w, w ∈ W₁ → w ∈ W₂ → w = r := by
    intro w h1 h2
    rcases h1 with hw1 | hw1
    · exact hw1
    · rcases h2 with hw2 | hw2
      · exact hw2
      · exact False.elim (hw2 hw1)
  -- TakeUntil stability: prefixes of `P w` are `P x`.
  have htake : ∀ (w x : W) (hx : x ∈ (P w).support), P x = (P w).takeUntil x hx := by
    intro w x hx
    symm
    exact hP_uniq _ ((hP_path w).takeUntil hx)
  -- No undirected edge crosses between `W₁ \ {r}` and `W₂ \ {r}`.
  have hnocross_G : ∀ a b : W, G.Adj a b → (a ∈ W₁ ∧ b ∈ W₁) ∨ (a ∈ W₂ ∧ b ∈ W₂) := by
    intro a b hab
    by_cases ha : a = r
    · subst ha
      rcases hcover b with hb1 | hb2
      · exact Or.inl ⟨hr1, hb1⟩
      · exact Or.inr ⟨hr2, hb2⟩
    · by_cases hb : b = r
      · subst hb
        rcases hcover a with ha1 | ha2
        · exact Or.inl ⟨ha1, hr1⟩
        · exact Or.inr ⟨ha2, hr2⟩
      · suffices h_same : ∀ x y : W, G.Adj x y → x ≠ r → y ≠ r →
            r₁ ∈ (P x).support → r₁ ∈ (P y).support by
          by_cases hx1 : r₁ ∈ (P a).support
          · exact Or.inl ⟨Or.inr hx1, Or.inr (h_same a b hab ha hb hx1)⟩
          · have hy1 : r₁ ∉ (P b).support := fun h => hx1 (h_same b a hab.symm hb ha h)
            exact Or.inr ⟨Or.inr hx1, Or.inr hy1⟩
        intro x y hxy hxr hyr hx_mem
        by_contra hy_not
        by_cases hxy_supp : x ∈ (P y).support
        · have hPx := htake y x hxy_supp
          have hsub := SimpleGraph.Walk.support_takeUntil_subset (P y) hxy_supp
          rw [← hPx] at hsub
          exact hy_not (hsub hx_mem)
        · let q : G.Walk r x := (P y).concat hxy.symm
          have hq_path : q.IsPath := (hP_path y).concat hxy_supp hxy.symm
          have hPx_eq : P x = q := (hP_uniq q hq_path).symm
          rw [hPx_eq] at hx_mem
          have hsupp : q.support = (P y).support ++ [x] := SimpleGraph.Walk.support_concat (P y) hxy.symm
          rw [hsupp, List.mem_append, List.mem_singleton] at hx_mem
          rcases hx_mem with h | hxr₁
          · exact hy_not h
          · subst hxr₁
            have hlen1 : (P r₁).length = 1 := by rw [hP_r₁]; rfl
            have hlen_q : q.length = (P y).length + 1 := SimpleGraph.Walk.length_concat (P y) hxy.symm
            have hPy_pos : 0 < (P y).length := by
              rcases hPy : P y with _ | ⟨_, _⟩
              · exact False.elim (hyr rfl)
              · simp
            rw [hPx_eq, hlen_q] at hlen1
            omega
  have hnocross : ∀ a b, T.Adj a b → (a ∈ W₁ ∧ b ∈ W₁) ∨ (a ∈ W₂ ∧ b ∈ W₂) := by
    intro a b hab
    have hne : a ≠ b := fun h => hT.1 a a (h ▸ hab) (h ▸ hab)
    exact hnocross_G a b ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl hab⟩)
  -- Vertices on `P w` stay inside `W₁` (resp. `W₂`).
  have hsupp_W2 : ∀ w ∈ W₂, ∀ x ∈ (P w).support, x ∈ W₂ := by
    intro w hw x hx
    rcases hw with hw_eq | hnot
    · rw [hw_eq] at hx
      have hPr : P r = SimpleGraph.Walk.nil := (hP_uniq .nil .nil).symm
      rw [hPr] at hx
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact Or.inl hx
    · right
      have hPx := htake w x hx
      have hsub := SimpleGraph.Walk.support_takeUntil_subset_support (P w) hx
      rw [← hPx] at hsub
      exact fun h => hnot (hsub h)
  have hsupp_W1 : ∀ w ∈ W₁, ∀ x ∈ (P w).support, x ∈ W₁ := by
    intro w hw x hx
    by_cases hxr : x = r
    · exact Or.inl hxr
    · rcases hw with hw_eq | hr1_in
      · rw [hw_eq] at hx
        have hPr : P r = SimpleGraph.Walk.nil := (hP_uniq .nil .nil).symm
        rw [hPr] at hx
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        exact False.elim (hxr hx)
      · -- Since `r₁ ∈ (P w).support`, `(P w).takeUntil r₁ = P r₁ = [r, r₁]`,
        -- so `P w` begins `r → r₁ → ...` and every `x ≠ r` on `P w` has `r₁` before it.
        have hhead : (P w).takeUntil r₁ hr1_in = SimpleGraph.Walk.cons hGadj SimpleGraph.Walk.nil := by
          rw [← htake w r₁ hr1_in, hP_r₁]
        -- Decompose `P w = (P w).takeUntil r₁ ++ (P w).dropUntil r₁`
        have hdecomp := SimpleGraph.Walk.take_spec (P w) hr1_in
        rw [hhead] at hdecomp
        -- Therefore `P w = Walk.cons hGadj ((P w).dropUntil r₁ hr1_in)`
        have hPw_eq : P w = SimpleGraph.Walk.cons hGadj ((P w).dropUntil r₁ hr1_in) := hdecomp.symm
        -- And `P x` is a prefix of `P w` ending at `x ≠ r`, so `P x` is non-nil and starts with `r → r₁`.
        have hPx := htake w x hx
        -- Actually check directly: if `P x = Walk.cons h1 q1`, compare with `P w`!
        have hr1_in_Px : r₁ ∈ (P x).support := by
          -- Show `x ∈ ((P w).dropUntil r₁ hr1_in).support`
          have hx_drop : x ∈ ((P w).dropUntil r₁ hr1_in).support := by
            rw [hPw_eq] at hx
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
            exact hx.resolve_left hxr
          -- Build path `r → r₁ → ... → x` inside `P w`:
          let d := (P w).dropUntil r₁ hr1_in
          have hd_path : d.IsPath := (hP_path w).dropUntil hr1_in
          have hnodup : (P w).support.Nodup := (hP_path w).support_nodup
          rw [hPw_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
          have hr_not_d : r ∉ d.support := hnodup.1
          let qx : G.Walk r x := SimpleGraph.Walk.cons hGadj (d.takeUntil x hx_drop)
          have hqx_path : qx.IsPath := by
            refine (hd_path.takeUntil hx_drop).cons ?_
            intro hr_in
            exact hr_not_d (SimpleGraph.Walk.support_takeUntil_subset d hx_drop hr_in)
          have hPx_eq : P x = qx := (hP_uniq qx hqx_path).symm
          rw [hPx_eq]
          simp [qx, SimpleGraph.Walk.start_mem_support]
        exact Or.inr hr1_in_Px
  -- Helper: any subset `S` closed under `P` and containing `r` induces an antidirected tree!
  have hinduce_tree : ∀ (S : Set W), r ∈ S →
      (∀ w ∈ S, ∀ x ∈ (P w).support, x ∈ S) → IsAntiTree (induceDigraph T S) := by
    intro S hrS hS_closed
    set GS := SimpleGraph.fromRel (induceDigraph T S).Adj
    have hGS_adj : ∀ u v : S, GS.Adj u v ↔ G.Adj u.1 v.1 := by
      intro u v
      simp only [GS, G, SimpleGraph.fromRel_adj, induceDigraph, ne_eq, Subtype.ext_iff]
    refine ⟨fun a b hab hba => hT.1 a.1 b.1 hab hba, ?_, fun v => ?_⟩
    · -- `GS.IsTree`: connected + acyclic
      refine ⟨?_, ?_⟩
      · -- Connected: lift `P w` for every `w : S` to `GS.Walk ⟨r, hrS⟩ w`
        have hreach_r : ∀ w : S, GS.Reachable ⟨r, hrS⟩ w := by
          intro w
          have hlift : ∀ {a b : W} (q : G.Walk a b),
              (∀ z ∈ q.support, z ∈ S) →
              ∀ (ha : a ∈ S) (hb : b ∈ S), GS.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
            intro a b q
            induction q with
            | nil =>
              intro _ ha hb
              exact SimpleGraph.Reachable.refl _
            | @cons u v c huv q' ih =>
              intro hq ha hc
              have hv : v ∈ S := hq v (by simp [SimpleGraph.Walk.start_mem_support])
              have hq' : ∀ z ∈ q'.support, z ∈ S := fun z hz => hq z (by simp [hz])
              have hstep : GS.Adj ⟨u, ha⟩ ⟨v, hv⟩ := (hGS_adj _ _).2 huv
              exact SimpleGraph.Reachable.trans hstep.reachable (ih hq' hv hc)
          exact hlift (P w.1) (hS_closed w.1 w.2) hrS w.2
        haveI : Nonempty S := ⟨⟨r, hrS⟩⟩
        exact SimpleGraph.Connected.mk fun u v => (hreach_r u).symm.trans (hreach_r v)
      · -- Acyclic: push cycles in `GS` forward to `G` via embedding `Subtype.val`.
        intro v c hc
        let fHom : GS →g G :=
          { toFun := Subtype.val
            map_rel' := fun h => (hGS_adj _ _).1 h }
        have hmap_cycle : (c.map fHom).IsCycle :=
          hc.map (f := fHom) Subtype.val_injective
        exact hTree.isAcyclic (c.map fHom) hmap_cycle
    · rcases hT.2.2 v.1 with h | h
      · exact Or.inl fun u => h u.1
      · exact Or.inr fun w => h w.1
  -- Cardinality identities via Finset filter
  have hcard12 : Fintype.card W₁ + Fintype.card W₂ = Fintype.card W + 1 := by
    let s1 : Finset W := Finset.univ.filter (fun w => w ∈ W₁)
    let s2 : Finset W := Finset.univ.filter (fun w => w ∈ W₂)
    have hs1 : Fintype.card W₁ = s1.card := by
      simp [s1, Fintype.card_subtype]
    have hs2 : Fintype.card W₂ = s2.card := by
      simp [s2, Fintype.card_subtype]
    have hunion : s1 ∪ s2 = Finset.univ := by
      ext w; simp [s1, s2, hcover w]
    have hinter_s : s1 ∩ s2 = {r} := by
      ext w
      simp only [s1, s2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => hinter w h1 h2, fun h => h ▸ ⟨hr1, hr2⟩⟩
    rw [hs1, hs2, ← Finset.card_union_add_card_inter, hunion, hinter_s,
      Finset.card_univ, Finset.card_singleton]
  have hlt1 : Fintype.card W₁ < Fintype.card W := by
    have hcard_lt : (Finset.univ.filter (fun w => w ∈ W₁)).card < (Finset.univ : Finset W).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => by
        have : r' ∈ Finset.univ.filter (fun w => w ∈ W₁) := h.symm ▸ Finset.mem_univ r'
        exact hr'_not_W1 (Finset.mem_filter.1 this).2⟩)
    simpa [Fintype.card_subtype] using hcard_lt
  have hlt2 : Fintype.card W₂ < Fintype.card W := by
    have hcard_lt : (Finset.univ.filter (fun w => w ∈ W₂)).card < (Finset.univ : Finset W).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => by
        have : r₁ ∈ Finset.univ.filter (fun w => w ∈ W₂) := h.symm ▸ Finset.mem_univ r₁
        exact hr₁_not_W2 (Finset.mem_filter.1 this).2⟩)
    simpa [Fintype.card_subtype] using hcard_lt
  exact ⟨hrr₁, W₁, W₂, inferInstance, inferInstance, hr1, hr2, hr1_mem, hr'_mem,
    hcover, hinter, hnocross, hinduce_tree W₁ hr1 hsupp_W1, hinduce_tree W₂ hr2 hsupp_W2,
    hlt1, hlt2, hcard12⟩

/-- In a tree with `|W| ≥ 3` and adjacent `r, r'`, at least one of `r, r'` has another neighbor. -/
private lemma exists_other_nbr {W : Type*} [Fintype W] {G : SimpleGraph W} (hTree : G.IsTree)
    (hcard : 3 ≤ Fintype.card W) {r r' : W} (hrr' : G.Adj r r') :
    (∃ w : W, G.Adj r w ∧ w ≠ r') ∨ (∃ w : W, G.Adj r' w ∧ w ≠ r) := by
  classical
  have hz_ex : ∃ z : W, z ≠ r ∧ z ≠ r' := by
    by_contra hall
    push_neg at hall
    have hsub : (Finset.univ : Finset W) ⊆ {r, r'} := by
      intro z _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h : z = r
      · exact Or.inl h
      · exact Or.inr (hall z h)
    have hle := Finset.card_le_card hsub
    have h2 : ({r, r'} : Finset W).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at hle
    omega
  rcases hz_ex with ⟨z, hzr, hzr'⟩
  rcases (hTree.existsUnique_path r z).exists with ⟨p, hp⟩
  cases p with
  | nil => exact False.elim (hzr rfl)
  | @cons _ w₀ _ h0 p' =>
    by_cases hw0 : w₀ = r'
    · subst hw0
      cases p' with
      | nil => exact False.elim (hzr' rfl)
      | @cons _ w₁ _ h1 p'' =>
        right
        refine ⟨w₁, h1, ?_⟩
        have hnd := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        intro h
        exact hnd.1 (Or.inr (h ▸ SimpleGraph.Walk.start_mem_support p''))
    · exact Or.inl ⟨w₀, h0, hw0⟩

/-- Lemma 2.1: Strong induction on `m = |W|` bounding `∑_π badOut D π T r r'`. -/
private lemma sum_badOut_le {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]
    (hcardV : Fintype.card V = n) (hn : 2 ≤ n) :
    ∀ m : ℕ, 2 ≤ m →
      ∀ (D : Digraph V), (∀ v, ¬ D.Adj v v) →
      ∀ (W : Type) [Fintype W] (T : Digraph W),
        Fintype.card W = m → IsAntiTree T →
        ∀ r r' : W, T.Adj r r' →
          ∑ π : ZMod n ≃ V, badOut D π T r r' ≤
            (m - 2) * n * Fintype.card (ZMod n ≃ V) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm D hDloop W _ T hcardW hT r r' hrr'
    by_cases hm2 : m = 2
    · -- Base case: `|W| = 2`, every arc `(u, v)` of `D` spans `(T, r, r')` in every `π`.
      subst hm2
      simp only [Nat.sub_self, zero_mul, Nat.le_zero]
      apply Finset.sum_eq_zero
      intro π _
      unfold badOut badOutAt
      apply Finset.sum_eq_zero
      intro u _
      classical
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ ⟨hadj, hnot⟩
      apply hnot
      have hrr'_ne : r ≠ r' := fun h => hT.1 r r (h ▸ hrr') (h ▸ hrr')
      have hW_eq : ∀ w : W, w = r ∨ w = r' := by
        intro w
        have hsub : ({r, r'} : Finset W) = Finset.univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          rw [Finset.card_univ, hcardW, Finset.card_pair hrr'_ne]
        have hw : w ∈ ({r, r'} : Finset W) := hsub.symm ▸ Finset.mem_univ w
        simpa using hw
      have huv_ne : u ≠ v := fun h => hDloop u (h ▸ hadj)
      let f : W → V := fun w => if w = r then u else v
      refine ⟨hadj, f, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        rcases hW_eq a with ha | ha <;> rcases hW_eq b with hb | hb
        · rw [ha, hb]
        · rw [ha, hb] at hab; simp [f, hrr'_ne.symm] at hab; exact False.elim (huv_ne hab)
        · rw [ha, hb] at hab; simp [f, hrr'_ne.symm] at hab; exact False.elim (huv_ne hab.symm)
        · rw [ha, hb]
      · intro a b hab
        rcases hW_eq a with ha | ha <;> rcases hW_eq b with hb | hb
        · rw [ha, hb] at hab; exact False.elim (hT.1 r r hab hab)
        · rw [ha, hb]; simp [f, hrr'_ne.symm, hadj]
        · rw [ha, hb] at hab; exact False.elim (hT.1 r r' hrr' hab)
        · rw [ha, hb] at hab; exact False.elim (hT.1 r' r' hab hab)
      · simp [f]
      · simp [f, hrr'_ne.symm]
      · intro w
        rcases hW_eq w with hw | hw <;> rw [hw]
        · simp [f, interval]
        · simp [f, hrr'_ne.symm, interval]
    · -- Inductive step: `m ≥ 3`.
      have hm3 : 3 ≤ m := by omega
      have hrr'_ne : r ≠ r' := fun h => hT.1 r r (h ▸ hrr') (h ▸ hrr')
      have hGrr' : (SimpleGraph.fromRel T.Adj).Adj r r' :=
        (SimpleGraph.fromRel_adj _ _ _).2 ⟨hrr'_ne, Or.inl hrr'⟩
      -- Helper to complete the inductive step once the source endpoint has another neighbor.
      have hstep : ∀ (D' : Digraph V) (_ : ∀ v, ¬ D'.Adj v v)
          (T' : Digraph W) (_ : IsAntiTree T') (s s' s₁ : W),
          T'.Adj s s' → s₁ ≠ s' → (SimpleGraph.fromRel T'.Adj).Adj s s₁ →
          ∑ π : ZMod n ≃ V, badOut D' π T' s s' ≤
            (m - 2) * n * Fintype.card (ZMod n ≃ V) := by
        intro D' hD'loop T' hT' s s' s₁ hss' hs1_ne hGs1
        rcases split_antiTree T' hT' s s' s₁ hss' hs1_ne hGs1 with
          ⟨hss₁, W₁, W₂, hF1, hF2, hs1, hs2, hs1_mem, hs'_mem, hcover, hinter, hnocross,
           hT1, hT2, hlt1, hlt2, hsum12⟩
        letI : Fintype W₁ := hF1
        letI : Fintype W₂ := hF2
        have hW1_ge2 : 2 ≤ Fintype.card W₁ := by
          have hne : (⟨s, hs1⟩ : W₁) ≠ ⟨s₁, hs1_mem⟩ := fun h =>
            hGs1.ne (congrArg Subtype.val h)
          exact Fintype.one_lt_card_iff.2 ⟨⟨s, hs1⟩, ⟨s₁, hs1_mem⟩, hne⟩
        have hW2_ge2 : 2 ≤ Fintype.card W₂ := by
          have hne : (⟨s, hs2⟩ : W₂) ≠ ⟨s', hs'_mem⟩ := by
            intro h
            have hss : s = s' := congrArg Subtype.val h
            exact hT'.1 s s (hss ▸ hss') (hss ▸ hss')
          exact Fintype.one_lt_card_iff.2 ⟨⟨s, hs2⟩, ⟨s', hs'_mem⟩, hne⟩
        have hsplit := sum_badOut_split hcardV hn D' hD'loop T' s s₁ s' W₁ W₂
          hs1 hs2 hs1_mem hs'_mem hcover hinter hnocross
        have hih1 := ih (Fintype.card W₁) (hcardW ▸ hlt1) hW1_ge2 D' hD'loop
          W₁ (induceDigraph T' W₁) rfl hT1 ⟨s, hs1⟩ ⟨s₁, hs1_mem⟩ hss₁
        have hih2 := ih (Fintype.card W₂) (hcardW ▸ hlt2) hW2_ge2 D' hD'loop
          W₂ (induceDigraph T' W₂) rfl hT2 ⟨s, hs2⟩ ⟨s', hs'_mem⟩ hss'
        have harith : (Fintype.card W₁ - 2) + (Fintype.card W₂ - 2) + 1 = m - 2 := by omega
        calc ∑ π : ZMod n ≃ V, badOut D' π T' s s'
            ≤ (∑ π : ZMod n ≃ V, badOut D' π (induceDigraph T' W₁) ⟨s, hs1⟩ ⟨s₁, hs1_mem⟩) +
              (∑ π : ZMod n ≃ V, badOut D' π (induceDigraph T' W₂) ⟨s, hs2⟩ ⟨s', hs'_mem⟩) +
              n * Fintype.card (ZMod n ≃ V) := hsplit
          _ ≤ (Fintype.card W₁ - 2) * n * Fintype.card (ZMod n ≃ V) +
              (Fintype.card W₂ - 2) * n * Fintype.card (ZMod n ≃ V) +
              n * Fintype.card (ZMod n ≃ V) := by omega
          _ = ((Fintype.card W₁ - 2) + (Fintype.card W₂ - 2) + 1) * n * Fintype.card (ZMod n ≃ V) := by
              ring
          _ = (m - 2) * n * Fintype.card (ZMod n ≃ V) := by rw [harith]
      rcases exists_other_nbr hT.2.1 (hcardW ▸ hm3) hGrr' with ⟨r₁, hGr₁, hr₁ne⟩ | ⟨r₁, hGr₁, hr₁ne⟩
      · exact hstep D hDloop T hT r r' r₁ hrr' hr₁ne hGr₁
      · rw [sum_badOut_rev D T r r']
        have hGr₁' : (SimpleGraph.fromRel (revDigraph T).Adj).Adj r' r₁ := by
          rw [fromRel_revDigraph]; exact hGr₁
        exact hstep (revDigraph D) hDloop (revDigraph T) (isAntiTree_rev hT)
          r' r r₁ hrr' hr₁ne hGr₁'

end OMAProofAntidirected

theorem S6Wrap_opg_antidirected_trees_in_digraphs.rootMain :
    type_of% @OMA.S_opg_antidirected_trees_in_digraphs.main := by
  intro V _ _ D _ k hDloop hArcs T hT
  have hAnti : OMAProofAntidirected.IsAntiTree T := hT
  -- From `IsTree`, `Fin k` is nonempty so `1 ≤ k`.
  have hneK : Nonempty (Fin k) := hAnti.2.1.connected.nonempty
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; exact IsEmpty.false hneK.some)
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    have hVpos : 0 < Fintype.card V := by
      by_contra h0
      have hcard0 : Fintype.card V = 0 := by omega
      have hempty : IsEmpty V := Fintype.card_eq_zero_iff.1 hcard0
      have hfilt : (Finset.univ.filter (fun p : V × V => D.Adj p.1 p.2)).card = 0 := by
        simp [Finset.eq_empty_of_isEmpty]
      rw [hcard0, hfilt] at hArcs
      simp at hArcs
    have hneV : Nonempty V := Fintype.card_pos_iff.1 hVpos
    refine ⟨fun _ => hneV.some, fun a b _ => Subsingleton.elim a b, fun a b hab => ?_⟩
    have heq : a = b := Subsingleton.elim a b
    subst heq
    exact False.elim (hAnti.1 a a hab hab)
  · -- Now `k ≥ 2`.
    have hk2 : 2 ≤ k := by omega
    set n := Fintype.card V
    have hArcs_nat : (k - 2) * n < (Finset.univ.filter (fun p : V × V => D.Adj p.1 p.2)).card := by
      have hk_cast : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
      have h1 : (((k - 2) * n : ℕ) : ℤ) <
          ((Finset.univ.filter (fun p : V × V => D.Adj p.1 p.2)).card : ℤ) := by
        push_cast [hk_cast]
        exact hArcs
      exact Int.ofNat_lt.1 h1
    have hArcs_pos : 0 < (Finset.univ.filter (fun p : V × V => D.Adj p.1 p.2)).card := by omega
    rcases Finset.card_pos.1 hArcs_pos with ⟨⟨u₀, v₀⟩, huv₀⟩
    have huv₀_adj : D.Adj u₀ v₀ := (Finset.mem_filter.1 huv₀).2
    have huv₀_ne : u₀ ≠ v₀ := fun h => hDloop u₀ (h ▸ huv₀_adj)
    have hn2 : 2 ≤ n := Fintype.one_lt_card_iff.2 ⟨u₀, v₀, huv₀_ne⟩
    haveI : NeZero n := ⟨by omega⟩
    -- Pick any arc `r → r'` of `T` (exists because `T` is connected with `k ≥ 2`).
    have hEdgeEx : ∃ r r' : Fin k, T.Adj r r' := by
      have hwalk_edge : ∀ {a b : Fin k}, a ≠ b →
          (SimpleGraph.fromRel T.Adj).Walk a b → ∃ r r' : Fin k, T.Adj r r' := by
        intro a b hab q
        cases q with
        | nil => exact False.elim (hab rfl)
        | @cons _ w _ hadj _ =>
          rw [SimpleGraph.fromRel_adj] at hadj
          rcases hadj.2 with h | h
          · exact ⟨a, w, h⟩
          · exact ⟨w, a, h⟩
      let v0 : Fin k := ⟨0, by omega⟩
      let v1 : Fin k := ⟨1, by omega⟩
      have hne01 : v0 ≠ v1 := by simp [v0, v1]
      rcases (hAnti.2.1.existsUnique_path v0 v1).exists with ⟨p, _⟩
      exact hwalk_edge hne01 p
    rcases hEdgeEx with ⟨r, r', hrr'⟩
    have hbound := OMAProofAntidirected.sum_badOut_le (V := V) (n := n) rfl hn2
      k hk2 D hDloop (Fin k) T (Fintype.card_fin k) hAnti r r' hrr'
    have hOrdPos : 0 < Fintype.card (ZMod n ≃ V) := by
      have he : Nonempty (ZMod n ≃ V) := by
        rw [← Fintype.card_eq]
        simp [ZMod.card, n]
      exact Fintype.card_pos_iff.2 he
    have hlt_sum :
        ∑ π : ZMod n ≃ V, OMAProofAntidirected.badOut D π T r r' <
          ∑ _π : ZMod n ≃ V, (Finset.univ.filter (fun p : V × V => D.Adj p.1 p.2)).card := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      have hstrict : (k - 2) * n * Fintype.card (ZMod n ≃ V) <
          (Finset.univ.filter (fun p : V × V => D.Adj p.1 p.2)).card * Fintype.card (ZMod n ≃ V) :=
        Nat.mul_lt_mul_of_pos_right hArcs_nat hOrdPos
      exact lt_of_le_of_lt hbound hstrict
    have hex_pi : ∃ π : ZMod n ≃ V,
        OMAProofAntidirected.badOut D π T r r' <
          (Finset.univ.filter (fun p : V × V => D.Adj p.1 p.2)).card := by
      by_contra hall
      push_neg at hall
      have hge := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => hall π
      omega
    rcases hex_pi with ⟨π, hpi⟩
    have hsp_ex : ∃ u v : V, OMAProofAntidirected.SpansOut D π T r r' u v := by
      by_contra hnone
      push Not at hnone
      have hle : (Finset.univ.filter (fun p : V × V => D.Adj p.1 p.2)).card ≤
          OMAProofAntidirected.badOut D π T r r' := by
        rw [OMAProofAntidirected.badOut_eq_card_prod]
        refine Finset.card_le_card_of_injOn id ?_ (fun _ _ _ _ h => h)
        intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, id_eq] at hp ⊢
        exact ⟨hp, hnone p.1 p.2⟩
      omega
    rcases hsp_ex with ⟨u, v, _, f, hinj, hhom, _⟩
    exact ⟨f, hinj, hhom⟩

theorem OMA.rootSolution_opg_antidirected_trees_in_digraphs_R1_H2 : OMA.R_opg_antidirected_trees_in_digraphs_R1.H2 := by
  intro V _ _ D _ k hk hloop hcard _ T hT
  refine S6Wrap_opg_antidirected_trees_in_digraphs.rootMain V D k hloop ?_ T hT
  have h2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
  rw [hcard, Nat.cast_add, Nat.cast_mul, h2, Nat.cast_one]
  linarith

theorem OMA.solution : OMA.R_opg_antidirected_trees_in_digraphs_R1_H2_R1.H2 :=
  by
  intro V _ _ D _ k hk hloop hcard hS T hT f _ _ hninj _ _
  obtain ⟨g, hginj, hghom⟩ := OMA.rootSolution_opg_antidirected_trees_in_digraphs_R1_H2 V D k hk hloop hcard hS T hT
  have hlt : (Finset.univ.image f).card < k := by
    have hle : (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin k)).card :=
      Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at hle
    refine lt_of_le_of_ne hle (fun h => hninj ?_)
    have h2 : (Finset.univ.image f).card = (Finset.univ : Finset (Fin k)).card := by
      rw [h, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_image_iff, Finset.coe_univ] at h2
    exact Set.injOn_univ.mp h2
  have hg : (Finset.univ.image g).card = k := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  exact ⟨g, hghom, fun x y _ e => hginj e, by omega⟩
