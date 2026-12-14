import OMAStatements.S_arxiv_2207_06244
import Mathlib

open SimpleGraph OMA.S_arxiv_2207_06244 in
theorem OMA.ws_cons_2207 {V : Type*} {G : SimpleGraph V} (sign : Sym2 V → ℤˣ) {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    walkSign sign (Walk.cons h p) = sign s(u, v) * walkSign sign p := by
  simp [walkSign, Walk.edges_cons]

open SimpleGraph OMA.S_arxiv_2207_06244 in
theorem OMA.ws_append_2207 {V : Type*} {G : SimpleGraph V} (sign : Sym2 V → ℤˣ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    walkSign sign (p.append q) = walkSign sign p * walkSign sign q := by
  simp [walkSign, Walk.edges_append, List.prod_append]

open SimpleGraph OMA.S_arxiv_2207_06244 in
theorem OMA.ws_reverse_2207 {V : Type*} {G : SimpleGraph V} (sign : Sym2 V → ℤˣ) {u v : V}
    (p : G.Walk u v) : walkSign sign p.reverse = walkSign sign p := by
  simp [walkSign, Walk.edges_reverse, List.map_reverse, List.prod_reverse]

open SimpleGraph OMA.S_arxiv_2207_06244 in
theorem OMA.ws_copy_2207 {V : Type*} {G : SimpleGraph V} (sign : Sym2 V → ℤˣ) {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    walkSign sign (p.copy hu hv) = walkSign sign p := by
  subst hu hv
  rfl

open SimpleGraph OMA.S_arxiv_2207_06244 in
theorem OMA.ws_bypass_2207 {V : Type*} [DecidableEq V] {G : SimpleGraph V} (sign : Sym2 V → ℤˣ)
    (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → walkSign sign c = 1) :
    ∀ {u v : V} (p : G.Walk u v), walkSign sign p = walkSign sign p.bypass := by
  intro u v p
  induction p with
  | nil => rfl
  | @cons u w v h p ih =>
    simp only [Walk.bypass]
    split_ifs with hs
    · rw [OMA.ws_cons_2207, ih]
      conv_lhs => rw [← p.bypass.take_spec hs]
      rw [OMA.ws_append_2207, ← mul_assoc]
      have ht : (p.bypass.takeUntil u hs).IsPath := (Walk.bypass_isPath p).takeUntil hs
      have key : sign s(u, w) * walkSign sign (p.bypass.takeUntil u hs) = 1 := by
        by_cases he : s(u, w) ∈ (p.bypass.takeUntil u hs).edges
        · have he' : s(w, u) ∈ (p.bypass.takeUntil u hs).edges := by
            rw [Sym2.eq_swap]
            exact he
          have hed : (p.bypass.takeUntil u hs).edges = [s(w, u)] := by
            rw [ht.eq_adj_toWalk_of_mem_edges he']
            simp [Adj.toWalk]
          rw [walkSign, hed, Sym2.eq_swap]
          simp [Int.units_mul_self]
        · have hc := hcyc u (Walk.cons h (p.bypass.takeUntil u hs))
            (Walk.cons_isCycle_iff _ h |>.2 ⟨ht, he⟩)
          rwa [OMA.ws_cons_2207] at hc
      rw [key, one_mul]
    · rw [OMA.ws_cons_2207, OMA.ws_cons_2207, ih]

open SimpleGraph OMA.S_arxiv_2207_06244 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_06244.main := by
  intro V G sign
  constructor
  · intro hcyc
    classical
    have L : ∀ (v : V) (c : G.Walk v v), walkSign sign c = 1 := by
      intro v c
      rw [OMA.ws_bypass_2207 sign hcyc c, Walk.isPath_iff_eq_nil.1 (Walk.bypass_isPath c)]
      rfl
    let root : V → V := fun v => (G.connectedComponentMk v).out
    have hreach : ∀ v, G.Reachable (root v) v := fun v =>
      ConnectedComponent.exact
        (show G.connectedComponentMk (root v) = G.connectedComponentMk v from Quot.out_eq _)
    let pw : ∀ v, G.Walk (root v) v := fun v => (hreach v).some
    refine ⟨fun v => walkSign sign (pw v), fun u v h => ?_⟩
    have hr : root u = root v := by
      simp only [root]
      rw [ConnectedComponent.eq.2 h.reachable]
    have hc := L _ (((pw u).copy hr rfl).append (Walk.cons h (pw v).reverse))
    rw [OMA.ws_append_2207, OMA.ws_copy_2207, OMA.ws_cons_2207, OMA.ws_reverse_2207] at hc
    show sign s(u, v) = walkSign sign (pw u) * walkSign sign (pw v)
    generalize walkSign sign (pw u) = a at hc ⊢
    generalize sign s(u, v) = t at hc ⊢
    generalize walkSign sign (pw v) = b at hc ⊢
    revert hc
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or t with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> decide
  · rintro ⟨label, hl⟩ v c _
    have gen : ∀ {a b : V} (p : G.Walk a b), walkSign sign p = label a * label b := by
      intro a b p
      induction p with
      | nil => simp [walkSign, Int.units_mul_self]
      | @cons a w b h p ih =>
        rw [OMA.ws_cons_2207, ih, hl _ _ h, mul_assoc, ← mul_assoc (label w),
          Int.units_mul_self, one_mul]
    rw [gen c, Int.units_mul_self]
