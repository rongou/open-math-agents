import OMAStatements.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs

/-!
# Non-edges versus feedback arc sets, cut reduction

For a nontrivial cut, its smaller direction can be deleted within budget if there are
at least twice as many missing cross pairs as arcs in that direction. The induced
digraphs on either side then have independent budgets. Induction reduces the
conjecture to graphs where every nontrivial cut fails this inequality.

There each arc must have a common underlying neighbor. Otherwise its two endpoints
form a cut with at most one cross arc and at least one missing cross pair for each
outside vertex. This removes the entire class of triangle-free underlying graphs,
including the sharp directed four-cycle. The remaining cases are H1 with a directed
four-cycle, and H2 without one. The latter has a literature route via Liang–Xu
(arXiv:1204.4516, Theorem 1.4); its formal proof remains a separate step.

Credit: @Air-crypto (Codex)
-/

namespace OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4
open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : Digraph V) [DecidableRel G.Adj]

omit [Fintype V] in
private theorem missing_swap (A B : Finset V) :
    (((A ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))).map (Equiv.prodComm V V).toEmbedding = ((B ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)) := by
  ext ⟨u,v⟩
  simp [eq_comm, and_left_comm, and_comm]

private theorem all_on_one_side {m : ℕ} (f : Fin m → ℕ)
    (h : ∀ i, f i ≤ f (finRotate m i)) : ∀ i j, f i = f j := by
  have hsum : (∑ i, f (finRotate m i)) = ∑ i, f i :=
    Equiv.sum_comp (finRotate m) _
  have he : ∀ i, f i = f (finRotate m i) := by
    intro i
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun j _ => h j)
      ⟨i,Finset.mem_univ i, lt_of_le_of_ne (h i) hne⟩
    omega
  intro i j
  have hwalk (d : ℕ) : ∀ a b : Fin m, a.val + d = b.val → f a = f b := by
    induction d with
    | zero =>
        intro a b hb
        exact congrArg f (Fin.ext (by omega : a.val = b.val))
    | succ d ih =>
        intro a b hb
        have hn : a.val + 1 < m := by omega
        let r : Fin m := ⟨a.val + 1, hn⟩
        have hr : finRotate m a = r := by
          apply Fin.ext
          cases m with
          | zero => exact (Nat.not_lt_zero _ a.isLt).elim
          | succ m =>
              have hlast : a ≠ Fin.last m := by
                intro ha
                have hv := congrArg Fin.val ha
                simp at hv
                omega
              exact coe_finRotate_of_ne_last hlast
        rw [he a, hr]
        exact ih r b (by dsimp [r]; omega)
  rcases le_total i.val j.val with h | h
  · exact hwalk (j.val-i.val) i j (by omega)
  · exact (hwalk (i.val-j.val) j i (by omega)).symm

omit [Fintype V] in
private theorem missing_disjoint_union {A B : Finset V} (hAB : Disjoint A B) :
    ((((A ∪ B) ×ˢ (A ∪ B)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))).card =
      (((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))).card + (((B ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))).card + 2 * (((A ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))).card := by
  have hm (x y : V) (hxA : x ∈ A) (hyB : y ∈ B) : x ≠ y := by
    intro h; subst y; exact Finset.disjoint_left.mp hAB hxA hyB
  have heq :
      (((A ∪ B) ×ˢ (A ∪ B)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)) =
        ((((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)) ∪ ((A ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))) ∪
          (((B ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)) ∪ ((B ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)))) := by
    ext ⟨u,v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]
    tauto
  have h1 : Disjoint (((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))) (((A ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))) := by
    rw [Finset.disjoint_left]
    intro ⟨u,v⟩ hA hB
    exact Finset.disjoint_left.mp hAB
      (Finset.mem_product.mp (Finset.mem_filter.mp hA).1).2
      (Finset.mem_product.mp (Finset.mem_filter.mp hB).1).2
  have h2 : Disjoint (((B ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))) (((B ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))) := by
    rw [Finset.disjoint_left]
    intro ⟨u,v⟩ hA hB
    exact Finset.disjoint_left.mp hAB
      (Finset.mem_product.mp (Finset.mem_filter.mp hA).1).2
      (Finset.mem_product.mp (Finset.mem_filter.mp hB).1).2
  have h3 : Disjoint (((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)) ∪ ((A ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))) (((B ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)) ∪ ((B ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))) := by
    rw [Finset.disjoint_left]
    intro ⟨u,v⟩ hA hB
    have hA' : u ∈ A := by
      rcases Finset.mem_union.mp hA with h | h <;>
        exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
    have hB' : u ∈ B := by
      rcases Finset.mem_union.mp hB with h | h <;>
        exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
    exact Finset.disjoint_left.mp hAB hA' hB'
  have hs : (((B ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))).card = (((A ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))).card := by
    rw [← missing_swap G A B, Finset.card_map]
  rw [heq, Finset.card_union_of_disjoint h3, Finset.card_union_of_disjoint h1,
    Finset.card_union_of_disjoint h2, hs]
  omega

omit [Fintype V] in
private theorem choose_cut {A B : Finset V} (hAB : Disjoint A B)
    (hM : 2 * min (((A ×ˢ B).filter (fun p => G.Adj p.1 p.2))).card (((B ×ˢ A).filter (fun p => G.Adj p.1 p.2))).card ≤ (((A ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))).card)
    (hA : (∃ F : Finset (_ × _), F ⊆ ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)) ∧
    (∀ (m : ℕ) (c : Fin m → _), (∀ i, c i ∈ A) → ¬ IsDirectedCycle (deleteArcs G F) c) ∧
    4 * F.card ≤ ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card)) (hB : (∃ F : Finset (_ × _), F ⊆ ((B ×ˢ B).filter (fun p => G.Adj p.1 p.2)) ∧
    (∀ (m : ℕ) (c : Fin m → _), (∀ i, c i ∈ B) → ¬ IsDirectedCycle (deleteArcs G F) c) ∧
    4 * F.card ≤ ((B ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card)) :
    (∃ F : Finset (_ × _), F ⊆ (((A ∪ B) ×ˢ (A ∪ B)).filter (fun p => G.Adj p.1 p.2)) ∧
    (∀ (m : ℕ) (c : Fin m → _), (∀ i, c i ∈ (A ∪ B)) → ¬ IsDirectedCycle (deleteArcs G F) c) ∧
    4 * F.card ≤ (((A ∪ B) ×ˢ (A ∪ B)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card) := by
  rcases hA with ⟨FA,hFA,hCA,hFAcount⟩
  rcases hB with ⟨FB,hFB,hCB,hFBcount⟩
  have hp (p : V × V) (X Y : Finset V) :
      p ∈ ((X ×ˢ Y).filter (fun p => G.Adj p.1 p.2)) ↔ p.1 ∈ X ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2 := by
    simp only [Finset.mem_filter, Finset.mem_product, and_assoc]
  have harg (side : Bool)
      (hc : 2 * (if side then ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)) else ((B ×ˢ A).filter (fun p => G.Adj p.1 p.2))).card ≤ (((A ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))).card) :
      (∃ F : Finset (_ × _), F ⊆ (((A ∪ B) ×ˢ (A ∪ B)).filter (fun p => G.Adj p.1 p.2)) ∧
    (∀ (m : ℕ) (c : Fin m → _), (∀ i, c i ∈ (A ∪ B)) → ¬ IsDirectedCycle (deleteArcs G F) c) ∧
    4 * F.card ≤ (((A ∪ B) ×ˢ (A ∪ B)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card) := by
    let D := if side then ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)) else ((B ×ˢ A).filter (fun p => G.Adj p.1 p.2))
    let F := (FA ∪ FB) ∪ D
    refine ⟨F, ?_, ?_, ?_⟩
    · intro p h
      rw [show F = (FA ∪ FB) ∪ D from rfl, Finset.mem_union, Finset.mem_union] at h
      apply (hp p (A ∪ B) (A ∪ B)).mpr
      rcases h with (h | h) | h
      · obtain ⟨hx,hy,hp'⟩ := (hp p A A).mp (hFA h)
        exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_left _ hy, hp'⟩
      · obtain ⟨hx,hy,hp'⟩ := (hp p B B).mp (hFB h)
        exact ⟨Finset.mem_union_right _ hx, Finset.mem_union_right _ hy, hp'⟩
      · cases side
        · change p ∈ ((B ×ˢ A).filter (fun p => G.Adj p.1 p.2)) at h
          obtain ⟨hx,hy,hp'⟩ := (hp p B A).mp h
          exact ⟨Finset.mem_union_right _ hx, Finset.mem_union_left _ hy, hp'⟩
        · change p ∈ ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)) at h
          obtain ⟨hx,hy,hp'⟩ := (hp p A B).mp h
          exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_right _ hy, hp'⟩
    · intro m c hmem hcycle
      have hm := hcycle.1
      let _ : NeZero m := ⟨by omega⟩
      let f : Fin m → ℕ := fun i => if c i ∈ A then (if side then 1 else 0)
        else (if side then 0 else 1)
      have hf : ∀ i, f i ≤ f (finRotate m i) := by
        intro i
        let j := finRotate m i
        have hedge : G.Adj (c i) (c j) := (hcycle.2.2 i).1
        have hnot : (c i,c j) ∉ F := (hcycle.2.2 i).2
        change f i ≤ f j
        by_cases hi : c i ∈ A <;> by_cases hj : c j ∈ A
        · simp [f, hi, hj]
        · cases side
          · simp [f,hi,hj]
          · have hBj : c j ∈ B := (Finset.mem_union.mp (hmem j)).resolve_left hj
            exfalso
            exact hnot (Finset.mem_union_right _ ((hp _ A B).mpr ⟨hi,hBj,hedge⟩))
        · cases side
          · have hBi : c i ∈ B := (Finset.mem_union.mp (hmem i)).resolve_left hi
            exfalso
            exact hnot (Finset.mem_union_right _ ((hp _ B A).mpr ⟨hBi,hj,hedge⟩))
          · simp [f,hi,hj]
        · simp [f, hi, hj]
      have hall := all_on_one_side f hf
      by_cases h0 : c 0 ∈ A
      · have hcA (i : Fin m) : c i ∈ A := by
          by_contra hi
          have heq := hall 0 i
          cases side <;> simp [f,h0,hi] at heq
        exact hCA m c hcA ⟨hcycle.1,hcycle.2.1,fun i => ⟨(hcycle.2.2 i).1,
          fun hh => (hcycle.2.2 i).2
            (Finset.mem_union_left _ (Finset.mem_union_left _ hh))⟩⟩
      · have hcB (i : Fin m) : c i ∈ B := by
          rcases Finset.mem_union.mp (hmem i) with hi | hi
          · have heq := hall 0 i
            cases side <;> simp [f,h0,hi] at heq
          · exact hi
        exact hCB m c hcB ⟨hcycle.1,hcycle.2.1,fun i => ⟨(hcycle.2.2 i).1,
          fun hh => (hcycle.2.2 i).2
            (Finset.mem_union_left _ (Finset.mem_union_right _ hh))⟩⟩
    · have hFU := Finset.card_union_le (FA ∪ FB) D
      have hFAB := Finset.card_union_le FA FB
      have hMissing := missing_disjoint_union G hAB
      change 2 * D.card ≤ (((A ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))).card at hc
      change 4 * ((FA ∪ FB) ∪ D).card ≤ ((((A ∪ B) ×ˢ (A ∪ B)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))).card
      omega
  rcases le_total (((A ×ˢ B).filter (fun p => G.Adj p.1 p.2))).card (((B ×ˢ A).filter (fun p => G.Adj p.1 p.2))).card with h | h
  · exact harg true (by simpa [min_eq_left h] using hM)
  · exact harg false (by simpa [min_eq_right h] using hM)

omit [Fintype V] in
private theorem pair_cut_count {a b : V} {B : Finset V} (hab : a ≠ b)
    (hAB : Disjoint ({a,b} : Finset V) B)
    (hopp : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (hcommon : ∀ v ∈ B,
      ¬ ((G.Adj a v ∨ G.Adj v a) ∧ (G.Adj b v ∨ G.Adj v b))) :
    ((({a,b} ×ˢ B).filter (fun p => G.Adj p.1 p.2))).card + (((B ×ˢ {a,b}).filter (fun p => G.Adj p.1 p.2))).card ≤
      ((({a,b} ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))).card := by
  let A : Finset V := {a,b}
  have hm (p : V × V) (X Y : Finset V) :
      p ∈ ((X ×ˢ Y).filter (fun p => G.Adj p.1 p.2)) ↔ p.1 ∈ X ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2 := by
    simp only [Finset.mem_filter, Finset.mem_product, and_assoc]
  have hnot (u : V) (hu : u ∈ B) : u ∉ A :=
    fun h => Finset.disjoint_left.mp hAB h hu
  have hnd : Disjoint (((A ×ˢ B).filter (fun p => G.Adj p.1 p.2))) (((B ×ˢ A).filter (fun p => G.Adj p.1 p.2))) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact hnot p.1 ((hm p B A).mp hq).1 ((hm p A B).mp hp).1
  have hMeq (u v w : V) (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ B)
      (huw : G.Adj u w ∨ G.Adj w u) (hvw : G.Adj v w ∨ G.Adj w v) : u = v := by
    change u ∈ ({a,b} : Finset V) at hu
    change v ∈ ({a,b} : Finset V) at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · exact (hcommon w hw ⟨huw,hvw⟩).elim
    · exact (hcommon w hw ⟨hvw,huw⟩).elim
    · rfl
  let getB : V × V → V := fun p => if p.1 ∈ A then p.2 else p.1
  have hle : (((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)) ∪ ((B ×ˢ A).filter (fun p => G.Adj p.1 p.2))).card ≤ B.card := by
    apply Finset.card_le_card_of_injOn getB
    · intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · obtain ⟨ha,hb,_⟩ := (hm p A B).mp h
        simpa [getB,ha] using hb
      · obtain ⟨hb,_,_⟩ := (hm p B A).mp h
        simpa [getB,hnot p.1 hb] using hb
    · rintro ⟨u,v⟩ hp ⟨x,y⟩ hq h
      rcases Finset.mem_union.mp hp with h | h <;>
        rcases Finset.mem_union.mp hq with k | k
      · obtain ⟨hu,hv,huv⟩ := (hm (u,v) A B).mp h
        obtain ⟨hx,hy,hxy⟩ := (hm (x,y) A B).mp k
        have he : v = y := by simpa [getB,hu,hx] using ‹getB (u,v) = getB (x,y)›
        subst y
        exact Prod.ext (hMeq u x v hu hx hv (Or.inl huv) (Or.inl hxy)) rfl
      · obtain ⟨hu,hv,huv⟩ := (hm (u,v) A B).mp h
        obtain ⟨hx,hy,hxy⟩ := (hm (x,y) B A).mp k
        have he : v = x := by simpa [getB,hu,hnot x hx] using ‹getB (u,v) = getB (x,y)›
        subst x
        have he := hMeq u y v hu hy hv (Or.inl huv) (Or.inr hxy)
        subst y
        exact (hopp u v huv hxy).elim
      · obtain ⟨hu,hv,huv⟩ := (hm (u,v) B A).mp h
        obtain ⟨hx,hy,hxy⟩ := (hm (x,y) A B).mp k
        have he : u = y := by simpa [getB,hnot u hu,hx] using ‹getB (u,v) = getB (x,y)›
        subst y
        have he := hMeq v x u hv hx hu (Or.inr huv) (Or.inl hxy)
        subst x
        exact (hopp u v huv hxy).elim
      · obtain ⟨hu,hv,huv⟩ := (hm (u,v) B A).mp h
        obtain ⟨hx,hy,hxy⟩ := (hm (x,y) B A).mp k
        have he : u = x := by simpa [getB,hnot u hu,hnot x hx] using ‹getB (u,v) = getB (x,y)›
        subst x
        exact Prod.ext rfl (hMeq v y u hv hy hu (Or.inr huv) (Or.inr hxy))
  have hlarge : B.card ≤ (((A ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))).card := by
    let f := fun u => ((if G.Adj a u ∨ G.Adj u a then b else a),u)
    apply Finset.card_le_card_of_injOn f
    · intro u hu
      by_cases ha : G.Adj a u ∨ G.Adj u a
      · have hb := fun h => hcommon u hu ⟨ha,h⟩
        have hbu : b ≠ u := by intro h; subst u; exact hnot b hu (by simp [A])
        simpa [f,ha,A,hbu,not_or.mp hb] using hu
      · have hau : a ≠ u := by intro h; subst u; exact hnot a hu (by simp [A])
        simpa [f,ha,A,hau,not_or.mp ha] using hu
    · intro u _ v _ h
      exact congrArg Prod.snd h
  change (((A ×ˢ B).filter (fun p => G.Adj p.1 p.2))).card + (((B ×ˢ A).filter (fun p => G.Adj p.1 p.2))).card ≤ (((A ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))).card
  rw [← Finset.card_union_of_disjoint hnd]
  exact hle.trans hlarge

omit [Fintype V] [DecidableRel G.Adj] in
private theorem no_short_oriented (hs : ∀ (m : ℕ) (c : Fin m → V),
    m ≤ 3 → ¬ IsDirectedCycle G c) : ∀ u v, G.Adj u v → ¬ G.Adj v u := by
  intro a b hab hba
  by_cases h : a = b
  · subst b
    apply hs 1 (fun _ => a) (by omega)
    exact ⟨by omega, fun i j _ => Subsingleton.elim i j, fun _ => hab⟩
  · let c : Fin 2 → V := ![a,b]
    apply hs 2 c (by omega)
    refine ⟨by omega, ?_, ?_⟩
    · intro i j
      have h' : b ≠ a := Ne.symm h
      fin_cases i <;> fin_cases j <;> simp [c,h,h']
    · intro i
      fin_cases i
      · exact hab
      · exact hba

omit [Fintype V] in
private theorem base_cuts (A : Finset V)
    (hA : ∀ (m : ℕ) (c : Fin m → V), (∀ i, c i ∈ A) → ¬ IsDirectedCycle G c) :
    (∃ F : Finset (_ × _), F ⊆ ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)) ∧
    (∀ (m : ℕ) (c : Fin m → _), (∀ i, c i ∈ A) → ¬ IsDirectedCycle (deleteArcs G F) c) ∧
    4 * F.card ≤ ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card) := by
  refine ⟨∅, Finset.empty_subset _, ?_, by simp⟩
  intro m c hmem h
  exact hA m c hmem ⟨h.1,h.2.1,fun i => (h.2.2 i).1⟩

omit [Fintype V] in
private theorem triangles_of_no_cut (hs : ∀ (m : ℕ) (c : Fin m → V),
    m ≤ 3 → ¬ IsDirectedCycle G c) {S : Finset V} (hS : 3 ≤ S.card)
    (hNC : (∀ T : Finset V, T.Nonempty → T ⊂ S →
    ((T ×ˢ (S \ T)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card <
      2 * min ((T ×ˢ (S \ T)).filter (fun p => G.Adj p.1 p.2)).card (((S \ T) ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card)) : (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ c ∈ S,
    (G.Adj a c ∨ G.Adj c a) ∧ (G.Adj b c ∨ G.Adj c b)) := by
  have hopp := no_short_oriented G hs
  intro a ha b hb hab
  have hne : a ≠ b := by intro h; subst b; exact hopp a a hab hab
  let P : Finset V := {a,b}
  let B := S \ P
  have hP : P ⊂ S := by
    have hs' : P ⊆ S := by
      intro v hv
      have : v = a ∨ v = b := by simpa [P] using hv
      rcases this with rfl | rfl
      exacts [ha,hb]
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hs', ?_⟩
    intro he
    have hcard : P.card = 2 := Finset.card_pair hne
    rw [he] at hcard
    omega
  have hAB : Disjoint P B := Finset.disjoint_sdiff
  have hPn : P.Nonempty := ⟨a,by simp [P]⟩
  by_contra! hn
  have h := pair_cut_count G hne hAB hopp (fun v hv hvab => (not_or.mpr (hn v (Finset.mem_sdiff.mp hv).1 hvab.1)) hvab.2)
  have hncut := hNC P hPn hP
  have hleft := min_le_left (((P ×ˢ B).filter (fun p => G.Adj p.1 p.2))).card (((B ×ˢ P).filter (fun p => G.Adj p.1 p.2))).card
  have hright := min_le_right (((P ×ˢ B).filter (fun p => G.Adj p.1 p.2))).card (((B ×ˢ P).filter (fun p => G.Adj p.1 p.2))).card
  change (((P ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))).card < 2 * min (((P ×ˢ B).filter (fun p => G.Adj p.1 p.2))).card (((B ×ˢ P).filter (fun p => G.Adj p.1 p.2))).card at hncut
  change (((P ×ˢ B).filter (fun p => G.Adj p.1 p.2))).card + (((B ×ˢ P).filter (fun p => G.Adj p.1 p.2))).card ≤ (((P ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1))).card at h
  omega

private theorem build_from_cuts (finish : ∀ S : Finset V, (∀ T : Finset V, T.Nonempty → T ⊂ S →
    ((T ×ˢ (S \ T)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card <
      2 * min ((T ×ˢ (S \ T)).filter (fun p => G.Adj p.1 p.2)).card (((S \ T) ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card) →
    (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ c ∈ S,
    (G.Adj a c ∨ G.Adj c a) ∧ (G.Adj b c ∨ G.Adj c b)) → (∃ F : Finset (_ × _), F ⊆ ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)) ∧
    (∀ (m : ℕ) (c : Fin m → _), (∀ i, c i ∈ S) → ¬ IsDirectedCycle (deleteArcs G F) c) ∧
    4 * F.card ≤ ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card))
    (hs : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) :
    ∀ S : Finset V, (∃ F : Finset (_ × _), F ⊆ ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)) ∧
    (∀ (m : ℕ) (c : Fin m → _), (∀ i, c i ∈ S) → ¬ IsDirectedCycle (deleteArcs G F) c) ∧
    4 * F.card ≤ ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card) := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | _ S ih =>
    by_cases ha : ∀ (m : ℕ) (c : Fin m → V), (∀ i, c i ∈ S) → ¬ IsDirectedCycle G c
    · exact base_cuts G S ha
    by_cases hNC : (∀ T : Finset V, T.Nonempty → T ⊂ S →
    ((T ×ˢ (S \ T)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card <
      2 * min ((T ×ˢ (S \ T)).filter (fun p => G.Adj p.1 p.2)).card (((S \ T) ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card)
    · have hS : 3 ≤ S.card := by
        push Not at ha
        obtain ⟨m,c,hc,hcyc⟩ := ha
        have hm : 3 < m := by by_contra! h; exact hs m c h hcyc
        have hle := Fintype.card_le_of_injective
          (fun i => (⟨c i,hc i⟩ : ↥S))
          (fun i j hh => hcyc.2.1 (congrArg Subtype.val hh))
        simpa using (show 3 ≤ Fintype.card ↥S from by
          rw [Fintype.card_fin] at hle
          omega)
      have ht := triangles_of_no_cut G hs hS hNC
      exact finish S hNC ht
    · push Not at hNC
      obtain ⟨A,ha',hAS,hcut⟩ := hNC
      have hB := Finset.sdiff_ssubset hAS.le ha'
      have hEq := Finset.union_sdiff_of_subset hAS.le
      rw [← hEq]
      exact choose_cut G Finset.disjoint_sdiff hcut (ih A hAS) (ih (S \ A) hB)

/-- The remaining induced subgraphs with a directed four-cycle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    ∀ S : Finset V,
      (∀ A : Finset V, A.Nonempty → A ⊂ S →
        ((A ×ˢ (S \ A)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card <
          2 * min
            ((A ×ˢ (S \ A)).filter (fun p => G.Adj p.1 p.2)).card
            (((S \ A) ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ c ∈ S,
        (G.Adj a c ∨ G.Adj c a) ∧ (G.Adj b c ∨ G.Adj c b)) →
      (∃ c : Fin 4 → V, (∀ i, c i ∈ S) ∧ IsDirectedCycle G c) →
      ∃ F : Finset (V × V),
        F ⊆ (S ×ˢ S).filter (fun p => G.Adj p.1 p.2) ∧
        (∀ (m : ℕ) (c : Fin m → V), (∀ i, c i ∈ S) →
          ¬ IsDirectedCycle (deleteArcs G F) c) ∧
        4 * F.card ≤
          ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card

/-- The remaining induced subgraphs with no directed four-cycle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    ∀ S : Finset V,
      (∀ A : Finset V, A.Nonempty → A ⊂ S →
        ((A ×ˢ (S \ A)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card <
          2 * min
            ((A ×ˢ (S \ A)).filter (fun p => G.Adj p.1 p.2)).card
            (((S \ A) ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ c ∈ S,
        (G.Adj a c ∨ G.Adj c a) ∧ (G.Adj b c ∨ G.Adj c b)) →
      (∀ c : Fin 4 → V, (∀ i, c i ∈ S) → ¬ IsDirectedCycle G c) →
      ∃ F : Finset (V × V),
        F ⊆ (S ×ˢ S).filter (fun p => G.Adj p.1 p.2) ∧
        (∀ (m : ℕ) (c : Fin m → V), (∀ i, c i ∈ S) →
          ¬ IsDirectedCycle (deleteArcs G F) c) ∧
        4 * F.card ≤
          ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card

theorem main : H1 → H2 → type_of% @OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs.main := by
  intro h1 h2 V _ _ G _ hs
  have finish (S : Finset V) (hcut : (∀ T : Finset V, T.Nonempty → T ⊂ S →
    ((T ×ˢ (S \ T)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card <
      2 * min ((T ×ˢ (S \ T)).filter (fun p => G.Adj p.1 p.2)).card (((S \ T) ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card)) (ht : (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ c ∈ S,
    (G.Adj a c ∨ G.Adj c a) ∧ (G.Adj b c ∨ G.Adj c b))) :
      (∃ F : Finset (_ × _), F ⊆ ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)) ∧
    (∀ (m : ℕ) (c : Fin m → _), (∀ i, c i ∈ S) → ¬ IsDirectedCycle (deleteArcs G F) c) ∧
    4 * F.card ≤ ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card) := by
    classical
    by_cases h4 : ∃ c : Fin 4 → V, (∀ i, c i ∈ S) ∧ IsDirectedCycle G c
    · exact h1 V G hs S hcut ht h4
    · push Not at h4
      exact h2 V G hs S hcut ht h4
  obtain ⟨F,hF,hC,hn⟩ := build_from_cuts G finish hs Finset.univ
  refine ⟨F,fun p hp => (Finset.mem_filter.mp (hF hp)).2,
    fun m c => hC m c (fun _ => Finset.mem_univ _), ?_⟩
  simp only [Finset.univ_product_univ] at hn
  exact hn

end OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4
