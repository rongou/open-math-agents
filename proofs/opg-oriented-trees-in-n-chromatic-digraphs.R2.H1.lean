import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R2

/-!
# Oriented trees in n-chromatic digraphs, reduction R2, step H1

Credit: @bigdegenenergy (reduction and this proof); statement credit @LAPRAI.

Trees of order 2 and 3 embed in every digraph of chromatic number at least `2k - 2`.
* `k = 2`: a 2-chromatic digraph has an arc.
* `k = 3`: a 4-chromatic digraph has an out-star (otherwise every outdegree is at most one, the
  underlying graph is 2-degenerate, hence 3-colourable), an in-star (reverse the arcs) and a
  directed 2-path (otherwise an explicit 3-colouring by source / sink / digon exists). Every
  oriented tree on 3 vertices is one of these after relabelling.
-/

namespace OMA.H1Proof_oriented_trees

open SimpleGraph

/-- Degeneracy colouring: if every nonempty finset has a vertex with at most two neighbours inside,
the graph is 3-colourable. -/
theorem colorable_of_degen {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter (fun w => G.Adj v w)).card ≤ 2) :
    G.Colorable 3 := by
  classical
  have key : ∀ S : Finset V, ∃ c : V → Fin 3, ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      rcases S.eq_empty_or_nonempty with rfl | hne
      · exact ⟨fun _ => 0, by simp⟩
      obtain ⟨v, hv, hdeg⟩ := h S hne
      obtain ⟨c, hc⟩ := ih (S.erase v) (Finset.erase_ssubset hv)
      have hex : ∃ k : Fin 3, k ∉ (S.filter (fun w => G.Adj v w)).image c := by
        by_contra hk
        push_neg at hk
        have h1 : (Finset.univ : Finset (Fin 3)) ⊆ (S.filter (fun w => G.Adj v w)).image c :=
          fun k _ => hk k
        have h2 := Finset.card_le_card h1
        have h3 := Finset.card_image_le (s := S.filter (fun w => G.Adj v w)) (f := c)
        simp only [Finset.card_univ, Fintype.card_fin] at h2
        omega
      obtain ⟨k, hk⟩ := hex
      refine ⟨Function.update c v k, ?_⟩
      intro u hu w hw huw
      by_cases huv : u = v
      · subst huv
        have hwv : w ≠ u := (G.ne_of_adj huw).symm
        rw [Function.update_self, Function.update_of_ne hwv]
        intro hkc
        apply hk
        exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hw, huw⟩, hkc.symm⟩
      · by_cases hwv : w = v
        · subst hwv
          rw [Function.update_self, Function.update_of_ne huv]
          intro hkc
          apply hk
          exact Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨hu, huw.symm⟩, hkc⟩
        · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
          exact hc u (Finset.mem_erase.2 ⟨huv, hu⟩) w (Finset.mem_erase.2 ⟨hwv, hw⟩) huw
  obtain ⟨c, hc⟩ := key Finset.univ
  exact ⟨SimpleGraph.Coloring.mk c
    (fun {u w} huw => hc u (Finset.mem_univ _) w (Finset.mem_univ _) huw)⟩

/-- A 4-chromatic relation has an out-star. -/
theorem outstar {V : Type} [Fintype V] (R : V → V → Prop)
    (hχ : ((4 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel R).chromaticNumber) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ R x y ∧ R x z := by
  classical
  by_contra hno
  push_neg at hno
  have hout : ∀ S : Finset V, ∀ x, (S.filter (fun w => x ≠ w ∧ R x w)).card ≤ 1 := by
    intro S x
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    by_contra hab
    exact hno x a b ha.2.1 hb.2.1 hab ha.2.2 hb.2.2
  have hcol : (SimpleGraph.fromRel R).Colorable 3 := by
    apply colorable_of_degen
    intro S hS
    by_contra hall
    push_neg at hall
    have hsplit : ∀ v, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card ≤
        (S.filter (fun w => v ≠ w ∧ R v w)).card + (S.filter (fun w => w ≠ v ∧ R w v)).card := by
      intro v
      calc _ ≤ ((S.filter (fun w => v ≠ w ∧ R v w)) ∪ (S.filter (fun w => w ≠ v ∧ R w v))).card := by
            apply Finset.card_le_card
            intro w hw
            simp only [Finset.mem_filter, SimpleGraph.fromRel_adj] at hw
            simp only [Finset.mem_union, Finset.mem_filter]
            obtain ⟨hwS, hne, hr | hr⟩ := hw
            · exact Or.inl ⟨hwS, hne, hr⟩
            · exact Or.inr ⟨hwS, Ne.symm hne, hr⟩
        _ ≤ _ := Finset.card_union_le _ _
    have hin : ∑ v ∈ S, (S.filter (fun w => w ≠ v ∧ R w v)).card
        = ∑ w ∈ S, (S.filter (fun v => w ≠ v ∧ R w v)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hsum1 : ∑ v ∈ S, (S.filter (fun w => v ≠ w ∧ R v w)).card ≤ S.card := by
      have := Finset.sum_le_card_nsmul S (fun v => (S.filter (fun w => v ≠ w ∧ R v w)).card) 1
        (fun v _ => hout S v)
      simpa using this
    have h1 : ∑ v ∈ S, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card ≤ 2 * S.card := by
      calc _ ≤ ∑ v ∈ S, ((S.filter (fun w => v ≠ w ∧ R v w)).card
              + (S.filter (fun w => w ≠ v ∧ R w v)).card) := Finset.sum_le_sum (fun v _ => hsplit v)
        _ = _ := Finset.sum_add_distrib
        _ ≤ S.card + S.card := by rw [hin]; exact add_le_add hsum1 hsum1
        _ = 2 * S.card := by ring
    have h2 := Finset.card_nsmul_le_sum S
      (fun v => (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card) 3
      (fun v hv => hall v hv)
    simp only [smul_eq_mul] at h2
    have := hS.card_pos
    omega
  have := le_trans hχ hcol.chromaticNumber_le
  have h43 : (4 : ℕ) ≤ 3 := by exact_mod_cast this
  omega

/-- A 4-chromatic relation has a directed 2-path on distinct vertices. -/
theorem path2 {V : Type} [Fintype V] (R : V → V → Prop)
    (hχ : ((4 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel R).chromaticNumber) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ R x y ∧ R y z := by
  classical
  by_contra hno
  push_neg at hno
  let e := Fintype.equivFin V
  let c : V → Fin 3 := fun v =>
    if (∃ w, v ≠ w ∧ R v w) then
      (if (∃ w, w ≠ v ∧ R w v) then (if (∀ w, v ≠ w → R v w → e v < e w) then 2 else 1) else 1)
    else 0
  have key : ∀ u v, u ≠ v → R u v → c u ≠ c v := by
    intro u v huv huv'
    have hu_out : ∃ w, u ≠ w ∧ R u w := ⟨v, huv, huv'⟩
    by_cases hv_out : ∃ w, v ≠ w ∧ R v w
    · obtain ⟨w, hvw, hvw'⟩ := hv_out
      have hwu : w = u := by
        by_contra hwu
        exact hno u v w huv (fun h => hwu h.symm) hvw huv' hvw'
      subst hwu
      have huo : ∀ t, w ≠ t → R w t → t = v := by
        intro t h1 h2
        by_contra h3
        exact hno v w t (Ne.symm huv) (fun h => h3 h.symm) h1 hvw' h2
      have hvo : ∀ t, v ≠ t → R v t → t = w := by
        intro t h1 h2
        by_contra h3
        exact hno w v t huv (fun h => h3 h.symm) h1 huv' h2
      have hu_in : ∃ t, t ≠ w ∧ R t w := ⟨v, Ne.symm huv, hvw'⟩
      have hv_in : ∃ t, t ≠ v ∧ R t v := ⟨w, huv, huv'⟩
      have hv_out' : ∃ t, v ≠ t ∧ R v t := ⟨w, Ne.symm huv, hvw'⟩
      have heu : e w ≠ e v := fun h => huv (e.injective h)
      have hcu : c w = if e w < e v then 2 else 1 := by
        simp only [c]
        rw [if_pos hu_out, if_pos hu_in]
        congr 1
        apply propext
        constructor
        · intro h; exact h v huv huv'
        · intro h t ht ht'; rw [huo t ht ht']; exact h
      have hcv : c v = if e v < e w then 2 else 1 := by
        simp only [c]
        rw [if_pos hv_out', if_pos hv_in]
        congr 1
        apply propext
        constructor
        · intro h; exact h w (Ne.symm huv) hvw'
        · intro h t ht ht'; rw [hvo t ht ht']; exact h
      rw [hcu, hcv]
      split_ifs with h1 h2 h2
      · exact absurd h2 (lt_asymm h1)
      · decide
      · decide
      · exact absurd (le_antisymm (not_lt.1 h2) (not_lt.1 h1)) heu
    · have hcv : c v = 0 := by
        simp only [c]
        rw [if_neg hv_out]
      have hcu : c u ≠ 0 := by
        simp only [c]
        rw [if_pos hu_out]
        split_ifs <;> decide
      rw [hcv]
      exact hcu
  have hcol : (SimpleGraph.fromRel R).Colorable 3 := by
    refine ⟨SimpleGraph.Coloring.mk c (fun {u v} h => ?_)⟩
    rw [SimpleGraph.fromRel_adj] at h
    obtain ⟨hne, h | h⟩ := h
    · exact key u v hne h
    · exact (key v u (Ne.symm hne) h).symm
  have := le_trans hχ hcol.chromaticNumber_le
  have h43 : (4 : ℕ) ≤ 3 := by exact_mod_cast this
  omega

theorem inj3 {V : Type} {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective ![x, y, z] := by
  have hyx := hxy.symm
  have hzx := hxz.symm
  have hzy := hyz.symm
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

theorem core3 {V : Type} (D : Digraph V)
    (hP : ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ D.Adj x y ∧ D.Adj y z)
    (hO : ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ D.Adj x y ∧ D.Adj x z)
    (hI : ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ D.Adj y x ∧ D.Adj z x)
    (A : Fin 3 → Fin 3 → Prop) (hanti : ∀ a b, A a b → ¬ A b a)
    (h12 : ¬ A 1 2) (h21 : ¬ A 2 1) :
    ∃ f : Fin 3 → V, Function.Injective f ∧ ∀ a b, A a b → D.Adj (f a) (f b) := by
  have h00 : ¬ A 0 0 := fun h => hanti 0 0 h h
  have h11 : ¬ A 1 1 := fun h => hanti 1 1 h h
  have h22 : ¬ A 2 2 := fun h => hanti 2 2 h h
  have a01 := hanti 0 1
  have a02 := hanti 0 2
  clear hanti
  by_cases hin : ¬ A 1 0 ∧ ¬ A 2 0
  · obtain ⟨x, y, z, hxy, hxz, hyz, e1, e2⟩ := hO
    refine ⟨![x, y, z], inj3 hxy hxz hyz, ?_⟩
    obtain ⟨n1, n2⟩ := hin
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  by_cases hout : ¬ A 0 1 ∧ ¬ A 0 2
  · obtain ⟨x, y, z, hxy, hxz, hyz, e1, e2⟩ := hI
    refine ⟨![x, y, z], inj3 hxy hxz hyz, ?_⟩
    obtain ⟨n1, n2⟩ := hout
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨x, y, z, hxy, hxz, hyz, e1, e2⟩ := hP
  by_cases h10 : A 1 0
  · -- path 1 → 0 → 2
    have n01 : ¬ A 0 1 := fun h => a01 h h10
    have h02 : A 0 2 := by tauto
    have n20 : ¬ A 2 0 := a02 h02
    refine ⟨![y, x, z], inj3 hxy.symm hyz hxz, ?_⟩
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  · -- path 2 → 0 → 1
    have h20 : A 2 0 := by tauto
    have n02 : ¬ A 0 2 := fun h => a02 h h20
    have h01 : A 0 1 := by tauto
    refine ⟨![y, z, x], inj3 hyz hxy.symm hxz.symm, ?_⟩
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all

theorem embed3 {V : Type} (D : Digraph V)
    (hP : ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ D.Adj x y ∧ D.Adj y z)
    (hO : ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ D.Adj x y ∧ D.Adj x z)
    (hI : ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ D.Adj y x ∧ D.Adj z x)
    (T : Digraph (Fin 3)) (σ : Equiv.Perm (Fin 3)) (hanti : ∀ a b, T.Adj a b → ¬ T.Adj b a)
    (h12 : ¬ T.Adj (σ 1) (σ 2)) (h21 : ¬ T.Adj (σ 2) (σ 1)) :
    OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.ContainsSubdigraph D T := by
  obtain ⟨f, hf, hfa⟩ := core3 D hP hO hI (fun a b => T.Adj (σ a) (σ b))
    (fun a b h => hanti _ _ h) h12 h21
  refine ⟨f ∘ σ.symm, hf.comp σ.symm.injective, fun a b hab => hfa _ _ ?_⟩
  simpa using hab

theorem no_triangle (T : Digraph (Fin 3))
    (hT : OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.IsOrientedTree T) :
    ¬ ((SimpleGraph.fromRel T.Adj).Adj 0 1 ∧ (SimpleGraph.fromRel T.Adj).Adj 1 2 ∧
      (SimpleGraph.fromRel T.Adj).Adj 2 0) := by
  rintro ⟨h01, h12, h20⟩
  apply hT.2.isAcyclic (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12
    (SimpleGraph.Walk.cons h20 SimpleGraph.Walk.nil)))
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  constructor
  · rw [SimpleGraph.Walk.isPath_def]
    simp
  · simp

end OMA.H1Proof_oriented_trees

open OMA.H1Proof_oriented_trees in
theorem OMA.solution : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2.H1 := by
  intro k hk2 hk3 V _ D hD T hT
  interval_cases k
  · -- k = 2
    have hedge : ∃ u v, u ≠ v ∧ D.Adj u v := by
      by_contra hno
      push_neg at hno
      have hcol : (SimpleGraph.fromRel D.Adj).Colorable 1 :=
        ⟨SimpleGraph.Coloring.mk (fun _ => 0) (fun {u v} h => by
          rw [SimpleGraph.fromRel_adj] at h
          obtain ⟨hne, h | h⟩ := h
          · exact absurd h (hno u v hne)
          · exact absurd h (hno v u (Ne.symm hne)))⟩
      have := le_trans hD hcol.chromaticNumber_le
      have h21 : (2 * 2 - 2 : ℕ) ≤ 1 := by exact_mod_cast this
      omega
    obtain ⟨u, v, huv, h⟩ := hedge
    have h00 : ¬ T.Adj 0 0 := fun h => hT.1 0 0 h h
    have h11 : ¬ T.Adj 1 1 := fun h => hT.1 1 1 h h
    have a01 := hT.1 0 1
    by_cases h01 : T.Adj 0 1
    · have n10 : ¬ T.Adj 1 0 := a01 h01
      refine ⟨![u, v], ?_, ?_⟩
      · intro a b hab
        have := huv.symm
        fin_cases a <;> fin_cases b <;> simp_all
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all
    · refine ⟨![v, u], ?_, ?_⟩
      · intro a b hab
        have := huv.symm
        fin_cases a <;> fin_cases b <;> simp_all
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all
  · -- k = 3
    have h4 : ((4 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber := hD
    have hO := outstar D.Adj h4
    have hP := path2 D.Adj h4
    have hflip : SimpleGraph.fromRel (flip D.Adj) = SimpleGraph.fromRel D.Adj := by
      ext a b
      simp only [SimpleGraph.fromRel_adj, flip]
      tauto
    have hI := outstar (flip D.Adj) (by rw [hflip]; exact h4)
    simp only [flip] at hI
    have tri := no_triangle T hT
    simp only [SimpleGraph.fromRel_adj] at tri
    by_cases e12 : T.Adj 1 2 ∨ T.Adj 2 1
    · by_cases e02 : T.Adj 0 2 ∨ T.Adj 2 0
      · have n01 : ¬ T.Adj 0 1 ∧ ¬ T.Adj 1 0 := by
          by_contra hc
          apply tri
          refine ⟨⟨by decide, ?_⟩, ⟨by decide, e12⟩, ⟨by decide, ?_⟩⟩ <;> tauto
        apply embed3 D hP hO hI T (Equiv.swap 0 2) hT.1
        · rw [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide,
            show (Equiv.swap (0 : Fin 3) 2) 2 = 0 by decide]
          exact n01.2
        · rw [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide,
            show (Equiv.swap (0 : Fin 3) 2) 2 = 0 by decide]
          exact n01.1
      · apply embed3 D hP hO hI T (Equiv.swap 0 1) hT.1
        · rw [show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide,
            show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide]
          exact fun h => e02 (Or.inl h)
        · rw [show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide,
            show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide]
          exact fun h => e02 (Or.inr h)
    · exact embed3 D hP hO hI T (Equiv.refl _) hT.1
        (fun h => e12 (Or.inl h)) (fun h => e12 (Or.inr h))
