import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3_H2_R1

-- Proof of BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2.R3.H2.R1.H1
-- Credit: @Oceanswave

/-!
Proves `BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2.R3.H2.R1.H1`: decomposes into
connected components (handling Petersen-colorable components via a 6-matching certificate), proves
non-3-edge-colorability and even order, transports to `Fin n`, and discharges `n ≤ 5`.
-/

open SimpleGraph BergeFulkersonConjecture
open OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3 (lift_cover)

private def pMask (v : PetersenVertex) : ℕ :=
  v.val.sum fun i => 2 ^ i.val

private def pEdges : Fin 6 → List (ℕ × ℕ)
  | 0 => [(3, 12), (5, 18), (9, 20), (10, 17), (6, 24)]
  | 1 => [(3, 12), (5, 24), (9, 18), (6, 17), (10, 20)]
  | 2 => [(3, 20), (5, 10), (9, 18), (12, 17), (6, 24)]
  | 3 => [(3, 20), (5, 24), (6, 9), (10, 17), (12, 18)]
  | 4 => [(3, 24), (5, 10), (9, 20), (6, 17), (12, 18)]
  | _ => [(3, 24), (5, 18), (6, 9), (12, 17), (10, 20)]

private def pInTable (i : Fin 6) (v w : PetersenVertex) : Bool :=
  (pEdges i).contains (min (pMask v) (pMask w), max (pMask v) (pMask w))

private def pMatching (i : Fin 6) : petersenGraph.Subgraph where
  verts := Set.univ
  Adj v w := pInTable i v w = true
  adj_sub := by
    have h : ∀ j v w, pInTable j v w = true → petersenGraph.Adj v w := by decide
    intro v w
    exact h i v w
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => by simpa only [pInTable, min_comm, max_comm] using h⟩

private lemma petersen_six_cover :
    ∃ M : Fin 6 → petersenGraph.Subgraph, IsPerfectMatchingCover petersenGraph 6 2 M := by
  refine ⟨pMatching, ?_, ?_⟩
  · intro i
    rw [Subgraph.isPerfectMatching_iff]
    have h : ∀ j v, ∃ w, pInTable j v w = true ∧
        ∀ u, pInTable j v u = true → u = w := by decide
    exact h i
  · intro e
    induction e using Sym2.inductionOn with
    | _ v w =>
      have h : ∀ a b, petersenGraph.Adj a b →
          (Finset.univ.filter (fun i => pInTable i a b = true)).card = 2 := by decide
      intro hvw
      convert h v w hvw using 1
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Subgraph.mem_edgeSet

private def k4PairColor (a b : Fin 4) : Fin 3 :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1
  else 2

private lemma k4PairColor_symm : ∀ a b : Fin 4, k4PairColor a b = k4PairColor b a := by decide

private lemma k4PairColor_ne :
    ∀ v a b : Fin 4, a ≠ v → b ≠ v → a ≠ b → k4PairColor v a ≠ k4PairColor v b := by decide

private def k4EdgeColor : Sym2 (Fin 4) → Fin 3 :=
  Sym2.lift ⟨k4PairColor, k4PairColor_symm⟩

private lemma k4_three_edge_colorable (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] :
    ∃ c : Sym2 (Fin 4) → Fin 3,
      ∀ v : Fin 4, Set.InjOn c (G.incidenceFinset v : Set (Sym2 (Fin 4))) := by
  refine ⟨k4EdgeColor, fun v e₁ he₁ e₂ he₂ heq => ?_⟩
  have h1 := (G.mem_incidenceFinset v e₁).mp (Finset.mem_coe.mp he₁)
  have h2 := (G.mem_incidenceFinset v e₂).mp (Finset.mem_coe.mp he₂)
  obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.mp h1.2
  obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp h2.2
  subst ha
  subst hb
  have hva : a ≠ v := (G.mk'_mem_incidenceSet_left_iff.mp h1).ne.symm
  have hvb : b ≠ v := (G.mk'_mem_incidenceSet_left_iff.mp h2).ne.symm
  by_cases hab : a = b
  · rw [hab]
  · exact absurd heq (k4PairColor_ne v a b hva hvb hab)

private lemma not_three_colorable_of_no_petersen {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hcub : IsCubic G)
    (hnop : ¬ ∃ φ : Sym2 (Fin n) → Sym2 PetersenVertex, ∀ v : Fin n, ∃ a : PetersenVertex,
      (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 (Fin n)))) :
    ¬ ∃ c : Sym2 (Fin n) → Fin 3,
      ∀ v : Fin n, Set.InjOn c (G.incidenceFinset v : Set (Sym2 (Fin n))) := by
  rintro ⟨c, hc⟩
  apply hnop
  let S : Finset (Sym2 PetersenVertex) := petersenGraph.incidenceFinset petersenVertex01
  have hScard : S.card = 3 := by
    dsimp only [S]
    rw [SimpleGraph.card_incidenceFinset_eq_degree, petersenGraph_degree]
  let eS : Fin 3 ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
  let φ : Sym2 (Fin n) → Sym2 PetersenVertex := fun e => (eS (c e)).val
  refine ⟨φ, fun v => ⟨petersenVertex01, ?_, ?_⟩⟩
  · have hinj : Set.InjOn φ (G.incidenceFinset v : Set (Sym2 (Fin n))) := by
      intro e₁ he₁ e₂ he₂ heq
      exact hc v he₁ he₂ (eS.injective (Subtype.ext heq))
    have hsub : (G.incidenceFinset v).image φ ⊆ S := by
      intro y hy
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hy
      exact (eS (c e)).2
    have hcard_im : ((G.incidenceFinset v).image φ).card = 3 := by
      rw [Finset.card_image_of_injOn hinj, SimpleGraph.card_incidenceFinset_eq_degree, hcub v]
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_im, hScard])
  · intro e₁ he₁ e₂ he₂ heq
    exact hc v he₁ he₂ (eS.injective (Subtype.ext heq))

private def liftWalkDel {V : Type} {G : SimpleGraph V} (C : G.ConnectedComponent)
    (a b : C) {x y : V} (hx : x ∈ C.supp) (hy : y ∈ C.supp)
    (p : (G.deleteEdges {s(a.val, b.val)}).Walk x y) :
    (C.toSimpleGraph.deleteEdges {s(a, b)}).Walk ⟨x, hx⟩ ⟨y, hy⟩ :=
  match y, hy, p with
  | _, _, .nil => .nil
  | _, hy, @SimpleGraph.Walk.cons _ _ _ z _ hadj p' =>
    have hz : z ∈ C.supp := C.mem_supp_of_adj_mem_supp hx hadj.1
    have hadj' : (C.toSimpleGraph.deleteEdges {s(a, b)}).Adj ⟨x, hx⟩ ⟨z, hz⟩ :=
      ⟨hadj.1, fun hmem => hadj.2
        ⟨Set.mem_singleton_iff.mpr (congrArg (Sym2.map Subtype.val) (Set.mem_singleton_iff.mp hmem.1)),
         hadj.1.ne⟩⟩
    SimpleGraph.Walk.cons hadj' (liftWalkDel C a b hz hy p')

private lemma component_cubic {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcub : IsCubic G) (C : G.ConnectedComponent)
    [Fintype C] [DecidableRel C.toSimpleGraph.Adj] : IsCubic C.toSimpleGraph := by
  intro u
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hcard : (C.toSimpleGraph.neighborFinset u).card = (G.neighborFinset u.val).card := by
    refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
    · intro w hw
      exact (G.mem_neighborFinset u.val w.val).mpr ((C.toSimpleGraph.mem_neighborFinset u w).mp hw)
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro w hw
      have hadj : G.Adj u.val w := (G.mem_neighborFinset u.val w).mp hw
      have hwC : w ∈ C.supp := C.mem_supp_of_adj_mem_supp u.2 hadj
      exact ⟨⟨w, hwC⟩, (C.toSimpleGraph.mem_neighborFinset u ⟨w, hwC⟩).mpr hadj, rfl⟩
  rw [hcard, SimpleGraph.card_neighborFinset_eq_degree, hcub u.val]

private lemma component_bridgeless {V : Type} (G : SimpleGraph V)
    (hbr : G.IsBridgeless) (C : G.ConnectedComponent) : C.toSimpleGraph.IsBridgeless := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : G.Adj u.val v.val := he
    have hnotb : ¬ G.IsBridge s(u.val, v.val) := hbr s(u.val, v.val) huv
    rw [SimpleGraph.isBridge_iff, not_not] at hnotb
    obtain ⟨p⟩ := hnotb
    rw [SimpleGraph.isBridge_iff, not_not]
    exact ⟨liftWalkDel C u v u.2 v.2 p⟩

private lemma transport_cover {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} (f : G ≃g H)
    {M : Fin 6 → H.Subgraph} (hM : IsPerfectMatchingCover H 6 2 M) :
    ∃ N : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 N := by
  classical
  let N : Fin 6 → G.Subgraph := fun i =>
    { verts := Set.univ
      Adj u v := (M i).Adj (f u) (f v)
      adj_sub := fun h => f.map_adj_iff.mp ((M i).adj_sub h)
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun _ _ h => (M i).adj_symm h⟩ }
  refine ⟨N, ?_, ?_⟩
  · intro i
    rw [Subgraph.isPerfectMatching_iff]
    intro u
    obtain ⟨w, hw, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp (hM.1 i)) (f u)
    refine ⟨f.symm w, ?_, fun z hz => ?_⟩
    · change (M i).Adj (f u) (f (f.symm w))
      simpa only [RelIso.apply_symm_apply] using hw
    · have hfz : f z = w := huniq (f z) hz
      exact f.injective (hfz.trans (f.apply_symm_apply w).symm)
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hfv : s(f u, f v) ∈ H.edgeSet := f.map_adj_iff.mpr he
      convert hM.2 s(f u, f v) hfv using 1
      congr 1

private lemma fin_component_cover
    (hmain : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3_H2_R1.H2)
    (m : ℕ) (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    (hconn : G'.Connected) (hcub : IsCubic G') (hbr : G'.IsBridgeless)
    (hnop : ¬ ∃ φ : Sym2 (Fin m) → Sym2 PetersenVertex, ∀ v : Fin m, ∃ a : PetersenVertex,
      (G'.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
      Set.InjOn φ (G'.incidenceFinset v : Set (Sym2 (Fin m)))) :
    ∃ M : Fin 6 → G'.Subgraph, IsPerfectMatchingCover G' 6 2 M := by
  have hn3c := not_three_colorable_of_no_petersen G' hcub hnop
  have hmeven : Even m := by
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (G := G')
    have h3m : ∑ v : Fin m, G'.degree v = 3 * m := by
      calc ∑ v : Fin m, G'.degree v = ∑ _v : Fin m, (3 : ℕ) :=
            Finset.sum_congr rfl (fun v _ => hcub v)
        _ = 3 * m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [h3m] at hsum
    exact ⟨G'.edgeFinset.card - m, by omega⟩
  have hm6 : 6 ≤ m := by
    by_contra hlt
    obtain ⟨k, hk⟩ := hmeven
    have hcases : m = 0 ∨ m = 2 ∨ m = 4 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact Fin.elim0 hconn.nonempty.some
    · have hlt2 := G'.degree_lt_card_verts (0 : Fin 2)
      rw [hcub 0, Fintype.card_fin] at hlt2
      omega
    · exact hn3c (k4_three_edge_colorable G')
  exact hmain m hm6 hmeven G' hconn hcub hbr hn3c hnop

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3_H2_R1.H1 := by
  classical
  intro hmain V _ _ G _ hcub hbr _
  have hcomp_cover : ∀ C : G.ConnectedComponent,
      ∃ MC : Fin 6 → C.toSimpleGraph.Subgraph, IsPerfectMatchingCover C.toSimpleGraph 6 2 MC := by
    intro C
    let GC : SimpleGraph C := C.toSimpleGraph
    have hCconn : GC.Connected := C.connected_toSimpleGraph
    have hCcub : IsCubic GC := component_cubic G hcub C
    have hCbr : GC.IsBridgeless := component_bridgeless G hbr C
    by_cases hpet : ∃ φ : Sym2 C → Sym2 PetersenVertex, ∀ u : C, ∃ a : PetersenVertex,
        (GC.incidenceFinset u).image φ = petersenGraph.incidenceFinset a ∧
        Set.InjOn φ (GC.incidenceFinset u : Set (Sym2 C))
    · obtain ⟨φ, hφ⟩ := hpet
      obtain ⟨MP, hMP⟩ := petersen_six_cover
      exact lift_cover GC φ hφ hMP
    · let m : ℕ := Fintype.card C
      let eC : C ≃ Fin m := Fintype.equivFin C
      let G' : SimpleGraph (Fin m) := GC.comap eC.symm
      let fC : GC ≃g G' := ⟨eC, fun {a b} => by simp [G', SimpleGraph.comap_adj]⟩
      have hG'conn : G'.Connected :=
        { preconnected := fun u v => by
            obtain ⟨p⟩ := hCconn.preconnected (eC.symm u) (eC.symm v)
            exact ⟨(p.map fC.toHom).copy (eC.apply_symm_apply u) (eC.apply_symm_apply v)⟩
          nonempty := ⟨eC hCconn.nonempty.some⟩ }
      have hG'cub : IsCubic G' := by
        intro v
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hcard : (G'.neighborFinset v).card = (GC.neighborFinset (eC.symm v)).card := by
          refine Finset.card_bij (fun w _ => eC.symm w) ?_ ?_ ?_
          · intro w hw
            exact (GC.mem_neighborFinset _ _).mpr ((G'.mem_neighborFinset _ _).mp hw)
          · intro a _ b _ h; exact eC.symm.injective h
          · intro w hw
            refine ⟨eC w, ?_, eC.symm_apply_apply w⟩
            exact (G'.mem_neighborFinset _ _).mpr (by
              change GC.Adj (eC.symm v) (eC.symm (eC w))
              rw [eC.symm_apply_apply]
              exact (GC.mem_neighborFinset _ _).mp hw)
        rw [hcard, SimpleGraph.card_neighborFinset_eq_degree, hCcub (eC.symm v)]
      have hG'br : G'.IsBridgeless := by
        intro e he
        induction e using Sym2.inductionOn with
        | _ u v =>
          have huv : GC.Adj (eC.symm u) (eC.symm v) := he
          have hnotb := hCbr s(eC.symm u, eC.symm v) huv
          rw [SimpleGraph.isBridge_iff, not_not] at hnotb ⊢
          obtain ⟨p⟩ := hnotb
          let hom : GC.deleteEdges {s(eC.symm u, eC.symm v)} →g G'.deleteEdges {s(u, v)} :=
            { toFun := eC
              map_rel' := fun {a b} hab => by
                refine ⟨by simpa [G', SimpleGraph.comap_adj] using hab.1, fun hmem => hab.2 ?_⟩
                have hmap := congrArg (Sym2.map eC.symm) (Set.mem_singleton_iff.mp hmem.1)
                exact ⟨Set.mem_singleton_iff.mpr (by simpa [Sym2.map_mk] using hmap), hab.1.ne⟩ }
          exact ⟨(p.map hom).copy (eC.apply_symm_apply u) (eC.apply_symm_apply v)⟩
      have hG'nop : ¬ ∃ φ : Sym2 (Fin m) → Sym2 PetersenVertex, ∀ v : Fin m, ∃ a : PetersenVertex,
          (G'.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
          Set.InjOn φ (G'.incidenceFinset v : Set (Sym2 (Fin m))) := by
        rintro ⟨φ, hφ⟩
        apply hpet
        refine ⟨fun e => φ (Sym2.map eC e), fun u => ?_⟩
        obtain ⟨a, hstar, hinj⟩ := hφ (eC u)
        have him : (GC.incidenceFinset u).image (Sym2.map eC) = G'.incidenceFinset (eC u) := by
          ext e
          induction e using Sym2.inductionOn with
          | _ x y =>
            simp only [Finset.mem_image, GC.mem_incidenceFinset, G'.mem_incidenceFinset]
            constructor
            · rintro ⟨e₀, he₀, heq⟩
              obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp he₀.2
              have huz : GC.Adj u z := GC.mk'_mem_incidenceSet_left_iff.mp he₀
              rw [Sym2.map_mk] at heq
              rw [← heq]
              refine ⟨?_, Sym2.mem_mk_left _ _⟩
              change G'.Adj (eC u) (eC z)
              exact fC.map_adj_iff.mpr huz
            · intro hxy
              obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hxy.2
              have huw : G'.Adj (eC u) w := by
                rw [hw] at hxy
                exact G'.mk'_mem_incidenceSet_left_iff.mp hxy
              refine ⟨s(u, eC.symm w), ?_, ?_⟩
              · refine ⟨?_, Sym2.mem_mk_left _ _⟩
                change GC.Adj u (eC.symm w)
                have h1 : G'.Adj (eC u) (eC (eC.symm w)) := by simpa only [Equiv.apply_symm_apply] using huw
                exact fC.map_adj_iff.mp h1
              · rw [Sym2.map_mk, eC.apply_symm_apply, ← hw]
        refine ⟨a, ?_, ?_⟩
        · change (GC.incidenceFinset u).image (φ ∘ Sym2.map eC) = petersenGraph.incidenceFinset a
          rw [← Finset.image_image, him, hstar]
        · intro e₁ he₁ e₂ he₂ heq
          have he₁' : Sym2.map eC e₁ ∈ (G'.incidenceFinset (eC u) : Set (Sym2 (Fin m))) := by
            rw [← him, Finset.coe_image]
            exact Set.mem_image_of_mem _ he₁
          have he₂' : Sym2.map eC e₂ ∈ (G'.incidenceFinset (eC u) : Set (Sym2 (Fin m))) := by
            rw [← him, Finset.coe_image]
            exact Set.mem_image_of_mem _ he₂
          have hmap_eq := hinj he₁' he₂' heq
          have hinv := congrArg (Sym2.map eC.symm) hmap_eq
          simpa [Sym2.map_map] using hinv
      obtain ⟨M', hM'⟩ := fin_component_cover hmain m G' hG'conn hG'cub hG'br hG'nop
      exact transport_cover fC hM'
  let MC : ∀ C : G.ConnectedComponent, Fin 6 → C.toSimpleGraph.Subgraph :=
    fun C => Classical.choose (hcomp_cover C)
  have hMC : ∀ C : G.ConnectedComponent, IsPerfectMatchingCover C.toSimpleGraph 6 2 (MC C) :=
    fun C => Classical.choose_spec (hcomp_cover C)
  let M : Fin 6 → G.Subgraph := fun i =>
    { verts := Set.univ
      Adj u v := ∃ h : G.connectedComponentMk u = G.connectedComponentMk v,
        (MC (G.connectedComponentMk u) i).Adj ⟨u, rfl⟩ ⟨v, h.symm⟩
      adj_sub := fun ⟨h, hadj⟩ => (MC (G.connectedComponentMk _) i).adj_sub hadj
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun u v ⟨h, hadj⟩ => by
        refine ⟨h.symm, ?_⟩
        have hsym : ∀ {C₁ C₂ : G.ConnectedComponent} (heq : C₁ = C₂)
            (hu : G.connectedComponentMk u = C₁) (hv : G.connectedComponentMk v = C₂),
            (MC C₁ i).Adj ⟨u, hu⟩ ⟨v, heq ▸ hv⟩ → (MC C₂ i).Adj ⟨v, hv⟩ ⟨u, heq.symm ▸ hu⟩ := by
          rintro C₁ _ rfl hu hv ha
          exact (MC C₁ i).adj_symm ha
        exact hsym h rfl rfl hadj⟩ }
  refine ⟨M, ?_, ?_⟩
  · intro i
    rw [Subgraph.isPerfectMatching_iff]
    intro u
    obtain ⟨w, hw, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp ((hMC (G.connectedComponentMk u)).1 i)) ⟨u, rfl⟩
    refine ⟨w.val, ⟨w.2.symm, hw⟩, fun v ⟨hv, hadj⟩ => ?_⟩
    have hsub : (⟨v, hv.symm⟩ : G.connectedComponentMk u) = w := huniq ⟨v, hv.symm⟩ hadj
    exact congrArg Subtype.val hsub
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : G.Adj u v := he
      have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.sound huv.reachable
      let C : G.ConnectedComponent := G.connectedComponentMk u
      have heC : s((⟨u, rfl⟩ : C), (⟨v, hcomp.symm⟩ : C)) ∈ C.toSimpleGraph.edgeSet := huv
      convert (hMC C).2 _ heC using 1
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subgraph.mem_edgeSet]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hcomp, h⟩⟩
