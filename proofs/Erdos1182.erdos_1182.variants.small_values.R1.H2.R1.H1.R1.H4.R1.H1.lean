import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1

/-! An independent ten-set gives either two centers with four possible common leaves,
or an eleven-vertex complement of maximum degree one. -/

open SimpleGraph Finset
open scoped Classical

private abbrev Fits (C : SimpleGraph (Fin 21)) :=
  ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j →
    (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = false →
      ¬ C.Adj (f i) (f j)

private def tag : Fin 11 → Fin 3 := ![1,0,1,0,1,2,2,1,2,2,2]

private lemma pack (C : SimpleGraph (Fin 21)) (U V W : Finset (Fin 21))
    (hU : U.card = 2) (hV : V.card = 4) (hW : W.card = 5)
    (huv : Disjoint U V) (huw : Disjoint U W) (hvw : Disjoint V W)
    (hu : ∀ x ∈ U, ∀ y ∈ U, ¬ C.Adj x y)
    (hvwInd : ∀ x ∈ V ∪ W, ∀ y ∈ V ∪ W, ¬ C.Adj x y)
    (huwInd : ∀ x ∈ U, ∀ y ∈ W, ¬ C.Adj x y) : Fits C := by
  let T : Fin 3 → Finset (Fin 21) := ![U,V,W]
  have card (k : Fin 3) : Fintype.card {i : Fin 11 // tag i = k} = (T k).card := by
    fin_cases k
    · change _ = U.card
      rw [hU]
      decide
    · change _ = V.card
      rw [hV]
      decide
    · change _ = W.card
      rw [hW]
      decide
  let e (k : Fin 3) : {i : Fin 11 // tag i = k} ≃ T k :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, card])
  let f (i : Fin 11) := (e (tag i) ⟨i,rfl⟩).1
  have hf (i : Fin 11) : f i ∈ T (tag i) := (e _ _).2
  have dis (k l : Fin 3) (hk : k ≠ l) : Disjoint (T k) (T l) := by
    fin_cases k <;> fin_cases l <;> first
      | exact (hk rfl).elim
      | exact huv
      | exact huv.symm
      | exact huw
      | exact huw.symm
      | exact hvw
      | exact hvw.symm
  have inj : Function.Injective f := by
    intro i j hij
    by_cases h : tag i = tag j
    · let a : {x : Fin 11 // tag x = tag i} := ⟨i,rfl⟩
      let b : {x : Fin 11 // tag x = tag i} := ⟨j,h.symm⟩
      have hb : (e (tag i) b).1 = f j := by
        dsimp only [b,f]
        generalize tag i = k at h ⊢
        subst k
        rfl
      exact congrArg Subtype.val ((e _).injective
        (show e (tag i) a = e (tag i) b from Subtype.ext (hij.trans hb.symm)))
    · exact (Finset.disjoint_left.mp (dis _ _ h) (hf i) (hij ▸ hf j)).elim
  refine ⟨⟨f,inj⟩, ?_⟩
  have bits : ∀ i j : Fin 11, i < j →
      (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = false →
      (tag i).val + (tag j).val ≠ 1 := by decide
  have check (k l : Fin 3) (x y : Fin 21) (hx : x ∈ T k) (hy : y ∈ T l)
      (hh : k.val + l.val ≠ 1) : ¬ C.Adj x y := by
    fin_cases k <;> fin_cases l <;> first
      | exact (hh rfl).elim
      | exact hu x hx y hy
      | exact huwInd x hx y hy
      | exact fun h => huwInd y hy x hx h.symm
      | apply hvwInd x _ y _ <;> first
          | exact Finset.mem_union_left _ hx
          | exact Finset.mem_union_right _ hx
          | exact Finset.mem_union_left _ hy
          | exact Finset.mem_union_right _ hy
  exact fun i j hij hb => check _ _ _ _ (hf i) (hf j) (bits i j hij hb)

private lemma matching_order (C : SimpleGraph (Fin 21)) (n : ℕ) (S : Finset (Fin 21))
    (hc : S.card = n)
    (uniq : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, C.Adj x y → C.Adj x z → y = z) :
    ∃ f : Fin n ↪ Fin 21, (∀ i, f i ∈ S) ∧
      ∀ i j, C.Adj (f i) (f j) → i.val / 2 = j.val / 2 := by
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases edge : ∃ x ∈ S, ∃ y ∈ S, C.Adj x y
    · obtain ⟨x,hx,y,hy,he⟩ := edge
      have hxy := he.ne
      let T := (S.erase x).erase y
      have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm,hy⟩
      have c1 := Finset.card_erase_add_one hx
      have c2 := Finset.card_erase_add_one hy'
      change T.card + 1 = _ at c2
      obtain ⟨m,rfl⟩ : ∃ m, n = m + 2 := ⟨T.card,by omega⟩
      have sub : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      obtain ⟨g,hg,hpair⟩ := ih m (by omega) T (by omega)
        (fun a ha b hb c hh => uniq a (sub ha) b (sub hb) c (sub hh))
      have nx (i : Fin m) : g i ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hg i))).1
      have ny (i : Fin m) : g i ≠ y := (Finset.mem_erase.mp (hg i)).1
      have ax (i : Fin m) : ¬ C.Adj x (g i) :=
        fun h => ny i (uniq x hx _ (sub (hg i)) y hy h he)
      have ay (i : Fin m) : ¬ C.Adj y (g i) :=
        fun h => nx i (uniq y hy _ (sub (hg i)) x hx h he.symm)
      let f : Fin (m+2) → Fin 21 := Fin.cons x (Fin.cons y g)
      have hinj : Function.Injective f := by
        apply Fin.cons_injective_of_injective
        · rintro ⟨i,hi⟩
          refine Fin.cases ?_ (fun j => ?_) i hi
          · exact hxy.symm
          · exact nx j
        · exact Fin.cons_injective_of_injective (fun ⟨j,hj⟩ => ny j hj) g.injective
      refine ⟨⟨f,hinj⟩, ?_, ?_⟩
      · change ∀ i, f i ∈ S
        simpa only [f,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ] using
          (show x ∈ S ∧ y ∈ S ∧ ∀ j, g j ∈ S from ⟨hx,hy,fun j => sub (hg j)⟩)
      · change ∀ i j, C.Adj (f i) (f j) → i.val / 2 = j.val / 2
        simp only [f,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ]
        refine ⟨⟨fun _ => trivial, fun _ => trivial, fun j h => (ax j h).elim⟩,
          ⟨fun _ => trivial, fun _ => trivial, fun j h => (ay j h).elim⟩, ?_⟩
        exact fun i => ⟨fun h => (ax i h.symm).elim, fun h => (ay i h.symm).elim,
          fun j h => by have := hpair i j h; omega⟩
    · let e : Fin n ≃ S := Fintype.equivOfCardEq (by simp [hc])
      exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _),fun i => (e i).2,
        fun i j h => (edge ⟨_,(e i).2,_,(e j).2,h⟩).elim⟩

private lemma centers (C : SimpleGraph (Fin 21)) (x y : Fin 21) (A W : Finset (Fin 21))
    (hxy : x ≠ y) (hn : ¬ C.Adj x y) (hx : x ∉ A) (hy : y ∉ A)
    (hA : 9 ≤ A.card) (ind : ∀ u ∈ A, ∀ v ∈ A, ¬ C.Adj u v)
    (sub : W ⊆ A) (hw : W.card = 5)
    (ax : ∀ v ∈ W, ¬ C.Adj x v) (ay : ∀ v ∈ W, ¬ C.Adj y v) : Fits C := by
  have hdiff : 4 ≤ (A \ W).card := by rw [Finset.card_sdiff_of_subset sub,hw]; omega
  obtain ⟨V,hV,h4⟩ := Finset.exists_subset_card_eq hdiff
  have vsub : V ⊆ A := hV.trans Finset.sdiff_subset
  have vw : Disjoint V W := Finset.disjoint_left.mpr fun _ hv => (Finset.mem_sdiff.mp (hV hv)).2
  have dis (B : Finset (Fin 21)) (hb : B ⊆ A) : Disjoint {x,y} B := by
    simp only [Finset.disjoint_insert_left,Finset.disjoint_singleton_left]
    exact ⟨fun h => hx (hb h),fun h => hy (hb h)⟩
  apply pack C {x,y} V W (by simp [hxy]) h4 hw (dis _ vsub) (dis _ sub) vw
  · intro a ha b hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first
      | exact C.loopless.irrefl _
      | exact hn
      | exact fun h => hn h.symm
  · exact fun a ha b hb => ind a (Finset.union_subset vsub sub ha) b
      (Finset.union_subset vsub sub hb)
  · intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | hh
    · exact ax _ hb
    · exact Finset.mem_singleton.mp hh ▸ ay _ hb

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro C ht hd ha hA hB
  change Fits C
  let A := Finset.univ.filter fun i : Fin 21 => i.val < 10
  have hc : A.card = 10 := by decide
  have ind (a : Fin 21) (ha : a ∈ A) (b : Fin 21) (hb : b ∈ A) : ¬ C.Adj a b :=
    hA a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  by_cases big : ∀ x ∈ Aᶜ, 5 ≤ (A.filter (C.Adj x)).card
  · by_cases path : ∃ x ∈ Aᶜ, ∃ y ∈ Aᶜ, ∃ z ∈ Aᶜ, y ≠ z ∧ C.Adj x y ∧ C.Adj x z
    · obtain ⟨x,hx,y,hy,z,hz,hyz,exy,exz⟩ := path
      obtain ⟨W,hw,h5⟩ := Finset.exists_subset_card_eq (big x hx)
      have tri {b c : Fin 21} (hb : C.Adj x b) (hc : C.Adj x c) : ¬ C.Adj b c :=
        fun h => C.isIndepSet_neighborSet_of_triangleFree ht x hb hc h.ne h
      apply centers C y z A W hyz (tri exy exz) (Finset.mem_compl.mp hy)
        (Finset.mem_compl.mp hz) (by omega) ind (hw.trans (Finset.filter_subset _ _)) h5
      · exact fun v hv => tri exy (Finset.mem_filter.mp (hw hv)).2
      · exact fun v hv => tri exz (Finset.mem_filter.mp (hw hv)).2
    · have uniq (x : Fin 21) (hx : x ∈ Aᶜ) (y : Fin 21) (hy : y ∈ Aᶜ)
          (z : Fin 21) (hz : z ∈ Aᶜ) (hey : C.Adj x y) (hez : C.Adj x z) : y = z :=
        by_contra fun h => path ⟨x,hx,y,hy,z,hz,h,hey,hez⟩
      obtain ⟨f,_,hf⟩ := matching_order C 11 Aᶜ
        (by rw [Finset.card_compl,Fintype.card_fin,hc]) uniq
      have bits : ∀ i j : Fin 11, i < j → i.val / 2 = j.val / 2 →
          (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = true := by decide
      exact ⟨f,fun i j hij hb h => Bool.noConfusion (hb.symm.trans (bits i j hij (hf i j h)))⟩
  · push Not at big
    obtain ⟨x,hx,hlt⟩ := big
    have half := A.card_filter_add_card_filter_not (C.Adj x)
    obtain ⟨K,hK,h6⟩ := Finset.exists_subset_card_eq
      (show 6 ≤ (A.filter fun v => ¬ C.Adj x v).card by omega)
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < K.card by omega)
    have sub : K ⊆ A := hK.trans (Finset.filter_subset _ _)
    have hxA : x ∉ A := Finset.mem_compl.mp hx
    apply centers C x y (A.erase y) (K.erase y)
      (fun h => hxA (h ▸ sub hy)) (Finset.mem_filter.mp (hK hy)).2
      (fun h => hxA (Finset.mem_of_mem_erase h)) (Finset.notMem_erase _ _)
    · have := Finset.card_erase_add_one (sub hy)
      omega
    · exact fun u hu v hv => ind u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
    · exact Finset.erase_subset_erase _ sub
    · have := Finset.card_erase_add_one hy
      omega
    · exact fun v hv => (Finset.mem_filter.mp (hK (Finset.mem_of_mem_erase hv))).2
    · exact fun v hv => ind y (sub hy) v (sub (Finset.mem_of_mem_erase hv))
