import FormalConjectures.ErdosProblems.«1111»

/-! Shorter proof of El-Zahar–Erdős (`Erdos1111.erdos_1111.variants.el_zahar_erdos`). -/

open SimpleGraph

private lemma seg {V : Type*} {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    ∀ i j, i ≤ j → j ≤ p.length → ∃ q : G.Walk (p.getVert i) (p.getVert j), q.length = j - i
  | i, 0, hij, _ => (show i = 0 by omega) ▸ ⟨.nil, by simp⟩
  | i, j + 1, hij, hj =>
    if h : i < j + 1 then
      let ⟨q, hq⟩ := seg p i j (by omega) (by omega)
      ⟨q.concat (p.adj_getVert_succ (by omega)), by rw [Walk.length_concat, hq]; omega⟩
    else (show i = j + 1 by omega) ▸ ⟨.nil, by simp⟩

private lemma segInd {V : Type*} {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (S : Set V)
    (hS : ∀ n, p.getVert n ∈ S) :
    ∀ j ≤ p.length, ∃ q : (G.induce S).Walk ⟨p.getVert 0, hS 0⟩ ⟨p.getVert j, hS j⟩, q.length = j
  | 0, _ => ⟨.nil, rfl⟩
  | j + 1, hj =>
    let ⟨q, hq⟩ := segInd p S hS j (by omega)
    ⟨q.concat (by simpa using p.adj_getVert_succ (by omega)), by rw [Walk.length_concat, hq]⟩

private lemma three_three (V : Type*) [Finite V] (G : SimpleGraph V)
    (hG : 8 ≤ G.chromaticNumber) (hT : G.CliqueFree 3) :
    ∃ A B : Set V, Erdos1111.Anticomplete G A B ∧
      3 ≤ (G.induce A).chromaticNumber ∧ 3 ≤ (G.induce B).chromaticNumber := by
  classical
  have h2 : ¬ G.Colorable 2 := fun h => absurd (hG.trans h.chromaticNumber_le) (by decide)
  rw [two_colorable_iff_forall_loop_even] at h2; push Not at h2
  obtain ⟨u0, w0, hw0⟩ := h2
  have hex : ∃ k u, ∃ w : G.Walk u u, w.length = k ∧ Odd k := ⟨_, u0, w0, rfl, Nat.not_even_iff_odd.1 hw0⟩
  obtain ⟨x, p, hpk, hodd⟩ := Nat.find_spec hex
  have hmin : ∀ u (w : G.Walk u u), Odd w.length → Nat.find hex ≤ w.length :=
    fun u w hw => Nat.find_min' hex ⟨u, w, rfl, hw⟩
  generalize Nat.find hex = k at hpk hodd hmin
  have hk0 : 0 < k := hodd.pos
  have hck (n) (hn : k ≤ n) : p.getVert n = p.getVert 0 := by
    rw [Walk.getVert_of_length_le p (by omega), Walk.getVert_zero]
  let N : Set V := {v | ∃ i < k, G.Adj v (p.getVert i)}
  let A : Set V := {v | ∃ n, v = p.getVert n}
  have hmemN (n) : p.getVert n ∈ N := by
    have step (m) (hm : m < k) : p.getVert m ∈ N :=
      if h : m + 1 < k then ⟨m + 1, h, p.adj_getVert_succ (by omega)⟩
      else ⟨0, hk0, hck (m + 1) (by omega) ▸ p.adj_getVert_succ (by omega)⟩
    exact if h : n < k then step n h else hck n (by omega) ▸ step 0 hk0
  refine ⟨A, Nᶜ, ⟨Set.disjoint_left.2 fun _ ⟨n, e⟩ hv' => hv' (e ▸ hmemN n),
    fun _ ⟨n, e⟩ _ hb hab => hb (if h : n < k then ⟨n, h, e ▸ hab.symm⟩
      else ⟨0, hk0, hck n (by omega) ▸ e ▸ hab.symm⟩)⟩, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := segInd p A (fun n => ⟨n, rfl⟩) k (by omega)
    exact (q.copy rfl (Subtype.ext (hck k le_rfl))).three_le_chromaticNumber_of_odd_loop
      (by rw [Walk.length_copy, hq]; exact hodd)
  · by_contra hcon
    obtain ⟨C2⟩ : (G.induce Nᶜ).Colorable 2 :=
      chromaticNumber_le_iff_colorable.1 (Order.le_of_lt_add_one (not_le.1 hcon))
    let g (i : ℕ) := if i + 3 < k then i % 2 else i + 5 - k
    have hglt (i) (hi : i < k) : g i < 5 := by dsimp [g]; split_ifs <;> omega
    have hkey (i j) (u w : V) (hij : i < j) (hj : j < k) (hu : G.Adj u (p.getVert i))
        (hw : G.Adj w (p.getVert j)) (huw : G.Adj u w) (heq : g i = g j) : False := by
      have hge : j + 3 < k ∧ (j - i) % 2 = 0 := by dsimp [g] at heq; split_ifs at heq <;> omega
      obtain ⟨q, hq⟩ := seg p i j hij.le (by omega)
      have := hmin _ (Walk.cons hu.symm (Walk.cons huw (Walk.cons hw q.reverse)))
        (by simp [hq, Nat.odd_iff]; omega)
      simp [hq] at this; omega
    have hG7 : G.Colorable 7 := (colorable_iff_exists_bdd_nat_coloring 7).2
      ⟨Coloring.mk (fun v => if h : v ∈ N then g (Classical.choose h) else 5 + (C2 ⟨v, h⟩ : ℕ))
        fun {v w} hvw => by
          by_cases hv : v ∈ N <;> by_cases hw : w ∈ N
          · simp only [dif_pos hv, dif_pos hw]
            obtain ⟨hi, hvi⟩ := Classical.choose_spec hv; obtain ⟨hj, hwj⟩ := Classical.choose_spec hw
            rcases Nat.lt_trichotomy (Classical.choose hv) (Classical.choose hw) with h | h | h
            · exact hkey _ _ v w h hj hvi hwj hvw
            · exact fun _ => hT {v, w, p.getVert (Classical.choose hv)} (is3Clique_triple_iff.2 ⟨hvw, hvi, h ▸ hwj⟩)
            · exact fun e => hkey _ _ w v h hi hwj hvi hvw.symm e.symm
          · simp only [dif_pos hv, dif_neg hw]; have := hglt _ (Classical.choose_spec hv).1; omega
          · simp only [dif_neg hv, dif_pos hw]; have := hglt _ (Classical.choose_spec hw).1; omega
          · simp only [dif_neg hv, dif_neg hw]
            exact fun h => C2.valid (show (G.induce Nᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw) (Fin.ext (by omega)),
        fun v => by
          show (if h : v ∈ N then g (Classical.choose h) else 5 + (C2 ⟨v, h⟩ : ℕ)) < 7
          split_ifs with h
          · have := hglt _ (Classical.choose_spec h).1; omega
          · omega⟩
    exact absurd (hG.trans hG7.chromaticNumber_le) (by decide)

theorem OMA.solution : type_of% @Erdos1111.erdos_1111.variants.el_zahar_erdos := by
  classical
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨8, by decide, fun V _ G hG hT => three_three V G (by exact_mod_cast hG) (hT.mono (by decide))⟩
  | succ t ht ih =>
    obtain ⟨d', hd', ih⟩ := ih
    refine ⟨3 * d' + 8, by omega, fun V _ G hG hT => ?_⟩
    by_cases h3 : G.CliqueFree 3
    · exact three_three V G (le_trans (by exact_mod_cast (show 8 ≤ 3 * d' + 8 by omega)) hG) h3
    by_cases hbig : ∃ x, (d' : ℕ∞) ≤ (G.induce (G.neighborSet x)).chromaticNumber
    · obtain ⟨x, hx⟩ := hbig
      have hnf : (G.induce (G.neighborSet x)).CliqueFree t := fun s hs => by
        obtain ⟨hc, hcard⟩ := (isNClique_iff _).1 hs
        refine hT _ (((isNClique_iff (s := s.map (Function.Embedding.subtype _)) G).2 ⟨fun u hu w hw huw => by
          simp only [Finset.coe_map, Function.Embedding.subtype_apply, Set.mem_image, Finset.mem_coe] at hu hw
          obtain ⟨u', hu', rfl⟩ := hu; obtain ⟨w', hw', rfl⟩ := hw
          exact hc hu' hw' fun e => huw (congrArg Subtype.val e), by simpa using hcard⟩).insert (a := x) fun b hb => ?_)
        obtain ⟨b', _, rfl⟩ := Finset.mem_map.1 hb; exact b'.2
      obtain ⟨A', B', ⟨hdis, hanti⟩, hA', hB'⟩ := ih _ _ hx hnf
      have tr (S : Set (G.neighborSet x)) : ((G.induce (G.neighborSet x)).induce S).chromaticNumber ≤
          (G.induce (Subtype.val '' S)).chromaticNumber :=
        chromaticNumber_mono_of_hom ⟨fun v => ⟨v.1.1, v.1, v.2, rfl⟩, fun h => h⟩
      refine ⟨Subtype.val '' A', Subtype.val '' B',
        ⟨(Set.disjoint_image_iff Subtype.val_injective).2 hdis, ?_⟩,
        hA'.trans (tr A'), hB'.trans (tr B')⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hanti a ha b hb hab
    · push Not at hbig
      have hcol (x : V) : (G.induce (G.neighborSet x)).Colorable d' :=
        chromaticNumber_le_iff_colorable.1 (le_of_lt (hbig x))
      unfold CliqueFree at h3; push Not at h3
      obtain ⟨s, hs⟩ := h3
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.1 hs
      let N := G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c
      refine ⟨{a, b, c}, Nᶜ, ⟨Set.disjoint_left.2 fun v hv hv' => hv' (by
          rcases hv with rfl | rfl | rfl
          · exact Or.inl (Or.inr hab.symm)
          · exact Or.inl (Or.inl hab)
          · exact Or.inl (Or.inl hac)),
        fun v hv w hw hvw => hw (by
          rcases hv with rfl | rfl | rfl
          · exact Or.inl (Or.inl hvw)
          · exact Or.inl (Or.inr hvw)
          · exact Or.inr hvw)⟩, ?_, ?_⟩
      · by_contra hcon
        obtain ⟨C⟩ : (G.induce ({a, b, c} : Set V)).Colorable 2 :=
          chromaticNumber_le_iff_colorable.1 (Order.le_of_lt_add_one (not_le.1 hcon))
        have h1 := C.valid (show (G.induce ({a, b, c} : Set V)).Adj ⟨a, by simp⟩ ⟨b, by simp⟩ from hab)
        have h2 := C.valid (show (G.induce ({a, b, c} : Set V)).Adj ⟨a, by simp⟩ ⟨c, by simp⟩ from hac)
        have h3 := C.valid (show (G.induce ({a, b, c} : Set V)).Adj ⟨b, by simp⟩ ⟨c, by simp⟩ from hbc)
        omega
      · by_contra hcon
        obtain ⟨CB⟩ : (G.induce Nᶜ).Colorable 2 :=
          chromaticNumber_le_iff_colorable.1 (Order.le_of_lt_add_one (not_le.1 hcon))
        obtain ⟨Ca⟩ := hcol a; obtain ⟨Cb⟩ := hcol b; obtain ⟨Cc⟩ := hcol c
        let col : V → (Fin 3 × Fin d') ⊕ Fin 2 := fun v =>
          if h1 : v ∈ G.neighborSet a then Sum.inl (0, Ca ⟨v, h1⟩)
          else if h2 : v ∈ G.neighborSet b then Sum.inl (1, Cb ⟨v, h2⟩)
          else if h3 : v ∈ G.neighborSet c then Sum.inl (2, Cc ⟨v, h3⟩)
          else Sum.inr (CB ⟨v, fun h => h.elim (fun h => h.elim h1 h2) h3⟩)
        have hGc : G.Colorable (Fintype.card ((Fin 3 × Fin d') ⊕ Fin 2)) :=
          (Coloring.mk col fun {v w} hvw => by
            simp only [col]
            split_ifs <;> simp only [ne_eq, Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq,
              reduceCtorEq, not_false_eq_true, Fin.reduceEq, false_and, true_and, Fin.isValue] <;>
            first | exact Ca.valid hvw | exact Cb.valid hvw | exact Cc.valid hvw | exact CB.valid hvw).colorable
        have h5 : 3 * d' + 8 ≤ Fintype.card ((Fin 3 × Fin d') ⊕ Fin 2) := by
          exact_mod_cast hG.trans hGc.chromaticNumber_le
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h5; omega
