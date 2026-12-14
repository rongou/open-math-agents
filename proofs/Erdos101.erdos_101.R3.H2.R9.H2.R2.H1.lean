import OMAReductions.R_Erdos101_erdos_101_R3_H2_R9_H2_R2

/-! Thin anchors independently on the disjoint supports of a four-point line. -/
namespace AnchorThinning
open EuclideanGeometry
open scoped Classical

noncomputable def sec (B : Finset ℝ²) :=
  (B.powersetCard 2).image (fun X : Finset ℝ² => affineSpan ℝ (X : Set ℝ²))

noncomputable def support (B : Finset ℝ²) (p : ℝ²) :=
  ((sec B).filter (fun L => p ∈ L)).biUnion (fun L => B.filter (fun a => a ∈ L))

noncomputable def pairs (A : Finset ℝ²) (p : ℝ²) :=
  (A.powersetCard 2).filter fun X : Finset ℝ² => p ∈ affineSpan ℝ (X : Set ℝ²)

lemma cap_line {T : Finset ℝ²} (cap : NonCollinearFor 5 (T : Set ℝ²))
    {a b : ℝ²} : (T.filter fun p => p ∈ line[ℝ,a,b]).card ≤ 4 := by
  by_contra! h
  obtain ⟨Z, hZ, hz⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply cap (Z : Set ℝ²) (hZ.trans (Finset.filter_subset ..)) Z.finite_toSet
    (by simpa using hz)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a,b -ᵥ a,?_⟩
  intro x hx
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hZ hx)).2
  exact ⟨t,by simpa [AffineMap.lineMap_apply] using ht.symm⟩

lemma pair_span {X : Finset ℝ²} (h : X.card = 2) :
    ∃ a b : ℝ², affineSpan ℝ (X : Set ℝ²) = line[ℝ,a,b] := by
  obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp h
  exact ⟨a,b,by simp⟩

lemma local_choice {T B : Finset ℝ²} {p : ℝ²} (hp : p ∈ T \ B)
    (hd : 2 ≤ ((sec B).filter fun L => p ∈ L).card) :
    ∃ W ⊆ support B p, ∀ A ⊆ B, A ∩ support B p = W → (pairs A p).card = 2 := by
  obtain ⟨M,hM,N,hN,hmn⟩ := Finset.one_lt_card.mp hd
  obtain ⟨hm,pm⟩ := Finset.mem_filter.mp hM
  obtain ⟨hn,pn⟩ := Finset.mem_filter.mp hN
  obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp hn
  let span := fun V : Finset ℝ² => affineSpan ℝ (V : Set ℝ²)
  have inside {V : Finset ℝ²} {a : ℝ²} (ha : a ∈ V) : a ∈ span V :=
    subset_affineSpan ℝ _ ha
  have toSup {V : Finset ℝ²} (hv : V ∈ B.powersetCard 2) (pv : p ∈ span V) :
      V ⊆ support B p := by
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨span V, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨V,hv,rfl⟩,pv⟩, Finset.mem_filter.mpr
      ⟨(Finset.mem_powersetCard.mp hv).1 ha,inside ha⟩⟩
  have unique {V : Finset ℝ²} (hv : V.card = 2) {a : ℝ²} (ab : a ∈ B)
      (av : a ∈ span V) (pv : p ∈ span V) : line[ℝ,p,a] = span V := by
    obtain ⟨u,v,e⟩ := pair_span hv
    change span V = _ at e
    rw [e] at av pv ⊢
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne pv av
      (fun he => (Finset.mem_sdiff.mp hp).2 (he ▸ ab))
  have hx := Finset.mem_powersetCard.mp hX
  have hy := Finset.mem_powersetCard.mp hY
  refine ⟨X ∪ Y, Finset.union_subset (toSup hX pm) (toSup hY pn), ?_⟩
  intro A hAB hA
  have keep : X ∪ Y ⊆ A := hA ▸ Finset.inter_subset_left
  have classify {V : Finset ℝ²} (hv : V ∈ pairs A p) : V = X ∨ V = Y := by
    obtain ⟨hvA,pv⟩ := Finset.mem_filter.mp hv
    obtain ⟨va,vc⟩ := Finset.mem_powersetCard.mp hvA
    have vb := va.trans hAB
    have vs := toSup (Finset.mem_powersetCard.mpr ⟨vb,vc⟩) pv
    have vu : V ⊆ X ∪ Y := hA ▸ Finset.subset_inter va vs
    have allOn {I J : Finset ℝ²} (hi : I.card = 2) (hj : J.card = 2)
        (pj : p ∈ span J) (diff : span I ≠ span J) (cover : V ⊆ I ∪ J)
        (eqi : span V = span I) : V = I := by
      apply Finset.eq_of_subset_of_card_le _ (by omega)
      intro a ha
      rcases Finset.mem_union.mp (cover ha) with h | h
      · exact h
      · exact False.elim (diff (eqi.symm.trans
          ((unique vc (vb ha) (inside ha) pv).symm.trans (unique hj (vb ha) (inside h) pj))))
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
    rcases Finset.mem_union.mp (vu ha) with h | h
    · exact Or.inl (allOn hx.2 hy.2 pn hmn vu
        ((unique vc (vb ha) (inside ha) pv).symm.trans (unique hx.2 (vb ha) (inside h) pm)))
    · exact Or.inr (allOn hy.2 hx.2 pm (Ne.symm hmn) (Finset.union_comm X Y ▸ vu)
        ((unique vc (vb ha) (inside ha) pv).symm.trans (unique hy.2 (vb ha) (inside h) pn)))
  have eqp : pairs A p = {X,Y} := by
    ext V
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨classify, ?_⟩
    rintro (rfl | rfl)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_union_left.trans keep,hx.2⟩,pm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_union_right.trans keep,hy.2⟩,pn⟩
  rw [eqp, Finset.card_pair (fun e => hmn (congrArg span e))]

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    {a : ℝ²} (ha : a ∈ L) (hL : ∃ X ∈ S.powersetCard 2, affineSpan ℝ (X : Set ℝ²) = L) :
    L ∈ S.image (fun b => line[ℝ,a,b]) := by
  obtain ⟨X,hX,rfl⟩ := hL
  obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hX
  obtain ⟨u,v,hne,rfl⟩ := Finset.card_eq_two.mp card
  simp only [Finset.coe_insert, Finset.coe_singleton] at ha ⊢
  by_cases e : a = u
  · subst a
    exact Finset.mem_image.mpr ⟨v, sub (by simp), rfl⟩
  · exact Finset.mem_image.mpr ⟨u,sub (by simp),
      affineSpan_pair_eq_of_mem_of_mem_of_ne ha (left_mem_affineSpan_pair ℝ u v) e⟩

lemma loads {T B : Finset ℝ²} (sub : B ⊆ T) (cap : NonCollinearFor 5 (T : Set ℝ²))
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ sec B) :
    ((T \ B).filter fun p => p ∈ L).card ≤ 2 ∧
    (∀ p ∈ T \ B, p ∈ L → (B.filter fun a => a ∈ L).card ≤ 3) := by
  obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hL
  obtain ⟨xb,xc⟩ := Finset.mem_powersetCard.mp hX
  obtain ⟨a,b,e⟩ := pair_span xc
  rw [e]
  let V := T.filter fun p => p ∈ line[ℝ,a,b]
  let U := (T \ B).filter fun p => p ∈ line[ℝ,a,b]
  let C := B.filter fun p => p ∈ line[ℝ,a,b]
  have hV : V.card ≤ 4 := cap_line cap
  have xc' : X ⊆ C := fun x hx => Finset.mem_filter.mpr
    ⟨xb hx,e ▸ subset_affineSpan ℝ (X : Set ℝ²) hx⟩
  have dis : Disjoint U C := Finset.disjoint_left.mpr fun x hu hc =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 (Finset.mem_filter.mp hc).1
  have le : U ∪ C ⊆ V := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1,
        (Finset.mem_filter.mp h).2⟩
    · exact Finset.mem_filter.mpr ⟨sub (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
  have bound := Finset.card_le_card le
  rw [Finset.card_union_of_disjoint dis] at bound
  have low := Finset.card_le_card xc'
  change U.card ≤ 2 ∧ _
  refine ⟨by omega, ?_⟩
  intro p hp pl
  have pos := Finset.card_pos.mpr (show U.Nonempty from ⟨p,Finset.mem_filter.mpr ⟨hp,pl⟩⟩)
  change C.card ≤ 3
  omega

lemma support_sub (B : Finset ℝ²) (p : ℝ²) : support B p ⊆ B := by
  intro a ha
  obtain ⟨M,_,hm⟩ := Finset.mem_biUnion.mp ha
  exact (Finset.mem_filter.mp hm).1

lemma support_bound {T B : Finset ℝ²} (sub : B ⊆ T) (cap : NonCollinearFor 5 (T : Set ℝ²))
    {p : ℝ²} (hp : p ∈ T \ B) : (support B p).card ≤
      ((sec B).filter fun L => p ∈ L).card * 3 := by
  apply Finset.card_biUnion_le_card_mul
  intro M hm
  obtain ⟨hM,pm⟩ := Finset.mem_filter.mp hm
  exact (loads sub cap hM).2 p hp pm

lemma exceptional {T B : Finset ℝ²} (sub : B ⊆ T) (cap : NonCollinearFor 5 (T : Set ℝ²)) :
    ∃ E : Finset (AffineSubspace ℝ ℝ²), E.card ≤ B.card * T.card + 4 * B.card ^ 3 ∧
      ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), L ∉ E →
        (∀ a ∈ B, a ∉ L) ∧ (∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q →
          Disjoint (support B p) (support B q)) := by
  let pencil (a : ℝ²) := (sec B).filter fun M => a ∈ M
  let U (a : ℝ²) := (pencil a).biUnion fun M => (T \ B).filter fun p => p ∈ M
  have usize (a) : (U a).card ≤ B.card * 2 := by
    have inc : pencil a ⊆ B.image (fun b => line[ℝ,a,b]) := by
      intro M hm
      obtain ⟨hM,am⟩ := Finset.mem_filter.mp hm
      exact line_through am (Finset.mem_image.mp hM)
    exact (Finset.card_biUnion_le_card_mul _ _ 2 (fun M hM =>
      (loads sub cap (Finset.mem_filter.mp hM).1).1)).trans
      (Nat.mul_le_mul_right 2 ((Finset.card_le_card inc).trans Finset.card_image_le))
  let anchored := Finset.image₂ (fun a b => line[ℝ,a,b]) B T
  let collisions := B.biUnion (fun a => Finset.image₂ (fun p q => line[ℝ,p,q]) (U a) (U a))
  have size : collisions.card ≤ B.card * ((B.card * 2) * (B.card * 2)) := by
    apply Finset.card_biUnion_le_card_mul
    intro a _
    exact (Finset.card_image₂_le ..).trans (Nat.mul_le_mul (usize a) (usize a))
  refine ⟨anchored ∪ collisions, ?_, ?_⟩
  · have ha : anchored.card ≤ B.card * T.card := Finset.card_image₂_le ..
    have hu := Finset.card_union_le anchored collisions
    nlinarith only [ha,hu,size]
  intro L hL out
  obtain ⟨⟨x,hx,y,hy,hxy,e⟩,_⟩ := hL
  have avoid (a) (ab : a ∈ B) (al : a ∈ L) : False := by
    apply out
    apply Finset.mem_union_left
    have gen : ∃ X ∈ T.powersetCard 2, affineSpan ℝ (X : Set ℝ²) = L :=
      ⟨{x,y}, Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩,Finset.card_pair hxy⟩,
        by simpa using e⟩
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp (line_through al gen)
    exact Finset.mem_image₂.mpr ⟨a,ab,b,hb,he⟩
  refine ⟨avoid, ?_⟩
  intro p hp q hq pl ql pq
  apply Finset.disjoint_left.mpr
  intro a ap aq
  have memU {v} (vt : v ∈ T) (vl : v ∈ L) (av : a ∈ support B v) : v ∈ U a := by
    obtain ⟨M,hm,am⟩ := Finset.mem_biUnion.mp av
    obtain ⟨mk,vm⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_biUnion.mpr ⟨M,Finset.mem_filter.mpr ⟨mk,(Finset.mem_filter.mp am).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨vt,fun h => avoid v h vl⟩,vm⟩⟩
  apply out
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  refine ⟨a,support_sub B p ap,Finset.mem_image₂.mpr ⟨p,memU hp pl ap,q,memU hq ql aq,?_⟩⟩
  rw [← e] at pl ql ⊢
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne pl ql pq

end AnchorThinning

open EuclideanGeometry AnchorThinning
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R2.H1 := by
  classical
  intro D T B K sample cap sub deg
  obtain ⟨E,size,good⟩ := exceptional sub cap
  have fin := (Finset.finite_toSet _).subset
    (OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R2.four_lines_subset T)
  let R := fin.toFinset
  refine ⟨R \ E, ?_, ?_⟩
  · have h := Finset.card_le_card_sdiff_add_card (s := R) (t := E)
    rw [Set.ncard_eq_toFinset_card _ fin]
    change R.card ≤ _
    omega
  intro L hL
  obtain ⟨hr,he⟩ := Finset.mem_sdiff.mp hL
  have rich := fin.mem_toFinset.mp hr
  obtain ⟨avoid,apart⟩ := good L rich he
  refine ⟨rich,?_⟩
  let V := T.filter fun p => p ∈ L
  have nonanchor {p} (hp : p ∈ V) : p ∈ T \ B := by
    obtain ⟨pt,pl⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨pt,fun pb => avoid p pb pl⟩
  have existsW (p : ℝ²) : ∃ W : Finset ℝ², p ∈ V →
      W ⊆ support B p ∧ ∀ A ⊆ B, A ∩ support B p = W → (pairs A p).card = 2 := by
    by_cases hp : p ∈ V
    · obtain ⟨W,hw,hit⟩ := local_choice (nonanchor hp) (deg p (nonanchor hp)).1
      exact ⟨W,fun _ => ⟨hw,hit⟩⟩
    · exact ⟨∅,fun h => (hp h).elim⟩
  choose W hW using existsW
  let U := V.biUnion (support B)
  let P := V.biUnion W
  let Q := (B \ U) ∪ P
  have pu : P ⊆ U := by
    intro a ha
    obtain ⟨p,hp,hw⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_biUnion.mpr ⟨p,hp,(hW p hp).1 hw⟩
  have ub : U ⊆ B := by
    intro a ha
    obtain ⟨p,_,hap⟩ := Finset.mem_biUnion.mp ha
    exact support_sub B p hap
  have pq : P ⊆ Q := Finset.subset_union_right
  have qb : Q ⊆ B := Finset.union_subset Finset.sdiff_subset (pu.trans ub)
  obtain ⟨⟨x,hx,y,hy,hxy,lineEq⟩,hc⟩ := rich
  have vsize : V.card ≤ 4 := by
    dsimp [V]
    rw [← lineEq]
    exact cap_line cap
  have usize : U.card ≤ 12 * D := calc
    _ ≤ V.card * (D * 3) := Finset.card_biUnion_le_card_mul _ _ _ fun p hp =>
      (support_bound sub cap (nonanchor hp)).trans (Nat.mul_le_mul_right 3 (deg p (nonanchor hp)).2)
    _ ≤ 4 * (D * 3) := Nat.mul_le_mul_right _ vsize
    _ = _ := by ring
  refine ⟨P,Q,pq,qb,?_,?_⟩
  · have eqd : B \ Q = U \ P := by
      ext a
      by_cases au : a ∈ U
      · simp [Q,au,ub au]
      · simp [Q,au] <;> tauto
    have diff := Finset.card_sdiff_add_card_eq_card pu
    rw [← Finset.card_sdiff_of_subset qb,eqd]
    omega
  intro A hA
  obtain ⟨pa,aq⟩ := Finset.mem_Icc.mp hA
  have keep {p} (hp : p ∈ V) : p ∈ sample A := by
    apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨nonanchor hp,(hW p hp).2 A (aq.trans qb) ?_⟩
    ext a
    constructor
    · intro ha
      obtain ⟨aa,asup⟩ := Finset.mem_inter.mp ha
      have au : a ∈ U := Finset.mem_biUnion.mpr ⟨p,hp,asup⟩
      have ap := (Finset.mem_union.mp (aq aa)).resolve_left (fun h => (Finset.mem_sdiff.mp h).2 au)
      obtain ⟨q,hq,aw⟩ := Finset.mem_biUnion.mp ap
      by_cases e : p = q
      · simpa [e] using aw
      · obtain ⟨pt,pl⟩ := Finset.mem_filter.mp hp
        obtain ⟨qt,ql⟩ := Finset.mem_filter.mp hq
        exact False.elim (Finset.disjoint_left.mp (apart p pt q qt pl ql e) asup ((hW q hq).1 aw))
    · intro aw
      exact Finset.mem_inter.mpr ⟨pa (Finset.mem_biUnion.mpr ⟨p,hp,aw⟩),(hW p hp).1 aw⟩
  have sampleSub : sample A ⊆ T := Finset.union_subset ((aq.trans qb).trans sub)
    ((Finset.filter_subset ..).trans Finset.sdiff_subset)
  refine ⟨⟨x,keep (Finset.mem_filter.mpr ⟨hx,lineEq ▸ left_mem_affineSpan_pair ℝ x y⟩),
    y,keep (Finset.mem_filter.mpr ⟨hy,lineEq ▸ right_mem_affineSpan_pair ℝ x y⟩),hxy,lineEq⟩,?_⟩
  have same : (L : Set ℝ²) ∩ (sample A : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) :=
    Set.ext fun _ => ⟨fun h => ⟨h.1,sampleSub h.2⟩,
      fun h => ⟨h.1,keep (Finset.mem_filter.mpr ⟨h.2,h.1⟩)⟩⟩
  rwa [same]
