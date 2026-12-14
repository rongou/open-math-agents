import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1

/-!
Normalize the four-block to points 0 through 3 and the cone to point 4.
The inner lines cover the pairs among the seven remaining points.
After coloring the base, inner lines, and an absorbing bipartite set `R` with
eight colors, König's theorem colors the remaining cross pairs (`Δ ≤ 4`) with
four colors.
-/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Blocks := Finset Block

private def frame : Block := univ.filter (fun v => v.val < 4)
private def outer : Block := univ.filter (fun v => 5 ≤ v.val)
private def cone : Point := 4

private lemma frame_card : frame.card = 4 := by decide
private lemma frame_disjoint_outer : Disjoint frame outer := by decide
private lemma cone_not_mem_frame : cone ∉ frame := by decide
private lemma cone_not_mem_outer : cone ∉ outer := by decide
private lemma univ_partition : frame ∪ (insert cone outer) = univ := by decide

private theorem fit_partition (L : Blocks) (hframe : frame ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcone : ∀ a ∈ L, cone ∈ a → a.card = 2) :
    ∀ a ∈ L, a = frame ∨ 2 ≤ (a ∩ outer).card ∨
      (∃ x ∈ frame, a = {cone, x}) ∨
      ∃ x ∈ (univ \ outer), ∃ y ∈ outer, a = {x, y} := by
  intro a ha
  by_cases hf : a = frame
  · exact Or.inl hf
  right
  by_cases hout : 2 ≤ (a ∩ outer).card
  · exact Or.inl hout
  right
  have hframe_le : (a ∩ frame).card ≤ 1 := hlin a ha frame hframe hf
  by_cases hc : cone ∈ a
  · obtain ⟨u, v, huv, hab⟩ := card_eq_two.mp (hcone a ha hc)
    have hcu : cone = u ∨ cone = v := by simpa [hab] using hc
    have hpair : ∃ x, x ≠ cone ∧ a = {cone, x} := by
      rcases hcu with rfl | rfl
      · exact ⟨v, huv.symm, hab⟩
      · exact ⟨u, huv, hab.trans (pair_comm _ _)⟩
    obtain ⟨x, hxc, rfl⟩ := hpair
    have hx : x ∈ frame ∨ x ∈ outer := by
      have hx' : x ∈ frame ∪ insert cone outer := by rw [univ_partition]; exact mem_univ _
      simpa [hxc] using hx'
    rcases hx with hx | hx
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨cone, mem_sdiff.mpr ⟨mem_univ _, cone_not_mem_outer⟩, x, hx, rfl⟩
  · have hpart : a ∩ frame ∪ a ∩ outer = a := by
      ext x
      have hx : x ∈ frame ∨ x = cone ∨ x ∈ outer := by
        have : x ∈ frame ∪ insert cone outer := by rw [univ_partition]; exact mem_univ _
        simpa only [mem_union, mem_insert] using this
      simp only [mem_union, mem_inter]
      rcases hx with hxf | rfl | hxo
      · tauto
      · tauto
      · tauto
    have hd : Disjoint (a ∩ frame) (a ∩ outer) :=
      frame_disjoint_outer.mono inter_subset_right inter_subset_right
    have hsum := card_union_of_disjoint hd
    rw [hpart] at hsum
    have h2 := hsize a ha
    obtain ⟨x, hx⟩ := card_eq_one.mp (show (a ∩ frame).card = 1 by omega)
    obtain ⟨y, hy⟩ := card_eq_one.mp (show (a ∩ outer).card = 1 by omega)
    have hxF := (mem_inter.mp (hx ▸ mem_singleton_self x)).2
    have hyO := (mem_inter.mp (hy ▸ mem_singleton_self y)).2
    exact Or.inr ⟨x, mem_sdiff.mpr ⟨mem_univ _, fun hxO =>
      disjoint_left.mp frame_disjoint_outer hxF hxO⟩, y, hyO,
      by rw [← hpart, hx, hy]; simp⟩

/-- Lines entirely on the four-point side and the cone point. -/
private def base : Blocks := insert frame (frame.image fun x => {cone, x})

/-- The cross pairs still available after inserting the inner lines. -/
private def cross (S : Blocks) : Finset (Point × Point) :=
  ((univ \ outer) ×ˢ outer).filter fun (x, y) =>
    ∀ a ∈ S, ¬ ({x, y} : Block) ⊆ a

private def crossPairs (R : Finset (Point × Point)) : Blocks :=
  R.image fun (x, y) => {x, y}

private def Fits (G : Finset (Point × Point)) (k : ℕ) : Prop :=
  (∀ x : Point, (G.filter fun p => p.1 = x).card ≤ k) ∧
  (∀ y : Point, (G.filter fun p => p.2 = y).card ≤ k)

private def Proper {k : ℕ} {S : Blocks} (c : S → Fin k) : Prop :=
  ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private lemma one_line_per_pair {L : Blocks}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {a b : Block} (ha : a ∈ L) (hb : b ∈ L)
    {x y : Point} (hxy : x ≠ y)
    (hxa : x ∈ a) (hya : y ∈ a) (hxb : x ∈ b) (hyb : y ∈ b) : a = b := by
  by_contra hne
  have hsub : ({x, y} : Block) ⊆ a ∩ b := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_inter.mpr ⟨hxa, hxb⟩
    · have := mem_singleton.mp hz
      subst z
      exact mem_inter.mpr ⟨hya, hyb⟩
  have hc := card_le_card hsub
  rw [card_pair hxy] at hc
  have := hlin a ha b hb hne
  omega

private theorem split_lines (L : Blocks) (hframe : frame ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Point, x ≠ y → ∃ a ∈ L, x ∈ a ∧ y ∈ a)
    (hcone : ∀ a ∈ L, cone ∈ a → a.card = 2) :
    L = base ∪ (L.filter fun a => 2 ≤ (a ∩ outer).card) ∪
      crossPairs (cross (L.filter fun a => 2 ≤ (a ∩ outer).card)) := by
  classical
  let S := L.filter fun a => 2 ≤ (a ∩ outer).card
  have hpair (x y : Point) (hxy : x ≠ y) {a : Block}
      (hx : x ∈ a) (hy : y ∈ a) (hcard : a.card = 2) : a = {x, y} := by
    symm
    refine eq_of_subset_of_card_le ?_ (by rw [card_pair hxy, hcard])
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hbase : base ⊆ L := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hframe
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      have hne : cone ≠ x := fun h => cone_not_mem_frame (h.symm ▸ hx)
      obtain ⟨b, hb, hcb, hxb⟩ := hcov cone x hne
      rwa [hpair cone x hne hcb hxb (hcone b hb hcb)] at hb
  ext a
  constructor
  · intro ha
    rcases fit_partition L hframe hsize hlin hcone a ha with rfl | hs | hs | ⟨x, hx, y, hy, rfl⟩
    · exact mem_union_left _ (mem_union_left _ (mem_insert_self _ _))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha, hs⟩))
    · obtain ⟨x, hx, heq⟩ := hs
      exact mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_image.mpr ⟨x, hx, heq.symm⟩)))
    · apply mem_union_right
      refine mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ?_⟩, rfl⟩
      intro b hb hsub
      have hn : x ∉ outer := (mem_sdiff.mp hx).2
      have hne : x ≠ y := fun h => hn (h.symm ▸ hy)
      have heq := one_line_per_pair hlin ha (mem_filter.mp hb).1 hne
        (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
        (hsub (mem_insert_self _ _)) (hsub (mem_insert_of_mem (mem_singleton_self _)))
      have : ({x, y} : Block) ∩ outer = {y} := by
        ext z
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hz⟩
          · exact (hn hz).elim
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, hy⟩
      have hb' := (mem_filter.mp hb).2
      rw [← heq, this, card_singleton] at hb'
      omega
  · intro ha
    rcases mem_union.mp ha with ha | ha
    · rcases mem_union.mp ha with ha | ha
      · exact hbase ha
      · exact (mem_filter.mp ha).1
    · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp ha
      obtain ⟨hp, hfree⟩ := mem_filter.mp hxy
      obtain ⟨hx, hy⟩ := mem_product.mp hp
      have hne : x ≠ y := fun h => (mem_sdiff.mp hx).2 (h.symm ▸ hy)
      obtain ⟨b, hb, hxb, hyb⟩ := hcov x y hne
      rcases fit_partition L hframe hsize hlin hcone b hb with rfl | hS | ⟨z,hz,rfl⟩ | ⟨u,hu,v,hv,rfl⟩
      · exact (disjoint_left.mp frame_disjoint_outer hyb hy).elim
      · exact (hfree b (mem_filter.mpr ⟨hb, hS⟩) (by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption)).elim
      · simp only [mem_insert, mem_singleton] at hyb
        rcases hyb with rfl | rfl
        · exact (cone_not_mem_outer hy).elim
        · exact (disjoint_left.mp frame_disjoint_outer hz hy).elim
      · rwa [hpair x y hne hxb hyb (card_pair (fun h => (mem_sdiff.mp hu).2 (h.symm ▸ hv)))] at hb

private theorem combine (L : Blocks) (S : Blocks) (R : Finset (Point × Point))
    (hL : L = base ∪ S ∪ crossPairs (cross S))
    (k : ℕ) (hk : k ≤ 12) (hfit : Fits (cross S \ R) k)
    (hc : ∃ c : ↑(base ∪ S ∪ crossPairs R) → Fin (12 - k), Proper c) :
    ∃ c : L → Fin 12, Proper c := by
  classical
  let T := base ∪ S ∪ crossPairs R
  let G := cross S \ R
  obtain ⟨cT, hcT⟩ := hc
  obtain ⟨cG, hc₁, hc₂⟩ := E19NearBlock.bipartite_edge_coloring G k hfit.1 hfit.2
  have hGp (p : G) : p.val.1 ∉ outer ∧ p.val.2 ∈ outer := by
    have hp := mem_product.mp (mem_filter.mp (mem_sdiff.mp p.property).1).1
    exact ⟨(mem_sdiff.mp hp.1).2, hp.2⟩
  have hget (a : L) (ha : a.val ∉ T) : ∃ p : G, a.val = {p.val.1, p.val.2} := by
    have ha' : a.val ∈ base ∪ S ∪ crossPairs (cross S) :=
      (congrArg (fun Q : Blocks => a.val ∈ Q) hL).mp a.property
    rcases mem_union.mp ha' with h | h
    · exact (ha (mem_union_left _ h)).elim
    · obtain ⟨p, hp, heq⟩ := mem_image.mp h
      refine ⟨⟨p, mem_sdiff.mpr ⟨hp, ?_⟩⟩, heq.symm⟩
      intro hpR
      exact ha (mem_union_right _ (heq ▸ mem_image_of_mem _ hpR))
  let c (a : L) : Fin 12 :=
    if ha : a.val ∈ T then ⟨(cT ⟨a.val, ha⟩).val, by
      have := (cT ⟨a.val, ha⟩).isLt
      omega⟩
    else ⟨12 - k + (cG (hget a ha).choose).val, by
      have := (cG (hget a ha).choose).isLt
      omega⟩
  refine ⟨c, ?_⟩
  intro a b hab hMeet heq
  have heq' := congrArg Fin.val heq
  by_cases ha : a.val ∈ T <;> by_cases hb : b.val ∈ T
  · simp only [c, dif_pos ha, dif_pos hb] at heq'
    exact hcT ⟨a.val, ha⟩ ⟨b.val, hb⟩ (fun h => hab (Subtype.ext (Subtype.mk.inj h))) hMeet (Fin.ext heq')
  · simp only [c, dif_pos ha, dif_neg hb] at heq'
    have := (cT ⟨a.val, ha⟩).isLt
    omega
  · simp only [c, dif_neg ha, dif_pos hb] at heq'
    have := (cT ⟨b.val, hb⟩).isLt
    omega
  · simp only [c, dif_neg ha, dif_neg hb] at heq'
    let p := (hget a ha).choose
    let q := (hget b hb).choose
    have hp : a.val = {p.val.1, p.val.2} := (hget a ha).choose_spec
    have hq : b.val = {q.val.1, q.val.2} := (hget b hb).choose_spec
    have hcol : cG p = cG q := Fin.ext (by change 12 - k + (cG p).val = 12 - k + (cG q).val at heq'; omega)
    have hpq : p ≠ q := fun h => hab (Subtype.ext (hp.trans (h ▸ hq.symm)))
    rw [hp, hq] at hMeet
    obtain ⟨x, hx⟩ := hMeet
    obtain ⟨hxp, hxq⟩ := mem_inter.mp hx
    simp only [mem_insert, mem_singleton] at hxp hxq
    rcases hxp with h | h <;> rcases hxq with h' | h'
    · exact hc₁ p q hpq (h.symm.trans h') hcol
    · exact (hGp p).1 ((h'.symm.trans h) ▸ (hGp q).2)
    · exact (hGp q).1 ((h.symm.trans h') ▸ (hGp p).2)
    · exact hc₂ p q hpq (h.symm.trans h') hcol

private lemma relabel (B : Block) (hB : B.card = 4) (v : Point) (hv : v ∉ B) :
    ∃ e : Point ≃ Point, B.map e.toEmbedding = frame ∧ e v = cone := by
  classical
  let U := univ \ insert v B
  have hU : U.card = outer.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem hv, hB]
    decide
  let eB : ↥B ≃ ↥frame := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hB, frame_card])
  let eU : ↥U ≃ ↥outer := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hU])
  let f (x : Point) : Point :=
    if h : x ∈ B then (eB ⟨x, h⟩).val
    else if hvx : x = v then cone
    else (eU ⟨x, by simp [U, h, hvx]⟩).val
  have hfv : f v = cone := by simp [f, hv]
  have hfB (x : Point) (hx : x ∈ B) : f x ∈ frame := by simpa only [f, dif_pos hx] using (eB ⟨x, hx⟩).property
  have hfU (x : Point) (hx : x ∉ B) (h : x ≠ v) : f x ∈ outer := by
    simp only [f, dif_neg hx, dif_neg h]
    exact (eU _).property
  have hf : Function.Injective f := by
    intro x y heq
    by_cases hx : x ∈ B
    · by_cases hy : y ∈ B
      · simp only [f, dif_pos hx, dif_pos hy] at heq
        exact congrArg Subtype.val (eB.injective (Subtype.ext heq))
      · by_cases h : y = v
        · subst y
          exact (cone_not_mem_frame ((heq.trans hfv) ▸ hfB x hx)).elim
        · exact (disjoint_left.mp frame_disjoint_outer (heq ▸ hfB x hx) (hfU y hy h)).elim
    · by_cases h : x = v
      · subst x
        by_contra hne
        by_cases hy : y ∈ B
        · exact cone_not_mem_frame ((hfv.symm.trans heq).symm ▸ hfB y hy)
        · exact cone_not_mem_outer ((hfv.symm.trans heq).symm ▸ hfU y hy (Ne.symm hne))
      · by_cases hy : y ∈ B
        · exact (disjoint_left.mp frame_disjoint_outer (heq.symm ▸ hfB y hy) (hfU x hx h)).elim
        · by_cases h' : y = v
          · subst y
            exact (cone_not_mem_outer ((heq.trans hfv) ▸ hfU x hx h)).elim
          · simp only [f, dif_neg hx, dif_neg hy, dif_neg h, dif_neg h'] at heq
            exact congrArg Subtype.val (eU.injective (Subtype.ext heq))
  let e := Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩
  refine ⟨e, eq_of_subset_of_card_le ?_ (by rw [card_map, hB, frame_card]), hfv⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
  exact hfB y hy

/-- Color the inner lines, the four-block, the four cone edges meeting the four-block,
and an absorbing subset `R` of cross pairs with eight colors so that the remaining
cross pairs have maximum degree at most four. -/
private def InnerCases (p : Blocks → Prop) : Prop := ∀ S : Blocks,
    p S →
    (∀ a ∈ S, cone ∉ a ∧ 2 ≤ (a ∩ outer).card ∧ (a ∩ frame).card ≤ 1 ∧ a.card ≤ 4) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ x ∈ outer, ∀ y ∈ outer, x ≠ y → ∃ a ∈ S, x ∈ a ∧ y ∈ a) →
    4 ≤ (S.filter fun a => 3 ≤ a.card).card →
    (S.filter fun a => 3 ≤ a.card).card ≤ 12 →
    (∀ x ∈ outer, ∃ a ∈ S, 3 ≤ a.card ∧ x ∈ a) →
    (∑ a ∈ S, (a.card.choose 2 - 1)) ≤ 25 →
    ∃ R : Finset (Point × Point),
      R ⊆ cross S ∧ Fits (cross S \ R) 4 ∧
      ∃ c : ↑(base ∪ S ∪ crossPairs R) → Fin 8, Proper c

/-- Every inner line meets exactly two outer points. -/
def H1 : Prop := InnerCases (fun S => ∀ a ∈ S, (a ∩ outer).card = 2)

/-- Some inner line meets at least three outer points. -/
def H2 : Prop := InnerCases (fun S => ∃ a ∈ S, 3 ≤ (a ∩ outer).card)

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
  classical
  intro innerPairs innerLarge L hsize hlin hcov hmax hex4 h36 hm5 hm13 hsupp _ _ _
  obtain ⟨B, hBL, hB⟩ := hex4
  let W := (L.filter fun a => 3 ≤ a.card).biUnion id
  have hW : W.card = 11 := hsupp
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (univ \ W).card by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hW]
    decide)
  have hvW : v ∉ W := (mem_sdiff.mp hv).2
  have hvB : v ∉ B := fun h => hvW (mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hBL, by omega⟩, h⟩)
  obtain ⟨e, heB, hev⟩ := relabel B hB v hvB
  let L' := L.image (Finset.map e.toEmbedding)
  have hf : frame ∈ L' := heB ▸ mem_image_of_mem _ hBL
  have hsize' : ∀ a ∈ L', 2 ≤ a.card := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    simpa only [card_map] using hsize b hb
  have hmax' : ∀ a ∈ L', a.card ≤ 4 := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    simpa only [card_map] using hmax b hb
  have hlin' : ∀ a ∈ L', ∀ b ∈ L', a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hab
    obtain ⟨a₀, ha₀, rfl⟩ := mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := mem_image.mp hb
    rw [← map_inter, card_map]
    exact hlin a₀ ha₀ b₀ hb₀ (fun h => hab (congrArg _ h))
  have hcov' : ∀ x y : Point, x ≠ y → ∃ a ∈ L', x ∈ a ∧ y ∈ a := by
    intro x y hxy
    obtain ⟨a, ha, hx, hy⟩ := hcov (e.symm x) (e.symm y) (fun h => hxy (e.symm.injective.eq_iff.mp h))
    exact ⟨a.map e.toEmbedding, mem_image_of_mem _ ha,
      mem_map.mpr ⟨_, hx, e.apply_symm_apply x⟩, mem_map.mpr ⟨_, hy, e.apply_symm_apply y⟩⟩
  have hnot_cone' : ∀ a ∈ L', 3 ≤ a.card → cone ∉ a := by
    intro a ha h3 hc
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    obtain ⟨x, hx, h⟩ := mem_map.mp hc
    have heq : x = v := e.injective (h.trans hev.symm)
    subst x
    exact hvW (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hb, by simpa only [card_map] using h3⟩, hx⟩)
  have hcone' : ∀ a ∈ L', cone ∈ a → a.card = 2 := by
    intro a ha hc
    have := hsize' a ha
    by_contra h
    exact hnot_cone' a ha (by omega) hc
  let S := L'.filter fun a => 2 ≤ (a ∩ outer).card
  have hSsize : ∀ a ∈ S, cone ∉ a ∧ 2 ≤ (a ∩ outer).card ∧ (a ∩ frame).card ≤ 1 ∧ a.card ≤ 4 := by
    intro a ha
    obtain ⟨haL, ha2⟩ := mem_filter.mp ha
    have hf2 : (frame ∩ outer).card = 0 := by rw [disjoint_iff_inter_eq_empty.mp frame_disjoint_outer, card_empty]
    have hne : a ≠ frame := fun h => by rw [h, hf2] at ha2; omega
    refine ⟨?_, ha2, hlin' a haL frame hf hne, hmax' a haL⟩
    intro hc
    have heq := eq_of_subset_of_card_le (inter_subset_left : a ∩ outer ⊆ a)
      (by rw [hcone' a haL hc]; exact ha2)
    exact cone_not_mem_outer (mem_inter.mp (heq.symm ▸ hc)).2
  have hScov : ∀ x ∈ outer, ∀ y ∈ outer, x ≠ y → ∃ a ∈ S, x ∈ a ∧ y ∈ a := by
    intro x hx y hy hxy
    obtain ⟨a, ha, hxa, hya⟩ := hcov' x y hxy
    have hsub : ({x, y} : Block) ⊆ a ∩ outer := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨hxa, hx⟩
      · exact mem_inter.mpr ⟨hya, hy⟩
    exact ⟨a, mem_filter.mpr ⟨ha, card_pair hxy ▸ card_le_card hsub⟩, hxa, hya⟩
  have hlargeS : ∀ a ∈ L', a ≠ frame → 3 ≤ a.card → a ∈ S := by
    intro a ha hne h3
    rcases fit_partition L' hf hsize' hlin' hcone' a ha with h | h | h | h
    · exact (hne h).elim
    · exact mem_filter.mpr ⟨ha, h⟩
    · obtain ⟨x, hx, rfl⟩ := h
      have := card_insert_le cone ({x} : Block)
      rw [card_singleton] at this
      omega
    · obtain ⟨x, hx, y, hy, rfl⟩ := h
      have := card_insert_le x ({y} : Block)
      rw [card_singleton] at this
      omega
  have hm_eq : (L'.filter fun a => 3 ≤ a.card).card = (L.filter fun a => 3 ≤ a.card).card := by
    have heq : L'.filter (fun a => 3 ≤ a.card) = (L.filter fun a => 3 ≤ a.card).image (map e.toEmbedding) := by
      ext a
      simp only [L', mem_filter, mem_image]
      constructor
      · rintro ⟨⟨b, hb, rfl⟩, h⟩
        exact ⟨b, ⟨hb, by simpa only [card_map] using h⟩, rfl⟩
      · rintro ⟨b, ⟨hb, h⟩, rfl⟩
        exact ⟨⟨b, hb, rfl⟩, by simpa only [card_map] using h⟩
    rw [heq, card_image_of_injective _ (map_injective _)]
  have hnot_frame : frame ∉ S := by
    intro h
    exact (by decide : ¬ 2 ≤ (frame ∩ outer).card) (mem_filter.mp h).2
  have hS_eq : L'.filter (fun a => 3 ≤ a.card) = insert frame (S.filter fun a => 3 ≤ a.card) := by
    ext a
    simp only [mem_insert, mem_filter]
    constructor
    · rintro ⟨ha, h3⟩
      by_cases hfa : a = frame
      · exact Or.inl hfa
      · exact Or.inr ⟨hlargeS a ha hfa h3, h3⟩
    · rintro (rfl | ⟨haS, h3⟩)
      · exact ⟨hf, by rw [frame_card]; decide⟩
      · exact ⟨(mem_filter.mp haS).1, h3⟩
  have hnot_mem : frame ∉ S.filter (fun a => 3 ≤ a.card) := fun h => hnot_frame (mem_filter.mp h).1
  have hcard_eq : (L'.filter fun a => 3 ≤ a.card).card = (S.filter fun a => 3 ≤ a.card).card + 1 := by
    rw [hS_eq, card_insert_of_notMem hnot_mem]
  have hSnum : 4 ≤ (S.filter fun a => 3 ≤ a.card).card := by omega
  have hSmax : (S.filter fun a => 3 ≤ a.card).card ≤ 12 := by omega
  have hSs : ∀ x ∈ outer, ∃ a ∈ S, 3 ≤ a.card ∧ x ∈ a := by
    intro x hx
    have hxv : e.symm x ≠ v := by
      intro h
      have heq := congrArg e h
      rw [e.apply_symm_apply, hev] at heq
      exact cone_not_mem_outer (heq ▸ hx)
    have hWeq : W = univ.erase v := by
      apply eq_of_subset_of_card_le
      · intro u hu
        exact mem_erase.mpr ⟨fun h => hvW (h ▸ hu), mem_univ _⟩
      · rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, hW]
    have hxW : e.symm x ∈ W := hWeq.symm ▸ mem_erase.mpr ⟨hxv, mem_univ _⟩
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hxW
    obtain ⟨haL, h3⟩ := mem_filter.mp ha
    have hmL := mem_image_of_mem (map e.toEmbedding) haL
    have hxmap : x ∈ a.map e.toEmbedding := mem_map.mpr ⟨_, hxa, e.apply_symm_apply x⟩
    have hne : a.map e.toEmbedding ≠ frame := fun h => disjoint_left.mp frame_disjoint_outer (h ▸ hxmap) hx
    have h3' : 3 ≤ (a.map e.toEmbedding).card := by simpa only [card_map] using h3
    exact ⟨a.map e.toEmbedding, hlargeS _ hmL hne h3', h3', hxmap⟩
  have hcost : (∑ a ∈ S, (a.card.choose 2 - 1)) ≤ 25 := by
    have h36' : 36 ≤ L'.card := by rwa [card_image_of_injective _ (map_injective _)]
    have hex := E19H4Analytic.sum_excess_add_card L' hsize' hlin' hcov'
    have hsub : insert frame S ⊆ L' := insert_subset hf (filter_subset _ _)
    have hle := Finset.sum_le_sum_of_subset hsub (f := fun a => a.card.choose 2 - 1)
    rw [sum_insert hnot_frame, frame_card] at hle
    let cost (F : Blocks) : ℕ := ∑ a ∈ F, (a.card.choose 2 - 1)
    change 5 + cost S ≤ cost L' at hle
    change cost L' + L'.card = 66 at hex
    change cost S ≤ 25
    omega
  have hSlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => hlin' a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  have hinner : ∃ R : Finset (Point × Point),
      R ⊆ cross S ∧ Fits (cross S \ R) 4 ∧
      ∃ c : ↑(base ∪ S ∪ crossPairs R) → Fin 8, Proper c := by
    by_cases hp : ∀ a ∈ S, (a ∩ outer).card = 2
    · exact innerPairs S hp hSsize hSlin hScov hSnum hSmax hSs hcost
    · push_neg at hp
      obtain ⟨a, ha, hne⟩ := hp
      have := (hSsize a ha).2.1
      exact innerLarge S ⟨a, ha, by omega⟩ hSsize hSlin hScov hSnum hSmax hSs hcost
  obtain ⟨R, _, hfit, hc⟩ := hinner
  obtain ⟨c, hc⟩ := combine L' S R (split_lines L' hf hsize' hlin' hcov' hcone') 4 (by decide) hfit hc
  refine ⟨fun A => c ⟨A.1.map e.toEmbedding, mem_image_of_mem _ A.2⟩, ?_⟩
  intro A B hne hmeet
  apply hc
  · exact fun h => hne (Subtype.ext (map_injective _ (Subtype.mk.inj h)))
  · rw [← map_inter]
    exact hmeet.map

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
