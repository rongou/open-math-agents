import OMAStatements.S_opg_strong_colorability

namespace OMA.R_opg_strong_colorability_R2

open Finset OMA.S_opg_strong_colorability

private theorem injection_iff_forbidden_rectangles
    {V C : Type} [Fintype C] [DecidableEq V] [DecidableEq C]
    (B : Finset V) (bad : V → C → Prop) [∀ v c, Decidable (bad v c)] :
    (∃ f : ↥B → C, Function.Injective f ∧ ∀ v : ↥B, ¬bad v (f v)) ↔
    ∀ S ⊆ B, ∀ T : Finset C, (∀ v ∈ S, ∀ c ∈ T, bad v c) →
      S.card + T.card ≤ Fintype.card C := by
  classical
  let allowed : ↥B → Finset C := fun v => univ.filter fun c => ¬bad v c
  have hHall := Finset.all_card_le_biUnion_card_iff_existsInjective' allowed
  constructor
  · rintro ⟨f, hf, ha⟩ S hSB T hbad
    let g : ↥S → C := fun v => f ⟨v, hSB v.property⟩
    have hg : Function.Injective g := fun a b hab =>
      Subtype.ext (congrArg (fun v : ↥B => v.val) (hf hab))
    have hm : (univ.image g : Finset C) ⊆ Tᶜ := by
      intro c hc
      obtain ⟨v, _, rfl⟩ := mem_image.mp hc
      exact mem_compl.mpr fun ht => ha ⟨v, hSB v.property⟩ (hbad v v.property _ ht)
    have h := card_le_card hm
    rw [card_image_of_injective _ hg, card_univ, Fintype.card_coe, card_compl] at h
    have hT := card_le_univ T
    omega
  · intro h
    obtain ⟨f, hf, ha⟩ := hHall.mp (by
      intro S
      let T := (S.biUnion allowed)ᶜ
      let i : ↥B ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      have hs : S.map i ⊆ B := by
        intro v hv
        obtain ⟨x, _, rfl⟩ := mem_map.mp hv
        exact x.property
      have hbad : ∀ v ∈ S.map i, ∀ c ∈ T, bad v c := by
        intro v hv c hc
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
        by_contra hn
        exact mem_compl.mp hc (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, hn⟩⟩)
      have hh := h (S.map i) hs T hbad
      rw [card_map] at hh
      dsimp [T] at hh
      rw [card_compl] at hh
      have hT := card_le_univ (S.biUnion allowed)
      omega)
    exact ⟨f, hf, fun v => (mem_filter.mp (ha v)).2⟩

private theorem injection_of_sparse_forbidden
    {V C : Type} [Fintype C] [DecidableEq V] [DecidableEq C]
    (B : Finset V) (bad : V → C → Prop) [∀ v c, Decidable (bad v c)]
    (hB : B.card ≤ Fintype.card C)
    (hsparse : ((B ×ˢ (univ : Finset C)).filter fun z => bad z.1 z.2).card <
      Fintype.card C) :
    ∃ f : ↥B → C, Function.Injective f ∧ ∀ v : ↥B, ¬bad v (f v) := by
  apply (injection_iff_forbidden_rectangles B bad).mpr
  intro S hSB T hbad
  have hs := card_le_card hSB
  have ht := card_le_univ T
  by_contra! h
  have hSpos : 0 < S.card := by omega
  have hTpos : 0 < T.card := by omega
  have hp : S ×ˢ T ⊆ (B ×ˢ (univ : Finset C)).filter (fun z => bad z.1 z.2) := by
    intro z hz
    obtain ⟨hv, hc⟩ := mem_product.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hSB hv, mem_univ _⟩, hbad _ hv _ hc⟩
  have hh := card_le_card hp
  rw [card_product] at hh
  have hprod : S.card + T.card - 1 ≤ S.card * T.card := by
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hSpos)
    obtain ⟨y, hy⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hTpos)
    rw [hx, hy, Nat.succ_mul, Nat.mul_succ]
    omega
  omega

private theorem injection_of_no_full_line
    {C : Type} [Fintype C] [DecidableEq C]
    (bad : C → C → Prop) [∀ v c, Decidable (bad v c)]
    (hcount : (((univ : Finset C) ×ˢ univ).filter fun z => bad z.1 z.2).card ≤ Fintype.card C)
    (hrow : ∀ v, ∃ c, ¬bad v c) (hcol : ∀ c, ∃ v, ¬bad v c) :
    ∃ f : ↥(univ : Finset C) → C, Function.Injective f ∧ ∀ v : ↥(univ : Finset C), ¬bad v (f v) := by
  apply (injection_iff_forbidden_rectangles univ bad).mpr
  intro S _ T hb
  have hs := card_le_univ S
  have ht := card_le_univ T
  by_contra! h
  have hSpos : 0 < S.card := by omega
  have hTpos : 0 < T.card := by omega
  obtain ⟨u, hu⟩ := card_pos.mp hSpos
  obtain ⟨v, hv⟩ := card_pos.mp hTpos
  obtain ⟨c, hc⟩ := hrow u
  obtain ⟨w, hw⟩ := hcol v
  have hT' : T.card < Fintype.card C := by
    by_contra! ht'
    have he := T.eq_univ_of_card (Nat.le_antisymm ht ht')
    exact hc (hb u hu c (he.symm ▸ mem_univ c))
  have hS' : S.card < Fintype.card C := by
    by_contra! hs'
    have he := S.eq_univ_of_card (Nat.le_antisymm hs hs')
    exact hw (hb w (he.symm ▸ mem_univ w) v hv)
  have hp : S ×ˢ T ⊆ ((univ : Finset C) ×ˢ univ).filter (fun z => bad z.1 z.2) := by
    intro z hz
    obtain ⟨ha, hc'⟩ := mem_product.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hb _ ha _ hc'⟩
  have hprod := (card_le_card hp).trans hcount
  rw [card_product] at hprod
  have hxy : S.card + T.card ≤ S.card * T.card := by
    have hs2 : 2 ≤ S.card := by omega
    have ht2 : 2 ≤ T.card := by omega
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hs2
    obtain ⟨b, hb'⟩ := Nat.exists_eq_add_of_le ht2
    rw [ha, hb', Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  omega

private def ValidOn {V C : Type} (R : V → V → Prop) (S : Finset V) (c : V → C) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, R u v → c u ≠ c v

private theorem add_vertex {V C : Type} [Fintype C] [DecidableEq V] [DecidableEq C]
    (R : V → V → Prop) [∀ u v, Decidable (R u v)]
    (hsymm : ∀ {x y}, R x y → R y x) (hirr : ∀ x, ¬R x x) (S : Finset V) (u : V)
    (hsmall : (S.filter (R u)).card < Fintype.card C)
    (c : V → C) (hc : ValidOn R (S.erase u) c) :
    ∃ f : V → C, ValidOn R S f := by
  classical
  let U := S.filter (R u)
  have hcard : (U.image c).card < Fintype.card C := card_image_le.trans_lt hsmall
  obtain ⟨d, hd⟩ : ∃ d : C, d ∉ U.image c := by
    by_contra! h
    rw [eq_univ_of_forall h, card_univ] at hcard
    omega
  let f := fun v => if v = u then d else c v
  refine ⟨f, ?_⟩
  have hgood (v : V) (hv : v ∈ S) (h : R u v) : d ≠ c v :=
    fun he => hd (mem_image.mpr ⟨v, mem_filter.mpr ⟨hv,h⟩, he.symm⟩)
  intro x hx y hy hxy
  by_cases hxu : x = u <;> by_cases hyu : y = u
  · subst x; subst y
    exact (hirr u hxy).elim
  · subst x
    simpa [f, hyu] using hgood y hy hxy
  · subst y
    simpa [f, hxu] using (hgood x hx (hsymm hxy)).symm
  · simpa [f, hxu, hyu] using
      hc x (mem_erase.mpr ⟨hxu,hx⟩) y (mem_erase.mpr ⟨hyu,hy⟩) hxy

private theorem avoid_entire_fiber {E C : Type} [DecidableEq E] [DecidableEq C] [Fintype C]
    (S : Finset E) (f g : E → C) (hcard : S.card ≤ Fintype.card C)
    (hspread : ∃ e ∈ S, ∃ e' ∈ S, f e ≠ f e') :
    ∀ c : C, ∃ d : C, ¬ ∃ e ∈ S, f e = c ∧ g e = d := by
  classical
  intro c
  let F := S.filter (fun e => f e = c)
  obtain ⟨e, he, e', he', hne⟩ := hspread
  have hF : F ⊂ S := by
    apply filter_ssubset.mpr
    by_cases h : f e = c
    · exact ⟨e', he', fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨e, he, h⟩
  have hLt : (F.image g).card < Fintype.card C :=
    ((card_image_le).trans_lt (card_lt_card hF)).trans_le hcard
  have hne' : F.image g ≠ univ := fun h => by simp [h] at hLt
  obtain ⟨d, hd⟩ : ∃ d : C, d ∉ F.image g := by
    by_contra! h
    exact hne' (eq_univ_of_forall h)
  refine ⟨d, ?_⟩
  rintro ⟨x, hx, hfx, hgx⟩
  exact hd (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx,hfx⟩, hgx⟩)

private theorem glue_at_compatible_cut {V C : Type} [Fintype C] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → V)
    (A B : Finset V) (hd : Disjoint A B)
    (hpart : ∀ u ∈ A, ∀ v ∈ B, part u ≠ part v)
    (cA cB : V → C)
    (hcompatible :
      let E := (B ×ˢ A).filter (fun z => G.Adj z.1 z.2)
      E.card < Fintype.card C ∨
        E.card ≤ Fintype.card C ∧
        (∃ e ∈ E, ∃ e' ∈ E, cB e.1 ≠ cB e'.1) ∧
        (∃ e ∈ E, ∃ e' ∈ E, cA e.2 ≠ cA e'.2))
    (hA : ValidOn (fun u v => G.Adj u v ∨ (part u = part v ∧ u ≠ v)) A cA)
    (hB : ValidOn (fun u v => G.Adj u v ∨ (part u = part v ∧ u ≠ v)) B cB) :
    ∃ c : V → C, ValidOn (fun u v => G.Adj u v ∨ (part u = part v ∧ u ≠ v)) (A ∪ B) c := by
  classical
  let bad : C → C → Prop := fun x y =>
    ∃ v ∈ B, ∃ w ∈ A, G.Adj v w ∧ cB v = x ∧ cA w = y
  let E := (B ×ˢ A).filter (fun z => G.Adj z.1 z.2)
  let e : V × V → C × C := fun z => (cB z.1, cA z.2)
  have hsub : (((univ : Finset C) ×ˢ univ).filter fun z => bad z.1 z.2) ⊆ E.image e := by
    intro z hz
    obtain ⟨v, hv, w, hw, hadj, hc, hd⟩ := (mem_filter.mp hz).2
    exact mem_image.mpr ⟨(v, w), mem_filter.mpr ⟨mem_product.mpr ⟨hv, hw⟩, hadj⟩,
      Prod.ext hc hd⟩
  have hinj : ∃ f : ↥(univ : Finset C) → C, Function.Injective f ∧
      ∀ v : ↥(univ : Finset C), ¬bad v (f v) := by
    have hbound := (card_le_card hsub).trans card_image_le
    rcases hcompatible with hsparse | ⟨hle, hleft, hright⟩
    · exact injection_of_sparse_forbidden univ bad (by simp) (hbound.trans_lt hsparse)
    · apply injection_of_no_full_line bad (hbound.trans hle)
      · intro x
        obtain ⟨y, hy⟩ := avoid_entire_fiber E (fun z => cB z.1) (fun z => cA z.2) hle hleft x
        refine ⟨y, ?_⟩
        rintro ⟨u, hu, v, hv, he, hbc, hac⟩
        exact hy ⟨(u,v), mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,he⟩, hbc, hac⟩
      · intro y
        obtain ⟨x, hx⟩ := avoid_entire_fiber E (fun z => cA z.2) (fun z => cB z.1) hle hright y
        refine ⟨x, ?_⟩
        rintro ⟨u, hu, v, hv, he, hbc, hac⟩
        exact hx ⟨(u,v), mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,he⟩, hac, hbc⟩
  obtain ⟨f, hf, ha⟩ := hinj
  let p : C → C := fun x => f ⟨x, mem_univ x⟩
  have hpinj : Function.Injective p := fun x y he => congrArg Subtype.val (hf he)
  have hp (u : V) (hu : u ∈ B) (v : V) (hv : v ∈ A) (h : G.Adj u v) :
      p (cB u) ≠ cA v := by
    intro he
    exact ha ⟨cB u, mem_univ _⟩ ⟨u, hu, v, hv, h, rfl, he.symm⟩
  have hOut (u : V) (hu : u ∈ B) : u ∉ A := fun h => disjoint_left.mp hd h hu
  refine ⟨fun v => if v ∈ A then cA v else p (cB v), ?_⟩
  intro u hu v hv h
  rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
  · simpa only [if_pos hu, if_pos hv] using hA u hu v hv h
  · have hadj : G.Adj u v := h.resolve_right (fun he => hpart u hu v hv he.1)
    simpa only [if_pos hu, if_neg (hOut v hv)] using (hp v hv u hu hadj.symm).symm
  · have hadj : G.Adj u v := h.resolve_right (fun he => hpart v hv u hu he.1.symm)
    simpa only [if_neg (hOut u hu), if_pos hv] using hp u hu v hv hadj
  · simpa only [if_neg (hOut u hu), if_neg (hOut v hv)] using hpinj.ne (hB u hu v hv h)

private theorem glue_at_sparse_cut {V C : Type} [Fintype C] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → V)
    (A B : Finset V) (hd : Disjoint A B)
    (hpart : ∀ u ∈ A, ∀ v ∈ B, part u ≠ part v)
    (hsparse : ((B ×ˢ A).filter (fun z => G.Adj z.1 z.2)).card < Fintype.card C)
    (cA cB : V → C)
    (hA : ValidOn (fun u v => G.Adj u v ∨ (part u = part v ∧ u ≠ v)) A cA)
    (hB : ValidOn (fun u v => G.Adj u v ∨ (part u = part v ∧ u ≠ v)) B cB) :
    ∃ c : V → C, ValidOn (fun u v => G.Adj u v ∨ (part u = part v ∧ u ≠ v)) (A ∪ B) c :=
  glue_at_compatible_cut G part A B hd hpart cA cB (Or.inl hsparse) hA hB

private def cutSize {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ((B ×ˢ A).filter fun z => G.Adj z.1 z.2).card

private def Respects {V : Type} [DecidableEq V] (part : V → V) (A B : Finset V) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ ∀ u ∈ A, ∀ v ∈ B, part u ≠ part v

private def ForcedColors {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (part : V → V) (A B : Finset V) : Prop :=
  let E := (B ×ˢ A).filter fun z => G.Adj z.1 z.2
  let R := fun u v => G.Adj u v ∨ (part u = part v ∧ u ≠ v)
  (∃ e ∈ E, ∃ e' ∈ E, R e.1 e'.1) ∧ (∃ e ∈ E, ∃ e' ∈ E, R e.2 e'.2)

private def IsCoreCut {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (part : V → V) (r : ℕ) (A B : Finset V) : Prop :=
  r ≤ cutSize G A B ∧ (ForcedColors G part A B → r < cutSize G A B)

private theorem reduce_to_core {V C : Type} [Fintype C] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → V) (W : Finset V)
    (core : ∀ S ⊆ W,
      (∀ u ∈ S, Fintype.card C ≤ (S.filter (fun v =>
        G.Adj u v ∨ (part u = part v ∧ u ≠ v))).card) →
      (∀ A B, A ∪ B = S → Respects part A B → IsCoreCut G part (Fintype.card C) A B) →
      ∃ c : V → C, ValidOn (fun u v => G.Adj u v ∨ (part u = part v ∧ u ≠ v)) S c) :
    ∃ c : V → C, ValidOn (fun u v => G.Adj u v ∨ (part u = part v ∧ u ≠ v)) W c := by
  classical
  suffices h : ∀ n (S : Finset V), S.card = n → S ⊆ W →
      ∃ c : V → C, ValidOn (fun u v => G.Adj u v ∨ (part u = part v ∧ u ≠ v)) S c from
    h W.card W rfl Subset.rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hn hs
    by_cases hcore : ∀ A B, A ∪ B = S → Respects part A B → IsCoreCut G part (Fintype.card C) A B
    · by_cases hmin : ∀ u ∈ S, Fintype.card C ≤ (S.filter (fun v =>
          G.Adj u v ∨ (part u = part v ∧ u ≠ v))).card
      · exact core S hs hmin hcore
      · push Not at hmin
        obtain ⟨u, hu, huSmall⟩ := hmin
        let R := fun x y => G.Adj x y ∨ (part x = part y ∧ x ≠ y)
        obtain ⟨c, hc⟩ := ih (S.erase u).card (by rw [← hn]; exact card_erase_lt_of_mem hu)
          (S.erase u) rfl (erase_subset _ _ |>.trans hs)
        have hsym : ∀ {x y}, R x y → R y x := fun {_ _} h =>
          h.elim (fun ha => Or.inl ha.symm) (fun h => Or.inr ⟨h.1.symm,h.2.symm⟩)
        have hirr : ∀ x, ¬R x x := fun v h => h.elim (G.loopless.irrefl v) (fun h => h.2 rfl)
        exact add_vertex R hsym hirr S u huSmall c hc
    · push Not at hcore
      obtain ⟨A, B, hUnion, ⟨hAne, hBne, hDisjoint, hPart⟩, hCut⟩ := hcore
      have hAS : A ⊆ S := hUnion ▸ subset_union_left
      have hBS : B ⊆ S := hUnion ▸ subset_union_right
      have hcard : S.card = A.card + B.card := by
        rw [← hUnion, card_union_of_disjoint hDisjoint]
      have hAn := Finset.card_pos.mpr hAne
      have hBn := Finset.card_pos.mpr hBne
      obtain ⟨cA, hA⟩ := ih A.card (by omega) A rfl (hAS.trans hs)
      obtain ⟨cB, hB⟩ := ih B.card (by omega) B rfl (hBS.trans hs)
      rw [← hUnion]
      by_cases hlt : cutSize G A B < Fintype.card C
      · exact glue_at_sparse_cut G part A B hDisjoint hPart hlt cA cB hA hB
      · have hbound : cutSize G A B ≤ Fintype.card C := by
          by_contra! hgt
          exact hCut ⟨(Nat.le_of_lt hgt), fun _ => hgt⟩
        have hcolors : ForcedColors G part A B :=
          Classical.byContradiction fun h => hCut ⟨Nat.le_of_not_gt hlt, fun hc => (h hc).elim⟩
        obtain ⟨hBfor, hAfor⟩ := hcolors
        refine glue_at_compatible_cut G part A B hDisjoint hPart cA cB
          (Or.inr ⟨hbound, ?_, ?_⟩) hA hB
        · obtain ⟨e, he, e', he', hpair⟩ := hBfor
          exact ⟨e, he, e', he', hB e.1 (mem_product.mp (mem_filter.mp he).1).1 e'.1
            (mem_product.mp (mem_filter.mp he').1).1 hpair⟩
        · obtain ⟨e, he, e', he', hpair⟩ := hAfor
          exact ⟨e, he, e', he', hA e.2 (mem_product.mp (mem_filter.mp he).1).2 e'.2
            (mem_product.mp (mem_filter.mp he').1).2 hpair⟩

/-- The low-degree core, including the cycles-plus-four-cliques problem. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ), 1 ≤ D → D ≤ 2 → G.maxDegree ≤ D → ∀ (part : V → V) (S : Finset V),
    2 * D < S.card → (∀ x, (S.filter (fun v => part v = x)).card ≤ 2 * D) →
    (∀ u ∈ S, 2 * D ≤ (S.filter (fun v => G.Adj u v ∨ (part u = part v ∧ u ≠ v))).card) →
    (∀ A B, A ∪ B = S → Respects part A B → IsCoreCut G part (2 * D) A B) →
    ∃ c : V → Fin (2 * D), ValidOn (fun u v => G.Adj u v ∨ (part u = part v ∧ u ≠ v)) S c

/-- The higher-degree core, under the same lower bound on every block-respecting cut. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ), 3 ≤ D → G.maxDegree ≤ D → ∀ (part : V → V) (S : Finset V),
    2 * D < S.card → (∀ x, (S.filter (fun v => part v = x)).card ≤ 2 * D) →
    (∀ u ∈ S, 2 * D ≤ (S.filter (fun v => G.Adj u v ∨ (part u = part v ∧ u ≠ v))).card) →
    (∀ A B, A ∪ B = S → Respects part A B → IsCoreCut G part (2 * D) A B) →
    ∃ c : V → Fin (2 * D), ValidOn (fun u v => G.Adj u v ∨ (part u = part v ∧ u ≠ v)) S c

theorem main : H1 → H2 → type_of% @OMA.S_opg_strong_colorability.main := by
  classical
  intro h1 h2 V _ _ G _ hD part hpart
  let D := G.maxDegree
  let C := Fin (2 * D)
  obtain ⟨c, hc⟩ := reduce_to_core (C := C) G part univ (by
    intro S _ hmin hcut
    by_cases hS : S.card ≤ 2 * D
    · let e := Fintype.equivFin ↥S
      let f : V → C := fun v => if hv : v ∈ S then
        ⟨(e ⟨v,hv⟩).val, (e ⟨v,hv⟩).isLt.trans_le (by simpa using hS)⟩
        else ⟨0, by dsimp [D]; omega⟩
      refine ⟨f, ?_⟩
      intro u hu v hv hbad he
      have huv : u ≠ v := hbad.elim G.ne_of_adj And.right
      apply huv
      have hh := congrArg Fin.val he
      simp only [f, dif_pos hu, dif_pos hv] at hh
      exact congrArg (fun z : ↥S => z.val) (e.injective (Fin.ext hh))
    · have hblock (x : V) : (S.filter (fun v => part v = x)).card ≤ 2 * D :=
        (card_le_card (filter_subset_filter _ (subset_univ S))).trans (hpart x)
      have hcut' (A B : Finset V) (hs : A ∪ B = S) (hp : Respects part A B) :
          IsCoreCut G part (2 * D) A B := by simpa [C] using hcut A B hs hp
      have hmin' (u : V) (hu : u ∈ S) :
          2 * D ≤ (S.filter (fun v => G.Adj u v ∨ (part u = part v ∧ u ≠ v))).card := by
        simpa [C] using hmin u hu
      by_cases hlow : D ≤ 2
      · exact h1 V G D hD hlow le_rfl part S (by omega) hblock hmin' hcut'
      · exact h2 V G D (by omega) le_rfl part S (by omega) hblock hmin' hcut')
  exact ⟨c, fun u v h => hc u (mem_univ _) v (mem_univ _) (Or.inl h),
    fun u v h hn => hc u (mem_univ _) v (mem_univ _) (Or.inr ⟨h,hn⟩)⟩

end OMA.R_opg_strong_colorability_R2
