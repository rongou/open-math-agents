import OMAReductions.R_mo_153208_R2
import Mathlib

namespace MO153208H1

open OMA.S_mo_153208
open Classical

/-- A graph is a matching if every vertex has at most one neighbor. -/
private def IsMatching {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v u w : Fin n, G.Adj v u → G.Adj v w → u = w

/-- A graph is a star if all edges are incident to a common vertex. -/
private def IsStar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Fin n, ∀ u v : Fin n, G.Adj u v → u = c ∨ v = c

/-- Strict subgraph relation in the subgraph preorder. -/
private def StrictSub {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  Sub G H ∧ ¬ Sub H G

/-! ### Step 1: Subgraph preorder, edge counts, and isomorphism -/

private lemma sub_refl {n : ℕ} (G : SimpleGraph (Fin n)) : Sub G G :=
  ⟨SimpleGraph.Hom.id, Function.injective_id⟩

private lemma sub_trans {n : ℕ} {G H K : SimpleGraph (Fin n)}
    (h1 : Sub G H) (h2 : Sub H K) : Sub G K := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  exact ⟨g.comp f, hg.comp hf⟩

private lemma iso_sub {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : Nonempty (G ≃g H)) : Sub G H := by
  obtain ⟨e⟩ := h
  exact ⟨e.toHom, e.injective⟩

private lemma iso_symm {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : Nonempty (G ≃g H)) : Nonempty (H ≃g G) := by
  obtain ⟨e⟩ := h
  exact ⟨e.symm⟩

private lemma iso_trans {n : ℕ} {G H K : SimpleGraph (Fin n)}
    (h1 : Nonempty (G ≃g H)) (h2 : Nonempty (H ≃g K)) : Nonempty (G ≃g K) := by
  obtain ⟨e1⟩ := h1
  obtain ⟨e2⟩ := h2
  exact ⟨e1.trans e2⟩

private lemma sub_congr {n : ℕ} {G G' H H' : SimpleGraph (Fin n)}
    (hG : Nonempty (G ≃g G')) (hH : Nonempty (H ≃g H')) :
    Sub G H ↔ Sub G' H' :=
  ⟨fun h => sub_trans (iso_sub (iso_symm hG)) (sub_trans h (iso_sub hH)),
   fun h => sub_trans (iso_sub hG) (sub_trans h (iso_sub (iso_symm hH)))⟩

private lemma strictSub_congr {n : ℕ} {G G' H H' : SimpleGraph (Fin n)}
    (hG : Nonempty (G ≃g G')) (hH : Nonempty (H ≃g H')) :
    StrictSub G H ↔ StrictSub G' H' := by
  unfold StrictSub
  rw [sub_congr hG hH, sub_congr hH hG]

private lemma map_edgeFinset_subset {n : ℕ} {G H : SimpleGraph (Fin n)}
    (f : G →g H) :
    G.edgeFinset.image (Sym2.map f) ⊆ H.edgeFinset := by
  intro e he
  rw [Finset.mem_image] at he
  obtain ⟨a, ha, rfl⟩ := he
  induction a using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at ha ⊢
    exact f.map_adj ha

private lemma sub_card_le {n : ℕ} {G H : SimpleGraph (Fin n)} (h : Sub G H) :
    G.edgeFinset.card ≤ H.edgeFinset.card := by
  obtain ⟨f, hf⟩ := h
  calc
    G.edgeFinset.card = (G.edgeFinset.image (Sym2.map f)).card :=
      (Finset.card_image_of_injective _ (Sym2.map.injective hf)).symm
    _ ≤ H.edgeFinset.card := Finset.card_le_card (map_edgeFinset_subset f)

private lemma iso_of_sub_of_card_eq {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : Sub G H) (hcard : G.edgeFinset.card = H.edgeFinset.card) :
    Nonempty (G ≃g H) := by
  obtain ⟨f, hf⟩ := h
  have himg_eq : G.edgeFinset.image (Sym2.map f) = H.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le (map_edgeFinset_subset f)
    rw [Finset.card_image_of_injective _ (Sym2.map.injective hf), hcard]
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  constructor
  · intro huv
    have hmem : s(f u, f v) ∈ G.edgeFinset.image (Sym2.map f) := by
      rw [himg_eq, SimpleGraph.mem_edgeFinset]
      exact huv
    rw [Finset.mem_image] at hmem
    obtain ⟨a, ha, hfa⟩ := hmem
    have ha_eq : a = s(u, v) := Sym2.map.injective hf hfa
    rw [ha_eq, SimpleGraph.mem_edgeFinset] at ha
    exact ha
  · intro huv
    exact f.map_adj huv

private lemma iso_iff_sub_and_sub {n : ℕ} {G H : SimpleGraph (Fin n)} :
    Nonempty (G ≃g H) ↔ Sub G H ∧ Sub H G := by
  constructor
  · intro h
    exact ⟨iso_sub h, iso_sub (iso_symm h)⟩
  · rintro ⟨h1, h2⟩
    exact iso_of_sub_of_card_eq h1 (le_antisymm (sub_card_le h1) (sub_card_le h2))

private lemma iso_card_eq {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : Nonempty (G ≃g H)) : G.edgeFinset.card = H.edgeFinset.card :=
  le_antisymm (sub_card_le (iso_sub h)) (sub_card_le (iso_sub (iso_symm h)))

private lemma strictSub_card_lt {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : StrictSub G H) : G.edgeFinset.card < H.edgeFinset.card := by
  refine lt_of_le_of_ne (sub_card_le h.1) ?_
  intro heq
  exact h.2 (iso_sub (iso_symm (iso_of_sub_of_card_eq h.1 heq)))

/-! ### Step 2: Edge-count preservation via strict chains -/

private def HasChain {n : ℕ} (m : ℕ) (Y : SimpleGraph (Fin n)) : Prop :=
  ∃ C : Fin (m + 1) → SimpleGraph (Fin n),
    (∀ i : Fin m, StrictSub (C i.castSucc) (C i.succ)) ∧ C (Fin.last m) = Y

private lemma hasChain_le_card {n : ℕ} {m : ℕ} {Y : SimpleGraph (Fin n)}
    (h : HasChain m Y) : m ≤ Y.edgeFinset.card := by
  obtain ⟨C, hC, hlast⟩ := h
  have hstep : ∀ i : Fin (m + 1), i.val ≤ (C i).edgeFinset.card := by
    intro i
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt := strictSub_card_lt (hC j)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)
  have := hstep (Fin.last m)
  rw [hlast] at this
  exact this

private lemma hasChain_card {n : ℕ} :
    ∀ m : ℕ, ∀ Y : SimpleGraph (Fin n), Y.edgeFinset.card = m → HasChain m Y := by
  intro m
  induction m with
  | zero =>
    intro Y _
    refine ⟨fun _ => Y, fun i => Fin.elim0 i, rfl⟩
  | succ m ih =>
    intro Y hY
    have hne : Y.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    let Y' := Y.deleteEdges {e}
    have hY'_eq : Y'.edgeFinset = Y.edgeFinset.erase e := by
      ext x
      simp only [Y', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
        Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase, and_comm]
    have hY'_card : (@SimpleGraph.edgeFinset _ Y' _).card = m := by
      convert (by rw [hY'_eq, Finset.card_erase_of_mem he, hY]; omega :
        Y'.edgeFinset.card = m)
    have hsub : Sub Y' Y :=
      ⟨SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _), Function.injective_id⟩
    have hstrict : StrictSub Y' Y := by
      refine ⟨hsub, fun hback => ?_⟩
      have hle := sub_card_le hback
      have hle' : Y.edgeFinset.card ≤ m := by
        rw [← hY'_card]
        convert hle
      omega
    obtain ⟨C, hC, hClast⟩ := ih Y' (by convert hY'_card)
    refine ⟨Fin.snoc C Y, ?_, by simp⟩
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hClast]
      exact hstrict
    · intro j
      simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
      exact hC j

private lemma hasChain_phi_iff {n : ℕ}
    (φ : SimpleGraph (Fin n) → SimpleGraph (Fin n))
    (hφ : ∀ G H, Sub G H ↔ Sub (φ G) (φ H))
    (hs : ∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (φ G ≃g H))
    (m : ℕ) (G : SimpleGraph (Fin n)) :
    HasChain m G ↔ HasChain m (φ G) := by
  have hstrict : ∀ A B, StrictSub A B ↔ StrictSub (φ A) (φ B) := by
    intro A B
    unfold StrictSub
    rw [hφ A B, hφ B A]
  constructor
  · rintro ⟨C, hC, hlast⟩
    refine ⟨fun i => φ (C i), fun i => (hstrict _ _).mp (hC i), ?_⟩
    dsimp only
    rw [hlast]
  · rintro ⟨C, hC, hlast⟩
    let D : Fin (m + 1) → SimpleGraph (Fin n) :=
      Fin.lastCases G (fun i => Classical.choose (hs (C i.castSucc)))
    have hD_iso : ∀ k : Fin (m + 1), Nonempty (φ (D k) ≃g C k) := by
      intro k
      refine Fin.lastCases ?_ ?_ k
      · simp only [D, Fin.lastCases_last, hlast]
        exact ⟨SimpleGraph.Iso.refl⟩
      · intro j
        simp only [D, Fin.lastCases_castSucc]
        exact Classical.choose_spec (hs (C j.castSucc))
    refine ⟨D, ?_, by simp [D]⟩
    intro i
    rw [hstrict]
    exact (strictSub_congr (hD_iso i.castSucc) (hD_iso i.succ)).mpr (hC i)

private lemma phi_card_eq {n : ℕ}
    (φ : SimpleGraph (Fin n) → SimpleGraph (Fin n))
    (hφ : ∀ G H, Sub G H ↔ Sub (φ G) (φ H))
    (hs : ∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (φ G ≃g H))
    (G : SimpleGraph (Fin n)) :
    (φ G).edgeFinset.card = G.edgeFinset.card := by
  have h1 : G.edgeFinset.card ≤ (φ G).edgeFinset.card :=
    hasChain_le_card ((hasChain_phi_iff φ hφ hs _ G).mp (hasChain_card _ G rfl))
  have h2 : (φ G).edgeFinset.card ≤ G.edgeFinset.card :=
    hasChain_le_card ((hasChain_phi_iff φ hφ hs _ G).mpr (hasChain_card _ (φ G) rfl))
  exact le_antisymm h2 h1

/-! ### Step 3: Extending partial bijections on `Fin n` -/

private lemma exists_perm_of_inj {n : ℕ} {α : Type*} (f g : α → Fin n)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : Equiv.Perm (Fin n), ∀ a : α, σ (f a) = g a := by
  let p : Fin n → Prop := fun x => x ∈ Set.range f
  let q : Fin n → Prop := fun y => y ∈ Set.range g
  let ef : α ≃ {x : Fin n // p x} := Equiv.ofInjective f hf
  let eg : α ≃ {y : Fin n // q y} := Equiv.ofInjective g hg
  let e1 : {x : Fin n // p x} ≃ {y : Fin n // q y} := ef.symm.trans eg
  have hcard1 : Fintype.card {x : Fin n // p x} = Fintype.card {y : Fin n // q y} :=
    Fintype.card_congr e1
  have hcard2 : Fintype.card {x : Fin n // ¬ p x} = Fintype.card {y : Fin n // ¬ q y} := by
    have h1 := Fintype.card_subtype_compl p
    have h2 := Fintype.card_subtype_compl q
    omega
  let e2 : {x : Fin n // ¬ p x} ≃ {y : Fin n // ¬ q y} := Fintype.equivOfCardEq hcard2
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl p).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl q))
  refine ⟨σ, fun a => ?_⟩
  have hfa : p (f a) := ⟨a, rfl⟩
  have hsymm : (Equiv.sumCompl p).symm (f a) = Sum.inl ⟨f a, hfa⟩ := by
    apply (Equiv.sumCompl p).injective
    simp
  change (Equiv.sumCompl q) ((Equiv.sumCongr e1 e2) ((Equiv.sumCompl p).symm (f a))) = g a
  rw [hsymm]
  simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
  change (eg (ef.symm ⟨f a, hfa⟩)).val = g a
  have hef : ef.symm ⟨f a, hfa⟩ = a := by
    apply ef.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hef]
  rfl

/-! ### Step 4: Matchings and stars are unique up to isomorphism for a given edge count -/

private lemma iso_of_isMatching_card_eq {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hG : IsMatching G) (hH : IsMatching H)
    (hcard : G.edgeFinset.card = H.edgeFinset.card) :
    Nonempty (G ≃g H) := by
  have pick : ∀ (M : SimpleGraph (Fin n)) (e : {e // e ∈ M.edgeFinset}),
      ∃ p : Fin n × Fin n, s(p.1, p.2) = e.1 ∧ M.Adj p.1 p.2 := by
    intro M ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      exact ⟨(u, v), rfl, he⟩
  let pG := fun e => Classical.choose (pick G e)
  have hpG : ∀ e, s((pG e).1, (pG e).2) = e.1 ∧ G.Adj (pG e).1 (pG e).2 :=
    fun e => Classical.choose_spec (pick G e)
  let pH := fun e => Classical.choose (pick H e)
  have hpH : ∀ e, s((pH e).1, (pH e).2) = e.1 ∧ H.Adj (pH e).1 (pH e).2 :=
    fun e => Classical.choose_spec (pick H e)
  have hcard_sub : Fintype.card {e // e ∈ G.edgeFinset} = Fintype.card {e // e ∈ H.edgeFinset} := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hcard
  let eqE : {e // e ∈ G.edgeFinset} ≃ {e // e ∈ H.edgeFinset} := Fintype.equivOfCardEq hcard_sub
  let f : {e // e ∈ G.edgeFinset} × Bool → Fin n :=
    fun ⟨e, b⟩ => if b then (pG e).2 else (pG e).1
  let g : {e // e ∈ G.edgeFinset} × Bool → Fin n :=
    fun ⟨e, b⟩ => if b then (pH (eqE e)).2 else (pH (eqE e)).1
  have inj_of_match : ∀ (M : SimpleGraph (Fin n)) (hM : IsMatching M)
      (p : {e // e ∈ M.edgeFinset} → Fin n × Fin n)
      (hp : ∀ e, s((p e).1, (p e).2) = e.1 ∧ M.Adj (p e).1 (p e).2),
      Function.Injective (fun x : {e // e ∈ M.edgeFinset} × Bool =>
        if x.2 then (p x.1).2 else (p x.1).1) := by
    intro M hM p hp ⟨e1, b1⟩ ⟨e2, b2⟩ heq
    have hsame_edge : e1 = e2 := by
      cases b1 <;> cases b2 <;> dsimp at heq
      · have hadj1 := (hp e1).2
        have hadj2 := (hp e2).2
        rw [← heq] at hadj2
        have h2 := hM _ _ _ hadj1 hadj2
        ext
        rw [← (hp e1).1, ← (hp e2).1, heq, h2]
      · have hadj1 := (hp e1).2
        have hadj2 := (hp e2).2.symm
        rw [← heq] at hadj2
        have h2 := hM _ _ _ hadj1 hadj2
        ext
        rw [← (hp e1).1, ← (hp e2).1, heq, h2, Sym2.eq_swap]
      · have hadj1 := (hp e1).2.symm
        have hadj2 := (hp e2).2
        rw [← heq] at hadj2
        have h2 := hM _ _ _ hadj1 hadj2
        ext
        rw [← (hp e1).1, ← (hp e2).1, heq, h2, Sym2.eq_swap]
      · have hadj1 := (hp e1).2.symm
        have hadj2 := (hp e2).2.symm
        rw [← heq] at hadj2
        have h2 := hM _ _ _ hadj1 hadj2
        ext
        rw [← (hp e1).1, ← (hp e2).1, heq, h2]
    subst hsame_edge
    cases b1 <;> cases b2
    · rfl
    · exact absurd heq (hp e1).2.ne
    · exact absurd heq.symm (hp e1).2.ne
    · rfl
  have hf : Function.Injective f := inj_of_match G hG pG hpG
  have hg : Function.Injective g := by
    have hH_inj := inj_of_match H hH pH hpH
    intro ⟨e1, b1⟩ ⟨e2, b2⟩ heq
    have h1 := hH_inj (a₁ := (eqE e1, b1)) (a₂ := (eqE e2, b2)) heq
    have h2 : eqE e1 = eqE e2 := congrArg Prod.fst h1
    have h3 : b1 = b2 := congrArg Prod.snd h1
    exact Prod.ext (eqE.injective h2) h3
  obtain ⟨σ, hσ⟩ := exists_perm_of_inj f g hf hg
  have hsub : Sub G H := by
    refine ⟨⟨σ, ?_⟩, σ.injective⟩
    intro u v huv
    let e : {e // e ∈ G.edgeFinset} := ⟨s(u, v), (SimpleGraph.mem_edgeFinset).mpr huv⟩
    have hpair : s((pG e).1, (pG e).2) = s(u, v) := (hpG e).1
    rw [Sym2.eq_iff] at hpair
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hu : σ u = (pH (eqE e)).1 := by rw [← h1]; exact hσ (e, false)
      have hv : σ v = (pH (eqE e)).2 := by rw [← h2]; exact hσ (e, true)
      rw [hu, hv]
      exact (hpH (eqE e)).2
    · have hu : σ u = (pH (eqE e)).2 := by rw [← h2]; exact hσ (e, true)
      have hv : σ v = (pH (eqE e)).1 := by rw [← h1]; exact hσ (e, false)
      rw [hu, hv]
      exact (hpH (eqE e)).2.symm
  exact iso_of_sub_of_card_eq hsub hcard

private lemma star_neighborFinset_card {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n}
    (hc : ∀ u v : Fin n, G.Adj u v → u = c ∨ v = c) :
    (G.neighborFinset c).card = G.edgeFinset.card := by
  have himg : (G.neighborFinset c).image (fun x => s(c, x)) = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨x, hx, hEq⟩
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx
        · exact hx.symm
      · intro huv
        rcases hc u v huv with rfl | rfl
        · exact ⟨v, huv, rfl⟩
        · exact ⟨u, huv.symm, Sym2.eq_swap⟩
  rw [← himg]
  symm
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx hy
  rw [Sym2.eq_iff] at hxy
  rcases hxy with ⟨_, rfl⟩ | ⟨hcy, hxc⟩
  · rfl
  · exact absurd hxc.symm hx.ne

private lemma iso_of_isStar_card_eq {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hG : IsStar G) (hH : IsStar H)
    (hcard : G.edgeFinset.card = H.edgeFinset.card) :
    Nonempty (G ≃g H) := by
  obtain ⟨cG, hcG⟩ := hG
  obtain ⟨cH, hcH⟩ := hH
  have hncard : (G.neighborFinset cG).card = (H.neighborFinset cH).card := by
    rw [star_neighborFinset_card hcG, star_neighborFinset_card hcH, hcard]
  have hcard_sub :
      Fintype.card {x // x ∈ G.neighborFinset cG} =
      Fintype.card {y // y ∈ H.neighborFinset cH} := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hncard
  let eqL : {x // x ∈ G.neighborFinset cG} ≃ {y // y ∈ H.neighborFinset cH} :=
    Fintype.equivOfCardEq hcard_sub
  let f : Option {x // x ∈ G.neighborFinset cG} → Fin n :=
    fun o => match o with
      | none => cG
      | some x => x.1
  let g : Option {x // x ∈ G.neighborFinset cG} → Fin n :=
    fun o => match o with
      | none => cH
      | some x => (eqL x).1
  have hf : Function.Injective f := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some y =>
        have hy := (SimpleGraph.mem_neighborFinset G cG y.1).mp y.2
        exact absurd hab hy.ne
    | some x =>
      cases b with
      | none =>
        have hx := (SimpleGraph.mem_neighborFinset G cG x.1).mp x.2
        exact absurd hab.symm hx.ne
      | some y =>
        exact congrArg some (Subtype.ext hab)
  have hg : Function.Injective g := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some y =>
        have hy := (SimpleGraph.mem_neighborFinset H cH (eqL y).1).mp (eqL y).2
        exact absurd hab hy.ne
    | some x =>
      cases b with
      | none =>
        have hx := (SimpleGraph.mem_neighborFinset H cH (eqL x).1).mp (eqL x).2
        exact absurd hab.symm hx.ne
      | some y =>
        exact congrArg some (eqL.injective (Subtype.ext hab))
  obtain ⟨σ, hσ⟩ := exists_perm_of_inj f g hf hg
  have hsub : Sub G H := by
    refine ⟨⟨σ, ?_⟩, σ.injective⟩
    intro u v huv
    rcases hcG u v huv with hu_eq | hv_eq
    · subst hu_eq
      have hv : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr huv
      have hc : σ u = cH := hσ none
      have hvv : σ v = (eqL ⟨v, hv⟩).1 := hσ (some ⟨v, hv⟩)
      rw [hc, hvv]
      exact (SimpleGraph.mem_neighborFinset H cH _).mp (eqL ⟨v, hv⟩).2
    · subst hv_eq
      have hu : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr huv.symm
      have hc : σ v = cH := hσ none
      have huu : σ u = (eqL ⟨u, hu⟩).1 := hσ (some ⟨u, hu⟩)
      rw [hc, huu]
      exact ((SimpleGraph.mem_neighborFinset H cH _).mp (eqL ⟨u, hu⟩).2).symm
  exact iso_of_sub_of_card_eq hsub hcard

/-! ### Step 5: Canonical small graphs on `Fin n` (`5 ≤ n`) -/

private def mkGraph {n : ℕ} (E : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))

private lemma mkGraph_adj {n : ℕ} (E : Finset (Sym2 (Fin n))) (u v : Fin n) :
    (mkGraph E).Adj u v ↔ s(u, v) ∈ E ∧ u ≠ v := by
  simp [mkGraph, SimpleGraph.fromEdgeSet_adj]

private lemma mkGraph_edgeFinset {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hnd : ∀ e ∈ E, ¬ e.IsDiag) :
    (mkGraph E).edgeFinset = E := by
  apply Finset.ext
  intro e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mkGraph_adj]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, fun huv => hnd s(u, v) h ?_⟩
      simp [huv]

section Canonical
variable {n : ℕ} (hn : 5 ≤ n)

private def v0 : Fin n := ⟨0, by omega⟩
private def v1 : Fin n := ⟨1, by omega⟩
private def v2 : Fin n := ⟨2, by omega⟩
private def v3 : Fin n := ⟨3, by omega⟩
private def v4 : Fin n := ⟨4, by omega⟩

private def P3 : SimpleGraph (Fin n) :=
  mkGraph {s(v0 hn, v1 hn), s(v0 hn, v2 hn)}

private def M2 : SimpleGraph (Fin n) :=
  mkGraph {s(v0 hn, v1 hn), s(v2 hn, v3 hn)}

private def K3 : SimpleGraph (Fin n) :=
  mkGraph {s(v0 hn, v1 hn), s(v1 hn, v2 hn), s(v0 hn, v2 hn)}

private def K13 : SimpleGraph (Fin n) :=
  mkGraph {s(v0 hn, v1 hn), s(v0 hn, v2 hn), s(v0 hn, v3 hn)}

private def K14 : SimpleGraph (Fin n) :=
  mkGraph {s(v0 hn, v1 hn), s(v0 hn, v2 hn), s(v0 hn, v3 hn), s(v0 hn, v4 hn)}

private lemma v_ne {a b : ℕ} (ha : a < n) (hb : b < n) (h : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := by
  intro heq
  exact h (congrArg Fin.val heq)

private lemma sym2_ne_of_fin {a b c d : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) :
    s((⟨a, ha⟩ : Fin n), ⟨b, hb⟩) ≠ s(⟨c, hc⟩, ⟨d, hd⟩) := by
  intro heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hac, hbd⟩ | ⟨had, hbc⟩
  · rcases h1 with h | h
    · exact h (congrArg Fin.val hac)
    · exact h (congrArg Fin.val hbd)
  · rcases h2 with h | h
    · exact h (congrArg Fin.val had)
    · exact h (congrArg Fin.val hbc)

private lemma P3_card : (P3 hn).edgeFinset.card = 2 := by
  have hnd : ∀ e ∈ ({s(v0 hn, v1 hn), s(v0 hn, v2 hn)} : Finset (Sym2 (Fin n))), ¬ e.IsDiag := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;>
      simp [v0, v1, v2, Fin.ext_iff]
  rw [P3, mkGraph_edgeFinset _ hnd, Finset.card_pair]
  exact sym2_ne_of_fin _ _ _ _ (Or.inr (by omega)) (Or.inl (by omega))

private lemma M2_card : (M2 hn).edgeFinset.card = 2 := by
  have hnd : ∀ e ∈ ({s(v0 hn, v1 hn), s(v2 hn, v3 hn)} : Finset (Sym2 (Fin n))), ¬ e.IsDiag := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;>
      simp [v0, v1, v2, v3, Fin.ext_iff]
  rw [M2, mkGraph_edgeFinset _ hnd, Finset.card_pair]
  exact sym2_ne_of_fin _ _ _ _ (Or.inl (by omega)) (Or.inl (by omega))

private lemma K3_card : (K3 hn).edgeFinset.card = 3 := by
  have hnd : ∀ e ∈ ({s(v0 hn, v1 hn), s(v1 hn, v2 hn), s(v0 hn, v2 hn)} :
      Finset (Sym2 (Fin n))), ¬ e.IsDiag := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      simp [v0, v1, v2, Fin.ext_iff]
  rw [K3, mkGraph_edgeFinset _ hnd]
  rw [Finset.card_insert_of_notMem, Finset.card_pair]
  · exact sym2_ne_of_fin _ _ _ _ (Or.inl (by omega)) (Or.inl (by omega))
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨sym2_ne_of_fin _ _ _ _ (Or.inl (by omega)) (Or.inl (by omega)),
           sym2_ne_of_fin _ _ _ _ (Or.inr (by omega)) (Or.inl (by omega))⟩

private lemma K13_card : (K13 hn).edgeFinset.card = 3 := by
  have hnd : ∀ e ∈ ({s(v0 hn, v1 hn), s(v0 hn, v2 hn), s(v0 hn, v3 hn)} :
      Finset (Sym2 (Fin n))), ¬ e.IsDiag := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      simp [v0, v1, v2, v3, Fin.ext_iff]
  rw [K13, mkGraph_edgeFinset _ hnd]
  rw [Finset.card_insert_of_notMem, Finset.card_pair]
  · exact sym2_ne_of_fin _ _ _ _ (Or.inr (by omega)) (Or.inl (by omega))
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨sym2_ne_of_fin _ _ _ _ (Or.inr (by omega)) (Or.inl (by omega)),
           sym2_ne_of_fin _ _ _ _ (Or.inr (by omega)) (Or.inl (by omega))⟩

private lemma K14_card : (K14 hn).edgeFinset.card = 4 := by
  have hnd : ∀ e ∈ ({s(v0 hn, v1 hn), s(v0 hn, v2 hn), s(v0 hn, v3 hn), s(v0 hn, v4 hn)} :
      Finset (Sym2 (Fin n))), ¬ e.IsDiag := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      simp [v0, v1, v2, v3, v4, Fin.ext_iff]
  rw [K14, mkGraph_edgeFinset _ hnd]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
  · exact sym2_ne_of_fin _ _ _ _ (Or.inr (by omega)) (Or.inl (by omega))
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨sym2_ne_of_fin _ _ _ _ (Or.inr (by omega)) (Or.inl (by omega)),
           sym2_ne_of_fin _ _ _ _ (Or.inr (by omega)) (Or.inl (by omega))⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨sym2_ne_of_fin _ _ _ _ (Or.inr (by omega)) (Or.inl (by omega)),
           sym2_ne_of_fin _ _ _ _ (Or.inr (by omega)) (Or.inl (by omega)),
           sym2_ne_of_fin _ _ _ _ (Or.inr (by omega)) (Or.inl (by omega))⟩

private lemma P3_not_isMatching : ¬ IsMatching (P3 hn) := by
  intro h
  have h1 : (P3 hn).Adj (v0 hn) (v1 hn) := by
    rw [P3, mkGraph_adj]
    exact ⟨by simp, v_ne _ _ (by omega)⟩
  have h2 : (P3 hn).Adj (v0 hn) (v2 hn) := by
    rw [P3, mkGraph_adj]
    exact ⟨by simp, v_ne _ _ (by omega)⟩
  have heq := h _ _ _ h1 h2
  exact v_ne _ _ (by omega) heq

private lemma M2_isMatching : IsMatching (M2 hn) := by
  intro v u w huv huw
  rw [M2, mkGraph_adj] at huv huw
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at huv huw
  rcases huv.1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    rcases huw.1 with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    first
    | exact h2.symm
    | (exfalso; simp [v0, v1, v2, v3, Fin.ext_iff] at h1)

private lemma K13_isStar : IsStar (K13 hn) := by
  refine ⟨v0 hn, fun u v huv => ?_⟩
  rw [K13, mkGraph_adj] at huv
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at huv
  rcases huv.1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

private lemma K14_isStar : IsStar (K14 hn) := by
  refine ⟨v0 hn, fun u v huv => ?_⟩
  rw [K14, mkGraph_adj] at huv
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at huv
  rcases huv.1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

private lemma sub_K13_K14 : Sub (K13 hn) (K14 hn) := by
  refine ⟨⟨id, ?_⟩, Function.injective_id⟩
  intro u v huv
  rw [K13, mkGraph_adj] at huv
  rw [K14, mkGraph_adj]
  refine ⟨?_, huv.2⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at huv ⊢
  rcases huv.1 with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

private lemma not_sub_K3_of_isStar {X : SimpleGraph (Fin n)} (hX : IsStar X) :
    ¬ Sub (K3 hn) X := by
  rintro ⟨f, hf⟩
  obtain ⟨c, hc⟩ := hX
  have h01 : X.Adj (f (v0 hn)) (f (v1 hn)) := f.map_adj (by
    rw [K3, mkGraph_adj]; exact ⟨by simp, v_ne _ _ (by omega)⟩)
  have h12 : X.Adj (f (v1 hn)) (f (v2 hn)) := f.map_adj (by
    rw [K3, mkGraph_adj]; exact ⟨by simp, v_ne _ _ (by omega)⟩)
  have h02 : X.Adj (f (v0 hn)) (f (v2 hn)) := f.map_adj (by
    rw [K3, mkGraph_adj]; exact ⟨by simp, v_ne _ _ (by omega)⟩)
  rcases hc _ _ h01 with h0 | h1
  · rcases hc _ _ h12 with h1' | h2'
    · exact v_ne _ _ (by omega) (hf (h0.trans h1'.symm))
    · exact v_ne _ _ (by omega) (hf (h0.trans h2'.symm))
  · rcases hc _ _ h02 with h0' | h2'
    · exact v_ne _ _ (by omega) (hf (h0'.trans h1.symm))
    · exact v_ne _ _ (by omega) (hf (h1.trans h2'.symm))

private lemma not_sub_M2_of_isStar {X : SimpleGraph (Fin n)} (hX : IsStar X) :
    ¬ Sub (M2 hn) X := by
  rintro ⟨f, hf⟩
  obtain ⟨c, hc⟩ := hX
  have h01 : X.Adj (f (v0 hn)) (f (v1 hn)) := f.map_adj (by
    rw [M2, mkGraph_adj]; exact ⟨by simp, v_ne _ _ (by omega)⟩)
  have h23 : X.Adj (f (v2 hn)) (f (v3 hn)) := f.map_adj (by
    rw [M2, mkGraph_adj]; exact ⟨by simp, v_ne _ _ (by omega)⟩)
  rcases hc _ _ h01 with h0 | h1 <;> rcases hc _ _ h23 with h2 | h3
  · exact v_ne _ _ (by omega) (hf (h0.trans h2.symm))
  · exact v_ne _ _ (by omega) (hf (h0.trans h3.symm))
  · exact v_ne _ _ (by omega) (hf (h1.trans h2.symm))
  · exact v_ne _ _ (by omega) (hf (h1.trans h3.symm))

private lemma not_sub_M2_K3 : ¬ Sub (M2 hn) (K3 hn) := by
  rintro ⟨f, hf⟩
  have hmem : ∀ u v, (K3 hn).Adj u v → u = v0 hn ∨ u = v1 hn ∨ u = v2 hn := by
    intro u v huv
    rw [K3, mkGraph_adj] at huv
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at huv
    rcases huv.1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have h01 : (K3 hn).Adj (f (v0 hn)) (f (v1 hn)) := f.map_adj (by
    rw [M2, mkGraph_adj]; exact ⟨by simp, v_ne _ _ (by omega)⟩)
  have h23 : (K3 hn).Adj (f (v2 hn)) (f (v3 hn)) := f.map_adj (by
    rw [M2, mkGraph_adj]; exact ⟨by simp, v_ne _ _ (by omega)⟩)
  have h0 := hmem _ _ h01
  have h1 := hmem _ _ h01.symm
  have h2 := hmem _ _ h23
  have h3 := hmem _ _ h23.symm
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
  all_goals
    first
    | exact v_ne _ _ (by omega) (hf (h0.trans h1.symm))
    | exact v_ne _ _ (by omega) (hf (h0.trans h2.symm))
    | exact v_ne _ _ (by omega) (hf (h0.trans h3.symm))
    | exact v_ne _ _ (by omega) (hf (h1.trans h2.symm))
    | exact v_ne _ _ (by omega) (hf (h1.trans h3.symm))
    | exact v_ne _ _ (by omega) (hf (h2.trans h3.symm))

private lemma not_iso_K3_K13 : ¬ Nonempty (K3 hn ≃g K13 hn) := by
  intro h
  exact not_sub_K3_of_isStar hn (K13_isStar hn) (iso_sub h)

private lemma not_iso_M2_P3 : ¬ Nonempty (M2 hn ≃g P3 hn) := by
  intro h
  obtain ⟨e⟩ := h
  apply P3_not_isMatching hn
  intro v u w huv huw
  have h1 : (M2 hn).Adj (e.symm v) (e.symm u) := e.symm.map_rel_iff.mpr huv
  have h2 : (M2 hn).Adj (e.symm v) (e.symm w) := e.symm.map_rel_iff.mpr huw
  exact e.symm.injective (M2_isMatching hn _ _ _ h1 h2)

/-! ### Step 6: Forbidden-subgraph characterizations -/

private lemma isMatching_iff_not_sub_P3 (X : SimpleGraph (Fin n)) :
    IsMatching X ↔ ¬ Sub (P3 hn) X := by
  constructor
  · intro hM ⟨f, hf⟩
    have h1 : X.Adj (f (v0 hn)) (f (v1 hn)) := f.map_adj (by
      rw [P3, mkGraph_adj]; exact ⟨by simp, v_ne _ _ (by omega)⟩)
    have h2 : X.Adj (f (v0 hn)) (f (v2 hn)) := f.map_adj (by
      rw [P3, mkGraph_adj]; exact ⟨by simp, v_ne _ _ (by omega)⟩)
    exact v_ne _ _ (by omega) (hf (hM _ _ _ h1 h2))
  · intro hnot
    by_contra hM
    apply hnot
    unfold IsMatching at hM
    push Not at hM
    obtain ⟨v, u, w, hvu, hvw, huw⟩ := hM
    let f : Fin 3 → Fin n := ![v0 hn, v1 hn, v2 hn]
    let g : Fin 3 → Fin n := ![v, u, w]
    have hf : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
        exact absurd hij (v_ne _ _ (by omega))
    have hg : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
      · exact absurd hij hvu.ne
      · exact absurd hij hvw.ne
      · exact absurd hij.symm hvu.ne
      · exact absurd hij huw
      · exact absurd hij.symm hvw.ne
      · exact absurd hij.symm huw
    obtain ⟨σ, hσ⟩ := exists_perm_of_inj f g hf hg
    have hσ0 : σ (v0 hn) = v := hσ 0
    have hσ1 : σ (v1 hn) = u := hσ 1
    have hσ2 : σ (v2 hn) = w := hσ 2
    refine ⟨⟨σ, ?_⟩, σ.injective⟩
    intro x y hxy
    rw [P3, mkGraph_adj] at hxy
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hxy
    rcases hxy.1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [hσ0, hσ1]; exact hvu
    · rw [hσ1, hσ0]; exact hvu.symm
    · rw [hσ0, hσ2]; exact hvw
    · rw [hσ2, hσ0]; exact hvw.symm

private lemma two_edge_cases (X : SimpleGraph (Fin n)) (hcard : X.edgeFinset.card = 2) :
    Nonempty (X ≃g P3 hn) ∨ Nonempty (X ≃g M2 hn) := by
  by_cases hM : IsMatching X
  · exact Or.inr (iso_of_isMatching_card_eq hM (M2_isMatching hn) (hcard.trans (M2_card hn).symm))
  · have hsub : Sub (P3 hn) X := by
      by_contra hnot
      exact hM ((isMatching_iff_not_sub_P3 hn X).mpr hnot)
    exact Or.inl (iso_symm (iso_of_sub_of_card_eq hsub ((P3_card hn).trans hcard.symm)))

private lemma edges_intersect_of_not_sub_M2 {X : SimpleGraph (Fin n)}
    (hnot : ¬ Sub (M2 hn) X) {a b c d : Fin n}
    (hab : X.Adj a b) (hcd : X.Adj c d) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  by_contra hdisj
  push Not at hdisj
  obtain ⟨hac, had, hbc, hbd⟩ := hdisj
  apply hnot
  let f : Fin 4 → Fin n := ![v0 hn, v1 hn, v2 hn, v3 hn]
  let g : Fin 4 → Fin n := ![a, b, c, d]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
      exact absurd hij (v_ne _ _ (by omega))
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
    · exact absurd hij hab.ne
    · exact absurd hij hac
    · exact absurd hij had
    · exact absurd hij.symm hab.ne
    · exact absurd hij hbc
    · exact absurd hij hbd
    · exact absurd hij.symm hac
    · exact absurd hij.symm hbc
    · exact absurd hij hcd.ne
    · exact absurd hij.symm had
    · exact absurd hij.symm hbd
    · exact absurd hij.symm hcd.ne
  obtain ⟨σ, hσ⟩ := exists_perm_of_inj f g hf hg
  have hσ0 : σ (v0 hn) = a := hσ 0
  have hσ1 : σ (v1 hn) = b := hσ 1
  have hσ2 : σ (v2 hn) = c := hσ 2
  have hσ3 : σ (v3 hn) = d := hσ 3
  refine ⟨⟨σ, ?_⟩, σ.injective⟩
  intro x y hxy
  rw [M2, mkGraph_adj] at hxy
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hxy
  rcases hxy.1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · rw [hσ0, hσ1]; exact hab
  · rw [hσ1, hσ0]; exact hab.symm
  · rw [hσ2, hσ3]; exact hcd
  · rw [hσ3, hσ2]; exact hcd.symm

private lemma isStar_or_iso_K3_of_not_sub_M2 {X : SimpleGraph (Fin n)}
    (hnot : ¬ Sub (M2 hn) X) :
    IsStar X ∨ Nonempty (X ≃g K3 hn) := by
  by_cases hS : IsStar X
  · exact Or.inl hS
  · right
    have hno_center : ∀ c : Fin n, ∃ u v : Fin n, X.Adj u v ∧ u ≠ c ∧ v ≠ c := by
      intro c
      by_contra hc
      apply hS
      refine ⟨c, fun u v huv => ?_⟩
      by_contra hne
      push Not at hne
      exact hc ⟨u, v, huv, hne.1, hne.2⟩
    obtain ⟨u, v, huv, _, _⟩ := hno_center (v0 hn)
    obtain ⟨a, b, hab, hau, hbu⟩ := hno_center u
    have hvw_ex : ∃ w : Fin n, X.Adj v w ∧ w ≠ u := by
      rcases edges_intersect_of_not_sub_M2 hn hnot huv hab with rfl | rfl | rfl | rfl
      · exact absurd rfl hau
      · exact absurd rfl hbu
      · exact ⟨b, hab, hbu⟩
      · exact ⟨a, hab.symm, hau⟩
    obtain ⟨w, hvw, hwu⟩ := hvw_ex
    obtain ⟨p, q, hpq, hpv, hqv⟩ := hno_center v
    have huw : X.Adj u w := by
      have h1 := edges_intersect_of_not_sub_M2 hn hnot huv hpq
      have h2 := edges_intersect_of_not_sub_M2 hn hnot hvw hpq
      rcases h1 with rfl | rfl | rfl | rfl
      · rcases h2 with rfl | rfl | rfl | rfl
        · exact absurd rfl hpv
        · exact absurd rfl hqv
        · exact absurd rfl hwu
        · exact hpq
      · rcases h2 with rfl | rfl | rfl | rfl
        · exact absurd rfl hpv
        · exact absurd rfl hqv
        · exact hpq.symm
        · exact absurd rfl hwu
      · exact absurd rfl hpv
      · exact absurd rfl hqv
    have hedge_sub : X.edgeFinset ⊆ {s(u, v), s(v, w), s(u, w)} := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeFinset] at he
        have hxy_in : (x = u ∨ x = v ∨ x = w) ∧ (y = u ∨ y = v ∨ y = w) := by
          have hv_in : ∀ p q : Fin n, X.Adj p q → p = u ∨ p = v ∨ p = w := by
            intro p q hpq'
            by_contra hp
            push Not at hp
            obtain ⟨hpu, hpv', hpw⟩ := hp
            rcases edges_intersect_of_not_sub_M2 hn hnot hpq' huv with
              rfl | rfl | rfl | rfl
            · exact hpu rfl
            · exact hpv' rfl
            · rcases edges_intersect_of_not_sub_M2 hn hnot hpq' hvw with
                h1 | h1 | h1 | h1
              · exact hpv' h1
              · exact hpw h1
              · exact huv.ne h1
              · exact huw.ne h1
            · rcases edges_intersect_of_not_sub_M2 hn hnot hpq' huw with
                h1 | h1 | h1 | h1
              · exact hpu h1
              · exact hpw h1
              · exact huv.ne.symm h1
              · exact hvw.ne h1
          exact ⟨hv_in x y he, hv_in y x he.symm⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        rcases hxy_in.1 with rfl | rfl | rfl <;> rcases hxy_in.2 with rfl | rfl | rfl
        · exact absurd rfl he.ne
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact absurd rfl he.ne
        · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
        · exact absurd rfl he.ne
    have hcard_le : X.edgeFinset.card ≤ 3 :=
      (Finset.card_le_card hedge_sub).trans (by
        calc
          ({s(u, v), s(v, w), s(u, w)} : Finset (Sym2 (Fin n))).card
              ≤ ({s(v, w), s(u, w)} : Finset (Sym2 (Fin n))).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({s(u, w)} : Finset (Sym2 (Fin n))).card + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp)
    have hsub : Sub (K3 hn) X := by
      let f : Fin 3 → Fin n := ![v0 hn, v1 hn, v2 hn]
      let g : Fin 3 → Fin n := ![u, v, w]
      have hf : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
          exact absurd hij (v_ne _ _ (by omega))
      have hg : Function.Injective g := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
        · exact absurd hij huv.ne
        · exact absurd hij huw.ne
        · exact absurd hij.symm huv.ne
        · exact absurd hij hvw.ne
        · exact absurd hij.symm huw.ne
        · exact absurd hij.symm hvw.ne
      obtain ⟨σ, hσ⟩ := exists_perm_of_inj f g hf hg
      have hσ0 : σ (v0 hn) = u := hσ 0
      have hσ1 : σ (v1 hn) = v := hσ 1
      have hσ2 : σ (v2 hn) = w := hσ 2
      refine ⟨⟨σ, ?_⟩, σ.injective⟩
      intro x y hxy
      rw [K3, mkGraph_adj] at hxy
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hxy
      rcases hxy.1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [hσ0, hσ1]; exact huv
      · rw [hσ1, hσ0]; exact huv.symm
      · rw [hσ1, hσ2]; exact hvw
      · rw [hσ2, hσ1]; exact hvw.symm
      · rw [hσ0, hσ2]; exact huw
      · rw [hσ2, hσ0]; exact huw.symm
    have hcard_ge : 3 ≤ X.edgeFinset.card := by
      rw [← K3_card hn]
      exact sub_card_le hsub
    have hcard_eq : (K3 hn).edgeFinset.card = X.edgeFinset.card := by
      rw [K3_card hn]
      exact (le_antisymm hcard_le hcard_ge).symm
    exact iso_symm (iso_of_sub_of_card_eq hsub hcard_eq)

end Canonical

private theorem solution_proof : OMA.R_mo_153208_R2.H1 := by
  intro n hn φ hφ hs G hG
  have hphi_iso : ∀ A B : SimpleGraph (Fin n), Nonempty (φ A ≃g φ B) ↔ Nonempty (A ≃g B) := by
    intro A B
    rw [iso_iff_sub_and_sub, iso_iff_sub_and_sub, hφ A B, hφ B A]
  have hP3_fixed : Nonempty (φ (P3 hn) ≃g P3 hn) := by
    have hcard : (φ (P3 hn)).edgeFinset.card = 2 :=
      (phi_card_eq φ hφ hs (P3 hn)).trans (P3_card hn)
    rcases two_edge_cases hn (φ (P3 hn)) hcard with hP3 | hM2
    · exact hP3
    · exfalso
      obtain ⟨G3, hG3⟩ := hs (K3 hn)
      obtain ⟨G13, hG13⟩ := hs (K13 hn)
      have hG3_card : G3.edgeFinset.card = 3 := by
        rw [← phi_card_eq φ hφ hs G3, iso_card_eq hG3, K3_card hn]
      have hG13_card : G13.edgeFinset.card = 3 := by
        rw [← phi_card_eq φ hφ hs G13, iso_card_eq hG13, K13_card hn]
      have hG3_match : IsMatching G3 := by
        rw [isMatching_iff_not_sub_P3 hn G3, hφ, sub_congr hM2 hG3]
        exact not_sub_M2_K3 hn
      have hG13_match : IsMatching G13 := by
        rw [isMatching_iff_not_sub_P3 hn G13, hφ, sub_congr hM2 hG13]
        exact not_sub_M2_of_isStar hn (K13_isStar hn)
      have hG3_iso_G13 : Nonempty (G3 ≃g G13) :=
        iso_of_isMatching_card_eq hG3_match hG13_match (hG3_card.trans hG13_card.symm)
      have hphi_G3_G13 : Nonempty (φ G3 ≃g φ G13) := (hphi_iso G3 G13).mpr hG3_iso_G13
      exact not_iso_K3_K13 hn (iso_trans (iso_symm hG3) (iso_trans hphi_G3_G13 hG13))
  have hM2_fixed : Nonempty (φ (M2 hn) ≃g M2 hn) := by
    have hcard : (φ (M2 hn)).edgeFinset.card = 2 :=
      (phi_card_eq φ hφ hs (M2 hn)).trans (M2_card hn)
    rcases two_edge_cases hn (φ (M2 hn)) hcard with hP3 | hM2
    · exfalso
      have hphi_eq : Nonempty (φ (M2 hn) ≃g φ (P3 hn)) :=
        iso_trans hP3 (iso_symm hP3_fixed)
      exact not_iso_M2_P3 hn ((hphi_iso (M2 hn) (P3 hn)).mp hphi_eq)
    · exact hM2
  rcases hG with hG_match | hG_star
  · have hphi_match : IsMatching (φ G) := by
      rw [isMatching_iff_not_sub_P3 hn (φ G)]
      intro hsub
      have hsub' : Sub (φ (P3 hn)) (φ G) :=
        (sub_congr hP3_fixed ⟨SimpleGraph.Iso.refl⟩).mpr hsub
      exact (isMatching_iff_not_sub_P3 hn G).mp hG_match ((hφ _ _).mpr hsub')
    exact iso_of_isMatching_card_eq hphi_match hG_match (phi_card_eq φ hφ hs G)
  · have hstar_ne3 : ∀ S : SimpleGraph (Fin n), IsStar S → S.edgeFinset.card ≠ 3 →
        Nonempty (φ S ≃g S) := by
      intro S hS hne3
      have hnotM2 : ¬ Sub (M2 hn) (φ S) := by
        intro hsub
        have hsub' : Sub (φ (M2 hn)) (φ S) :=
          (sub_congr hM2_fixed ⟨SimpleGraph.Iso.refl⟩).mpr hsub
        exact not_sub_M2_of_isStar hn hS ((hφ _ _).mpr hsub')
      rcases isStar_or_iso_K3_of_not_sub_M2 hn hnotM2 with hphiS | hK3
      · exact iso_of_isStar_card_eq hphiS hS (phi_card_eq φ hφ hs S)
      · exfalso
        have hcard3 : S.edgeFinset.card = 3 := by
          rw [← phi_card_eq φ hφ hs S, iso_card_eq hK3, K3_card hn]
        exact hne3 hcard3
    by_cases hcard3 : G.edgeFinset.card = 3
    · have hK14_fixed : Nonempty (φ (K14 hn) ≃g K14 hn) :=
        hstar_ne3 (K14 hn) (K14_isStar hn) (by rw [K14_card hn]; omega)
      have hnotM2 : ¬ Sub (M2 hn) (φ G) := by
        intro hsub
        have hsub' : Sub (φ (M2 hn)) (φ G) :=
          (sub_congr hM2_fixed ⟨SimpleGraph.Iso.refl⟩).mpr hsub
        exact not_sub_M2_of_isStar hn hG_star ((hφ _ _).mpr hsub')
      rcases isStar_or_iso_K3_of_not_sub_M2 hn hnotM2 with hphiG | hK3
      · exact iso_of_isStar_card_eq hphiG hG_star (phi_card_eq φ hφ hs G)
      · exfalso
        have hG_K13 : Nonempty (G ≃g K13 hn) :=
          iso_of_isStar_card_eq hG_star (K13_isStar hn) (hcard3.trans (K13_card hn).symm)
        have hG_sub_K14 : Sub G (K14 hn) :=
          sub_trans (iso_sub hG_K13) (sub_K13_K14 hn)
        have hphiG_sub : Sub (φ G) (φ (K14 hn)) := (hφ _ _).mp hG_sub_K14
        have hK3_sub_K14 : Sub (K3 hn) (K14 hn) :=
          (sub_congr hK3 hK14_fixed).mp hphiG_sub
        exact not_sub_K3_of_isStar hn (K14_isStar hn) hK3_sub_K14
    · exact hstar_ne3 G hG_star hcard3

end MO153208H1

theorem OMA.solution : OMA.R_mo_153208_R2.H1 := by
  exact MO153208H1.solution_proof
