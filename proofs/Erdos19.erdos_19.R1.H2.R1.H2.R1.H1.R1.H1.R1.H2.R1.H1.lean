import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Analysis.Matrix.Spectrum

/-! Tutte and spectral lemmas from the merged reduction
   reductions/Erdos19.erdos_19.R1.H2.R1.H1.R1.lean by parker-spec, Apache-2.0. -/
namespace E19Certificate
open Finset Matrix
open scoped Classical

section SpectralCore

variable (disjGraph : ∀ {n : ℕ} (H : Finset (Finset (Fin n))), SimpleGraph {A : Finset (Fin n) // A ∈ H})
  (hDG : ∀ {n : ℕ} (H : Finset (Finset (Fin n))) (A B : {A : Finset (Fin n) // A ∈ H}),
    (disjGraph H).Adj A B ↔ A ≠ B ∧ Disjoint A.1 B.1)

include disjGraph hDG in
lemma tutte_matching_or_violator_colors {n numCol : ℕ} (K : Finset (Finset (Fin n)))
    (hK_le : K.card ≤ 2 * numCol)
    (hno_viol : ∀ H : Finset (Finset (Fin n)), H ⊆ K →
      H.card + (disjGraph H).oddComponents.ncard ≤ 2 * numCol) :
    ∃ L R : Fin (K.card - numCol) → Finset (Fin n), (∀ i, L i ∈ K) ∧ (∀ i, R i ∈ K) ∧
      Function.Injective L ∧ Function.Injective R ∧ (∀ i j, L i ≠ R j) ∧ ∀ i, Disjoint (L i) (R i) := by
  by_cases hKn : K.card ≤ numCol
  · have hzero : K.card - numCol = 0 := by omega
    have hemp : ∀ i : Fin (K.card - numCol), False := fun i => by have := i.isLt; omega
    exact ⟨fun i => (hemp i).elim, fun i => (hemp i).elim,
      fun i => (hemp i).elim, fun i => (hemp i).elim,
      fun i => (hemp i).elim, fun i => (hemp i).elim,
      fun i => (hemp i).elim, fun i => (hemp i).elim⟩
  let V := {A : Finset (Fin n) // A ∈ K}
  let d := 2 * numCol - K.card
  let W := V ⊕ Fin d
  have hW_card : Fintype.card W = 2 * numCol := by
    simp only [W, V, d, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega
  let Gaux : SimpleGraph W := {
    Adj := fun x y => match x, y with
      | Sum.inl a, Sum.inl b => (disjGraph K).Adj a b
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => True
      | Sum.inr i, Sum.inr j => i ≠ j
    symm := ⟨by
      rintro (a | i) (b | j) h
      · exact (disjGraph K).adj_symm h
      · trivial
      · trivial
      · exact h.symm⟩
    loopless := ⟨by
      rintro (a | i) h
      · exact (disjGraph K).loopless.irrefl a h
      · exact h rfl⟩
  }
  have hno_tutte : ∀ U : Set W, ¬ Gaux.IsTutteViolator U := by
    intro U
    rw [SimpleGraph.IsTutteViolator, not_lt]
    set GU := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
    by_cases hmiss : ∃ i : Fin d, Sum.inr i ∉ U
    · obtain ⟨i, hi⟩ := hmiss
      let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
        ⟨Sum.inr i, by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          exact ⟨trivial, hi⟩⟩
      have hconn : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
          GU.connectedComponentMk x = GU.connectedComponentMk w0 := by
        intro x
        by_cases hxw : x = w0
        · rw [hxw]
        · apply SimpleGraph.ConnectedComponent.eq.mpr
          apply SimpleGraph.Adj.reachable
          refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
            ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
          change Gaux.Adj x.1 (Sum.inr i)
          rcases hx : x.1 with a | j
          · trivial
          · intro heq; apply hxw; apply Subtype.ext; rw [hx, heq]
      have hsub_comp : GU.oddComponents ⊆ {GU.connectedComponentMk w0} := by
        intro c _
        obtain ⟨x, hx⟩ := c.nonempty_supp
        have hcx : c = GU.connectedComponentMk x :=
          ((SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx).symm
        rw [hcx, hconn x]; rfl
      have hle1 : GU.oddComponents.ncard ≤ 1 := by
        calc GU.oddComponents.ncard
            ≤ ({GU.connectedComponentMk w0} : Set GU.ConnectedComponent).ncard :=
              Set.ncard_le_ncard hsub_comp (Set.toFinite _)
          _ = 1 := Set.ncard_singleton _
      by_cases hU0 : U.ncard = 0
      · have hUempty : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp hU0
        have heven_verts : Even (Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts) := by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, hUempty,
            Set.sdiff_empty, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, hW_card]
          exact even_two_mul numCol
        have hnot_odd : ¬ Odd GU.oddComponents.ncard := by
          intro ho
          have hvo := (SimpleGraph.odd_ncard_oddComponents (G := GU)).mp ho
          exact Nat.not_odd_iff_even.mpr heven_verts hvo
        have heven_oc : Even GU.oddComponents.ncard := Nat.not_odd_iff_even.mp hnot_odd
        rcases heven_oc with ⟨m, hm⟩
        omega
      · omega
    · push Not at hmiss
      let H : Finset (Finset (Fin n)) :=
        K.filter (fun A => ∀ hA : A ∈ K, Sum.inl ⟨A, hA⟩ ∉ U)
      have hHK : H ⊆ K := Finset.filter_subset _ _
      have hU_card : U.ncard = 2 * numCol - H.card := by
        let Uc : Set W := Set.univ \ U
        have hdisj : Disjoint Uc U := disjoint_sdiff_self_left
        have hunion : Uc ∪ U = (Set.univ : Set W) := Set.sdiff_union_of_subset (Set.subset_univ U)
        have hadd := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
        rw [hunion, Set.ncard_univ, Nat.card_eq_fintype_card, hW_card] at hadd
        have hUc_eq : Uc.ncard = H.card := by
          have hbij : Uc = (fun A : {A // A ∈ H} => Sum.inl ⟨A.1, hHK A.2⟩) '' Set.univ := by
            ext x
            simp only [Uc, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_image]
            constructor
            · intro hxU
              rcases x with ⟨A, hAK⟩ | i
              · refine ⟨⟨A, Finset.mem_filter.mpr ⟨hAK, fun _ => hxU⟩⟩, rfl⟩
              · exact absurd (hmiss i) hxU
            · rintro ⟨⟨A, hAH⟩, rfl⟩
              exact (Finset.mem_filter.mp hAH).2 (hHK hAH)
          rw [hbij, Set.ncard_image_of_injective]
          · rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
          · intro a b hab
            injection hab with hab'
            have hval : a.1 = b.1 := congrArg (Subtype.val (p := fun A => A ∈ K)) hab'
            exact Subtype.ext hval
        omega
      have hV_eq : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
          ∃ (A : Finset (Fin n)) (hAH : A ∈ H), x.1 = Sum.inl ⟨A, hHK hAH⟩ := by
        intro x
        have hxU : x.1 ∉ U := x.2.2
        rcases hx : x.1 with ⟨A, hAK⟩ | i
        · refine ⟨A, Finset.mem_filter.mpr ⟨hAK, fun _ => hx ▸ hxU⟩, rfl⟩
        · exact absurd (hmiss i) (hx ▸ hxU)
      let iso : GU ≃g disjGraph H := {
        toFun := fun x => ⟨(hV_eq x).choose, (hV_eq x).choose_spec.choose⟩
        invFun := fun A =>
          ⟨Sum.inl ⟨A.1, hHK A.2⟩, by
            rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
            exact ⟨trivial, (Finset.mem_filter.mp A.2).2 (hHK A.2)⟩⟩
        left_inv := fun x => by
          apply Subtype.ext
          exact (hV_eq x).choose_spec.choose_spec.symm
        right_inv := fun A => by
          apply Subtype.ext
          have hspec := (hV_eq ⟨Sum.inl ⟨A.1, hHK A.2⟩, by
            rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
            exact ⟨trivial, (Finset.mem_filter.mp A.2).2 (hHK A.2)⟩⟩).choose_spec.choose_spec
          injection hspec with h1
          exact (congrArg Subtype.val h1).symm
        map_rel_iff' := by
          intro x y
          have hx := (hV_eq x).choose_spec.choose_spec
          have hy := (hV_eq y).choose_spec.choose_spec
          constructor
          · intro hadj
            refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
              ⟨by simp, x.2.2, by simp, y.2.2, ?_⟩)
            change Gaux.Adj x.1 y.1
            rw [hx, hy]
            change (disjGraph K).Adj ⟨(hV_eq x).choose, _⟩ ⟨(hV_eq y).choose, _⟩
            have hadj' : (⟨(hV_eq x).choose, (hV_eq x).choose_spec.choose⟩ : {A // A ∈ H}) ≠
                ⟨(hV_eq y).choose, (hV_eq y).choose_spec.choose⟩ ∧
                Disjoint (hV_eq x).choose (hV_eq y).choose := (hDG H _ _).mp hadj
            exact (hDG K _ _).mpr ⟨fun hEq => hadj'.1 (Subtype.ext (congrArg (Subtype.val (p := fun A => A ∈ K)) hEq)), hadj'.2⟩
          · intro hadj
            have hsub_adj : ((⊤ : Gaux.Subgraph).deleteVerts U).Adj x.1 y.1 := hadj
            have hg : Gaux.Adj x.1 y.1 := hsub_adj.adj_sub
            rw [hx, hy] at hg
            have hg' : (⟨(hV_eq x).choose, _⟩ : V) ≠ ⟨(hV_eq y).choose, _⟩ ∧
                Disjoint (hV_eq x).choose (hV_eq y).choose := (hDG K _ _).mp hg
            exact (hDG H _ _).mpr ⟨fun hEq => hg'.1 (Subtype.ext (congrArg (Subtype.val (p := fun A => A ∈ H)) hEq)), hg'.2⟩
      }
      have hodd_eq : GU.oddComponents.ncard = (disjGraph H).oddComponents.ncard := by
        let f : GU.ConnectedComponent → (disjGraph H).ConnectedComponent := fun c => c.map iso.toHom
        have hf_mk : ∀ x, f (GU.connectedComponentMk x) = (disjGraph H).connectedComponentMk (iso x) :=
          fun _ => rfl
        have hf_inj : Function.Injective f := by
          intro c₁ c₂ hEq
          obtain ⟨x₁, hx₁⟩ := c₁.nonempty_supp
          obtain ⟨x₂, hx₂⟩ := c₂.nonempty_supp
          have hc₁ : c₁ = GU.connectedComponentMk x₁ :=
            ((SimpleGraph.ConnectedComponent.mem_supp_iff c₁ x₁).mp hx₁).symm
          have hc₂ : c₂ = GU.connectedComponentMk x₂ :=
            ((SimpleGraph.ConnectedComponent.mem_supp_iff c₂ x₂).mp hx₂).symm
          rw [hc₁, hc₂] at hEq ⊢
          rw [hf_mk, hf_mk, SimpleGraph.ConnectedComponent.eq] at hEq
          rw [SimpleGraph.ConnectedComponent.eq]
          have hreach := hEq.map iso.symm.toHom
          simpa using hreach
        have hsupp_card : ∀ c : GU.ConnectedComponent, (f c).supp.ncard = c.supp.ncard := by
          intro c
          obtain ⟨x₀, hx₀⟩ := c.nonempty_supp
          have hc : c = GU.connectedComponentMk x₀ :=
            ((SimpleGraph.ConnectedComponent.mem_supp_iff c x₀).mp hx₀).symm
          rw [hc, hf_mk]
          have himg : ((disjGraph H).connectedComponentMk (iso x₀)).supp =
              iso '' (GU.connectedComponentMk x₀).supp := by
            ext y
            simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
              Set.mem_image]
            constructor
            · intro hreach
              refine ⟨iso.symm y, ?_, iso.apply_symm_apply y⟩
              have h1 := hreach.map iso.symm.toHom
              simpa using h1
            · rintro ⟨x, hx, rfl⟩
              exact hx.map iso.toHom
          rw [himg, Set.ncard_image_of_injective _ iso.injective]
        have hf_img : f '' GU.oddComponents = (disjGraph H).oddComponents := by
          ext d'
          simp only [Set.mem_image, SimpleGraph.oddComponents, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨c, hc, rfl⟩
            rwa [hsupp_card c]
          · intro hd'
            obtain ⟨y₀, hy₀⟩ := d'.nonempty_supp
            have hd'eq : d' = (disjGraph H).connectedComponentMk y₀ :=
              ((SimpleGraph.ConnectedComponent.mem_supp_iff d' y₀).mp hy₀).symm
            let c := GU.connectedComponentMk (iso.symm y₀)
            have hfc : f c = d' := by
              rw [hd'eq, hf_mk, iso.apply_symm_apply]
            refine ⟨c, ?_, hfc⟩
            rw [← hsupp_card c, hfc]
            exact hd'
        rw [← hf_img, Set.ncard_image_of_injective _ hf_inj]
      have hbound := hno_viol H hHK
      omega
  obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hno_tutte
  have hmate_ex : ∀ w : W, ∃! w', M.Adj w w' := fun w => hM.1 (hM.2 w)
  let mate : W → W := fun w => (hmate_ex w).choose
  have hmate_adj : ∀ w : W, M.Adj w (mate w) := fun w => (hmate_ex w).choose_spec.1
  have hmate_uniq : ∀ w w' : W, M.Adj w w' → w' = mate w := fun w w' h => (hmate_ex w).choose_spec.2 w' h
  have hmate_inv : ∀ w : W, mate (mate w) = w := fun w => (hmate_uniq (mate w) w (hmate_adj w).symm).symm
  have hmate_inj : Function.Injective mate := fun w₁ w₂ h => by
    have := congrArg mate h; rwa [hmate_inv, hmate_inv] at this
  let S : Finset V := Finset.univ.filter (fun a : V => ∃ b : V, mate (Sum.inl a) = Sum.inl b)
  let Bad : Finset V := Finset.univ.filter (fun a : V => ¬ ∃ b : V, mate (Sum.inl a) = Sum.inl b)
  have hS_add_Bad : S.card + Bad.card = K.card := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun a : V => ∃ b : V, mate (Sum.inl a) = Sum.inl b)
    simpa [S, Bad, V] using this
  have hBad_le : Bad.card ≤ d := by
    by_cases hd0 : d = 0
    · have hBad0 : Bad = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        have hnot := (Finset.mem_filter.mp ha).2
        rcases hm : mate (Sum.inl a) with b | i
        · exact hnot ⟨b, hm⟩
        · have := i.isLt; omega
      simp [hBad0]
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      have hex_i : ∀ a ∈ Bad, ∃ i : Fin d, mate (Sum.inl a) = Sum.inr i := by
        intro a ha
        have hnot := (Finset.mem_filter.mp ha).2
        rcases hm : mate (Sum.inl a) with b | i
        · exact absurd ⟨b, hm⟩ hnot
        · exact ⟨i, rfl⟩
      choose g hg using hex_i
      have hle : Bad.card ≤ (Finset.univ : Finset (Fin d)).card := by
        refine Finset.card_le_card_of_injOn (fun a => if h : a ∈ Bad then g a h else ⟨0, hdpos⟩) ?_ ?_
        · intro a _; exact Finset.mem_univ _
        · intro a₁ ha₁ a₂ ha₂ hEq
          simp only [Finset.mem_coe] at ha₁ ha₂
          simp only [ha₁, ha₂, dite_true] at hEq
          have h1 : mate (Sum.inl a₁) = mate (Sum.inl a₂) := by rw [hg a₁ ha₁, hg a₂ ha₂, hEq]
          have h2 := hmate_inj h1
          injection h2
      simpa using hle
  have hS_ge : 2 * (K.card - numCol) ≤ S.card := by omega
  let f : V → V := fun a => match mate (Sum.inl a) with | Sum.inl b => b | Sum.inr _ => a
  have hf_mem : ∀ a ∈ S, f a ∈ S := by
    intro a ha
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
    have hfb : f a = b := by simp [f, hb]
    rw [hfb]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ?_⟩
    rw [← hb, hmate_inv]
  have hf_inv : ∀ a ∈ S, f (f a) = a := by
    intro a ha
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
    have hfb : f a = b := by simp [f, hb]
    rw [hfb]
    have hmb : mate (Sum.inl b) = Sum.inl a := by rw [← hb, hmate_inv]
    simp [f, hmb]
  have hf_adj : ∀ a ∈ S, (disjGraph K).Adj a (f a) := by
    intro a ha
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
    have hfb : f a = b := by simp [f, hb]
    rw [hfb]
    have hadj : Gaux.Adj (Sum.inl a) (Sum.inl b) := hb ▸ M.adj_sub (hmate_adj (Sum.inl a))
    exact hadj
  let idx : V ≃ Fin K.card := Fintype.equivFinOfCardEq (by simp [V])
  let Left : Finset V := S.filter (fun a => idx a < idx (f a))
  let Right : Finset V := S.filter (fun a => idx (f a) < idx a)
  have hLR_disj : Disjoint Left Right := by
    rw [Finset.disjoint_left]
    intro a hL hR
    exact lt_asymm (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hR).2
  have hLR_union : Left ∪ Right = S := by
    ext a
    simp only [Finset.mem_union, Left, Right, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ha
      have hne : a ≠ f a := ((hDG K a (f a)).mp (hf_adj a ha)).1
      have hne_idx : idx a ≠ idx (f a) := fun h => hne (idx.injective h)
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · exact Or.inl ⟨ha, hlt⟩
      · exact Or.inr ⟨ha, hgt⟩
  have hLR_card : Left.card = Right.card := by
    refine Finset.card_bij (fun a _ => f a) ?_ ?_ ?_
    · intro a ha
      obtain ⟨haS, hlt⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨hf_mem a haS, ?_⟩
      rwa [hf_inv a haS]
    · intro a₁ ha₁ a₂ ha₂ hEq
      have ha₁S := (Finset.mem_filter.mp ha₁).1
      have ha₂S := (Finset.mem_filter.mp ha₂).1
      have := congrArg f hEq
      rwa [hf_inv a₁ ha₁S, hf_inv a₂ ha₂S] at this
    · intro b hb
      obtain ⟨hbS, hlt⟩ := Finset.mem_filter.mp hb
      refine ⟨f b, Finset.mem_filter.mpr ⟨hf_mem b hbS, ?_⟩, hf_inv b hbS⟩
      rwa [hf_inv b hbS]
  have hLeft_ge : K.card - numCol ≤ Left.card := by
    have hsum : Left.card + Right.card = S.card := by
      rw [← Finset.card_union_of_disjoint hLR_disj, hLR_union]
    omega
  let eL : Fin Left.card ≃ {a : V // a ∈ Left} := (Fintype.equivFinOfCardEq (Fintype.card_coe Left)).symm
  let emb : Fin (K.card - numCol) → {a : V // a ∈ Left} := fun i => eL (Fin.castLE hLeft_ge i)
  have hemb_inj : Function.Injective emb := fun i j h =>
    Fin.castLE_injective hLeft_ge (eL.injective h)
  refine ⟨fun i => (emb i).1.1, fun i => (f (emb i).1).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact (emb i).1.2
  · intro i; exact (f (emb i).1).2
  · intro i j hEq
    exact hemb_inj (Subtype.ext (Subtype.ext hEq))
  · intro i j hEq
    have h1 : f (emb i).1 = f (emb j).1 := Subtype.ext hEq
    have hiS : (emb i).1 ∈ S := (Finset.mem_filter.mp (emb i).2).1
    have hjS : (emb j).1 ∈ S := (Finset.mem_filter.mp (emb j).2).1
    have h2 := congrArg f h1
    rw [hf_inv _ hiS, hf_inv _ hjS] at h2
    exact hemb_inj (Subtype.ext h2)
  · intro i j hEq
    have h1 : (emb i).1 = f (emb j).1 := Subtype.ext hEq
    have hLi : (emb i).1 ∈ Left := (emb i).2
    have hRj : f (emb j).1 ∈ Right := by
      obtain ⟨hjS, hlt⟩ := Finset.mem_filter.mp (emb j).2
      refine Finset.mem_filter.mpr ⟨hf_mem _ hjS, ?_⟩
      rwa [hf_inv _ hjS]
    rw [h1] at hLi
    exact Finset.disjoint_left.mp hLR_disj hLi hRj
  · intro i
    have hiS : (emb i).1 ∈ S := (Finset.mem_filter.mp (emb i).2).1
    exact ((hDG K _ _).mp (hf_adj _ hiS)).2
include disjGraph hDG in
lemma tutte_matching_or_violator {n : ℕ} (K : Finset (Finset (Fin n)))
    (hK_le : K.card ≤ 2 * n)
    (hno_viol : ∀ H : Finset (Finset (Fin n)), H ⊆ K →
      H.card + (disjGraph H).oddComponents.ncard ≤ 2 * n) :
    ∃ L R : Fin (K.card - n) → Finset (Fin n), (∀ i, L i ∈ K) ∧ (∀ i, R i ∈ K) ∧
      Function.Injective L ∧ Function.Injective R ∧ (∀ i j, L i ≠ R j) ∧ ∀ i, Disjoint (L i) (R i) :=
  tutte_matching_or_violator_colors disjGraph hDG K hK_le hno_viol

lemma gramMat_apply {n : ℕ} (H : Finset (Finset (Fin n)))
    (A B : {A : Finset (Fin n) // A ∈ H}) :
    ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) A B = ((A.1 ∩ B.1).card : ℝ) := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  have h1 : ∀ v : Fin n, (if v ∈ A.1 then (1 : ℝ) else 0) * (if v ∈ B.1 then 1 else 0) =
      if v ∈ A.1 ∩ B.1 then (1 : ℝ) else 0 := by
    intro v
    by_cases hA : v ∈ A.1 <;> by_cases hB : v ∈ B.1 <;> simp [hA, hB]
  simp_rw [h1]
  rw [Finset.sum_boole]
  congr 2; ext v; simp
include disjGraph hDG in
lemma gramMat_eq_allOnes_add_sMat {n : ℕ} (H : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) = (Matrix.of fun (_ _ : {A // A ∈ H}) => (1 : ℝ)) + (Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) := by
  ext A B
  rw [gramMat_apply, Matrix.add_apply]
  simp only [Matrix.of_apply]
  by_cases hEq : A = B
  · subst hEq; simp
  · simp only [hEq, ↓reduceIte]
    have hne : A.1 ≠ B.1 := fun h => hEq (Subtype.ext h)
    have hle1 : (A.1 ∩ B.1).card ≤ 1 := hlin A.1 A.2 B.1 B.2 hne
    by_cases hdisj : Disjoint A.1 B.1
    · have hadj : (disjGraph H).Adj A B := (hDG H A B).mpr ⟨hEq, hdisj⟩
      have hemp : A.1 ∩ B.1 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
      simp [hadj, hemp]
    · have hnadj : ¬ (disjGraph H).Adj A B := fun h => hdisj ((hDG H A B).mp h).2
      have hne_inter : (A.1 ∩ B.1).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hdisj
      have hge1 : 1 ≤ (A.1 ∩ B.1).card := Finset.card_pos.mpr hne_inter
      have hcard1 : (A.1 ∩ B.1).card = 1 := by omega
      simp [hnadj, hcard1]
lemma gramMat_quad_eq {n : ℕ} (H : Finset (Finset (Fin n)))
    (x : {A : Finset (Fin n) // A ∈ H} → ℝ) :
    dotProduct x (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x) =
      dotProduct (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))ᵀ *ᵥ x) (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))ᵀ *ᵥ x) := by
  calc dotProduct x (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x)
      = dotProduct x ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) *ᵥ (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))ᵀ *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct (x ᵥ* (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)) (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))ᵀ *ᵥ x) := Matrix.dotProduct_mulVec x ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)) _
    _ = dotProduct (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))ᵀ *ᵥ x) (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))ᵀ *ᵥ x) := by rw [Matrix.mulVec_transpose]
lemma gramMat_psd {n : ℕ} (H : Finset (Finset (Fin n)))
    (x : {A : Finset (Fin n) // A ∈ H} → ℝ) :
    0 ≤ dotProduct x (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x) := by
  rw [gramMat_quad_eq]
  exact Finset.sum_nonneg fun v _ => mul_self_nonneg _
lemma gramMat_rank_le {n : ℕ} (H : Finset (Finset (Fin n))) :
    (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)).rank ≤ n := by
  change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)))) ≤ n
  have hcomp : Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)) =
      (Matrix.mulVecLin ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))).comp (Matrix.mulVecLin ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))ᵀ) := by
    refine LinearMap.ext fun x => funext fun i => ?_
    simp [Matrix.mulVecLin_mul]
  rw [hcomp, LinearMap.range_comp]
  calc Module.finrank ℝ (Submodule.map (Matrix.mulVecLin ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)))
          (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))ᵀ)))
      ≤ Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))ᵀ)) :=
        Submodule.finrank_map_le _ _
    _ ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
    _ = n := by simp
include disjGraph in
lemma sMat_isHermitian {n : ℕ} (H : Finset (Finset (Fin n))) : ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)).IsHermitian := by
  ext A B
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
  by_cases hEq : A = B
  · subst hEq; simp
  · have hEq' : B ≠ A := Ne.symm hEq
    simp only [hEq, hEq', ↓reduceIte]
    by_cases hadj : (disjGraph H).Adj B A
    · simp [hadj, (disjGraph H).adj_symm hadj]
    · have hn : ¬ (disjGraph H).Adj A B := fun h => hadj ((disjGraph H).adj_symm h)
      simp [hadj, hn]
include disjGraph in
lemma sMatComp_isHermitian {n : ℕ} (H : Finset (Finset (Fin n)))
    (C : (disjGraph H).ConnectedComponent) : ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).IsHermitian := by
  ext A B
  have h := congrFun (congrFun (sMat_isHermitian disjGraph H) A.1) B.1
  simpa [Matrix.conjTranspose_apply] using h
include disjGraph in
lemma sMat_eq_zero_of_diff_comp {n : ℕ} (H : Finset (Finset (Fin n)))
    {A B : {A : Finset (Fin n) // A ∈ H}}
    (hdiff : (disjGraph H).connectedComponentMk A ≠ (disjGraph H).connectedComponentMk B) :
    (Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) A B = 0 := by
  simp only [Matrix.of_apply]
  have hne : A ≠ B := fun h => hdiff (by rw [h])
  have hnadj : ¬ (disjGraph H).Adj A B := fun h =>
    hdiff (SimpleGraph.ConnectedComponent.eq.mpr h.reachable)
  simp [hne, hnadj]
include disjGraph hDG in
lemma dotProduct_gramMat_eq {n : ℕ} (H : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (x : {A : Finset (Fin n) // A ∈ H} → ℝ) :
    dotProduct x (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x) = (∑ A, x A) ^ 2 + dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) := by
  rw [gramMat_eq_allOnes_add_sMat disjGraph hDG H hlin, Matrix.add_mulVec, dotProduct_add]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, sq]
  rw [Finset.sum_mul]
lemma psd_mulVec_eq_zero_of_quad_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hH : M.IsHermitian) (hpsd : ∀ x : α → ℝ, 0 ≤ dotProduct x (M *ᵥ x))
    {v : α → ℝ} (hv : dotProduct v (M *ᵥ v) = 0) : M *ᵥ v = 0 := by
  have hsym : ∀ x y : α → ℝ, dotProduct x (M *ᵥ y) = dotProduct y (M *ᵥ x) := by
    intro x y
    have hT : Mᵀ = M := by
      ext i j
      have h := congrFun (congrFun hH i) j
      simpa [Matrix.conjTranspose_apply] using h
    calc dotProduct x (M *ᵥ y) = dotProduct (x ᵥ* M) y := Matrix.dotProduct_mulVec x M y
      _ = dotProduct (Mᵀ *ᵥ x) y := by rw [Matrix.mulVec_transpose]
      _ = dotProduct (M *ᵥ x) y := by rw [hT]
      _ = dotProduct y (M *ᵥ x) := dotProduct_comm _ _
  ext i
  let w : α → ℝ := M *ᵥ v
  by_contra hne
  have hww : 0 < dotProduct w w := by
    refine Finset.sum_pos' (fun j _ => mul_self_nonneg (w j)) ⟨i, Finset.mem_univ i, ?_⟩
    exact mul_self_pos.mpr hne
  let a : ℝ := dotProduct w (M *ᵥ w)
  have ha : 0 ≤ a := hpsd w
  let t : ℝ := -(dotProduct w w) / (a + 1)
  have hquad_t : dotProduct (v + t • w) (M *ᵥ (v + t • w)) =
      2 * t * dotProduct w w + t ^ 2 * a := by
    have hvw : dotProduct v (M *ᵥ w) = dotProduct w w := hsym v w
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hv, hvw]
    have hwv : dotProduct w (M *ᵥ v) = dotProduct w w := rfl
    have hwmw : dotProduct w (M *ᵥ w) = a := rfl
    rw [hwv, hwmw]; ring
  have hge0 := hpsd (v + t • w)
  rw [hquad_t] at hge0
  have hden : 0 < a + 1 := by linarith
  have hcalc : 2 * t * dotProduct w w + t ^ 2 * a =
      -((dotProduct w w) ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
    dsimp only [t]; field_simp [ne_of_gt hden]; ring
  rw [hcalc] at hge0
  have hnum : 0 < (dotProduct w w) ^ 2 * (a + 2) := mul_pos (sq_pos_of_pos hww) (by linarith)
  have hneg : -((dotProduct w w) ^ 2 * (a + 2)) / (a + 1) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (sq_pos_of_pos hden)
  linarith
include disjGraph in
lemma sMatComp_quad_abs_le {n : ℕ} (H : Finset (Finset (Fin n)))
    (C : (disjGraph H).ConnectedComponent) (v : C.supp → ℝ) :
    dotProduct (fun e => |v e|) ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (fun e => |v e|)) ≤
      dotProduct v ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => ?_
  simp only [Matrix.of_apply]
  by_cases hEq : A.1 = B.1
  · have hAB : A = B := Subtype.ext hEq
    subst hAB
    simp only [↓reduceIte]
    have hsq : |v A| * (((A.1.1.card : ℝ) - 1) * |v A|) = ((A.1.1.card : ℝ) - 1) * (v A) ^ 2 := by
      rw [mul_left_comm, ← sq, sq_abs]
    have hsq2 : v A * (((A.1.1.card : ℝ) - 1) * v A) = ((A.1.1.card : ℝ) - 1) * (v A) ^ 2 := by ring
    linarith
  · simp only [hEq, ↓reduceIte]
    by_cases hadj : (disjGraph H).Adj A.1 B.1
    · simp only [hadj, ↓reduceIte]
      have h1 : v A * v B ≤ |v A| * |v B| := by
        rw [← abs_mul]; exact le_abs_self _
      linarith
    · simp [hadj]
include disjGraph in
lemma sMat_quad_split {n : ℕ} (H : Finset (Finset (Fin n)))
    (x : {A : Finset (Fin n) // A ∈ H} → ℝ) :
    dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) =
      ∑ C : (disjGraph H).ConnectedComponent,
        dotProduct (fun e : C.supp => x e.1) ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (fun e : C.supp => x e.1)) := by
  let V := {A : Finset (Fin n) // A ∈ H}
  let Comp := (disjGraph H).ConnectedComponent
  have hsum_comp : ∀ (C : Comp) (f : V → ℝ),
      ∑ e : C.supp, f e.1 =
        ∑ A ∈ (Finset.univ : Finset V).filter (fun A => (disjGraph H).connectedComponentMk A = C), f A := by
    intro C f
    refine Finset.sum_bij (fun (e : C.supp) _ => e.1)
      (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ e.1,
        (SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp e.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun A hA => ⟨⟨A, (SimpleGraph.ConnectedComponent.mem_supp_iff C A).mpr
        (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hpart : ∀ A : V, ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) A =
      ∑ B ∈ (Finset.univ : Finset V).filter (fun B =>
        (disjGraph H).connectedComponentMk B = (disjGraph H).connectedComponentMk A),
        (Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) A B * x B := by
    intro A
    simp only [Matrix.mulVec, dotProduct]
    symm
    refine Finset.sum_subset (Finset.filter_subset
      (fun B : V => (disjGraph H).connectedComponentMk B = (disjGraph H).connectedComponentMk A) Finset.univ) ?_
    intro B _ hB
    have hdiff : (disjGraph H).connectedComponentMk A ≠ (disjGraph H).connectedComponentMk B := by
      intro hEq; exact hB (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hEq.symm⟩)
    rw [sMat_eq_zero_of_diff_comp disjGraph H hdiff, zero_mul]
  have hcomp_term : ∀ C : Comp,
      dotProduct (fun e : C.supp => x e.1) ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (fun e : C.supp => x e.1)) =
        ∑ A ∈ (Finset.univ : Finset V).filter (fun A => (disjGraph H).connectedComponentMk A = C),
          x A * ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) A := by
    intro C
    have hinner : ∀ e : C.supp, ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (fun e' : C.supp => x e'.1)) e = ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) e.1 := by
      intro e
      have hAC : (disjGraph H).connectedComponentMk e.1 = C :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp e.2
      rw [hpart e.1, hAC]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      exact hsum_comp C (fun B => (Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) e.1 B * x B)
    simp only [dotProduct]
    simp_rw [hinner]
    exact hsum_comp C (fun A => x A * ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) A)
  simp_rw [hcomp_term]
  rw [Finset.sum_fiberwise_of_maps_to (g := (disjGraph H).connectedComponentMk)
    (fun _ _ => Finset.mem_univ _)]
  rfl
lemma hermitian_spectral_identities {α : Type*} [Fintype α] [DecidableEq α]
    {N : Matrix α α ℝ} (hN : N.IsHermitian) :
    (∀ x : α → ℝ,
      let y : α → ℝ := (hN.eigenvectorUnitary : Matrix α α ℝ)ᵀ *ᵥ x
      dotProduct x x = ∑ i : α, (y i) ^ 2 ∧
      dotProduct x (N *ᵥ x) = ∑ i : α, hN.eigenvalues i * (y i) ^ 2) ∧
    (N * N).trace = ∑ i : α, (hN.eigenvalues i) ^ 2 := by
  let U : Matrix α α ℝ := (hN.eigenvectorUnitary : Matrix α α ℝ)
  let ev : α → ℝ := hN.eigenvalues
  have hU_mul : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hN.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUt_mul : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hN.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : N = U * Matrix.diagonal ev * Uᵀ := by
    have h := hN.spectral_theorem
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  constructor
  · intro x
    let y : α → ℝ := Uᵀ *ᵥ x
    have hnorm : dotProduct x x = ∑ i : α, (y i) ^ 2 := by
      have h1 : dotProduct y y = dotProduct x x := by
        calc dotProduct y y
            = dotProduct (x ᵥ* U) (Uᵀ *ᵥ x) := by rw [← Matrix.mulVec_transpose]
          _ = dotProduct x (U *ᵥ (Uᵀ *ᵥ x)) := (Matrix.dotProduct_mulVec x U _).symm
          _ = dotProduct x ((U * Uᵀ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
          _ = dotProduct x x := by rw [hU_mul, Matrix.one_mulVec]
      rw [← h1]; simp [dotProduct, sq]
    have hquad : dotProduct x (N *ᵥ x) = ∑ i : α, ev i * (y i) ^ 2 := by
      have h1 : N *ᵥ x = U *ᵥ (Matrix.diagonal ev *ᵥ y) := by
        calc N *ᵥ x = (U * Matrix.diagonal ev * Uᵀ) *ᵥ x := by rw [hspec]
          _ = (U * (Matrix.diagonal ev * Uᵀ)) *ᵥ x := by rw [Matrix.mul_assoc]
          _ = U *ᵥ ((Matrix.diagonal ev * Uᵀ) *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = U *ᵥ (Matrix.diagonal ev *ᵥ y) := by rw [← Matrix.mulVec_mulVec]
      calc dotProduct x (N *ᵥ x)
          = dotProduct x (U *ᵥ (Matrix.diagonal ev *ᵥ y)) := by rw [h1]
        _ = dotProduct (x ᵥ* U) (Matrix.diagonal ev *ᵥ y) := Matrix.dotProduct_mulVec x U _
        _ = dotProduct y (Matrix.diagonal ev *ᵥ y) := by
              have : x ᵥ* U = y := (Matrix.mulVec_transpose U x).symm
              rw [this]
        _ = ∑ i : α, ev i * (y i) ^ 2 := by
              simp only [dotProduct, Matrix.mulVec_diagonal]
              refine Finset.sum_congr rfl fun i _ => by ring
    exact ⟨hnorm, hquad⟩
  · have hN2 : N * N = U * Matrix.diagonal (fun i => (ev i) ^ 2) * Uᵀ := by
      calc N * N
          = (U * Matrix.diagonal ev * Uᵀ) * (U * Matrix.diagonal ev * Uᵀ) := by rw [hspec]
        _ = U * Matrix.diagonal ev * (Uᵀ * U) * Matrix.diagonal ev * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal ev * Matrix.diagonal ev) * Uᵀ := by
              rw [hUt_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (ev i) ^ 2) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]; congr 2; ext i; ring
    rw [hN2, Matrix.trace_mul_cycle, hUt_mul, Matrix.one_mul, Matrix.trace_diagonal]
lemma hermitian_eigenvector_orthonormal {α : Type*} [Fintype α] [DecidableEq α]
    {N : Matrix α α ℝ} (hN : N.IsHermitian) (i j : α) :
    dotProduct (⇑(hN.eigenvectorBasis i)) (⇑(hN.eigenvectorBasis j)) = if i = j then 1 else 0 := by
  let U : Matrix α α ℝ := (hN.eigenvectorUnitary : Matrix α α ℝ)
  have hUt_mul : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hN.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hij := congrFun (congrFun hUt_mul i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
  simpa [dotProduct, U, hN.eigenvectorUnitary_apply] using hij

include disjGraph in

lemma caseB_comp_rank_nat_ineq {n r : ℕ} (H : Finset (Finset (Fin n))) (hr : 2 ≤ r)
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (C : (disjGraph H).ConnectedComponent)
    (hpsd : ∀ v : C.supp → ℝ, 0 ≤ dotProduct v ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v)) :
    Fintype.card C.supp * (r - 1) ≤ ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank * r := by
  let k : ℕ := Fintype.card C.supp
  have hk_pos : 0 < k := by
    obtain ⟨x, hx⟩ := C.nonempty_supp
    exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
  let dvec : C.supp → ℝ := fun e => (e.1.1.card : ℝ) - 1
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hd_ge : ∀ e : C.supp, (r : ℝ) - 1 ≤ dvec e := by
    intro e
    have : (r : ℝ) ≤ (e.1.1.card : ℝ) := by exact_mod_cast hsize e.1.1 e.1.2
    dsimp only [dvec]; linarith
  have hd_pos : ∀ e : C.supp, 0 < dvec e := fun e => lt_of_lt_of_le hrm1_pos (hd_ge e)
  let dinv : C.supp → ℝ := fun e => (Real.sqrt (dvec e))⁻¹
  have hdinv_pos : ∀ e : C.supp, 0 < dinv e := fun e => inv_pos.mpr (Real.sqrt_pos.mpr (hd_pos e))
  let Dinv : Matrix C.supp C.supp ℝ := Matrix.diagonal dinv
  let N : Matrix C.supp C.supp ℝ := Dinv * (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv
  have hN_apply : ∀ A B : C.supp, N A B = dinv A * (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) A B * dinv B := by
    intro A B; simp [N, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hN_diag : ∀ A : C.supp, N A A = 1 := by
    intro A
    rw [hN_apply]
    have hdiagS : (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) A A = dvec A := by simp [dvec]
    rw [hdiagS]
    have hne : Real.sqrt (dvec A) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hd_pos A))
    have hsq : Real.sqrt (dvec A) * Real.sqrt (dvec A) = dvec A := Real.mul_self_sqrt (le_of_lt (hd_pos A))
    calc (Real.sqrt (dvec A))⁻¹ * dvec A * (Real.sqrt (dvec A))⁻¹
        = (Real.sqrt (dvec A))⁻¹ * (Real.sqrt (dvec A) * Real.sqrt (dvec A)) * (Real.sqrt (dvec A))⁻¹ := by
            rw [hsq]
      _ = ((Real.sqrt (dvec A))⁻¹ * Real.sqrt (dvec A)) * (Real.sqrt (dvec A) * (Real.sqrt (dvec A))⁻¹) := by
            ring
      _ = 1 := by rw [inv_mul_cancel₀ hne, mul_inv_cancel₀ hne, one_mul]
  have hN_off : ∀ A B : C.supp, A ≠ B →
      N A B = if (disjGraph H).Adj A.1 B.1 then -(dinv A * dinv B) else 0 := by
    intro A B hne
    rw [hN_apply]
    have hne1 : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    simp only [Matrix.of_apply, hne1, ↓reduceIte]
    by_cases hadj : (disjGraph H).Adj A.1 B.1
    · simp only [hadj, ↓reduceIte]; ring
    · simp [hadj]
  have hN_herm : N.IsHermitian := by
    ext A B
    simp only [Matrix.conjTranspose_apply, star_trivial, hN_apply]
    have hS : (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) B A = (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) A B := by
      have h := congrFun (congrFun (sMatComp_isHermitian disjGraph H C) A) B
      simpa [Matrix.conjTranspose_apply] using h
    rw [hS]; ring
  have hN_rank : N.rank = ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank := by
    let Dpos : Matrix C.supp C.supp ℝ := Matrix.diagonal (fun e => Real.sqrt (dvec e))
    have hDmul : Dinv * Dpos = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext A B
      by_cases hAB : A = B
      · subst hAB; simp [dinv, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hd_pos A)))]
      · simp [hAB]
    have hDmul' : Dpos * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext A B
      by_cases hAB : A = B
      · subst hAB; simp [dinv, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hd_pos A)))]
      · simp [hAB]
    have hle1 : N.rank ≤ ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank := by
      have hNdef : N = Dinv * ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv) := Matrix.mul_assoc _ _ _
      rw [hNdef]
      exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
    have hle2 : ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank ≤ N.rank := by
      have hrec : Dpos * (N * Dpos) = (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) := by
        calc Dpos * (N * Dpos)
            = (Dpos * Dinv) * (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * (Dinv * Dpos) := by
                dsimp only [N]; simp only [Matrix.mul_assoc]
          _ = (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) := by rw [hDmul', hDmul, Matrix.one_mul, Matrix.mul_one]
      rw [← hrec]
      exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
    exact le_antisymm hle1 hle2
  have hN_psd : ∀ x : C.supp → ℝ, 0 ≤ dotProduct x (N *ᵥ x) := by
    intro x
    have hxv : x ᵥ* Dinv = Dinv *ᵥ x := by
      rw [← Matrix.mulVec_transpose, Matrix.diagonal_transpose]
    have hNmul : N *ᵥ x = Dinv *ᵥ ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x)) := by
      calc N *ᵥ x = (Dinv * ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv)) *ᵥ x := by dsimp only [N]; rw [Matrix.mul_assoc]
        _ = Dinv *ᵥ (((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv) *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = Dinv *ᵥ ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x)) := by rw [← Matrix.mulVec_mulVec]
    calc (0 : ℝ) ≤ dotProduct (Dinv *ᵥ x) ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x)) := hpsd (Dinv *ᵥ x)
      _ = dotProduct (x ᵥ* Dinv) ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x)) := by rw [hxv]
      _ = dotProduct x (Dinv *ᵥ ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x))) := (Matrix.dotProduct_mulVec x Dinv _).symm
      _ = dotProduct x (N *ᵥ x) := by rw [hNmul]
  obtain ⟨_, htrN2⟩ := hermitian_spectral_identities hN_herm
  have heig_nn : ∀ i : C.supp, 0 ≤ hN_herm.eigenvalues i := by
    intro i
    let ei : C.supp → ℝ := ⇑(hN_herm.eigenvectorBasis i)
    have hNei : N *ᵥ ei = hN_herm.eigenvalues i • ei := hN_herm.mulVec_eigenvectorBasis i
    have heii : dotProduct ei ei = 1 := by simpa using hermitian_eigenvector_orthonormal hN_herm i i
    have hge := hN_psd ei
    rw [hNei, dotProduct_smul, heii, smul_eq_mul, mul_one] at hge
    exact hge
  let PosSet : Finset C.supp := Finset.univ.filter (fun i => 0 < hN_herm.eigenvalues i)
  have hrank_eq : ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank = PosSet.card := by
    rw [← hN_rank, hN_herm.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, PosSet]
    exact ⟨fun hne => lt_of_le_of_ne (heig_nn i) (Ne.symm hne), fun hpos => ne_of_gt hpos⟩
  have htrN_eq_k : N.trace = (k : ℝ) := by
    simp only [Matrix.trace, Matrix.diag, hN_diag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, k]
  have hsum_pos : ∑ i ∈ PosSet, hN_herm.eigenvalues i = (k : ℝ) := by
    have htr2 : (k : ℝ) = ∑ i : C.supp, hN_herm.eigenvalues i := by
      have h := hN_herm.trace_eq_sum_eigenvalues
      simpa [htrN_eq_k] using h
    rw [htr2]
    refine Finset.sum_subset (Finset.subset_univ PosSet) fun i _ hi => ?_
    simp only [PosSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (heig_nn i)
  have hsum_sq_pos : ∑ i ∈ PosSet, (hN_herm.eigenvalues i) ^ 2 = (N * N).trace := by
    rw [htrN2]
    refine Finset.sum_subset (Finset.subset_univ PosSet) fun i _ hi => ?_
    simp only [PosSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    have h0 : hN_herm.eigenvalues i = 0 := le_antisymm hi (heig_nn i)
    rw [h0]; norm_num
  let S1 : ℝ := ∑ A : C.supp, ∑ B : C.supp, if (disjGraph H).Adj A.1 B.1 then dinv A * dinv B else 0
  have hS1_le : S1 ≤ (k : ℝ) := by
    let ones : C.supp → ℝ := fun _ => 1
    have hge := hN_psd ones
    have hquad : dotProduct ones (N *ᵥ ones) = (k : ℝ) - S1 := by
      simp only [dotProduct, Matrix.mulVec, ones, one_mul, mul_one, S1]
      have hrow : ∀ A : C.supp, ∑ B : C.supp, N A B =
          1 - ∑ B : C.supp, if (disjGraph H).Adj A.1 B.1 then dinv A * dinv B else 0 := by
        intro A
        have hterm : ∀ B : C.supp, N A B =
            (if B = A then (1 : ℝ) else 0) -
            (if (disjGraph H).Adj A.1 B.1 then dinv A * dinv B else 0) := by
          intro B
          by_cases hBA : B = A
          · subst hBA; simp [hN_diag B]
          · rw [hN_off A B (Ne.symm hBA)]
            by_cases hadj : (disjGraph H).Adj A.1 B.1 <;> simp [hBA, hadj]
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib]; simp
      simp_rw [hrow, Finset.sum_sub_distrib]
      congr 1; simp [k]
    linarith
  have htrN2_le : (N * N).trace ≤ (k : ℝ) + S1 / ((r : ℝ) - 1) := by
    have hNsym : ∀ A B : C.supp, N B A = N A B := by
      intro A B
      have h := congrFun (congrFun hN_herm A) B
      simpa [Matrix.conjTranspose_apply] using h
    have hfrob : (N * N).trace = ∑ A : C.supp, ∑ B : C.supp, (N A B) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
      rw [hNsym A B, sq]
    rw [hfrob]
    have hsplit : ∀ A : C.supp, ∑ B : C.supp, (N A B) ^ 2 =
        1 + ∑ B : C.supp, if (disjGraph H).Adj A.1 B.1 then dinv A ^ 2 * dinv B ^ 2 else 0 := by
      intro A
      have hterm : ∀ B : C.supp, (N A B) ^ 2 =
          (if B = A then (1 : ℝ) else 0) +
          (if (disjGraph H).Adj A.1 B.1 then dinv A ^ 2 * dinv B ^ 2 else 0) := by
        intro B
        by_cases hBA : B = A
        · subst hBA; simp [hN_diag B]
        · rw [hN_off A B (Ne.symm hBA)]
          by_cases hadj : (disjGraph H).Adj A.1 B.1
          · simp only [hBA, hadj, ↓reduceIte, zero_add]; ring
          · simp [hBA, hadj]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]; simp
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ _A : C.supp, (1 : ℝ)) = (k : ℝ) := by simp [k]
    rw [h1]
    suffices hcmp : ∑ A : C.supp, ∑ B : C.supp,
          (if (disjGraph H).Adj A.1 B.1 then dinv A ^ 2 * dinv B ^ 2 else 0) ≤ S1 / ((r : ℝ) - 1) by
      linarith
    dsimp only [S1]
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun A _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun B _ => ?_
    by_cases hadj : (disjGraph H).Adj A.1 B.1
    · simp only [hadj, ↓reduceIte]
      have hmul : (r : ℝ) - 1 ≤ Real.sqrt (dvec A) * Real.sqrt (dvec B) := by
        calc (r : ℝ) - 1 = Real.sqrt ((r : ℝ) - 1) * Real.sqrt ((r : ℝ) - 1) :=
              (Real.mul_self_sqrt (le_of_lt hrm1_pos)).symm
          _ ≤ Real.sqrt (dvec A) * Real.sqrt (dvec B) :=
              mul_le_mul (Real.sqrt_le_sqrt (hd_ge A)) (Real.sqrt_le_sqrt (hd_ge B))
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hposAB : 0 < Real.sqrt (dvec A) * Real.sqrt (dvec B) :=
        mul_pos (Real.sqrt_pos.mpr (hd_pos A)) (Real.sqrt_pos.mpr (hd_pos B))
      have hdinv_le : dinv A * dinv B ≤ 1 / ((r : ℝ) - 1) := by
        dsimp only [dinv]
        rw [← mul_inv, one_div, inv_le_inv₀ hposAB hrm1_pos]
        exact hmul
      have hnn : 0 ≤ dinv A * dinv B := mul_nonneg (le_of_lt (hdinv_pos A)) (le_of_lt (hdinv_pos B))
      have hsq_eq : dinv A ^ 2 * dinv B ^ 2 = (dinv A * dinv B) * (dinv A * dinv B) := by ring
      rw [hsq_eq]
      calc (dinv A * dinv B) * (dinv A * dinv B)
          ≤ (dinv A * dinv B) * (1 / ((r : ℝ) - 1)) := mul_le_mul_of_nonneg_left hdinv_le hnn
        _ = dinv A * dinv B / ((r : ℝ) - 1) := by ring
    · simp [hadj]
  have htrN2_k : (N * N).trace ≤ (k : ℝ) * (r : ℝ) / ((r : ℝ) - 1) := by
    have hdiv : S1 / ((r : ℝ) - 1) ≤ (k : ℝ) / ((r : ℝ) - 1) :=
      div_le_div_of_nonneg_right hS1_le (le_of_lt hrm1_pos)
    have hadd : (k : ℝ) + (k : ℝ) / ((r : ℝ) - 1) = (k : ℝ) * (r : ℝ) / ((r : ℝ) - 1) := by
      field_simp [ne_of_gt hrm1_pos]; ring
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := PosSet) (f := hN_herm.eigenvalues)
  rw [hsum_pos, hsum_sq_pos, ← hrank_eq] at hcs
  have hcs2 : (k : ℝ) ^ 2 ≤ (((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank : ℝ) * ((k : ℝ) * (r : ℝ) / ((r : ℝ) - 1)) :=
    hcs.trans (mul_le_mul_of_nonneg_left htrN2_k (Nat.cast_nonneg _))
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hrat : (k : ℝ) * ((r : ℝ) - 1) ≤ (((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank : ℝ) * (r : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hcs2 (le_of_lt hrm1_pos)
    have hrhs : (((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank : ℝ) * ((k : ℝ) * (r : ℝ) / ((r : ℝ) - 1)) * ((r : ℝ) - 1) =
        (k : ℝ) * ((((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank : ℝ) * (r : ℝ)) := by
      field_simp [ne_of_gt hrm1_pos]
    rw [hrhs] at hmul
    have hlhs : (k : ℝ) ^ 2 * ((r : ℝ) - 1) = (k : ℝ) * ((k : ℝ) * ((r : ℝ) - 1)) := by ring
    rw [hlhs] at hmul
    exact le_of_mul_le_mul_left hmul hkR_pos
  have h1 : (((k * (r - 1) : ℕ) : ℝ)) ≤ ((((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank * r : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one, Nat.cast_mul]
    exact hrat
  exact_mod_cast h1
include disjGraph in
lemma caseB_comp_rank_bound {n r : ℕ} (H : Finset (Finset (Fin n))) (hr : 2 ≤ r)
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (C : (disjGraph H).ConnectedComponent)
    (hpsd : ∀ v : C.supp → ℝ, 0 ≤ dotProduct v ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v)) :
    Fintype.card C.supp + (if Odd (Fintype.card C.supp) then 1 else 0) ≤ 2 * ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank := by
  let k : ℕ := Fintype.card C.supp
  have hnat_ineq : k * (r - 1) ≤ ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank * r :=
    caseB_comp_rank_nat_ineq disjGraph H hr hsize C hpsd
  have h12 : k ≤ 2 * ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank := by
    have h1 : r ≤ 2 * (r - 1) := by omega
    have h2 : k * r ≤ (2 * ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank) * r := by
      calc k * r ≤ k * (2 * (r - 1)) := Nat.mul_le_mul_left k h1
        _ = 2 * (k * (r - 1)) := by ring
        _ ≤ 2 * (((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank * r) := Nat.mul_le_mul_left 2 hnat_ineq
        _ = (2 * ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank) * r := by ring
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  change k + (if Odd k then 1 else 0) ≤ 2 * ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank
  by_cases hodd : Odd k
  · simp only [hodd, ↓reduceIte]
    rcases hodd with ⟨t, ht⟩
    omega
  · simp only [hodd, ↓reduceIte, add_zero]
    omega

include disjGraph in

lemma sum_comp_rank_le_sMat_rank {n : ℕ} (H : Finset (Finset (Fin n))) :
    ∑ C : (disjGraph H).ConnectedComponent, ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank ≤ ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)).rank := by
  let V := {A : Finset (Fin n) // A ∈ H}
  let Comp := (disjGraph H).ConnectedComponent
  let res : LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0))) →ₗ[ℝ]
      (∀ C : Comp, LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)))) := {
    toFun := fun x C =>
      ⟨fun e => x.1 e.1, by
        ext e
        have hrow := congrFun x.2 e.1
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
          Matrix.of_apply] at hrow ⊢
        refine Eq.trans ?_ hrow; symm
        rw [← Finset.sum_subset (Finset.filter_subset (fun B : V => B ∈ C.supp) Finset.univ)]
        · refine Finset.sum_bij (fun B hB => (⟨B, (Finset.mem_filter.mp hB).2⟩ : C.supp))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun e' _ => ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e'.1, e'.2⟩, rfl⟩)
            (fun _ _ => rfl)
        · intro B _ hB
          have hdiff : (disjGraph H).connectedComponentMk e.1 ≠ (disjGraph H).connectedComponentMk B := by
            intro hEq
            have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp e.2
            exact hB (Finset.mem_filter.mpr ⟨Finset.mem_univ B,
              (SimpleGraph.ConnectedComponent.mem_supp_iff C B).mpr (hEq.symm.trans h1)⟩)
          have hz := sMat_eq_zero_of_diff_comp disjGraph H hdiff; simp only [Matrix.of_apply] at hz; rw [hz, zero_mul]⟩
    map_add' := fun _ _ => by funext C; apply Subtype.ext; ext e; rfl
    map_smul' := fun _ _ => by funext C; apply Subtype.ext; ext e; rfl
  }
  have hres_inj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext; ext A
    let C := (disjGraph H).connectedComponentMk A
    have hC := congrFun hx C
    exact congrFun (congrArg Subtype.val hC)
      ⟨A, (SimpleGraph.ConnectedComponent.mem_supp_iff C A).mpr rfl⟩
  have hker_le : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))) ≤
      ∑ C : Comp, Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)))) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hres_inj
    rwa [Module.finrank_pi_fintype] at h1
  have hcard_split : ∑ C : Comp, Fintype.card C.supp = H.card := by
    have h1 : ∀ C : Comp, Fintype.card C.supp =
        ((Finset.univ : Finset V).filter (fun A => (disjGraph H).connectedComponentMk A = C)).card := by
      intro C
      refine Finset.card_bij (fun (e : C.supp) _ => e.1)
        (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ e.1,
          (SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp e.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun A hA => ⟨⟨A, (SimpleGraph.ConnectedComponent.mem_supp_iff C A).mpr
          (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
    simp_rw [h1]
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset Comp)) (f := (disjGraph H).connectedComponentMk)
      (fun _ _ => Finset.mem_univ _)
    have hV : (Finset.univ : Finset V).card = H.card := by simp [V]
    rw [hV] at hfib
    exact hfib.symm
  have hfn_H : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))) +
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))) = H.card := by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))
    have hdimV : Module.finrank ℝ ({A : Finset (Fin n) // A ∈ H} → ℝ) = H.card := by simp
    omega
  have hfn_sum : ∑ C : Comp, ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank +
      ∑ C : Comp, Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)))) = H.card := by
    rw [← Finset.sum_add_distrib, ← hcard_split]
    refine Finset.sum_congr rfl fun C _ => ?_
    have hfn_C := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)))
    simpa [Matrix.rank] using hfn_C
  change ∑ C : Comp, ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank ≤ Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0))))
  omega

include disjGraph hDG in

theorem caseB_bound {n r : ℕ} (H : Finset (Finset (Fin n))) (hr : 2 ≤ r)
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hall_psd : ∀ (C : (disjGraph H).ConnectedComponent) (v : C.supp → ℝ),
      0 ≤ dotProduct v ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v)) :
    H.card + (disjGraph H).oddComponents.ncard ≤ 2 * n := by
  let V := {A : Finset (Fin n) // A ∈ H}
  let Comp := (disjGraph H).ConnectedComponent
  have hsMat_psd : ∀ x : V → ℝ, 0 ≤ dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) := by
    intro x
    rw [sMat_quad_split disjGraph H x]
    exact Finset.sum_nonneg fun C _ => hall_psd C _
  have hker_sub : LinearMap.ker (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ))) ≤
      LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0))) := by
    intro x hx
    change (Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x = 0
    have hgx : ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x = 0 := hx
    have hq0 : dotProduct x (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x) = 0 := by rw [hgx, dotProduct_zero]
    rw [dotProduct_gramMat_eq disjGraph hDG H hlin x] at hq0
    have hs0 : dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) = 0 := by
      have h1 : 0 ≤ (∑ A : V, x A) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) := hsMat_psd x
      linarith
    exact psd_mulVec_eq_zero_of_quad_eq_zero (sMat_isHermitian disjGraph H) hsMat_psd hs0
  have hsMat_rank_le : ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)).rank ≤ n := by
    have hker_le := Submodule.finrank_mono hker_sub
    have hfn_S := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))
    have hfn_G := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)))
    have hG_le : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)))) ≤ n :=
      gramMat_rank_le H
    change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))) ≤ n
    omega
  have hcard_split : H.card = ∑ C : Comp, Fintype.card C.supp := by
    have h1 : ∀ C : Comp, Fintype.card C.supp =
        ((Finset.univ : Finset V).filter (fun A => (disjGraph H).connectedComponentMk A = C)).card := by
      intro C
      refine Finset.card_bij (fun (e : C.supp) _ => e.1)
        (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ e.1,
          (SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp e.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun A hA => ⟨⟨A, (SimpleGraph.ConnectedComponent.mem_supp_iff C A).mpr
          (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
    simp_rw [h1]
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset Comp)) (f := (disjGraph H).connectedComponentMk)
      (fun _ _ => Finset.mem_univ _)
    have hV : (Finset.univ : Finset V).card = H.card := by simp [V]
    rw [hV] at hfib
    exact hfib
  have hodd_split : (disjGraph H).oddComponents.ncard =
      ∑ C : Comp, if Odd (Fintype.card C.supp) then 1 else 0 := by
    have hset : (disjGraph H).oddComponents =
        ((Finset.univ.filter (fun C : Comp => Odd (Fintype.card C.supp)) : Finset Comp) : Set Comp) := by
      ext C
      simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have hnc : C.supp.ncard = Fintype.card C.supp := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      rw [hnc]
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  calc H.card + (disjGraph H).oddComponents.ncard
      = ∑ C : Comp, Fintype.card C.supp + ∑ C : Comp, (if Odd (Fintype.card C.supp) then 1 else 0) := by
          rw [hcard_split, hodd_split]
    _ = ∑ C : Comp, (Fintype.card C.supp + if Odd (Fintype.card C.supp) then 1 else 0) :=
          (Finset.sum_add_distrib).symm
    _ ≤ ∑ C : Comp, 2 * ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank :=
          Finset.sum_le_sum fun C _ => caseB_comp_rank_bound disjGraph H hr hsize C (hall_psd C)
    _ = 2 * ∑ C : Comp, ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)).rank := Nat.mul_le_mul_left 2 (sum_comp_rank_le_sMat_rank disjGraph H)
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 hsMat_rank_le

include disjGraph hDG in
lemma caseA_other_comp_posDef {n : ℕ} (H : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (Cstar : (disjGraph H).ConnectedComponent)
    (hneg : ∃ v : Cstar.supp → ℝ, dotProduct v ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) < 0) :
    ∀ C : (disjGraph H).ConnectedComponent, C ≠ Cstar →
      ∀ w : C.supp → ℝ, w ≠ 0 → 0 < dotProduct w ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ w) := by
  let V := {A : Finset (Fin n) // A ∈ H}
  let Comp := (disjGraph H).ConnectedComponent
  obtain ⟨v0, hv0⟩ := hneg
  let u0 : Cstar.supp → ℝ := fun e => |v0 e|
  have hu0_neg : dotProduct u0 ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ u0) < 0 :=
    lt_of_le_of_lt (sMatComp_quad_abs_le disjGraph H Cstar v0) hv0
  have hu0_sum_pos : 0 < ∑ e : Cstar.supp, u0 e := by
    have hne0 : ∃ e : Cstar.supp, 0 < u0 e := by
      by_contra hall; push Not at hall
      have h0 : u0 = 0 := funext fun e => le_antisymm (hall e) (abs_nonneg _)
      rw [h0, Matrix.mulVec_zero, dotProduct_zero] at hu0_neg
      linarith
    exact Finset.sum_pos' (fun e _ => abs_nonneg _) ⟨hne0.choose, Finset.mem_univ _, hne0.choose_spec⟩
  intro C hCne w hw_ne
  by_contra hle; push Not at hle
  let y : C.supp → ℝ := fun e => |w e|
  have hy_le : dotProduct y ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ y) ≤ 0 := (sMatComp_quad_abs_le disjGraph H C w).trans hle
  have hy_sum_pos : 0 < ∑ e : C.supp, y e := by
    obtain ⟨e, he⟩ : ∃ e : C.supp, w e ≠ 0 := by
      by_contra hall; push Not at hall; exact hw_ne (funext hall)
    exact Finset.sum_pos' (fun e' _ => abs_nonneg _) ⟨e, Finset.mem_univ _, abs_pos.mpr he⟩
  let su : ℝ := ∑ e : Cstar.supp, u0 e
  let sy : ℝ := ∑ e : C.supp, y e
  let z : V → ℝ := fun A =>
    if h1 : A ∈ Cstar.supp then sy * u0 ⟨A, h1⟩
    else if h2 : A ∈ C.supp then -(su * y ⟨A, h2⟩)
    else 0
  have hdisj_CC : ∀ A : V, A ∈ Cstar.supp → A ∉ C.supp := by
    intro A h1 h2
    exact hCne (((SimpleGraph.ConnectedComponent.mem_supp_iff C A).mp h2).symm.trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar A).mp h1))
  have hsum_fiber : ∀ (D : Comp) (f : V → ℝ),
      ∑ A ∈ Finset.univ.filter (fun A : V => (disjGraph H).connectedComponentMk A = D), f A =
        ∑ e : D.supp, f e.1 := by
    intro D f
    refine Finset.sum_bij (fun A hA => (⟨A, (SimpleGraph.ConnectedComponent.mem_supp_iff D A).mpr
      (Finset.mem_filter.mp hA).2⟩ : D.supp))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e.1,
        (SimpleGraph.ConnectedComponent.mem_supp_iff D e.1).mp e.2⟩, rfl⟩)
      (fun _ _ => rfl)
  have hz_sum : ∑ A : V, z A = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := (disjGraph H).connectedComponentMk)
      (fun _ _ => Finset.mem_univ _)]
    rw [← Finset.sum_subset (Finset.subset_univ ({Cstar, C} : Finset Comp))]
    · rw [Finset.sum_pair hCne.symm, hsum_fiber Cstar z, hsum_fiber C z]
      have h1 : ∑ e : Cstar.supp, z e.1 = sy * su := by
        have hze : ∀ e : Cstar.supp, z e.1 = sy * u0 e := fun e => dif_pos e.2
        simp_rw [hze]; rw [← Finset.mul_sum]
      have h2 : ∑ e : C.supp, z e.1 = -(su * sy) := by
        have hze : ∀ e : C.supp, z e.1 = -(su * y e) := fun e => by
          have hnot : e.1 ∉ Cstar.supp := fun h => hdisj_CC e.1 h e.2
          dsimp only [z]; rw [dif_neg hnot, dif_pos e.2]
        simp_rw [hze]; rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [h1, h2]; ring
    · intro D _ hD
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hD
      rw [hsum_fiber D z]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hAD := (SimpleGraph.ConnectedComponent.mem_supp_iff D e.1).mp e.2
      have h1' : e.1 ∉ Cstar.supp := fun h => hD.1 (hAD.symm.trans ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar e.1).mp h))
      have h2' : e.1 ∉ C.supp := fun h => hD.2 (hAD.symm.trans ((SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp h))
      dsimp only [z]; rw [dif_neg h1', dif_neg h2']
  have hz_quad : dotProduct z ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ z) < 0 := by
    rw [sMat_quad_split disjGraph H z]
    rw [← Finset.sum_subset (Finset.subset_univ ({Cstar, C} : Finset Comp))]
    · rw [Finset.sum_pair hCne.symm]
      have hz1 : (fun e : Cstar.supp => z e.1) = sy • u0 := funext fun e => dif_pos e.2
      have hz2 : (fun e : C.supp => z e.1) = (-su) • y := funext fun e => by
        have hnot : e.1 ∉ Cstar.supp := fun h => hdisj_CC e.1 h e.2
        dsimp only [z]; rw [dif_neg hnot, dif_pos e.2]; simp
      rw [hz1, hz2, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hterm1 : sy * (sy * dotProduct u0 ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ u0)) < 0 :=
        mul_neg_of_pos_of_neg hy_sum_pos (mul_neg_of_pos_of_neg hy_sum_pos hu0_neg)
      have hterm2 : (-su) * ((-su) * dotProduct y ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ y)) ≤ 0 := by
        have : (-su) * ((-su) * dotProduct y ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ y)) =
            su ^ 2 * dotProduct y ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ y) := by ring
        rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hy_le
      linarith
    · intro D _ hD
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hD
      have hzD : (fun e : D.supp => z e.1) = 0 := funext fun e => by
        have hAD := (SimpleGraph.ConnectedComponent.mem_supp_iff D e.1).mp e.2
        have h1' : e.1 ∉ Cstar.supp := fun h => hD.1 (hAD.symm.trans ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar e.1).mp h))
        have h2' : e.1 ∉ C.supp := fun h => hD.2 (hAD.symm.trans ((SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp h))
        dsimp only [z]; rw [dif_neg h1', dif_neg h2']; rfl
      rw [hzD, Matrix.mulVec_zero, dotProduct_zero]
  have hge0 := gramMat_psd H z
  rw [dotProduct_gramMat_eq disjGraph hDG H hlin z, hz_sum] at hge0
  linarith
include disjGraph hDG in
lemma caseA_rank_bound {n : ℕ} (H : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (Cstar : (disjGraph H).ConnectedComponent)
    (hother_pos : ∀ C : (disjGraph H).ConnectedComponent, C ≠ Cstar →
      ∀ w : C.supp → ℝ, w ≠ 0 → 0 < dotProduct w ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ w)) :
    ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank + (H.card - Fintype.card Cstar.supp) ≤ n + 1 := by
  let V := {A : Finset (Fin n) // A ∈ H}
  let k : ℕ := Fintype.card Cstar.supp
  have hk_le : k ≤ H.card := by
    have h1 : k = (Finset.univ.filter (fun A : V => A ∈ Cstar.supp)).card := by
      refine Finset.card_bij (fun (e : Cstar.supp) _ => e.1)
        (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
    rw [h1]
    calc (Finset.univ.filter (fun A : V => A ∈ Cstar.supp)).card
        ≤ (Finset.univ : Finset V).card := Finset.card_filter_le _ _
      _ = H.card := by simp [V]
  have hker_zero_out : ∀ x : V → ℝ, (Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x = 0 → ∀ A : V, A ∉ Cstar.supp → x A = 0 := by
    intro x hx A hA
    let C := (disjGraph H).connectedComponentMk A
    have hCne : C ≠ Cstar := fun hEq => hA ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar A).mpr hEq)
    have hCx : (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (fun e : C.supp => x e.1) = 0 := by
      ext e
      have hrow := congrFun hx e.1
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.of_apply] at hrow ⊢
      refine Eq.trans ?_ hrow; symm
      rw [← Finset.sum_subset (Finset.filter_subset (fun B : V => B ∈ C.supp) Finset.univ)]
      · refine Finset.sum_bij (fun B hB => (⟨B, (Finset.mem_filter.mp hB).2⟩ : C.supp))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun e' _ => ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e'.1, e'.2⟩, rfl⟩)
          (fun _ _ => rfl)
      · intro B _ hB
        have hdiff : (disjGraph H).connectedComponentMk e.1 ≠ (disjGraph H).connectedComponentMk B := by
          intro hEq
          have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp e.2
          exact hB (Finset.mem_filter.mpr ⟨Finset.mem_univ B,
            (SimpleGraph.ConnectedComponent.mem_supp_iff C B).mpr (hEq.symm.trans h1)⟩)
        have hz := sMat_eq_zero_of_diff_comp disjGraph H hdiff; simp only [Matrix.of_apply] at hz; rw [hz, zero_mul]
    have hzero : (fun e : C.supp => x e.1) = 0 := by
      by_contra hne
      have hpos := hother_pos C hCne (fun e : C.supp => x e.1) hne
      rw [hCx, dotProduct_zero] at hpos
      linarith
    exact congrFun hzero ⟨A, (SimpleGraph.ConnectedComponent.mem_supp_iff C A).mpr rfl⟩
  let res : LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0))) →ₗ[ℝ]
      LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0))) := {
    toFun := fun x => ⟨fun e => x.1 e.1, by
      ext e
      have hrow := congrFun x.2 e.1
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.of_apply] at hrow ⊢
      refine Eq.trans ?_ hrow; symm
      rw [← Finset.sum_subset (Finset.filter_subset (fun B : V => B ∈ Cstar.supp) Finset.univ)]
      · refine Finset.sum_bij (fun B hB => (⟨B, (Finset.mem_filter.mp hB).2⟩ : Cstar.supp))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun e' _ => ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e'.1, e'.2⟩, rfl⟩)
          (fun _ _ => rfl)
      · intro B _ hB
        have hdiff : (disjGraph H).connectedComponentMk e.1 ≠ (disjGraph H).connectedComponentMk B := by
          intro hEq
          have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar e.1).mp e.2
          exact hB (Finset.mem_filter.mpr ⟨Finset.mem_univ B,
            (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar B).mpr (hEq.symm.trans h1)⟩)
        have hz := sMat_eq_zero_of_diff_comp disjGraph H hdiff; simp only [Matrix.of_apply] at hz; rw [hz, zero_mul]⟩
    map_add' := fun _ _ => by ext e; rfl
    map_smul' := fun _ _ => by ext e; rfl
  }
  have hres_inj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext; ext A
    by_cases hA : A ∈ Cstar.supp
    · exact congrFun (congrArg Subtype.val hx) ⟨A, hA⟩
    · exact hker_zero_out x.1 x.2 A hA
  have hker_le : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))) ≤
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)))) :=
    LinearMap.finrank_le_finrank_of_injective hres_inj
  have hfn_H := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))
  have hfn_C := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)))
  have hdimV : Module.finrank ℝ (V → ℝ) = H.card := by simp [V]
  have hdimC : Module.finrank ℝ (Cstar.supp → ℝ) = k := by simp [k]
  rw [hdimV] at hfn_H
  rw [hdimC] at hfn_C
  have hrank_S_le : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))) ≤ n + 1 := by
    let S_rg : Submodule ℝ ({A // A ∈ H} → ℝ) := LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))
    let G_rg : Submodule ℝ ({A // A ∈ H} → ℝ) := LinearMap.range (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)))
    let J_rg : Submodule ℝ ({A // A ∈ H} → ℝ) := LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (_ _ : {A // A ∈ H}) => (1 : ℝ))))
    have hsEq : Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)) =
        Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)) - Matrix.mulVecLin ((Matrix.of fun (_ _ : {A // A ∈ H}) => (1 : ℝ))) := by
      refine LinearMap.ext fun x => funext fun A => ?_
      have h := congrFun (congrArg (fun M => M *ᵥ x) (gramMat_eq_allOnes_add_sMat disjGraph hDG H hlin)) A
      simp only [Matrix.add_mulVec, Pi.add_apply] at h
      simp only [LinearMap.sub_apply, Matrix.mulVecLin_apply, Pi.sub_apply]
      linarith
    have hsub : S_rg ≤ G_rg ⊔ J_rg := by
      rintro _ ⟨x, rfl⟩
      rw [hsEq, LinearMap.sub_apply]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right ⟨x, rfl⟩)
    have hrg_G : Module.finrank ℝ G_rg ≤ n := gramMat_rank_le H
    have hrg_J : Module.finrank ℝ J_rg ≤ 1 := by
      let f1 : ℝ →ₗ[ℝ] ({A // A ∈ H} → ℝ) := {
        toFun := fun c _ => c
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
      }
      have hle1 : J_rg ≤ LinearMap.range f1 := by
        rintro _ ⟨x, rfl⟩
        refine ⟨∑ B : {A // A ∈ H}, x B, ?_⟩
        ext A; simp [f1, Matrix.mulVec, dotProduct]
      calc Module.finrank ℝ J_rg
          ≤ Module.finrank ℝ (LinearMap.range f1) := Submodule.finrank_mono hle1
        _ ≤ Module.finrank ℝ ℝ := LinearMap.finrank_range_le f1
        _ = 1 := Module.finrank_self ℝ
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq G_rg J_rg
    have hmono : Module.finrank ℝ S_rg ≤ Module.finrank ℝ (G_rg ⊔ J_rg : Submodule ℝ ({A // A ∈ H} → ℝ)) :=
      Submodule.finrank_mono hsub
    change Module.finrank ℝ S_rg ≤ n + 1
    omega
  change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)))) + (H.card - k) ≤ n + 1
  omega

include disjGraph hDG in

lemma adj_card_mul_ge_outside {n : ℕ} (H : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (Cstar : (disjGraph H).ConnectedComponent)
    {A B : Cstar.supp} (hadj : (disjGraph H).Adj A.1 B.1) :
    H.card - Fintype.card Cstar.supp ≤ A.1.1.card * B.1.1.card := by
  let V := {X : Finset (Fin n) // X ∈ H}
  let Rfin : Finset V := Finset.univ.filter (fun E : V => E ∉ Cstar.supp)
  have hRcard : Rfin.card = H.card - Fintype.card Cstar.supp := by
    have hCfin : (Finset.univ.filter (fun E : V => E ∈ Cstar.supp)).card = Fintype.card Cstar.supp := by
      refine Finset.card_bij (fun E hE => (⟨E, (Finset.mem_filter.mp hE).2⟩ : Cstar.supp))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩, rfl⟩)
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun E : V => E ∈ Cstar.supp)
    have hV : (Finset.univ : Finset V).card = H.card := by simp [V]
    rw [hCfin, hV] at hpart
    have hR_eq : (Finset.univ.filter (fun E : V => ¬ E ∈ Cstar.supp)).card = Rfin.card := rfl
    rw [hR_eq] at hpart
    omega
  rw [← hRcard]
  have hmeet : ∀ E ∈ Rfin, (E.1 ∩ A.1.1).Nonempty ∧ (E.1 ∩ B.1.1).Nonempty := by
    intro E hE
    have hEnot : E ∉ Cstar.supp := (Finset.mem_filter.mp hE).2
    have hnot_adj : ∀ X : Cstar.supp, (E.1 ∩ X.1.1).Nonempty := by
      intro X
      have hne : E ≠ X.1 := fun h => hEnot (h ▸ X.2)
      have hnadj : ¬ (disjGraph H).Adj E X.1 := by
        intro h
        have hr1 := SimpleGraph.ConnectedComponent.eq.mpr h.reachable
        have hr2 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar X.1).mp X.2
        exact hEnot ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar E).mpr (hr1.trans hr2))
      by_contra hnot
      have hdisj : Disjoint E.1 X.1.1 :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
      exact hnadj ((hDG H _ _).mpr ⟨hne, hdisj⟩)
    exact ⟨hnot_adj A, hnot_adj B⟩
  have hpair : ∀ E ∈ Rfin, ∃ p : Fin n × Fin n, p ∈ A.1.1 ×ˢ B.1.1 ∧ p.1 ∈ E.1 ∧ p.2 ∈ E.1 := by
    intro E hE
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hmeet E hE
    exact ⟨(a, b), Finset.mem_product.mpr ⟨(Finset.mem_inter.mp ha).2, (Finset.mem_inter.mp hb).2⟩,
      (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp hb).1⟩
  by_cases hR0 : Rfin.card = 0
  · omega
  · obtain ⟨E0, hE0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hR0)
    obtain ⟨p0, hp0, _, _⟩ := hpair E0 hE0
    let phi : V → Fin n × Fin n := fun E => if h : E ∈ Rfin then (hpair E h).choose else p0
    have hle : Rfin.card ≤ (A.1.1 ×ˢ B.1.1).card := by
      refine Finset.card_le_card_of_injOn phi ?_ ?_
      · intro E hE
        simp only [Finset.mem_coe] at hE ⊢
        simp only [phi, dif_pos hE]
        exact (hpair E hE).choose_spec.1
      · intro E₁ hE₁ E₂ hE₂ hEq
        simp only [Finset.mem_coe] at hE₁ hE₂
        simp only [phi, dif_pos hE₁, dif_pos hE₂] at hEq
        set p₁ := (hpair E₁ hE₁).choose
        have hp₁ := (hpair E₁ hE₁).choose_spec
        have hp₂ := (hpair E₂ hE₂).choose_spec
        rw [← hEq] at hp₂
        have hne12 : p₁.1 ≠ p₁.2 := by
          intro heq
          have ha : p₁.1 ∈ A.1.1 := (Finset.mem_product.mp hp₁.1).1
          have hb : p₁.1 ∈ B.1.1 := heq ▸ (Finset.mem_product.mp hp₁.1).2
          exact Finset.disjoint_left.mp ((hDG H _ _).mp hadj).2 ha hb
        by_contra hEne
        have hval_ne : E₁.1 ≠ E₂.1 := fun h => hEne (Subtype.ext h)
        have hsub : ({p₁.1, p₁.2} : Finset (Fin n)) ⊆ E₁.1 ∩ E₂.1 := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hp₁.2.1, hp₂.2.1⟩
          · exact Finset.mem_inter.mpr ⟨hp₁.2.2, hp₂.2.2⟩
        have h2 : 2 ≤ (E₁.1 ∩ E₂.1).card := by
          have hp2 : ({p₁.1, p₁.2} : Finset (Fin n)).card = 2 := Finset.card_pair hne12
          exact hp2 ▸ Finset.card_le_card hsub
        have := hlin E₁.1 E₁.2 E₂.1 E₂.2 hval_ne
        omega
    simpa [Finset.card_product] using hle

private lemma spectral_cts_algebra_rho (k p rho eta X : ℝ) (hrho : 0 < rho) (hk : 0 < k) (hp : 0 < p)
    (hcs : (k + eta) ^ 2 ≤ p * (k + X / rho ^ 2 - eta ^ 2))
    (hX : X ≤ k * rho + k * (rho * eta)) :
    4 * rho * (rho + 1) * (k - p - 1) ≤ k * p := by
  have hrho_ne : rho ≠ 0 := ne_of_gt hrho
  let mu : ℝ := rho * eta
  have hmain : (k * rho + mu) ^ 2 ≤ p * (k * rho ^ 2 + X - mu ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hcs (sq_nonneg rho)
    have hlhs : rho ^ 2 * (k + eta) ^ 2 = (k * rho + mu) ^ 2 := by dsimp only [mu]; ring
    have hrhs : rho ^ 2 * (p * (k + X / rho ^ 2 - eta ^ 2)) =
        p * (k * rho ^ 2 + X - mu ^ 2) := by
      dsimp only [mu]; field_simp [hrho_ne]
    rwa [hlhs, hrhs] at h1
  have hchain : (k * rho + mu) ^ 2 ≤ p * (k * rho ^ 2 + (k * rho + k * mu) - mu ^ 2) :=
    hmain.trans (mul_le_mul_of_nonneg_left (by dsimp only [mu]; linarith) (le_of_lt hp))
  have hcts :
      (2 * (p + 1) * mu - k * (p - 2 * rho)) ^ 2 +
      k * p * (4 * rho * (rho + 1) * (k - p - 1) - k * p) =
      4 * (p + 1) * ((k * rho + mu) ^ 2 -
        p * (k * rho ^ 2 + (k * rho + k * mu) - mu ^ 2)) := by ring
  have hsq_nn : 0 ≤ (2 * (p + 1) * mu - k * (p - 2 * rho)) ^ 2 := sq_nonneg _
  have hrhs_le0 : 4 * (p + 1) * ((k * rho + mu) ^ 2 -
      p * (k * rho ^ 2 + (k * rho + k * mu) - mu ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hprod_le0 : k * p * (4 * rho * (rho + 1) * (k - p - 1) - k * p) ≤ 0 := by linarith
  by_contra hgt; push Not at hgt
  have : 0 < k * p * (4 * rho * (rho + 1) * (k - p - 1) - k * p) :=
    mul_pos (mul_pos hk hp) (by linarith)
  linarith

include disjGraph hDG in

lemma caseA_spectral_ineq_rho {n r : ℕ} (H : Finset (Finset (Fin n))) (hr : 2 ≤ r)
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (Cstar : (disjGraph H).ConnectedComponent)
    (hneg : ∃ v : Cstar.supp → ℝ, dotProduct v ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) < 0)
    (rho : ℝ) (hrho_pos : 0 < rho)
    (hrho_edge : ∀ A B : Cstar.supp, (disjGraph H).Adj A.1 B.1 →
      rho ^ 2 ≤ ((A.1.1.card : ℝ) - 1) * ((B.1.1.card : ℝ) - 1)) :
    let k := Fintype.card Cstar.supp
    let Rcard := H.card - k
    Rcard < n ∧
      4 * rho * (rho + 1) * ((k : ℝ) - ((n : ℝ) - (Rcard : ℝ)) - 1) ≤
        (k : ℝ) * ((n : ℝ) - (Rcard : ℝ)) ∧
      rho ^ 2 * (k : ℝ) * ((k : ℝ) - ((n : ℝ) - (Rcard : ℝ))) <
        (∑ A : Cstar.supp, ∑ B : Cstar.supp,
          if (disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0) * ((n : ℝ) - (Rcard : ℝ)) := by
  let V := {A : Finset (Fin n) // A ∈ H}
  let k : ℕ := Fintype.card Cstar.supp
  let Rcard : ℕ := H.card - k
  have hother_pos := caseA_other_comp_posDef disjGraph hDG H hlin Cstar hneg
  have hrank_Scomp_le : ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank + Rcard ≤ n + 1 :=
    caseA_rank_bound disjGraph hDG H hlin Cstar hother_pos
  let dvec : Cstar.supp → ℝ := fun e => (e.1.1.card : ℝ) - 1
  have hd_pos : ∀ e : Cstar.supp, 0 < dvec e := by
    intro e
    have hr3 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hge : (r : ℝ) ≤ (e.1.1.card : ℝ) := by exact_mod_cast hsize e.1.1 e.1.2
    dsimp only [dvec]; linarith
  let dinv : Cstar.supp → ℝ := fun e => (Real.sqrt (dvec e))⁻¹
  have hdinv_pos : ∀ e : Cstar.supp, 0 < dinv e := fun e => inv_pos.mpr (Real.sqrt_pos.mpr (hd_pos e))
  let Dinv : Matrix Cstar.supp Cstar.supp ℝ := Matrix.diagonal dinv
  let N : Matrix Cstar.supp Cstar.supp ℝ := Dinv * (Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv
  have hN_apply : ∀ A B : Cstar.supp, N A B = dinv A * (Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) A B * dinv B := by
    intro A B; simp [N, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hN_diag : ∀ A : Cstar.supp, N A A = 1 := by
    intro A
    rw [hN_apply]
    have hdiagS : (Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) A A = dvec A := by simp [dvec]
    rw [hdiagS]
    have hne : Real.sqrt (dvec A) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hd_pos A))
    have hsq : Real.sqrt (dvec A) * Real.sqrt (dvec A) = dvec A := Real.mul_self_sqrt (le_of_lt (hd_pos A))
    calc (Real.sqrt (dvec A))⁻¹ * dvec A * (Real.sqrt (dvec A))⁻¹
        = (Real.sqrt (dvec A))⁻¹ * (Real.sqrt (dvec A) * Real.sqrt (dvec A)) * (Real.sqrt (dvec A))⁻¹ := by
            rw [hsq]
      _ = ((Real.sqrt (dvec A))⁻¹ * Real.sqrt (dvec A)) * (Real.sqrt (dvec A) * (Real.sqrt (dvec A))⁻¹) := by
            ring
      _ = 1 := by rw [inv_mul_cancel₀ hne, mul_inv_cancel₀ hne, one_mul]
  have hN_off : ∀ A B : Cstar.supp, A ≠ B →
      N A B = if (disjGraph H).Adj A.1 B.1 then -(dinv A * dinv B) else 0 := by
    intro A B hne
    rw [hN_apply]
    have hne1 : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    simp only [Matrix.of_apply, hne1, ↓reduceIte]
    by_cases hadj : (disjGraph H).Adj A.1 B.1
    · simp only [hadj, ↓reduceIte]; ring
    · simp [hadj]
  have hN_herm : N.IsHermitian := by
    ext A B
    simp only [Matrix.conjTranspose_apply, star_trivial, hN_apply]
    have hS : (Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) B A = (Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) A B := by
      have h := congrFun (congrFun (sMatComp_isHermitian disjGraph H Cstar) A) B
      simpa [Matrix.conjTranspose_apply] using h
    rw [hS]; ring
  have hN_rank : N.rank = ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank := by
    let Dpos : Matrix Cstar.supp Cstar.supp ℝ := Matrix.diagonal (fun e => Real.sqrt (dvec e))
    have hDmul : Dinv * Dpos = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext A B
      by_cases hAB : A = B
      · subst hAB; simp [dinv, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hd_pos A)))]
      · simp [hAB]
    have hDmul' : Dpos * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext A B
      by_cases hAB : A = B
      · subst hAB; simp [dinv, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hd_pos A)))]
      · simp [hAB]
    have hle1 : N.rank ≤ ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank := by
      have hNdef : N = Dinv * ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv) := Matrix.mul_assoc _ _ _
      rw [hNdef]
      exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
    have hle2 : ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank ≤ N.rank := by
      have hrec : Dpos * (N * Dpos) = (Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) := by
        calc Dpos * (N * Dpos)
            = (Dpos * Dinv) * (Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * (Dinv * Dpos) := by
                dsimp only [N]; simp only [Matrix.mul_assoc]
          _ = (Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) := by rw [hDmul', hDmul, Matrix.one_mul, Matrix.mul_one]
      rw [← hrec]
      exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
    exact le_antisymm hle1 hle2
  obtain ⟨hquad_N, htrN2⟩ := hermitian_spectral_identities hN_herm
  obtain ⟨v0, hv0⟩ := hneg
  have hex_neg : ∃ i₀ : Cstar.supp, hN_herm.eigenvalues i₀ < 0 := by
    by_contra hall; push Not at hall
    let x0 : Cstar.supp → ℝ := fun e => Real.sqrt (dvec e) * v0 e
    have hDinv_x0 : Dinv *ᵥ x0 = v0 := by
      ext e; simp only [Dinv, Matrix.mulVec_diagonal, dinv, x0]
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hd_pos e))), one_mul]
    have hquad_neg : dotProduct x0 (N *ᵥ x0) < 0 := by
      have hNmul : N *ᵥ x0 = Dinv *ᵥ ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v0) := by
        calc N *ᵥ x0 = (Dinv * ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv)) *ᵥ x0 := by dsimp only [N]; rw [Matrix.mul_assoc]
          _ = Dinv *ᵥ (((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv) *ᵥ x0) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = Dinv *ᵥ ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v0) := by rw [← Matrix.mulVec_mulVec, hDinv_x0]
      have hxv : x0 ᵥ* Dinv = v0 := by
        rw [← Matrix.mulVec_transpose, Matrix.diagonal_transpose]; exact hDinv_x0
      calc dotProduct x0 (N *ᵥ x0)
          = dotProduct x0 (Dinv *ᵥ ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v0)) := by rw [hNmul]
        _ = dotProduct (x0 ᵥ* Dinv) ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v0) := Matrix.dotProduct_mulVec x0 Dinv _
        _ = dotProduct v0 ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v0) := by rw [hxv]
        _ < 0 := hv0
    have hquad_nn : 0 ≤ dotProduct x0 (N *ᵥ x0) := by
      rw [(hquad_N x0).2]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hall i) (sq_nonneg _)
    linarith
  obtain ⟨i₀, hi₀_neg⟩ := hex_neg
  have hN_rank1_psd : ∀ x : Cstar.supp → ℝ, 0 ≤ (dotProduct dinv x) ^ 2 + dotProduct x (N *ᵥ x) := by
    intro x
    let w : V → ℝ := fun A => if h : A ∈ Cstar.supp then dinv ⟨A, h⟩ * x ⟨A, h⟩ else 0
    have hw_sum : ∑ A : V, w A = dotProduct dinv x := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun A : V => A ∈ Cstar.supp) Finset.univ)]
      · refine Finset.sum_bij (fun A hA => (⟨A, (Finset.mem_filter.mp hA).2⟩ : Cstar.supp))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩, rfl⟩)
          (fun A hA => dif_pos (Finset.mem_filter.mp hA).2)
      · intro A _ hA
        have hnot : A ∉ Cstar.supp := fun h => hA (Finset.mem_filter.mpr ⟨Finset.mem_univ A, h⟩)
        exact dif_neg hnot
    have hw_quad : dotProduct w ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ w) = dotProduct x (N *ᵥ x) := by
      rw [sMat_quad_split disjGraph H w, Finset.sum_eq_single Cstar]
      · have hwC : (fun e : Cstar.supp => w e.1) = Dinv *ᵥ x := funext fun e => by
          dsimp only [w]; rw [dif_pos e.2]; simp [Dinv, Matrix.mulVec_diagonal]
        have hxv : x ᵥ* Dinv = Dinv *ᵥ x := by
          rw [← Matrix.mulVec_transpose, Matrix.diagonal_transpose]
        have hNmul : N *ᵥ x = Dinv *ᵥ ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x)) := by
          calc N *ᵥ x = (Dinv * ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv)) *ᵥ x := by dsimp only [N]; rw [Matrix.mul_assoc]
            _ = Dinv *ᵥ (((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv) *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = Dinv *ᵥ ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x)) := by rw [← Matrix.mulVec_mulVec]
        calc dotProduct (fun e : Cstar.supp => w e.1) ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (fun e : Cstar.supp => w e.1))
            = dotProduct (Dinv *ᵥ x) ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x)) := by rw [hwC]
          _ = dotProduct (x ᵥ* Dinv) ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x)) := by rw [hxv]
          _ = dotProduct x (Dinv *ᵥ ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x))) := (Matrix.dotProduct_mulVec x Dinv _).symm
          _ = dotProduct x (N *ᵥ x) := by rw [hNmul]
      · intro C _ hCne
        have hw0 : (fun e : C.supp => w e.1) = 0 := funext fun e => by
          have hnot : e.1 ∉ Cstar.supp := fun h1 =>
            hCne (((SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp e.2).symm.trans
              ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar e.1).mp h1))
          exact dif_neg hnot
        rw [hw0, Matrix.mulVec_zero, dotProduct_zero]
      · intro h; exact absurd (Finset.mem_univ Cstar) h
    have hge := gramMat_psd H w
    rw [dotProduct_gramMat_eq disjGraph hDG H hlin w, hw_sum, hw_quad] at hge
    exact hge
  have hall_other_nn : ∀ i : Cstar.supp, i ≠ i₀ → 0 ≤ hN_herm.eigenvalues i := by
    intro i₁ hi₁ne
    by_contra hi₁_neg; push Not at hi₁_neg
    let e0 : Cstar.supp → ℝ := ⇑(hN_herm.eigenvectorBasis i₀)
    let e1 : Cstar.supp → ℝ := ⇑(hN_herm.eigenvectorBasis i₁)
    have hNe0 : N *ᵥ e0 = hN_herm.eigenvalues i₀ • e0 := hN_herm.mulVec_eigenvectorBasis i₀
    have hNe1 : N *ᵥ e1 = hN_herm.eigenvalues i₁ • e1 := hN_herm.mulVec_eigenvectorBasis i₁
    have he00 : dotProduct e0 e0 = 1 := by simpa using hermitian_eigenvector_orthonormal hN_herm i₀ i₀
    have he11 : dotProduct e1 e1 = 1 := by simpa using hermitian_eigenvector_orthonormal hN_herm i₁ i₁
    have he01 : dotProduct e0 e1 = 0 := by simpa [hi₁ne.symm] using hermitian_eigenvector_orthonormal hN_herm i₀ i₁
    have he10 : dotProduct e1 e0 = 0 := by rw [dotProduct_comm]; exact he01
    by_cases hc0 : dotProduct dinv e0 = 0
    · have hge := hN_rank1_psd e0
      rw [hc0, hNe0, dotProduct_smul, he00, smul_eq_mul] at hge
      linarith
    · let c0 := dotProduct dinv e0
      let c1 := dotProduct dinv e1
      let x : Cstar.supp → ℝ := c1 • e0 - c0 • e1
      have hax : dotProduct dinv x = 0 := by
        simp only [x, dotProduct_sub, dotProduct_smul, smul_eq_mul]; dsimp only [c0, c1]; ring
      have hNx : dotProduct x (N *ᵥ x) =
          c1 ^ 2 * hN_herm.eigenvalues i₀ + c0 ^ 2 * hN_herm.eigenvalues i₁ := by
        simp only [x, Matrix.mulVec_sub, Matrix.mulVec_smul, hNe0, hNe1,
          sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          he00, he11, he01, he10]
        ring
      have hge := hN_rank1_psd x
      rw [hax, hNx] at hge
      have h1 : c1 ^ 2 * hN_herm.eigenvalues i₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_lt hi₀_neg)
      have h2 : c0 ^ 2 * hN_herm.eigenvalues i₁ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc0) hi₁_neg
      linarith
  let PosSet : Finset Cstar.supp := Finset.univ.filter (fun i => 0 < hN_herm.eigenvalues i)
  let qpos : ℕ := PosSet.card
  have htrN_eq_k : N.trace = (k : ℝ) := by
    simp only [Matrix.trace, Matrix.diag, hN_diag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, k]
  have hrank_eq : N.rank = 1 + qpos := by
    rw [hN_herm.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    have hsplit : Finset.univ.filter (fun i : Cstar.supp => hN_herm.eigenvalues i ≠ 0) =
        insert i₀ PosSet := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, PosSet]
      constructor
      · intro hne
        by_cases hi : i = i₀
        · exact Or.inl hi
        · exact Or.inr (lt_of_le_of_ne (hall_other_nn i hi) (Ne.symm hne))
      · rintro (rfl | hpos)
        · exact ne_of_lt hi₀_neg
        · exact ne_of_gt hpos
    have hi₀_not : i₀ ∉ PosSet := by simp [PosSet]; linarith
    rw [hsplit, Finset.card_insert_of_notMem hi₀_not]
    omega
  have hqpos_pos : 1 ≤ qpos := by
    by_contra h0
    have hq0 : qpos = 0 := by omega
    have hPemp : PosSet = ∅ := Finset.card_eq_zero.mp hq0
    have hall_le0 : ∀ i : Cstar.supp, hN_herm.eigenvalues i ≤ 0 := by
      intro i; by_contra hgt; push Not at hgt
      have : i ∈ PosSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
      rw [hPemp] at this; exact Finset.notMem_empty i this
    have htr_le : N.trace ≤ 0 := by
      rw [hN_herm.trace_eq_sum_eigenvalues]
      exact Finset.sum_nonpos fun i _ => hall_le0 i
    have hk_pos : 0 < k := by
      obtain ⟨x, hx⟩ := Cstar.nonempty_supp
      exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    linarith
  have hqpos_add_R : qpos + Rcard ≤ n := by omega
  have hRlt : Rcard < n := by omega
  let eta : ℝ := -(hN_herm.eigenvalues i₀)
  have hrho_ne : rho ≠ 0 := ne_of_gt hrho_pos
  let X : ℝ := ∑ A : Cstar.supp, ∑ B : Cstar.supp,
    if (disjGraph H).Adj A.1 B.1 then rho ^ 2 * (dinv A ^ 2 * dinv B ^ 2) else 0
  have hsum_pos_eig : ∑ i ∈ PosSet, hN_herm.eigenvalues i = (k : ℝ) + eta := by
    have htr2 : (k : ℝ) = ∑ i : Cstar.supp, hN_herm.eigenvalues i := by
      have h := hN_herm.trace_eq_sum_eigenvalues
      simpa [htrN_eq_k] using h
    have hsum_eq : ∑ i : Cstar.supp, hN_herm.eigenvalues i =
        hN_herm.eigenvalues i₀ + ∑ i ∈ PosSet, hN_herm.eigenvalues i := by
      rw [← Finset.sum_subset (Finset.subset_univ (insert i₀ PosSet))]
      · have hi₀_not : i₀ ∉ PosSet := by simp [PosSet]; linarith
        exact Finset.sum_insert hi₀_not
      · intro i _ hi_not
        simp only [Finset.mem_insert, PosSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hi_not
        exact le_antisymm hi_not.2 (hall_other_nn i hi_not.1)
    rw [hsum_eq] at htr2
    dsimp only [eta]; linarith
  have hsum_sq_eig : (N * N).trace = eta ^ 2 + ∑ i ∈ PosSet, (hN_herm.eigenvalues i) ^ 2 := by
    rw [htrN2, ← Finset.sum_subset (Finset.subset_univ (insert i₀ PosSet))]
    · have hi₀_not : i₀ ∉ PosSet := by simp [PosSet]; linarith
      rw [Finset.sum_insert hi₀_not]; dsimp only [eta]; ring
    · intro i _ hi_not
      simp only [Finset.mem_insert, PosSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hi_not
      have h0 : hN_herm.eigenvalues i = 0 := le_antisymm hi_not.2 (hall_other_nn i hi_not.1)
      rw [h0]; norm_num
  have htrN2_X : (N * N).trace = (k : ℝ) + X / rho ^ 2 := by
    have hNsym : ∀ A B : Cstar.supp, N B A = N A B := by
      intro A B
      have h := congrFun (congrFun hN_herm A) B
      simpa [Matrix.conjTranspose_apply] using h
    have hfrob : (N * N).trace = ∑ A : Cstar.supp, ∑ B : Cstar.supp, (N A B) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
      rw [hNsym A B, sq]
    rw [hfrob]
    have hsplit : ∀ A : Cstar.supp, ∑ B : Cstar.supp, (N A B) ^ 2 =
        1 + ∑ B : Cstar.supp, if (disjGraph H).Adj A.1 B.1 then dinv A ^ 2 * dinv B ^ 2 else 0 := by
      intro A
      have hterm : ∀ B : Cstar.supp, (N A B) ^ 2 =
          (if B = A then (1 : ℝ) else 0) +
          (if (disjGraph H).Adj A.1 B.1 then dinv A ^ 2 * dinv B ^ 2 else 0) := by
        intro B
        by_cases hBA : B = A
        · subst hBA; simp [hN_diag B]
        · rw [hN_off A B (Ne.symm hBA)]
          by_cases hadj : (disjGraph H).Adj A.1 B.1
          · simp only [hBA, hadj, ↓reduceIte, zero_add]; ring
          · simp [hBA, hadj]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]; simp
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ _A : Cstar.supp, (1 : ℝ)) = (k : ℝ) := by simp [k]
    rw [h1]; congr 1
    dsimp only [X]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hadj : (disjGraph H).Adj A.1 B.1
    · simp only [hadj, ↓reduceIte]; field_simp [hrho_ne]
    · simp [hadj]
  let p : ℝ := (n : ℝ) - (Rcard : ℝ)
  have hp_pos : 0 < p := by
    have : (Rcard : ℝ) < (n : ℝ) := by exact_mod_cast hRlt
    dsimp only [p]; linarith
  have hcs : ((k : ℝ) + eta) ^ 2 ≤ p * ((k : ℝ) + X / rho ^ 2 - eta ^ 2) := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := PosSet) (f := hN_herm.eigenvalues)
    rw [hsum_pos_eig] at hsq
    have hqle : (qpos : ℝ) ≤ p := by
      have : (qpos : ℝ) + (Rcard : ℝ) ≤ (n : ℝ) := by exact_mod_cast hqpos_add_R
      dsimp only [p]; linarith
    have hsum_nn : 0 ≤ ∑ i ∈ PosSet, (hN_herm.eigenvalues i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1 : ((k : ℝ) + eta) ^ 2 ≤ p * ∑ i ∈ PosSet, (hN_herm.eigenvalues i) ^ 2 :=
      hsq.trans (mul_le_mul_of_nonneg_right hqle hsum_nn)
    have h2 : ∑ i ∈ PosSet, (hN_herm.eigenvalues i) ^ 2 = (k : ℝ) + X / rho ^ 2 - eta ^ 2 := by
      linarith [hsum_sq_eig, htrN2_X]
    rwa [h2] at h1
  have hX_le : X ≤ (k : ℝ) * rho + (k : ℝ) * (rho * eta) := by
    let ones : Cstar.supp → ℝ := fun _ => 1
    have hray_lo : -eta * (k : ℝ) ≤ dotProduct ones (N *ᵥ ones) := by
      obtain ⟨hnorm, hquad⟩ := hquad_N ones
      rw [hquad]
      have hone_norm : dotProduct ones ones = (k : ℝ) := by simp [dotProduct, ones, k]
      rw [← hone_norm, hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hge : -eta ≤ hN_herm.eigenvalues i := by
        dsimp only [eta]
        by_cases hi : i = i₀
        · subst hi; linarith
        · linarith [hall_other_nn i hi]
      exact mul_le_mul_of_nonneg_right hge (sq_nonneg _)
    have hray_hi : dotProduct ones (N *ᵥ ones) ≤ (k : ℝ) - X / rho := by
      have h1 : dotProduct ones (N *ᵥ ones) =
          (k : ℝ) - ∑ A : Cstar.supp, ∑ B : Cstar.supp,
            if (disjGraph H).Adj A.1 B.1 then dinv A * dinv B else 0 := by
        simp only [dotProduct, Matrix.mulVec, ones, one_mul, mul_one]
        have hrow : ∀ A : Cstar.supp, ∑ B : Cstar.supp, N A B =
            1 - ∑ B : Cstar.supp, if (disjGraph H).Adj A.1 B.1 then dinv A * dinv B else 0 := by
          intro A
          have hterm : ∀ B : Cstar.supp, N A B =
              (if B = A then (1 : ℝ) else 0) -
              (if (disjGraph H).Adj A.1 B.1 then dinv A * dinv B else 0) := by
            intro B
            by_cases hBA : B = A
            · subst hBA; simp [hN_diag B]
            · rw [hN_off A B (Ne.symm hBA)]
              by_cases hadj : (disjGraph H).Adj A.1 B.1 <;> simp [hBA, hadj]
          simp_rw [hterm]; rw [Finset.sum_sub_distrib]; simp
        simp_rw [hrow, Finset.sum_sub_distrib]
        congr 1; simp [k]
      rw [h1]
      suffices hcmp : X / rho ≤
          ∑ A : Cstar.supp, ∑ B : Cstar.supp,
            if (disjGraph H).Adj A.1 B.1 then dinv A * dinv B else 0 by linarith
      dsimp only [X]
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun A _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun B _ => ?_
      by_cases hadj : (disjGraph H).Adj A.1 B.1
      · simp only [hadj, ↓reduceIte]
        have hsimp : rho ^ 2 * (dinv A ^ 2 * dinv B ^ 2) / rho =
            rho * (dinv A * dinv B) * (dinv A * dinv B) := by
          field_simp [hrho_ne]
        rw [hsimp]
        have hprod_le : rho * (dinv A * dinv B) ≤ 1 := by
          have hedge := hrho_edge A B hadj
          have hmul : rho ≤ Real.sqrt (dvec A) * Real.sqrt (dvec B) := by
            have h1 : Real.sqrt (rho ^ 2) ≤ Real.sqrt (dvec A * dvec B) := Real.sqrt_le_sqrt hedge
            rw [Real.sqrt_sq (le_of_lt hrho_pos), Real.sqrt_mul (le_of_lt (hd_pos A))] at h1
            exact h1
          have hposAB : 0 < Real.sqrt (dvec A) * Real.sqrt (dvec B) :=
            mul_pos (Real.sqrt_pos.mpr (hd_pos A)) (Real.sqrt_pos.mpr (hd_pos B))
          dsimp only [dinv]
          rw [← mul_inv, mul_inv_le_iff₀ hposAB, one_mul]
          exact hmul
        have hnn : 0 ≤ dinv A * dinv B := mul_nonneg (le_of_lt (hdinv_pos A)) (le_of_lt (hdinv_pos B))
        nlinarith
      · simp [hadj]
    have hcomb : -eta * (k : ℝ) ≤ (k : ℝ) - X / rho := hray_lo.trans hray_hi
    have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hrho_pos)
    have hdiv : rho * ((k : ℝ) - X / rho) = rho * (k : ℝ) - X := by
      field_simp [hrho_ne]
    rw [hdiv] at hmul
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    obtain ⟨x, hx⟩ := Cstar.nonempty_supp
    have hk0 : 0 < k := Fintype.card_pos_iff.mpr ⟨(⟨x, hx⟩ : Cstar.supp)⟩
    exact_mod_cast hk0
  have heta_pos : 0 < eta := by dsimp only [eta]; linarith
  have hX_le_Eord : X ≤ (∑ A : Cstar.supp, ∑ B : Cstar.supp,
      if (disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0) := by
    dsimp only [X]
    refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => ?_
    by_cases hadj : (disjGraph H).Adj A.1 B.1
    · simp only [hadj, ↓reduceIte]
      have hedge := hrho_edge A B hadj
      have hAB_pos : 0 < dvec A * dvec B := mul_pos (hd_pos A) (hd_pos B)
      have hsqA : dinv A ^ 2 = (dvec A)⁻¹ := by
        dsimp only [dinv]; rw [inv_pow, Real.sq_sqrt (le_of_lt (hd_pos A))]
      have hsqB : dinv B ^ 2 = (dvec B)⁻¹ := by
        dsimp only [dinv]; rw [inv_pow, Real.sq_sqrt (le_of_lt (hd_pos B))]
      rw [hsqA, hsqB, ← mul_inv, mul_inv_le_iff₀ hAB_pos, one_mul]
      exact hedge
    · simp [hadj]
  have hEord_gt : rho ^ 2 * (k : ℝ) * ((k : ℝ) - p) <
      (∑ A : Cstar.supp, ∑ B : Cstar.supp,
        if (disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0) * p := by
    have hk_lt : (k : ℝ) ^ 2 < ((k : ℝ) + eta) ^ 2 := by nlinarith
    have h1 : (k : ℝ) ^ 2 < p * ((k : ℝ) + X / rho ^ 2) := by
      have : p * ((k : ℝ) + X / rho ^ 2 - eta ^ 2) ≤ p * ((k : ℝ) + X / rho ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (le_of_lt hp_pos)
      linarith
    have h2 : (k : ℝ) * ((k : ℝ) - p) < p * (X / rho ^ 2) := by linarith
    have h3 := mul_lt_mul_of_pos_left h2 (sq_pos_of_pos hrho_pos)
    have h4 : rho ^ 2 * (p * (X / rho ^ 2)) = X * p := by field_simp [hrho_ne]
    rw [h4] at h3
    have h5 : X * p ≤ (∑ A : Cstar.supp, ∑ B : Cstar.supp,
        if (disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0) * p :=
      mul_le_mul_of_nonneg_right hX_le_Eord (le_of_lt hp_pos)
    linarith
  exact ⟨hRlt, spectral_cts_algebra_rho (k : ℝ) p rho eta X hrho_pos hk_pos hp_pos hcs hX_le, hEord_gt⟩

include disjGraph hDG in

theorem violator_lower_bounds {n r : ℕ} (H : Finset (Finset (Fin n))) (hr : 2 ≤ r)
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hviol : 2 * n + 1 ≤ H.card + (disjGraph H).oddComponents.ncard) :
    ∃ Cstar : (disjGraph H).ConnectedComponent,
      let k := Fintype.card Cstar.supp
      let R := H.card - k
      let p := n - R
      k + R = H.card ∧
      R < n ∧
      2 * r * (r - 1) ≤ p ∧
      2 * p + 1 ≤ k ∧
      n + 2 * r * (r - 1) + 1 ≤ H.card ∧
      (5 * r - 4) * n < (3 * r - 2) * H.card ∧
      (∃ A B : Cstar.supp, (disjGraph H).Adj A.1 B.1) ∧
      4 * (r - 1) * R ≤ r * (2 * p + 1) ∧
      ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1)) * (k : ℝ) * ((k : ℝ) - (p : ℝ)) <
        (∑ A : Cstar.supp, ∑ B : Cstar.supp,
          if (disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0) * (p : ℝ) := by
  have hneg_ex : ∃ C : (disjGraph H).ConnectedComponent,
      ∃ v : C.supp → ℝ, dotProduct v ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) < 0 := by
    by_contra hall; push Not at hall
    have hle := caseB_bound disjGraph hDG H hr hsize hlin hall
    omega
  obtain ⟨Cstar, hneg⟩ := hneg_ex
  let V := {A : Finset (Fin n) // A ∈ H}
  let Comp := (disjGraph H).ConnectedComponent
  let k : ℕ := Fintype.card Cstar.supp
  let Rfin : Finset V := Finset.univ.filter (fun A : V => A ∉ Cstar.supp)
  have hk_add_R : k + Rfin.card = H.card := by
    have hCfin : (Finset.univ.filter (fun A : V => A ∈ Cstar.supp)).card = k := by
      refine Finset.card_bij (fun A hA => (⟨A, (Finset.mem_filter.mp hA).2⟩ : Cstar.supp))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩, rfl⟩)
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun A : V => A ∈ Cstar.supp)
    have hV : (Finset.univ : Finset V).card = H.card := by simp [V]
    rw [hCfin, hV] at hpart
    exact hpart
  have hRcard : H.card - k = Rfin.card := by omega
  let R : ℕ := H.card - k
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  let rhoSq : ℝ := max (((r : ℝ) - 1) ^ 2) ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1))
  have hrhoSq_ge1 : ((r : ℝ) - 1) ^ 2 ≤ rhoSq := le_max_left _ _
  have hrhoSq_ge2 : (((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1) ≤ rhoSq := le_max_right _ _
  have hrhoSq_pos : 0 < rhoSq := lt_of_lt_of_le (sq_pos_of_pos hrm1_pos) hrhoSq_ge1
  let rho : ℝ := Real.sqrt rhoSq
  have hrho_pos : 0 < rho := Real.sqrt_pos.mpr hrhoSq_pos
  have hrho_sq : rho ^ 2 = rhoSq := Real.sq_sqrt (le_of_lt hrhoSq_pos)
  have hrho_ge_rm1 : (r : ℝ) - 1 ≤ rho := by
    have h1 := Real.sqrt_le_sqrt hrhoSq_ge1
    rwa [Real.sqrt_sq (le_of_lt hrm1_pos)] at h1
  have hrho_edge : ∀ A B : Cstar.supp, (disjGraph H).Adj A.1 B.1 →
      rho ^ 2 ≤ ((A.1.1.card : ℝ) - 1) * ((B.1.1.card : ℝ) - 1) := by
    intro A B hadj
    rw [hrho_sq]
    have ha : (r : ℝ) ≤ (A.1.1.card : ℝ) := by exact_mod_cast hsize A.1.1 A.1.2
    have hb : (r : ℝ) ≤ (B.1.1.card : ℝ) := by exact_mod_cast hsize B.1.1 B.1.2
    have hmul_R : (R : ℝ) ≤ (A.1.1.card : ℝ) * (B.1.1.card : ℝ) := by
      have hnat := adj_card_mul_ge_outside disjGraph hDG H hlin Cstar hadj
      exact_mod_cast hnat
    apply max_le
    · nlinarith
    · have hident : (r : ℝ) * (((A.1.1.card : ℝ) - 1) * ((B.1.1.card : ℝ) - 1)) -
          ((r : ℝ) - 1) * ((A.1.1.card : ℝ) * (B.1.1.card : ℝ)) + (r : ℝ) * ((r : ℝ) - 1) =
          ((A.1.1.card : ℝ) - (r : ℝ)) * ((B.1.1.card : ℝ) - (r : ℝ)) := by ring
      have hnn : 0 ≤ ((A.1.1.card : ℝ) - (r : ℝ)) * ((B.1.1.card : ℝ) - (r : ℝ)) :=
        mul_nonneg (by linarith) (by linarith)
      have hstep : ((r : ℝ) - 1) * (R : ℝ) - (r : ℝ) * ((r : ℝ) - 1) ≤
          (r : ℝ) * (((A.1.1.card : ℝ) - 1) * ((B.1.1.card : ℝ) - 1)) := by
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hstep (le_of_lt hr_pos)
      have hsimp : (((r : ℝ) - 1) * (R : ℝ) - (r : ℝ) * ((r : ℝ) - 1)) / (r : ℝ) =
          (((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1) := by
        field_simp [ne_of_gt hr_pos]
      have hsimp2 : (r : ℝ) * (((A.1.1.card : ℝ) - 1) * ((B.1.1.card : ℝ) - 1)) / (r : ℝ) =
          ((A.1.1.card : ℝ) - 1) * ((B.1.1.card : ℝ) - 1) := by
        field_simp [ne_of_gt hr_pos]
      linarith
  obtain ⟨hRlt, hdisc, hEord_gt⟩ := caseA_spectral_ineq_rho disjGraph hDG H hr hsize hlin Cstar hneg rho hrho_pos hrho_edge
  change R < n at hRlt
  change 4 * rho * (rho + 1) * ((k : ℝ) - ((n : ℝ) - (R : ℝ)) - 1) ≤
    (k : ℝ) * ((n : ℝ) - (R : ℝ)) at hdisc
  let p : ℕ := n - R
  have hp_pos : 1 ≤ p := by omega
  have hother_odd_le : ((disjGraph H).oddComponents \ {Cstar}).ncard ≤ Rfin.card := by
    let pick : Comp → V := fun C => C.nonempty_supp.choose
    have hpick_mem : ∀ C : Comp, pick C ∈ C.supp := fun C => C.nonempty_supp.choose_spec
    have hpick_inj : Function.Injective pick := by
      intro C₁ C₂ hEq
      have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ (pick C₁)).mp (hpick_mem C₁)
      have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₂ (pick C₂)).mp (hpick_mem C₂)
      rw [← h1, ← h2, hEq]
    have himg_sub : pick '' ((disjGraph H).oddComponents \ {Cstar}) ⊆ (Rfin : Set V) := by
      rintro _ ⟨C, hC, rfl⟩
      rw [Finset.mem_coe]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
      have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C (pick C)).mp (hpick_mem C)
      have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar (pick C)).mp hmem
      exact hC.2 (h1.symm.trans h2)
    calc ((disjGraph H).oddComponents \ {Cstar}).ncard
        = (pick '' ((disjGraph H).oddComponents \ {Cstar})).ncard :=
          (Set.ncard_image_of_injective _ hpick_inj).symm
      _ ≤ (Rfin : Set V).ncard := Set.ncard_le_ncard himg_sub (Set.toFinite _)
      _ = Rfin.card := Set.ncard_coe_finset Rfin
  have hCstar_ncard : Cstar.supp.ncard = k := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hk_ge : 2 * p + 1 ≤ k := by
    by_cases hodd : Odd k
    · have hodd_le : (disjGraph H).oddComponents.ncard ≤ 1 + Rfin.card := by
        have hsub : (disjGraph H).oddComponents ⊆ insert Cstar ((disjGraph H).oddComponents \ {Cstar}) := by
          intro C hC
          by_cases hEq : C = Cstar
          · exact Or.inl hEq
          · exact Or.inr ⟨hC, hEq⟩
        calc (disjGraph H).oddComponents.ncard
            ≤ (insert Cstar ((disjGraph H).oddComponents \ {Cstar})).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ ((disjGraph H).oddComponents \ {Cstar}).ncard + 1 := Set.ncard_insert_le _ _
          _ ≤ 1 + Rfin.card := by omega
      rcases hodd with ⟨t, ht⟩
      omega
    · have hCstar_not_odd : Cstar ∉ (disjGraph H).oddComponents := by
        intro hmem
        have : Odd Cstar.supp.ncard := hmem
        rw [hCstar_ncard] at this
        exact hodd this
      have hodd_le : (disjGraph H).oddComponents.ncard ≤ Rfin.card := by
        have hEq : (disjGraph H).oddComponents \ {Cstar} = (disjGraph H).oddComponents :=
          Set.sdiff_singleton_eq_self hCstar_not_odd
        rwa [← hEq]
      omega
  
  have hp_cast : (p : ℝ) = (n : ℝ) - (R : ℝ) := by
    dsimp only [p]; rw [Nat.cast_sub (le_of_lt hRlt)]
  rw [← hp_cast] at hdisc
  have hk_geR : 2 * (p : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ge
  have hp_posR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
  have hrho_quad_le : 4 * rho * (rho + 1) ≤ 2 * (p : ℝ) + 1 := by
    have hkp : (k : ℝ) * (p : ℝ) ≤ (2 * (p : ℝ) + 1) * ((k : ℝ) - (p : ℝ) - 1) := by
      have hid : (2 * (p : ℝ) + 1) * ((k : ℝ) - (p : ℝ) - 1) - (k : ℝ) * (p : ℝ) =
          ((p : ℝ) + 1) * ((k : ℝ) - 2 * (p : ℝ) - 1) := by ring
      nlinarith
    have hchain : 4 * rho * (rho + 1) * ((k : ℝ) - (p : ℝ) - 1) ≤
        (2 * (p : ℝ) + 1) * ((k : ℝ) - (p : ℝ) - 1) := hdisc.trans hkp
    have hpos_fac : 0 < (k : ℝ) - (p : ℝ) - 1 := by linarith
    exact le_of_mul_le_mul_right hchain hpos_fac
  
  have hp_ge_quad : 2 * r * (r - 1) ≤ p := by
    have h1 : 4 * ((r : ℝ) - 1) * (r : ℝ) ≤ 4 * rho * (rho + 1) := by nlinarith
    have h2 : 4 * ((r : ℝ) - 1) * (r : ℝ) ≤ 2 * (p : ℝ) + 1 := h1.trans hrho_quad_le
    have hnat : 4 * (r - 1) * r ≤ 2 * p + 1 := by
      have hcast : ((4 * (r - 1) * r : ℕ) : ℝ) ≤ ((2 * p + 1 : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub (show 1 ≤ r by omega)]
        linarith
      exact_mod_cast hcast
    have heven_eq : 4 * (r - 1) * r = 2 * (2 * r * (r - 1)) := by ring
    omega
  
  have hH_quad : n + 2 * r * (r - 1) + 1 ≤ H.card := by omega
  
  have hH_frac : (5 * r - 4) * n < (3 * r - 2) * H.card := by
    have hcancel : 4 * ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ)) ≤ 4 * rho * (rho + 1) := by
      have hsq_eq : 4 * rho * (rho + 1) = 4 * rho ^ 2 + 4 * rho := by ring
      rw [hsq_eq, hrho_sq]
      linarith
    have hstep1 : 4 * ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ)) ≤ 2 * (p : ℝ) + 1 :=
      hcancel.trans hrho_quad_le
    have hmul_r := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hr_pos)
    have hsimp_l : (r : ℝ) * (4 * ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ))) =
        4 * ((r : ℝ) - 1) * (R : ℝ) := by
      field_simp [ne_of_gt hr_pos]
    rw [hsimp_l] at hmul_r
    have hR_eq : (R : ℝ) = (n : ℝ) - (p : ℝ) := by linarith [hp_cast]
    rw [hR_eq] at hmul_r
    have hH_ge_np1 : (n : ℝ) + (p : ℝ) + 1 ≤ (H.card : ℝ) := by
      have : n + p + 1 ≤ H.card := by omega
      exact_mod_cast this
    have hreal : (5 * (r : ℝ) - 4) * (n : ℝ) < (3 * (r : ℝ) - 2) * (H.card : ℝ) := by
      nlinarith only [hrR, hH_ge_np1, hmul_r]
    have hcast : (((5 * r - 4) * n : ℕ) : ℝ) < (((3 * r - 2) * H.card : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 4 ≤ 5 * r by omega),
        Nat.cast_sub (show 2 ≤ 3 * r by omega)]
      push_cast; exact hreal
    exact_mod_cast hcast
  have hR_bound_nat : 4 * (r - 1) * R ≤ r * (2 * p + 1) := by
    have hcancel : 4 * ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ)) ≤ 4 * rho * (rho + 1) := by
      have hsq_eq : 4 * rho * (rho + 1) = 4 * rho ^ 2 + 4 * rho := by ring
      rw [hsq_eq, hrho_sq]; linarith
    have hstep1 : 4 * ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ)) ≤ 2 * (p : ℝ) + 1 :=
      hcancel.trans hrho_quad_le
    have hmul_r := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hr_pos)
    have hsimp_l : (r : ℝ) * (4 * ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ))) =
        4 * ((r : ℝ) - 1) * (R : ℝ) := by field_simp [ne_of_gt hr_pos]
    rw [hsimp_l] at hmul_r
    have hcast : ((4 * (r - 1) * R : ℕ) : ℝ) ≤ ((r * (2 * p + 1) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (show 1 ≤ r by omega)]
      linarith
    exact_mod_cast hcast
  have hex_edge : ∃ A B : Cstar.supp, (disjGraph H).Adj A.1 B.1 := by
    by_contra hno_edge; push Not at hno_edge
    obtain ⟨v0, hv0⟩ := hneg
    have hdiag_quad : dotProduct v0 ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v0) =
        ∑ A : Cstar.supp, ((A.1.1.card : ℝ) - 1) * (v0 A) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
      refine Finset.sum_congr rfl fun A _ => ?_
      have hrow : ∑ B : Cstar.supp,
          (if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * v0 B =
          ((A.1.1.card : ℝ) - 1) * v0 A := by
        rw [Finset.sum_eq_single A]
        · simp
        · intro B _ hBA
          have h1 : A.1 ≠ B.1 := fun h => hBA (Subtype.ext h.symm)
          simp [h1, hno_edge A B]
        · intro h; exact absurd (Finset.mem_univ A) h
      rw [hrow]; ring
    have hnn : 0 ≤ dotProduct v0 ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v0) := by
      rw [hdiag_quad]
      refine Finset.sum_nonneg fun A _ => mul_nonneg ?_ (sq_nonneg _)
      have : (r : ℝ) ≤ (A.1.1.card : ℝ) := by exact_mod_cast hsize A.1.1 A.1.2
      linarith
    linarith
  have hEord_rho2 : ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1)) * (k : ℝ) * ((k : ℝ) - (p : ℝ)) <
      (∑ A : Cstar.supp, ∑ B : Cstar.supp,
        if (disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0) * (p : ℝ) := by
    change rho ^ 2 * (k : ℝ) * ((k : ℝ) - ((n : ℝ) - (R : ℝ))) <
      (∑ A : Cstar.supp, ∑ B : Cstar.supp,
        if (disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0) * ((n : ℝ) - (R : ℝ)) at hEord_gt
    rw [← hp_cast, hrho_sq] at hEord_gt
    have hk_sub_nn : 0 ≤ (k : ℝ) * ((k : ℝ) - (p : ℝ)) := by nlinarith
    have hle_lhs : ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1)) * ((k : ℝ) * ((k : ℝ) - (p : ℝ))) ≤
        rhoSq * ((k : ℝ) * ((k : ℝ) - (p : ℝ))) :=
      mul_le_mul_of_nonneg_right hrhoSq_ge2 hk_sub_nn
    linarith
  exact ⟨Cstar, by omega, hRlt, hp_ge_quad, hk_ge, hH_quad, hH_frac, hex_edge, hR_bound_nat, hEord_rho2⟩
end SpectralCore
end E19Certificate

open scoped Classical

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n r m K hr size linear _ _ card noPair
  classical
  let G {u : ℕ} (H : Finset (Finset (Fin u))) : SimpleGraph H :=
    { Adj := fun A B ↦ A ≠ B ∧ Disjoint A.val B.val
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have adj : ∀ {u : ℕ} (H : Finset (Finset (Fin u))) (A B : H),
      (G H).Adj A B ↔ A ≠ B ∧ Disjoint A.val B.val := fun _ _ _ ↦ Iff.rfl
  obtain ⟨H, sub, bad⟩ : ∃ H ⊆ K, 2*n+1 ≤ H.card + (G H).oddComponents.ncard := by
    by_contra! h
    have hK := h K (Finset.Subset.refl K)
    have hh := E19Certificate.tutte_matching_or_violator @G adj K (by omega)
      (fun H hs ↦ by have := h H hs; omega)
    rw [show K.card-n = m+1 by omega] at hh
    exact noPair hh
  obtain ⟨_, _, _, _, _, hq, hf, _⟩ := E19Certificate.violator_lower_bounds @G adj H
    (show 2 ≤ r by omega) (fun A hA ↦ size A (sub hA))
    (fun A hA B hB ↦ linear A (sub hA) B (sub hB)) bad
  have hk := Finset.card_le_card sub
  have hquad : 2*r*(r-1) ≤ m := by omega
  have hfrac := lt_of_lt_of_le hf (Nat.mul_le_mul_left (3*r-2) hk)
  rw [card] at hfrac
  have hqI : (2:ℤ)*r*((r:ℤ)-1) ≤ m := by
    exact_mod_cast (show (2:ℤ)*r*((r:ℤ)-1) ≤ m from by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ r by omega),
        Nat.cast_one] using (Nat.cast_le.mpr hquad : ((2*r*(r-1):ℕ):ℤ) ≤ m))
  have hfI : ((5:ℤ)*r-4)*n < (3*r-2 : ℤ)*((n:ℤ)+m+1) := by
    simpa only [Nat.cast_mul, Nat.cast_sub (show 4 ≤ 5*r by omega),
      Nat.cast_sub (show 2 ≤ 3*r by omega), Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      using (Nat.cast_lt.mpr hfrac : (((5*r-4)*n:ℕ):ℤ) < (((3*r-2)*(n+m+1):ℕ):ℤ))
  have hrI : (3:ℤ) ≤ r := by exact_mod_cast hr
  have hm : (12:ℤ) ≤ m := by
    nlinarith only [hqI, mul_nonneg (show 0 ≤ (r:ℤ)-3 by omega) (show 0 ≤ (r:ℤ)+2 by omega)]
  have hden : (n:ℤ) ≤ 2*m := by
    by_contra! hn
    have hnn := mul_nonneg (show 0 ≤ (n:ℤ)-2*m-1 by omega) (show 0 ≤ 2*(r:ℤ)-2 by omega)
    have haa := mul_nonneg (show 0 ≤ (r:ℤ)-3 by omega) (show 0 ≤ (m:ℤ)-1 by omega)
    nlinarith only [hfI, hnn, haa, hm]
  let D := ((r:ℤ)-1)^2
  have hD : 2*D ≤ m := by dsimp [D]; nlinarith only [hqI,hrI]
  have hD0 : 0 ≤ D := sq_nonneg _
  refine ⟨m, 0, by omega, by omega, by omega, ?_⟩
  change D * (_+0+1) ≤ _ ∧ _
  simp only [Nat.cast_zero, add_zero, sub_zero]
  have h1 := mul_le_mul_of_nonneg_right hD (show 0 ≤ (m:ℤ)+1 by omega)
  have h2 := mul_le_mul_of_nonneg_right hD
    (show 0 ≤ (2*(m:ℤ)+1)*((m:ℤ)+1) by positivity)
  have h3 := mul_le_mul_of_nonneg_right hD
    (show 0 ≤ 100*(m:ℤ)^2+323*m+150 by positivity)
  have m2 := mul_nonneg (show 0 ≤ (m:ℤ) by positivity) (show 0 ≤ (m:ℤ)-4 by omega)
  have m3 := mul_nonneg m2 (show 0 ≤ (m:ℤ) by positivity)
  have h4 := mul_le_mul_of_nonneg_left hden hD0
  have h5 := mul_pos (show 0 < 2*(r:ℤ)-1 by omega) (show 0 < (m:ℤ) by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [h1, m2, hm]
  · nlinarith only [h2, m2, m3, hm]
  · nlinarith only [h2, m2, m3, hm]
  · nlinarith only [h3, m2, m3, hm]
  · dsimp [D] at *
    nlinarith only [h4, h5]
