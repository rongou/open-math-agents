import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Relation

/-!
# Reduction `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1` (`n = 13`, `55 ≤ |L|`, `6 ≤ |L₃| ≤ 11`, `max|b| ≤ 5`, `12 ≤ |⋃ L₃|`)

Analytically closes inside `main`:
1. All `3`-colorable (hence also `1`- and `2`-colorable) `L₃` spaces on `12 ≤ |⋃ L₃|` unconditionally
   (`E19H4Analytic.color_of_three_coloring_w12` via optimal matching absorption, block-splitting, and Fournier's theorem).
2. All spaces admitting a maximal peeled critical core `M ⊆ L` and a Peeled Match-Absorb-Fournier witness
   (`E19H4CorePort.color_of_match_absorb_fournier`).

Splits the remaining `55 ≤ |L|`, `6 ≤ |L₃| ≤ 11`, `max|b| ≤ 5`, `12 ≤ |⋃ L₃|`, `¬ 3-colorable`, `NoMAF` core into four clean disjoint sub-leaves:
- `H1`: `L₃` is `4`-colorable (`χ'(L₃) = 4`);
- `H2`: `L₃` is not `4`-colorable and is `5`-colorable (`χ'(L₃) = 5`);
- `H3`: `L₃` is not `5`-colorable (`χ'(L₃) ≥ 6`) and `|⋃ L₃| = 12`;
- `H4`: `L₃` is not `5`-colorable (`χ'(L₃) ≥ 6`) and `|⋃ L₃| = 13`.
-/

namespace OptMCVCPort

open Finset
open scoped Classical

noncomputable section

private lemma option_toFinset_card_le_one {α : Type*} (o : Option α) : o.toFinset.card ≤ 1 := by
  cases o <;> simp

private lemma natCard_le_of_inj {α β : Type*} [Finite α] [Finite β] (f : α → β)
    (hf : Function.Injective f) : Nat.card α ≤ Nat.card β := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf

/- ============================================================================
   SECTION 1: MATCHING INVOLUTIONS & TUTTE `d`-DEFICIENCY `T`-COVERING
   ============================================================================ -/

/-- A matching of a simple graph `G` represented as a partial involution `f : V → Option V`. -/
private def IsMatchFn {V : Type*} (G : SimpleGraph V) (f : V → Option V) : Prop :=
  ∀ u v : V, f u = some v → G.Adj u v ∧ f v = some u

lemma isMatchFn_inj {V : Type*} {G : SimpleGraph V} {f : V → Option V}
    (hf : IsMatchFn G f) {u₁ u₂ v : V} (h₁ : f u₁ = some v) (h₂ : f u₂ = some v) :
    u₁ = u₂ := by
  have hv₁ := (hf u₁ v h₁).2
  have hv₂ := (hf u₂ v h₂).2
  exact Option.some.inj (hv₁.symm.trans hv₂)

lemma isMatchFn_ne_self {V : Type*} {G : SimpleGraph V} {f : V → Option V}
    (hf : IsMatchFn G f) {u v : V} (h : f u = some v) : u ≠ v :=
  (hf u v h).1.ne

/-- Convert a Mathlib `G.Subgraph` matching into a partial involution matching. -/
private def matchFnOfSubgraph {V : Type*} {G : SimpleGraph V}
    (M : G.Subgraph) (hM : M.IsMatching) : V → Option V :=
  fun v => if h : v ∈ M.verts then some (Classical.choose (hM h)) else none

lemma isMatchFn_ofSubgraph {V : Type*} {G : SimpleGraph V}
    (M : G.Subgraph) (hM : M.IsMatching) : IsMatchFn G (matchFnOfSubgraph M hM) := by
  intro u v huv
  dsimp only [matchFnOfSubgraph] at huv
  split_ifs at huv with hu
  have hv_eq : Classical.choose (hM hu) = v := Option.some.inj huv
  have hspec := Classical.choose_spec (hM hu)
  have hadjM : M.Adj u v := hv_eq ▸ hspec.1
  have hv : v ∈ M.verts := M.edge_vert hadjM.symm
  refine ⟨M.adj_sub hadjM, ?_⟩
  dsimp only [matchFnOfSubgraph]
  rw [dif_pos hv]
  congr 1
  exact ((Classical.choose_spec (hM hv)).2 u hadjM.symm).symm

private lemma card_oddComp_parity {W : Type*} [Fintype W] (G : SimpleGraph W) (U : Set W)
    (heven : Even (Fintype.card W)) :
    ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard % 2 = U.ncard % 2 := by
  have hodd := SimpleGraph.odd_ncard_oddComponents (G := ((⊤ : G.Subgraph).deleteVerts U).coe)
  have hcard_verts : Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts + U.ncard = Fintype.card W := by
    rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, Nat.card_coe_set_eq]
    have hdisj : Disjoint (Set.univ \ U) U := disjoint_sdiff_self_left
    have hunion : (Set.univ \ U) ∪ U = (Set.univ : Set W) :=
      Set.sdiff_union_of_subset (Set.subset_univ U)
    have hadd := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    rw [hunion, Set.ncard_univ, Nat.card_eq_fintype_card] at hadd
    exact hadd.symm
  rcases heven with ⟨k, hk⟩
  by_cases ho : Odd ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard
  · have ho2 := hodd.mp ho
    rcases ho with ⟨a, ha⟩; rcases ho2 with ⟨b, hb⟩; omega
  · have he1 : Even ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard :=
      Nat.not_odd_iff_even.mp ho
    have he2 : Even (Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts) :=
      Nat.not_odd_iff_even.mp (fun h => ho (hodd.mpr h))
    rcases he1 with ⟨a, ha⟩; rcases he2 with ⟨b, hb⟩; omega

/-- **Tutte's `d`-deficiency `T`-covering theorem** (in partial-involution form):
If for every `S : Finset V`, the number of odd connected components of `G - S` whose vertices
all lie in `T` is at most `S.card + d`, then `G` has a matching leaving at most `d` vertices
of `T` uncovered. -/
theorem tutte_involution_cover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T : Finset V) (d : ℕ)
    (htutte : ∀ S : Finset V,
      let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
      ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard ≤ S.card + d) :
    ∃ f : V → Option V, IsMatchFn G f ∧
      (T.filter (fun v => (f v).isNone)).card ≤ d := by
  let N := Fintype.card V
  let D := N + 2 + d % 2
  let W := V ⊕ (Fin d ⊕ Fin D)
  have hW_card : Fintype.card W = N + (d + D) := by
    simp [W, N, D, Fintype.card_sum, Fintype.card_fin]
  have hW_even : Even (Fintype.card W) := by
    rw [hW_card]
    refine ⟨N + d / 2 + d % 2 + 1, ?_⟩
    dsimp only [D]; omega
  let Gaux : SimpleGraph W := {
    Adj := fun x y => match x, y with
      | Sum.inl u, Sum.inl v => G.Adj u v
      | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => a ≠ b
      | Sum.inr (Sum.inl _), _ => True
      | _, Sum.inr (Sum.inl _) => True
      | Sum.inr (Sum.inr a), Sum.inr (Sum.inr b) => a ≠ b
      | Sum.inl u, Sum.inr (Sum.inr _) => u ∉ T
      | Sum.inr (Sum.inr _), Sum.inl u => u ∉ T
    symm := ⟨by
      rintro (u | (a | a)) (v | (b | b)) h
      · exact G.adj_symm h
      · trivial
      · exact h
      · trivial
      · exact h.symm
      · trivial
      · exact h
      · trivial
      · exact h.symm⟩
    loopless := ⟨by
      rintro (u | (a | a)) h
      · exact G.loopless.irrefl u h
      · exact h rfl
      · exact h rfl⟩
  }
  have hno_viol : ∀ U : Set W, ¬ Gaux.IsTutteViolator U := by
    intro U
    rw [SimpleGraph.IsTutteViolator, not_lt]
    set H := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
    have hpar : H.oddComponents.ncard % 2 = U.ncard % 2 := card_oddComp_parity Gaux U hW_even
    by_cases hmiss_d : ∃ i : Fin d, Sum.inr (Sum.inl i) ∉ U
    · obtain ⟨i, hi⟩ := hmiss_d
      let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
        ⟨Sum.inr (Sum.inl i), by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          exact ⟨trivial, hi⟩⟩
      have hconn : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
          H.connectedComponentMk x = H.connectedComponentMk w0 := by
        intro x
        by_cases hxw : x = w0
        · rw [hxw]
        · apply SimpleGraph.ConnectedComponent.eq.mpr
          apply SimpleGraph.Adj.reachable
          refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
            ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
          change Gaux.Adj x.1 (Sum.inr (Sum.inl i))
          rcases hx : x.1 with u | (a | a)
          · trivial
          · intro heq; apply hxw; apply Subtype.ext; rw [hx, heq]
          · trivial
      have hsub : H.oddComponents ⊆ {H.connectedComponentMk w0} := by
        intro c _
        obtain ⟨x, hx⟩ := c.nonempty_supp
        have hcx : c = H.connectedComponentMk x :=
          ((SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx).symm
        rw [hcx, hconn x]; rfl
      have hle1 : H.oddComponents.ncard ≤ 1 := by
        calc H.oddComponents.ncard
            ≤ ({H.connectedComponentMk w0} : Set H.ConnectedComponent).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = 1 := Set.ncard_singleton _
      omega
    · push Not at hmiss_d
      let S : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ U)
      have hU_ge : S.card + d ≤ U.ncard := by
        let A : Set W := (Sum.inl '' (S : Set V)) ∪
          ((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ)
        have hAU : A ⊆ U := by
          rintro x (⟨v, hv, rfl⟩ | ⟨i, _, rfl⟩)
          · exact (Finset.mem_filter.mp hv).2
          · exact hmiss_d i
        have hdisj : Disjoint ((Sum.inl '' (S : Set V)) : Set W)
            (((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ) : Set W) := by
          rw [Set.disjoint_left]
          rintro _ ⟨v, _, rfl⟩ ⟨i, _, h⟩; cases h
        have hcardA : A.ncard = S.card + d := by
          rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
          rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]
          rw [Set.ncard_image_of_injective _ (fun a b h => Sum.inl.inj (Sum.inr.inj h)),
            Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
        rw [← hcardA]
        exact Set.ncard_le_ncard hAU (Set.toFinite _)
      by_cases hmiss_D : ∃ j : Fin D, Sum.inr (Sum.inr j) ∉ U
      · obtain ⟨j0, hj0⟩ := hmiss_D
        let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
          ⟨Sum.inr (Sum.inr j0), by
            rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
            exact ⟨trivial, hj0⟩⟩
        let c0 : H.ConnectedComponent := H.connectedComponentMk w0
        have hnonT_in_c0 : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
            (∃ u : V, x.1 = Sum.inl u ∧ u ∈ T) ∨ H.connectedComponentMk x = c0 := by
          intro x
          rcases hx : x.1 with u | (a | a)
          · by_cases huT : u ∈ T
            · exact Or.inl ⟨u, rfl, huT⟩
            · right
              apply SimpleGraph.ConnectedComponent.eq.mpr
              apply SimpleGraph.Adj.reachable
              refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
              change Gaux.Adj x.1 (Sum.inr (Sum.inr j0))
              rw [hx]; exact huT
          · exfalso; exact x.2.2 (hx ▸ hmiss_d a)
          · right
            by_cases hja : a = j0
            · have : x = w0 := Subtype.ext (by rw [hx, hja])
              rw [this]
            · apply SimpleGraph.ConnectedComponent.eq.mpr
              apply SimpleGraph.Adj.reachable
              refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
              change Gaux.Adj x.1 (Sum.inr (Sum.inr j0))
              rw [hx]; exact hja
        let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
        have hc_in_T : ∀ c ∈ H.oddComponents, c ≠ c0 →
            ∀ x ∈ c.supp, ∃ u : V, x.1 = Sum.inl u ∧ u ∈ T ∧ u ∉ S := by
          intro c _ hne x hx
          have hcx : H.connectedComponentMk x = c :=
            (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx
          rcases hnonT_in_c0 x with ⟨u, hxu, huT⟩ | hxc0
          · refine ⟨u, hxu, huT, ?_⟩
            intro huS
            exact x.2.2 (hxu ▸ (Finset.mem_filter.mp huS).2)
          · exact (hne (hcx.symm.trans hxc0)).elim
        let emb : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts →
            ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
          fun u => ⟨Sum.inl u.1, ⟨trivial, fun hu =>
            u.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)⟩⟩
        have hemb_inj : Function.Injective emb :=
          fun _ _ h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
        have hlift_reach : ∀ (u v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts),
            GS.Reachable u v → H.Reachable (emb u) (emb v) := by
          intro u v ⟨w⟩
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b _ hadj _ ih =>
            refine (SimpleGraph.Adj.reachable ?_).trans ih
            have hg : G.Adj a.1 b.1 := (SimpleGraph.Subgraph.deleteVerts_adj.mp hadj).2.2.2.2
            exact SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
              ⟨by simp, (emb a).2.2, by simp, (emb b).2.2, hg⟩)
        have hproj_walk : ∀ (c : H.ConnectedComponent), c ∈ H.oddComponents → c ≠ c0 →
            ∀ (x y : ((⊤ : Gaux.Subgraph).deleteVerts U).verts),
              H.Walk x y → x ∈ c.supp →
              ∀ (u v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts),
                x = emb u → y = emb v → GS.Reachable u v := by
          intro c hc hne x y w
          induction w with
          | nil =>
            intro _ u v hxu hyv
            have : u = v := hemb_inj (hxu.symm.trans hyv)
            subst this; exact SimpleGraph.Reachable.refl _
          | @cons x₁ x₂ _ hadj _ ih =>
            intro hx₁ u v hxu hyv
            have hx₂ : x₂ ∈ c.supp := by
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₁ ⊢
              exact (SimpleGraph.ConnectedComponent.eq.mpr
                (SimpleGraph.Adj.reachable hadj).symm).trans hx₁
            obtain ⟨z, hx₂z, _, hzS⟩ := hc_in_T c hc hne x₂ hx₂
            let zv : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨z, ⟨trivial, hzS⟩⟩
            have hx₂eq : x₂ = emb zv := Subtype.ext hx₂z
            have hstep : GS.Adj u zv := by
              have hgaux : Gaux.Adj x₁.1 x₂.1 :=
                (SimpleGraph.Subgraph.deleteVerts_adj.mp hadj).2.2.2.2
              rw [hxu, hx₂eq] at hgaux
              exact SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, u.2.2, by simp, zv.2.2, hgaux⟩)
            exact (SimpleGraph.Adj.reachable hstep).trans (ih hx₂ zv v hx₂eq hyv)
        let goodGS : Set GS.ConnectedComponent := {c' ∈ GS.oddComponents | ∀ y ∈ c'.supp, y.1 ∈ T}
        have hmap : ∀ c ∈ H.oddComponents \ {c0}, ∃ c' ∈ goodGS,
            ∀ u : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts,
              u ∈ c'.supp ↔ emb u ∈ c.supp := by
          intro c hc
          have hco : c ∈ H.oddComponents := hc.1
          have hne : c ≠ c0 := hc.2
          obtain ⟨x0, hx0⟩ := c.nonempty_supp
          obtain ⟨u0, hx0u, _, hu0S⟩ := hc_in_T c hco hne x0 hx0
          let u0v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨u0, ⟨trivial, hu0S⟩⟩
          have hx0eq : x0 = emb u0v := Subtype.ext hx0u
          let c' : GS.ConnectedComponent := GS.connectedComponentMk u0v
          have hsupp_iff : ∀ u : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts,
              u ∈ c'.supp ↔ emb u ∈ c.supp := by
            intro u
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
              SimpleGraph.ConnectedComponent.mem_supp_iff]
            have hcx0 : c = H.connectedComponentMk (emb u0v) :=
              hx0eq ▸ ((SimpleGraph.ConnectedComponent.mem_supp_iff c x0).mp hx0).symm
            rw [hcx0]
            simp only [c', SimpleGraph.ConnectedComponent.eq]
            constructor
            · intro hr; exact hlift_reach u u0v hr
            · intro ⟨w⟩
              have hu_supp : emb u ∈ c.supp := by
                rw [SimpleGraph.ConnectedComponent.mem_supp_iff, hcx0,
                  SimpleGraph.ConnectedComponent.eq]
                exact ⟨w⟩
              exact hproj_walk c hco hne (emb u) (emb u0v) w hu_supp u u0v rfl rfl
          have himg : emb '' c'.supp = c.supp := by
            ext x; constructor
            · rintro ⟨u, hu, rfl⟩; exact (hsupp_iff u).mp hu
            · intro hx
              obtain ⟨u, hxu, _, huS⟩ := hc_in_T c hco hne x hx
              let uv : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨u, ⟨trivial, huS⟩⟩
              have hxeq : x = emb uv := Subtype.ext hxu
              exact ⟨uv, (hsupp_iff uv).mpr (hxeq ▸ hx), hxeq.symm⟩
          have hcard_eq : Nat.card c'.supp = Nat.card c.supp := by
            rw [← himg, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
              Set.ncard_image_of_injective _ hemb_inj]
          have hc'odd : c' ∈ GS.oddComponents := by
            show Odd (Nat.card c'.supp)
            rw [hcard_eq]
            exact hco
          have hc'T : ∀ y ∈ c'.supp, y.1 ∈ T := by
            intro y hy
            obtain ⟨u, heq, huT, _⟩ := hc_in_T c hco hne (emb y) ((hsupp_iff y).mp hy)
            have : y.1 = u := Sum.inl.inj heq
            exact this ▸ huT
          exact ⟨c', ⟨hc'odd, hc'T⟩, hsupp_iff⟩
        let DiffSet : Set H.ConnectedComponent := H.oddComponents \ {c0}
        let f : DiffSet → GS.ConnectedComponent :=
          fun c => Classical.choose (hmap c.1 c.2)
        have hf_mem : ∀ c : DiffSet, f c ∈ goodGS :=
          fun c => (Classical.choose_spec (hmap c.1 c.2)).1
        have hf_inj : Function.Injective f := by
          intro c₁ c₂ heq
          apply Subtype.ext
          obtain ⟨x₁, hx₁⟩ := c₁.1.nonempty_supp
          obtain ⟨u₁, hx₁u, _, hu₁S⟩ := hc_in_T c₁.1 c₁.2.1 c₁.2.2 x₁ hx₁
          let u₁v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨u₁, ⟨trivial, hu₁S⟩⟩
          have hx₁eq : x₁ = emb u₁v := Subtype.ext hx₁u
          have hu₁_c₁ : u₁v ∈ (f c₁).supp :=
            ((Classical.choose_spec (hmap c₁.1 c₁.2)).2 u₁v).mpr (hx₁eq ▸ hx₁)
          have hu₁_c₁' : u₁v ∈ (f c₂).supp := by rw [← heq]; exact hu₁_c₁
          have hu₁_c₂ : emb u₁v ∈ c₂.1.supp :=
            ((Classical.choose_spec (hmap c₂.1 c₂.2)).2 u₁v).mp hu₁_c₁'
          have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₁.1 (emb u₁v)).mp (hx₁eq ▸ hx₁)
          have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₂.1 (emb u₁v)).mp hu₁_c₂
          exact h1.symm.trans h2
        have hcard_diff : DiffSet.ncard ≤ goodGS.ncard := by
          rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
          let g : DiffSet → goodGS := fun c => ⟨f c, hf_mem c⟩
          have hg_inj : Function.Injective g := fun _ _ h => hf_inj (congrArg Subtype.val h)
          exact natCard_le_of_inj g hg_inj
        have hcard_tot : H.oddComponents.ncard ≤ goodGS.ncard + 1 := by
          have hsub : H.oddComponents ⊆ DiffSet ∪ {c0} := by
            intro c hc; by_cases h : c = c0
            · exact Or.inr h
            · exact Or.inl ⟨hc, h⟩
          calc H.oddComponents.ncard
              ≤ (DiffSet ∪ {c0}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            _ ≤ DiffSet.ncard + ({c0} : Set _).ncard := Set.ncard_union_le _ _
            _ = DiffSet.ncard + 1 := by rw [Set.ncard_singleton]
            _ ≤ goodGS.ncard + 1 := Nat.add_le_add_right hcard_diff 1
        have hgood_le : goodGS.ncard ≤ S.card + d := htutte S
        omega
      · push Not at hmiss_D
        have hU_big : d + D ≤ U.ncard := by
          let B : Set W := ((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ) ∪
            ((fun j : Fin D => Sum.inr (Sum.inr j)) '' Set.univ)
          have hBU : B ⊆ U := by
            rintro x (⟨i, _, rfl⟩ | ⟨j, _, rfl⟩)
            · exact hmiss_d i
            · exact hmiss_D j
          have hdisj : Disjoint (((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ) : Set W)
              (((fun j : Fin D => Sum.inr (Sum.inr j)) '' Set.univ) : Set W) := by
            rw [Set.disjoint_left]
            rintro _ ⟨i, _, rfl⟩ ⟨j, _, h⟩; cases h
          have hcardB : B.ncard = d + D := by
            rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
            rw [Set.ncard_image_of_injective _ (fun a b h => Sum.inl.inj (Sum.inr.inj h)),
              Set.ncard_image_of_injective _ (fun a b h => Sum.inr.inj (Sum.inr.inj h)),
              Set.ncard_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
              Fintype.card_fin, Fintype.card_fin]
          rw [← hcardB]
          exact Set.ncard_le_ncard hBU (Set.toFinite _)
        let OC : Set H.ConnectedComponent := H.oddComponents
        have hodd_le_verts : OC.ncard ≤ Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts := by
          rw [← Nat.card_coe_set_eq]
          let pick : OC → ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
            fun c => Classical.choose c.1.nonempty_supp
          have hpick_inj : Function.Injective pick := by
            intro c₁ c₂ heq
            apply Subtype.ext
            have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₁.1 (pick c₁)).mp
              (Classical.choose_spec c₁.1.nonempty_supp)
            have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₂.1 (pick c₂)).mp
              (Classical.choose_spec c₂.1.nonempty_supp)
            rw [heq] at h1
            exact h1.symm.trans h2
          exact natCard_le_of_inj pick hpick_inj
        have hverts_le_N : Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts ≤ N := by
          let proj : ((⊤ : Gaux.Subgraph).deleteVerts U).verts → V := fun x =>
            match hx : x.1 with
            | Sum.inl v => v
            | Sum.inr (Sum.inl a) => (x.2.2 (hx ▸ hmiss_d a)).elim
            | Sum.inr (Sum.inr j) => (x.2.2 (hx ▸ hmiss_D j)).elim
          have hproj_val : ∀ (x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts),
              Sum.inl (proj x) = x.1 := by
            rintro ⟨w, hw⟩
            rcases w with u | (a | j)
            · rfl
            · exact (hw.2 (hmiss_d a)).elim
            · exact (hw.2 (hmiss_D j)).elim
          have hproj_inj : Function.Injective proj := by
            intro x y hxy
            apply Subtype.ext
            rw [← hproj_val x, ← hproj_val y, hxy]
          exact (natCard_le_of_inj proj hproj_inj).trans (by rw [Nat.card_eq_fintype_card])
        dsimp only [D, OC] at hU_big hodd_le_verts
        omega
  -- Apply Mathlib's Tutte theorem to Gaux
  obtain ⟨Maux, hMaux⟩ := SimpleGraph.tutte.mpr hno_viol
  have hMaux_match : Maux.IsMatching := hMaux.1
  have hMaux_span : Maux.IsSpanning := hMaux.2
  let partnerAux : W → W := fun u => Classical.choose (hMaux_match (hMaux_span u))
  have hpartner_adj : ∀ u : W, Maux.Adj u (partnerAux u) :=
    fun u => (Classical.choose_spec (hMaux_match (hMaux_span u))).1
  have hpartner_uniq : ∀ u v : W, Maux.Adj u v → v = partnerAux u :=
    fun u v h => (Classical.choose_spec (hMaux_match (hMaux_span u))).2 v h
  let f : V → Option V := fun u =>
    match partnerAux (Sum.inl u) with
    | Sum.inl v => some v
    | Sum.inr _ => none
  have hf_match : IsMatchFn G f := by
    intro u v huv
    dsimp only [f] at huv
    cases hw : partnerAux (Sum.inl u) with
    | inl v' =>
      rw [hw] at huv
      have hv_eq : v' = v := Option.some.inj huv
      subst hv_eq
      have hadjM : Maux.Adj (Sum.inl u) (Sum.inl v') := hw ▸ hpartner_adj (Sum.inl u)
      refine ⟨Maux.adj_sub hadjM, ?_⟩
      dsimp only [f]
      have hback : partnerAux (Sum.inl v') = Sum.inl u := (hpartner_uniq (Sum.inl v') (Sum.inl u) hadjM.symm).symm
      rw [hback]
    | inr _ => rw [hw] at huv; cases huv
  refine ⟨f, hf_match, ?_⟩
  let missT := T.filter (fun v => (f v).isNone)
  have hmap_d : ∀ v ∈ missT, ∃ i : Fin d, partnerAux (Sum.inl v) = Sum.inr (Sum.inl i) := by
    intro v hv
    obtain ⟨hvT, hvnone⟩ := Finset.mem_filter.mp hv
    cases hw : partnerAux (Sum.inl v) with
    | inl u =>
      exfalso; dsimp only [f] at hvnone; rw [hw] at hvnone; simp at hvnone
    | inr r =>
      cases r with
      | inl i => exact ⟨i, rfl⟩
      | inr j =>
        exfalso
        have hadjG : Gaux.Adj (Sum.inl v) (Sum.inr (Sum.inr j)) :=
          Maux.adj_sub (hw ▸ hpartner_adj (Sum.inl v))
        exact hadjG hvT
  let g : missT → Fin d := fun v => Classical.choose (hmap_d v.1 v.2)
  have hg_inj : Function.Injective g := by
    intro v₁ v₂ heq
    apply Subtype.ext
    have h1 := Classical.choose_spec (hmap_d v₁.1 v₁.2)
    have h2 := Classical.choose_spec (hmap_d v₂.1 v₂.2)
    have hadj1 : Maux.Adj (Sum.inl v₁.1) (Sum.inr (Sum.inl (g v₁))) :=
      h1 ▸ hpartner_adj (Sum.inl v₁.1)
    have hadj2 : Maux.Adj (Sum.inl v₂.1) (Sum.inr (Sum.inl (g v₁))) :=
      heq ▸ (h2 ▸ hpartner_adj (Sum.inl v₂.1))
    have heq_inl : Sum.inl v₁.1 = Sum.inl v₂.1 :=
      (hMaux_match (hMaux_span (Sum.inr (Sum.inl (g v₁))))).unique hadj1.symm hadj2.symm
    exact Sum.inl.inj heq_inl
  have hcard : missT.card ≤ d := by
    have h := Fintype.card_le_of_injective g hg_inj
    simpa only [Fintype.card_coe, Fintype.card_fin] using h
  exact hcard

/- ============================================================================
   SECTION 2: SYMMETRIC-DIFFERENCE COMPONENT SWAPPING (ZERO-WALK DESIGN)
   ============================================================================ -/

/-- Symmetric-difference adjacency between two partial involution matchings `f₁` and `f₂`. -/
private def AltAdj {V : Type*} (f₁ f₂ : V → Option V) (u v : V) : Prop :=
  (f₁ u = some v ∧ f₂ u ≠ some v) ∨ (f₂ u = some v ∧ f₁ u ≠ some v)

/-- Connected component reachability in `f₁ △ f₂`. -/
private def AltReach {V : Type*} (f₁ f₂ : V → Option V) (u v : V) : Prop :=
  Relation.ReflTransGen (AltAdj f₁ f₂) u v

lemma altAdj_symm {V : Type*} {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) {u v : V}
    (h : AltAdj f₁ f₂ u v) : AltAdj f₁ f₂ v u := by
  rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · left; refine ⟨(hf₁ u v h1).2, fun hvu => h2 (hf₂ v u hvu).2⟩
  · right; refine ⟨(hf₂ u v h2).2, fun hvu => h1 (hf₁ v u hvu).2⟩

lemma altReach_symm {V : Type*} {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) {u v : V}
    (h : AltReach f₁ f₂ u v) : AltReach f₁ f₂ v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (altAdj_symm hf₁ hf₂ hstep) ih

lemma altReach_trans {V : Type*} {f₁ f₂ : V → Option V} {u v w : V}
    (h1 : AltReach f₁ f₂ u v) (h2 : AltReach f₁ f₂ v w) : AltReach f₁ f₂ u w :=
  Relation.ReflTransGen.trans h1 h2

/-- Swap `f₁` to `f₂` on the connected component of `x` in `f₁ △ f₂`. -/
private def swapComp {V : Type*} (f₁ f₂ : V → Option V) (x : V) : V → Option V :=
  fun v => if AltReach f₁ f₂ x v then f₂ v else f₁ v

lemma isMatchFn_swapComp {V : Type*} {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) (x : V) :
    IsMatchFn G (swapComp f₁ f₂ x) := by
  intro u v huv
  dsimp only [swapComp] at huv ⊢
  by_cases hu : AltReach f₁ f₂ x u
  · rw [if_pos hu] at huv
    refine ⟨(hf₂ u v huv).1, ?_⟩
    by_cases h1 : f₁ u = some v
    · split_ifs
      · exact (hf₂ u v huv).2
      · exact (hf₁ u v h1).2
    · have hv : AltReach f₁ f₂ x v := altReach_trans hu (Relation.ReflTransGen.single (Or.inr ⟨huv, h1⟩))
      rw [if_pos hv]
      exact (hf₂ u v huv).2
  · rw [if_neg hu] at huv
    refine ⟨(hf₁ u v huv).1, ?_⟩
    by_cases h2 : f₂ u = some v
    · split_ifs
      · exact (hf₂ u v h2).2
      · exact (hf₁ u v huv).2
    · have hv : ¬ AltReach f₁ f₂ x v := fun hv =>
        hu (altReach_trans hv (Relation.ReflTransGen.single (altAdj_symm hf₁ hf₂ (Or.inl ⟨huv, h2⟩))))
      rw [if_neg hv]
      exact (hf₁ u v huv).2

/-- The connected component of `x` in `f₁ △ f₂`. -/
private def altComp {V : Type*} [Fintype V] (f₁ f₂ : V → Option V) (x : V) : Finset V :=
  Finset.univ.filter (fun v => AltReach f₁ f₂ x v)

/-- Degree of a vertex in `AltAdj f₁ f₂`. -/
private def altDeg {V : Type*} [Fintype V] (f₁ f₂ : V → Option V) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => AltAdj f₁ f₂ v w)).card

lemma altDeg_le_two {V : Type*} [Fintype V] (f₁ f₂ : V → Option V) (v : V) :
    altDeg f₁ f₂ v ≤ 2 := by
  let S := (f₁ v).toFinset ∪ (f₂ v).toFinset
  have hsub : Finset.univ.filter (fun w => AltAdj f₁ f₂ v w) ⊆ S := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Finset.mem_union_left _ (by simp [h1])
    · exact Finset.mem_union_right _ (by simp [h2])
  calc altDeg f₁ f₂ v ≤ S.card := Finset.card_le_card hsub
    _ ≤ (f₁ v).toFinset.card + (f₂ v).toFinset.card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (option_toFinset_card_le_one _) (option_toFinset_card_le_one _)
    _ = 2 := rfl

lemma altDeg_le_one_of_isNone_left {V : Type*} [Fintype V] (f₁ f₂ : V → Option V) {v : V}
    (h1 : f₁ v = none) : altDeg f₁ f₂ v ≤ 1 := by
  have hsub : Finset.univ.filter (fun w => AltAdj f₁ f₂ v w) ⊆ (f₂ v).toFinset := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h1] at h; cases h
    · simp [h]
  exact (Finset.card_le_card hsub).trans (option_toFinset_card_le_one _)

lemma altDeg_le_one_of_isNone_right {V : Type*} [Fintype V] (f₁ f₂ : V → Option V) {v : V}
    (h2 : f₂ v = none) : altDeg f₁ f₂ v ≤ 1 := by
  have hsub : Finset.univ.filter (fun w => AltAdj f₁ f₂ v w) ⊆ (f₁ v).toFinset := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨h, _⟩ | ⟨h, _⟩
    · simp [h]
    · rw [h2] at h; cases h
  exact (Finset.card_le_card hsub).trans (option_toFinset_card_le_one _)

/-- In any finite connected symmetric irreflexive graph on `K`, `∑_{v ∈ K} deg(v) ≥ 2 * (|K| - 1)`. -/
private lemma sum_deg_ge_connected {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (hsymm : ∀ u v, adj u v → adj v u)
    (K : Finset V) (hKne : K.Nonempty)
    (hclosed : ∀ u ∈ K, ∀ v, adj u v → v ∈ K)
    (hconn : ∀ u ∈ K, ∀ v ∈ K, Relation.ReflTransGen adj u v) :
    2 * (K.card - 1) ≤ ∑ v ∈ K, (K.filter (fun w => adj v w)).card := by
  suffices h : ∀ k : ℕ, 1 ≤ k → k ≤ K.card →
      ∃ A : Finset V, A ⊆ K ∧ A.card = k ∧
        2 * (k - 1) ≤ ∑ v ∈ A, (A.filter (fun w => adj v w)).card by
    obtain ⟨A, hAK, hAcard, hsum⟩ := h K.card (Finset.card_pos.mpr hKne) le_rfl
    have hAeq : A = K := Finset.eq_of_subset_of_card_le hAK (le_of_eq hAcard.symm)
    rw [hAeq] at hsum
    exact hsum
  intro k hk1 hkK
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      obtain ⟨v₀, hv₀⟩ := hKne
      exact ⟨{v₀}, Finset.singleton_subset_iff.mpr hv₀, Finset.card_singleton v₀, by simp⟩
    · obtain ⟨A, hAK, hAcard, hAsum⟩ := ih (by omega) (by omega)
      have hne_diff : (K \ A).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hKA : K ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hKA
        omega
      have hex_edge : ∃ u ∈ A, ∃ w ∈ K \ A, adj u w := by
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        obtain ⟨w₀, hw₀⟩ := hne_diff
        have hr : Relation.ReflTransGen adj u₀ w₀ := hconn u₀ (hAK hu₀) w₀ (Finset.mem_sdiff.mp hw₀).1
        have hstep : ∀ y, Relation.ReflTransGen adj u₀ y → y ∈ K \ A →
            ∃ u ∈ A, ∃ w ∈ K \ A, adj u w := by
          intro y hry
          induction hry with
          | refl => intro h; exact ((Finset.mem_sdiff.mp h).2 hu₀).elim
          | @tail b c _ hbc ih2 =>
            intro hc
            by_cases hbA : b ∈ A
            · exact ⟨b, hbA, c, hc, hbc⟩
            · have hbK : b ∈ K := hclosed c (Finset.mem_sdiff.mp hc).1 b (hsymm b c hbc)
              exact ih2 (Finset.mem_sdiff.mpr ⟨hbK, hbA⟩)
        exact hstep w₀ hr hw₀
      obtain ⟨u, huA, w, hwKA, huw⟩ := hex_edge
      have hwK : w ∈ K := (Finset.mem_sdiff.mp hwKA).1
      have hwA : w ∉ A := (Finset.mem_sdiff.mp hwKA).2
      refine ⟨insert w A, Finset.insert_subset_iff.mpr ⟨hwK, hAK⟩,
        by rw [Finset.card_insert_of_notMem hwA, hAcard], ?_⟩
      rw [Finset.sum_insert hwA]
      have hw_deg : 1 ≤ ((insert w A).filter (fun z => adj w z)).card := by
        apply Finset.card_pos.mpr
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem huA, hsymm u w huw⟩⟩
      have hA_gain : (∑ v ∈ A, (A.filter (fun z => adj v z)).card) + 1 ≤
          ∑ v ∈ A, ((insert w A).filter (fun z => adj v z)).card := by
        have h1 : ∀ v ∈ A, (A.filter (fun z => adj v z)).card ≤
            ((insert w A).filter (fun z => adj v z)).card := fun v _ =>
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert w A))
        have hu_strict : (A.filter (fun z => adj u z)).card + 1 ≤
            ((insert w A).filter (fun z => adj u z)).card := by
          have hsub : insert w (A.filter (fun z => adj u z)) ⊆
              (insert w A).filter (fun z => adj u z) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, huw⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mp hz').1,
                (Finset.mem_filter.mp hz').2⟩
          have hw_not : w ∉ A.filter (fun z => adj u z) := fun h => hwA (Finset.mem_filter.mp h).1
          calc (A.filter (fun z => adj u z)).card + 1
              = (insert w (A.filter (fun z => adj u z))).card := (Finset.card_insert_of_notMem hw_not).symm
            _ ≤ ((insert w A).filter (fun z => adj u z)).card := Finset.card_le_card hsub
        rw [← Finset.add_sum_erase _ _ huA, ← Finset.add_sum_erase _ _ huA]
        have hrest : ∑ v ∈ A.erase u, (A.filter (fun z => adj v z)).card ≤
            ∑ v ∈ A.erase u, ((insert w A).filter (fun z => adj v z)).card :=
          Finset.sum_le_sum fun v hv => h1 v (Finset.mem_of_mem_erase hv)
        omega
      omega

/-- Every connected component of `f₁ △ f₂` has at most 2 endpoints (vertices where exactly one of
`f₁, f₂` is `some`). -/
lemma card_altComp_endpoints_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) (x : V) :
    ((altComp f₁ f₂ x).filter (fun v => (f₁ v).isNone ∧ (f₂ v).isSome)).card +
    ((altComp f₁ f₂ x).filter (fun v => (f₁ v).isSome ∧ (f₂ v).isNone)).card ≤ 2 := by
  set K := altComp f₁ f₂ x
  set E₂ := K.filter (fun v => (f₁ v).isNone ∧ (f₂ v).isSome)
  set E₁ := K.filter (fun v => (f₁ v).isSome ∧ (f₂ v).isNone)
  set L := E₂ ∪ E₁
  have hdisj : Disjoint E₂ E₁ := by
    rw [Finset.disjoint_left]
    intro v h2 h1
    have a := (Finset.mem_filter.mp h2).2.1
    have b := (Finset.mem_filter.mp h1).2.1
    cases hfv : f₁ v <;> simp [hfv] at a b
  rw [← Finset.card_union_of_disjoint hdisj]
  change L.card ≤ 2
  have hLsub : L ⊆ K := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hKclosed : ∀ u ∈ K, ∀ v, AltAdj f₁ f₂ u v → v ∈ K := by
    intro u hu v huv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      altReach_trans (Finset.mem_filter.mp hu).2 (Relation.ReflTransGen.single huv)⟩
  have hKconn : ∀ u ∈ K, ∀ v ∈ K, Relation.ReflTransGen (AltAdj f₁ f₂) u v := by
    intro u hu v hv
    exact altReach_trans (altReach_symm hf₁ hf₂ (Finset.mem_filter.mp hu).2) (Finset.mem_filter.mp hv).2
  have hKne : K.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
  have hlow := sum_deg_ge_connected (AltAdj f₁ f₂) (fun _ _ h => altAdj_symm hf₁ hf₂ h)
    K hKne hKclosed hKconn
  have hdeg_eq : ∀ v ∈ K, (K.filter (fun w => AltAdj f₁ f₂ v w)).card = altDeg f₁ f₂ v := by
    intro v hv
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hKclosed v hv w h, h⟩⟩
  have hlow' : 2 * (K.card - 1) ≤ ∑ v ∈ K, altDeg f₁ f₂ v := by
    simpa only [Finset.sum_congr rfl hdeg_eq] using hlow
  have hLdeg : ∀ v ∈ L, altDeg f₁ f₂ v ≤ 1 := by
    intro v hv
    rcases Finset.mem_union.mp hv with h2 | h1
    · exact altDeg_le_one_of_isNone_left f₁ f₂ (Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp h2).2.1)
    · exact altDeg_le_one_of_isNone_right f₁ f₂ (Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp h1).2.2)
  have hsplit : ∑ v ∈ K, altDeg f₁ f₂ v = (∑ v ∈ L, altDeg f₁ f₂ v) + ∑ v ∈ K \ L, altDeg f₁ f₂ v :=
    (Finset.sum_sdiff hLsub).symm.trans (add_comm _ _)
  have hup1 : ∑ v ∈ L, altDeg f₁ f₂ v ≤ L.card := by
    calc ∑ v ∈ L, altDeg f₁ f₂ v ≤ ∑ _v ∈ L, 1 := Finset.sum_le_sum hLdeg
      _ = L.card := by simp
  have hup2 : ∑ v ∈ K \ L, altDeg f₁ f₂ v ≤ 2 * (K \ L).card := by
    calc ∑ v ∈ K \ L, altDeg f₁ f₂ v ≤ ∑ _v ∈ K \ L, 2 := Finset.sum_le_sum (fun v _ => altDeg_le_two f₁ f₂ v)
      _ = 2 * (K \ L).card := by simp [mul_comm]
  have hcard_sdiff : (K \ L).card + L.card = K.card := Finset.card_sdiff_add_card_eq_card hLsub
  have hKpos : 1 ≤ K.card := Finset.card_pos.mpr hKne
  omega

/-- Number of vertices covered by a matching `f`. -/
private def coveredCount {V : Type*} [Fintype V] (f : V → Option V) : ℕ :=
  (Finset.univ.filter (fun v => (f v).isSome)).card

/-- Key structural dichotomy for swapping `altComp f₁ f₂ x` when `f₁ x = none` and `(f₂ x).isSome`. -/
lemma swapComp_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂)
    {x : V} (hx1 : (f₁ x).isNone) (hx2 : (f₂ x).isSome) :
    coveredCount f₁ < coveredCount (swapComp f₁ f₂ x) ∨
      ∃ y : V, y ≠ x ∧ AltReach f₁ f₂ x y ∧ (f₁ y).isSome ∧ (f₂ y).isNone ∧
        coveredCount (swapComp f₁ f₂ x) = coveredCount f₁ ∧
        (swapComp f₁ f₂ x x).isSome ∧ (swapComp f₁ f₂ x y).isNone ∧
        (∀ v : V, v ≠ x → v ≠ y → ((swapComp f₁ f₂ x v).isSome ↔ (f₁ v).isSome)) := by
  set f' := swapComp f₁ f₂ x
  set K := altComp f₁ f₂ x
  set E₂ := K.filter (fun v => (f₁ v).isNone ∧ (f₂ v).isSome)
  set E₁ := K.filter (fun v => (f₁ v).isSome ∧ (f₂ v).isNone)
  have hbound : E₂.card + E₁.card ≤ 2 := card_altComp_endpoints_le_two hf₁ hf₂ x
  have hxE₂ : x ∈ E₂ := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩, hx1, hx2⟩
  have hE₂pos : 1 ≤ E₂.card := Finset.card_pos.mpr ⟨x, hxE₂⟩
  set C₁ := Finset.univ.filter (fun v => (f₁ v).isSome)
  set C' := Finset.univ.filter (fun v => (f' v).isSome)
  have hC'_sdiff : C' \ C₁ = E₂ := by
    ext v; simp only [C', C₁, E₂, K, altComp, f', swapComp, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hr : AltReach f₁ f₂ x v
    · simp only [if_pos hr, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none]; tauto
    · simp only [if_neg hr]; tauto
  have hC₁_sdiff : C₁ \ C' = E₁ := by
    ext v; simp only [C', C₁, E₁, K, altComp, f', swapComp, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hr : AltReach f₁ f₂ x v
    · simp only [if_pos hr, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none]; tauto
    · simp only [if_neg hr]; tauto
  have hbal : C'.card + E₁.card = C₁.card + E₂.card := by
    have h1 := Finset.card_sdiff_add_card_inter C' C₁
    have h2 := Finset.card_sdiff_add_card_inter C₁ C'
    rw [hC'_sdiff] at h1
    rw [hC₁_sdiff, Finset.inter_comm] at h2
    omega
  by_cases hE₁0 : E₁.card = 0
  · left; show C₁.card < C'.card; omega
  · have hE₁1 : E₁.card = 1 := by omega
    have hE₂1 : E₂.card = 1 := by omega
    obtain ⟨y, hyE₁⟩ := Finset.card_eq_one.mp hE₁1
    have hy_mem : y ∈ E₁ := by rw [hyE₁]; exact Finset.mem_singleton_self y
    have hyK : AltReach f₁ f₂ x y := (Finset.mem_filter.mp (Finset.mem_filter.mp hy_mem).1).2
    have hy1 : (f₁ y).isSome := (Finset.mem_filter.mp hy_mem).2.1
    have hy2 : (f₂ y).isNone := (Finset.mem_filter.mp hy_mem).2.2
    have hyx : y ≠ x := by
      intro h; subst h; cases hfv : f₁ y <;> simp [hfv] at hx1 hy1
    have hE₂_eq : E₂ = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hxE₂, fun z hz => by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hE₂1
      rw [hw] at hxE₂ hz
      rw [Finset.mem_singleton.mp hz, Finset.mem_singleton.mp hxE₂]⟩
    right
    refine ⟨y, hyx, hyK, hy1, hy2, by show C'.card = C₁.card; omega, ?_, ?_, ?_⟩
    · dsimp only [f', swapComp]
      have hrefl : AltReach f₁ f₂ x x := Relation.ReflTransGen.refl
      rw [if_pos hrefl]; exact hx2
    · dsimp only [f', swapComp]; rw [if_pos hyK]; exact hy2
    · intro v hvx hvy
      by_cases h1 : (f₁ v).isSome
      · by_cases h' : (f' v).isSome
        · simp [h1, h']
        · exfalso
          have hvE₁ : v ∈ E₁ := by
            rw [← hC₁_sdiff]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
              fun hm => h' (Finset.mem_filter.mp hm).2⟩
          rw [hyE₁] at hvE₁
          exact hvy (Finset.mem_singleton.mp hvE₁)
      · by_cases h' : (f' v).isSome
        · exfalso
          have hvE₂ : v ∈ E₂ := by
            rw [← hC'_sdiff]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩,
              fun hm => h1 (Finset.mem_filter.mp hm).2⟩
          rw [hE₂_eq] at hvE₂
          exact hvx (Finset.mem_singleton.mp hvE₂)
        · simp [h1, h']

/-- Pigeonhole multi-component version (Place 2). -/
lemma swapComp_pigeonhole {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂)
    (hmax : ∀ x : V, coveredCount (swapComp f₁ f₂ x) ≤ coveredCount f₁)
    (A : Finset V)
    (hmore : (A.filter (fun v => (f₂ v).isNone)).card < (A.filter (fun v => (f₁ v).isNone)).card) :
    ∃ x y : V, x ∈ A ∧ y ∉ A ∧ y ≠ x ∧
      (f₁ x).isNone ∧ (f₁ y).isSome ∧
      coveredCount (swapComp f₁ f₂ x) = coveredCount f₁ ∧
      (swapComp f₁ f₂ x x).isSome ∧ (swapComp f₁ f₂ x y).isNone ∧
      (∀ v : V, v ≠ x → v ≠ y → ((swapComp f₁ f₂ x v).isSome ↔ (f₁ v).isSome)) := by
  set X := A.filter (fun v => (f₁ v).isNone ∧ (f₂ v).isSome)
  set Y := A.filter (fun v => (f₁ v).isSome ∧ (f₂ v).isNone)
  have hXY : Y.card < X.card := by
    set B₁ := A.filter (fun v => (f₁ v).isNone)
    set B₂ := A.filter (fun v => (f₂ v).isNone)
    have h1 : B₁ \ B₂ = X := by
      ext v; simp only [B₁, B₂, X, Finset.mem_sdiff, Finset.mem_filter]
      cases f₁ v <;> cases f₂ v <;> simp
    have h2 : B₂ \ B₁ = Y := by
      ext v; simp only [B₁, B₂, Y, Finset.mem_sdiff, Finset.mem_filter]
      cases f₁ v <;> cases f₂ v <;> simp
    have hs1 := Finset.card_sdiff_add_card_inter B₁ B₂
    have hs2 := Finset.card_sdiff_add_card_inter B₂ B₁
    rw [h1] at hs1; rw [h2, Finset.inter_comm] at hs2
    omega
  have hex_y : ∀ x ∈ X, ∃ y : V, y ≠ x ∧ AltReach f₁ f₂ x y ∧ (f₁ y).isSome ∧ (f₂ y).isNone ∧
      coveredCount (swapComp f₁ f₂ x) = coveredCount f₁ ∧
      (swapComp f₁ f₂ x x).isSome ∧ (swapComp f₁ f₂ x y).isNone ∧
      (∀ v : V, v ≠ x → v ≠ y → ((swapComp f₁ f₂ x v).isSome ↔ (f₁ v).isSome)) := by
    intro x hx
    have hx1 := (Finset.mem_filter.mp hx).2.1
    have hx2 := (Finset.mem_filter.mp hx).2.2
    rcases swapComp_dichotomy hf₁ hf₂ hx1 hx2 with hlt | hex
    · exfalso; exact (not_lt_of_ge (hmax x)) hlt
    · exact hex
  let partner : V → V := fun x => if hx : x ∈ X then Classical.choose (hex_y x hx) else x
  have hpartner_inj : Set.InjOn partner (X : Set V) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁' : x₁ ∈ X := hx₁
    have hx₂' : x₂ ∈ X := hx₂
    dsimp only [partner] at heq
    rw [dif_pos hx₁', dif_pos hx₂'] at heq
    set y₁ := Classical.choose (hex_y x₁ hx₁')
    set y₂ := Classical.choose (hex_y x₂ hx₂')
    have hs₁ := Classical.choose_spec (hex_y x₁ hx₁')
    have hs₂ := Classical.choose_spec (hex_y x₂ hx₂')
    have hreach2 : AltReach f₁ f₂ y₁ x₂ := by
      rw [heq]; exact altReach_symm hf₁ hf₂ hs₂.2.1
    have hreach : AltReach f₁ f₂ x₁ x₂ := altReach_trans hs₁.2.1 hreach2
    by_contra hne
    have hbound := card_altComp_endpoints_le_two hf₁ hf₂ x₁
    set K := altComp f₁ f₂ x₁
    set E₂ := K.filter (fun v => (f₁ v).isNone ∧ (f₂ v).isSome)
    set E₁ := K.filter (fun v => (f₁ v).isSome ∧ (f₂ v).isNone)
    have hx₁E₂ : x₁ ∈ E₂ := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩,
       (Finset.mem_filter.mp hx₁').2⟩
    have hx₂E₂ : x₂ ∈ E₂ := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩,
       (Finset.mem_filter.mp hx₂').2⟩
    have hy₁E₁ : y₁ ∈ E₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁.2.1⟩, hs₁.2.2.1, hs₁.2.2.2.1⟩
    have hE₂ge2 : 2 ≤ E₂.card := by
      have hsub : ({x₁, x₂} : Finset V) ⊆ E₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
    have hE₁ge1 : 1 ≤ E₁.card := Finset.card_pos.mpr ⟨y₁, hy₁E₁⟩
    omega
  have himg_card : (X.image partner).card = X.card := Finset.card_image_of_injOn hpartner_inj
  have hlt : Y.card < (X.image partner).card := by omega
  obtain ⟨y, hy_img, hy_notY⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hy_img
  dsimp only [partner] at hy_notY
  rw [dif_pos hxX] at hy_notY
  set y0 := Classical.choose (hex_y x hxX)
  have hs := Classical.choose_spec (hex_y x hxX)
  have hy_notA : y0 ∉ A := by
    intro hyA
    exact hy_notY (Finset.mem_filter.mpr ⟨hyA, hs.2.2.1, hs.2.2.2.1⟩)
  exact ⟨x, y0, (Finset.mem_filter.mp hxX).1, hy_notA, hs.1,
    (Finset.mem_filter.mp hxX).2.1, hs.2.2.1, hs.2.2.2.2⟩

/- ============================================================================
   SECTION 3: CONCAVE-PARABOLA TUTTE DEGREE BOUND
   ============================================================================ -/

lemma tutteset_component_size_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T S : Finset V) (D : ℕ)
    (hdeg : ∀ v ∈ T, D ≤ (Finset.univ.filter (fun w => G.Adj v w)).card) :
    let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
    let good := {c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}
    good.ncard * max 1 (D + 1 - S.card) + S.card ≤ Fintype.card V := by
  intro GS good
  let goodF : Finset GS.ConnectedComponent := (Set.toFinite good).toFinset
  have hgood_card : goodF.card = good.ncard :=
    (Set.ncard_eq_toFinset_card good (Set.toFinite good)).symm
  let compV (c : GS.ConnectedComponent) : Finset V :=
    Finset.univ.filter (fun v => ∃ hv : v ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts,
      (⟨v, hv⟩ : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts) ∈ c.supp)
  have hdisj : (goodF : Set GS.ConnectedComponent).PairwiseDisjoint compV := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    obtain ⟨hv, h1⟩ := (Finset.mem_filter.mp hv₁).2
    obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hv₂).2
    have e1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₁ ⟨v, hv⟩).mp h1
    have e2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₂ ⟨v, hv⟩).mp h2
    exact hne (e1.symm.trans e2)
  have hsub_compl : goodF.biUnion compV ⊆ Finset.univ \ S := by
    intro v hv
    obtain ⟨c, _, hvc⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hv_del, _⟩ := (Finset.mem_filter.mp hvc).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_del.2⟩
  have hcomp_lb : ∀ c ∈ goodF, max 1 (D + 1 - S.card) ≤ (compV c).card := by
    intro c hc
    have hcg : c ∈ good := (Set.Finite.mem_toFinset _).mp hc
    obtain ⟨x, hx⟩ := c.nonempty_supp
    have hxT : x.1 ∈ T := hcg.2 x hx
    have h1 : 1 ≤ (compV c).card :=
      Finset.card_pos.mpr ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hx⟩⟩
    have hnbr_sub : Finset.univ.filter (fun w => G.Adj x.1 w) ⊆ compV c ∪ S := by
      intro w hw
      have hadj : G.Adj x.1 w := (Finset.mem_filter.mp hw).2
      by_cases hwS : w ∈ S
      · exact Finset.mem_union_right _ hwS
      · refine Finset.mem_union_left _ ?_
        have hw_del : w ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨trivial, hwS⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_del, ?_⟩
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
        have hadj_GS : GS.Adj x ⟨w, hw_del⟩ :=
          SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
            ⟨by simp, x.2.2, by simp, hwS, hadj⟩)
        exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj_GS).symm).trans hx
    have hx_not_nbr : x.1 ∉ Finset.univ.filter (fun w => G.Adj x.1 w) := by
      intro h; exact G.loopless.irrefl x.1 (Finset.mem_filter.mp h).2
    have hnbr_ins : insert x.1 (Finset.univ.filter (fun w => G.Adj x.1 w)) ⊆ compV c ∪ S := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hx⟩)
      · exact hnbr_sub hw'
    have hcard_ins : D + 1 ≤ (compV c).card + S.card := by
      calc D + 1 ≤ (Finset.univ.filter (fun w => G.Adj x.1 w)).card + 1 :=
            Nat.add_le_add_right (hdeg x.1 hxT) 1
        _ = (insert x.1 (Finset.univ.filter (fun w => G.Adj x.1 w))).card :=
            (Finset.card_insert_of_notMem hx_not_nbr).symm
        _ ≤ (compV c ∪ S).card := Finset.card_le_card hnbr_ins
        _ ≤ (compV c).card + S.card := Finset.card_union_le _ _
    omega
  have hsum : goodF.card * max 1 (D + 1 - S.card) ≤ (Finset.univ \ S).card := by
    calc goodF.card * max 1 (D + 1 - S.card)
        = ∑ _c ∈ goodF, max 1 (D + 1 - S.card) := by simp
      _ ≤ ∑ c ∈ goodF, (compV c).card := Finset.sum_le_sum hcomp_lb
      _ = (goodF.biUnion compV).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ \ S).card := Finset.card_le_card hsub_compl
  have hcompl_card : (Finset.univ \ S).card + S.card = Fintype.card V := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
  rw [← hgood_card]
  omega

lemma parabola_contradiction_d0 {h m s r : ℕ} (hm : 2 * m ≤ h) (hs : 1 ≤ s) (hr : s + 1 ≤ r)
    (hpack : r * max 1 (h - m + 1 - s) + s ≤ h) : False := by
  by_cases h1 : s ≤ h - m
  · have hmax : max 1 (h - m + 1 - s) = h - m + 1 - s := by omega
    rw [hmax] at hpack
    have hmul : (s + 1) * (h - m + 1 - s) ≤ r * (h - m + 1 - s) := Nat.mul_le_mul_right _ hr
    have hle : (s + 1) * (h - m + 1 - s) + s ≤ h := by omega
    zify [show s ≤ h - m + 1 by omega, show m ≤ h by omega] at hle hm hs h1
    nlinarith
  · have hmax : max 1 (h - m + 1 - s) = 1 := by omega
    rw [hmax, mul_one] at hpack
    omega

lemma parabola_contradiction_d1 {h m s r : ℕ} (hm : 2 * m + 1 ≤ h) (hr : s + 2 ≤ r)
    (hpack : r * max 1 (h - m - s) + s ≤ h) : False := by
  by_cases h1 : s + 1 ≤ h - m
  · have hmax : max 1 (h - m - s) = h - m - s := by omega
    rw [hmax] at hpack
    have hmul : (s + 2) * (h - m - s) ≤ r * (h - m - s) := Nat.mul_le_mul_right _ hr
    have hle : (s + 2) * (h - m - s) + s ≤ h := by omega
    zify [show s ≤ h - m by omega, show m ≤ h by omega] at hle hm h1
    nlinarith
  · have hmax : max 1 (h - m - s) = 1 := by omega
    rw [hmax, mul_one] at hpack
    omega

/- ============================================================================
   SECTION 4: THE CORE OPT-MCVC THEOREM (GENERAL `m`-COLORING OF `H_{≥3}`)
   ============================================================================ -/

/-- The 2-edge complement graph `G_2 = K_n \ ⋃_{B ∈ H_large} K_B` of a linear family of large blocks. -/
private def compGraph {n : ℕ} (H_large : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∀ B ∈ H_large, ¬ (u ∈ B ∧ v ∈ B)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, fun B hB ⟨hv, hu⟩ => h B hB ⟨hu, hv⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Vertex excess `ex(v) = ∑_{B ∈ H_large, v ∈ B} (|B| - 2)`. -/
private def largeExcess {n : ℕ} (H_large : Finset (Finset (Fin n))) (v : Fin n) : ℕ :=
  ∑ B ∈ H_large.filter (fun B => v ∈ B), (B.card - 2)

lemma compGraph_deg_identity {n : ℕ} (_hn : 1 ≤ n)
    (H_large : Finset (Finset (Fin n)))
    (hsize : ∀ B ∈ H_large, 3 ≤ B.card)
    (hlin : ∀ B₁ ∈ H_large, ∀ B₂ ∈ H_large, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1)
    (v : Fin n) :
    (Finset.univ.filter (fun w => (compGraph H_large).Adj v w)).card +
      (H_large.filter (fun B => v ∈ B)).card + largeExcess H_large v = n - 1 := by
  set Iv := H_large.filter (fun B => v ∈ B)
  set Nv := Finset.univ.filter (fun w => (compGraph H_large).Adj v w)
  set Bv := Iv.biUnion (fun B => B.erase v)
  have hdisj_Iv : (Iv : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v) := by
    intro B₁ h₁ B₂ h₂ hne
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
    have hwv : w ≠ v := (Finset.mem_erase.mp hw₁).1
    have hsub : ({w, v} : Finset (Fin n)) ⊆ B₁ ∩ B₂ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hw₁).2, (Finset.mem_erase.mp hw₂).2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
    have h2 : 2 ≤ (B₁ ∩ B₂).card := (Finset.card_pair hwv).symm ▸ Finset.card_le_card hsub
    have h1 := hlin B₁ (Finset.mem_filter.mp h₁).1 B₂ (Finset.mem_filter.mp h₂).1 hne
    omega
  have hdisj_NB : Disjoint Nv Bv := by
    rw [Finset.disjoint_left]
    intro w hwN hwB
    obtain ⟨B, hBIv, hwBe⟩ := Finset.mem_biUnion.mp hwB
    exact (Finset.mem_filter.mp hwN).2.2 B (Finset.mem_filter.mp hBIv).1
      ⟨(Finset.mem_filter.mp hBIv).2, (Finset.mem_erase.mp hwBe).2⟩
  have hunion : Nv ∪ Bv = Finset.univ.erase v := by
    ext w
    simp only [Nv, Bv, Iv, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro (hadj | ⟨B, _, hwv, _⟩)
      · exact ⟨hadj.1.symm, trivial⟩
      · exact ⟨hwv, trivial⟩
    · rintro ⟨hwv, _⟩
      by_cases hex : ∃ B ∈ H_large, v ∈ B ∧ w ∈ B
      · obtain ⟨B, hB, hvB, hwB⟩ := hex
        exact Or.inr ⟨B, ⟨hB, hvB⟩, hwv, hwB⟩
      · push Not at hex
        exact Or.inl ⟨hwv.symm, fun B hB ⟨hvB, hwB⟩ => hex B hB hvB hwB⟩
  have hBv_card : Bv.card = Iv.card + largeExcess H_large v := by
    rw [Finset.card_biUnion hdisj_Iv, largeExcess]
    have hconst : Iv.card = ∑ _B ∈ Iv, 1 := by simp
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hvB : v ∈ B := (Finset.mem_filter.mp hB).2
    have hB3 : 3 ≤ B.card := hsize B (Finset.mem_filter.mp hB).1
    rw [Finset.card_erase_of_mem hvB]
    omega
  have htot := Finset.card_union_of_disjoint hdisj_NB
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at htot
  omega

/-- A valid tuple of `m` edge-disjoint matchings `N_0, ..., N_{m-1}` in `compGraph H_large`
avoiding the color supports `S c`. -/
private structure ValidMatchings {n m : ℕ} (H_large : Finset (Finset (Fin n)))
    (S : Fin m → Finset (Fin n)) where
  N : Fin m → Fin n → Option (Fin n)
  isMatch : ∀ c : Fin m, IsMatchFn (compGraph H_large) (N c)
  avoids : ∀ (c : Fin m) (u : Fin n), u ∈ S c → N c u = none
  edgeDisj : ∀ (c₁ c₂ : Fin m) (u v : Fin n), N c₁ u = some v → N c₂ u = some v → c₁ = c₂

private def resDeg {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w => (compGraph H_large).Adj v w ∧
    ∀ c : Fin m, F.N c v ≠ some w)).card

private def totalCov {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) : ℕ :=
  ∑ c : Fin m, coveredCount (F.N c)

private def sumSqResDeg {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) : ℕ :=
  ∑ v : Fin n, (resDeg F v) * (resDeg F v)

private def fDeg {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun c : Fin m => (F.N c v).isSome)).card

private def missCount {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun c : Fin m => v ∉ S c ∧ (F.N c v).isNone)).card

lemma resDeg_add_fDeg {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) (v : Fin n) :
    resDeg F v + fDeg F v = (Finset.univ.filter (fun w => (compGraph H_large).Adj v w)).card := by
  set AllW := Finset.univ.filter (fun w => (compGraph H_large).Adj v w)
  set RemW := Finset.univ.filter (fun w => (compGraph H_large).Adj v w ∧ ∀ c : Fin m, F.N c v ≠ some w)
  set UsedW := AllW.filter (fun w => ∃ c : Fin m, F.N c v = some w)
  have hpart : RemW.card + UsedW.card = AllW.card := by
    have hdisj : Disjoint RemW UsedW := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      obtain ⟨c, hc⟩ := (Finset.mem_filter.mp h2).2
      exact (Finset.mem_filter.mp h1).2.2 c hc
    have hunion : RemW ∪ UsedW = AllW := by
      ext w; simp only [RemW, UsedW, AllW, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : ∃ c : Fin m, F.N c v = some w
      · tauto
      · push Not at h; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  set CovC := Finset.univ.filter (fun c : Fin m => (F.N c v).isSome)
  have hbij : CovC.card = UsedW.card := by
    refine Finset.card_bij (fun c hc => (F.N c v).get (Finset.mem_filter.mp hc).2) ?_ ?_ ?_
    · intro c hc
      have hsome : F.N c v = some ((F.N c v).get (Finset.mem_filter.mp hc).2) := (Option.some_get _).symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F.isMatch c v _ hsome).1⟩, ⟨c, hsome⟩⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 : F.N c₁ v = some ((F.N c₁ v).get (Finset.mem_filter.mp hc₁).2) := (Option.some_get _).symm
      have h2 : F.N c₂ v = some ((F.N c₁ v).get (Finset.mem_filter.mp hc₁).2) := by
        rw [heq]; exact (Option.some_get _).symm
      exact F.edgeDisj c₁ c₂ v _ h1 h2
    · intro w hw
      obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hw).2
      have hsc : (F.N c v).isSome := by rw [hc]; rfl
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc⟩, ?_⟩
      exact Option.some.inj ((Option.some_get hsc).trans hc)
  change RemW.card + CovC.card = AllW.card
  omega

lemma fDeg_add_missCount {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) (v : Fin n) :
    fDeg F v + missCount F v + (Finset.univ.filter (fun c : Fin m => v ∈ S c)).card = m := by
  set A := Finset.univ.filter (fun c : Fin m => (F.N c v).isSome)
  set B := Finset.univ.filter (fun c : Fin m => v ∉ S c ∧ (F.N c v).isNone)
  set C := Finset.univ.filter (fun c : Fin m => v ∈ S c)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2.2
    cases h : F.N c v <;> simp [h] at a b
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have hvS : v ∈ S c := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with ha | hb
    · have ha' := (Finset.mem_filter.mp ha).2
      rw [F.avoids c v hvS] at ha'; simp at ha'
    · exact (Finset.mem_filter.mp hb).2.1 hvS
  have hunion : A ∪ B ∪ C = Finset.univ := by
    ext c; simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases hvS : v ∈ S c
    · exact Or.inr hvS
    · exact Or.inl (by cases h : F.N c v <;> simp [hvS])
  have hcard := Finset.card_union_of_disjoint hABC
  rw [Finset.card_union_of_disjoint hAB, hunion, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.symm

lemma resDeg_excess_conservation {n m : ℕ} (hm_lt : m + 1 ≤ n)
    (H_large : Finset (Finset (Fin n)))
    (hsize : ∀ B ∈ H_large, 3 ≤ B.card)
    (hlin : ∀ B₁ ∈ H_large, ∀ B₂ ∈ H_large, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1)
    (colL : H_large → Fin m)
    (hcolL : ∀ B₁ B₂ : H_large, B₁ ≠ B₂ → (B₁.1 ∩ B₂.1).Nonempty → colL B₁ ≠ colL B₂)
    (S : Fin m → Finset (Fin n))
    (hS : ∀ c, S c = (H_large.attach.filter (fun B => colL B = c)).biUnion (fun B => B.1))
    (F : ValidMatchings H_large S) (v : Fin n) :
    resDeg F v + largeExcess H_large v = (n - m - 1) + missCount F v := by
  have hd3_eq : (Finset.univ.filter (fun c : Fin m => v ∈ S c)).card =
      (H_large.filter (fun B => v ∈ B)).card := by
    symm
    refine Finset.card_bij (fun B hB => colL ⟨B, (Finset.mem_filter.mp hB).1⟩) ?_ ?_ ?_
    · intro B hB
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hS]
      exact Finset.mem_biUnion.mpr ⟨⟨B, (Finset.mem_filter.mp hB).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, (Finset.mem_filter.mp hB).2⟩
    · intro B₁ h₁ B₂ h₂ heq
      by_contra hne
      exact hcolL ⟨B₁, (Finset.mem_filter.mp h₁).1⟩ ⟨B₂, (Finset.mem_filter.mp h₂).1⟩
        (fun h => hne (congrArg Subtype.val h))
        ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩⟩ heq
    · intro c hc
      have hvS : v ∈ S c := (Finset.mem_filter.mp hc).2
      rw [hS] at hvS
      obtain ⟨B, hBf, hvB⟩ := Finset.mem_biUnion.mp hvS
      exact ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hvB⟩, (Finset.mem_filter.mp hBf).2⟩
  have h1 := compGraph_deg_identity (by omega) H_large hsize hlin v
  have h2 := resDeg_add_fDeg F v
  have h3 := fDeg_add_missCount F v
  omega

private def colorGraph {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) (c : Fin m) : SimpleGraph {v : Fin n // v ∉ S c} where
  Adj u v := (compGraph H_large).Adj u.1 v.1 ∧ ∀ c' : Fin m, c' ≠ c → F.N c' u.1 ≠ some v.1
  symm := ⟨fun u v ⟨hadj, h⟩ => ⟨hadj.symm, fun c' hne hv => h c' hne (F.isMatch c' v.1 u.1 hv).2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private def restrictMatch {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) (c : Fin m) :
    {v : Fin n // v ∉ S c} → Option {v : Fin n // v ∉ S c} :=
  fun u => match h : F.N c u.1 with
    | none => none
    | some v => some ⟨v, fun hvS => by
        have hback := (F.isMatch c u.1 v h).2
        rw [F.avoids c v hvS] at hback; cases hback⟩

lemma isMatchFn_restrictMatch {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : ValidMatchings H_large S) (c : Fin m) :
    IsMatchFn (colorGraph F c) (restrictMatch F c) := by
  intro u v huv
  dsimp only [restrictMatch] at huv
  split at huv
  · cases huv
  · rename_i w hw
    have hvw : v.1 = w := (congrArg Subtype.val (Option.some.inj huv)).symm
    have hcw : F.N c u.1 = some v.1 := hvw ▸ hw
    refine ⟨⟨(F.isMatch c u.1 v.1 hcw).1, fun c' hne h' => hne (F.edgeDisj c' c u.1 v.1 h' hcw)⟩, ?_⟩
    have hback := (F.isMatch c u.1 v.1 hcw).2
    dsimp only [restrictMatch]
    split
    · rename_i hnone; rw [hnone] at hback; cases hback
    · rename_i w' hw'; congr 1; apply Subtype.ext
      exact Option.some.inj (hw'.symm.trans hback)

private def replaceColor {n m : ℕ} {H_large : Finset (Finset (Fin n))} {S : Fin m → Finset (Fin n)}
    (F : ValidMatchings H_large S) (c : Fin m)
    (g : {v : Fin n // v ∉ S c} → Option {v : Fin n // v ∉ S c})
    (hg : IsMatchFn (colorGraph F c) g) : ValidMatchings H_large S where
  N c' u := if c' = c then
      if hu : u ∉ S c then (g ⟨u, hu⟩).map Subtype.val else none
    else F.N c' u
  isMatch c' := by
    intro u v huv
    by_cases hc' : c' = c
    · subst hc'
      simp only [ite_true] at huv ⊢
      split_ifs at huv with hu
      cases hgu : g ⟨u, hu⟩ with
      | none => rw [hgu] at huv; simp at huv
      | some w =>
        rw [hgu] at huv
        have hvw : w.1 = v := Option.some.inj (by simpa using huv)
        have hstep := hg ⟨u, hu⟩ w hgu
        refine ⟨hvw ▸ hstep.1.1, ?_⟩
        rw [dif_pos (hvw ▸ w.2)]
        have hweq : (⟨v, hvw ▸ w.2⟩ : {z : Fin n // z ∉ S c'}) = w := Subtype.ext hvw.symm
        rw [hweq, hstep.2]
        rfl
    · simp only [if_neg hc'] at huv ⊢
      exact F.isMatch c' u v huv
  avoids c' u huS := by
    by_cases hc' : c' = c
    · subst hc'; simp [huS]
    · simp only [if_neg hc']; exact F.avoids c' u huS
  edgeDisj c₁ c₂ u v h1 h2 := by
    by_cases hc₁ : c₁ = c <;> by_cases hc₂ : c₂ = c
    · exact hc₁.trans hc₂.symm
    · subst hc₁
      simp only [ite_true] at h1
      simp only [if_neg hc₂] at h2
      split_ifs at h1 with hu
      cases hgu : g ⟨u, hu⟩ with
      | none => rw [hgu] at h1; simp at h1
      | some w =>
        rw [hgu] at h1
        have hvw : w.1 = v := Option.some.inj (by simpa using h1)
        exact ((hg ⟨u, hu⟩ w hgu).1.2 c₂ hc₂ (hvw ▸ h2)).elim
    · subst hc₂
      simp only [if_neg hc₁] at h1
      simp only [ite_true] at h2
      split_ifs at h2 with hu
      cases hgu : g ⟨u, hu⟩ with
      | none => rw [hgu] at h2; simp at h2
      | some w =>
        rw [hgu] at h2
        have hvw : w.1 = v := Option.some.inj (by simpa using h2)
        exact ((hg ⟨u, hu⟩ w hgu).1.2 c₁ hc₁ (hvw ▸ h1)).elim
    · simp only [if_neg hc₁] at h1
      simp only [if_neg hc₂] at h2
      exact F.edgeDisj c₁ c₂ u v h1 h2

lemma coveredCount_replaceColor {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : ValidMatchings H_large S) (c : Fin m)
    (g : {v : Fin n // v ∉ S c} → Option {v : Fin n // v ∉ S c})
    (hg : IsMatchFn (colorGraph F c) g) :
    coveredCount ((replaceColor F c g hg).N c) = coveredCount g := by
  unfold coveredCount
  symm
  refine Finset.card_bij (fun (u : {v : Fin n // v ∉ S c}) _ => u.1) ?_ ?_ ?_
  · intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [replaceColor]
    rw [if_pos rfl, dif_pos u.2]
    have hgu := (Finset.mem_filter.mp hu).2
    cases h : g u <;> simp [h] at hgu ⊢
  · intro u₁ _ u₂ _ h; exact Subtype.ext h
  · intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    dsimp only [replaceColor] at hv'
    rw [if_pos rfl] at hv'
    by_cases hvs : v ∉ S c
    · rw [dif_pos hvs] at hv'
      refine ⟨⟨v, hvs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      cases h : g ⟨v, hvs⟩ <;> simp [h] at hv' ⊢
    · rw [dif_neg hvs] at hv'; simp at hv'

lemma coveredCount_restrictMatch {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : ValidMatchings H_large S) (c : Fin m) :
    coveredCount (restrictMatch F c) = coveredCount (F.N c) := by
  unfold coveredCount
  refine Finset.card_bij (fun (u : {v : Fin n // v ∉ S c}) _ => u.1) ?_ ?_ ?_
  · intro u hu
    have h := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [restrictMatch] at h
    split at h <;> simp_all
  · intro u₁ _ u₂ _ h; exact Subtype.ext h
  · intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    have hvs : v ∉ S c := fun h => by rw [F.avoids c v h] at hv'; simp at hv'
    refine ⟨⟨v, hvs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    dsimp only [restrictMatch]
    split <;> simp_all

lemma totalCov_replaceColor_eq {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : ValidMatchings H_large S) (c : Fin m)
    (g : {v : Fin n // v ∉ S c} → Option {v : Fin n // v ∉ S c})
    (hg : IsMatchFn (colorGraph F c) g) :
    totalCov (replaceColor F c g hg) + coveredCount (restrictMatch F c) =
      totalCov F + coveredCount g := by
  unfold totalCov
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  have hrest : ∑ c' ∈ Finset.univ.erase c, coveredCount ((replaceColor F c g hg).N c') =
      ∑ c' ∈ Finset.univ.erase c, coveredCount (F.N c') := by
    refine Finset.sum_congr rfl fun c' hc' => ?_
    have hne : c' ≠ c := (Finset.mem_erase.mp hc').1
    congr 1; funext v; dsimp only [replaceColor]; rw [if_neg hne]
  rw [hrest, coveredCount_replaceColor, coveredCount_restrictMatch]
  omega

lemma colorGraph_deg_ge {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : ValidMatchings H_large S) (c : Fin m)
    (u : {v : Fin n // v ∉ S c}) :
    resDeg F u.1 + (if (restrictMatch F c u).isSome then 1 else 0) ≤
      (Finset.univ.filter (fun w => (colorGraph F c).Adj u w)).card + (S c).card := by
  set N_rem := Finset.univ.filter (fun w : Fin n => (compGraph H_large).Adj u.1 w ∧
    ∀ c' : Fin m, F.N c' u.1 ≠ some w)
  set N_all := Finset.univ.filter (fun w : Fin n => (compGraph H_large).Adj u.1 w ∧
    ∀ c' : Fin m, c' ≠ c → F.N c' u.1 ≠ some w)
  set N_Gc := Finset.univ.filter (fun w : {v : Fin n // v ∉ S c} => (colorGraph F c).Adj u w)
  have h_all_ge : resDeg F u.1 + (if (restrictMatch F c u).isSome then 1 else 0) ≤ N_all.card := by
    by_cases hcov : (restrictMatch F c u).isSome
    · rw [if_pos hcov]
      have hcovF : (F.N c u.1).isSome := by
        dsimp only [restrictMatch] at hcov; split at hcov <;> simp_all
      set w0 := (F.N c u.1).get hcovF
      have hw0 : F.N c u.1 = some w0 := (Option.some_get hcovF).symm
      have hw0_not : w0 ∉ N_rem := fun h => (Finset.mem_filter.mp h).2.2 c hw0
      have hsub : insert w0 N_rem ⊆ N_all := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwr
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F.isMatch c u.1 w0 hw0).1,
            fun c' hne h' => hne (F.edgeDisj c' c u.1 w0 h' hw0)⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hwr).2.1,
            fun c' _ => (Finset.mem_filter.mp hwr).2.2 c'⟩
      calc resDeg F u.1 + 1 = (insert w0 N_rem).card := (Finset.card_insert_of_notMem hw0_not).symm
        _ ≤ N_all.card := Finset.card_le_card hsub
    · rw [if_neg hcov, add_zero]
      have hsub : N_rem ⊆ N_all := fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1,
          fun c' _ => (Finset.mem_filter.mp hw).2.2 c'⟩
      exact Finset.card_le_card hsub
  have hsub2 : N_all ⊆ N_Gc.image Subtype.val ∪ S c := by
    intro w hw
    by_cases hwS : w ∈ S c
    · exact Finset.mem_union_right _ hwS
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, rfl⟩)
  have h2 : N_all.card ≤ N_Gc.card + (S c).card := by
    calc N_all.card ≤ (N_Gc.image Subtype.val ∪ S c).card := Finset.card_le_card hsub2
      _ ≤ (N_Gc.image Subtype.val).card + (S c).card := Finset.card_union_le _ _
      _ ≤ N_Gc.card + (S c).card := Nat.add_le_add_right Finset.card_image_le _
  omega

lemma block_pair_excess_ineq {r a b Bcard : ℕ} (hr : 1 ≤ r) (hbr : b ≤ r) (hab : a + b ≤ Bcard) :
    (r + 1) * b * (a - 1) ≤ r * a * (Bcard - 2) := by
  by_cases ha2 : a ≤ 1
  · have : a - 1 = 0 := by omega
    rw [this, mul_zero]; exact Nat.zero_le _
  by_cases hb0 : b = 0
  · subst hb0; simp
  have h1 : 2 ≤ a := by omega
  have h2 : 1 ≤ b := by omega
  have hB : a + b - 2 ≤ Bcard - 2 := by omega
  suffices h : (r + 1) * b * (a - 1) ≤ r * a * (a + b - 2) by
    exact h.trans (Nat.mul_le_mul_left (r * a) hB)
  zify [show 1 ≤ a by omega, show 2 ≤ a + b by omega] at hr hbr h1 h2 ⊢
  by_cases har : (a : ℤ) ≤ r + 1
  · have ht1 : (0 : ℤ) ≤ r * (a * (a - 2)) :=
      mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
    have ht2 : (0 : ℤ) ≤ b * (r + 1 - a) := mul_nonneg (by omega) (by omega)
    linarith
  · have hstep : (r : ℤ) * (r + 1 - a) ≤ b * (r + 1 - a) := by nlinarith
    have hquad : (0 : ℤ) ≤ r * ((a - 1) * (a - 2) + (r - 1)) :=
      mul_nonneg (by omega) (by nlinarith)
    linarith

lemma sumSqResDeg_swap_lt {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : ValidMatchings H_large S) (c : Fin m)
    (g : {v : Fin n // v ∉ S c} → Option {v : Fin n // v ∉ S c})
    (hg : IsMatchFn (colorGraph F c) g)
    (x y : {v : Fin n // v ∉ S c}) (hyx : y ≠ x)
    (hx_old : (restrictMatch F c x).isNone) (hy_old : (restrictMatch F c y).isSome)
    (hx_new : (g x).isSome) (hy_new : (g y).isNone)
    (hother : ∀ v : {v : Fin n // v ∉ S c}, v ≠ x → v ≠ y →
      ((g v).isSome ↔ (restrictMatch F c v).isSome))
    (hdeg_gap : resDeg F y.1 + 2 ≤ resDeg F x.1) :
    sumSqResDeg (replaceColor F c g hg) < sumSqResDeg F := by
  set F' := replaceColor F c g hg
  have hdiff_fDeg : ∀ v : Fin n,
      (v = x.1 → fDeg F' v = fDeg F v + 1) ∧
      (v = y.1 → fDeg F v = fDeg F' v + 1) ∧
      (v ≠ x.1 → v ≠ y.1 → fDeg F' v = fDeg F v) := by
    intro v
    have hother_c : ∀ c' ∈ Finset.univ.erase c,
        ((F'.N c' v).isSome ↔ (F.N c' v).isSome) := by
      intro c' hc'
      have hne : c' ≠ c := (Finset.mem_erase.mp hc').1
      dsimp only [F', replaceColor]; rw [if_neg hne]
    have hfDeg_split : ∀ (G' : ValidMatchings H_large S),
        fDeg G' v = (if (G'.N c v).isSome then 1 else 0) +
          ((Finset.univ.erase c).filter (fun c' => (G'.N c' v).isSome)).card := by
      intro G'
      unfold fDeg
      have h1 : Finset.univ.filter (fun c' : Fin m => (G'.N c' v).isSome) =
          (if (G'.N c v).isSome then {c} else ∅) ∪
            (Finset.univ.erase c).filter (fun c' => (G'.N c' v).isSome) := by
        ext c'; by_cases hc' : c' = c
        · subst hc'; by_cases hs : (G'.N c' v).isSome <;> simp [hs]
        · by_cases hs : (G'.N c v).isSome <;> simp [hs, hc']
      rw [h1, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · split_ifs <;> simp [Finset.disjoint_left]
    have hrest_eq : ((Finset.univ.erase c).filter (fun c' => (F'.N c' v).isSome)).card =
        ((Finset.univ.erase c).filter (fun c' => (F.N c' v).isSome)).card := by
      congr 1; ext c'; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hother_c c' h1).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hother_c c' h1).mpr h2⟩⟩
    have hF_c_iff : ∀ (u : {z : Fin n // z ∉ S c}), ((F.N c u.1).isSome ↔ (restrictMatch F c u).isSome) := by
      intro u; dsimp only [restrictMatch]; split <;> simp_all
    have hF'_c_iff : ∀ (u : {z : Fin n // z ∉ S c}), ((F'.N c u.1).isSome ↔ (g u).isSome) := by
      intro u; dsimp only [F', replaceColor]; rw [if_pos rfl, dif_pos u.2]
      cases g u <;> simp
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      rw [hfDeg_split F', hfDeg_split F, hrest_eq]
      have h1 : (F'.N c x.1).isSome := (hF'_c_iff x).mpr hx_new
      have h2 : ¬ (F.N c x.1).isSome := fun h => by
        have := (hF_c_iff x).mp h; cases hr : restrictMatch F c x <;> simp [hr] at this hx_old
      rw [if_pos h1, if_neg h2]; omega
    · rintro rfl
      rw [hfDeg_split F', hfDeg_split F, hrest_eq]
      have h1 : ¬ (F'.N c y.1).isSome := fun h => by
        have := (hF'_c_iff y).mp h; cases hg' : g y <;> simp [hg'] at this hy_new
      have h2 : (F.N c y.1).isSome := (hF_c_iff y).mpr hy_old
      rw [if_neg h1, if_pos h2]; omega
    · intro hvx hvy
      rw [hfDeg_split F', hfDeg_split F, hrest_eq]
      by_cases hvS : v ∈ S c
      · have h1 : ¬ (F'.N c v).isSome := by rw [F'.avoids c v hvS]; simp
        have h2 : ¬ (F.N c v).isSome := by rw [F.avoids c v hvS]; simp
        rw [if_neg h1, if_neg h2]
      · have hiff : (F'.N c v).isSome ↔ (F.N c v).isSome :=
          (hF'_c_iff ⟨v, hvS⟩).trans ((hother ⟨v, hvS⟩ (fun h => hvx (congrArg Subtype.val h))
            (fun h => hvy (congrArg Subtype.val h))).trans (hF_c_iff ⟨v, hvS⟩).symm)
        by_cases h1 : (F.N c v).isSome
        · rw [if_pos (hiff.mpr h1), if_pos h1]
        · rw [if_neg (fun h => h1 (hiff.mp h)), if_neg h1]
  have hres_x : resDeg F' x.1 + 1 = resDeg F x.1 := by
    have a := resDeg_add_fDeg F' x.1; have b := resDeg_add_fDeg F x.1
    have c' := (hdiff_fDeg x.1).1 rfl; omega
  have hres_y : resDeg F' y.1 = resDeg F y.1 + 1 := by
    have a := resDeg_add_fDeg F' y.1; have b := resDeg_add_fDeg F y.1
    have c' := (hdiff_fDeg y.1).2.1 rfl; omega
  have hres_other : ∀ v : Fin n, v ≠ x.1 → v ≠ y.1 → resDeg F' v = resDeg F v := by
    intro v hvx hvy
    have a := resDeg_add_fDeg F' v; have b := resDeg_add_fDeg F v
    have c' := (hdiff_fDeg v).2.2 hvx hvy; omega
  have hne_val : y.1 ≠ x.1 := fun h => hyx (Subtype.ext h)
  unfold sumSqResDeg
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x.1),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ x.1)]
  have hy_mem : y.1 ∈ Finset.univ.erase x.1 := Finset.mem_erase.mpr ⟨hne_val, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hy_mem, ← Finset.add_sum_erase _ _ hy_mem]
  have hrest_sq : ∑ v ∈ (Finset.univ.erase x.1).erase y.1, resDeg F' v * resDeg F' v =
      ∑ v ∈ (Finset.univ.erase x.1).erase y.1, resDeg F v * resDeg F v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvy : v ≠ y.1 := (Finset.mem_erase.mp hv).1
    have hvx : v ≠ x.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    rw [hres_other v hvx hvy]
  rw [hrest_sq]
  nlinarith

/- ### Modularized Helpers for Place 1, Place 2, and Place 3 of Opt-MCVC -/

private lemma card_compl_subtype {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card {v : Fin n // v ∉ S} = n - S.card := by
  rw [Fintype.card_subtype]
  have h : Finset.univ.filter (fun v : Fin n => v ∉ S) = Finset.univ \ S := by ext v; simp
  rw [h, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

/-- **Place 1 Helper:** For an optimal `F` and an overloaded vertex `x0` with free color `c`,
there exists a connected component `Kx ⊆ univ \ S c` of `colorGraph F c` containing `x0` such that:
- `|Kx| ≥ (n - |S c|) - m + 1`,
- every `v ∈ Kx` has `resDeg F v ≥ n - m - 1`,
- `Kx` is closed under `colorGraph F c`-adjacency. -/
private lemma opt_place1_component {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : ValidMatchings H_large S)
    (hF_max : ∀ F' : ValidMatchings H_large S, totalCov F' ≤ totalCov F)
    (hF_minSq : ∀ F' : ValidMatchings H_large S, totalCov F' = totalCov F → sumSqResDeg F ≤ sumSqResDeg F')
    (c : Fin m) (hcap_c : 2 * m + (S c).card + 1 ≤ n)
    (x0 : Fin n) (hx0_notS : x0 ∉ S c) (hx0_none : (F.N c x0).isNone)
    (hx0_deg : n - m - 1 < resDeg F x0) :
    ∃ Kx : Finset (Fin n),
      Kx ⊆ Finset.univ \ S c ∧
      x0 ∈ Kx ∧
      (n - (S c).card) - m + 1 ≤ Kx.card ∧
      (∀ v ∈ Kx, n - m - 1 ≤ resDeg F v) ∧
      (∀ u ∈ Kx, ∀ v : Fin n, v ∉ S c → (compGraph H_large).Adj u v →
        (∀ c' : Fin m, c' ≠ c → F.N c' u ≠ some v) → v ∈ Kx) := by
  let Uc := {v : Fin n // v ∉ S c}
  let Gc := colorGraph F c
  set fc := restrictMatch F c
  have hfc : IsMatchFn Gc fc := isMatchFn_restrictMatch F c
  let x : Uc := ⟨x0, hx0_notS⟩
  have hx_none : (fc x).isNone := by
    dsimp only [fc, restrictMatch]; split
    · rfl
    · rename_i w hw; rw [hw] at hx0_none; simp at hx0_none
  have hUc_card : Fintype.card Uc = n - (S c).card := card_compl_subtype (S c)
  let Tc : Finset Uc := Finset.univ.filter (fun u : Uc =>
    u = x ∨ ((fc u).isSome ∧ n - m - 1 ≤ resDeg F u.1))
  have hno_cover_Tc : ¬ ∃ g : Uc → Option Uc, IsMatchFn Gc g ∧
      (Tc.filter (fun u => (g u).isNone)).card ≤ 0 := by
    rintro ⟨g, hg, hcov0⟩
    have hgx : (g x).isSome := by
      by_contra hgn
      have hgn' : (g x).isNone := by cases h : g x <;> simp [h] at hgn ⊢
      have hxTc : x ∈ Tc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
      have hpos : 1 ≤ (Tc.filter (fun u => (g u).isNone)).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxTc, hgn'⟩⟩
      omega
    rcases swapComp_dichotomy hfc hg hx_none hgx with hlt | ⟨y, hyx, _, hy_old, hy_g_none, hcov_eq, hx_new, hy_new, hother⟩
    · have htot : totalCov (replaceColor F c (swapComp fc g x) (isMatchFn_swapComp hfc hg x)) +
          coveredCount fc = totalCov F + coveredCount (swapComp fc g x) :=
        totalCov_replaceColor_eq F c (swapComp fc g x) (isMatchFn_swapComp hfc hg x)
      have hmax := hF_max (replaceColor F c (swapComp fc g x) (isMatchFn_swapComp hfc hg x))
      omega
    · have hy_notTc : y ∉ Tc := by
        intro hyTc
        have hpos : 1 ≤ (Tc.filter (fun u => (g u).isNone)).card :=
          Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyTc, hy_g_none⟩⟩
        omega
      have hy_deg_lt : resDeg F y.1 + 2 ≤ resDeg F x.1 := by
        have hnot : ¬ (n - m - 1 ≤ resDeg F y.1) := fun h =>
          hy_notTc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hy_old, h⟩⟩)
        change resDeg F y.1 + 2 ≤ resDeg F x0
        omega
      have htot : totalCov (replaceColor F c (swapComp fc g x) (isMatchFn_swapComp hfc hg x)) +
          coveredCount fc = totalCov F + coveredCount (swapComp fc g x) :=
        totalCov_replaceColor_eq F c (swapComp fc g x) (isMatchFn_swapComp hfc hg x)
      have htot_eq : totalCov (replaceColor F c (swapComp fc g x) (isMatchFn_swapComp hfc hg x)) = totalCov F := by
        omega
      have hmin := hF_minSq (replaceColor F c (swapComp fc g x) (isMatchFn_swapComp hfc hg x)) htot_eq
      have hstrict := sumSqResDeg_swap_lt F c (swapComp fc g x) (isMatchFn_swapComp hfc hg x)
        x y hyx hx_none hy_old hx_new hy_new hother hy_deg_lt
      omega
  have hex_viol : ∃ St : Finset Uc,
      let GS := ((⊤ : Gc.Subgraph).deleteVerts (St : Set Uc)).coe
      St.card < ({comp ∈ GS.oddComponents | ∀ u ∈ comp.supp, u.1 ∈ Tc}).ncard := by
    by_contra hno; push Not at hno
    exact hno_cover_Tc (tutte_involution_cover Gc Tc 0 (fun St => by simpa using hno St))
  obtain ⟨St, hSt⟩ := hex_viol
  have hTc_deg : ∀ u ∈ Tc, Fintype.card Uc - m ≤ (Finset.univ.filter (fun w => Gc.Adj u w)).card := by
    intro u hu
    have hdeg_ge : resDeg F u.1 + (if (fc u).isSome then 1 else 0) ≤
        (Finset.univ.filter (fun w => Gc.Adj u w)).card + (S c).card := colorGraph_deg_ge F c u
    rcases (Finset.mem_filter.mp hu).2 with rfl | ⟨hcov, hres⟩
    · change n - m - 1 < resDeg F x.1 at hx0_deg
      omega
    · rw [if_pos hcov] at hdeg_ge
      omega
  have hSt_empty : St = ∅ := by
    by_contra hne
    have hs1 : 1 ≤ St.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hpack := tutteset_component_size_bound Gc Tc St (Fintype.card Uc - m) hTc_deg
    exact parabola_contradiction_d0 (by omega : 2 * m ≤ Fintype.card Uc) hs1 (by omega) hpack
  subst hSt_empty
  set G0 := ((⊤ : Gc.Subgraph).deleteVerts ((∅ : Finset Uc) : Set Uc)).coe
  have hgood_ne : ({comp ∈ G0.oddComponents | ∀ u ∈ comp.supp, u.1 ∈ Tc}).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    have : (∅ : Finset Uc).card = 0 := Finset.card_empty
    omega
  obtain ⟨Kcomp, hKodd, hKTc⟩ := hgood_ne
  let Kx : Finset (Fin n) := Finset.univ.filter (fun v =>
    ∃ (hv : v ∉ S c) (hv0 : (⟨v, hv⟩ : Uc) ∈ ((⊤ : Gc.Subgraph).deleteVerts ((∅ : Finset Uc) : Set Uc)).verts),
      (⟨⟨v, hv⟩, hv0⟩ : ((⊤ : Gc.Subgraph).deleteVerts ((∅ : Finset Uc) : Set Uc)).verts) ∈ Kcomp.supp)
  have hKx_sub_Uc : Kx ⊆ Finset.univ \ S c := by
    intro v hv; obtain ⟨hvs, _, _⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvs⟩
  have hKx_in_Tc : ∀ v ∈ Kx, ∃ hv : v ∉ S c, (⟨v, hv⟩ : Uc) ∈ Tc := by
    intro v hv; obtain ⟨hvs, hv0, hmem⟩ := (Finset.mem_filter.mp hv).2
    exact ⟨hvs, hKTc ⟨⟨v, hvs⟩, hv0⟩ hmem⟩
  have hKx_resDeg : ∀ v ∈ Kx, n - m - 1 ≤ resDeg F v := by
    intro v hv; obtain ⟨_, hvTc⟩ := hKx_in_Tc v hv
    rcases (Finset.mem_filter.mp hvTc).2 with hxeq | ⟨_, hres⟩
    · have hveq : v = x0 := congrArg Subtype.val hxeq; rw [hveq]; omega
    · exact hres
  have hKx_closed : ∀ u ∈ Kx, ∀ v : Fin n, v ∉ S c →
      (compGraph H_large).Adj u v → (∀ c' : Fin m, c' ≠ c → F.N c' u ≠ some v) → v ∈ Kx := by
    intro u hu v hvS hadj hno_other
    obtain ⟨huS, hu0, humem⟩ := (Finset.mem_filter.mp hu).2
    have hv0 : (⟨v, hvS⟩ : Uc) ∈ ((⊤ : Gc.Subgraph).deleteVerts ((∅ : Finset Uc) : Set Uc)).verts :=
      ⟨trivial, by simp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS, hv0, ?_⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at humem ⊢
    have hadj_Gc : Gc.Adj ⟨u, huS⟩ ⟨v, hvS⟩ := ⟨hadj, hno_other⟩
    have hadj0 : G0.Adj ⟨⟨u, huS⟩, hu0⟩ ⟨⟨v, hvS⟩, hv0⟩ :=
      SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
        ⟨by simp, hu0.2, by simp, hv0.2, hadj_Gc⟩)
    exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj0).symm).trans humem
  have hKx_odd : Odd Kx.card := by
    have hcard_eq : Kx.card = Nat.card Kcomp.supp := by
      have h1 : Kx.card = Nat.card {v : Fin n // v ∈ Kx} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      rw [h1]
      let lift : {v : Fin n // v ∈ Kx} → Kcomp.supp := fun v =>
        ⟨⟨⟨v.1, (Finset.mem_filter.mp v.2).2.choose⟩,
          (Finset.mem_filter.mp v.2).2.choose_spec.choose⟩,
          (Finset.mem_filter.mp v.2).2.choose_spec.choose_spec⟩
      have hbij : Function.Bijective lift := by
        constructor
        · intro a b hab; apply Subtype.ext; exact congrArg (fun z => z.1.1.1) hab
        · rintro ⟨⟨⟨v, hvS⟩, hv0⟩, hvmem⟩
          refine ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS, hv0, hvmem⟩⟩, ?_⟩
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; rfl
      exact Nat.card_congr (Equiv.ofBijective lift hbij)
    rw [hcard_eq]; exact hKodd
  have hx0_mem_Kx : x0 ∈ Kx := by
    by_contra hx0_not
    have hpair : ∀ u ∈ Kx, ∃ v ∈ Kx, v ≠ u ∧ F.N c u = some v := by
      intro u hu
      obtain ⟨_, huTc⟩ := hKx_in_Tc u hu
      rcases (Finset.mem_filter.mp huTc).2 with hxeq | ⟨hcov, _⟩
      · have hux : u = x0 := congrArg Subtype.val hxeq
        exact (hx0_not (hux ▸ hu)).elim
      · have hcovF : (F.N c u).isSome := by
          dsimp only [fc, restrictMatch] at hcov; split at hcov <;> simp_all
        set v := (F.N c u).get hcovF
        have huv : F.N c u = some v := (Option.some_get hcovF).symm
        have hvS : v ∉ S c := fun h => by
          have hb := (F.isMatch c u v huv).2; rw [F.avoids c v h] at hb; cases hb
        have hvKx : v ∈ Kx := hKx_closed u hu v hvS (F.isMatch c u v huv).1
          (fun c' hne h' => hne (F.edgeDisj c' c u v h' huv))
        exact ⟨v, hvKx, (F.isMatch c u v huv).1.ne.symm, huv⟩
    let invol : Fin n → Fin n := fun u => if h : (F.N c u).isSome then (F.N c u).get h else u
    have hinv_mem : ∀ u ∈ Kx, invol u ∈ Kx ∧ invol u ≠ u ∧ invol (invol u) = u := by
      intro u hu
      obtain ⟨v, hvKx, hvu, huv⟩ := hpair u hu
      have hsu : (F.N c u).isSome := by rw [huv]; rfl
      have hinv_u : invol u = v := by
        dsimp only [invol]; rw [dif_pos hsu]
        exact Option.some.inj ((Option.some_get hsu).trans huv)
      have hvu_m : F.N c v = some u := (F.isMatch c u v huv).2
      have hsv : (F.N c v).isSome := by rw [hvu_m]; rfl
      have hinv_v : invol v = u := by
        dsimp only [invol]; rw [dif_pos hsv]
        exact Option.some.inj ((Option.some_get hsv).trans hvu_m)
      exact ⟨hinv_u ▸ hvKx, hinv_u ▸ hvu, by rw [hinv_u, hinv_v]⟩
    let Lo := Kx.filter (fun u => u < invol u)
    let Hi := Kx.filter (fun u => invol u < u)
    have hdisj : Disjoint Lo Hi := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : Lo ∪ Hi = Kx := by
      ext u; simp only [Lo, Hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu
        rcases lt_or_gt_of_ne (hinv_mem u hu).2.1.symm with hlt | hgt
        · exact Or.inl ⟨hu, hlt⟩
        · exact Or.inr ⟨hu, hgt⟩
    have hcard_eq : Lo.card = Hi.card := by
      refine Finset.card_bij (fun u _ => invol u) ?_ ?_ ?_
      · intro u hu
        have huKx := (Finset.mem_filter.mp hu).1
        refine Finset.mem_filter.mpr ⟨(hinv_mem u huKx).1, ?_⟩
        rw [(hinv_mem u huKx).2.2]; exact (Finset.mem_filter.mp hu).2
      · intro u₁ h₁ u₂ h₂ heq
        have a := (hinv_mem u₁ (Finset.mem_filter.mp h₁).1).2.2
        have b := (hinv_mem u₂ (Finset.mem_filter.mp h₂).1).2.2
        rw [← a, heq, b]
      · intro v hv
        have hvKx := (Finset.mem_filter.mp hv).1
        refine ⟨invol v, Finset.mem_filter.mpr ⟨(hinv_mem v hvKx).1, ?_⟩, (hinv_mem v hvKx).2.2⟩
        rw [(hinv_mem v hvKx).2.2]; exact (Finset.mem_filter.mp hv).2
    have heven : Kx.card = Lo.card + Lo.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
    rcases hKx_odd with ⟨k, hk⟩; omega
  have hKx_size_ge : (n - (S c).card) - m + 1 ≤ Kx.card := by
    have hdeg_x := hTc_deg x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
    rw [hUc_card] at hdeg_x
    let Nbrs := Finset.univ.filter (fun w : Uc => Gc.Adj x w)
    have hsub : insert x0 (Nbrs.image Subtype.val) ⊆ Kx := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact hx0_mem_Kx
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv'
        have hadj := (Finset.mem_filter.mp hw).2
        exact hKx_closed x0 hx0_mem_Kx w.1 w.2 hadj.1 hadj.2
    have hx0_not_img : x0 ∉ Nbrs.image Subtype.val := by
      intro h; obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp h
      have hwx : w = x := Subtype.ext hwv
      exact Gc.loopless.irrefl x (hwx ▸ (Finset.mem_filter.mp hw).2)
    have himg_card : (Nbrs.image Subtype.val).card = Nbrs.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    calc (n - (S c).card) - m + 1 ≤ Nbrs.card + 1 := Nat.add_le_add_right hdeg_x 1
      _ = (insert x0 (Nbrs.image Subtype.val)).card := by
          rw [Finset.card_insert_of_notMem hx0_not_img, himg_card]
      _ ≤ Kx.card := Finset.card_le_card hsub
  exact ⟨Kx, hKx_sub_Uc, hx0_mem_Kx, hKx_size_ge, hKx_resDeg, hKx_closed⟩

/-- **Place 2 Helper:** For an optimal `F`, any set `Kx` of vertices with `resDeg F v ≥ n - m - 1`,
and any color `c'` with `2*m + |S c'| + 1 ≤ n`, at most 1 vertex of `Kx` is missed by `F.N c'`. -/
private lemma opt_place2_miss_le_one {n m : ℕ} {H_large : Finset (Finset (Fin n))}
    {S : Fin m → Finset (Fin n)} (F : ValidMatchings H_large S)
    (hF_max : ∀ F' : ValidMatchings H_large S, totalCov F' ≤ totalCov F)
    (hF_minSq : ∀ F' : ValidMatchings H_large S, totalCov F' = totalCov F → sumSqResDeg F ≤ sumSqResDeg F')
    (Kx : Finset (Fin n)) (hKx_resDeg : ∀ v ∈ Kx, n - m - 1 ≤ resDeg F v)
    (c' : Fin m) (hcap_c' : 2 * m + (S c').card + 1 ≤ n) :
    (Kx.filter (fun v => v ∉ S c' ∧ (F.N c' v).isNone)).card ≤ 1 := by
  let Uc' := {v : Fin n // v ∉ S c'}
  let Gc' := colorGraph F c'
  set fc' := restrictMatch F c'
  have hfc' : IsMatchFn Gc' fc' := isMatchFn_restrictMatch F c'
  have hUc'_card : Fintype.card Uc' = n - (S c').card := card_compl_subtype (S c')
  have hhc'_cap : 2 * m + 1 ≤ Fintype.card Uc' := by omega
  let A' : Finset Uc' := Finset.univ.filter (fun u : Uc' =>
    ((fc' u).isNone ∧ n - m - 1 ≤ resDeg F u.1) ∨
    ((fc' u).isSome ∧ n - m - 2 ≤ resDeg F u.1))
  have hA'_deg : ∀ u ∈ A', Fintype.card Uc' - m - 1 ≤
      (Finset.univ.filter (fun w => Gc'.Adj u w)).card := by
    intro u hu
    have hdeg_ge : resDeg F u.1 + (if (fc' u).isSome then 1 else 0) ≤
        (Finset.univ.filter (fun w => Gc'.Adj u w)).card + (S c').card := colorGraph_deg_ge F c' u
    rcases (Finset.mem_filter.mp hu).2 with ⟨_, hres⟩ | ⟨hcov, hres⟩
    · omega
    · rw [if_pos hcov] at hdeg_ge
      omega
  have htutte1 : ∀ St' : Finset Uc',
      let GS' := ((⊤ : Gc'.Subgraph).deleteVerts (St' : Set Uc')).coe
      ({comp ∈ GS'.oddComponents | ∀ u ∈ comp.supp, u.1 ∈ A'}).ncard ≤ St'.card + 1 := by
    intro St'
    by_contra hgt; push Not at hgt
    have hpack := tutteset_component_size_bound Gc' A' St' (Fintype.card Uc' - m - 1) hA'_deg
    have harg : Fintype.card Uc' - m - 1 + 1 - St'.card = Fintype.card Uc' - m - St'.card := by omega
    rw [harg] at hpack
    exact parabola_contradiction_d1 hhc'_cap (by omega) hpack
  obtain ⟨g2, hg2, hg2_miss⟩ := tutte_involution_cover Gc' A' 1 htutte1
  by_contra hge2; push Not at hge2
  have hfc'_miss_ge2 : 2 ≤ (A'.filter (fun u => (fc' u).isNone)).card := by
    set Mv := Kx.filter (fun v => v ∉ S c' ∧ (F.N c' v).isNone)
    have hsub : Mv ⊆ (A'.filter (fun u => (fc' u).isNone)).image Subtype.val := by
      intro v hv
      obtain ⟨hvKx, hvS, hvN⟩ := Finset.mem_filter.mp hv
      have hnone : (fc' ⟨v, hvS⟩).isNone := by
        dsimp only [fc', restrictMatch]; split
        · rfl
        · rename_i w hw; rw [hw] at hvN; simp at hvN
      have hvA' : (⟨v, hvS⟩ : Uc') ∈ A' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hnone, hKx_resDeg v hvKx⟩⟩
      exact Finset.mem_image.mpr ⟨⟨v, hvS⟩, Finset.mem_filter.mpr ⟨hvA', hnone⟩, rfl⟩
    have hle : Mv.card ≤ (A'.filter (fun u => (fc' u).isNone)).card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  have hmax_c' : ∀ u : Uc', coveredCount (swapComp fc' g2 u) ≤ coveredCount fc' := by
    intro u
    have htot : totalCov (replaceColor F c' (swapComp fc' g2 u) (isMatchFn_swapComp hfc' hg2 u)) +
        coveredCount fc' = totalCov F + coveredCount (swapComp fc' g2 u) :=
      totalCov_replaceColor_eq F c' (swapComp fc' g2 u) (isMatchFn_swapComp hfc' hg2 u)
    have hmax := hF_max (replaceColor F c' (swapComp fc' g2 u) (isMatchFn_swapComp hfc' hg2 u))
    omega
  obtain ⟨z, y, hzA, hy_notA, hyz, hz_old, hy_old, hcov_eq, hz_new, hy_new, hother⟩ :=
    swapComp_pigeonhole hfc' hg2 hmax_c' A' (by omega)
  have hz_deg : n - m - 1 ≤ resDeg F z.1 := by
    rcases (Finset.mem_filter.mp hzA).2 with ⟨_, h⟩ | ⟨hcov, _⟩
    · exact h
    · exfalso; cases h : fc' z <;> simp [h] at hz_old hcov
  have hy_deg : resDeg F y.1 + 2 ≤ resDeg F z.1 := by
    have hnot : ¬ (n - m - 2 ≤ resDeg F y.1) := fun h =>
      hy_notA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hy_old, h⟩⟩)
    omega
  have htot : totalCov (replaceColor F c' (swapComp fc' g2 z) (isMatchFn_swapComp hfc' hg2 z)) +
      coveredCount fc' = totalCov F + coveredCount (swapComp fc' g2 z) :=
    totalCov_replaceColor_eq F c' (swapComp fc' g2 z) (isMatchFn_swapComp hfc' hg2 z)
  have htot_eq : totalCov (replaceColor F c' (swapComp fc' g2 z) (isMatchFn_swapComp hfc' hg2 z)) = totalCov F := by
    omega
  have hmin := hF_minSq (replaceColor F c' (swapComp fc' g2 z) (isMatchFn_swapComp hfc' hg2 z)) htot_eq
  have hstrict := sumSqResDeg_swap_lt F c' (swapComp fc' g2 z) (isMatchFn_swapComp hfc' hg2 z)
    z y hyz hz_old hy_old hz_new hy_new hother hy_deg
  omega

/-- **Place 3 Helper:** Double-counting contradiction on `Rc × Kx`! -/
private lemma opt_place3_contra {n m : ℕ} (hm : 1 ≤ m)
    (H_large : Finset (Finset (Fin n)))
    (colL : H_large → Fin m)
    (hcolL : ∀ B₁ B₂ : H_large, B₁ ≠ B₂ → (B₁.1 ∩ B₂.1).Nonempty → colL B₁ ≠ colL B₂)
    (S : Fin m → Finset (Fin n))
    (hS : ∀ c, S c = (H_large.attach.filter (fun B => colL B = c)).biUnion (fun B => B.1))
    (F : ValidMatchings H_large S)
    (c : Fin m) (hcap_c : 2 * m + (S c).card + 1 ≤ n)
    (hex_out_c : m ≤ ∑ v ∈ Finset.univ \ S c, largeExcess H_large v)
    (Kx : Finset (Fin n))
    (hKx_sub_Uc : Kx ⊆ Finset.univ \ S c)
    (hKx_size_ge : (n - (S c).card) - m + 1 ≤ Kx.card)
    (hKx_closed : ∀ u ∈ Kx, ∀ v : Fin n, v ∉ S c → (compGraph H_large).Adj u v →
      (∀ c' : Fin m, c' ≠ c → F.N c' u ≠ some v) → v ∈ Kx)
    (hsum_ex_Kx : ∑ v ∈ Kx, largeExcess H_large v ≤ m - 1) : False := by
  set Rc := (Finset.univ \ S c) \ Kx
  have hUc_fin : (Finset.univ \ S c).card = n - (S c).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  by_cases hRc0 : Rc.card = 0
  · have hRc_emp : Rc = ∅ := Finset.card_eq_zero.mp hRc0
    have hKx_eq : Kx = Finset.univ \ S c :=
      Finset.Subset.antisymm hKx_sub_Uc (Finset.sdiff_eq_empty_iff_subset.mp hRc_emp)
    rw [← hKx_eq] at hex_out_c
    omega
  · have hr1 : 1 ≤ Rc.card := by omega
    have hRc_add_Kx : Rc.card + Kx.card = n - (S c).card := by
      have h1 : Rc.card + Kx.card = (Finset.univ \ S c).card := Finset.card_sdiff_add_card_eq_card hKx_sub_Uc
      omega
    have hr_lt_m : Rc.card ≤ m - 1 := by omega
    have hpair_cov : ∀ w ∈ Rc, ∀ y ∈ Kx,
        ∃ β ∈ Finset.univ.erase c,
          (∃ B : H_large, colL B = β ∧ w ∈ B.1 ∧ y ∈ B.1) ∨ F.N β w = some y := by
      intro w hw y hy
      have hwUc : w ∈ Finset.univ \ S c := (Finset.mem_sdiff.mp hw).1
      have hwNotKx : w ∉ Kx := (Finset.mem_sdiff.mp hw).2
      have hwNotS : w ∉ S c := (Finset.mem_sdiff.mp hwUc).2
      have hwy : w ≠ y := fun h => hwNotKx (h ▸ hy)
      by_cases hadj : (compGraph H_large).Adj y w
      · by_cases hFother : ∃ β ∈ Finset.univ.erase c, F.N β y = some w
        · obtain ⟨β, hβ, hNy⟩ := hFother
          exact ⟨β, hβ, Or.inr (F.isMatch β y w hNy).2⟩
        · exfalso; push Not at hFother
          exact hwNotKx (hKx_closed y hy w hwNotS hadj
            (fun c' hne => hFother c' (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)))
      · have hexB : ∃ B ∈ H_large, y ∈ B ∧ w ∈ B := by
          by_contra hno; push Not at hno
          exact hadj ⟨hwy.symm, fun B hB ⟨hyB, hwB⟩ => hno B hB hyB hwB⟩
        obtain ⟨B, hB, hyB, hwB⟩ := hexB
        let Bs : H_large := ⟨B, hB⟩
        have hne_c : colL Bs ≠ c := by
          intro hcol; apply hwNotS; rw [hS]
          exact Finset.mem_biUnion.mpr ⟨Bs, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hcol⟩, hwB⟩
        exact ⟨colL Bs, Finset.mem_erase.mpr ⟨hne_c, Finset.mem_univ _⟩, Or.inl ⟨Bs, rfl, hwB, hyB⟩⟩
    let OtherB : Finset H_large := H_large.attach.filter (fun B => colL B ≠ c)
    have hrow_bound : ∀ w ∈ Rc, Kx.card ≤ (m - 1) +
        ∑ B ∈ OtherB.filter (fun B => w ∈ B.1), ((B.1 ∩ Kx).card - 1) := by
      intro w hw
      let covBy (β : Fin m) : Finset (Fin n) :=
        Kx.filter (fun y => (∃ B : H_large, colL B = β ∧ w ∈ B.1 ∧ y ∈ B.1) ∨ F.N β w = some y)
      have hcover_Kx : Kx ⊆ (Finset.univ.erase c).biUnion covBy := by
        intro y hy
        obtain ⟨β, hβ, hcov⟩ := hpair_cov w hw y hy
        exact Finset.mem_biUnion.mpr ⟨β, hβ, Finset.mem_filter.mpr ⟨hy, hcov⟩⟩
      have hcov_card : ∀ β ∈ Finset.univ.erase c,
          (covBy β).card ≤ 1 + ∑ B ∈ (OtherB.filter (fun B => w ∈ B.1)).filter (fun B => colL B = β),
            ((B.1 ∩ Kx).card - 1) := by
        intro β hβ
        by_cases hwSβ : w ∈ S β
        · have hwSβ' := hwSβ; rw [hS] at hwSβ'
          obtain ⟨B0, hB0f, hwB0⟩ := Finset.mem_biUnion.mp hwSβ'
          have hcol0 : colL B0 = β := (Finset.mem_filter.mp hB0f).2
          have hB0_mem : B0 ∈ (OtherB.filter (fun B => w ∈ B.1)).filter (fun B => colL B = β) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_attach _ _, hcol0.symm ▸ (Finset.mem_erase.mp hβ).1⟩, hwB0⟩, hcol0⟩
          have hcov_sub : covBy β ⊆ B0.1 ∩ Kx := by
            intro y hy
            obtain ⟨hyKx, hdisj⟩ := Finset.mem_filter.mp hy
            rcases hdisj with ⟨B', hcol', hwB', hyB'⟩ | hNβ
            · have hBeq : B' = B0 := by
                by_contra hne
                exact hcolL B' B0 hne ⟨w, Finset.mem_inter.mpr ⟨hwB', hwB0⟩⟩ (hcol'.trans hcol0.symm)
              exact Finset.mem_inter.mpr ⟨hBeq ▸ hyB', hyKx⟩
            · rw [F.avoids β w hwSβ] at hNβ; cases hNβ
          have hsum_ge : (B0.1 ∩ Kx).card - 1 ≤
              ∑ B ∈ (OtherB.filter (fun B => w ∈ B.1)).filter (fun B => colL B = β),
                ((B.1 ∩ Kx).card - 1) :=
            Finset.single_le_sum (f := fun B : H_large => (B.1 ∩ Kx).card - 1)
              (fun _ _ => Nat.zero_le _) hB0_mem
          have hle := Finset.card_le_card hcov_sub
          omega
        · have hcov_sub : covBy β ⊆ (F.N β w).toFinset := by
            intro y hy
            rcases (Finset.mem_filter.mp hy).2 with ⟨B', hcol', hwB', _⟩ | hNβ
            · exfalso; apply hwSβ; rw [hS]
              exact Finset.mem_biUnion.mpr ⟨B', Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hcol'⟩, hwB'⟩
            · simp [hNβ]
          calc (covBy β).card ≤ (F.N β w).toFinset.card := Finset.card_le_card hcov_sub
            _ ≤ 1 := option_toFinset_card_le_one _
            _ ≤ 1 + _ := Nat.le_add_right _ _
      calc Kx.card ≤ ((Finset.univ.erase c).biUnion covBy).card := Finset.card_le_card hcover_Kx
        _ ≤ ∑ β ∈ Finset.univ.erase c, (covBy β).card := Finset.card_biUnion_le
        _ ≤ ∑ β ∈ Finset.univ.erase c,
              (1 + ∑ B ∈ (OtherB.filter (fun B => w ∈ B.1)).filter (fun B => colL B = β),
                ((B.1 ∩ Kx).card - 1)) := Finset.sum_le_sum hcov_card
        _ = (Finset.univ.erase c).card +
              ∑ β ∈ Finset.univ.erase c,
                ∑ B ∈ (OtherB.filter (fun B => w ∈ B.1)).filter (fun B => colL B = β),
                  ((B.1 ∩ Kx).card - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ = (m - 1) + ∑ B ∈ OtherB.filter (fun B => w ∈ B.1), ((B.1 ∩ Kx).card - 1) := by
            congr 1
            · rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
            · rw [← Finset.sum_fiberwise_of_maps_to (g := colL)
                (fun B hB => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2, Finset.mem_univ _⟩)]
    have hdouble : Rc.card * Kx.card ≤ Rc.card * (m - 1) +
        ∑ B ∈ OtherB, (B.1 ∩ Rc).card * ((B.1 ∩ Kx).card - 1) := by
      calc Rc.card * Kx.card = ∑ _w ∈ Rc, Kx.card := by simp
        _ ≤ ∑ w ∈ Rc, ((m - 1) + ∑ B ∈ OtherB.filter (fun B => w ∈ B.1), ((B.1 ∩ Kx).card - 1)) :=
            Finset.sum_le_sum hrow_bound
        _ = Rc.card * (m - 1) + ∑ w ∈ Rc, ∑ B ∈ OtherB.filter (fun B => w ∈ B.1), ((B.1 ∩ Kx).card - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ = Rc.card * (m - 1) + ∑ B ∈ OtherB, (B.1 ∩ Rc).card * ((B.1 ∩ Kx).card - 1) := by
            congr 1
            have hswap : ∑ w ∈ Rc, ∑ B ∈ OtherB.filter (fun B => w ∈ B.1), ((B.1 ∩ Kx).card - 1) =
                ∑ w ∈ Rc, ∑ B ∈ OtherB, (if w ∈ B.1 then (B.1 ∩ Kx).card - 1 else 0) :=
              Finset.sum_congr rfl fun w _ => by rw [Finset.sum_filter]
            rw [hswap, Finset.sum_comm]
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            congr 2; ext w; simp [Finset.mem_inter, and_comm]
    have hmul_sum : (Rc.card + 1) * (∑ B ∈ OtherB, (B.1 ∩ Rc).card * ((B.1 ∩ Kx).card - 1)) ≤
        Rc.card * ∑ B ∈ OtherB, (B.1 ∩ Kx).card * (B.1.card - 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun B _ => ?_
      have hdisj_RK : Disjoint (B.1 ∩ Kx) (B.1 ∩ Rc) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
      have hab : (B.1 ∩ Kx).card + (B.1 ∩ Rc).card ≤ B.1.card := by
        rw [← Finset.card_union_of_disjoint hdisj_RK]
        exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      have hbr : (B.1 ∩ Rc).card ≤ Rc.card := Finset.card_le_card Finset.inter_subset_right
      have hkey := block_pair_excess_ineq hr1 hbr hab
      linarith
    have hsum_ex_eq : ∑ B ∈ OtherB, (B.1 ∩ Kx).card * (B.1.card - 2) ≤ ∑ v ∈ Kx, largeExcess H_large v := by
      calc ∑ B ∈ OtherB, (B.1 ∩ Kx).card * (B.1.card - 2)
          ≤ ∑ B ∈ H_large.attach, (B.1 ∩ Kx).card * (B.1.card - 2) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = ∑ B ∈ H_large, (B ∩ Kx).card * (B.card - 2) :=
            Finset.sum_attach H_large (fun B => (B ∩ Kx).card * (B.card - 2))
        _ = ∑ B ∈ H_large, ∑ v ∈ Kx, (if v ∈ B then B.card - 2 else 0) := by
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            congr 2; ext v; simp [Finset.mem_inter, and_comm]
        _ = ∑ v ∈ Kx, ∑ B ∈ H_large, (if v ∈ B then B.card - 2 else 0) := Finset.sum_comm
        _ = ∑ v ∈ Kx, largeExcess H_large v := by
            refine Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter, largeExcess]
    have hcomb1 : Rc.card * ((Rc.card + 1) * Kx.card) ≤ Rc.card * ((Rc.card + 2) * (m - 1)) := by
      have h1 := Nat.mul_le_mul_left (Rc.card + 1) hdouble
      have h2 := Nat.mul_le_mul_left Rc.card (hsum_ex_eq.trans hsum_ex_Kx)
      linarith
    have hcomb2 : (Rc.card + 1) * Kx.card ≤ (Rc.card + 2) * (m - 1) :=
      Nat.le_of_mul_le_mul_left hcomb1 (by omega)
    have hhc_2m : 2 * m ≤ n - (S c).card := by omega
    zify [show 1 ≤ m by omega] at hcomb2 hhc_2m hRc_add_Kx hr1 hr_lt_m
    nlinarith

/-- **THE CORE OPT-MCVC THEOREM (General `m`-Coloring of `H_{≥3}`, All `n`):** -/
theorem opt_mcvc_exists_matchings {n m : ℕ} (hm : 1 ≤ m)
    (H_large : Finset (Finset (Fin n)))
    (hsize : ∀ B ∈ H_large, 3 ≤ B.card)
    (hlin : ∀ B₁ ∈ H_large, ∀ B₂ ∈ H_large, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1)
    (colL : H_large → Fin m)
    (hcolL : ∀ B₁ B₂ : H_large, B₁ ≠ B₂ → (B₁.1 ∩ B₂.1).Nonempty → colL B₁ ≠ colL B₂)
    (S : Fin m → Finset (Fin n))
    (hS : ∀ c, S c = (H_large.attach.filter (fun B => colL B = c)).biUnion (fun B => B.1))
    (hcap : ∀ c : Fin m, 2 * m + (S c).card + 1 ≤ n)
    (hex_out : ∀ c : Fin m, m ≤ ∑ v ∈ Finset.univ \ S c, largeExcess H_large v) :
    ∃ F : ValidMatchings H_large S, ∀ v : Fin n, resDeg F v ≤ n - m - 1 := by
  have hm_lt : m + 1 ≤ n := by have := hcap ⟨0, by omega⟩; omega
  let IsValidFn (N : Fin m → Fin n → Option (Fin n)) : Prop :=
    (∀ c, IsMatchFn (compGraph H_large) (N c)) ∧
    (∀ c u, u ∈ S c → N c u = none) ∧
    (∀ c₁ c₂ u v, N c₁ u = some v → N c₂ u = some v → c₁ = c₂)
  let ValidFinset := (Finset.univ : Finset (Fin m → Fin n → Option (Fin n))).filter IsValidFn
  have hzero_mem : (fun (_ : Fin m) (_ : Fin n) => (none : Option (Fin n))) ∈ ValidFinset := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro _ _ _ h; cases h
    · intro _ _ _; rfl
    · intro _ _ _ _ h; cases h
  let toVM (N : Fin m → Fin n → Option (Fin n)) (h : N ∈ ValidFinset) : ValidMatchings H_large S :=
    ⟨N, (Finset.mem_filter.mp h).2.1, (Finset.mem_filter.mp h).2.2.1, (Finset.mem_filter.mp h).2.2.2⟩
  obtain ⟨Nmax, hNmax_mem, hNmax_opt⟩ :=
    Finset.exists_max_image ValidFinset (fun N => if h : N ∈ ValidFinset then totalCov (toVM N h) else 0)
      ⟨_, hzero_mem⟩
  let maxVal := totalCov (toVM Nmax hNmax_mem)
  let BestSet := ValidFinset.filter (fun N => ∃ h : N ∈ ValidFinset, totalCov (toVM N h) = maxVal)
  have hNmax_best : Nmax ∈ BestSet := Finset.mem_filter.mpr ⟨hNmax_mem, hNmax_mem, rfl⟩
  obtain ⟨Nstar, hNstar_best, hNstar_min⟩ :=
    Finset.exists_min_image BestSet (fun N => if h : N ∈ ValidFinset then sumSqResDeg (toVM N h) else 0)
      ⟨Nmax, hNmax_best⟩
  have hNstar_val : Nstar ∈ ValidFinset := (Finset.mem_filter.mp hNstar_best).1
  let F : ValidMatchings H_large S := toVM Nstar hNstar_val
  have hF_max : ∀ F' : ValidMatchings H_large S, totalCov F' ≤ totalCov F := by
    intro F'
    have hF'_mem : F'.N ∈ ValidFinset :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, F'.isMatch, F'.avoids, F'.edgeDisj⟩
    have h1 := hNmax_opt F'.N hF'_mem
    simp only [dif_pos hF'_mem, dif_pos hNmax_mem] at h1
    obtain ⟨_, hFeq⟩ := (Finset.mem_filter.mp hNstar_best).2
    change totalCov (toVM F'.N hF'_mem) ≤ totalCov F
    exact h1.trans (le_of_eq hFeq.symm)
  have hF_minSq : ∀ F' : ValidMatchings H_large S, totalCov F' = totalCov F →
      sumSqResDeg F ≤ sumSqResDeg F' := by
    intro F' htot
    have hF'_mem : F'.N ∈ ValidFinset :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, F'.isMatch, F'.avoids, F'.edgeDisj⟩
    obtain ⟨_, hFeq⟩ := (Finset.mem_filter.mp hNstar_best).2
    have hF'_best : F'.N ∈ BestSet := Finset.mem_filter.mpr ⟨hF'_mem, hF'_mem, htot.trans hFeq⟩
    have h1 := hNstar_min F'.N hF'_best
    simp only [dif_pos hNstar_val, dif_pos hF'_mem] at h1
    exact h1
  refine ⟨F, ?_⟩
  by_contra hbad; push Not at hbad
  obtain ⟨x0, hx0_deg⟩ := hbad
  have hcons_x0 := resDeg_excess_conservation hm_lt H_large hsize hlin colL hcolL S hS F x0
  have hmiss_pos : 1 ≤ missCount F x0 := by omega
  obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp hmiss_pos
  have hx0_notS : x0 ∉ S c := (Finset.mem_filter.mp hc_mem).2.1
  have hx0_none : (F.N c x0).isNone := (Finset.mem_filter.mp hc_mem).2.2
  -- Place 1: obtain odd component Kx
  obtain ⟨Kx, hKx_sub_Uc, hx0_mem_Kx, hKx_size_ge, hKx_resDeg, hKx_closed⟩ :=
    opt_place1_component F hF_max hF_minSq c (hcap c) x0 hx0_notS hx0_none hx0_deg
  -- Place 2: each color c' misses at most 1 vertex of Kx
  have hKx_miss_le_one : ∀ c' : Fin m, (Kx.filter (fun v => v ∉ S c' ∧ (F.N c' v).isNone)).card ≤ 1 :=
    fun c' => opt_place2_miss_le_one F hF_max hF_minSq Kx hKx_resDeg c' (hcap c')
  -- Sum of excess on Kx is at most m - 1
  have hsum_ex_Kx : ∑ v ∈ Kx, largeExcess H_large v ≤ m - 1 := by
    have hsum_miss_le : ∑ v ∈ Kx, missCount F v ≤ m := by
      unfold missCount
      calc ∑ v ∈ Kx, (Finset.univ.filter (fun c' : Fin m => v ∉ S c' ∧ (F.N c' v).isNone)).card
          = ∑ v ∈ Kx, ∑ c' : Fin m, (if v ∉ S c' ∧ (F.N c' v).isNone then 1 else 0) :=
              Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
        _ = ∑ c' : Fin m, ∑ v ∈ Kx, (if v ∉ S c' ∧ (F.N c' v).isNone then 1 else 0) := Finset.sum_comm
        _ = ∑ c' : Fin m, (Kx.filter (fun v => v ∉ S c' ∧ (F.N c' v).isNone)).card :=
              Finset.sum_congr rfl fun c' _ => by rw [← Finset.card_filter]
        _ ≤ ∑ _c' : Fin m, 1 := Finset.sum_le_sum (fun c' _ => hKx_miss_le_one c')
        _ = m := by simp
    have hpoint : ∀ v ∈ Kx, largeExcess H_large v ≤ missCount F v := fun v hv => by
      have h1 := resDeg_excess_conservation hm_lt H_large hsize hlin colL hcolL S hS F v
      have h2 := hKx_resDeg v hv; omega
    have hx0_strict : largeExcess H_large x0 + 1 ≤ missCount F x0 := by omega
    have hsum_ge : (∑ v ∈ Kx, largeExcess H_large v) + 1 ≤ ∑ v ∈ Kx, missCount F v := by
      rw [← Finset.add_sum_erase _ _ hx0_mem_Kx, ← Finset.add_sum_erase _ _ hx0_mem_Kx]
      have hrest : ∑ v ∈ Kx.erase x0, largeExcess H_large v ≤ ∑ v ∈ Kx.erase x0, missCount F v :=
        Finset.sum_le_sum fun v hv => hpoint v (Finset.mem_of_mem_erase hv)
      omega
    omega
  -- Place 3: double-counting contradiction!
  exact opt_place3_contra hm H_large colL hcolL S hS F c (hcap c) (hex_out c)
    Kx hKx_sub_Uc hKx_size_ge hKx_closed hsum_ex_Kx

/- ============================================================================
   SECTION 5: SELF-CONTAINED VIZING'S THEOREM (VERIFIED CORE FROM `hyper_vizing.lean`)
   ============================================================================ -/

namespace VizingCore

section Basics

variable {n k : ℕ}

/-- A linear hypergraph on `Fin n`: edges of size ≥ 2 pairwise intersecting in ≤ 1 vertex. -/
private def IsLinearHypergraph (H : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ H, 2 ≤ e.card) ∧
  (∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1)

/-- Total branching excess `B(H) = ∑ e ∈ H, (|e| - 2)`. -/
private def totalBranching (H : Finset (Finset (Fin n))) : ℕ :=
  ∑ e ∈ H, (e.card - 2)

/-- Edges of `H` incident to vertex `v`. -/
private def inc (H : Finset (Finset (Fin n))) (v : Fin n) : Finset (Finset (Fin n)) :=
  H.filter (fun e => v ∈ e)

/-- Vertex excess `ex(v) = ∑_{e ∋ v} (|e| - 2)`. -/
private def vertexExcess (H : Finset (Finset (Fin n))) (v : Fin n) : ℕ :=
  ∑ e ∈ inc H v, (e.card - 2)

/-- A proper partial `k`-edge-coloring of `H`: edges outside `H` have color `none`,
and distinct edges sharing a vertex never share the same color. -/
private def IsProper (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k)) : Prop :=
  (∀ e, (col e).isSome → e ∈ H) ∧
  (∀ e f c, col e = some c → col f = some c → e ≠ f → Disjoint e f)

/-- Color class `M_c`. -/
private def colorClass (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (c : Fin k) : Finset (Finset (Fin n)) :=
  H.filter (fun e => col e = some c)

/-- Branching capacity `B(c) = ∑_{e ∈ M_c} (|e| - 2)`. -/
private def colorBranching (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (c : Fin k) : ℕ :=
  ∑ e ∈ colorClass H col c, (e.card - 2)

/-- Colors missing at vertex `v`. -/
private def missing (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (v : Fin n) : Finset (Fin k) :=
  Finset.univ.filter (fun c => ∀ e ∈ H, v ∈ e → col e ≠ some c)

/-- Colored edges of `H` incident to `v`. -/
private def incCol (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (v : Fin n) : Finset (Finset (Fin n)) :=
  (inc H v).filter (fun e => (col e).isSome)

/-- All colored edges in `H`. -/
private def coloredEdges (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k)) :
    Finset (Finset (Fin n)) :=
  H.filter (fun e => (col e).isSome)

lemma mem_missing_iff {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {v : Fin n} {c : Fin k} :
    c ∈ missing H col v ↔ ∀ e ∈ H, v ∈ e → col e ≠ some c := by
  simp [missing]

lemma color_unique_at_vertex {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper H col)
    {e f : Finset (Fin n)} {v : Fin n} {c : Fin k}
    (he : col e = some c) (hf : col f = some c) (hve : v ∈ e) (hvf : v ∈ f) : e = f := by
  by_contra hne
  exact Finset.disjoint_left.1 (hp.2 e f c he hf hne) hve hvf

lemma linear_pair_unique {H : Finset (Finset (Fin n))} (hlin : IsLinearHypergraph H)
    {e f : Finset (Fin n)} (he : e ∈ H) (hf : f ∈ H) {u v : Fin n} (huv : u ≠ v)
    (hue : u ∈ e) (hve : v ∈ e) (huf : u ∈ f) (hvf : v ∈ f) : e = f := by
  by_contra hne
  have hle := hlin.2 e he f hf hne
  have hsub : ({u, v} : Finset (Fin n)) ⊆ e ∩ f := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.2 ⟨hue, huf⟩
    · exact Finset.mem_inter.2 ⟨hve, hvf⟩
  have hcard : 2 ≤ (e ∩ f).card := by
    rw [← Finset.card_pair huv]
    exact Finset.card_le_card hsub
  omega

/-- Fundamental degree-excess inequality in a linear hypergraph:
`∑_{e ∋ v} (|e| - 1) ≤ n - 1`, equivalently `deg(v) + ex(v) ≤ n - 1`. -/
lemma linear_deg_add_excess_le {H : Finset (Finset (Fin n))} (hlin : IsLinearHypergraph H)
    (v : Fin n) : (inc H v).card + vertexExcess H v ≤ n - 1 := by
  have hdisj : Set.PairwiseDisjoint (inc H v : Set (Finset (Fin n))) (fun e => e.erase v) := by
    intro e he f hf hne
    rw [Finset.mem_coe, inc, Finset.mem_filter] at he hf
    rw [Function.onFun, Finset.disjoint_left]
    intro w hwe hwf
    rw [Finset.mem_erase] at hwe hwf
    exact hne (linear_pair_unique hlin he.1 hf.1 hwe.1 hwe.2 he.2 hwf.2 hf.2)
  have hsub : (inc H v).biUnion (fun e => e.erase v) ⊆ Finset.univ.erase v := by
    intro w hw
    rw [Finset.mem_biUnion] at hw
    obtain ⟨e, _, hwe⟩ := hw
    exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hwe).1, Finset.mem_univ w⟩
  have hcard1 : ((inc H v).biUnion (fun e => e.erase v)).card =
      ∑ e ∈ inc H v, (e.erase v).card := Finset.card_biUnion hdisj
  have hcard2 : ((inc H v).biUnion (fun e => e.erase v)).card ≤ n - 1 := by
    calc ((inc H v).biUnion (fun e => e.erase v)).card
        ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
      _ = n - 1 := by simp [Finset.card_erase_of_mem]
  have hsum : (inc H v).card + vertexExcess H v = ∑ e ∈ inc H v, (e.erase v).card := by
    unfold vertexExcess
    have h1 : (inc H v).card = ∑ _e ∈ inc H v, 1 := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [inc, Finset.mem_filter] at he
    have h2 := hlin.1 e he.1
    rw [Finset.card_erase_of_mem he.2]
    omega
  rw [hcard1] at hcard2
  omega

/-- Number of missing colors at `v` is at least `k - deg_colored(v)`. -/
lemma card_missing_ge_sub_incCol {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (v : Fin n) :
    k - (incCol H col v).card ≤ (missing H col v).card := by
  let used := (Finset.univ : Finset (Fin k)).filter (fun c => ∃ e ∈ H, v ∈ e ∧ col e = some c)
  have hcomp : used.card + (missing H col v).card = k := by
    have : missing H col v = (Finset.univ : Finset (Fin k)).filter
        (fun c => ¬ ∃ e ∈ H, v ∈ e ∧ col e = some c) := by
      ext c; simp [missing]
    rw [this]
    simpa [used] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun c => ∃ e ∈ H, v ∈ e ∧ col e = some c)
  have hused_le : used.card ≤ (incCol H col v).card := by
    have hinj : ∀ c ∈ used, ∃ e ∈ incCol H col v, col e = some c := by
      intro c hc
      simp only [used, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨e, heH, hve, hce⟩ := hc
      exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨heH, hve⟩, by simp [hce]⟩, hce⟩
    choose f hf_mem hf_col using hinj
    have hsub : used ⊆ (incCol H col v).biUnion (fun e => match col e with | some c => {c} | none => ∅) := by
      intro c hc
      rw [Finset.mem_biUnion]
      exact ⟨f c hc, hf_mem c hc, by simp [hf_col c hc]⟩
    calc used.card
        ≤ ((incCol H col v).biUnion (fun e => match col e with | some c => {c} | none => ∅)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ e ∈ incCol H col v, (match col e with | some c => ({c} : Finset (Fin k)) | none => ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ incCol H col v, 1 := by
          refine Finset.sum_le_sum fun e _ => ?_
          cases col e <;> simp
      _ = (incCol H col v).card := by simp
  omega

/-- Exact missing-color lower bound in a linear hypergraph with `n` colors. -/
lemma card_missing_ge_linear {H : Finset (Finset (Fin n))} (hlin : IsLinearHypergraph H)
    {col : Finset (Fin n) → Option (Fin n)} (_hp : IsProper H col) (v : Fin n)
    (hn : 0 < n) :
    1 + vertexExcess H v + ((inc H v).filter (fun e => (col e).isNone)).card ≤
      (missing H col v).card := by
  have hdeg := linear_deg_add_excess_le hlin v
  have hsplit : (incCol H col v).card + ((inc H v).filter (fun e => (col e).isNone)).card =
      (inc H v).card := by
    have : (inc H v).filter (fun e => (col e).isNone) =
        (inc H v).filter (fun e => ¬ (col e).isSome) := by
      ext e; simp
    rw [incCol, this]
    exact Finset.card_filter_add_card_filter_not _
  have hmiss := card_missing_ge_sub_incCol (H := H) (col := col) v
  omega

/-- Sum of `colorBranching` over any subset of colors is at most `totalBranching`. -/
lemma sum_colorBranching_le_total {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (S : Finset (Fin k)) :
    ∑ c ∈ S, colorBranching H col c ≤ totalBranching H := by
  unfold colorBranching totalBranching
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin k)) (fun c => colorClass H col c) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro e hea heb
    simp only [colorClass, Finset.mem_filter] at hea heb
    exact hab (Option.some.inj (hea.2.symm.trans heb.2))
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum_of_subset ?_
  intro e he
  rw [Finset.mem_biUnion] at he
  obtain ⟨c, _, hce⟩ := he
  exact (Finset.mem_filter.1 hce).1

end Basics

/- ### Section 2: Hyperedge Kempe Components & Exact Leaf–Cyclomatic Identity -/

section Kempe

variable {n k : ℕ}

/-- One step in the `2`-colored hypergraph `M_α ∪ M_β`. -/
private def KempeStep (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (α β : Fin k) (u v : Fin n) : Prop :=
  ∃ e ∈ H, (col e = some α ∨ col e = some β) ∧ u ∈ e ∧ v ∈ e

/-- Reachability in `M_α ∪ M_β`. -/
private def KempeReach (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (α β : Fin k) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (KempeStep H col α β)

lemma kempeStep_symm {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {α β : Fin k} {u v : Fin n} (h : KempeStep H col α β u v) :
    KempeStep H col α β v u := by
  obtain ⟨e, he, hc, hu, hv⟩ := h
  exact ⟨e, he, hc, hv, hu⟩

lemma kempeReach_symm {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {α β : Fin k} {u v : Fin n} (h : KempeReach H col α β u v) :
    KempeReach H col α β v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ huv ih => exact (Relation.ReflTransGen.single (kempeStep_symm huv)).trans ih

lemma kempeReach_trans {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {α β : Fin k} {u v w : Fin n}
    (h1 : KempeReach H col α β u v) (h2 : KempeReach H col α β v w) :
    KempeReach H col α β u w :=
  h1.trans h2

/-- Vertex set of the `(α, β)`-component containing `x`. -/
private def compVerts (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (α β : Fin k) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (KempeReach H col α β x)

/-- Edge set of the `(α, β)`-component containing `x`. -/
private def compEdges (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (α β : Fin k) (x : Fin n) : Finset (Finset (Fin n)) :=
  (H.filter (fun e => col e = some α ∨ col e = some β)).filter
    (fun e => ∃ v ∈ e, KempeReach H col α β x v)

lemma mem_compVerts_of_mem_compEdges {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} {α β : Fin k} {x w : Fin n}
    {e : Finset (Fin n)} (he : e ∈ compEdges H col α β x) (hw : w ∈ e) :
    w ∈ compVerts H col α β x := by
  simp only [compEdges, Finset.mem_filter] at he
  obtain ⟨⟨heH, hc⟩, v, hv, hxv⟩ := he
  simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hxv.tail ⟨e, heH, hc, hv, hw⟩

lemma mem_compEdges_of_mem_compVerts {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} {α β : Fin k} {x v : Fin n}
    {e : Finset (Fin n)} (heH : e ∈ H) (hc : col e = some α ∨ col e = some β)
    (hv : v ∈ e) (hxv : v ∈ compVerts H col α β x) :
    e ∈ compEdges H col α β x := by
  simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hxv
  exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨heH, hc⟩, ⟨v, hv, hxv⟩⟩

/-- Swap colors `α ↔ β` on the connected component of `x` in `M_α ∪ M_β`. -/
private def kempeSwap (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (α β : Fin k) (x : Fin n) (e : Finset (Fin n)) : Option (Fin k) :=
  if e ∈ compEdges H col α β x then
    if col e = some α then some β else if col e = some β then some α else col e
  else col e

/-- Lemma 1.1: Hyperedge Kempe swap ALWAYS produces a valid proper coloring. -/
theorem isProper_kempeSwap {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper H col)
    (α β : Fin k) (x : Fin n) : IsProper H (kempeSwap H col α β x) := by
  refine ⟨?_, ?_⟩
  · intro e he
    unfold kempeSwap at he
    split_ifs at he with h1 h2 h3
    · exact (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).1
    · exact (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).1
    · exact hp.1 e he
    · exact hp.1 e he
  · intro e f c he hf hne
    rw [Finset.disjoint_left]
    intro v hve hvf
    unfold kempeSwap at he hf
    by_cases hce : e ∈ compEdges H col α β x <;> by_cases hcf : f ∈ compEdges H col α β x
    · simp only [hce, hcf, ↓reduceIte] at he hf
      split_ifs at he with hae hbe <;> split_ifs at hf with haf hbf
      · exact Finset.disjoint_left.1 (hp.2 e f α hae haf hne) hve hvf
      · have hab : β = α := Option.some.inj (he.trans hf.symm)
        subst hab; exact Finset.disjoint_left.1 (hp.2 e f β hae hbf hne) hve hvf
      · exact (Finset.mem_filter.1 hcf).1 |> (fun h => by
          rcases (Finset.mem_filter.1 h).2 with h' | h' <;> contradiction)
      · have hab : α = β := Option.some.inj (he.trans hf.symm)
        subst hab; exact Finset.disjoint_left.1 (hp.2 e f α hbe haf hne) hve hvf
      · exact Finset.disjoint_left.1 (hp.2 e f β hbe hbf hne) hve hvf
      · exact (Finset.mem_filter.1 hcf).1 |> (fun h => by
          rcases (Finset.mem_filter.1 h).2 with h' | h' <;> contradiction)
      · exact (Finset.mem_filter.1 hce).1 |> (fun h => by
          rcases (Finset.mem_filter.1 h).2 with h' | h' <;> contradiction)
      · exact (Finset.mem_filter.1 hce).1 |> (fun h => by
          rcases (Finset.mem_filter.1 h).2 with h' | h' <;> contradiction)
      · exact Finset.disjoint_left.1 (hp.2 e f c he hf hne) hve hvf
    · simp only [hce, hcf, ↓reduceIte] at he hf
      have hv_comp : v ∈ compVerts H col α β x := mem_compVerts_of_mem_compEdges hce hve
      have hfH : f ∈ H := hp.1 f (by simp [hf])
      split_ifs at he with hae hbe
      · have hfc : col f = some β := hf.trans (congrArg some (Option.some.inj he).symm)
        exact hcf (mem_compEdges_of_mem_compVerts hfH (Or.inr hfc) hvf hv_comp)
      · have hfc : col f = some α := hf.trans (congrArg some (Option.some.inj he).symm)
        exact hcf (mem_compEdges_of_mem_compVerts hfH (Or.inl hfc) hvf hv_comp)
      · exact Finset.disjoint_left.1 (hp.2 e f c he hf hne) hve hvf
    · simp only [hce, hcf, ↓reduceIte] at he hf
      have hv_comp : v ∈ compVerts H col α β x := mem_compVerts_of_mem_compEdges hcf hvf
      have heH : e ∈ H := hp.1 e (by simp [he])
      split_ifs at hf with haf hbf
      · have hec : col e = some β := he.trans (congrArg some (Option.some.inj hf).symm)
        exact hce (mem_compEdges_of_mem_compVerts heH (Or.inr hec) hve hv_comp)
      · have hec : col e = some α := he.trans (congrArg some (Option.some.inj hf).symm)
        exact hce (mem_compEdges_of_mem_compVerts heH (Or.inl hec) hve hv_comp)
      · exact Finset.disjoint_left.1 (hp.2 e f c he hf hne) hve hvf
    · simp only [hce, hcf, ↓reduceIte] at he hf
      exact Finset.disjoint_left.1 (hp.2 e f c he hf hne) hve hvf

lemma kempeSwap_eq_of_not_mem {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} {α β : Fin k} {x : Fin n}
    {e : Finset (Fin n)} (h : e ∉ compEdges H col α β x) :
    kempeSwap H col α β x e = col e := by
  simp [kempeSwap, h]

lemma kempeSwap_coloredEdges_eq {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (α β : Fin k) (x : Fin n) :
    coloredEdges H (kempeSwap H col α β x) = coloredEdges H col := by
  ext e
  simp only [coloredEdges, Finset.mem_filter]
  unfold kempeSwap
  by_cases h : e ∈ compEdges H col α β x
  · simp only [h, ↓reduceIte]
    split_ifs with h1 h2
    · simp [h1]
    · simp [h2]
    · rfl
  · simp [h]

lemma missing_kempeSwap_outside {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} {α β : Fin k} {x v : Fin n}
    (hv : v ∉ compVerts H col α β x) :
    missing H (kempeSwap H col α β x) v = missing H col v := by
  ext c
  simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro h e heH hve
  · have hnot : e ∉ compEdges H col α β x := fun hce => hv (mem_compVerts_of_mem_compEdges hce hve)
    simpa [kempeSwap_eq_of_not_mem hnot] using h e heH hve
  · have hnot : e ∉ compEdges H col α β x := fun hce => hv (mem_compVerts_of_mem_compEdges hce hve)
    simpa [kempeSwap_eq_of_not_mem hnot] using h e heH hve

lemma missing_kempeSwap_other_color {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} {α β c : Fin k} {x v : Fin n}
    (hcα : c ≠ α) (hcβ : c ≠ β) :
    c ∈ missing H (kempeSwap H col α β x) v ↔ c ∈ missing H col v := by
  simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro h e heH hve hec
  · apply h e heH hve
    unfold kempeSwap
    split_ifs with h1 h2 h3
    · rw [hec] at h2; exact absurd (Option.some.inj h2) hcα
    · rw [hec] at h3; exact absurd (Option.some.inj h3) hcβ
    · exact hec
    · exact hec
  · apply h e heH hve
    unfold kempeSwap at hec
    split_ifs at hec with h1 h2 h3
    · exact absurd (Option.some.inj hec).symm hcβ
    · exact absurd (Option.some.inj hec).symm hcα
    · exact hec
    · exact hec

lemma missing_kempeSwap_swap_inside {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} {α β : Fin k} {x v : Fin n}
    (hαβ : α ≠ β) (hv : v ∈ compVerts H col α β x) :
    (β ∈ missing H (kempeSwap H col α β x) v ↔ α ∈ missing H col v) ∧
    (α ∈ missing H (kempeSwap H col α β x) v ↔ β ∈ missing H col v) := by
  constructor
  · simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h e heH hve hec
    · have hce := mem_compEdges_of_mem_compVerts heH (Or.inl hec) hve hv
      apply h e heH hve
      simp [kempeSwap, hce, hec]
    · unfold kempeSwap at hec
      by_cases hce : e ∈ compEdges H col α β x
      · simp only [hce, ↓reduceIte] at hec
        split_ifs at hec with ha hb
        · exact h e heH hve ha
        · exact absurd (Option.some.inj hec) hαβ
        · exact absurd (Finset.mem_filter.1 (Finset.mem_filter.1 hce).1).2 (by push Not; exact ⟨ha, hb⟩)
      · simp only [hce, ↓reduceIte] at hec
        exact hce (mem_compEdges_of_mem_compVerts heH (Or.inr hec) hve hv)
  · simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h e heH hve hec
    · have hce := mem_compEdges_of_mem_compVerts heH (Or.inr hec) hve hv
      apply h e heH hve
      simp [kempeSwap, hce, hec, hαβ.symm]
    · unfold kempeSwap at hec
      by_cases hce : e ∈ compEdges H col α β x
      · simp only [hce, ↓reduceIte] at hec
        split_ifs at hec with ha hb
        · exact absurd (Option.some.inj hec).symm hαβ
        · exact h e heH hve hb
        · exact absurd (Finset.mem_filter.1 (Finset.mem_filter.1 hce).1).2 (by push Not; exact ⟨ha, hb⟩)
      · simp only [hce, ↓reduceIte] at hec
        exact hce (mem_compEdges_of_mem_compVerts heH (Or.inl hec) hve hv)

/-- Leaves of the `(α, β)`-component of `x`: vertices of degree 1 in `compEdges`. -/
private def compLeaves (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (α β : Fin k) (x : Fin n) : Finset (Fin n) :=
  (compVerts H col α β x).filter (fun v => ((compEdges H col α β x).filter (fun e => v ∈ e)).card = 1)

/-- Cyclomatic number of the bipartite incidence graph of the `(α, β)`-component of `x`. -/
private def compCyc (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (α β : Fin k) (x : Fin n) : ℕ :=
  (∑ e ∈ compEdges H col α β x, e.card) + 1 -
    ((compVerts H col α β x).card + (compEdges H col α β x).card)

/-- Core spanning-tree inequality for any connected edge family:
`|V_K| + |E_K| ≤ (∑_{e ∈ E_K} |e|) + 1`. -/
lemma connected_incidence_ineq {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (α β : Fin k) (x : Fin n) :
    (compVerts H col α β x).card + (compEdges H col α β x).card ≤
      (∑ e ∈ compEdges H col α β x, e.card) + 1 := by
  let V := compVerts H col α β x
  let E := compEdges H col α β x
  -- Induction on the number of remaining edges `E \ F`, maintaining a subset `F ⊆ E`
  -- with covered vertex set `U(F) = insert x (F.biUnion id)` satisfying
  -- `U(F).card + F.card ≤ (∑ e ∈ F, e.card) + 1`!
  have hstep : ∀ (m : ℕ) (F : Finset (Finset (Fin n))),
      F ⊆ E → (E \ F).card = m →
      (insert x (F.biUnion id)).card + F.card ≤ (∑ e ∈ F, e.card) + 1 →
      (∀ v ∈ insert x (F.biUnion id), v ∈ V) →
      V.card + E.card ≤ (∑ e ∈ E, e.card) + 1 := by
    intro m
    induction m with
    | zero =>
      intro F hFE hzero hineq _
      have hEF : F = E := by
        apply Finset.Subset.antisymm hFE
        intro e he
        by_contra hnot
        have : e ∈ E \ F := Finset.mem_sdiff.2 ⟨he, hnot⟩
        rw [Finset.card_eq_zero] at hzero
        rw [hzero] at this
        exact Finset.notMem_empty e this
      have hVsub : V ⊆ insert x (E.biUnion id) := by
        intro v hv
        simp only [V, compVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases Relation.ReflTransGen.cases_tail hv with hvx | ⟨u, hxu, huv⟩
        · rw [hvx]; exact Finset.mem_insert_self x _
        · obtain ⟨e, heH, hc, hu, hve⟩ := huv
          have heE : e ∈ E := mem_compEdges_of_mem_compVerts heH hc hu
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxu⟩)
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨e, heE, hve⟩)
      rw [hEF] at hineq
      have hVle := Finset.card_le_card hVsub
      omega
    | succ m ih =>
      intro F hFE hcard hineq hUsub
      -- Find an edge `e ∈ E \ F` intersecting `U := insert x (F.biUnion id)`!
      let U := insert x (F.biUnion id)
      have hexists : ∃ e ∈ E \ F, (e ∩ U).Nonempty := by
        have hne : (E \ F).Nonempty := Finset.card_pos.1 (by omega)
        obtain ⟨e0, he0⟩ := hne
        have he0E : e0 ∈ E := (Finset.mem_sdiff.1 he0).1
        obtain ⟨v0, hv0e0, hxv0⟩ := (Finset.mem_filter.1 he0E).2
        -- Walk along the Kempe path from `x ∈ U` to `v0`:
        -- Either `v0 ∈ U` (so `e0` already intersects `U`), or some step crosses from `U` to `V \ U`!
        by_cases hv0U : v0 ∈ U
        · exact ⟨e0, he0, ⟨v0, Finset.mem_inter.2 ⟨hv0e0, hv0U⟩⟩⟩
        · have hcross : ∀ w, KempeReach H col α β x w → w ∉ U →
              ∃ e ∈ E \ F, (e ∩ U).Nonempty := by
            intro w hxw
            induction hxw with
            | refl => intro hnot; exact absurd (Finset.mem_insert_self x _) hnot
            | tail hxu huv ihw =>
              rename_i u w'
              intro hw'U
              by_cases huU : u ∈ U
              · obtain ⟨e, heH, hc, hue, hw'e⟩ := huv
                have heE : e ∈ E := mem_compEdges_of_mem_compVerts heH hc hue
                  (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxu⟩)
                have henotF : e ∉ F := fun heF =>
                  hw'U (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨e, heF, hw'e⟩))
                exact ⟨e, Finset.mem_sdiff.2 ⟨heE, henotF⟩, ⟨u, Finset.mem_inter.2 ⟨hue, huU⟩⟩⟩
              · exact ihw huU
          exact hcross v0 hxv0 hv0U
      obtain ⟨e, heEF, ⟨w0, hw0⟩⟩ := hexists
      have heE : e ∈ E := (Finset.mem_sdiff.1 heEF).1
      have henotF : e ∉ F := (Finset.mem_sdiff.1 heEF).2
      let F' := insert e F
      have hF'E : F' ⊆ E := Finset.insert_subset heE hFE
      have hcard' : (E \ F').card = m := by
        have : E \ F' = (E \ F).erase e := by
          ext a; simp [F', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
        rw [this, Finset.card_erase_of_mem heEF, hcard]; simp
      have hU' : insert x (F'.biUnion id) = U ∪ e := by
        ext a
        simp only [F', U, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion, id_eq]
        constructor
        · rintro (rfl | ⟨b, rfl | hb, hab⟩)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hab
          · exact Or.inl (Or.inr ⟨b, hb, hab⟩)
        · rintro ((rfl | ⟨b, hb, hab⟩) | hae)
          · exact Or.inl rfl
          · exact Or.inr ⟨b, Or.inr hb, hab⟩
          · exact Or.inr ⟨e, Or.inl rfl, hae⟩
      have hU'card : (insert x (F'.biUnion id)).card + 1 ≤ (insert x (F.biUnion id)).card + e.card := by
        rw [hU']
        have h1 := Finset.card_union_add_card_inter U e
        have hpos : 1 ≤ (U ∩ e).card := Finset.card_pos.2 ⟨w0, by rwa [Finset.inter_comm]⟩
        dsimp [U] at h1 hpos ⊢
        omega
      have hineq' : (insert x (F'.biUnion id)).card + F'.card ≤ (∑ a ∈ F', a.card) + 1 := by
        rw [Finset.card_insert_of_notMem henotF, Finset.sum_insert henotF]
        omega
      have hU'sub : ∀ v ∈ insert x (F'.biUnion id), v ∈ V := by
        rw [hU']
        intro v hv
        rcases Finset.mem_union.1 hv with hvU | hve
        · exact hUsub v hvU
        · exact mem_compVerts_of_mem_compEdges heE hve
      exact ih F' hF'E hcard' hineq' hU'sub
  exact hstep E.card ∅ (Finset.empty_subset E) (by simp) (by simp) (by
    intro v hv
    simp only [Finset.biUnion_empty, Finset.mem_insert, Finset.notMem_empty, or_false] at hv
    subst hv
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)

/-- **Theorem 1.2 (Exact Leaf–Cyclomatic Identity)**:
For any nontrivial connected component `K` (`(compEdges H col α β x).Nonempty`) of `M_α ∪ M_β`
with `α ≠ β`, `|L(K)| + 2 * cyc(K) = 2 + ∑_{e ∈ E_K} (|e| - 2)`. -/
theorem leaf_cyclomatic_identity {H : Finset (Finset (Fin n))} (hlin : IsLinearHypergraph H)
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper H col)
    {α β : Fin k} (_hαβ : α ≠ β) (x : Fin n) (hne : (compEdges H col α β x).Nonempty) :
    (compLeaves H col α β x).card + 2 * compCyc H col α β x =
      2 + ∑ e ∈ compEdges H col α β x, (e.card - 2) := by
  let V := compVerts H col α β x
  let E := compEdges H col α β x
  let L := compLeaves H col α β x
  -- 1. Every `v ∈ V` has degree 1 or 2 in `E`.
  have hdeg_bounds : ∀ v ∈ V, 1 ≤ (E.filter (fun e => v ∈ e)).card ∧
      (E.filter (fun e => v ∈ e)).card ≤ 2 := by
    intro v hv
    constructor
    · -- At least 1: since E is nonempty, some edge e0 ∈ E contains some u ∈ V;
      -- if v = x and x ∈ e0 done; otherwise follow path between v and u!
      obtain ⟨e0, he0E⟩ := hne
      obtain ⟨u, hue0, hxu⟩ := (Finset.mem_filter.1 he0E).2
      have hxv : KempeReach H col α β x v := (Finset.mem_filter.1 hv).2
      have huv : KempeReach H col α β u v := (kempeReach_symm hxu).trans hxv
      rcases Relation.ReflTransGen.cases_tail huv with rfl | ⟨w, _, hwv⟩
      · exact Finset.card_pos.2 ⟨e0, Finset.mem_filter.2 ⟨he0E, hue0⟩⟩
      · obtain ⟨e, heH, hc, _, hve⟩ := hwv
        exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨mem_compEdges_of_mem_compVerts heH hc hve hv, hve⟩⟩
    · -- At most 2: every e ∈ E touching v has color α or β, and at most one of each!
      let Eα := (E.filter (fun e => v ∈ e)).filter (fun e => col e = some α)
      let Eβ := (E.filter (fun e => v ∈ e)).filter (fun e => col e = some β)
      have hsub : E.filter (fun e => v ∈ e) ⊆ Eα ∪ Eβ := by
        intro e he
        rw [Finset.mem_union]
        have heE := (Finset.mem_filter.1 he).1
        rcases (Finset.mem_filter.1 (Finset.mem_filter.1 heE).1).2 with ha | hb
        · exact Or.inl (Finset.mem_filter.2 ⟨he, ha⟩)
        · exact Or.inr (Finset.mem_filter.2 ⟨he, hb⟩)
      have hα1 : Eα.card ≤ 1 := Finset.card_le_one.2 fun e he f hf => by
        simp only [Eα, Finset.mem_filter] at he hf
        exact color_unique_at_vertex hp he.2 hf.2 he.1.2 hf.1.2
      have hβ1 : Eβ.card ≤ 1 := Finset.card_le_one.2 fun e he f hf => by
        simp only [Eβ, Finset.mem_filter] at he hf
        exact color_unique_at_vertex hp he.2 hf.2 he.1.2 hf.1.2
      calc (E.filter (fun e => v ∈ e)).card
          ≤ (Eα ∪ Eβ).card := Finset.card_le_card hsub
        _ ≤ Eα.card + Eβ.card := Finset.card_union_le _ _
        _ ≤ 2 := by omega
  -- 2. Double counting: `∑_{e ∈ E} |e| = ∑_{v ∈ V} deg_E(v) = 2 * |V| - |L|`.
  have hdouble : ∑ e ∈ E, e.card = ∑ v ∈ V, (E.filter (fun e => v ∈ e)).card := by
    have h1 : ∀ e ∈ E, e.card = ∑ v ∈ V, if v ∈ e then 1 else 0 := by
      intro e he
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun hv => ⟨mem_compVerts_of_mem_compEdges he hv, hv⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
  have hdeg_sum : (∑ v ∈ V, (E.filter (fun e => v ∈ e)).card) + L.card = 2 * V.card := by
    have hsplit : L.card = ∑ v ∈ V, if (E.filter (fun e => v ∈ e)).card = 1 then 1 else 0 := by
      rw [Finset.sum_boole, Nat.cast_id]; rfl
    rw [hsplit, ← Finset.sum_add_distrib]
    have h2 : 2 * V.card = ∑ _v ∈ V, 2 := by simp [mul_comm]
    rw [h2]
    refine Finset.sum_congr rfl fun v hv => ?_
    have ⟨hlo, hhi⟩ := hdeg_bounds v hv
    split_ifs with h1 <;> omega
  -- 3. Edge size split: `∑_{e ∈ E} |e| = 2 * |E| + ∑_{e ∈ E} (|e| - 2)`.
  have hedge_sum : ∑ e ∈ E, e.card = 2 * E.card + ∑ e ∈ E, (e.card - 2) := by
    have h2 : 2 * E.card = ∑ _e ∈ E, 2 := by simp [mul_comm]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have heH : e ∈ H := (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).1
    have hge2 := hlin.1 e heH
    omega
  -- 4. Combine with `connected_incidence_ineq`!
  have hinc : V.card + E.card ≤ (∑ e ∈ E, e.card) + 1 :=
    connected_incidence_ineq (H := H) (col := col) α β x
  unfold compCyc
  change L.card + 2 * ((∑ e ∈ E, e.card) + 1 - (V.card + E.card)) =
    2 + ∑ e ∈ E, (e.card - 2)
  omega

/-- Leaf bound corollary: `|L(K)| ≤ 2 + B(α) + B(β)`. -/
lemma card_compLeaves_le {H : Finset (Finset (Fin n))} (hlin : IsLinearHypergraph H)
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper H col)
    {α β : Fin k} (hαβ : α ≠ β) (x : Fin n) (hne : (compEdges H col α β x).Nonempty) :
    (compLeaves H col α β x).card ≤ 2 + colorBranching H col α + colorBranching H col β := by
  have hid := leaf_cyclomatic_identity hlin hp hαβ x hne
  have hsub : compEdges H col α β x ⊆ colorClass H col α ∪ colorClass H col β := by
    intro e he
    rw [Finset.mem_union]
    have h1 := Finset.mem_filter.1 (Finset.mem_filter.1 he).1
    rcases h1.2 with ha | hb
    · exact Or.inl (Finset.mem_filter.2 ⟨h1.1, ha⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨h1.1, hb⟩)
  have hdisj : Disjoint (colorClass H col α) (colorClass H col β) := by
    rw [Finset.disjoint_left]
    intro e ha hb
    simp only [colorClass, Finset.mem_filter] at ha hb
    exact hαβ (Option.some.inj (ha.2.symm.trans hb.2))
  have hsum_le : ∑ e ∈ compEdges H col α β x, (e.card - 2) ≤
      colorBranching H col α + colorBranching H col β := by
    calc ∑ e ∈ compEdges H col α β x, (e.card - 2)
        ≤ ∑ e ∈ colorClass H col α ∪ colorClass H col β, (e.card - 2) :=
          Finset.sum_le_sum_of_subset hsub
      _ = colorBranching H col α + colorBranching H col β := by
          rw [Finset.sum_union hdisj]; rfl
  omega

/-- A vertex `v ∈ compVerts x α β` that misses exactly one of `α, β` is a leaf of `K`. -/
lemma mem_compLeaves_of_missing_one {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper H col)
    {α β : Fin k} {x v : Fin n} (hv : v ∈ compVerts H col α β x)
    (hxor : (α ∈ missing H col v ∧ β ∉ missing H col v) ∨
            (β ∈ missing H col v ∧ α ∉ missing H col v)) :
    v ∈ compLeaves H col α β x := by
  rw [compLeaves, Finset.mem_filter]
  refine ⟨hv, ?_⟩
  rcases hxor with ⟨hα, hβ⟩ | ⟨hβ, hα⟩
  · simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hα hβ
    obtain ⟨e, heH, hve, hce⟩ := hβ
    have heE := mem_compEdges_of_mem_compVerts heH (Or.inr hce) hve hv
    have hEq : (compEdges H col α β x).filter (fun f => v ∈ f) = {e} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨hfE, hvf⟩
        have h1 := Finset.mem_filter.1 (Finset.mem_filter.1 hfE).1
        rcases h1.2 with hfa | hfb
        · exact absurd hfa (hα f h1.1 hvf)
        · exact color_unique_at_vertex hp hfb hce hvf hve
      · rintro rfl; exact ⟨heE, hve⟩
    rw [hEq, Finset.card_singleton]
  · simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hα hβ
    obtain ⟨e, heH, hve, hce⟩ := hα
    have heE := mem_compEdges_of_mem_compVerts heH (Or.inl hce) hve hv
    have hEq : (compEdges H col α β x).filter (fun f => v ∈ f) = {e} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨hfE, hvf⟩
        have h1 := Finset.mem_filter.1 (Finset.mem_filter.1 hfE).1
        rcases h1.2 with hfa | hfb
        · exact color_unique_at_vertex hp hfa hce hvf hve
        · exact absurd hfb (hβ f h1.1 hvf)
      · rintro rfl; exact ⟨heE, hve⟩
    rw [hEq, Finset.card_singleton]

end Kempe

/- ### Section 3: Generalized 2-Edge Vizing Fan & Master Fan–Branching Inequality -/

section VizingFan

variable {n k : ℕ}

/-- Update a single edge's color. -/
private def setCol (col : Finset (Fin n) → Option (Fin k)) (e : Finset (Fin n))
    (oc : Option (Fin k)) (f : Finset (Fin n)) : Option (Fin k) :=
  if f = e then oc else col f

lemma isProper_setCol_some {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper H col)
    {e : Finset (Fin n)} (heH : e ∈ H) {c : Fin k}
    (hfree : ∀ v ∈ e, c ∈ missing H col v) :
    IsProper H (setCol col e (some c)) := by
  refine ⟨?_, ?_⟩
  · intro f hf
    unfold setCol at hf
    split_ifs at hf with h
    · exact h ▸ heH
    · exact hp.1 f hf
  · intro f1 f2 d h1 h2 hne
    unfold setCol at h1 h2
    split_ifs at h1 with hf1 <;> split_ifs at h2 with hf2
    · exact absurd (hf1.trans hf2.symm) hne
    · subst hf1
      have hcd : c = d := Option.some.inj h1
      subst hcd
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (mem_missing_iff.1 (hfree v hv1)) f2 (hp.1 f2 (by simp [h2])) hv2 h2
    · subst hf2
      have hcd : c = d := Option.some.inj h2
      subst hcd
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (mem_missing_iff.1 (hfree v hv2)) f1 (hp.1 f1 (by simp [h1])) hv1 h1
    · exact hp.2 f1 f2 d h1 h2 hne

/-- Recoloring an already-colored 2-edge `{x, w}` to a color `c` missing at `x` and `w`. -/
lemma isProper_recolor_pair {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper H col)
    {x w : Fin n} (heH : ({x, w} : Finset (Fin n)) ∈ H) {c : Fin k}
    (hx : c ∈ missing H col x) (hw : c ∈ missing H col w) :
    IsProper H (setCol col {x, w} (some c)) := by
  apply isProper_setCol_some hp heH
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> assumption

/-- A valid Vizing fan chain `[w₀, w₁, ..., w_r]` around pivot `x` starting from `w₀ = y`:
- `L` is nonempty and `Nodup`, with head `y`,
- all `w ∈ L` satisfy `w ≠ x` and `{x, w} ∈ H`,
- `{x, y}` is uncolored,
- for every adjacent pair `w_i, w_{i+1}` in `L`, `{x, w_{i+1}}` has a color `c` missing at `w_i`. -/
private inductive FanChain (H : Finset (Finset (Fin n))) (col : Finset (Fin n) → Option (Fin k))
    (x y : Fin n) : List (Fin n) → Prop
  | base (hxy : x ≠ y) (heH : ({x, y} : Finset (Fin n)) ∈ H)
      (huncol : col {x, y} = none) :
      FanChain H col x y [y]
  | snoc {L : List (Fin n)} {w w' : Fin n} {c : Fin k}
      (hL : FanChain H col x y L)
      (hlast : L.getLast? = some w)
      (hnotmem : w' ∉ L)
      (hxw' : x ≠ w')
      (heH : ({x, w'} : Finset (Fin n)) ∈ H)
      (hcol : col {x, w'} = some c)
      (hmiss : c ∈ missing H col w) :
      FanChain H col x y (L ++ [w'])

lemma fanChain_nodup {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {x y : Fin n} {L : List (Fin n)} (h : FanChain H col x y L) : L.Nodup := by
  induction h with
  | base => simp
  | snoc _ _ hnotmem _ _ _ _ ih =>
    rw [List.nodup_append]
    exact ⟨ih, List.nodup_singleton _, fun a ha b hb => by
      rw [List.mem_singleton.1 hb]; rintro rfl; exact hnotmem ha⟩

lemma fanChain_head_mem {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {x y : Fin n} {L : List (Fin n)} (h : FanChain H col x y L) : y ∈ L := by
  induction h with
  | base => simp
  | snoc _ _ _ _ _ _ _ ih => exact List.mem_append_left _ ih

lemma fanChain_ne_x {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {x y : Fin n} {L : List (Fin n)} (h : FanChain H col x y L) :
    ∀ w ∈ L, x ≠ w := by
  induction h with
  | base hxy _ _ => intro w hw; simp at hw; rwa [hw]
  | snoc _ _ _ hxw' _ _ _ ih =>
    intro w hw
    rcases List.mem_append.1 hw with hwL | hww'
    · exact ih w hwL
    · rw [List.mem_singleton.1 hww']; exact hxw'

lemma fanChain_mem_H {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {x y : Fin n} {L : List (Fin n)} (h : FanChain H col x y L) :
    ∀ w ∈ L, ({x, w} : Finset (Fin n)) ∈ H := by
  induction h with
  | base _ heH _ => intro w hw; simp at hw; rwa [hw]
  | snoc _ _ _ _ heH _ _ ih =>
    intro w hw
    rcases List.mem_append.1 hw with hwL | hww'
    · exact ih w hwL
    · rw [List.mem_singleton.1 hww']; exact heH

lemma fanChain_tail_colored {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {x y : Fin n} {L : List (Fin n)} (h : FanChain H col x y L) :
    ∀ w ∈ L, w ≠ y → (col {x, w}).isSome := by
  induction h with
  | base => intro w hw hne; simp at hw; exact absurd hw hne
  | snoc _ _ _ _ _ hcol _ ih =>
    intro w hw hne
    rcases List.mem_append.1 hw with hwL | hww'
    · exact ih w hwL hne
    · rw [List.mem_singleton.1 hww', hcol]; simp

/-- Peeling a fan chain from the back: if a color `c` is missing at both `x` and the last vertex `w`
of a `FanChain`, then we can extend `coloredEdges` strictly by `{x, y}`! -/
lemma extend_of_fanChain_missing {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper H col)
    {x y : Fin n} {L : List (Fin n)} (hL : FanChain H col x y L)
    {w : Fin n} (hlast : L.getLast? = some w) {c : Fin k}
    (hx : c ∈ missing H col x) (hw : c ∈ missing H col w) :
    ∃ col' : Finset (Fin n) → Option (Fin k),
      IsProper H col' ∧ coloredEdges H col' = insert {x, y} (coloredEdges H col) := by
  induction hlen : L.length using Nat.strong_induction_on generalizing col L w c with
  | h m ih =>
    cases hL with
    | base hxy heH huncol =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      refine ⟨setCol col {x, y} (some c), isProper_recolor_pair hp heH hx hw, ?_⟩
      ext e
      simp only [coloredEdges, Finset.mem_filter, Finset.mem_insert]
      unfold setCol
      by_cases he : e = {x, y}
      · subst he; simp [heH]
      · simp [he]
    | @snoc L₀ w₀ w' c' hprev hprev_last hnotmem hxw' heH hcol hmiss =>
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      -- Recolor `{x, w'}` from `c'` to `c`, obtaining `col1`!
      let col1 := setCol col {x, w'} (some c)
      have hp1 : IsProper H col1 := isProper_recolor_pair hp heH hx hw
      have hce1 : coloredEdges H col1 = coloredEdges H col := by
        ext e
        simp only [coloredEdges, Finset.mem_filter, col1, setCol]
        by_cases he : e = {x, w'}
        · subst he; simp [heH, hcol]
        · simp [he]
      have hcc' : c ≠ c' := by
        rintro rfl
        exact (mem_missing_iff.1 hx) {x, w'} heH (Finset.mem_insert_self _ _) hcol
      have hx1 : c' ∈ missing H col1 x := by
        rw [mem_missing_iff]
        intro e heH' hxe hec'
        unfold col1 setCol at hec'
        split_ifs at hec' with h
        · exact hcc' (Option.some.inj hec')
        · exact h (color_unique_at_vertex hp hec' hcol hxe (Finset.mem_insert_self _ _))
      have hw0_mem : w₀ ∈ L₀ := List.mem_of_getLast? hprev_last
      have hw01 : c' ∈ missing H col1 w₀ := by
        rw [mem_missing_iff]
        intro e heH' hw0e hec'
        unfold col1 setCol at hec'
        split_ifs at hec' with h
        · exact hcc' (Option.some.inj hec')
        · exact (mem_missing_iff.1 hmiss) e heH' hw0e hec'
      have hprev1 : FanChain H col1 x y L₀ := by
        have hpres : ∀ {M : List (Fin n)}, FanChain H col x y M → w' ∉ M → FanChain H col1 x y M := by
          intro M hM
          induction hM with
          | base hxy' heH' huncol' =>
            intro hnm
            have hneq : ({x, y} : Finset (Fin n)) ≠ {x, w'} := by
              intro h
              have hy_in : y ∈ ({x, w'} : Finset (Fin n)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
              rcases hy_in with rfl | rfl
              · exact hxy' rfl
              · exact hnm (List.mem_singleton_self _)
            exact FanChain.base hxy' heH' (by simp [col1, setCol, hneq, huncol'])
          | @snoc M₀ u₀ u' d hM0 hM0last hM0nm hxu' heHu' hcolu' hmissu' ihM =>
            intro hnm
            have hu'_ne_w' : u' ≠ w' := fun h => hnm (by simp [h])
            have hnm0 : w' ∉ M₀ := fun h => hnm (List.mem_append_left _ h)
            have hneq : ({x, u'} : Finset (Fin n)) ≠ {x, w'} := by
              intro h
              have hu'_in : u' ∈ ({x, w'} : Finset (Fin n)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u')
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu'_in
              rcases hu'_in with rfl | rfl
              · exact hxu' rfl
              · exact hu'_ne_w' rfl
            have hcolu'1 : col1 {x, u'} = some d := by simp [col1, setCol, hneq, hcolu']
            have hd_ne_c : d ≠ c := by
              rintro rfl
              exact (mem_missing_iff.1 hx) {x, u'} heHu' (Finset.mem_insert_self _ _) hcolu'
            have hmissu'1 : d ∈ missing H col1 u₀ := by
              rw [mem_missing_iff]
              intro e heHe hu0e hed
              unfold col1 setCol at hed
              split_ifs at hed with h
              · exact hd_ne_c (Option.some.inj hed).symm
              · exact (mem_missing_iff.1 hmissu') e heHe hu0e hed
            exact FanChain.snoc (ihM hnm0) hM0last hM0nm hxu' heHu' hcolu'1 hmissu'1
        exact hpres hprev hnotmem
      have hlt : L₀.length < m := by simp only [List.length_append, List.length_singleton] at hlen; omega
      obtain ⟨col2, hp2, hce2⟩ := ih L₀.length hlt hp1 hprev1 hprev_last hx1 hw01 rfl
      exact ⟨col2, hp2, by rw [hce2, hce1]⟩

/-- If `w_c` appears on a `FanChain` `L`, we can split `L` at `w_c` to get a prefix `L₁` ending at
its predecessor `p` (not containing `w_c`), where `col {x, w_c} ∈ missing col p`. -/
lemma fanChain_pred_of_mem {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {x y : Fin n} {L : List (Fin n)} (hL : FanChain H col x y L)
    {z : Fin n} (hz : z ∈ L) (hzy : z ≠ y) :
    ∃ (L₁ : List (Fin n)) (p : Fin n) (c : Fin k),
      FanChain H col x y L₁ ∧ L₁.getLast? = some p ∧ z ∉ L₁ ∧
      col {x, z} = some c ∧ c ∈ missing H col p := by
  induction hL with
  | base => simp at hz; exact absurd hz hzy
  | @snoc L₀ w₀ w' c' hprev hprev_last hnotmem _ _ hcol hmiss ih =>
    rcases List.mem_append.1 hz with hzL | hzw'
    · exact ih hzL
    · rw [List.mem_singleton.1 hzw']
      exact ⟨L₀, w₀, c', hprev, hprev_last, hnotmem, hcol, hmiss⟩

/-- If `v ∈ L` for a `FanChain` `L`, then some prefix of `L` is a `FanChain` ending at `v`. -/
lemma fanChain_prefix_to {H : Finset (Finset (Fin n))} {col : Finset (Fin n) → Option (Fin k)}
    {x y : Fin n} {L : List (Fin n)} (hL : FanChain H col x y L)
    {v : Fin n} (hv : v ∈ L) :
    ∃ L', FanChain H col x y L' ∧ L'.getLast? = some v := by
  induction hL with
  | base hxy heH huncol =>
    simp only [List.mem_singleton] at hv
    exact ⟨[y], FanChain.base hxy heH huncol, by simp [hv]⟩
  | @snoc L₀ w₀ w' c' hprev hprev_last hnotmem hxw' heH hcol hmiss ih =>
    rcases List.mem_append.1 hv with hvL | hvw'
    · exact ih hvL
    · rw [List.mem_singleton.1 hvw']
      exact ⟨L₀ ++ [w'], FanChain.snoc hprev hprev_last hnotmem hxw' heH hcol hmiss, by simp⟩

lemma fanChain_preserved_swap_x {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)}
    {x y : Fin n} {α c : Fin k} (hαx : α ∈ missing H col x)
    {L : List (Fin n)} (hL : FanChain H col x y L)
    (hno_c : ∀ u ∈ L, col {x, u} ≠ some c) :
    FanChain H (kempeSwap H col α c x) x y L := by
  induction hL with
  | base hxy heH huncol =>
    refine FanChain.base hxy heH ?_
    have hnot : ({x, y} : Finset (Fin n)) ∉ compEdges H col α c x := by
      intro h; rcases (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2 with h1 | h1 <;> simp [huncol] at h1
    rw [kempeSwap_eq_of_not_mem hnot, huncol]
  | @snoc L₀ w₀ w' d hprev hprev_last hnotmem hxw' heH hcol hmiss ih =>
    have hno_c0 : ∀ u ∈ L₀, col {x, u} ≠ some c := fun u hu => hno_c u (List.mem_append_left _ hu)
    have hd_ne_c : d ≠ c := fun h => hno_c w' (by simp) (h ▸ hcol)
    have hd_ne_α : d ≠ α := fun h =>
      (mem_missing_iff.1 hαx) {x, w'} heH (Finset.mem_insert_self _ _) (h ▸ hcol)
    have hnot : ({x, w'} : Finset (Fin n)) ∉ compEdges H col α c x := by
      intro h
      rcases (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2 with h1 | h1
      · exact hd_ne_α (Option.some.inj (hcol.symm.trans h1))
      · exact hd_ne_c (Option.some.inj (hcol.symm.trans h1))
    refine FanChain.snoc (ih hno_c0) hprev_last hnotmem hxw' heH
      (by rw [kempeSwap_eq_of_not_mem hnot, hcol]) ?_
    exact (missing_kempeSwap_other_color hd_ne_α hd_ne_c).2 hmiss

/-- Preservation of a `FanChain` `L` when swapping `α ↔ c` on `compEdges w α c`. -/
lemma fanChain_preserved_swap_outside {H : Finset (Finset (Fin n))}
    {col : Finset (Fin n) → Option (Fin k)}
    {x y w : Fin n} {α c : Fin k} (hαx : α ∈ missing H col x)
    (hx_out : x ∉ compVerts H col α c w)
    {L : List (Fin n)} (hL : FanChain H col x y L)
    (hp_out : ∀ {u u' : Fin n}, u ∈ L → u' ∈ L → col {x, u'} = some c →
      c ∈ missing H col u → (∃ M, FanChain H col x y M ∧ M.getLast? = some u ∧ u' ∉ M) →
      u ∉ compVerts H col α c w) :
    FanChain H (kempeSwap H col α c w) x y L := by
  have hcol_x : ∀ e : Finset (Fin n), x ∈ e → kempeSwap H col α c w e = col e := by
    intro e hxe
    exact kempeSwap_eq_of_not_mem (fun hce => hx_out (mem_compVerts_of_mem_compEdges hce hxe))
  induction hL with
  | base hxy heH huncol =>
    exact FanChain.base hxy heH (by rw [hcol_x _ (Finset.mem_insert_self _ _), huncol])
  | @snoc L₀ w₀ w' d hprev hprev_last hnotmem hxw' heH hcol hmiss ih =>
    have hp_out0 : ∀ {u u' : Fin n}, u ∈ L₀ → u' ∈ L₀ → col {x, u'} = some c →
        c ∈ missing H col u → (∃ M, FanChain H col x y M ∧ M.getLast? = some u ∧ u' ∉ M) →
        u ∉ compVerts H col α c w := fun hu hu' h1 h2 h3 =>
      hp_out (List.mem_append_left _ hu) (List.mem_append_left _ hu') h1 h2 h3
    have hd_ne_α : d ≠ α := fun h =>
      (mem_missing_iff.1 hαx) {x, w'} heH (Finset.mem_insert_self _ _) (h ▸ hcol)
    have hmiss' : d ∈ missing H (kempeSwap H col α c w) w₀ := by
      by_cases hdc : d = c
      · subst hdc
        have hw0_out : w₀ ∉ compVerts H col α d w :=
          hp_out (List.mem_append_left _ (List.mem_of_getLast? hprev_last)) (by simp)
            hcol hmiss ⟨L₀, hprev, hprev_last, hnotmem⟩
        rw [missing_kempeSwap_outside hw0_out]
        exact hmiss
      · exact (missing_kempeSwap_other_color hd_ne_α hdc).2 hmiss
    exact FanChain.snoc (ih hp_out0) hprev_last hnotmem hxw' heH
      (by rw [hcol_x _ (Finset.mem_insert_self _ _), hcol]) hmiss'

/-- **Theorem 2.1 (Master Fan–Branching Inequality — Unified Engine)**:
Let `H` be a linear hypergraph on `Fin n`, `col` a proper partial `k`-coloring, and `{x, y} ∈ H`
an uncolored 2-edge (`x ≠ y`) such that every colored edge incident to `x` has size `2`.
If NO proper partial `k`-coloring `col'` satisfies `coloredEdges H col' = insert {x, y} (coloredEdges H col)`,
then for every `α ∈ missing H col x`, there exists a nonempty `W ⊆ Finset.univ` (`y ∈ W`, `x ∉ W`)
and a color set `C_F` (`C_F.card = W.card - 1`) such that:
$$\sum_{w \in W} (\text{missing } H\, \text{col}\, w).\text{card} \le (W.\text{card} - 1) +
  \sum_{c \in C_F,\, 2 \le m(c)} (\text{colorBranching } H\, \text{col}\, \alpha + \text{colorBranching } H\, \text{col}\, c).$$ -/
theorem master_fan_branching_ineq {H : Finset (Finset (Fin n))} (hlin : IsLinearHypergraph H)
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper H col)
    {x y : Fin n} (hxy : x ≠ y) (he0 : ({x, y} : Finset (Fin n)) ∈ H) (huncol : col {x, y} = none)
    (hx2 : ∀ e ∈ incCol H col x, e.card = 2)
    (hno_ext : ¬ ∃ col' : Finset (Fin n) → Option (Fin k),
      IsProper H col' ∧ coloredEdges H col' = insert {x, y} (coloredEdges H col))
    {α : Fin k} (hαx : α ∈ missing H col x) :
    ∃ W : Finset (Fin n), y ∈ W ∧ (∀ w ∈ W, x ≠ w) ∧
      ∃ C_F : Finset (Fin k), C_F.card + 1 = W.card ∧
        (∀ w ∈ W, missing H col w ⊆ C_F) ∧
        ∑ w ∈ W, (missing H col w).card ≤ (W.card - 1) +
          ∑ c ∈ C_F.filter (fun c => 2 ≤ (W.filter (fun w => c ∈ missing H col w)).card),
            (colorBranching H col α + colorBranching H col c) := by
  let W : Finset (Fin n) := Finset.univ.filter (fun w => ∃ L, FanChain H col x y L ∧ L.getLast? = some w)
  have hyW : y ∈ W := Finset.mem_filter.2 ⟨Finset.mem_univ _, [y], FanChain.base hxy he0 huncol, by simp⟩
  have hxnotW : ∀ w ∈ W, x ≠ w := by
    intro w hw
    obtain ⟨L, hL, hlast⟩ := (Finset.mem_filter.1 hw).2
    exact fanChain_ne_x hL w (List.mem_of_getLast? hlast)
  -- For every w ∈ W, no color in `missing col w` can be in `missing col x` (else pure shift extends!)
  have hdisj_miss : ∀ w ∈ W, ∀ c ∈ missing H col w, c ∉ missing H col x := by
    intro w hw c hcw hcx
    obtain ⟨L, hL, hlast⟩ := (Finset.mem_filter.1 hw).2
    exact hno_ext (extend_of_fanChain_missing hp hL hlast hcx hcw)
  -- Define C_F = colors of `{x, w}` for `w ∈ W.erase y`.
  have hcol_some : ∀ w ∈ W.erase y, ∃ c, col {x, w} = some c := by
    intro w hw
    obtain ⟨hwy, hwW⟩ := Finset.mem_erase.1 hw
    obtain ⟨L, hL, hlast⟩ := (Finset.mem_filter.1 hwW).2
    exact Option.isSome_iff_exists.1 (fanChain_tail_colored hL w (List.mem_of_getLast? hlast) hwy)
  let edgeCol : Fin n → Fin k := fun w =>
    if h : w ∈ W.erase y then Classical.choose (hcol_some w h) else α
  have hedgeCol_spec : ∀ w (h : w ∈ W.erase y), col {x, w} = some (edgeCol w) := by
    intro w h; simp only [edgeCol, dif_pos h]; exact Classical.choose_spec (hcol_some w h)
  let C_F : Finset (Fin k) := (W.erase y).image edgeCol
  have hedgeCol_inj : Set.InjOn edgeCol (W.erase y : Set (Fin n)) := by
    intro w1 hw1 w2 hw2 heq
    have h1 := hedgeCol_spec w1 hw1
    have h2 := hedgeCol_spec w2 hw2
    rw [heq] at h1
    have heq_set : ({x, w1} : Finset (Fin n)) = {x, w2} :=
      color_unique_at_vertex hp h1 h2 (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    have hw1_in : w1 ∈ ({x, w2} : Finset (Fin n)) :=
      heq_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_in
    rcases hw1_in with rfl | h
    · exact absurd rfl (hxnotW w1 (Finset.mem_erase.1 hw1).2)
    · exact h
  have hCF_card : C_F.card + 1 = W.card := by
    rw [Finset.card_image_of_injOn hedgeCol_inj, Finset.card_erase_of_mem hyW]
    have : 1 ≤ W.card := Finset.card_pos.2 ⟨y, hyW⟩
    omega
  -- Every missing color `c ∈ missing col w` (for `w ∈ W`) lies in `C_F`!
  have hmiss_sub : ∀ w ∈ W, missing H col w ⊆ C_F := by
    intro w hw c hcw
    have hnotx := hdisj_miss w hw c hcw
    simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnotx
    obtain ⟨e, heH, hxe, hce⟩ := hnotx
    have he_incCol : e ∈ incCol H col x :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨heH, hxe⟩, by simp [hce]⟩
    have he2 : e.card = 2 := hx2 e he_incCol
    obtain ⟨u, v, huv, heuv⟩ := Finset.card_eq_two.1 he2
    have hxuv : x = u ∨ x = v := by simpa [heuv] using hxe
    have hex_w' : ∃ w', x ≠ w' ∧ e = {x, w'} := by
      rcases hxuv with rfl | rfl
      · exact ⟨v, huv, heuv⟩
      · exact ⟨u, huv.symm, by rw [heuv, Finset.pair_comm]⟩
    obtain ⟨w', hxw', he_eq⟩ := hex_w'
    subst he_eq
    have hw'_ne_y : w' ≠ y := by
      rintro rfl; rw [huncol] at hce; cases hce
    have hw'W : w' ∈ W := by
      obtain ⟨L, hL, hlast⟩ := (Finset.mem_filter.1 hw).2
      by_cases hmem : w' ∈ L
      · obtain ⟨L', hL', hL'last⟩ := fanChain_prefix_to hL hmem
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, L', hL', hL'last⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, L ++ [w'],
          FanChain.snoc hL hlast hmem hxw' heH hce hcw, by simp⟩
    have hw'er : w' ∈ W.erase y := Finset.mem_erase.2 ⟨hw'_ne_y, hw'W⟩
    have hc_eq : edgeCol w' = c := Option.some.inj ((hedgeCol_spec w' hw'er).symm.trans hce)
    exact Finset.mem_image.2 ⟨w', hw'er, hc_eq⟩
  -- Key Lemma: for any `c ∈ C_F` with `m(c) ≥ 2`, ALL vertices of `insert x (W_c)` lie in `compLeaves x α c`!
  have hmc_le : ∀ c ∈ C_F, 2 ≤ (W.filter (fun w => c ∈ missing H col w)).card →
      (W.filter (fun w => c ∈ missing H col w)).card - 1 ≤
        colorBranching H col α + colorBranching H col c := by
    intro c hcCF hge2
    obtain ⟨w_c, hw_c_er, hwc_col_eq⟩ := Finset.mem_image.1 hcCF
    have hwc_col : col {x, w_c} = some c := hwc_col_eq ▸ hedgeCol_spec w_c hw_c_er
    have hwcW : w_c ∈ W := (Finset.mem_erase.1 hw_c_er).2
    have hwcH : ({x, w_c} : Finset (Fin n)) ∈ H := by
      obtain ⟨L, hL, hlast⟩ := (Finset.mem_filter.1 hwcW).2
      exact fanChain_mem_H hL w_c (List.mem_of_getLast? hlast)
    have hα_ne_c : α ≠ c := by
      rintro rfl
      exact (mem_missing_iff.1 hαx) {x, w_c} hwcH (Finset.mem_insert_self _ _) hwc_col
    let W_c := W.filter (fun w => c ∈ missing H col w)
    -- Step A: Every `w ∈ W_c` having a `FanChain` avoiding `w_c` MUST lie in `compVerts x α c`!
    have hStepA : ∀ w ∈ W_c, (∃ L, FanChain H col x y L ∧ L.getLast? = some w ∧ w_c ∉ L) →
        w ∈ compVerts H col α c x := by
      intro w hw ⟨L, hL, hlast, hnowc⟩
      by_contra hw_out
      have hno_c : ∀ u ∈ L, col {x, u} ≠ some c := by
        intro u hu hcu
        have heq := color_unique_at_vertex hp hcu hwc_col
          (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
        have hu_in : u ∈ ({x, w_c} : Finset (Fin n)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
        rcases hu_in with hux | huwc
        · exact fanChain_ne_x hL u hu hux.symm
        · exact hnowc (huwc ▸ hu)
      let col1 := kempeSwap H col α c x
      have hp1 : IsProper H col1 := isProper_kempeSwap hp α c x
      have hL1 : FanChain H col1 x y L := fanChain_preserved_swap_x hαx hL hno_c
      have hx_comp : x ∈ compVerts H col α c x :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hcx1 : c ∈ missing H col1 x := (missing_kempeSwap_swap_inside hα_ne_c hx_comp).1.2 hαx
      have hcw1 : c ∈ missing H col1 w := by
        rw [missing_kempeSwap_outside hw_out]
        exact (Finset.mem_filter.1 hw).2
      obtain ⟨col2, hp2, hce2⟩ := extend_of_fanChain_missing hp1 hL1 hlast hcx1 hcw1
      rw [kempeSwap_coloredEdges_eq] at hce2
      exact hno_ext ⟨col2, hp2, hce2⟩
    -- Step B: EVERY `w ∈ W_c` MUST lie in `compVerts x α c`!
    have hStepB : ∀ w ∈ W_c, w ∈ compVerts H col α c x := by
      intro w hw
      obtain ⟨hwW, hcw⟩ := Finset.mem_filter.1 hw
      obtain ⟨L, hL, hlast⟩ := (Finset.mem_filter.1 hwW).2
      by_cases hmem : w_c ∈ L
      · by_contra hw_out
        -- Swap `α ↔ c` on `compEdges w α c`!
        let col1 := kempeSwap H col α c w
        have hp1 : IsProper H col1 := isProper_kempeSwap hp α c w
        have hx_out : x ∉ compVerts H col α c w := fun h =>
          hw_out (Finset.mem_filter.2 ⟨Finset.mem_univ _, kempeReach_symm (Finset.mem_filter.1 h).2⟩)
        have hL1 : FanChain H col1 x y L := by
          apply fanChain_preserved_swap_outside hαx hx_out hL
          intro u u' huL hu'L hu'c hcu ⟨M, hM, hMlast, hu'notM⟩
          -- `u'` must be `w_c` (unique c-edge at x!), so `u ∈ W_c` has a chain avoiding `w_c`!
          have hu'_eq : u' = w_c := by
            have heq := color_unique_at_vertex hp hu'c hwc_col
              (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
            have hin : u' ∈ ({x, w_c} : Finset (Fin n)) :=
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u')
            simp only [Finset.mem_insert, Finset.mem_singleton] at hin
            rcases hin with hux | huwc
            · exact absurd hux.symm (fanChain_ne_x hL u' hu'L)
            · exact huwc
          subst hu'_eq
          have huW : u ∈ W := Finset.mem_filter.2 ⟨Finset.mem_univ _, M, hM, hMlast⟩
          have hu_in_x : u ∈ compVerts H col α c x :=
            hStepA u (Finset.mem_filter.2 ⟨huW, hcu⟩) ⟨M, hM, hMlast, hu'notM⟩
          intro hu_in_w
          exact hw_out (Finset.mem_filter.2 ⟨Finset.mem_univ _,
            kempeReach_trans (Finset.mem_filter.1 hu_in_x).2
              (kempeReach_symm (Finset.mem_filter.1 hu_in_w).2)⟩)
        have hαx1 : α ∈ missing H col1 x := by
          rw [missing_kempeSwap_outside hx_out]; exact hαx
        have hw_comp : w ∈ compVerts H col α c w :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
        have hαw1 : α ∈ missing H col1 w := (missing_kempeSwap_swap_inside hα_ne_c hw_comp).2.2 hcw
        obtain ⟨col2, hp2, hce2⟩ := extend_of_fanChain_missing hp1 hL1 hlast hαx1 hαw1
        rw [kempeSwap_coloredEdges_eq] at hce2
        exact hno_ext ⟨col2, hp2, hce2⟩
      · exact hStepA w hw ⟨L, hL, hlast, hmem⟩
    -- Step C: Apply `card_compLeaves_le` to `insert x W_c ⊆ compLeaves x α c`!
    have hcomp_ne : (compEdges H col α c x).Nonempty :=
      ⟨{x, w_c}, mem_compEdges_of_mem_compVerts hwcH (Or.inr hwc_col) (Finset.mem_insert_self _ _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)⟩
    have hsub_leaves : insert x W_c ⊆ compLeaves H col α c x := by
      intro v hv
      rcases Finset.mem_insert.1 hv with hvx | hvWc
      · rw [hvx]
        apply mem_compLeaves_of_missing_one hp
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)
        refine Or.inl ⟨hαx, fun hc_miss => ?_⟩
        exact (mem_missing_iff.1 hc_miss) {x, w_c} hwcH (Finset.mem_insert_self _ _) hwc_col
      · apply mem_compLeaves_of_missing_one hp (hStepB v hvWc)
        have hvW : v ∈ W := (Finset.mem_filter.1 hvWc).1
        have hcv : c ∈ missing H col v := (Finset.mem_filter.1 hvWc).2
        exact Or.inr ⟨hcv, fun hαv => hdisj_miss v hvW α hαv hαx⟩
    have hx_not_Wc : x ∉ W_c := fun h => hxnotW x (Finset.mem_filter.1 h).1 rfl
    have hcard_le := card_compLeaves_le hlin hp hα_ne_c x hcomp_ne
    have hcard_ins : W_c.card + 1 ≤ (compLeaves H col α c x).card := by
      rw [← Finset.card_insert_of_notMem hx_not_Wc]
      exact Finset.card_le_card hsub_leaves
    dsimp [W_c] at hcard_ins
    omega
  -- Finally, double-count `∑ w ∈ W, (missing col w).card = ∑ c ∈ C_F, m(c)`!
  refine ⟨W, hyW, hxnotW, C_F, hCF_card, hmiss_sub, ?_⟩
  have hdouble : ∑ w ∈ W, (missing H col w).card =
      ∑ c ∈ C_F, (W.filter (fun w => c ∈ missing H col w)).card := by
    have h1 : ∀ w ∈ W, (missing H col w).card = ∑ c ∈ C_F, if c ∈ missing H col w then 1 else 0 := by
      intro w hw
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext c
      simp only [Finset.mem_filter]
      exact ⟨fun hc => ⟨hmiss_sub w hw hc, hc⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
  rw [hdouble]
  let C_hi := C_F.filter (fun c => 2 ≤ (W.filter (fun w => c ∈ missing H col w)).card)
  let C_lo := C_F.filter (fun c => ¬ 2 ≤ (W.filter (fun w => c ∈ missing H col w)).card)
  have hsplit : ∑ c ∈ C_F, (W.filter (fun w => c ∈ missing H col w)).card =
      (∑ c ∈ C_hi, (W.filter (fun w => c ∈ missing H col w)).card) +
      (∑ c ∈ C_lo, (W.filter (fun w => c ∈ missing H col w)).card) := by
    rw [← Finset.sum_filter_add_sum_filter_not C_F (fun c => 2 ≤ (W.filter (fun w => c ∈ missing H col w)).card)]
  have hhi_le : ∑ c ∈ C_hi, (W.filter (fun w => c ∈ missing H col w)).card ≤
      C_hi.card + ∑ c ∈ C_hi, (colorBranching H col α + colorBranching H col c) := by
    have h1 : C_hi.card = ∑ _c ∈ C_hi, 1 := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c hc => ?_
    obtain ⟨hcCF, hge2⟩ := Finset.mem_filter.1 hc
    have := hmc_le c hcCF hge2
    omega
  have hlo_le : ∑ c ∈ C_lo, (W.filter (fun w => c ∈ missing H col w)).card ≤ C_lo.card := by
    calc ∑ c ∈ C_lo, (W.filter (fun w => c ∈ missing H col w)).card
        ≤ ∑ _c ∈ C_lo, 1 := Finset.sum_le_sum fun c hc => by
          have := (Finset.mem_filter.1 hc).2; omega
      _ = C_lo.card := by simp
  have hcard_split : C_hi.card + C_lo.card = C_F.card :=
    Finset.card_filter_add_card_filter_not _
  change ∑ c ∈ C_F, (W.filter (fun w => c ∈ missing H col w)).card ≤
    (W.card - 1) + ∑ c ∈ C_hi, (colorBranching H col α + colorBranching H col c)
  omega

end VizingFan

/- ### Section 4: Universal Corollaries (Vizing, Vizing Adjacency, $B(H) \le 1$, $|H_{\ge 3}| \le 2$) -/

section Corollaries

variable {n k : ℕ}

/-- **Unified Vizing Extension Lemma** for a 2-edge `{x, y}` in a simple graph `G`
(all edges of size 2) when `x` has at least one missing color and every vertex `w ≠ x`
has at least one missing color. -/
lemma simple_graph_extend_edge {G : Finset (Finset (Fin n))} (hG2 : ∀ e ∈ G, e.card = 2)
    {col : Finset (Fin n) → Option (Fin k)} (hp : IsProper G col)
    {x y : Fin n} (hxy : x ≠ y) (he0 : ({x, y} : Finset (Fin n)) ∈ G) (huncol : col {x, y} = none)
    (hx_miss : (missing G col x).Nonempty)
    (hother_miss : ∀ w : Fin n, w ≠ x → 1 ≤ (missing G col w).card) :
    ∃ col' : Finset (Fin n) → Option (Fin k),
      IsProper G col' ∧ coloredEdges G col' = insert {x, y} (coloredEdges G col) := by
  by_contra hno
  have hlin : IsLinearHypergraph G := by
    refine ⟨fun e he => by have := hG2 e he; omega, fun e he f hf hne => ?_⟩
    by_contra hgt
    have he2 := hG2 e he
    have hf2 := hG2 f hf
    have hsub : e ∩ f ⊆ e := Finset.inter_subset_left
    have heq1 : e ∩ f = e := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hsub2 : e ∩ f ⊆ f := Finset.inter_subset_right
    have heq2 : e ∩ f = f := Finset.eq_of_subset_of_card_le hsub2 (by omega)
    exact hne (heq1.symm.trans heq2)
  have hx2 : ∀ e ∈ incCol G col x, e.card = 2 := fun e he =>
    hG2 e (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).1
  obtain ⟨α, hαx⟩ := hx_miss
  obtain ⟨W, hyW, hxnotW, C_F, _, _, hineq⟩ :=
    master_fan_branching_ineq hlin hp hxy he0 huncol hx2 hno hαx
  have hB0 : ∀ c : Fin k, colorBranching G col c = 0 := fun c => by
    unfold colorBranching
    exact Finset.sum_eq_zero fun e he => by
      have := hG2 e (Finset.mem_filter.1 he).1; omega
  have hsum_zero : ∑ c ∈ C_F.filter (fun c => 2 ≤ (W.filter (fun w => c ∈ missing G col w)).card),
      (colorBranching G col α + colorBranching G col c) = 0 := by
    exact Finset.sum_eq_zero fun c _ => by simp [hB0]
  have hsum_ge : W.card ≤ ∑ w ∈ W, (missing G col w).card := by
    calc W.card = ∑ _w ∈ W, 1 := by simp
      _ ≤ ∑ w ∈ W, (missing G col w).card := Finset.sum_le_sum fun w hw => hother_miss w (hxnotW w hw).symm
  have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨y, hyW⟩
  omega

/-- **Vizing's Theorem (on `Fin n`)**: Any simple graph `G` with maximum degree `≤ k - 1`
(i.e. `∀ v, (inc G v).card + 1 ≤ k`) is properly `k`-edge-colorable. -/
theorem vizing_theorem {G : Finset (Finset (Fin n))} (hG2 : ∀ e ∈ G, e.card = 2)
    (hdeg : ∀ v : Fin n, (inc G v).card + 1 ≤ k) :
    ∃ col : Finset (Fin n) → Option (Fin k), IsProper G col ∧ coloredEdges G col = G := by
  -- Induction on the number of uncolored edges `|G \ coloredEdges G col|`!
  suffices ∀ (m : ℕ) (col : Finset (Fin n) → Option (Fin k)),
      IsProper G col → (G \ coloredEdges G col).card = m →
      ∃ col', IsProper G col' ∧ coloredEdges G col' = G by
    exact this G.card (fun _ => none) ⟨by simp, by simp⟩ (by simp [coloredEdges])
  intro m
  induction m with
  | zero =>
    intro col hp hzero
    refine ⟨col, hp, Finset.Subset.antisymm (Finset.filter_subset _ _) ?_⟩
    intro e he
    by_contra hnot
    have hmem : e ∈ G \ coloredEdges G col := Finset.mem_sdiff.2 ⟨he, hnot⟩
    rw [Finset.card_eq_zero] at hzero
    rw [hzero] at hmem
    exact Finset.notMem_empty e hmem
  | succ m ih =>
    intro col hp hcard
    obtain ⟨e0, he0⟩ := Finset.card_pos.1 (show 0 < (G \ coloredEdges G col).card by omega)
    obtain ⟨he0G, he0not⟩ := Finset.mem_sdiff.1 he0
    have huncol : col e0 = none := by
      simp only [coloredEdges, Finset.mem_filter, he0G, true_and] at he0not
      exact Option.not_isSome_iff_eq_none.1 he0not
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (hG2 e0 he0G)
    have hmiss_all : ∀ v : Fin n, 1 ≤ (missing G col v).card := by
      intro v
      have h1 := card_missing_ge_sub_incCol (H := G) (col := col) v
      have h2 : (incCol G col v).card ≤ (inc G v).card := Finset.card_le_card (Finset.filter_subset _ _)
      have h3 := hdeg v
      omega
    obtain ⟨col', hp', hce'⟩ := simple_graph_extend_edge hG2 hp hxy he0G huncol
      (Finset.card_pos.1 (by have := hmiss_all x; omega)) (fun w _ => hmiss_all w)
    have hcard' : (G \ coloredEdges G col').card = m := by
      rw [hce']
      have : G \ insert {x, y} (coloredEdges G col) = (G \ coloredEdges G col).erase {x, y} := by
        ext a; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
      rw [this, Finset.card_erase_of_mem he0, hcard]; simp
    exact ih col' hp' hcard'



end Corollaries

end VizingCore

/- ============================================================================
   SECTION 6: MAIN OPT-MCVC EFL THEOREMS & UNIVERSAL ALL-`n` COROLLARIES
   ============================================================================ -/

/-- The subfamily of large blocks (`|e| ≥ 3`) of a hypergraph `H` on `Fin n`. -/
private def largeBlocks {n : ℕ} (H : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  H.filter (fun e => 3 ≤ e.card)

/-- The vertex support `S_c = V(M_c) = ⋃_{B ∈ H_large, colL B = c} B` of color `c`. -/
private def colorSupport {n m : ℕ} (H_large : Finset (Finset (Fin n)))
    (colL : H_large → Fin m) (c : Fin m) : Finset (Fin n) :=
  (H_large.attach.filter (fun B => colL B = c)).biUnion (fun B => B.1)

/-- **THEOREM 1 (General `m`-Coloring Opt-MCVC Extension Theorem, All `n`):**
For ANY linear hypergraph `H` on `Fin n` (with arbitrary 2-edges and large blocks `largeBlocks H`),
if `colL : largeBlocks H → Fin m` (`m ≥ 1`) is a proper `m`-coloring of `largeBlocks H` with
supports `S c = colorSupport (largeBlocks H) colL c` satisfying:
1. `2 * m + (S c).card + 1 ≤ n` for all `c : Fin m`, and
2. `m ≤ ∑ v ∈ univ \ S c, largeExcess (largeBlocks H) v` for all `c : Fin m`,
then `colL` extends to a proper `n`-edge-coloring of `H`! -/
theorem hypergraph_efl_of_opt_mcvc {n m : ℕ} (hm : 1 ≤ m)
    (H : Finset (Finset (Fin n)))
    (hsize : ∀ e ∈ H, 2 ≤ e.card)
    (hlin : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1)
    (colL : largeBlocks H → Fin m)
    (hcolL : ∀ B₁ B₂ : largeBlocks H, B₁ ≠ B₂ → (B₁.1 ∩ B₂.1).Nonempty → colL B₁ ≠ colL B₂)
    (hcap : ∀ c : Fin m, 2 * m + (colorSupport (largeBlocks H) colL c).card + 1 ≤ n)
    (hex_out : ∀ c : Fin m,
      m ≤ ∑ v ∈ Finset.univ \ colorSupport (largeBlocks H) colL c,
        largeExcess (largeBlocks H) v) :
    ∃ col : H → Fin n,
      (∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B) ∧
      (∀ (e : H) (he3 : 3 ≤ e.1.card), (col e).1 = (colL ⟨e.1, Finset.mem_filter.mpr ⟨e.2, he3⟩⟩).1) := by
  let H_large := largeBlocks H
  let S : Fin m → Finset (Fin n) := colorSupport H_large colL
  have hm_lt : m + 1 ≤ n := by have := hcap ⟨0, by omega⟩; omega
  have hL_size : ∀ B ∈ H_large, 3 ≤ B.card := fun B hB => (Finset.mem_filter.mp hB).2
  have hL_lin : ∀ B₁ ∈ H_large, ∀ B₂ ∈ H_large, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1 :=
    fun B₁ h₁ B₂ h₂ => hlin B₁ (Finset.mem_filter.mp h₁).1 B₂ (Finset.mem_filter.mp h₂).1
  obtain ⟨F, hF_deg⟩ := opt_mcvc_exists_matchings hm H_large hL_size hL_lin colL hcolL S
    (fun _ => rfl) hcap hex_out
  let isMatchedEdge (e : Finset (Fin n)) (c : Fin m) : Prop :=
    ∃ u v : Fin n, e = {u, v} ∧ F.N c u = some v
  let G_rem : Finset (Finset (Fin n)) :=
    H.filter (fun e => e.card = 2 ∧ ∀ c : Fin m, ¬ isMatchedEdge e c)
  have hG2 : ∀ e ∈ G_rem, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2.1
  have hGrem_deg : ∀ v : Fin n, (VizingCore.inc G_rem v).card + 1 ≤ n - m := by
    intro v
    let RemW := Finset.univ.filter (fun w : Fin n => (compGraph H_large).Adj v w ∧
      ∀ c : Fin m, F.N c v ≠ some w)
    have hle_rem : (VizingCore.inc G_rem v).card ≤ RemW.card := by
      have hother : ∀ e ∈ VizingCore.inc G_rem v, ∃ w : Fin n, e = {v, w} ∧ w ∈ RemW := by
        intro e he
        have heG : e ∈ G_rem := (Finset.mem_filter.mp he).1
        have hve : v ∈ e := (Finset.mem_filter.mp he).2
        have heH : e ∈ H := (Finset.mem_filter.mp heG).1
        have he2 : e.card = 2 := (Finset.mem_filter.mp heG).2.1
        have hnoM : ∀ c : Fin m, ¬ isMatchedEdge e c := (Finset.mem_filter.mp heG).2.2
        have her : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hve, he2]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp her
        have hwe_er : w ∈ e.erase v := by rw [hw_eq]; exact Finset.mem_singleton_self w
        have hwv : w ≠ v := (Finset.mem_erase.mp hwe_er).1
        have hwe : w ∈ e := (Finset.mem_erase.mp hwe_er).2
        have he_pair : e = {v, w} := by
          ext z; constructor
          · intro hz
            by_cases hzv : z = v
            · subst hzv; simp
            · have : z ∈ e.erase v := Finset.mem_erase.mpr ⟨hzv, hz⟩
              rw [hw_eq] at this; simp [Finset.mem_singleton.mp this]
          · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
        have hadj : (compGraph H_large).Adj v w := by
          refine ⟨hwv.symm, fun B hB ⟨hvB, hwB⟩ => ?_⟩
          have hBH : B ∈ H := (Finset.mem_filter.mp hB).1
          have hB3 : 3 ≤ B.card := (Finset.mem_filter.mp hB).2
          have hne_eB : e ≠ B := fun h => by rw [h] at he2; omega
          have hsub : e ⊆ e ∩ B := by
            rw [he_pair]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨by simp, hvB⟩
            · exact Finset.mem_inter.mpr ⟨by simp, hwB⟩
          have h2 : 2 ≤ (e ∩ B).card := he2 ▸ Finset.card_le_card hsub
          have h1 := hlin e heH B hBH hne_eB
          omega
        have hnoF : ∀ c : Fin m, F.N c v ≠ some w := fun c hc => hnoM c ⟨v, w, he_pair, hc⟩
        exact ⟨w, he_pair, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hnoF⟩⟩
      let pickW : Finset (Fin n) → Fin n := fun e =>
        if h : e ∈ VizingCore.inc G_rem v then Classical.choose (hother e h) else v
      have hinj : Set.InjOn pickW (VizingCore.inc G_rem v : Set (Finset (Fin n))) := by
        intro e₁ h₁ e₂ h₂ heq
        have h₁' : e₁ ∈ VizingCore.inc G_rem v := h₁
        have h₂' : e₂ ∈ VizingCore.inc G_rem v := h₂
        dsimp only [pickW] at heq
        rw [dif_pos h₁', dif_pos h₂'] at heq
        have s1 := (Classical.choose_spec (hother e₁ h₁')).1
        have s2 := (Classical.choose_spec (hother e₂ h₂')).1
        rw [s1, s2, heq]
      have hmaps : Set.MapsTo pickW (VizingCore.inc G_rem v : Set (Finset (Fin n))) (RemW : Set (Fin n)) := by
        intro e he
        have he' : e ∈ VizingCore.inc G_rem v := he
        dsimp only [pickW]; rw [dif_pos he']
        exact (Classical.choose_spec (hother e he')).2
      exact Finset.card_le_card_of_injOn pickW hmaps hinj
    have hdeg := hF_deg v
    change RemW.card ≤ n - m - 1 at hdeg
    omega
  obtain ⟨colR, hcolR_prop, hcolR_full⟩ := VizingCore.vizing_theorem (k := n - m) hG2 hGrem_deg
  let col : H → Fin n := fun e =>
    if h3 : 3 ≤ e.1.card then
      ⟨(colL ⟨e.1, Finset.mem_filter.mpr ⟨e.2, h3⟩⟩).1, by omega⟩
    else if hM : ∃ c : Fin m, isMatchedEdge e.1 c then
      ⟨(Classical.choose hM).1, by omega⟩
    else
      have heG : e.1 ∈ G_rem := by
        refine Finset.mem_filter.mpr ⟨e.2, ?_, ?_⟩
        · have := hsize e.1 e.2; omega
        · intro c hc; exact hM ⟨c, hc⟩
      have heCol : e.1 ∈ VizingCore.coloredEdges G_rem colR := by rw [hcolR_full]; exact heG
      ⟨m + ((colR e.1).get (Finset.mem_filter.mp heCol).2).1, by
        have hlt := ((colR e.1).get (Finset.mem_filter.mp heCol).2).2; omega⟩
  refine ⟨col, ?_, ?_⟩
  · intro A B hne ⟨v, hvAB⟩ heq
    have hvA : v ∈ A.1 := (Finset.mem_inter.mp hvAB).1
    have hvB : v ∈ B.1 := (Finset.mem_inter.mp hvAB).2
    have hne_val : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    have hmatched_prop : ∀ (e : Finset (Fin n)) (c : Fin m),
        isMatchedEdge e c → v ∈ e → ∃ w : Fin n, e = {v, w} ∧ F.N c v = some w ∧ v ∉ S c := by
      rintro e c ⟨u, w, rfl, hN⟩ hve
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with rfl | rfl
      · refine ⟨w, rfl, hN, fun hvS => ?_⟩
        rw [F.avoids c v hvS] at hN; cases hN
      · have hback := (F.isMatch c u v hN).2
        refine ⟨u, Finset.pair_comm u v, hback, fun hvS => ?_⟩
        rw [F.avoids c v hvS] at hback; cases hback
    have hlarge_in_S : ∀ (e : H) (he3 : 3 ≤ e.1.card), v ∈ e.1 →
        v ∈ S (colL ⟨e.1, Finset.mem_filter.mpr ⟨e.2, he3⟩⟩) := by
      intro e he3 hve
      exact Finset.mem_biUnion.mpr ⟨⟨e.1, Finset.mem_filter.mpr ⟨e.2, he3⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, hve⟩
    have hval := congrArg Fin.val heq
    dsimp only [col] at hval
    by_cases hA3 : 3 ≤ A.1.card
    · rw [dif_pos hA3] at hval
      by_cases hB3 : 3 ≤ B.1.card
      · rw [dif_pos hB3] at hval
        have hc : colL ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ =
            colL ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩ := Fin.ext hval
        have hne_L : (⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ : H_large) ≠
            ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩ :=
          fun h => hne_val (congrArg (fun z : H_large => z.1) h)
        exact hcolL _ _ hne_L ⟨v, hvAB⟩ hc
      · rw [dif_neg hB3] at hval
        by_cases hBM : ∃ c : Fin m, isMatchedEdge B.1 c
        · rw [dif_pos hBM] at hval
          have hc : colL ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ = Classical.choose hBM := Fin.ext hval
          obtain ⟨_, _, _, hvNotS⟩ := hmatched_prop B.1 (Classical.choose hBM) (Classical.choose_spec hBM) hvB
          exact hvNotS (hc ▸ hlarge_in_S A hA3 hvA)
        · rw [dif_neg hBM] at hval
          have hlt := (colL ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩).2
          dsimp at hval; omega
    · rw [dif_neg hA3] at hval
      by_cases hAM : ∃ c : Fin m, isMatchedEdge A.1 c
      · rw [dif_pos hAM] at hval
        by_cases hB3 : 3 ≤ B.1.card
        · rw [dif_pos hB3] at hval
          have hc : Classical.choose hAM = colL ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩ := Fin.ext hval
          obtain ⟨_, _, _, hvNotS⟩ := hmatched_prop A.1 (Classical.choose hAM) (Classical.choose_spec hAM) hvA
          exact hvNotS (hc.symm ▸ hlarge_in_S B hB3 hvB)
        · rw [dif_neg hB3] at hval
          by_cases hBM : ∃ c : Fin m, isMatchedEdge B.1 c
          · rw [dif_pos hBM] at hval
            have hc : Classical.choose hAM = Classical.choose hBM := Fin.ext hval
            obtain ⟨wA, hAe, hNA, _⟩ := hmatched_prop A.1 (Classical.choose hAM) (Classical.choose_spec hAM) hvA
            obtain ⟨wB, hBe, hNB, _⟩ := hmatched_prop B.1 (Classical.choose hBM) (Classical.choose_spec hBM) hvB
            rw [← hc] at hNB
            have hw : wA = wB := Option.some.inj (hNA.symm.trans hNB)
            exact hne_val (by rw [hAe, hBe, hw])
          · rw [dif_neg hBM] at hval
            have hlt := (Classical.choose hAM).2
            dsimp at hval; omega
      · rw [dif_neg hAM] at hval
        by_cases hB3 : 3 ≤ B.1.card
        · rw [dif_pos hB3] at hval
          have hlt := (colL ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩).2
          dsimp at hval; omega
        · rw [dif_neg hB3] at hval
          by_cases hBM : ∃ c : Fin m, isMatchedEdge B.1 c
          · rw [dif_pos hBM] at hval
            have hlt := (Classical.choose hBM).2
            dsimp at hval; omega
          · rw [dif_neg hBM] at hval
            have hAG : A.1 ∈ G_rem := Finset.mem_filter.mpr ⟨A.2, by have := hsize A.1 A.2; omega,
              fun c hc => hAM ⟨c, hc⟩⟩
            have hBG : B.1 ∈ G_rem := Finset.mem_filter.mpr ⟨B.2, by have := hsize B.1 B.2; omega,
              fun c hc => hBM ⟨c, hc⟩⟩
            have hAG_col : A.1 ∈ VizingCore.coloredEdges G_rem colR := by rw [hcolR_full]; exact hAG
            have hBG_col : B.1 ∈ VizingCore.coloredEdges G_rem colR := by rw [hcolR_full]; exact hBG
            have hAsome : (colR A.1).isSome := (Finset.mem_filter.mp hAG_col).2
            have hBsome : (colR B.1).isSome := (Finset.mem_filter.mp hBG_col).2
            dsimp at hval
            have hceq : (colR A.1).get hAsome = (colR B.1).get hBsome := Fin.ext (by omega)
            have hdisj := hcolR_prop.2 A.1 B.1 ((colR A.1).get hAsome)
              (Option.some_get hAsome).symm (hceq ▸ (Option.some_get hBsome).symm) hne_val
            exact Finset.disjoint_left.mp hdisj hvA hvB
  · intro e he3
    dsimp only [col]; rw [dif_pos he3]

/-- **THEOREM 2 (Sharp Half-Order Conjecture 9.1 — All `n`, ZERO `Δ₃` Restriction!):**
For ANY linear hypergraph `H` on `Fin n` with `m = |largeBlocks H| ≥ 2` large blocks satisfying
`2 * m + B.card + 1 ≤ n` for every large block `B ∈ largeBlocks H`, assigning distinct colors to
the `m` large blocks extends to a proper `n`-edge-coloring of `H`! -/
theorem hypergraph_efl_of_card_large_half {n : ℕ}
    (H : Finset (Finset (Fin n)))
    (hsize : ∀ e ∈ H, 2 ≤ e.card)
    (hlin : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1)
    (hm2 : 2 ≤ (largeBlocks H).card)
    (hbound : ∀ B ∈ largeBlocks H, 2 * (largeBlocks H).card + B.card + 1 ≤ n) :
    ∃ col : H → Fin n, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B := by
  set H_large := largeBlocks H
  set m := H_large.card
  let eqv : H_large ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe H_large)
  have hcolL : ∀ B₁ B₂ : H_large, B₁ ≠ B₂ → (B₁.1 ∩ B₂.1).Nonempty → eqv B₁ ≠ eqv B₂ :=
    fun _ _ hne _ h => hne (eqv.injective h)
  have hS_eq : ∀ c : Fin m, colorSupport H_large eqv c = (eqv.symm c).1 := by
    intro c
    unfold colorSupport
    have hfilt : H_large.attach.filter (fun B => eqv B = c) = {eqv.symm c} := by
      ext B; simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_singleton]
      exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
    rw [hfilt, Finset.singleton_biUnion]
  have hcap : ∀ c : Fin m, 2 * m + (colorSupport H_large eqv c).card + 1 ≤ n := by
    intro c; rw [hS_eq c]
    exact hbound (eqv.symm c).1 (eqv.symm c).2
  have hex_out : ∀ c : Fin m,
      m ≤ ∑ v ∈ Finset.univ \ colorSupport H_large eqv c, largeExcess H_large v := by
    intro c; rw [hS_eq c]
    set B0 := (eqv.symm c).1
    have hB0_mem : B0 ∈ H_large := (eqv.symm c).2
    have hsum_ge : 2 * (m - 1) ≤ ∑ v ∈ Finset.univ \ B0, largeExcess H_large v := by
      have hswap : ∑ v ∈ Finset.univ \ B0, largeExcess H_large v =
          ∑ B ∈ H_large, (B \ B0).card * (B.card - 2) := by
        unfold largeExcess
        calc ∑ v ∈ Finset.univ \ B0, ∑ B ∈ H_large.filter (fun B => v ∈ B), (B.card - 2)
            = ∑ v ∈ Finset.univ \ B0, ∑ B ∈ H_large, (if v ∈ B then B.card - 2 else 0) :=
                Finset.sum_congr rfl fun v _ => by rw [Finset.sum_filter]
          _ = ∑ B ∈ H_large, ∑ v ∈ Finset.univ \ B0, (if v ∈ B then B.card - 2 else 0) := Finset.sum_comm
          _ = ∑ B ∈ H_large, (B \ B0).card * (B.card - 2) := by
              refine Finset.sum_congr rfl fun B _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
              congr 2; ext v; simp [Finset.mem_sdiff, and_comm]
      rw [hswap]
      have hterm : ∀ B ∈ H_large.erase B0, 2 ≤ (B \ B0).card * (B.card - 2) := by
        intro B hB
        have hne : B ≠ B0 := (Finset.mem_erase.mp hB).1
        have hBL : B ∈ H_large := (Finset.mem_erase.mp hB).2
        have hB3 : 3 ≤ B.card := (Finset.mem_filter.mp hBL).2
        have hinter : (B ∩ B0).card ≤ 1 :=
          hlin B (Finset.mem_filter.mp hBL).1 B0 (Finset.mem_filter.mp hB0_mem).1 hne
        have hsdiff := Finset.card_sdiff_add_card_inter B B0
        have hdiff2 : 2 ≤ (B \ B0).card := by omega
        have hex1 : 1 ≤ B.card - 2 := by omega
        nlinarith
      calc 2 * (m - 1) = (H_large.erase B0).card * 2 := by
              rw [Finset.card_erase_of_mem hB0_mem, mul_comm]
        _ = ∑ _B ∈ H_large.erase B0, 2 := by simp
        _ ≤ ∑ B ∈ H_large.erase B0, (B \ B0).card * (B.card - 2) := Finset.sum_le_sum hterm
        _ ≤ ∑ B ∈ H_large, (B \ B0).card * (B.card - 2) :=
            Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    omega
  obtain ⟨col, hprop, _⟩ := hypergraph_efl_of_opt_mcvc (by omega) H hsize hlin eqv hcolL hcap hex_out
  exact ⟨col, hprop⟩


end

end OptMCVCPort

namespace E19FournierPort

open Finset Classical

private lemma exists_walk_of_rtg {γ : Type*} {r : γ → γ → Prop} {u v : γ}
    (h : Relation.ReflTransGen r u v) :
    ∃ (k : ℕ) (p : ℕ → γ), p 0 = u ∧ p k = v ∧ ∀ i < k, r (p i) (p (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => v, rfl, rfl, fun _ hi => by omega⟩
  | @head a' c' hab _ ih =>
    obtain ⟨k, p, hp0, hpk, hp⟩ := ih
    refine ⟨k + 1, fun i => if i = 0 then a' else p (i - 1), by simp, by simp [hpk], ?_⟩
    intro i hi
    rcases i with _ | i
    · simpa [hp0] using hab
    · simpa using hp i (by omega)

private lemma swapOpt_inj {C : ℕ} (α β : Fin C) :
    Function.Injective (fun o : Option (Fin C) =>
      match o with
      | none => none
      | some γ => some (if γ = α then β else if γ = β then α else γ)) := by
  rintro (a | a) (b | b) h
  · rfl
  · cases h
  · cases h
  · congr 1
    have h1 := Option.some.inj h
    by_cases ha1 : a = α <;> by_cases ha2 : a = β <;>
      by_cases hb1 : b = α <;> by_cases hb2 : b = β <;> simp_all

/-- Shifting a Vizing fan `f : Fin (k + 1) → Fin n` centered at `u` when `β` is free at both `u`
and `f (Fin.last k)` extends a proper coloring of `E'` to `insert {u, v₀} E'`. -/
private lemma vizing_shift_fan {n C : ℕ} (E' : Finset (Finset (Fin n)))
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E')
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (h2 : ∀ e ∈ E', e.card = 2)
    (u v₀ : Fin n) (huv₀ : u ≠ v₀) (hnot : ({u, v₀} : Finset (Fin n)) ∉ E')
    (k : ℕ) (f : Fin (k + 1) → Fin n)
    (hf0 : f 0 = v₀)
    (hfinj : Function.Injective f)
    (hfne : ∀ i : Fin (k + 1), f i ≠ u)
    (hfan : ∀ i : Fin k, ∃ γ : Fin C, col u (f i.succ) = some γ ∧ ∀ z, col (f i.castSucc) z ≠ some γ)
    (β : Fin C)
    (hβu : ∀ z, col u z ≠ some β)
    (hβk : ∀ z, col (f (Fin.last k)) z ≠ some β) :
    ∃ col' : Fin n → Fin n → Option (Fin C),
      (∀ x y, col' x y = col' y x) ∧
      (∀ x y, (col' x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ insert ({u, v₀} : Finset (Fin n)) E') ∧
      (∀ x y₁ y₂ γ, col' x y₁ = some γ → col' x y₂ = some γ → y₁ = y₂) := by
  have hcol_self : ∀ x, col x x = none := by
    intro x
    by_contra hne
    have hs : (col x x).isSome := Option.isSome_iff_ne_none.mpr hne
    have hmem : ({x, x} : Finset (Fin n)) ∈ E' := (hsupp x x).mp hs
    have hc := h2 _ hmem
    simp at hc
  let col' : Fin n → Fin n → Option (Fin C) := fun x y =>
    if h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i then
      let i := h1.2.choose
      if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β
    else if h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i then
      let i := h2.2.choose
      if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β
    else col x y
  have hcol'_uf : ∀ i : Fin (k + 1),
      col' u (f i) = if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β := by
    intro i
    dsimp only [col']
    have h1 : u = u ∧ ∃ j : Fin (k + 1), f i = f j := ⟨rfl, i, rfl⟩
    rw [dif_pos h1]
    have hch : h1.2.choose = i := hfinj h1.2.choose_spec.symm
    simp only [hch]
  have hcol'_fu : ∀ i : Fin (k + 1),
      col' (f i) u = if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β := by
    intro i
    dsimp only [col']
    have h1 : ¬ (f i = u ∧ ∃ j : Fin (k + 1), u = f j) := fun h => hfne i h.1
    have h2 : u = u ∧ ∃ j : Fin (k + 1), f i = f j := ⟨rfl, i, rfl⟩
    rw [dif_neg h1, dif_pos h2]
    have hch : h2.2.choose = i := hfinj h2.2.choose_spec.symm
    simp only [hch]
  have hcol'_other : ∀ x y, ¬ (x = u ∧ ∃ i : Fin (k + 1), y = f i) →
      ¬ (y = u ∧ ∃ i : Fin (k + 1), x = f i) → col' x y = col x y := by
    intro x y h1 h2
    dsimp only [col']
    rw [dif_neg h1, dif_neg h2]
  have hsymm' : ∀ x y, col' x y = col' y x := by
    intro x y
    by_cases h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i
    · rcases h1 with ⟨rfl, i, rfl⟩
      rw [hcol'_uf i, hcol'_fu i]
    · by_cases h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i
      · rcases h2 with ⟨rfl, i, rfl⟩
        rw [hcol'_fu i, hcol'_uf i]
      · rw [hcol'_other x y h1 h2, hcol'_other y x h2 h1, hsymm]
  have hfan_some : ∀ i : Fin k, (col u (f i.succ)).isSome := by
    intro i; obtain ⟨γ, hγ, _⟩ := hfan i; rw [hγ]; rfl
  have hfan_mem : ∀ i : Fin (k + 1), 0 < i.val → ({u, f i} : Finset (Fin n)) ∈ E' := by
    intro i hi
    let j : Fin k := ⟨i.val - 1, by omega⟩
    have hj : j.succ = i := Fin.ext (by dsimp [j]; omega)
    rw [← hsupp u (f i), ← hj]
    exact hfan_some j
  have hsupp' : ∀ x y, (col' x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ insert ({u, v₀} : Finset (Fin n)) E' := by
    intro x y
    by_cases h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i
    · rcases h1 with ⟨rfl, i, rfl⟩
      rw [hcol'_uf i]
      constructor
      · intro _
        rw [Finset.mem_insert]
        by_cases hi0 : i.val = 0
        · left; have : i = 0 := Fin.ext hi0; rw [this, hf0]
        · right; exact hfan_mem i (by omega)
      · intro _
        split_ifs with hik
        · exact hfan_some ⟨i.val, hik⟩
        · rfl
    · by_cases h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i
      · rcases h2 with ⟨rfl, i, rfl⟩
        rw [hcol'_fu i]
        constructor
        · intro _
          rw [Finset.mem_insert]
          by_cases hi0 : i.val = 0
          · left; rw [Finset.pair_comm]; have : i = 0 := Fin.ext hi0; rw [this, hf0]
          · right; rw [Finset.pair_comm]; exact hfan_mem i (by omega)
        · intro _
          split_ifs with hik
          · exact hfan_some ⟨i.val, hik⟩
          · rfl
      · rw [hcol'_other x y h1 h2, hsupp x y, Finset.mem_insert]
        constructor
        · intro h; exact Or.inr h
        · rintro (heq | hmem)
          · exfalso
            have hx : x ∈ ({u, v₀} : Finset (Fin n)) := heq ▸ by simp
            have hy : y ∈ ({u, v₀} : Finset (Fin n)) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with hx | hx <;> rcases hy with hy | hy
            · subst hx; subst hy
              have hc := congrArg Finset.card heq
              rw [Finset.card_pair huv₀] at hc; simp at hc
            · exact h1 ⟨hx, 0, hy.trans hf0.symm⟩
            · exact h2 ⟨hy, 0, hx.trans hf0.symm⟩
            · subst hx; subst hy
              have hc := congrArg Finset.card heq
              rw [Finset.card_pair huv₀] at hc; simp at hc
          · exact hmem
  have hprop' : ∀ x y₁ y₂ γ, col' x y₁ = some γ → col' x y₂ = some γ → y₁ = y₂ := by
    intro x y₁ y₂ γ hγ1 hγ2
    by_cases hxu : x = u
    · subst hxu
      by_cases hy1 : ∃ i : Fin (k + 1), y₁ = f i <;> by_cases hy2 : ∃ j : Fin (k + 1), y₂ = f j
      · rcases hy1 with ⟨i, rfl⟩; rcases hy2 with ⟨j, rfl⟩
        rw [hcol'_uf i] at hγ1; rw [hcol'_uf j] at hγ2
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · rw [dif_pos hi] at hγ1; rw [dif_pos hj] at hγ2
          have hfeq := hprop x _ _ γ hγ1 hγ2
          have hidx := congrArg Fin.val (hfinj hfeq)
          exact congrArg f (Fin.ext (by dsimp only at hidx; omega))
        · rw [dif_pos hi] at hγ1; rw [dif_neg hj] at hγ2
          have hβeq : γ = β := (Option.some.inj hγ2).symm
          exact (hβu _ (hβeq ▸ hγ1)).elim
        · rw [dif_neg hi] at hγ1; rw [dif_pos hj] at hγ2
          have hβeq : γ = β := (Option.some.inj hγ1).symm
          exact (hβu _ (hβeq ▸ hγ2)).elim
        · exact congrArg f (Fin.ext (by omega))
      · rcases hy1 with ⟨i, rfl⟩
        rw [hcol'_uf i] at hγ1
        have hny2 : ¬ (y₂ = x ∧ ∃ j : Fin (k + 1), x = f j) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₂ (fun h => hy2 h.2) hny2] at hγ2
        split_ifs at hγ1 with hi
        · have hfeq := hprop x _ _ γ hγ1 hγ2
          exact (hy2 ⟨⟨i.val + 1, by omega⟩, hfeq.symm⟩).elim
        · have hβeq : γ = β := (Option.some.inj hγ1).symm
          exact (hβu y₂ (hβeq ▸ hγ2)).elim
      · rcases hy2 with ⟨j, rfl⟩
        rw [hcol'_uf j] at hγ2
        have hny1 : ¬ (y₁ = x ∧ ∃ i : Fin (k + 1), x = f i) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₁ (fun h => hy1 h.2) hny1] at hγ1
        split_ifs at hγ2 with hj
        · have hfeq := hprop x _ _ γ hγ1 hγ2
          exact (hy1 ⟨⟨j.val + 1, by omega⟩, hfeq⟩).elim
        · have hβeq : γ = β := (Option.some.inj hγ2).symm
          exact (hβu y₁ (hβeq ▸ hγ1)).elim
      · have hny1 : ¬ (y₁ = x ∧ ∃ i : Fin (k + 1), x = f i) := fun h => hfne h.2.choose h.2.choose_spec.symm
        have hny2 : ¬ (y₂ = x ∧ ∃ j : Fin (k + 1), x = f j) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₁ (fun h => hy1 h.2) hny1] at hγ1
        rw [hcol'_other x y₂ (fun h => hy2 h.2) hny2] at hγ2
        exact hprop x y₁ y₂ γ hγ1 hγ2
    · by_cases hxf : ∃ i : Fin (k + 1), x = f i
      · rcases hxf with ⟨i, rfl⟩
        by_cases hy1 : y₁ = u <;> by_cases hy2 : y₂ = u
        · exact hy1.trans hy2.symm
        · subst hy1
          rw [hcol'_fu i] at hγ1
          rw [hcol'_other (f i) y₂ (fun h => hxu h.1) (fun h => hy2 h.1)] at hγ2
          split_ifs at hγ1 with hi
          · obtain ⟨γ₀, hγ₀, hfree⟩ := hfan ⟨i.val, hi⟩
            have hsucc : (⟨i.val, hi⟩ : Fin k).succ = ⟨i.val + 1, by omega⟩ := rfl
            rw [hsucc] at hγ₀
            have hγeq : γ = γ₀ := Option.some.inj (hγ1.symm.trans hγ₀)
            exact (hfree y₂ (hγeq ▸ hγ2)).elim
          · have hik : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            have hβeq : γ = β := (Option.some.inj hγ1).symm
            exact (hβk y₂ (hik ▸ hβeq ▸ hγ2)).elim
        · subst hy2
          rw [hcol'_fu i] at hγ2
          rw [hcol'_other (f i) y₁ (fun h => hxu h.1) (fun h => hy1 h.1)] at hγ1
          split_ifs at hγ2 with hi
          · obtain ⟨γ₀, hγ₀, hfree⟩ := hfan ⟨i.val, hi⟩
            have hsucc : (⟨i.val, hi⟩ : Fin k).succ = ⟨i.val + 1, by omega⟩ := rfl
            rw [hsucc] at hγ₀
            have hγeq : γ = γ₀ := Option.some.inj (hγ2.symm.trans hγ₀)
            exact (hfree y₁ (hγeq ▸ hγ1)).elim
          · have hik : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            have hβeq : γ = β := (Option.some.inj hγ2).symm
            exact (hβk y₁ (hik ▸ hβeq ▸ hγ1)).elim
        · rw [hcol'_other (f i) y₁ (fun h => hxu h.1) (fun h => hy1 h.1)] at hγ1
          rw [hcol'_other (f i) y₂ (fun h => hxu h.1) (fun h => hy2 h.1)] at hγ2
          exact hprop (f i) y₁ y₂ γ hγ1 hγ2
      · rw [hcol'_other x y₁ (fun h => hxu h.1) (fun h => hxf h.2)] at hγ1
        rw [hcol'_other x y₂ (fun h => hxu h.1) (fun h => hxf h.2)] at hγ2
        exact hprop x y₁ y₂ γ hγ1 hγ2
  exact ⟨col', hsymm', hsupp', hprop'⟩

/-- In the `(α, β)`-Kempe component of `u` (where `α` is free at `u`), there is at most one
vertex `z ≠ u` where `β` is free. -/
private lemma kempe_unique_free_endpoint {n C : ℕ}
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (u : Fin n) (α β : Fin C) (_hαβ : α ≠ β)
    (hαu : ∀ w, col u w ≠ some α)
    (z₁ z₂ : Fin n) (hz₁ne : z₁ ≠ u) (hz₂ne : z₂ ≠ u)
    (hz₁r : Relation.ReflTransGen (fun x y => col x y = some α ∨ col x y = some β) u z₁)
    (hz₂r : Relation.ReflTransGen (fun x y => col x y = some α ∨ col x y = some β) u z₂)
    (hβ1 : ∀ w, col z₁ w ≠ some β)
    (hβ2 : ∀ w, col z₂ w ≠ some β) :
    z₁ = z₂ := by
  let Hstep : Fin n → Fin n → Prop := fun x y => col x y = some α ∨ col x y = some β
  have hmin_walk : ∀ z, z ≠ u → Relation.ReflTransGen Hstep u z → (∀ w, col z w ≠ some β) →
      ∃ L : ℕ, ∃ p : ℕ → Fin n, p 0 = u ∧ p L = z ∧ L % 2 = 0 ∧ 0 < L ∧
        ∀ i < L, (i % 2 = 0 → col (p i) (p (i + 1)) = some β) ∧
                 (i % 2 = 1 → col (p i) (p (i + 1)) = some α) := by
    intro z hzne hzr hβz
    have hex := exists_walk_of_rtg hzr
    set L := Nat.find hex
    obtain ⟨p, hp0, hpL, hp⟩ := Nat.find_spec hex
    have hnoback : ∀ i, i + 2 ≤ L → p (i + 2) ≠ p i := by
      intro i hi heq
      apply Nat.find_min hex (show L - 2 < L by omega)
      refine ⟨fun j => if j ≤ i then p j else p (j + 2), by simp [hp0], ?_, ?_⟩
      · dsimp only
        split_ifs with hji
        · have h1 : L - 2 = i := by omega
          have h2 : i + 2 = L := by omega
          rw [h1, ← heq, h2, hpL]
        · have : L - 2 + 2 = L := by omega
          rw [this, hpL]
      · intro j hj
        by_cases h1 : j < i
        · simp [show j ≤ i by omega, show j + 1 ≤ i by omega, hp j (by omega)]
        · by_cases h2 : j = i
          · subst h2
            have hle1 : ¬ j + 1 ≤ j := by omega
            simp only [le_refl, ↓reduceIte, hle1]
            rw [← heq]
            exact hp (j + 2) (by omega)
          · have hle0 : ¬ j ≤ i := by omega
            have hle1 : ¬ j + 1 ≤ i := by omega
            simp only [hle0, hle1, ↓reduceIte]
            have : j + 1 + 2 = (j + 2) + 1 := by omega
            rw [this]
            exact hp (j + 2) (by omega)
    have hstep_col : ∀ i < L,
        (i % 2 = 0 → col (p i) (p (i + 1)) = some β) ∧
        (i % 2 = 1 → col (p i) (p (i + 1)) = some α) := by
      intro i
      induction i with
      | zero =>
        intro h0
        refine ⟨fun _ => ?_, fun h => by omega⟩
        rcases hp 0 h0 with hα | hβ
        · rw [hp0] at hα; exact (hαu _ hα).elim
        · exact hβ
      | succ i ih =>
        intro hi
        obtain ⟨heven, hodd⟩ := ih (by omega)
        constructor
        · intro hmod
          have hprev := hodd (by omega)
          rcases hp (i + 1) hi with hα | hβ
          · exfalso
            have hsym : col (p (i + 1)) (p i) = some α := (hsymm _ _).trans hprev
            have heq := hprop (p (i + 1)) (p (i + 2)) (p i) α hα hsym
            exact hnoback i (by omega) heq
          · exact hβ
        · intro hmod
          have hprev := heven (by omega)
          rcases hp (i + 1) hi with hα | hβ
          · exact hα
          · exfalso
            have hsym : col (p (i + 1)) (p i) = some β := (hsymm _ _).trans hprev
            have heq := hprop (p (i + 1)) (p (i + 2)) (p i) β hβ hsym
            exact hnoback i (by omega) heq
    have hLpos : 0 < L := by
      by_contra h0
      have hL0 : Nat.find hex = 0 := by change L = 0; omega
      rw [hL0] at hpL; exact hzne (hpL.symm.trans hp0)
    have hLeven : L % 2 = 0 := by
      by_contra hodd
      have hlast := (hstep_col (L - 1) (by omega)).1 (by omega)
      have hL1 : L - 1 + 1 = L := by omega
      rw [hL1, hpL, hsymm] at hlast
      exact hβz _ hlast
    exact ⟨L, p, hp0, hpL, hLeven, hLpos, hstep_col⟩
  obtain ⟨L₁, p₁, hp₁0, hp₁L, hL₁ev, _, hp₁⟩ := hmin_walk z₁ hz₁ne hz₁r hβ1
  obtain ⟨L₂, p₂, hp₂0, hp₂L, hL₂ev, _, hp₂⟩ := hmin_walk z₂ hz₂ne hz₂r hβ2
  have hagree : ∀ t, t ≤ L₁ → t ≤ L₂ → p₁ t = p₂ t := by
    intro t
    induction t with
    | zero => intro _ _; exact hp₁0.trans hp₂0.symm
    | succ t ih =>
      intro ht1 ht2
      have heq := ih (by omega) (by omega)
      rcases Nat.mod_two_eq_zero_or_one t with hm | hm
      · have h1 := (hp₁ t (by omega)).1 hm
        have h2 := (hp₂ t (by omega)).1 hm
        rw [heq] at h1
        exact hprop (p₂ t) (p₁ (t + 1)) (p₂ (t + 1)) β h1 h2
      · have h1 := (hp₁ t (by omega)).2 hm
        have h2 := (hp₂ t (by omega)).2 hm
        rw [heq] at h1
        exact hprop (p₂ t) (p₁ (t + 1)) (p₂ (t + 1)) α h1 h2
  by_cases hlt1 : L₁ < L₂
  · exfalso
    have h1 := hagree L₁ le_rfl (by omega)
    have hstep := (hp₂ L₁ hlt1).1 hL₁ev
    rw [← h1, hp₁L] at hstep
    exact hβ1 _ hstep
  · by_cases hlt2 : L₂ < L₁
    · exfalso
      have h2 := hagree L₂ (by omega) le_rfl
      have hstep := (hp₁ L₂ hlt2).1 hL₂ev
      rw [h2, hp₂L] at hstep
      exact hβ2 _ hstep
    · have hLeq : L₁ = L₂ := by omega
      have h3 := hagree L₁ le_rfl (by omega)
      rw [hp₁L, hLeq, hp₂L] at h3
      exact h3


private lemma free_color_of_deg_lt {n C : ℕ} (E'' : Finset (Finset (Fin n)))
    (col : Fin n → Fin n → Option (Fin C))
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E'')
    (h2'' : ∀ e ∈ E'', e.card = 2)
    (x : Fin n) (hdeg : (E''.filter (fun e => x ∈ e)).card < C) :
    ∃ γ : Fin C, ∀ z, col x z ≠ some γ := by
  classical
  let used : Finset (Fin C) :=
    (Finset.univ : Finset (Fin n)).biUnion (fun z => match col x z with | none => ∅ | some γ => {γ})
  have hcard_le : used.card ≤ (E''.filter (fun e => x ∈ e)).card := by
    let nbrs : Finset (Fin n) := Finset.univ.filter (fun z => (col x z).isSome)
    have hsub : used ⊆ nbrs.biUnion (fun z => match col x z with | none => ∅ | some γ => {γ}) := by
      intro γ hγ
      rw [Finset.mem_biUnion] at hγ ⊢
      obtain ⟨z, _, hz⟩ := hγ
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hz⟩
      cases hcz : col x z with
      | none => rw [hcz] at hz; exact (Finset.notMem_empty _ hz).elim
      | some _ => rfl
    have h1 : used.card ≤ nbrs.card := by
      refine (Finset.card_le_card hsub).trans ?_
      calc (nbrs.biUnion (fun z => match col x z with | none => ∅ | some γ => {γ})).card
          ≤ ∑ z ∈ nbrs, (match col x z with | none => (∅ : Finset (Fin C)) | some γ => {γ}).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ nbrs, (1 : ℕ) := by
          refine Finset.sum_le_sum fun z _ => ?_
          cases col x z <;> simp
        _ = nbrs.card := by simp
    have h2n : nbrs.card ≤ (E''.filter (fun e => x ∈ e)).card := by
      refine Finset.card_le_card_of_injOn (fun z => ({x, z} : Finset (Fin n))) ?_ ?_
      · intro z hz
        have hs := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨(hsupp x z).mp hs, by simp⟩
      · intro z₁ hz₁ z₂ hz₂ heq
        dsimp only at heq
        have hne1 : x ≠ z₁ := by
          intro h; subst h
          have := h2'' _ ((hsupp x x).mp (Finset.mem_filter.mp hz₁).2); simp at this
        have hz1m : z₁ ∈ ({x, z₂} : Finset (Fin n)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1m
        exact hz1m.resolve_left hne1.symm
    exact h1.trans h2n
  have hlt : used.card < (Finset.univ : Finset (Fin C)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨γ, fun z hz => hγ ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨z, Finset.mem_univ _, by rw [hz]; simp⟩

/-- Single-edge Vizing fan-and-Kempe insertion with `C` colors: requires a free color only at `u`,
`v₀`, and every already-colored neighbor of `u`. -/
lemma vizing_insert_edge {n C : ℕ} (E'' : Finset (Finset (Fin n)))
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E'')
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (h2'' : ∀ e ∈ E'', e.card = 2)
    (u v₀ : Fin n) (huv₀ : u ≠ v₀) (he₀ : ({u, v₀} : Finset (Fin n)) ∉ E'')
    (hdeg_u : (E''.filter (fun e => u ∈ e)).card < C)
    (hdeg_v0 : (E''.filter (fun e => v₀ ∈ e)).card < C)
    (hdeg_nbr : ∀ w, ({u, w} : Finset (Fin n)) ∈ E'' → (E''.filter (fun e => w ∈ e)).card < C) :
    ∃ col' : Fin n → Fin n → Option (Fin C),
      (∀ x y, col' x y = col' y x) ∧
      (∀ x y, (col' x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ insert ({u, v₀} : Finset (Fin n)) E'') ∧
      (∀ x y₁ y₂ γ, col' x y₁ = some γ → col' x y₂ = some γ → y₁ = y₂) := by
  classical
  let FanP : ℕ → Prop := fun k =>
    ∃ f : Fin (k + 1) → Fin n, f 0 = v₀ ∧ Function.Injective f ∧
      (∀ i : Fin (k + 1), f i ≠ u) ∧
      ∀ i : Fin k, ∃ γ : Fin C, col u (f i.succ) = some γ ∧ ∀ z, col (f i.castSucc) z ≠ some γ
  have hFan0 : FanP 0 := ⟨fun _ => v₀, rfl, fun a b _ => Fin.ext (by omega),
    fun _ => huv₀.symm, fun i => Fin.elim0 i⟩
  have hFan_bd : ∀ k, FanP k → k < n := by
    rintro k ⟨f, _, hfinj, _, _⟩
    have hle := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_fin] at hle; omega
  let validKs : Finset ℕ := (Finset.range n).filter FanP
  have hne_ks : validKs.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hFan_bd 0 hFan0), hFan0⟩⟩
  let k := validKs.max' hne_ks
  have hk_mem : k ∈ validKs := Finset.max'_mem validKs hne_ks
  have hk_fan : FanP k := (Finset.mem_filter.mp hk_mem).2
  have hk_max : ∀ k', FanP k' → k' ≤ k := fun k' hk' =>
    Finset.le_max' validKs k' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hFan_bd k' hk'), hk'⟩)
  obtain ⟨f, hf0, hfinj, hfne, hfan⟩ := hk_fan
  have hdeg_last : (E''.filter (fun e => f (Fin.last k) ∈ e)).card < C := by
    by_cases hk0 : k = 0
    · have hfl : f (Fin.last k) = v₀ := by
        have : Fin.last k = 0 := Fin.ext (by simp [Fin.last, hk0])
        rw [this, hf0]
      rw [hfl]; exact hdeg_v0
    · let ilast : Fin k := ⟨k - 1, by omega⟩
      obtain ⟨γ, hγ, _⟩ := hfan ilast
      have hfl : f ilast.succ = f (Fin.last k) := by
        congr 1; exact Fin.ext (by simp [ilast, Fin.succ, Fin.last]; omega)
      rw [hfl] at hγ
      exact hdeg_nbr (f (Fin.last k)) ((hsupp u (f (Fin.last k))).mp (by rw [hγ]; rfl))
  obtain ⟨β, hβk⟩ := free_color_of_deg_lt E'' col hsupp h2'' (f (Fin.last k)) hdeg_last
  by_cases hβu : ∀ z, col u z ≠ some β
  · exact vizing_shift_fan E'' col hsymm hsupp hprop h2'' u v₀ huv₀ he₀ k f hf0 hfinj hfne hfan β hβu hβk
  · push Not at hβu
    obtain ⟨w, hwβ⟩ := hβu
    have hw_in_f : ∃ j : Fin (k + 1), f j = w := by
      by_contra hno
      push Not at hno
      have hwu : w ≠ u := by
        intro h; subst h
        have := h2'' _ ((hsupp w w).mp (by rw [hwβ]; rfl)); simp at this
      let f' : Fin (k + 2) → Fin n := fun i =>
        if hi : i.val < k + 1 then f ⟨i.val, hi⟩ else w
      have hFan_succ : FanP (k + 1) := by
        refine ⟨f', by simp [f', hf0], ?_, ?_, ?_⟩
        · intro a b hab
          dsimp only [f'] at hab
          by_cases ha : a.val < k + 1 <;> by_cases hb : b.val < k + 1
          · rw [dif_pos ha, dif_pos hb] at hab
            have hveq : (⟨a.val, ha⟩ : Fin (k + 1)).val = (⟨b.val, hb⟩ : Fin (k + 1)).val := congrArg Fin.val (hfinj hab)
            exact Fin.ext hveq
          · rw [dif_pos ha, dif_neg hb] at hab; exact (hno ⟨a.val, ha⟩ hab).elim
          · rw [dif_neg ha, dif_pos hb] at hab; exact (hno ⟨b.val, hb⟩ hab.symm).elim
          · exact Fin.ext (by omega)
        · intro i; dsimp only [f']; split_ifs with hi
          · exact hfne ⟨i.val, hi⟩
          · exact hwu
        · intro i
          by_cases hik : i.val < k
          · have h1 : f' i.succ = f ⟨i.val + 1, by omega⟩ := by
              dsimp only [f', Fin.succ]; rw [dif_pos (by omega)]
            have h2 : f' i.castSucc = f ⟨i.val, by omega⟩ := by
              dsimp only [f']; rw [dif_pos (by simp [Fin.castSucc]; omega)]; rfl
            rw [h1, h2]; exact hfan ⟨i.val, hik⟩
          · have hik' : i.val = k := by omega
            have h1 : f' i.succ = w := by
              dsimp only [f', Fin.succ]; rw [dif_neg (by omega)]
            have h2 : f' i.castSucc = f (Fin.last k) := by
              dsimp only [f']; rw [dif_pos (by simp [Fin.castSucc]; omega)]
              congr 1; exact Fin.ext (by simp [Fin.castSucc, Fin.last, hik'])
            rw [h1, h2]; exact ⟨β, hwβ, hβk⟩
      have := hk_max (k + 1) hFan_succ; omega
    obtain ⟨j, rfl⟩ := hw_in_f
    have hj_pos : 0 < j.val := by
      by_contra h0
      have hj0 : j = 0 := Fin.ext (show j.val = 0 by omega)
      rw [hj0, hf0] at hwβ
      exact he₀ ((hsupp u v₀).mp (by rw [hwβ]; rfl))
    have hj_lt : j.val < k := by
      by_contra hge
      have hjk : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      rw [hjk, hsymm] at hwβ
      exact hβk u hwβ
    let j_prev : Fin k := ⟨j.val - 1, by omega⟩
    have hjp_succ : j_prev.succ = j := Fin.ext (by dsimp [j_prev]; omega)
    have hβ_jprev : ∀ z, col (f j_prev.castSucc) z ≠ some β := by
      obtain ⟨γ, hγ, hfree⟩ := hfan j_prev
      rw [hjp_succ] at hγ
      have hγβ : γ = β := Option.some.inj (hγ.symm.trans hwβ)
      exact hγβ ▸ hfree
    obtain ⟨α, hαu⟩ := free_color_of_deg_lt E'' col hsupp h2'' u hdeg_u
    have hαβ : α ≠ β := fun h => hαu (f j) (h ▸ hwβ)
    let Hstep : Fin n → Fin n → Prop := fun x y => col x y = some α ∨ col x y = some β
    let Reach : Fin n → Prop := Relation.ReflTransGen Hstep u
    have hreach_edge : ∀ x y, (col x y = some α ∨ col x y = some β) → (Reach x ↔ Reach y) := by
      intro x y hxy
      refine ⟨fun h => h.tail hxy, fun h => h.tail ?_⟩
      show col y x = some α ∨ col y x = some β
      rwa [hsymm]
    let swapC : Fin C → Fin C := fun γ => if γ = α then β else if γ = β then α else γ
    let col2 : Fin n → Fin n → Option (Fin C) := fun x y =>
      if Reach x ∧ (col x y = some α ∨ col x y = some β) then
        match col x y with | none => none | some γ => some (swapC γ)
      else col x y
    have hcol2_symm : ∀ x y, col2 x y = col2 y x := by
      intro x y
      dsimp only [col2]
      by_cases hxy : col x y = some α ∨ col x y = some β
      · have hyx : col y x = some α ∨ col y x = some β := by rwa [hsymm]
        rw [hsymm x y]
        by_cases hrx : Reach x
        · have hry : Reach y := (hreach_edge x y hxy).mp hrx
          simp only [hrx, hry, hyx, and_self, ↓reduceIte]
        · have hry : ¬ Reach y := fun h => hrx ((hreach_edge x y hxy).mpr h)
          simp only [hrx, hry, false_and, ↓reduceIte]
      · simp only [hxy, and_false, ↓reduceIte, hsymm]
    have hcol2_supp : ∀ x y, (col2 x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E'' := by
      intro x y
      rw [← hsupp x y]
      dsimp only [col2]
      split_ifs with h
      · cases hcz : col x y <;> simp
      · rfl
    have hcol2_prop : ∀ x y₁ y₂ γ, col2 x y₁ = some γ → col2 x y₂ = some γ → y₁ = y₂ := by
      intro x y₁ y₂ γ h1 h2'
      dsimp only [col2] at h1 h2'
      by_cases hrx : Reach x
      · have hsimp : ∀ y, (if Reach x ∧ (col x y = some α ∨ col x y = some β) then
            match col x y with | none => none | some δ => some (swapC δ) else col x y) =
            (match col x y with | none => none | some δ => some (swapC δ)) := by
          intro y
          by_cases hc : col x y = some α ∨ col x y = some β
          · simp [hrx, hc]
          · simp only [hrx, hc, and_false, ↓reduceIte]
            cases hcy : col x y with
            | none => rfl
            | some δ =>
              have hd1 : δ ≠ α := fun h => hc (Or.inl (by rw [hcy, h]))
              have hd2 : δ ≠ β := fun h => hc (Or.inr (by rw [hcy, h]))
              simp [swapC, hd1, hd2]
        rw [hsimp y₁] at h1; rw [hsimp y₂] at h2'
        have heq : col x y₁ = col x y₂ := by
          cases hcy1 : col x y₁ with
          | none => rw [hcy1] at h1; cases h1
          | some δ₁ =>
            cases hcy2 : col x y₂ with
            | none => rw [hcy2] at h2'; cases h2'
            | some δ₂ =>
              rw [hcy1] at h1; rw [hcy2] at h2'
              have hs := Option.some.inj (h1.trans h2'.symm)
              congr 1
              dsimp only [swapC] at hs
              by_cases h1a : δ₁ = α
              · rw [if_pos h1a] at hs
                by_cases h2a : δ₂ = α
                · exact h1a.trans h2a.symm
                · rw [if_neg h2a] at hs
                  by_cases h2b : δ₂ = β
                  · rw [if_pos h2b] at hs; exact (hαβ hs.symm).elim
                  · rw [if_neg h2b] at hs; exact (h2b hs.symm).elim
              · rw [if_neg h1a] at hs
                by_cases h1b : δ₁ = β
                · rw [if_pos h1b] at hs
                  by_cases h2a : δ₂ = α
                  · rw [if_pos h2a] at hs; exact (hαβ hs).elim
                  · rw [if_neg h2a] at hs
                    by_cases h2b : δ₂ = β
                    · exact h1b.trans h2b.symm
                    · rw [if_neg h2b] at hs; exact (h2a hs.symm).elim
                · rw [if_neg h1b] at hs
                  by_cases h2a : δ₂ = α
                  · rw [if_pos h2a] at hs; exact (h1b hs).elim
                  · rw [if_neg h2a] at hs
                    by_cases h2b : δ₂ = β
                    · rw [if_pos h2b] at hs; exact (h1a hs).elim
                    · rw [if_neg h2b] at hs; exact hs
        cases hcy1 : col x y₁ with
        | none => rw [hcy1] at h1; cases h1
        | some δ => exact hprop x y₁ y₂ δ hcy1 (heq.symm.trans hcy1)
      · simp only [hrx, false_and, ↓reduceIte] at h1 h2'
        exact hprop x y₁ y₂ γ h1 h2'
    have hβu2 : ∀ z, col2 u z ≠ some β := by
      intro z hz
      have hru : Reach u := Relation.ReflTransGen.refl
      dsimp only [col2] at hz
      by_cases hc : col u z = some α ∨ col u z = some β
      · rw [if_pos ⟨hru, hc⟩] at hz
        rcases hc with h1 | h2'
        · exact hαu z h1
        · rw [h2'] at hz
          have hval := Option.some.inj hz
          dsimp only [swapC] at hval
          rw [if_neg hαβ.symm, if_pos rfl] at hval
          exact hαβ hval
      · rw [if_neg (by tauto)] at hz
        exact hc (Or.inr hz)
    have hnot_both : ¬ (Reach (f j_prev.castSucc) ∧ Reach (f (Fin.last k))) := by
      rintro ⟨hr1, hr2⟩
      have hne_idx : j_prev.castSucc ≠ Fin.last k := by
        intro heq; have hv := congrArg Fin.val heq; simp [j_prev, Fin.last] at hv; omega
      have heq := kempe_unique_free_endpoint col hsymm hprop u α β hαβ hαu
        (f j_prev.castSucc) (f (Fin.last k)) (hfne _) (hfne _) hr1 hr2 hβ_jprev hβk
      exact hne_idx (hfinj heq)
    have hcol2_not_ab : ∀ x y γ, γ ≠ α → γ ≠ β → col x y = some γ → col2 x y = some γ := by
      intro x y γ h1 h2' hxy
      dsimp only [col2]
      have hnot : ¬ (col x y = some α ∨ col x y = some β) := by
        rintro (h | h) <;> [exact h1 (Option.some.inj (hxy.symm.trans h)); exact h2' (Option.some.inj (hxy.symm.trans h))]
      rw [if_neg (fun h => hnot h.2), hxy]
    have hfree2_not_ab : ∀ x γ, γ ≠ α → γ ≠ β → (∀ z, col x z ≠ some γ) → ∀ z, col2 x z ≠ some γ := by
      intro x γ h1 h2' hfree z hz
      dsimp only [col2] at hz
      split_ifs at hz with h
      · rcases h.2 with ha | hb
        · rw [ha] at hz; have := Option.some.inj hz; dsimp only [swapC] at this; rw [if_pos rfl] at this; exact h2' this.symm
        · rw [hb] at hz; have := Option.some.inj hz; dsimp only [swapC] at this; rw [if_neg hαβ.symm, if_pos rfl] at this; exact h1 this.symm
      · exact hfree z hz
    by_cases hr_jp : Reach (f j_prev.castSucc)
    · have hnr_k : ¬ Reach (f (Fin.last k)) := fun hrk => hnot_both ⟨hr_jp, hrk⟩
      have hβk2 : ∀ z, col2 (f (Fin.last k)) z ≠ some β := by
        intro z hz; dsimp only [col2] at hz; simp only [hnr_k, false_and, ↓reduceIte] at hz; exact hβk z hz
      have hfan2 : ∀ i : Fin k, ∃ γ : Fin C, col2 u (f i.succ) = some γ ∧ ∀ z, col2 (f i.castSucc) z ≠ some γ := by
        intro i
        by_cases hij : i = j_prev
        · subst hij
          refine ⟨α, ?_, ?_⟩
          · rw [hjp_succ]
            dsimp only [col2]
            rw [if_pos ⟨Relation.ReflTransGen.refl, Or.inr hwβ⟩, hwβ]
            simp [swapC, hαβ.symm]
          · intro z hz
            dsimp only [col2] at hz
            by_cases hcz : col (f j_prev.castSucc) z = some α ∨ col (f j_prev.castSucc) z = some β
            · rw [if_pos ⟨hr_jp, hcz⟩] at hz
              rcases hcz with ha | hb
              · rw [ha] at hz; have := Option.some.inj hz; dsimp only [swapC] at this; rw [if_pos rfl] at this; exact hαβ this.symm
              · exact hβ_jprev z hb
            · rw [if_neg (by tauto)] at hz; exact hcz (Or.inl hz)
        · obtain ⟨γ, hγ, hfree⟩ := hfan i
          have hγα : γ ≠ α := fun h => hαu (f i.succ) (h ▸ hγ)
          have hγβ : γ ≠ β := by
            intro h
            have hfeq := hprop u (f i.succ) (f j) β (h ▸ hγ) hwβ
            have hseq : i.succ = j := hfinj hfeq
            have := congrArg Fin.val hseq
            have hjpv := congrArg Fin.val hjp_succ
            exact hij (Fin.ext (by simp [Fin.succ] at this hjpv; omega))
          exact ⟨γ, hcol2_not_ab u (f i.succ) γ hγα hγβ hγ, hfree2_not_ab (f i.castSucc) γ hγα hγβ hfree⟩
      exact vizing_shift_fan E'' col2 hcol2_symm hcol2_supp hcol2_prop h2'' u v₀ huv₀ he₀ k f hf0 hfinj hfne hfan2 β hβu2 hβk2
    · let k' := j_prev.val
      let f' : Fin (k' + 1) → Fin n := fun i => f ⟨i.val, by omega⟩
      have hf'0 : f' 0 = v₀ := by dsimp [f']; exact hf0
      have hf'inj : Function.Injective f' := fun a b hab => by
        have hveq : (⟨a.val, by omega⟩ : Fin (k + 1)).val = (⟨b.val, by omega⟩ : Fin (k + 1)).val :=
          congrArg Fin.val (hfinj hab)
        exact Fin.ext hveq
      have hf'ne : ∀ i : Fin (k' + 1), f' i ≠ u := fun i => hfne ⟨i.val, by omega⟩
      have hf'last : f' (Fin.last k') = f j_prev.castSucc := rfl
      have hβk'2 : ∀ z, col2 (f' (Fin.last k')) z ≠ some β := by
        rw [hf'last]; intro z hz; dsimp only [col2] at hz
        simp only [hr_jp, false_and, ↓reduceIte] at hz; exact hβ_jprev z hz
      have hfan'2 : ∀ i : Fin k', ∃ γ : Fin C, col2 u (f' i.succ) = some γ ∧ ∀ z, col2 (f' i.castSucc) z ≠ some γ := by
        intro i
        let i' : Fin k := ⟨i.val, by omega⟩
        obtain ⟨γ, hγ, hfree⟩ := hfan i'
        have hsucc_eq : f' i.succ = f i'.succ := rfl
        have hcast_eq : f' i.castSucc = f i'.castSucc := rfl
        have hγα : γ ≠ α := fun h => hαu (f i'.succ) (h ▸ hγ)
        have hγβ : γ ≠ β := by
          intro h
          have hfeq := hprop u (f i'.succ) (f j) β (h ▸ hγ) hwβ
          have hseq := congrArg Fin.val (hfinj hfeq)
          have hi_lt : i.val < j_prev.val := i.isLt
          have hjp_val : j_prev.val = j.val - 1 := rfl
          simp [i', Fin.succ] at hseq
          omega
        rw [hsucc_eq, hcast_eq]
        exact ⟨γ, hcol2_not_ab u (f i'.succ) γ hγα hγβ hγ, hfree2_not_ab (f i'.castSucc) γ hγα hγβ hfree⟩
      exact vizing_shift_fan E'' col2 hcol2_symm hcol2_supp hcol2_prop h2'' u v₀ huv₀ he₀ k' f' hf'0 hf'inj hf'ne hfan'2 β hβu2 hβk'2

/-- **Fournier's Theorem (1973)**: If `E` is a simple graph on `Fin n` with max degree `≤ C`,
and the vertices of degree `C` induce a forest (every nonempty subset `B ⊆ M` has a vertex incident
to at most one edge of `E` inside `B`), then `E` admits a proper `C`-edge-coloring. -/
theorem fournier_edge_coloring {n : ℕ} (E : Finset (Finset (Fin n))) (C : ℕ)
    (h2 : ∀ e ∈ E, e.card = 2)
    (hdeg : ∀ v : Fin n, (E.filter (fun e => v ∈ e)).card ≤ C)
    (hforest : ∀ B : Finset (Fin n),
      B ⊆ Finset.univ.filter (fun v => (E.filter (fun e => v ∈ e)).card = C) →
      B.Nonempty →
      ∃ x ∈ B, (E.filter (fun e => x ∈ e ∧ e ⊆ B)).card ≤ 1) :
    ∃ c : E → Fin C, ∀ e₁ e₂ : E, e₁ ≠ e₂ → (e₁.1 ∩ e₂.1).Nonempty → c e₁ ≠ c e₂ := by
  classical
  let M : Finset (Fin n) := Finset.univ.filter (fun v => (E.filter (fun e => v ∈ e)).card = C)
  have hnotM : ∀ v : Fin n, v ∉ M → (E.filter (fun e => v ∈ e)).card < C := fun v hv => by
    have hne : (E.filter (fun e => v ∈ e)).card ≠ C := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hle := hdeg v; omega
  let E0 : Finset (Finset (Fin n)) := E.filter (fun e => Disjoint e M)
  let E1 : Finset (Finset (Fin n)) := E.filter (fun e => (e ∩ M).card = 1)
  let E2 : Finset (Finset (Fin n)) := E.filter (fun e => e ⊆ M)
  have hE_part : E0 ∪ E1 ∪ E2 = E := by
    ext e; simp only [Finset.mem_union, E0, E1, E2, Finset.mem_filter]
    constructor
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
    · intro he
      have hcard : (e ∩ M).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq (h2 e he))
      have hcases : (e ∩ M).card = 0 ∨ (e ∩ M).card = 1 ∨ (e ∩ M).card = 2 := by omega
      rcases hcases with h0 | h1 | h2m
      · left; left; exact ⟨he, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)⟩
      · left; right; exact ⟨he, h1⟩
      · right; refine ⟨he, ?_⟩
        have heq : e ∩ M = e := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h2 e he, h2m])
        intro x hx; exact (Finset.mem_inter.mp (heq.symm ▸ hx)).2
  have hdeg_lt_of_missing : ∀ (E'' : Finset (Finset (Fin n))) (e₀ : Finset (Fin n)) (x : Fin n),
      E'' ⊆ E → e₀ ∈ E → e₀ ∉ E'' → x ∈ e₀ → (E''.filter (fun e => x ∈ e)).card < C := by
    intro E'' e₀ x hsub he₀E he₀not hx
    have hss : E''.filter (fun e => x ∈ e) ⊂ E.filter (fun e => x ∈ e) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset_filter _ hsub, ?_⟩
      intro heq
      have : e₀ ∈ E''.filter (fun e => x ∈ e) := heq ▸ Finset.mem_filter.mpr ⟨he₀E, hx⟩
      exact he₀not (Finset.mem_filter.mp this).1
    exact lt_of_lt_of_le (Finset.card_lt_card hss) (hdeg x)
  -- Step 1: Color E0
  have hstep1 : ∀ S : Finset (Finset (Fin n)), S ⊆ E0 →
      ∃ col : Fin n → Fin n → Option (Fin C),
        (∀ x y, col x y = col y x) ∧
        (∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ S) ∧
        (∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _; exact ⟨fun _ _ => none, fun _ _ => rfl, fun _ _ => by simp, fun _ _ _ _ h => by cases h⟩
    | @insert e₀ S' he₀ ih =>
      intro hsub
      have hS'sub : S' ⊆ E0 := (Finset.subset_insert _ _).trans hsub
      obtain ⟨col, hsymm, hsupp, hprop⟩ := ih hS'sub
      have he₀0 : e₀ ∈ E0 := hsub (Finset.mem_insert_self _ _)
      have he₀E : e₀ ∈ E := (Finset.mem_filter.mp he₀0).1
      obtain ⟨u, v₀, huv₀, he₀eq⟩ := Finset.card_eq_two.mp (h2 e₀ he₀E)
      subst he₀eq
      have hS'E : S' ⊆ E := hS'sub.trans (Finset.filter_subset _ _)
      have h2' : ∀ e ∈ S', e.card = 2 := fun e he => h2 e (hS'E he)
      have hdeg_all : ∀ w, ({u, w} : Finset (Fin n)) ∈ S' → (S'.filter (fun e => w ∈ e)).card < C := by
        intro w hw
        have hw0 : ({u, w} : Finset (Fin n)) ∈ E0 := hS'sub hw
        have hdisj := (Finset.mem_filter.mp hw0).2
        have hwNotM : w ∉ M := Finset.disjoint_left.mp hdisj (by simp)
        exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hS'E)) (hnotM w hwNotM)
      exact vizing_insert_edge S' col hsymm hsupp hprop h2' u v₀ huv₀ he₀
        (hdeg_lt_of_missing S' {u, v₀} u hS'E he₀E he₀ (by simp))
        (hdeg_lt_of_missing S' {u, v₀} v₀ hS'E he₀E he₀ (by simp)) hdeg_all
  -- Step 2: Color E0 ∪ S for S ⊆ E1
  have hstep2 : ∀ S : Finset (Finset (Fin n)), S ⊆ E1 →
      ∃ col : Fin n → Fin n → Option (Fin C),
        (∀ x y, col x y = col y x) ∧
        (∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E0 ∪ S) ∧
        (∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _; simpa using hstep1 E0 (Subset.refl _)
    | @insert e₀ S' he₀ ih =>
      intro hsub
      have hS'sub : S' ⊆ E1 := (Finset.subset_insert _ _).trans hsub
      obtain ⟨col, hsymm, hsupp, hprop⟩ := ih hS'sub
      have he₀1 : e₀ ∈ E1 := hsub (Finset.mem_insert_self _ _)
      have he₀E : e₀ ∈ E := (Finset.mem_filter.mp he₀1).1
      have hcard1 : (e₀ ∩ M).card = 1 := (Finset.mem_filter.mp he₀1).2
      obtain ⟨u, huM_eq⟩ := Finset.card_eq_one.mp hcard1
      have hu_in : u ∈ e₀ ∩ M := huM_eq ▸ Finset.mem_singleton_self u
      have hu_e0 : u ∈ e₀ := (Finset.mem_inter.mp hu_in).1
      have hu_M : u ∈ M := (Finset.mem_inter.mp hu_in).2
      have herase : (e₀.erase u).card = 1 := by rw [Finset.card_erase_of_mem hu_e0, h2 e₀ he₀E]
      obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp herase
      have hv₀_mem : v₀ ∈ e₀.erase u := hv₀_eq ▸ Finset.mem_singleton_self v₀
      have huv₀ : u ≠ v₀ := (Finset.mem_erase.mp hv₀_mem).1.symm
      have he₀eq : e₀ = {u, v₀} := by rw [← Finset.insert_erase hu_e0, hv₀_eq]
      have hnotE0 : e₀ ∉ E0 := fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 hu_e0 hu_M
      have hnotU : e₀ ∉ E0 ∪ S' := by simp [hnotE0, he₀]
      have hUE : E0 ∪ S' ⊆ E := Finset.union_subset (Finset.filter_subset _ _) (hS'sub.trans (Finset.filter_subset _ _))
      have h2' : ∀ e ∈ E0 ∪ S', e.card = 2 := fun e he => h2 e (hUE he)
      have hdeg_nbr : ∀ w, ({u, w} : Finset (Fin n)) ∈ E0 ∪ S' → ((E0 ∪ S').filter (fun e => w ∈ e)).card < C := by
        intro w hw
        have hw1 : ({u, w} : Finset (Fin n)) ∈ E1 := by
          rcases Finset.mem_union.mp hw with h0 | h1
          · exact (Finset.disjoint_left.mp (Finset.mem_filter.mp h0).2 (by simp) hu_M).elim
          · exact hS'sub h1
        have hw_notM : w ∉ M := by
          intro hwM
          have hwu : w ≠ u := by
            intro h; subst h; have := h2' _ hw; simp at this
          have hsub2 : ({u, w} : Finset (Fin n)) ⊆ ({u, w} : Finset (Fin n)) ∩ M := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by simp, by assumption⟩
          have hc2 : 2 ≤ (({u, w} : Finset (Fin n)) ∩ M).card :=
            (Finset.card_pair hwu.symm).symm ▸ Finset.card_le_card hsub2
          have := (Finset.mem_filter.mp hw1).2; omega
        exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hUE)) (hnotM w hw_notM)
      have hres := vizing_insert_edge (E0 ∪ S') col hsymm hsupp hprop h2' u v₀ huv₀ (he₀eq ▸ hnotU)
        (hdeg_lt_of_missing (E0 ∪ S') {u, v₀} u hUE (he₀eq ▸ he₀E) (he₀eq ▸ hnotU) (by simp))
        (hdeg_lt_of_missing (E0 ∪ S') {u, v₀} v₀ hUE (he₀eq ▸ he₀E) (he₀eq ▸ hnotU) (by simp)) hdeg_nbr
      simpa [← he₀eq, Finset.union_insert] using hres
  -- Step 3: Strong induction on F ⊆ E2
  have hstep3 : ∀ (k : ℕ) (F : Finset (Finset (Fin n))), F.card = k → F ⊆ E2 →
      ∃ col : Fin n → Fin n → Option (Fin C),
        (∀ x y, col x y = col y x) ∧
        (∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E0 ∪ E1 ∪ F) ∧
        (∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro F hFk hFsub
      by_cases hFemp : F = ∅
      · subst hFemp; simpa using hstep2 E1 (Subset.refl _)
      · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFemp
        let B : Finset (Fin n) := F.biUnion id
        have hBM : B ⊆ M := by
          intro x hx; obtain ⟨e, heF, hxe⟩ := Finset.mem_biUnion.mp hx
          exact (Finset.mem_filter.mp (hFsub heF)).2 hxe
        have hBne : B.Nonempty := by
          obtain ⟨e, heF⟩ := hFne
          have he2 : e.card = 2 := h2 e (Finset.mem_filter.mp (hFsub heF)).1
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
          exact ⟨x, Finset.mem_biUnion.mpr ⟨e, heF, hx⟩⟩
        obtain ⟨x, hxB, hxdeg⟩ := hforest B hBM hBne
        obtain ⟨e₀, he₀F, hxe₀⟩ := Finset.mem_biUnion.mp hxB
        dsimp only [id] at hxe₀
        have he₀2 : e₀ ∈ E2 := hFsub he₀F
        have he₀E : e₀ ∈ E := (Finset.mem_filter.mp he₀2).1
        have hxM : x ∈ M := hBM hxB
        have he₀_uniq : ∀ e ∈ F, x ∈ e → e = e₀ := by
          intro e heF hxe
          by_contra hne
          have hsub_pair : ({e, e₀} : Finset (Finset (Fin n))) ⊆ E.filter (fun f => x ∈ f ∧ f ⊆ B) := by
            intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with hfe | hfe0
            · subst hfe
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hFsub heF)).1, hxe,
                fun z hz => Finset.mem_biUnion.mpr ⟨f, heF, hz⟩⟩
            · subst hfe0
              exact Finset.mem_filter.mpr ⟨he₀E, hxe₀,
                fun z hz => Finset.mem_biUnion.mpr ⟨f, he₀F, hz⟩⟩
          have hc2 : 2 ≤ (E.filter (fun f => x ∈ f ∧ f ⊆ B)).card :=
            (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub_pair
          omega
        let F' := F.erase e₀
        have hF'lt : F'.card < k := by rw [← hFk]; exact Finset.card_erase_lt_of_mem he₀F
        obtain ⟨col, hsymm, hsupp, hprop⟩ := ih F'.card hF'lt F' rfl ((Finset.erase_subset _ _).trans hFsub)
        have herase : (e₀.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxe₀, h2 e₀ he₀E]
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp herase
        have hy_mem : y ∈ e₀.erase x := hy_eq ▸ Finset.mem_singleton_self y
        have hxy : x ≠ y := (Finset.mem_erase.mp hy_mem).1.symm
        have he₀eq : e₀ = {x, y} := by rw [← Finset.insert_erase hxe₀, hy_eq]
        have hnotE0 : e₀ ∉ E0 := fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 hxe₀ hxM
        have hnotE1 : e₀ ∉ E1 := fun h => by
          have hsubM : e₀ ⊆ M := (Finset.mem_filter.mp he₀2).2
          have hinter : e₀ ∩ M = e₀ := Finset.inter_eq_left.mpr hsubM
          have hc1 := (Finset.mem_filter.mp h).2
          rw [hinter, h2 e₀ he₀E] at hc1; omega
        have hnotU : e₀ ∉ E0 ∪ E1 ∪ F' := by
          simp [hnotE0, hnotE1, F']
        have hUE : E0 ∪ E1 ∪ F' ⊆ E := Finset.union_subset
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (((Finset.erase_subset _ _).trans hFsub).trans (Finset.filter_subset _ _))
        have h2' : ∀ e ∈ E0 ∪ E1 ∪ F', e.card = 2 := fun e he => h2 e (hUE he)
        have hdeg_nbr : ∀ w, ({x, w} : Finset (Fin n)) ∈ E0 ∪ E1 ∪ F' →
            ((E0 ∪ E1 ∪ F').filter (fun e => w ∈ e)).card < C := by
          intro w hw
          have hw1 : ({x, w} : Finset (Fin n)) ∈ E1 := by
            rcases Finset.mem_union.mp hw with h01 | hF'
            · rcases Finset.mem_union.mp h01 with h0 | h1
              · exact (Finset.disjoint_left.mp (Finset.mem_filter.mp h0).2 (by simp) hxM).elim
              · exact h1
            · obtain ⟨hne0, hmemF⟩ := Finset.mem_erase.mp hF'
              exact (hne0 (he₀_uniq _ hmemF (by simp))).elim
          have hw_notM : w ∉ M := by
            intro hwM
            have hwx : w ≠ x := by
              intro h; subst h; have := h2' _ hw; simp at this
            have hsub2 : ({x, w} : Finset (Fin n)) ⊆ ({x, w} : Finset (Fin n)) ∩ M := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by simp, by assumption⟩
            have hc2 : 2 ≤ (({x, w} : Finset (Fin n)) ∩ M).card :=
              (Finset.card_pair hwx.symm).symm ▸ Finset.card_le_card hsub2
            have := (Finset.mem_filter.mp hw1).2; omega
          exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hUE)) (hnotM w hw_notM)
        have hres := vizing_insert_edge (E0 ∪ E1 ∪ F') col hsymm hsupp hprop h2' x y hxy (he₀eq ▸ hnotU)
          (hdeg_lt_of_missing (E0 ∪ E1 ∪ F') {x, y} x hUE (he₀eq ▸ he₀E) (he₀eq ▸ hnotU) (by simp))
          (hdeg_lt_of_missing (E0 ∪ E1 ∪ F') {x, y} y hUE (he₀eq ▸ he₀E) (he₀eq ▸ hnotU) (by simp)) hdeg_nbr
        have hins : insert ({x, y} : Finset (Fin n)) (E0 ∪ E1 ∪ F') = E0 ∪ E1 ∪ F := by
          rw [← he₀eq, ← Finset.union_insert, Finset.insert_erase he₀F]
        rw [hins] at hres; exact hres
  obtain ⟨col, hsymm, hsupp, hprop⟩ := hstep3 E2.card E2 rfl (Subset.refl _)
  rw [hE_part] at hsupp
  let c : E → Fin C := fun e =>
    let ex := Finset.card_eq_two.mp (h2 e.1 e.2)
    (col ex.choose ex.choose_spec.choose).get ((hsupp _ _).mpr (by rw [← ex.choose_spec.choose_spec.2]; exact e.2))
  have hc_pair : ∀ (e : E) (x y : Fin n), e.1 = {x, y} → col x y = some (c e) := by
    intro e x y heq
    dsimp only [c]
    set ex := Finset.card_eq_two.mp (h2 e.1 e.2)
    obtain ⟨hne, hex⟩ := ex.choose_spec.choose_spec
    have hpair : ({ex.choose, ex.choose_spec.choose} : Finset (Fin n)) = {x, y} := hex.symm.trans heq
    have hm1 : ex.choose ∈ ({x, y} : Finset (Fin n)) := hpair ▸ by simp
    have hm2 : ex.choose_spec.choose ∈ ({x, y} : Finset (Fin n)) := hpair ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have hget := Option.some_get ((hsupp ex.choose ex.choose_spec.choose).mpr (by rw [← hex]; exact e.2))
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2' | h2'
    · exact (hne (h1.trans h2'.symm)).elim
    · rw [← h1, ← h2']; exact hget.symm
    · rw [hsymm, ← h2', ← h1]; exact hget.symm
    · exact (hne (h1.trans h2'.symm)).elim
  refine ⟨c, fun e₁ e₂ hne hmeet hceq => ?_⟩
  obtain ⟨x, hx⟩ := hmeet
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
  obtain ⟨u1, v1, huv1, he1⟩ := Finset.card_eq_two.mp (h2 e₁.1 e₁.2)
  obtain ⟨u2, v2, huv2, he2⟩ := Finset.card_eq_two.mp (h2 e₂.1 e₂.2)
  have h1 : ∃ y₁, e₁.1 = {x, y₁} := by
    have : x = u1 ∨ x = v1 := by simpa [he1] using hx1
    rcases this with rfl | rfl
    · exact ⟨v1, he1⟩
    · exact ⟨u1, by rw [he1, Finset.pair_comm]⟩
  have h2' : ∃ y₂, e₂.1 = {x, y₂} := by
    have : x = u2 ∨ x = v2 := by simpa [he2] using hx2
    rcases this with rfl | rfl
    · exact ⟨v2, he2⟩
    · exact ⟨u2, by rw [he2, Finset.pair_comm]⟩
  obtain ⟨y₁, hy₁⟩ := h1; obtain ⟨y₂, hy₂⟩ := h2'
  have hc1 := hc_pair e₁ x y₁ hy₁
  have hc2 := hc_pair e₂ x y₂ hy₂
  rw [hceq] at hc1
  have hy := hprop x y₁ y₂ (c e₂) hc1 hc2
  exact hne (Subtype.ext (by rw [hy₁, hy₂, hy]))

/-- Elementary 15-line induction matching lemma: in any simple graph `E` on `U` and subset `T ⊆ U`,
if every vertex `v ∈ T` has at least `T.card` incident edges inside `U`, then `E` contains a
matching (pairwise disjoint subset `M ⊆ E`) whose union covers every vertex of `T`. -/
theorem exists_matching_covering_of_deg_ge_card {n : ℕ}
    (E : Finset (Finset (Fin n))) (h2 : ∀ e ∈ E, e.card = 2) :
    ∀ (k : ℕ) (U T : Finset (Fin n)), T.card = k → T ⊆ U →
      (∀ v ∈ T, T.card ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card) →
      ∃ M : Finset (Finset (Fin n)), M ⊆ E ∧ (∀ e ∈ M, e ⊆ U) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        ∀ v ∈ T, ∃ e ∈ M, v ∈ e := by
  classical
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro U T hTk hTU hdeg
    by_cases hTemp : T = ∅
    · subst hTemp
      exact ⟨∅, Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
    · by_cases hEdgeInT : ∃ e ∈ E, e ⊆ T
      · obtain ⟨e₀, he₀E, he₀T⟩ := hEdgeInT
        have he₀2 : e₀.card = 2 := h2 e₀ he₀E
        let U' := U \ e₀
        let T' := T \ e₀
        have hT'lt : T'.card < k := by
          rw [← hTk, Finset.card_sdiff_of_subset he₀T, he₀2]
          have : 2 ≤ T.card := he₀2 ▸ Finset.card_le_card he₀T
          omega
        have hT'U' : T' ⊆ U' := Finset.sdiff_subset_sdiff hTU (Subset.refl _)
        have hdeg' : ∀ v ∈ T', T'.card ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card := by
          intro v hv
          have hvT : v ∈ T := (Finset.mem_sdiff.mp hv).1
          have hvnot : v ∉ e₀ := (Finset.mem_sdiff.mp hv).2
          have hsub : E.filter (fun e => v ∈ e ∧ e ⊆ U) ⊆
              E.filter (fun e => v ∈ e ∧ e ⊆ U') ∪ e₀.image (fun w => ({v, w} : Finset (Fin n))) := by
            intro e he
            obtain ⟨heE, hve, heU⟩ := Finset.mem_filter.mp he
            by_cases hdisj : Disjoint e e₀
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heE, hve, Finset.subset_sdiff.mpr ⟨heU, hdisj⟩⟩)
            · rw [Finset.not_disjoint_iff] at hdisj
              obtain ⟨w, hwe, hwe0⟩ := hdisj
              have hvw : v ≠ w := fun h => hvnot (h ▸ hwe0)
              have heeq : e = {v, w} := by
                have hpair_sub : ({v, w} : Finset (Fin n)) ⊆ e := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                exact (Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hvw, h2 e heE])).symm
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hwe0, heeq.symm⟩)
          have h1 : (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card ≤
              (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + 2 := by
            calc (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card
                ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U') ∪ e₀.image (fun w => ({v, w} : Finset (Fin n)))).card :=
                  Finset.card_le_card hsub
              _ ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + (e₀.image (fun w => ({v, w} : Finset (Fin n)))).card :=
                  Finset.card_union_le _ _
              _ ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + e₀.card := Nat.add_le_add_left Finset.card_image_le _
              _ = (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + 2 := by rw [he₀2]
          have h2' := hdeg v hvT
          have h3 : T'.card = T.card - 2 := by rw [Finset.card_sdiff_of_subset he₀T, he₀2]
          omega
        obtain ⟨M', hM'E, hM'U', hM'disj, hM'cov⟩ := ih T'.card hT'lt U' T' rfl hT'U' hdeg'
        refine ⟨insert e₀ M', Finset.insert_subset he₀E hM'E, ?_, ?_, ?_⟩
        · intro e he; rcases Finset.mem_insert.mp he with rfl | h
          · exact he₀T.trans hTU
          · exact (hM'U' e h).trans Finset.sdiff_subset
        · intro e₁ he₁ e₂ he₂ hne
          rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2'
          · exact (hne rfl).elim
          · exact (Finset.subset_sdiff.mp (hM'U' e₂ h2')).2.symm
          · exact (Finset.subset_sdiff.mp (hM'U' e₁ h1)).2
          · exact hM'disj e₁ h1 e₂ h2' hne
        · intro v hv
          by_cases hve0 : v ∈ e₀
          · exact ⟨e₀, Finset.mem_insert_self _ _, hve0⟩
          · obtain ⟨e, heM', hve⟩ := hM'cov v (Finset.mem_sdiff.mpr ⟨hv, hve0⟩)
            exact ⟨e, Finset.mem_insert_of_mem heM', hve⟩
      · -- T is an independent set in E
        push Not at hEdgeInT
        obtain ⟨u, huT⟩ := Finset.nonempty_iff_ne_empty.mpr hTemp
        have hpos : 0 < (E.filter (fun e => u ∈ e ∧ e ⊆ U)).card := by
          have := hdeg u huT
          have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨u, huT⟩
          omega
        obtain ⟨e₀, he₀f⟩ := Finset.card_pos.mp hpos
        obtain ⟨he₀E, hue₀, he₀U⟩ := Finset.mem_filter.mp he₀f
        have herase : (e₀.erase u).card = 1 := by rw [Finset.card_erase_of_mem hue₀, h2 e₀ he₀E]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp herase
        have hw_mem : w ∈ e₀.erase u := hw_eq ▸ Finset.mem_singleton_self w
        have huw : u ≠ w := (Finset.mem_erase.mp hw_mem).1.symm
        have he₀eq : e₀ = {u, w} := by rw [← Finset.insert_erase hue₀, hw_eq]
        have hwNotT : w ∉ T := by
          intro hwT
          apply hEdgeInT e₀ he₀E
          rw [he₀eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        let U' := U \ e₀
        let T' := T.erase u
        have hT'lt : T'.card < k := by rw [← hTk]; exact Finset.card_erase_lt_of_mem huT
        have hT'U' : T' ⊆ U' := by
          intro z hz
          obtain ⟨hzu, hzT⟩ := Finset.mem_erase.mp hz
          refine Finset.mem_sdiff.mpr ⟨hTU hzT, ?_⟩
          rw [he₀eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hzu, fun h => hwNotT (h ▸ hzT)⟩
        have hdeg' : ∀ v ∈ T', T'.card ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card := by
          intro v hv
          obtain ⟨hvu, hvT⟩ := Finset.mem_erase.mp hv
          have hsub : E.filter (fun e => v ∈ e ∧ e ⊆ U) ⊆
              insert ({v, w} : Finset (Fin n)) (E.filter (fun e => v ∈ e ∧ e ⊆ U')) := by
            intro e he
            obtain ⟨heE, hve, heU⟩ := Finset.mem_filter.mp he
            by_cases hdisj : Disjoint e e₀
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨heE, hve, Finset.subset_sdiff.mpr ⟨heU, hdisj⟩⟩)
            · rw [Finset.not_disjoint_iff] at hdisj
              obtain ⟨z, hze, hze0⟩ := hdisj
              rw [he₀eq] at hze0; simp only [Finset.mem_insert, Finset.mem_singleton] at hze0
              rcases hze0 with hzu | hzw
              · exfalso; apply hEdgeInT e heE
                have hue : u ∈ e := hzu ▸ hze
                have hpair_sub : ({v, u} : Finset (Fin n)) ⊆ e := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl <;> assumption
                have heeq : e = {v, u} := (Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hvu, h2 e heE])).symm
                rw [heeq]; intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl <;> assumption
              · have hwe : w ∈ e := hzw ▸ hze
                have hvw : v ≠ w := fun h => hwNotT (h ▸ hvT)
                have hpair_sub : ({v, w} : Finset (Fin n)) ⊆ e := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl <;> assumption
                have heeq : e = {v, w} := (Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hvw, h2 e heE])).symm
                exact Finset.mem_insert.mpr (Or.inl heeq)
          have h1 : (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card ≤
              (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + 1 := by
            calc (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card
                ≤ (insert ({v, w} : Finset (Fin n)) (E.filter (fun e => v ∈ e ∧ e ⊆ U'))).card :=
                  Finset.card_le_card hsub
              _ ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + 1 := Finset.card_insert_le _ _
          have h2' := hdeg v hvT
          have h3 : T'.card = T.card - 1 := Finset.card_erase_of_mem huT
          omega
        obtain ⟨M', hM'E, hM'U', hM'disj, hM'cov⟩ := ih T'.card hT'lt U' T' rfl hT'U' hdeg'
        refine ⟨insert e₀ M', Finset.insert_subset he₀E hM'E, ?_, ?_, ?_⟩
        · intro e he; rcases Finset.mem_insert.mp he with rfl | h
          · exact he₀U
          · exact (hM'U' e h).trans Finset.sdiff_subset
        · intro e₁ he₁ e₂ he₂ hne
          rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2'
          · exact (hne rfl).elim
          · exact (Finset.subset_sdiff.mp (hM'U' e₂ h2')).2.symm
          · exact (Finset.subset_sdiff.mp (hM'U' e₁ h1)).2
          · exact hM'disj e₁ h1 e₂ h2' hne
        · intro v hv
          by_cases hvu : v = u
          · exact ⟨e₀, Finset.mem_insert_self _ _, hvu ▸ hue₀⟩
          · obtain ⟨e, heM', hve⟩ := hM'cov v (Finset.mem_erase.mpr ⟨hvu, hv⟩)
            exact ⟨e, Finset.mem_insert_of_mem heM', hve⟩

end E19FournierPort


namespace E19H4CorePort

open Finset
open scoped Classical

/-- Extract a maximal peeled critical core `M` with `S ⊆ M ⊆ L` such that every block in `M`
meets at least `13` other blocks in `M`, and any proper `13`-coloring of `M` lifts greedily to `L`. -/
theorem exists_maximal_peeled_core
    (L S : Finset (Finset (Fin 13))) (hSL : S ⊆ L)
    (hSdeg : ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) :
    ∃ M ⊆ L, S ⊆ M ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ((∃ c : M → Fin 13, ∀ A B : M, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) →
       (∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B)) := by
  suffices h : ∀ k (T : Finset (Finset (Fin 13))),
      S ⊆ T → T ⊆ L → (T \ S).card = k →
      ∃ M ⊆ T, S ⊆ M ∧
        (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
        ((∃ c : M → Fin 13, ∀ A B : M, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) →
         (∃ c : T → Fin 13, ∀ A B : T, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B)) from
    h (L \ S).card L hSL (Finset.Subset.refl L) rfl
  intro k
  induction k with
  | zero =>
    intro T hST _ hk0
    have hTS : T = S := by
      apply Finset.Subset.antisymm _ hST
      intro x hx; by_contra hxS
      have hpos : 0 < (T \ S).card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxS⟩⟩
      omega
    rw [hTS]
    exact ⟨S, Finset.Subset.refl S, Finset.Subset.refl S, hSdeg, id⟩
  | succ k ih =>
    intro T hST hTL hk
    by_cases hall : ∀ a ∈ T \ S, 13 ≤ ((T.erase a).filter fun b => (a ∩ b).Nonempty).card
    · refine ⟨T, Finset.Subset.refl T, hST, ?_, id⟩
      intro a haT
      by_cases haS : a ∈ S
      · have hsub : (S.erase a).filter (fun b => (a ∩ b).Nonempty) ⊆
            (T.erase a).filter (fun b => (a ∩ b).Nonempty) :=
          Finset.filter_subset_filter _ (Finset.erase_subset_erase a hST)
        exact (hSdeg a haS).trans (Finset.card_le_card hsub)
      · exact hall a (Finset.mem_sdiff.mpr ⟨haT, haS⟩)
    · push Not at hall
      obtain ⟨a, haTS, hadeg⟩ := hall
      have haT : a ∈ T := (Finset.mem_sdiff.mp haTS).1
      have haNotS : a ∉ S := (Finset.mem_sdiff.mp haTS).2
      let T' := T.erase a
      have hST' : S ⊆ T' := fun x hx => Finset.mem_erase.mpr ⟨fun heq => haNotS (heq ▸ hx), hST hx⟩
      have hT'L : T' ⊆ L := Finset.Subset.trans (Finset.erase_subset a T) hTL
      have hsd : T' \ S = (T \ S).erase a := by
        ext x; simp only [T', Finset.mem_sdiff, Finset.mem_erase]; tauto
      have hk' : (T' \ S).card = k := by
        rw [hsd, Finset.card_erase_of_mem haTS, hk]; rfl
      obtain ⟨M, hMT', hSM, hMdeg, hMext⟩ := ih T' hST' hT'L hk'
      refine ⟨M, Finset.Subset.trans hMT' (Finset.erase_subset a T), hSM, hMdeg, ?_⟩
      intro hcM
      obtain ⟨c', hc'⟩ := hMext hcM
      let Nbrs := T'.filter (fun b => (a ∩ b).Nonempty)
      have hNbr_lt : Nbrs.card < 13 := hadeg
      let used : Finset (Fin 13) :=
        Nbrs.attach.image (fun b => c' ⟨b.1, (Finset.mem_filter.mp b.2).1⟩)
      have hused_lt : used.card < (Finset.univ : Finset (Fin 13)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        calc used.card ≤ Nbrs.attach.card := Finset.card_image_le
          _ = Nbrs.card := Finset.card_attach
          _ < 13 := hNbr_lt
      obtain ⟨c0, _, hc0_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      let c : T → Fin 13 := fun x =>
        if hx : x.1 = a then c0
        else c' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
      refine ⟨c, fun A B hAB hmeet heq => ?_⟩
      dsimp only [c] at heq
      by_cases hA : A.1 = a <;> by_cases hB : B.1 = a
      · exact hAB (Subtype.ext (hA.trans hB.symm))
      · rw [dif_pos hA, dif_neg hB] at heq
        have hBT' : B.1 ∈ T' := Finset.mem_erase.mpr ⟨hB, B.2⟩
        have hmeet' : (a ∩ B.1).Nonempty := hA ▸ hmeet
        have hBN : B.1 ∈ Nbrs := Finset.mem_filter.mpr ⟨hBT', hmeet'⟩
        exact hc0_not (Finset.mem_image.mpr ⟨⟨B.1, hBN⟩, Finset.mem_attach _ _, heq.symm⟩)
      · rw [dif_neg hA, dif_pos hB] at heq
        have hAT' : A.1 ∈ T' := Finset.mem_erase.mpr ⟨hA, A.2⟩
        have hmeet' : (a ∩ A.1).Nonempty := by
          obtain ⟨z, hz⟩ := hmeet
          exact ⟨z, Finset.mem_inter.mpr ⟨hB ▸ (Finset.mem_inter.mp hz).2, (Finset.mem_inter.mp hz).1⟩⟩
        have hAN : A.1 ∈ Nbrs := Finset.mem_filter.mpr ⟨hAT', hmeet'⟩
        exact hc0_not (Finset.mem_image.mpr ⟨⟨A.1, hAN⟩, Finset.mem_attach _ _, heq⟩)
      · rw [dif_neg hA, dif_neg hB] at heq
        have hne' : (⟨A.1, Finset.mem_erase.mpr ⟨hA, A.2⟩⟩ : T') ≠
            ⟨B.1, Finset.mem_erase.mpr ⟨hB, B.2⟩⟩ :=
          fun h => hAB (Subtype.ext (congrArg (fun z : T' => z.1) h))
        exact hc' _ _ hne' hmeet heq

/-- **Peeled Match-Absorb-Fournier Theorem (on `Fin 13`)**:
Given a core `M ⊆ L`, a proper `k`-coloring `c3 : L₃ → Fin k`, and `k` 2-edge matchings
`N c ⊆ M` (each disjoint from color class `c`) leaving residual 2-edge graph `G_rem = G₂(M) \ ⋃ N`
with `Δ(G_rem) ≤ 13 - k` and `{v : deg_{G_rem}(v) = 13 - k}` acyclic, Fournier's 1973 theorem
extends `(c3, N)` to a proper `13`-edge-coloring of `M`. -/
theorem color_of_match_absorb_fournier
    (L M : Finset (Finset (Fin 13))) (hML : M ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (k : ℕ)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (N : Fin k → Finset (Finset (Fin 13)))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hNmatch : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hNL3 : ∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 13)),
      e ∈ N (c3 A) → Disjoint A.1 e)
    (hdeg : ∀ v : Fin 13,
      k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13)
    (hforest : ∀ B : Finset (Fin 13),
      B ⊆ Finset.univ.filter (fun v =>
        k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
      B.Nonempty →
      ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
        fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :
    ∃ col : M → Fin 13, ∀ A B : M, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B := by
  have hk_le : k ≤ 13 := by have := hdeg ⟨0, by decide⟩; omega
  let G_rem : Finset (Finset (Fin 13)) := (M.filter fun e => e.card = 2) \ Finset.univ.biUnion N
  have hG_inc : ∀ v : Fin 13,
      G_rem.filter (fun e => v ∈ e) =
        (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N := by
    intro v; ext e; simp only [G_rem, Finset.mem_filter, Finset.mem_sdiff]; tauto
  have hG2 : ∀ e ∈ G_rem, e.card = 2 := fun e he =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  have hGdeg : ∀ v : Fin 13, (G_rem.filter (fun e => v ∈ e)).card ≤ 13 - k := by
    intro v; rw [hG_inc v]; have := hdeg v; omega
  have hGforest : ∀ B : Finset (Fin 13),
      B ⊆ Finset.univ.filter (fun v => (G_rem.filter (fun e => v ∈ e)).card = 13 - k) →
      B.Nonempty →
      ∃ x ∈ B, (G_rem.filter (fun e => x ∈ e ∧ e ⊆ B)).card ≤ 1 := by
    intro B hB hBne
    refine hforest B (fun v hv => ?_) hBne
    have hve := (Finset.mem_filter.mp (hB hv)).2
    rw [hG_inc v] at hve
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  obtain ⟨colR, hcolR⟩ :=
    E19FournierPort.fournier_edge_coloring G_rem (13 - k) hG2 hGdeg hGforest
  let col : M → Fin 13 := fun e =>
    if h3 : 3 ≤ e.1.card then
      ⟨(c3 ⟨e.1, Finset.mem_filter.mpr ⟨hML e.2, h3⟩⟩).1, by
        have := (c3 ⟨e.1, Finset.mem_filter.mpr ⟨hML e.2, h3⟩⟩).2; omega⟩
    else if hN : ∃ c : Fin k, e.1 ∈ N c then
      ⟨(Classical.choose hN).1, by have := (Classical.choose hN).2; omega⟩
    else
      have heG : e.1 ∈ G_rem := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨e.2, ?_⟩, ?_⟩
        · have := hsize e.1 (hML e.2); omega
        · intro hmem
          obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hmem
          exact hN ⟨c, hc⟩
      ⟨k + (colR ⟨e.1, heG⟩).1, by have := (colR ⟨e.1, heG⟩).2; omega⟩
  refine ⟨col, ?_⟩
  intro A B hne ⟨v, hvAB⟩ heq
  have hvA : v ∈ A.1 := (Finset.mem_inter.mp hvAB).1
  have hvB : v ∈ B.1 := (Finset.mem_inter.mp hvAB).2
  have hne_val : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
  have hval := congrArg Fin.val heq
  dsimp only [col] at hval
  by_cases hA3 : 3 ≤ A.1.card
  · rw [dif_pos hA3] at hval
    by_cases hB3 : 3 ≤ B.1.card
    · rw [dif_pos hB3] at hval
      have hc : c3 ⟨A.1, Finset.mem_filter.mpr ⟨hML A.2, hA3⟩⟩ =
          c3 ⟨B.1, Finset.mem_filter.mpr ⟨hML B.2, hB3⟩⟩ := Fin.ext hval
      have hneL : (⟨A.1, Finset.mem_filter.mpr ⟨hML A.2, hA3⟩⟩ : ↑(L.filter fun b => 3 ≤ b.card)) ≠
          ⟨B.1, Finset.mem_filter.mpr ⟨hML B.2, hB3⟩⟩ :=
        fun h => hne_val (congrArg (fun z : ↑(L.filter fun b => 3 ≤ b.card) => z.1) h)
      exact hc3 _ _ hneL ⟨v, hvAB⟩ hc
    · rw [dif_neg hB3] at hval
      by_cases hBN : ∃ c : Fin k, B.1 ∈ N c
      · rw [dif_pos hBN] at hval
        have hc : c3 ⟨A.1, Finset.mem_filter.mpr ⟨hML A.2, hA3⟩⟩ = Classical.choose hBN := Fin.ext hval
        have hdisj := hNL3 ⟨A.1, Finset.mem_filter.mpr ⟨hML A.2, hA3⟩⟩ B.1
          (hc ▸ Classical.choose_spec hBN)
        exact Finset.disjoint_left.mp hdisj hvA hvB
      · rw [dif_neg hBN] at hval
        have hlt := (c3 ⟨A.1, Finset.mem_filter.mpr ⟨hML A.2, hA3⟩⟩).2
        dsimp at hval; omega
  · rw [dif_neg hA3] at hval
    by_cases hAN : ∃ c : Fin k, A.1 ∈ N c
    · rw [dif_pos hAN] at hval
      by_cases hB3 : 3 ≤ B.1.card
      · rw [dif_pos hB3] at hval
        have hc : Classical.choose hAN = c3 ⟨B.1, Finset.mem_filter.mpr ⟨hML B.2, hB3⟩⟩ := Fin.ext hval
        have hdisj := hNL3 ⟨B.1, Finset.mem_filter.mpr ⟨hML B.2, hB3⟩⟩ A.1
          (hc ▸ Classical.choose_spec hAN)
        exact Finset.disjoint_left.mp hdisj hvB hvA
      · rw [dif_neg hB3] at hval
        by_cases hBN : ∃ c : Fin k, B.1 ∈ N c
        · rw [dif_pos hBN] at hval
          have hc : Classical.choose hAN = Classical.choose hBN := Fin.ext hval
          have hdisj := hNmatch (Classical.choose hAN) A.1 (Classical.choose_spec hAN)
            B.1 (hc ▸ Classical.choose_spec hBN) hne_val
          exact Finset.disjoint_left.mp hdisj hvA hvB
        · rw [dif_neg hBN] at hval
          have hlt := (Classical.choose hAN).2
          dsimp at hval; omega
    · rw [dif_neg hAN] at hval
      by_cases hB3 : 3 ≤ B.1.card
      · rw [dif_pos hB3] at hval
        have hlt := (c3 ⟨B.1, Finset.mem_filter.mpr ⟨hML B.2, hB3⟩⟩).2
        dsimp at hval; omega
      · rw [dif_neg hB3] at hval
        by_cases hBN : ∃ c : Fin k, B.1 ∈ N c
        · rw [dif_pos hBN] at hval
          have hlt := (Classical.choose hBN).2
          dsimp at hval; omega
        · rw [dif_neg hBN] at hval
          have hAG : A.1 ∈ G_rem := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨A.2, by have := hsize A.1 (hML A.2); omega⟩, ?_⟩
            intro hm; obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hm; exact hAN ⟨c, hc⟩
          have hBG : B.1 ∈ G_rem := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨B.2, by have := hsize B.1 (hML B.2); omega⟩, ?_⟩
            intro hm; obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hm; exact hBN ⟨c, hc⟩
          dsimp at hval
          have hceq : colR ⟨A.1, hAG⟩ = colR ⟨B.1, hBG⟩ := Fin.ext (by omega)
          have hneG : (⟨A.1, hAG⟩ : G_rem) ≠ ⟨B.1, hBG⟩ :=
            fun h => hne_val (congrArg (fun z : G_rem => z.1) h)
          exact hcolR ⟨A.1, hAG⟩ ⟨B.1, hBG⟩ hneG ⟨v, hvAB⟩ hceq

end E19H4CorePort

namespace E19H4Analytic

open Finset
open scoped Classical

/- ## Section 1: Basic Degree, Pair, and Star-Forest Helpers on `Fin 13` -/

lemma exists_max_nat {α : Type*} (P : α → Prop) (f : α → ℕ) (B : ℕ)
    (hne : ∃ a, P a) (hbd : ∀ a, P a → f a ≤ B) :
    ∃ a, P a ∧ ∀ b, P b → f b ≤ f a := by
  let S : Finset ℕ := (Finset.range (B + 1)).filter (fun m => ∃ a, P a ∧ f a = m)
  have hSne : S.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hne
    exact ⟨f a₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbd a₀ ha₀; omega), a₀, ha₀, rfl⟩⟩
  let m := S.max' hSne
  have hmS : m ∈ S := Finset.max'_mem S hSne
  obtain ⟨a, haP, hfa⟩ := (Finset.mem_filter.mp hmS).2
  refine ⟨a, haP, fun b hbP => ?_⟩
  have hfbS : f b ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbd b hbP; omega), b, hbP, rfl⟩
  rw [hfa]
  exact Finset.le_max' S (f b) hfbS

lemma deg_L2_add_sum_L3 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 13) :
    ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card +
      ∑ B ∈ (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b), (B.card - 1) = 12 := by
  let Sv := L.filter (fun a => v ∈ a)
  have hpw : (Sv : Set (Finset (Fin 13))).PairwiseDisjoint (fun a => a.erase v) := by
    intro a ha b hb hab
    change Disjoint (a.erase v) (b.erase v)
    rw [Finset.disjoint_left]; intro u hua hub
    obtain ⟨huv, hua'⟩ := Finset.mem_erase.mp hua
    obtain ⟨_, hub'⟩ := Finset.mem_erase.mp hub
    have hsub : ({v, u} : Finset (Fin 13)) ⊆ a ∩ b := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
      · exact Finset.mem_inter.mpr ⟨hua', hub'⟩
    have h2 : 2 ≤ (a ∩ b).card := (Finset.card_pair huv.symm).symm ▸ Finset.card_le_card hsub
    have := hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab; omega
  have hunion : Sv.biUnion (fun a => a.erase v) = Finset.univ.erase v := by
    ext u
    simp only [Finset.mem_biUnion, Sv, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨_, _, huv, _⟩; exact huv
    · intro huv
      obtain ⟨a, haL, hva, hua⟩ := hcov v u huv.symm
      exact ⟨a, ⟨haL, hva⟩, huv, hua⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_biUnion hpw, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin] at hcard
  have hcard12 : ∑ a ∈ Sv, (a.erase v).card = 12 := by omega
  have hsum_tot : ∑ a ∈ Sv, (a.card - 1) = 12 := by
    rw [← hcard12]
    refine Finset.sum_congr rfl fun a ha => (Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2).symm
  let S2 := (L.filter fun e => e.card = 2).filter fun e => v ∈ e
  let S3 := (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b
  have hdisj : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]; intro a h1 h2
    have c1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have c2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
    omega
  have hu : S2 ∪ S3 = Sv := by
    ext a; simp only [S2, S3, Sv, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨⟨haL, _⟩, hva⟩ | ⟨⟨haL, _⟩, hva⟩) <;> exact ⟨haL, hva⟩
    · rintro ⟨haL, hva⟩
      have h2 := hsize a haL
      by_cases hc : a.card = 2
      · exact Or.inl ⟨⟨haL, hc⟩, hva⟩
      · exact Or.inr ⟨⟨haL, by omega⟩, hva⟩
  rw [← hu, Finset.sum_union hdisj] at hsum_tot
  have hS2_sum : ∑ a ∈ S2, (a.card - 1) = S2.card := by
    calc ∑ a ∈ S2, (a.card - 1) = ∑ _a ∈ S2, 1 := Finset.sum_congr rfl fun a ha => by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2; omega
      _ = S2.card := by simp
  rw [hS2_sum] at hsum_tot
  exact hsum_tot

lemma deg_L2_eq (L : Finset (Finset (Fin 13))) (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e) = (L.filter fun e => e.card = 2).filter fun e => v ∈ e := by
  ext e; simp [and_assoc]

lemma pair_mem_L2_of_cone (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Fin 13} (huv : u ≠ v)
    (hu : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id) :
    ({u, v} : Finset (Fin 13)) ∈ L.filter (fun e => e.card = 2) := by
  obtain ⟨e, heL, hue, hve⟩ := hcov u v huv
  have he2 : e.card = 2 := by
    have hge := hsize e heL
    by_contra hne
    exact hu (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heL, by omega⟩, hue⟩)
  have heq : e = {u, v} := by
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair huv, he2])).symm
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  exact Finset.mem_filter.mpr ⟨heq ▸ heL, heq ▸ he2⟩

lemma deg_L2_le_of_mem_L3 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 13} (hv : v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 10 := by
  obtain ⟨B, hBL3, hvB⟩ := Finset.mem_biUnion.mp hv
  have hB3 : 3 ≤ B.card := (Finset.mem_filter.mp hBL3).2
  have hsum := deg_L2_add_sum_L3 L hsize hlin hcov v
  have hge : B.card - 1 ≤ ∑ A ∈ (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b), (A.card - 1) :=
    Finset.single_le_sum (f := fun A : Finset (Fin 13) => A.card - 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hBL3, hvB⟩)
  rw [deg_L2_eq]; omega

lemma deg_L2_le_of_two_L3 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 13} {A B : Finset (Fin 13)}
    (hA : A ∈ L.filter fun b => 3 ≤ b.card) (hB : B ∈ L.filter fun b => 3 ≤ b.card)
    (hAB : A ≠ B) (hvA : v ∈ A) (hvB : v ∈ B) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 8 := by
  have hA3 : 3 ≤ A.card := (Finset.mem_filter.mp hA).2
  have hB3 : 3 ≤ B.card := (Finset.mem_filter.mp hB).2
  have hsum := deg_L2_add_sum_L3 L hsize hlin hcov v
  let S3 := (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b)
  have hsub : ({A, B} : Finset (Finset (Fin 13))) ⊆ S3 := by
    intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hA, hvA⟩
    · exact Finset.mem_filter.mpr ⟨hB, hvB⟩
  have hge : (A.card - 1) + (B.card - 1) ≤ ∑ X ∈ S3, (X.card - 1) := by
    calc (A.card - 1) + (B.card - 1)
        = ∑ X ∈ ({A, B} : Finset (Finset (Fin 13))), (X.card - 1) :=
            (Finset.sum_pair (f := fun X : Finset (Fin 13) => X.card - 1) hAB).symm
      _ ≤ ∑ X ∈ S3, (X.card - 1) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [deg_L2_eq]; change ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card + ∑ X ∈ S3, (X.card - 1) = 12 at hsum
  omega

lemma deg_L2_le_of_three_L3 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 13} {A B C : Finset (Fin 13)}
    (hA : A ∈ L.filter fun b => 3 ≤ b.card)
    (hB : B ∈ L.filter fun b => 3 ≤ b.card)
    (hC : C ∈ L.filter fun b => 3 ≤ b.card)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hvA : v ∈ A) (hvB : v ∈ B) (hvC : v ∈ C) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 6 := by
  have hA3 : 3 ≤ A.card := (Finset.mem_filter.mp hA).2
  have hB3 : 3 ≤ B.card := (Finset.mem_filter.mp hB).2
  have hC3 : 3 ≤ C.card := (Finset.mem_filter.mp hC).2
  have hsum := deg_L2_add_sum_L3 L hsize hlin hcov v
  let S3 := (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b)
  have hsub : ({A, B, C} : Finset (Finset (Fin 13))) ⊆ S3 := by
    intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hA, hvA⟩
    · exact Finset.mem_filter.mpr ⟨hB, hvB⟩
    · exact Finset.mem_filter.mpr ⟨hC, hvC⟩
  have hnotA : A ∉ ({B, C} : Finset (Finset (Fin 13))) := by simp [hAB, hAC]
  have hge : (A.card - 1) + (B.card - 1) + (C.card - 1) ≤ ∑ X ∈ S3, (X.card - 1) := by
    calc (A.card - 1) + (B.card - 1) + (C.card - 1)
        = (A.card - 1) + ((B.card - 1) + (C.card - 1)) := by omega
      _ = ∑ X ∈ ({A, B, C} : Finset (Finset (Fin 13))), (X.card - 1) := by
          rw [Finset.sum_insert hnotA, Finset.sum_pair hBC]
      _ ≤ ∑ X ∈ S3, (X.card - 1) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [deg_L2_eq]; change ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card + ∑ X ∈ S3, (X.card - 1) = 12 at hsum
  omega

lemma deg_L2_le_twelve (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12 := by
  have hsum := deg_L2_add_sum_L3 L hsize hlin hcov v
  rw [deg_L2_eq]; omega

lemma forest_of_sub_singleton {G : Finset (Finset (Fin 13))}
    (hG2 : ∀ e ∈ G, e.card = 2) {u : Fin 13}
    {B : Finset (Fin 13)} (hBu : B ⊆ {u}) (hBne : B.Nonempty) :
    ∃ x ∈ B, (G.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  obtain ⟨x, hxB⟩ := hBne
  refine ⟨x, hxB, ?_⟩
  have hB1 : B.card ≤ 1 := (Finset.card_le_card hBu).trans (by simp)
  have hemp : (G.filter fun e => x ∈ e ∧ e ⊆ B) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨heG, _, heB⟩ := Finset.mem_filter.mp he
    have := hG2 e heG
    have := Finset.card_le_card heB
    omega
  rw [hemp]; simp

lemma forest_of_indep_plus_center {G : Finset (Finset (Fin 13))}
    (hG2 : ∀ e ∈ G, e.card = 2)
    (I : Finset (Fin 13))
    (hI_indep : ∀ e ∈ G, ¬ e ⊆ I)
    (u : Fin 13)
    {B : Finset (Fin 13)} (hBsub : B ⊆ insert u I) (hBne : B.Nonempty) :
    ∃ x ∈ B, (G.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  by_cases hBu : B ⊆ {u}
  · exact forest_of_sub_singleton hG2 hBu hBne
  · have hEx : ∃ x ∈ B, x ≠ u := by
      by_contra hall; push Not at hall
      exact hBu fun x hx => Finset.mem_singleton.mpr (hall x hx)
    obtain ⟨x, hxB, hxu⟩ := hEx
    refine ⟨x, hxB, ?_⟩
    have hsub : (G.filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {{x, u}} := by
      intro e he
      obtain ⟨heG, hxe, heB⟩ := Finset.mem_filter.mp he
      have hue : u ∈ e := by
        by_contra hnu
        apply hI_indep e heG
        intro z hze
        have hzB := hBsub (heB hze)
        simp only [Finset.mem_insert] at hzB
        exact hzB.resolve_left (fun h => hnu (h ▸ hze))
      have hpair : ({x, u} : Finset (Fin 13)) ⊆ e := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have heq : e = {x, u} :=
        (Finset.eq_of_subset_of_card_le hpair (by rw [Finset.card_pair hxu, hG2 e heG])).symm
      exact Finset.mem_singleton.mpr heq
    exact (Finset.card_le_card hsub).trans (by simp)

lemma card_sdiff_eq_sub_of_subset {α : Type*} [DecidableEq α] {A B : Finset α} (h : B ⊆ A) :
    (A \ B).card = A.card - B.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

lemma card_removed_eq {L : Finset (Finset (Fin 13))} {k : ℕ}
    (N : Fin k → Finset (Finset (Fin 13))) (v : Fin 13)
    (hNsub : ∀ c, ∀ e ∈ N c, e ∈ L ∧ e.card = 2)
    (hNmatch : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hNdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) :
    ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card =
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card -
        (Finset.univ.filter fun c : Fin k => ∃ e ∈ N c, v ∈ e).card := by
  let Ev := L.filter fun e => e.card = 2 ∧ v ∈ e
  let U := Finset.univ.biUnion N
  let Cv := Finset.univ.filter fun c : Fin k => ∃ e ∈ N c, v ∈ e
  have hinter : (Ev ∩ U).card = Cv.card := by
    refine Finset.card_bij (fun e he => Classical.choose (Finset.mem_biUnion.mp (Finset.mem_inter.mp he).2)) ?_ ?_ ?_
    · intro e he
      have heU := (Finset.mem_inter.mp he).2
      have hspec := Classical.choose_spec (Finset.mem_biUnion.mp heU)
      have hv := (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, hspec.2, hv⟩
    · intro e₁ h₁ e₂ h₂ hceq
      have hs₁ := (Classical.choose_spec (Finset.mem_biUnion.mp (Finset.mem_inter.mp h₁).2)).2
      have hs₂ := (Classical.choose_spec (Finset.mem_biUnion.mp (Finset.mem_inter.mp h₂).2)).2
      rw [← hceq] at hs₂
      have hv₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp h₁).1).2.2
      have hv₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp h₂).1).2.2
      by_contra hne
      exact Finset.disjoint_left.mp (hNmatch _ e₁ hs₁ e₂ hs₂ hne) hv₁ hv₂
    · intro c hc
      obtain ⟨e, heNc, hve⟩ := (Finset.mem_filter.mp hc).2
      have heEv : e ∈ Ev := Finset.mem_filter.mpr ⟨(hNsub c e heNc).1, (hNsub c e heNc).2, hve⟩
      have heU : e ∈ U := Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, heNc⟩
      refine ⟨e, Finset.mem_inter.mpr ⟨heEv, heU⟩, ?_⟩
      have hs := (Classical.choose_spec (Finset.mem_biUnion.mp heU)).2
      by_contra hne
      exact Finset.disjoint_left.mp (hNdisj _ c hne) hs heNc
  rw [Finset.card_sdiff, Finset.inter_comm, hinter]

lemma card_sdiff_le_self {α : Type*} [DecidableEq α] (A B : Finset α) : (A \ B).card ≤ A.card :=
  Finset.card_le_card Finset.sdiff_subset

lemma pair_ne_of_ne_right {x y z : Fin 13} (hxy : x ≠ y) (hyz : y ≠ z) :
    ({x, y} : Finset (Fin 13)) ≠ {x, z} := by
  intro h
  have hm : y ∈ ({x, z} : Finset (Fin 13)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact hxy rfl
  · exact hyz rfl

lemma pair_ne_of_notMem_left {u x y z : Fin 13} (hux : u ≠ x) (huy : u ≠ y) :
    ({u, z} : Finset (Fin 13)) ≠ {x, y} := by
  intro h
  have hm : u ∈ ({x, y} : Finset (Fin 13)) := h ▸ Finset.mem_insert_self u {z}
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact hux rfl
  · exact huy rfl

lemma disjoint_pairs {x₁ x₂ y₁ y₂ : Fin 13}
    (h1 : x₁ ≠ y₁) (h2 : x₁ ≠ y₂) (h3 : x₂ ≠ y₁) (h4 : x₂ ≠ y₂) :
    Disjoint ({x₁, x₂} : Finset (Fin 13)) {y₁, y₂} := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2; simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
  rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> tauto

/- ## Section 2: Complete Pure-Analytic Closure of `k ≤ 3` on `12 ≤ |W|` -/

private lemma exists_G2_neighbor_in (L : Finset (Finset (Fin 13)))
    {a : Fin 13} (hadeg : 9 ≤ (L.filter fun e => e.card = 2 ∧ a ∈ e).card)
    {S : Finset (Fin 13)} (hS : 5 ≤ S.card) (haS : a ∈ S) :
    ∃ y ∈ S, y ≠ a ∧ ({a, y} : Finset (Fin 13)) ∈ L.filter fun e => e.card = 2 := by
  let Nb : Finset (Fin 13) := (Finset.univ.erase a).filter fun y =>
    ({a, y} : Finset (Fin 13)) ∈ L.filter fun e => e.card = 2
  have hNb_card : (L.filter fun e => e.card = 2 ∧ a ∈ e).card ≤ Nb.card := by
    have hsub : (L.filter fun e => e.card = 2 ∧ a ∈ e) ⊆ Nb.image (fun y => ({a, y} : Finset (Fin 13))) := by
      intro e he
      obtain ⟨heL, he2, hae⟩ := Finset.mem_filter.mp he
      have her : (e.erase a).card = 1 := by rw [Finset.card_erase_of_mem hae, he2]
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp her
      have hya : y ≠ a := (Finset.mem_erase.mp (hy ▸ Finset.mem_singleton_self y)).1
      have heq : e = {a, y} := by rw [← Finset.insert_erase hae, hy]
      refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hya, Finset.mem_univ _⟩, ?_⟩, heq.symm⟩
      exact Finset.mem_filter.mpr ⟨heq ▸ heL, heq ▸ he2⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hS_er : 4 ≤ (S.erase a).card := by rw [Finset.card_erase_of_mem haS]; omega
  have hU : (Nb ∪ S.erase a).card ≤ 12 := by
    have hsub : Nb ∪ S.erase a ⊆ Finset.univ.erase a := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h2).1, Finset.mem_univ _⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin])
  have hinter := Finset.card_union_add_card_inter Nb (S.erase a)
  have hpos : 0 < (Nb ∩ S.erase a).card := by omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  obtain ⟨hyNb, hyS⟩ := Finset.mem_inter.mp hy
  exact ⟨y, Finset.mem_of_mem_erase hyS, (Finset.mem_erase.mp hyS).1, (Finset.mem_filter.mp hyNb).2⟩

private lemma exists_G2_neighbor_avoid (L : Finset (Finset (Fin 13)))
    {a : Fin 13} (hadeg : 9 ≤ (L.filter fun e => e.card = 2 ∧ a ∈ e).card)
    {S : Finset (Fin 13)} {forb : Finset (Fin 13)} (hS : 5 + forb.card ≤ S.card) (haS : a ∈ S)
    (ha_not_forb : a ∉ forb) :
    ∃ y ∈ S \ forb, y ≠ a ∧ ({a, y} : Finset (Fin 13)) ∈ L.filter fun e => e.card = 2 := by
  have hc : 5 ≤ (S \ forb).card := by
    have := Finset.card_sdiff_add_card_inter S forb
    have hle : (S ∩ forb).card ≤ forb.card := Finset.card_le_card Finset.inter_subset_right
    omega
  exact exists_G2_neighbor_in L hadeg hc (Finset.mem_sdiff.mpr ⟨haS, ha_not_forb⟩)

private def colSpan {L3 : Finset (Finset (Fin 13))} (c3 : ↑L3 → Fin 3) (c : Fin 3) : Finset (Fin 13) :=
  Finset.univ.filter fun x => ∃ A : ↑L3, c3 A = c ∧ x ∈ A.1

private lemma color_of_three_max_matching (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 3)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (u : Fin 13)
    (hWcov : ∀ v : Fin 13, v ≠ u → v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hu_ok : u ∈ (L.filter fun b => 3 ≤ b.card).biUnion id ∨
      ∃ c₁ c₂ : Fin 3, c₁ ≠ c₂ ∧
        2 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id \ colSpan c3 c₁).card ∧
        2 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id \ colSpan c3 c₂).card) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let W := L3.biUnion id
  let V : Fin 3 → Finset (Fin 13) := colSpan c3
  let Valid (N : Fin 3 → Finset (Finset (Fin 13))) : Prop :=
    (∀ c, ∀ e ∈ N c, e ∈ L ∧ e.card = 2 ∧ Disjoint e (V c)) ∧
    (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂))
  let totCov (N : Fin 3 → Finset (Finset (Fin 13))) : ℕ := ∑ c : Fin 3, (N c).card
  let uCov (N : Fin 3 → Finset (Finset (Fin 13))) : ℕ :=
    (Finset.univ.filter fun c : Fin 3 => ∃ e ∈ N c, u ∈ e).card
  let score (N : Fin 3 → Finset (Finset (Fin 13))) : ℕ := 4 * totCov N + uCov N
  have hvalid0 : Valid (fun _ => ∅) := ⟨by intro _ _ h; simp at h, by intro _ _ h; simp at h, by intro _ _ _; simp⟩
  have hbd : ∀ N, Valid N → score N ≤ 4 * (3 * L.card) + 3 := by
    intro N hN
    have ht : totCov N ≤ 3 * L.card := by
      calc totCov N = ∑ c : Fin 3, (N c).card := rfl
        _ ≤ ∑ _c : Fin 3, L.card := Finset.sum_le_sum fun c _ => Finset.card_le_card (fun e he => (hN.1 c e he).1)
        _ = 3 * L.card := by simp
    have hu : uCov N ≤ 3 := (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    dsimp only [score]; omega
  obtain ⟨N, hN, hNmax⟩ := exists_max_nat Valid score (4 * (3 * L.card) + 3) ⟨fun _ => ∅, hvalid0⟩ hbd
  have hNsub : ∀ c, ∀ e ∈ N c, e ∈ L ∧ e.card = 2 := fun c e he => ⟨(hN.1 c e he).1, (hN.1 c e he).2.1⟩
  have hNmatch := hN.2.1
  have hNdisj := hN.2.2
  have hNL3 : ∀ (A : ↑L3) (e : Finset (Fin 13)), e ∈ N (c3 A) → Disjoint A.1 e := by
    intro A e he
    have hdisj := (hN.1 (c3 A) e he).2.2
    rw [Finset.disjoint_left]; intro z hzA hze
    exact Finset.disjoint_left.mp hdisj hze
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, rfl, hzA⟩)
  have hno_add : ∀ (c : Fin 3) (e : Finset (Fin 13)),
      e ∈ L → e.card = 2 → Disjoint e (V c) → e ∉ Finset.univ.biUnion N →
      (∀ e' ∈ N c, Disjoint e e') → False := by
    intro c e heL he2 heV heU heM
    let N' : Fin 3 → Finset (Finset (Fin 13)) := fun c' => if c' = c then insert e (N c) else N c'
    have he_notNc : e ∉ N c := fun h => heU (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, h⟩)
    have hV' : Valid N' := by
      refine ⟨?_, ?_, ?_⟩
      · intro c' a ha; dsimp only [N'] at ha
        split_ifs at ha with hcc
        · subst hcc; rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact ⟨heL, he2, heV⟩
          · exact hN.1 c' a ha'
        · exact hN.1 c' a ha
      · intro c' e₁ h₁ e₂ h₂ hne; dsimp only [N'] at h₁ h₂
        split_ifs at h₁ h₂ with hcc
        · subst hcc
          rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂'
          · exact (hne rfl).elim
          · exact heM e₂ h₂'
          · exact (heM e₁ h₁').symm
          · exact hNmatch c' e₁ h₁' e₂ h₂' hne
        · exact hNmatch c' e₁ h₁ e₂ h₂ hne
      · intro c₁ c₂ hne; dsimp only [N']
        by_cases h1 : c₁ = c <;> by_cases h2 : c₂ = c
        · exact (hne (h1.trans h2.symm)).elim
        · subst h1; simp only [↓reduceIte, if_neg h2]; rw [Finset.disjoint_insert_left]
          exact ⟨fun h => heU (Finset.mem_biUnion.mpr ⟨c₂, Finset.mem_univ _, h⟩), hNdisj c₁ c₂ hne⟩
        · subst h2; simp only [if_neg h1, ↓reduceIte]; rw [Finset.disjoint_insert_right]
          exact ⟨fun h => heU (Finset.mem_biUnion.mpr ⟨c₁, Finset.mem_univ _, h⟩), hNdisj c₁ c₂ hne⟩
        · simp only [if_neg h1, if_neg h2]; exact hNdisj c₁ c₂ hne
    have htot' : totCov N' = totCov N + 1 := by
      dsimp only [totCov]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), ← Finset.add_sum_erase Finset.univ (fun x => (N x).card) (Finset.mem_univ c)]
      have hrest : ∑ x ∈ Finset.univ.erase c, (N' x).card = ∑ x ∈ Finset.univ.erase c, (N x).card :=
        Finset.sum_congr rfl fun x hx => by simp [N', (Finset.mem_erase.mp hx).1]
      rw [hrest]; simp only [N', if_pos rfl, Finset.card_insert_of_notMem he_notNc]; omega
    have hu' : uCov N ≤ uCov N' := by
      refine Finset.card_le_card fun c' hc' => ?_
      obtain ⟨_, a, ha, hua⟩ := Finset.mem_filter.mp hc'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ?_, hua⟩
      dsimp only [N']; split_ifs with hcc
      · subst hcc; exact Finset.mem_insert_of_mem ha
      · exact ha
    have hle := hNmax N' hV'
    dsimp only [score] at hle; omega
  have hu_deg10 : ((L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N).card ≤ 10 := by
    rcases hu_ok with huW | ⟨c₁, c₂, hc12, hW1, hW2⟩
    · exact (card_sdiff_le_self _ _).trans (deg_L2_le_of_mem_L3 L hsize hlin hcov huW)
    · by_cases huW : u ∈ W
      · exact (card_sdiff_le_self _ _).trans (deg_L2_le_of_mem_L3 L hsize hlin hcov huW)
      · rw [card_removed_eq N u hNsub hNmatch hNdisj]
        have h12 := deg_L2_le_twelve L hsize hlin hcov u
        have huCov2 : 2 ≤ uCov N := by
          by_contra hlt
          have huc1 : uCov N ≤ 1 := by omega
          have hex_c : ∃ c : Fin 3, 2 ≤ (W \ V c).card ∧ ¬ ∃ e ∈ N c, u ∈ e := by
            by_cases hm1 : ∃ e ∈ N c₁, u ∈ e
            · by_cases hm2 : ∃ e ∈ N c₂, u ∈ e
              · have hsub : ({c₁, c₂} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun c => ∃ e ∈ N c, u ∈ e) := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
                have h2 : 2 ≤ uCov N := (Finset.card_pair hc12).symm ▸ Finset.card_le_card hsub
                omega
              · exact ⟨c₂, hW2, hm2⟩
            · exact ⟨c₁, hW1, hm1⟩
          obtain ⟨c, hWc2, hu_unm⟩ := hex_c
          let UsedU := (W \ V c).filter fun w => ({u, w} : Finset (Fin 13)) ∈ Finset.univ.biUnion N
          have hUsed_le1 : UsedU.card ≤ 1 := by
            have hinj : UsedU.card ≤ ((L.filter fun e => e.card = 2 ∧ u ∈ e) ∩ Finset.univ.biUnion N).card := by
              refine Finset.card_le_card_of_injOn (fun w => ({u, w} : Finset (Fin 13))) ?_ ?_
              · intro w hw
                obtain ⟨hwWV, hwU⟩ := Finset.mem_filter.mp hw
                have huw : u ≠ w := fun h => huW (h ▸ (Finset.mem_sdiff.mp hwWV).1)
                have hL2 := pair_mem_L2_of_cone L hsize hcov huw huW
                exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hL2).1,
                  (Finset.mem_filter.mp hL2).2, Finset.mem_insert_self _ _⟩, hwU⟩
              · intro w₁ hw₁ w₂ hw₂ heq
                dsimp only at heq
                have huw₁ : u ≠ w₁ := fun h => huW (h ▸ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw₁).1).1)
                have hw₁m : w₁ ∈ ({u, w₂} : Finset (Fin 13)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁m
                exact hw₁m.resolve_left huw₁.symm
            have hbij : ((L.filter fun e => e.card = 2 ∧ u ∈ e) ∩ Finset.univ.biUnion N).card = uCov N := by
              refine Finset.card_bij (fun e he => Classical.choose (Finset.mem_biUnion.mp (Finset.mem_inter.mp he).2)) ?_ ?_ ?_
              · intro e he
                have hs := Classical.choose_spec (Finset.mem_biUnion.mp (Finset.mem_inter.mp he).2)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, hs.2, (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2.2⟩
              · intro e₁ h₁ e₂ h₂ hceq
                have hs₁ := (Classical.choose_spec (Finset.mem_biUnion.mp (Finset.mem_inter.mp h₁).2)).2
                have hs₂ := (Classical.choose_spec (Finset.mem_biUnion.mp (Finset.mem_inter.mp h₂).2)).2
                rw [← hceq] at hs₂
                by_contra hne
                exact Finset.disjoint_left.mp (hNmatch _ e₁ hs₁ e₂ hs₂ hne)
                  (Finset.mem_filter.mp (Finset.mem_inter.mp h₁).1).2.2
                  (Finset.mem_filter.mp (Finset.mem_inter.mp h₂).1).2.2
              · intro c' hc'
                obtain ⟨e, heNc', hue⟩ := (Finset.mem_filter.mp hc').2
                have heE : e ∈ L.filter fun e => e.card = 2 ∧ u ∈ e :=
                  Finset.mem_filter.mpr ⟨(hNsub c' e heNc').1, (hNsub c' e heNc').2, hue⟩
                have heU : e ∈ Finset.univ.biUnion N := Finset.mem_biUnion.mpr ⟨c', Finset.mem_univ _, heNc'⟩
                refine ⟨e, Finset.mem_inter.mpr ⟨heE, heU⟩, ?_⟩
                have hs := (Classical.choose_spec (Finset.mem_biUnion.mp heU)).2
                by_contra hne
                exact Finset.disjoint_left.mp (hNdisj _ c' hne) hs heNc'
            omega
          have hfree_pos : 0 < ((W \ V c) \ UsedU).card := by
            change 2 ≤ (W \ V c).card at hWc2
            dsimp only [UsedU] at hUsed_le1 ⊢
            rw [card_sdiff_eq_sub_of_subset (Finset.filter_subset _ _)]; omega
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hfree_pos
          obtain ⟨hwWV, hwNotUsed⟩ := Finset.mem_sdiff.mp hw
          obtain ⟨hwW, hwNotVc⟩ := Finset.mem_sdiff.mp hwWV
          have huw : u ≠ w := fun h => huW (h ▸ hwW)
          have huw_notU : ({u, w} : Finset (Fin 13)) ∉ Finset.univ.biUnion N :=
            fun h => hwNotUsed (Finset.mem_filter.mpr ⟨hwWV, h⟩)
          have hL2 := pair_mem_L2_of_cone L hsize hcov huw huW
          have hdisjVc : Disjoint ({u, w} : Finset (Fin 13)) (V c) := by
            rw [Finset.disjoint_left]; intro z hz hzVc
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · obtain ⟨_, A, _, huA⟩ := Finset.mem_filter.mp hzVc
              exact huW (Finset.mem_biUnion.mpr ⟨A.1, A.2, huA⟩)
            · exact hwNotVc hzVc
          by_cases hw_m : ∃ e0 ∈ N c, w ∈ e0
          · obtain ⟨e0, he0Nc, hwe0⟩ := hw_m
            let N' : Fin 3 → Finset (Finset (Fin 13)) := fun c' =>
              if c' = c then insert {u, w} ((N c).erase e0) else N c'
            have he_notEr : ({u, w} : Finset (Fin 13)) ∉ (N c).erase e0 :=
              fun h => huw_notU (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_of_mem_erase h⟩)
            have hV' : Valid N' := by
              refine ⟨?_, ?_, ?_⟩
              · intro c' a ha; dsimp only [N'] at ha
                split_ifs at ha with hcc
                · subst hcc; rcases Finset.mem_insert.mp ha with rfl | ha'
                  · exact ⟨(Finset.mem_filter.mp hL2).1, (Finset.mem_filter.mp hL2).2, hdisjVc⟩
                  · exact hN.1 c' a (Finset.mem_of_mem_erase ha')
                · exact hN.1 c' a ha
              · intro c' e₁ h₁ e₂ h₂ hne; dsimp only [N'] at h₁ h₂
                split_ifs at h₁ h₂ with hcc
                · subst hcc
                  have hdisj_uw : ∀ a ∈ (N c').erase e0, Disjoint ({u, w} : Finset (Fin 13)) a := by
                    intro a ha
                    obtain ⟨hane, haNc⟩ := Finset.mem_erase.mp ha
                    rw [Finset.disjoint_left]; intro z hz hza
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl
                    · exact hu_unm ⟨a, haNc, hza⟩
                    · exact Finset.disjoint_left.mp (hNmatch c' a haNc e0 he0Nc hane) hza hwe0
                  rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂'
                  · exact (hne rfl).elim
                  · exact hdisj_uw e₂ h₂'
                  · exact (hdisj_uw e₁ h₁').symm
                  · exact hNmatch c' e₁ (Finset.mem_of_mem_erase h₁') e₂ (Finset.mem_of_mem_erase h₂') hne
                · exact hNmatch c' e₁ h₁ e₂ h₂ hne
              · intro c₁' c₂' hne; dsimp only [N']
                by_cases h1 : c₁' = c <;> by_cases h2 : c₂' = c
                · exact (hne (h1.trans h2.symm)).elim
                · subst h1; simp only [↓reduceIte, if_neg h2]; rw [Finset.disjoint_insert_left]
                  exact ⟨fun h => huw_notU (Finset.mem_biUnion.mpr ⟨c₂', Finset.mem_univ _, h⟩),
                    Disjoint.mono_left (Finset.erase_subset _ _) (hNdisj c₁' c₂' hne)⟩
                · subst h2; simp only [if_neg h1, ↓reduceIte]; rw [Finset.disjoint_insert_right]
                  exact ⟨fun h => huw_notU (Finset.mem_biUnion.mpr ⟨c₁', Finset.mem_univ _, h⟩),
                    Disjoint.mono_right (Finset.erase_subset _ _) (hNdisj c₁' c₂' hne)⟩
                · simp only [if_neg h1, if_neg h2]; exact hNdisj c₁' c₂' hne
            have htot' : totCov N' = totCov N := by
              dsimp only [totCov]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
                ← Finset.add_sum_erase Finset.univ (fun x => (N x).card) (Finset.mem_univ c)]
              have hrest : ∑ x ∈ Finset.univ.erase c, (N' x).card = ∑ x ∈ Finset.univ.erase c, (N x).card :=
                Finset.sum_congr rfl fun x hx => by simp [N', (Finset.mem_erase.mp hx).1]
              rw [hrest]; simp only [N', if_pos rfl, Finset.card_insert_of_notMem he_notEr,
                Finset.card_erase_add_one he0Nc]
            have hu' : uCov N' = uCov N + 1 := by
              have hset : (Finset.univ.filter fun c' : Fin 3 => ∃ e ∈ N' c', u ∈ e) =
                  insert c (Finset.univ.filter fun c' : Fin 3 => ∃ e ∈ N c', u ∈ e) := by
                ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, N']
                by_cases hcc : c' = c
                · subst hcc; simp only [true_or, iff_true]
                  exact ⟨{u, w}, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
                · simp [hcc]
              have hc_not : c ∉ Finset.univ.filter (fun c' : Fin 3 => ∃ e ∈ N c', u ∈ e) := by simp [hu_unm]
              dsimp only [uCov]; rw [hset, Finset.card_insert_of_notMem hc_not]
            have hle := hNmax N' hV'
            dsimp only [score] at hle; omega
          · exfalso
            refine hno_add c {u, w} (Finset.mem_filter.mp hL2).1 (Finset.mem_filter.mp hL2).2 hdisjVc huw_notU ?_
            intro a ha
            rw [Finset.disjoint_left]; intro z hz hza
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hu_unm ⟨a, ha, hza⟩
            · exact hw_m ⟨a, ha, hza⟩
        dsimp only [uCov] at huCov2; omega
  let Top := Finset.univ.filter fun v : Fin 13 =>
    3 + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13
  let I := Top.erase u
  have hI_indep : ∀ e ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N, ¬ e ⊆ I := by
    intro e he heI
    obtain ⟨heL2, heNotU⟩ := Finset.mem_sdiff.mp he
    obtain ⟨heL, he2⟩ := Finset.mem_filter.mp heL2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he2
    have hxI : x ∈ I := heI (Finset.mem_insert_self _ _)
    have hyI : y ∈ I := heI (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hinfo : ∀ v ∈ I, (∀ c, ∀ a ∈ N c, v ∉ a) ∧ ∃ c0 : Fin 3, ∀ c : Fin 3, c ≠ c0 → v ∉ V c := by
      intro v hvI
      have hvu : v ≠ u := (Finset.mem_erase.mp hvI).1
      have hvTop := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hvI)).2
      have hrem10 : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 10 := by omega
      have hvW : v ∈ W := hWcov v hvu
      have hdeg10 := deg_L2_le_of_mem_L3 L hsize hlin hcov hvW
      rw [card_removed_eq N v hNsub hNmatch hNdisj] at hrem10
      have hcv0 : (Finset.univ.filter fun c : Fin 3 => ∃ a ∈ N c, v ∈ a).card = 0 := by omega
      have hdeg_eq10 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10 := by omega
      have hunm : ∀ c, ∀ a ∈ N c, v ∉ a := by
        intro c a ha hva
        have hpos : 0 < (Finset.univ.filter fun c : Fin 3 => ∃ a ∈ N c, v ∈ a).card :=
          Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, hva⟩⟩
        omega
      obtain ⟨A0, hA0L3, hvA0⟩ := Finset.mem_biUnion.mp hvW
      refine ⟨hunm, c3 ⟨A0, hA0L3⟩, fun c hc hvVc => ?_⟩
      obtain ⟨_, B, hBc, hvB⟩ := Finset.mem_filter.mp hvVc
      have hAB : A0 ≠ B.1 := fun h => hc (hBc ▸ congrArg c3 (Subtype.ext h.symm))
      have hdeg8 := deg_L2_le_of_two_L3 L hsize hlin hcov hA0L3 B.2 hAB hvA0 hvB
      omega
    obtain ⟨hx_unm, cx, hcx⟩ := hinfo x hxI
    obtain ⟨hy_unm, cy, hcy⟩ := hinfo y hyI
    have hex_c : ∃ c : Fin 3, c ≠ cx ∧ c ≠ cy := by
      have hlt : ({cx, cy} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card := by
        have h2 : ({cx, cy} : Finset (Fin 3)).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨c, _, hcnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hcnot
      exact ⟨c, hcnot.1, hcnot.2⟩
    obtain ⟨c, hcx', hcy'⟩ := hex_c
    have hdisjV : Disjoint ({x, y} : Finset (Fin 13)) (V c) := by
      rw [Finset.disjoint_left]; intro z hz hzV
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hcx c hcx' hzV
      · exact hcy c hcy' hzV
    have hdisjM : ∀ a ∈ N c, Disjoint ({x, y} : Finset (Fin 13)) a := by
      intro a ha; rw [Finset.disjoint_left]; intro z hz hza
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx_unm c a ha hza
      · exact hy_unm c a ha hza
    exact hno_add c {x, y} heL (Finset.card_pair hxy) hdisjV heNotU hdisjM
  refine E19H4CorePort.color_of_match_absorb_fournier L L (Finset.Subset.refl L) hsize 3 c3 N
    hc3 hNmatch hNL3 ?_ ?_
  · intro v
    by_cases hvu : v = u
    · subst hvu; omega
    · have h10 := deg_L2_le_of_mem_L3 L hsize hlin hcov (hWcov v hvu)
      have hle := card_sdiff_le_self (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N)
      omega
  · intro B hB hBne
    have hBsub : B ⊆ insert u I := fun v hv => by
      have hvT : v ∈ Top := hB hv
      by_cases hvu : v = u
      · exact hvu ▸ Finset.mem_insert_self u I
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvu, hvT⟩)
    exact forest_of_indep_plus_center
      (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2)
      I hI_indep u hBsub hBne

private lemma exists_block_avoiding_pt (L : Finset (Finset (Fin 13)))
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    {S : Finset (Finset (Fin 13))} (hSL : S ⊆ L)
    (hdisj : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    (hbig : 11 ≤ (S.biUnion id).card) (p : Fin 13) :
    ∃ B ∈ S, p ∉ B := by
  have hS3 : 3 ≤ S.card := by
    have hle : (S.biUnion id).card ≤ ∑ B ∈ S, B.card := Finset.card_biUnion_le
    have hsum : ∑ B ∈ S, B.card ≤ 5 * S.card := by
      calc ∑ B ∈ S, B.card ≤ ∑ _B ∈ S, 5 := Finset.sum_le_sum fun B hB => hle5 B (hSL hB)
        _ = 5 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hne : (S.filter fun B => p ∉ B).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ B ∈ S, p ∈ B := fun B hB => by
      by_contra hnp
      have : B ∈ S.filter (fun B => p ∉ B) := Finset.mem_filter.mpr ⟨hB, hnp⟩
      rw [hemp] at this; exact Finset.notMem_empty B this
    obtain ⟨A, hAS, B, hBS, hAB⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    exact Finset.disjoint_left.mp (hdisj A hAS B hBS hAB) (hall A hAS) (hall B hBS)
  obtain ⟨B, hBf⟩ := hne
  exact ⟨B, (Finset.mem_filter.mp hBf).1, (Finset.mem_filter.mp hBf).2⟩

private lemma card_insert_le_3 (a b c : Fin 13) : ({a, b, c} : Finset (Fin 13)).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans (by have := Finset.card_le_two (a := b) (b := c); omega)

private lemma card_insert_le_4 (a b c d : Fin 13) : ({a, b, c, d} : Finset (Fin 13)).card ≤ 4 :=
  (Finset.card_insert_le _ _).trans (by have := card_insert_le_3 b c d; omega)

private lemma card_insert_le_5 (a b c d e : Fin 13) : ({a, b, c, d, e} : Finset (Fin 13)).card ≤ 5 :=
  (Finset.card_insert_le _ _).trans (by have := card_insert_le_4 b c d e; omega)

/-- Full `k = 3` analytic closure on `12 ≤ |W|` (`max|b| ≤ 5`)! -/
private lemma color_of_three_Ia (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (u : Fin 13)
    (hW12eq : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (hu_notW : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hWcov : ∀ v : Fin 13, v ≠ u → v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (pc3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 3)
    (hpc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → pc3 A ≠ pc3 B)
    (hR0_P : ((L.filter fun b => 3 ≤ b.card).biUnion id \ colSpan pc3 0).card ≤ 1)
    (hR1_P : ((L.filter fun b => 3 ≤ b.card).biUnion id \ colSpan pc3 1).card ≤ 1)
    (hP2_full : colSpan pc3 2 = (L.filter fun b => 3 ≤ b.card).biUnion id)
    (h01_full : colSpan pc3 0 = (L.filter fun b => 3 ≤ b.card).biUnion id ∧
      colSpan pc3 1 = (L.filter fun b => 3 ≤ b.card).biUnion id) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let W := L3.biUnion id
  let P : Fin 3 → Finset (Fin 13) := colSpan pc3
  change W.card = 12 at hW12eq
  change u ∉ W at hu_notW
  change ∀ v : Fin 13, v ≠ u → v ∈ W at hWcov
  change (W \ P 0).card ≤ 1 at hR0_P
  change (W \ P 1).card ≤ 1 at hR1_P
  have hPsub : ∀ c, P c ⊆ W := fun c x hx => by
    obtain ⟨_, A, _, hxA⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨A.1, A.2, hxA⟩
  have hP0_11 : 11 ≤ (P 0).card := by have := card_sdiff_eq_sub_of_subset (hPsub 0); omega
  have hP1_11 : 11 ≤ (P 1).card := by have := card_sdiff_eq_sub_of_subset (hPsub 1); omega
  have hblk_avoid : ∀ (c : Fin 3) (h11 : 11 ≤ (P c).card) (p : Fin 13),
      ∃ B : ↑L3, pc3 B = c ∧ p ∉ B.1 := by
    intro c h11 p
    let Sc : Finset (Finset (Fin 13)) := (L3.attach.filter fun A => pc3 A = c).image Subtype.val
    have hScL : Sc ⊆ L := fun B hB => by
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hB
      exact (Finset.mem_filter.mp A.2).1
    have hSc_disj : ∀ A ∈ Sc, ∀ B ∈ Sc, A ≠ B → Disjoint A B := by
      intro A hA B hB hne
      obtain ⟨A', hA'f, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨B', hB'f, rfl⟩ := Finset.mem_image.mp hB
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne_int
      exact hpc3 A' B' (fun h => hne (congrArg Subtype.val h)) (Finset.nonempty_iff_ne_empty.mpr hne_int)
        ((Finset.mem_filter.mp hA'f).2.trans (Finset.mem_filter.mp hB'f).2.symm)
    have hSc_biU : Sc.biUnion id = P c := by
      ext x; simp only [Sc, P, colSpan, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_attach, true_and, Finset.mem_univ, id_eq]
      constructor
      · rintro ⟨_, ⟨A, hA, rfl⟩, hxA⟩; exact ⟨A, hA, hxA⟩
      · rintro ⟨A, hA, hxA⟩; exact ⟨A.1, ⟨A, hA, rfl⟩, hxA⟩
    obtain ⟨B, hBSc, hpB⟩ := exists_block_avoiding_pt L hle5 hScL hSc_disj (hSc_biU.symm ▸ h11) p
    obtain ⟨B', hB'f, rfl⟩ := Finset.mem_image.mp hBSc
    exact ⟨B', (Finset.mem_filter.mp hB'f).2, hpB⟩
  have hdeg8_of : ∀ (i j : Fin 3), i ≠ j → ∀ w, w ∈ P i → w ∈ P j →
      (L.filter fun e => e.card = 2 ∧ w ∈ e).card ≤ 8 := by
    intro i j hij w hwi hwj
    obtain ⟨_, A, hAc, hwA⟩ := Finset.mem_filter.mp hwi
    obtain ⟨_, B, hBc, hwB⟩ := Finset.mem_filter.mp hwj
    have hAB : A.1 ≠ B.1 := fun h => hij (hAc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hBc))
    exact deg_L2_le_of_two_L3 L hsize hlin hcov A.2 B.2 hAB hwA hwB
  have hdeg6_of : ∀ w, w ∈ P 0 → w ∈ P 1 → w ∈ P 2 →
      (L.filter fun e => e.card = 2 ∧ w ∈ e).card ≤ 6 := by
    intro w hw0 hw1 hw2
    obtain ⟨_, A, hAc, hwA⟩ := Finset.mem_filter.mp hw0
    obtain ⟨_, B, hBc, hwB⟩ := Finset.mem_filter.mp hw1
    obtain ⟨_, C, hCc, hwC⟩ := Finset.mem_filter.mp hw2
    have hAB : A.1 ≠ B.1 := fun h => absurd (hAc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hBc)) (by decide)
    have hAC : A.1 ≠ C.1 := fun h => absurd (hAc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hCc)) (by decide)
    have hBC : B.1 ≠ C.1 := fun h => absurd (hBc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hCc)) (by decide)
    exact deg_L2_le_of_three_L3 L hsize hlin hcov A.2 B.2 C.2 hAB hAC hBC hwA hwB hwC
  have hdisj_same : ∀ (A B : ↑L3), A ≠ B → pc3 A = pc3 B → Disjoint A.1 B.1 := by
    intro A B hne hc; rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra h; exact hpc3 A B hne (Finset.nonempty_iff_ne_empty.mpr h) hc
  change P 2 = W at hP2_full
  change P 0 = W ∧ P 1 = W at h01_full
  obtain ⟨B0, hB0c, _⟩ := hblk_avoid 0 hP0_11 u
  obtain ⟨B1, hB1c, _⟩ := hblk_avoid 1 hP1_11 u
  obtain ⟨B2, hB2c, _⟩ := hblk_avoid 2 (by rw [hP2_full, hW12eq]; omega) u
  have hB0_3 : 3 ≤ B0.1.card := (Finset.mem_filter.mp B0.2).2
  have hB1_3 : 3 ≤ B1.1.card := (Finset.mem_filter.mp B1.2).2
  have hB2_3 : 3 ≤ B2.1.card := (Finset.mem_filter.mp B2.2).2
  have hB0W : B0.1 ⊆ W := Finset.subset_biUnion_of_mem id B0.2
  have hB1W : B1.1 ⊆ W := Finset.subset_biUnion_of_mem id B1.2
  have hB2W : B2.1 ⊆ W := Finset.subset_biUnion_of_mem id B2.2
  have hWB0_7 : 7 ≤ (W \ B0.1).card := by
    rw [card_sdiff_eq_sub_of_subset hB0W]; have := hle5 B0.1 (Finset.mem_filter.mp B0.2).1; omega
  have hWB1_7 : 7 ≤ (W \ B1.1).card := by
    rw [card_sdiff_eq_sub_of_subset hB1W]; have := hle5 B1.1 (Finset.mem_filter.mp B1.2).1; omega
  have hWB2_7 : 7 ≤ (W \ B2.1).card := by
    rw [card_sdiff_eq_sub_of_subset hB2W]; have := hle5 B2.1 (Finset.mem_filter.mp B2.2).1; omega
  obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < B0.1.card)
  obtain ⟨w1, hw1, hw1_0⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({w0} : Finset (Fin 13))) (t := B1.1) (by simp; omega)
  obtain ⟨w2, hw2, hw2_01⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({w0, w1} : Finset (Fin 13))) (t := B2.1)
    (by have := Finset.card_le_two (a := w0) (b := w1); omega)
  obtain ⟨w3, hw3, hw3_f⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({w0, w1, w2} : Finset (Fin 13))) (t := W \ B0.1)
    (by have := card_insert_le_3 w0 w1 w2; omega)
  obtain ⟨w4, hw4, hw4_f⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({w0, w1, w2, w3} : Finset (Fin 13))) (t := W \ B1.1)
    (by have := card_insert_le_4 w0 w1 w2 w3; omega)
  obtain ⟨w5, hw5, hw5_f⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({w0, w1, w2, w3, w4} : Finset (Fin 13))) (t := W \ B2.1)
    (by have := card_insert_le_5 w0 w1 w2 w3 w4; omega)
  let ws : Fin 6 → Fin 13 := fun j =>
    match j.1 with | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3 | 4 => w4 | _ => w5
  have hwsW : ∀ j : Fin 6, ws j ∈ W := by
    rintro ⟨j, hj⟩; interval_cases j
    · exact hB0W hw0
    · exact hB1W hw1
    · exact hB2W hw2
    · exact (Finset.mem_sdiff.mp hw3).1
    · exact (Finset.mem_sdiff.mp hw4).1
    · exact (Finset.mem_sdiff.mp hw5).1
  have hws_inj : Function.Injective ws := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw1_0 hw2_01 hw3_f hw4_f hw5_f
    interval_cases a <;> interval_cases b <;> simp only [ws] at h <;>
      first
      | rfl
      | exact absurd h hw1_0 | exact absurd h hw1_0.symm
      | exact absurd h hw2_01.1 | exact absurd h hw2_01.1.symm
      | exact absurd h hw2_01.2 | exact absurd h hw2_01.2.symm
      | exact absurd h hw3_f.1 | exact absurd h hw3_f.1.symm
      | exact absurd h hw3_f.2.1 | exact absurd h hw3_f.2.1.symm
      | exact absurd h hw3_f.2.2 | exact absurd h hw3_f.2.2.symm
      | exact absurd h hw4_f.1 | exact absurd h hw4_f.1.symm
      | exact absurd h hw4_f.2.1 | exact absurd h hw4_f.2.1.symm
      | exact absurd h hw4_f.2.2.1 | exact absurd h hw4_f.2.2.1.symm
      | exact absurd h hw4_f.2.2.2 | exact absurd h hw4_f.2.2.2.symm
      | exact absurd h hw5_f.1 | exact absurd h hw5_f.1.symm
      | exact absurd h hw5_f.2.1 | exact absurd h hw5_f.2.1.symm
      | exact absurd h hw5_f.2.2.1 | exact absurd h hw5_f.2.2.1.symm
      | exact absurd h hw5_f.2.2.2.1 | exact absurd h hw5_f.2.2.2.1.symm
      | exact absurd h hw5_f.2.2.2.2 | exact absurd h hw5_f.2.2.2.2.symm
  let c6 : ↑L3 → Fin 6 := fun A =>
    if A = B0 then 3 else if A = B1 then 4 else if A = B2 then 5
    else ⟨(pc3 A).1, by have := (pc3 A).2; omega⟩
  have hc6 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B := by
    intro A B hne hm; dsimp only [c6]
    split_ifs <;> first
      | (subst_vars; exact absurd rfl hne)
      | decide
      | (intro h; have hv := congrArg Fin.val h; dsimp at hv; have := (pc3 A).2; have := (pc3 B).2; omega)
      | (intro h; exact hpc3 A B hne hm (Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) h)))
  let N : Fin 6 → Finset (Finset (Fin 13)) := fun j => {{u, ws j}}
  have hNsub : ∀ j, ∀ e ∈ N j, e ∈ L ∧ e.card = 2 := by
    intro j e he; rw [Finset.mem_singleton.mp he]
    exact Finset.mem_filter.mp (pair_mem_L2_of_cone L hsize hcov (fun h => hu_notW (by rw [h]; exact hwsW j)) hu_notW)
  have hNmatch : ∀ j, ∀ e₁ ∈ N j, ∀ e₂ ∈ N j, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro j e₁ h₁ e₂ h₂ hne; exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
  have hNdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (N j₁) (N j₂) := by
    intro j₁ j₂ hne; simp only [N, Finset.disjoint_singleton]
    exact pair_ne_of_ne_right (fun h => hu_notW (by rw [h]; exact hwsW j₁)) (fun h => hne (hws_inj h))
  have hNL3 : ∀ (A : ↑L3) (e : Finset (Fin 13)), e ∈ N (c6 A) → Disjoint A.1 e := by
    intro A e he; rw [Finset.mem_singleton.mp he, Finset.disjoint_right]
    intro z hz hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1, A.2, hzA⟩)
    · dsimp only [c6] at hzA
      split_ifs at hzA with h1 h2 h3
      · subst h1; exact (Finset.mem_sdiff.mp hw3).2 hzA
      · subst h2; exact (Finset.mem_sdiff.mp hw4).2 hzA
      · subst h3; exact (Finset.mem_sdiff.mp hw5).2 hzA
      · have hlt3 := (pc3 A).2
        have h3 : (pc3 A).1 = 0 ∨ (pc3 A).1 = 1 ∨ (pc3 A).1 = 2 := by omega
        rcases h3 with h0 | h1' | h2'
        · have hws0 : ws ⟨(pc3 A).1, by omega⟩ = w0 := by dsimp only [ws]; rw [h0]; rfl
          rw [hws0] at hzA
          exact Finset.disjoint_left.mp (hdisj_same A B0 h1 (by rw [hB0c]; exact Fin.ext h0)) hzA hw0
        · have hws1 : ws ⟨(pc3 A).1, by omega⟩ = w1 := by dsimp only [ws]; rw [h1']; rfl
          rw [hws1] at hzA
          exact Finset.disjoint_left.mp (hdisj_same A B1 h2 (by rw [hB1c]; exact Fin.ext h1')) hzA hw1
        · have hws2 : ws ⟨(pc3 A).1, by omega⟩ = w2 := by dsimp only [ws]; rw [h2']; rfl
          rw [hws2] at hzA
          exact Finset.disjoint_left.mp (hdisj_same A B2 h3 (by rw [hB2c]; exact Fin.ext h2')) hzA hw2
  have hu_rem : ((L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N).card ≤ 6 := by
    rw [card_removed_eq N u hNsub hNmatch hNdisj]
    have h12 := deg_L2_le_twelve L hsize hlin hcov u
    have h6 : (Finset.univ.filter fun j : Fin 6 => ∃ e ∈ N j, u ∈ e).card = 6 := by
      have : (Finset.univ.filter fun j : Fin 6 => ∃ e ∈ N j, u ∈ e) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨{u, ws j}, Finset.mem_singleton_self _, Finset.mem_insert_self _ _⟩
      rw [this, Finset.card_univ, Fintype.card_fin]
    omega
  refine E19H4CorePort.color_of_match_absorb_fournier L L (Finset.Subset.refl L) hsize 6 c6 N
    hc6 hNmatch hNL3 ?_ ?_
  · intro v
    by_cases hvu : v = u
    · subst hvu; omega
    · have hvW := hWcov v hvu
      have h6 := hdeg6_of v (h01_full.1.symm ▸ hvW) (h01_full.2.symm ▸ hvW) (hP2_full.symm ▸ hvW)
      have hle := card_sdiff_le_self (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N)
      omega
  · intro B hB hBne
    obtain ⟨v, hvB⟩ := hBne
    have hv_eq := (Finset.mem_filter.mp (hB hvB)).2
    by_cases hvu : v = u
    · subst hvu; omega
    · have hvW := hWcov v hvu
      have h6 := hdeg6_of v (h01_full.1.symm ▸ hvW) (h01_full.2.symm ▸ hvW) (hP2_full.symm ▸ hvW)
      have hle := card_sdiff_le_self (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N)
      omega

private lemma color_of_three_Ib (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (u : Fin 13)
    (hW12eq : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (hu_notW : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hWcov : ∀ v : Fin 13, v ≠ u → v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (pc3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 3)
    (hpc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → pc3 A ≠ pc3 B)
    (hR0_P : ((L.filter fun b => 3 ≤ b.card).biUnion id \ colSpan pc3 0).card ≤ 1)
    (hR1_P : ((L.filter fun b => 3 ≤ b.card).biUnion id \ colSpan pc3 1).card ≤ 1)
    (hP2_full : colSpan pc3 2 = (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hshared : ∃ a ∈ (L.filter fun b => 3 ≤ b.card).biUnion id, a ∉ colSpan pc3 0 ∧ a ∉ colSpan pc3 1) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let W := L3.biUnion id
  let P : Fin 3 → Finset (Fin 13) := colSpan pc3
  change W.card = 12 at hW12eq
  change u ∉ W at hu_notW
  change ∀ v : Fin 13, v ≠ u → v ∈ W at hWcov
  change (W \ P 0).card ≤ 1 at hR0_P
  change (W \ P 1).card ≤ 1 at hR1_P
  have hPsub : ∀ c, P c ⊆ W := fun c x hx => by
    obtain ⟨_, A, _, hxA⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨A.1, A.2, hxA⟩
  have hP0_11 : 11 ≤ (P 0).card := by have := card_sdiff_eq_sub_of_subset (hPsub 0); omega
  have hP1_11 : 11 ≤ (P 1).card := by have := card_sdiff_eq_sub_of_subset (hPsub 1); omega
  have hblk_avoid : ∀ (c : Fin 3) (h11 : 11 ≤ (P c).card) (p : Fin 13),
      ∃ B : ↑L3, pc3 B = c ∧ p ∉ B.1 := by
    intro c h11 p
    let Sc : Finset (Finset (Fin 13)) := (L3.attach.filter fun A => pc3 A = c).image Subtype.val
    have hScL : Sc ⊆ L := fun B hB => by
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hB
      exact (Finset.mem_filter.mp A.2).1
    have hSc_disj : ∀ A ∈ Sc, ∀ B ∈ Sc, A ≠ B → Disjoint A B := by
      intro A hA B hB hne
      obtain ⟨A', hA'f, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨B', hB'f, rfl⟩ := Finset.mem_image.mp hB
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne_int
      exact hpc3 A' B' (fun h => hne (congrArg Subtype.val h)) (Finset.nonempty_iff_ne_empty.mpr hne_int)
        ((Finset.mem_filter.mp hA'f).2.trans (Finset.mem_filter.mp hB'f).2.symm)
    have hSc_biU : Sc.biUnion id = P c := by
      ext x; simp only [Sc, P, colSpan, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_attach, true_and, Finset.mem_univ, id_eq]
      constructor
      · rintro ⟨_, ⟨A, hA, rfl⟩, hxA⟩; exact ⟨A, hA, hxA⟩
      · rintro ⟨A, hA, hxA⟩; exact ⟨A.1, ⟨A, hA, rfl⟩, hxA⟩
    obtain ⟨B, hBSc, hpB⟩ := exists_block_avoiding_pt L hle5 hScL hSc_disj (hSc_biU.symm ▸ h11) p
    obtain ⟨B', hB'f, rfl⟩ := Finset.mem_image.mp hBSc
    exact ⟨B', (Finset.mem_filter.mp hB'f).2, hpB⟩
  have hdeg8_of : ∀ (i j : Fin 3), i ≠ j → ∀ w, w ∈ P i → w ∈ P j →
      (L.filter fun e => e.card = 2 ∧ w ∈ e).card ≤ 8 := by
    intro i j hij w hwi hwj
    obtain ⟨_, A, hAc, hwA⟩ := Finset.mem_filter.mp hwi
    obtain ⟨_, B, hBc, hwB⟩ := Finset.mem_filter.mp hwj
    have hAB : A.1 ≠ B.1 := fun h => hij (hAc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hBc))
    exact deg_L2_le_of_two_L3 L hsize hlin hcov A.2 B.2 hAB hwA hwB
  have hdeg6_of : ∀ w, w ∈ P 0 → w ∈ P 1 → w ∈ P 2 →
      (L.filter fun e => e.card = 2 ∧ w ∈ e).card ≤ 6 := by
    intro w hw0 hw1 hw2
    obtain ⟨_, A, hAc, hwA⟩ := Finset.mem_filter.mp hw0
    obtain ⟨_, B, hBc, hwB⟩ := Finset.mem_filter.mp hw1
    obtain ⟨_, C, hCc, hwC⟩ := Finset.mem_filter.mp hw2
    have hAB : A.1 ≠ B.1 := fun h => absurd (hAc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hBc)) (by decide)
    have hAC : A.1 ≠ C.1 := fun h => absurd (hAc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hCc)) (by decide)
    have hBC : B.1 ≠ C.1 := fun h => absurd (hBc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hCc)) (by decide)
    exact deg_L2_le_of_three_L3 L hsize hlin hcov A.2 B.2 C.2 hAB hAC hBC hwA hwB hwC
  have hdisj_same : ∀ (A B : ↑L3), A ≠ B → pc3 A = pc3 B → Disjoint A.1 B.1 := by
    intro A B hne hc; rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra h; exact hpc3 A B hne (Finset.nonempty_iff_ne_empty.mpr h) hc
  change P 2 = W at hP2_full
  change ∃ a ∈ W, a ∉ P 0 ∧ a ∉ P 1 at hshared
  obtain ⟨a, haW, haP0, haP1⟩ := hshared
  have hP0_eq : P 0 = W.erase a := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; exact Finset.mem_erase.mpr ⟨fun h => haP0 (h ▸ hx), hPsub 0 hx⟩
    · rw [Finset.card_erase_of_mem haW, hW12eq]; omega
  have hP1_eq : P 1 = W.erase a := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; exact Finset.mem_erase.mpr ⟨fun h => haP1 (h ▸ hx), hPsub 1 hx⟩
    · rw [Finset.card_erase_of_mem haW, hW12eq]; omega
  obtain ⟨B0, hB0c, _⟩ := hblk_avoid 0 hP0_11 u
  obtain ⟨B1, hB1c, _⟩ := hblk_avoid 1 hP1_11 u
  have hB0_subP0 : B0.1 ⊆ P 0 := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, B0, hB0c, hx⟩
  have hB1_subP1 : B1.1 ⊆ P 1 := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, B1, hB1c, hx⟩
  have ha_notB0 : a ∉ B0.1 := fun h => haP0 (hB0_subP0 h)
  have ha_notB1 : a ∉ B1.1 := fun h => haP1 (hB1_subP1 h)
  have hB0W : B0.1 ⊆ W := Finset.subset_biUnion_of_mem id B0.2
  have hB1W : B1.1 ⊆ W := Finset.subset_biUnion_of_mem id B1.2
  have hB1_3 : 3 ≤ B1.1.card := (Finset.mem_filter.mp B1.2).2
  have hWB0_7 : 7 ≤ (W \ B0.1).card := by
    rw [card_sdiff_eq_sub_of_subset hB0W]; have := hle5 B0.1 (Finset.mem_filter.mp B0.2).1; omega
  have hWB1_7 : 7 ≤ (W \ B1.1).card := by
    rw [card_sdiff_eq_sub_of_subset hB1W]; have := hle5 B1.1 (Finset.mem_filter.mp B1.2).1; omega
  have hua : u ≠ a := fun h => hu_notW (h ▸ haW)
  let c5 : ↑L3 → Fin 5 := fun A =>
    if A = B0 then 3 else if A = B1 then 4 else ⟨(pc3 A).1, by have := (pc3 A).2; omega⟩
  have hc5 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c5 A ≠ c5 B := by
    intro A B hne hm; dsimp only [c5]
    split_ifs <;> first
      | (subst_vars; exact absurd rfl hne)
      | decide
      | (intro h; have hv := congrArg Fin.val h; dsimp at hv; have := (pc3 A).2; have := (pc3 B).2; omega)
      | (intro h; exact hpc3 A B hne hm (Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h)))
  by_cases ha9 : 9 ≤ (L.filter fun e => e.card = 2 ∧ a ∈ e).card
  · obtain ⟨y3, hy3_WB0, hy3a, hy3L2⟩ :=
      exists_G2_neighbor_in L ha9 (by omega) (Finset.mem_sdiff.mpr ⟨haW, ha_notB0⟩)
    obtain ⟨w3, hw3_WB0, hw3_f⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({a, y3} : Finset (Fin 13))) (t := W \ B0.1) (by have := Finset.card_le_two (a := a) (b := y3); omega)
    obtain ⟨y4, hy4_s, hy4a, hy4L2⟩ :=
      exists_G2_neighbor_avoid L ha9 (S := W \ B1.1) (forb := {y3})
        (by simp; omega) (Finset.mem_sdiff.mpr ⟨haW, ha_notB1⟩) (by simp [hy3a.symm])
    obtain ⟨hy4_WB1, hy4_noty3⟩ := Finset.mem_sdiff.mp hy4_s
    have hy4_ne_y3 : y4 ≠ y3 := fun h => hy4_noty3 (Finset.mem_singleton.mpr h)
    obtain ⟨w4, hw4_WB1, hw4_f⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({a, y4, w3} : Finset (Fin 13))) (t := W \ B1.1) (by have := card_insert_le_3 a y4 w3; omega)
    obtain ⟨w1, hw1_B1, hw1_f⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({w3, w4} : Finset (Fin 13))) (t := B1.1) (by have := Finset.card_le_two (a := w3) (b := w4); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw3_f hw4_f hw1_f
    have hw1_ne_a : w1 ≠ a := fun h => ha_notB1 (h ▸ hw1_B1)
    have huy3 : u ≠ y3 := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hy3_WB0).1)
    have huy4 : u ≠ y4 := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hy4_WB1).1)
    have huw1 : u ≠ w1 := fun h => hu_notW (h ▸ hB1W hw1_B1)
    have huw3 : u ≠ w3 := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hw3_WB0).1)
    have huw4 : u ≠ w4 := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hw4_WB1).1)
    let N : Fin 5 → Finset (Finset (Fin 13)) := fun c =>
      match c.1 with | 0 => {{u, a}} | 1 => {{u, w1}} | 3 => {{a, y3}, {u, w3}} | 4 => {{a, y4}, {u, w4}} | _ => ∅
    have hNsub : ∀ c, ∀ e ∈ N c, e ∈ L ∧ e.card = 2 := by
      rintro ⟨c, hc⟩ e he; interval_cases c
      · rw [Finset.mem_singleton.mp he]; exact Finset.mem_filter.mp (pair_mem_L2_of_cone L hsize hcov hua hu_notW)
      · rw [Finset.mem_singleton.mp he]; exact Finset.mem_filter.mp (pair_mem_L2_of_cone L hsize hcov huw1 hu_notW)
      · simp [N] at he
      · simp only [N, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_filter.mp hy3L2
        · exact Finset.mem_filter.mp (pair_mem_L2_of_cone L hsize hcov huw3 hu_notW)
      · simp only [N, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_filter.mp hy4L2
        · exact Finset.mem_filter.mp (pair_mem_L2_of_cone L hsize hcov huw4 hu_notW)
    have hNmatch : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
      rintro ⟨c, hc⟩ e₁ h₁ e₂ h₂ hne; interval_cases c
      · exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
      · exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
      · simp [N] at h₁
      · simp only [N, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
        rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
        · exact (hne rfl).elim
        · exact disjoint_pairs hua.symm hw3_f.1.symm huy3.symm hw3_f.2.symm
        · exact (disjoint_pairs hua.symm hw3_f.1.symm huy3.symm hw3_f.2.symm).symm
        · exact (hne rfl).elim
      · simp only [N, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
        rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
        · exact (hne rfl).elim
        · exact disjoint_pairs hua.symm hw4_f.1.symm huy4.symm hw4_f.2.1.symm
        · exact (disjoint_pairs hua.symm hw4_f.1.symm huy4.symm hw4_f.2.1.symm).symm
        · exact (hne rfl).elim
    have hNdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂) := by
      intro c₁ c₂ hne
      rw [Finset.disjoint_left]; intro e he1 he2
      have hmem : ∀ c : Fin 5, e ∈ N c →
          (c = 0 ∧ e = {u, a}) ∨ (c = 1 ∧ e = {u, w1}) ∨
          (c = 3 ∧ (e = {a, y3} ∨ e = {u, w3})) ∨ (c = 4 ∧ (e = {a, y4} ∨ e = {u, w4})) := by
        rintro ⟨k, hk⟩ hek; interval_cases k <;> dsimp only [N] at hek
        · exact Or.inl ⟨rfl, Finset.mem_singleton.mp hek⟩
        · exact Or.inr (Or.inl ⟨rfl, Finset.mem_singleton.mp hek⟩)
        · exact absurd hek (Finset.notMem_empty e)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, by simpa only [Finset.mem_insert, Finset.mem_singleton] using hek⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, by simpa only [Finset.mem_insert, Finset.mem_singleton] using hek⟩))
      rcases hmem c₁ he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      rcases hmem c₂ he2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩
      all_goals first
        | exact hne rfl
        | exact pair_ne_of_ne_right hua hw1_ne_a.symm h
        | exact pair_ne_of_ne_right huw1 hw1_ne_a h
        | exact pair_ne_of_notMem_left hua huy3 h
        | exact pair_ne_of_notMem_left hua huy3 h.symm
        | exact pair_ne_of_ne_right hua hw3_f.1.symm h
        | exact pair_ne_of_ne_right huw3 hw3_f.1 h
        | exact pair_ne_of_notMem_left hua huy4 h
        | exact pair_ne_of_notMem_left hua huy4 h.symm
        | exact pair_ne_of_ne_right hua hw4_f.1.symm h
        | exact pair_ne_of_ne_right huw4 hw4_f.1 h
        | exact pair_ne_of_ne_right huw1 hw1_f.1 h
        | exact pair_ne_of_ne_right huw3 hw1_f.1.symm h
        | exact pair_ne_of_ne_right huw1 hw1_f.2 h
        | exact pair_ne_of_ne_right huw4 hw1_f.2.symm h
        | exact pair_ne_of_ne_right hy3a.symm hy4_ne_y3.symm h
        | exact pair_ne_of_ne_right hy4a.symm hy4_ne_y3 h
        | exact pair_ne_of_ne_right huw3 hw4_f.2.2.symm h
        | exact pair_ne_of_ne_right huw4 hw4_f.2.2 h
    have hNL3 : ∀ (A : ↑L3) (e : Finset (Fin 13)), e ∈ N (c5 A) → Disjoint A.1 e := by
      intro A e he
      by_cases hAB0 : A = B0
      · subst hAB0; have h3 : c5 A = 3 := by simp [c5]
        rw [h3] at he
        have hN3 : N 3 = {{a, y3}, {u, w3}} := rfl
        rw [hN3, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · rw [Finset.disjoint_right]; intro z hz hzA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact ha_notB0 hzA
          · exact (Finset.mem_sdiff.mp hy3_WB0).2 hzA
        · rw [Finset.disjoint_right]; intro z hz hzA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hu_notW (hB0W hzA)
          · exact (Finset.mem_sdiff.mp hw3_WB0).2 hzA
      · by_cases hAB1 : A = B1
        · subst hAB1; have h4 : c5 A = 4 := by simp [c5, hAB0]
          rw [h4] at he
          have hN4 : N 4 = {{a, y4}, {u, w4}} := rfl
          rw [hN4, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · rw [Finset.disjoint_right]; intro z hz hzA
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact ha_notB1 hzA
            · exact (Finset.mem_sdiff.mp hy4_WB1).2 hzA
          · rw [Finset.disjoint_right]; intro z hz hzA
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hu_notW (hB1W hzA)
            · exact (Finset.mem_sdiff.mp hw4_WB1).2 hzA
        · have hcA : (c5 A).1 = (pc3 A).1 := by simp [c5, hAB0, hAB1]
          have hlt3 := (pc3 A).2
          interval_cases hv : (pc3 A).1
          · have hN0 : N (c5 A) = {{u, a}} := by dsimp only [N]; rw [hcA]; rfl
            rw [hN0, Finset.mem_singleton] at he; rw [he, Finset.disjoint_right]
            intro z hz hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1, A.2, hzA⟩)
            · exact haP0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, Fin.ext hv, hzA⟩)
          · have hN1 : N (c5 A) = {{u, w1}} := by dsimp only [N]; rw [hcA]; rfl
            rw [hN1, Finset.mem_singleton] at he; rw [he, Finset.disjoint_right]
            intro z hz hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1, A.2, hzA⟩)
            · exact Finset.disjoint_left.mp (hdisj_same A B1 hAB1 (by rw [hB1c]; exact Fin.ext hv)) hzA hw1_B1
          · have hN2 : N (c5 A) = ∅ := by dsimp only [N]; rw [hcA]; rfl
            rw [hN2] at he; simp at he
    have hu_rem : ((L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N).card ≤ 8 := by
      rw [card_removed_eq N u hNsub hNmatch hNdisj]
      have h12 := deg_L2_le_twelve L hsize hlin hcov u
      have hsub : ({(0 : Fin 5), 1, 3, 4} : Finset (Fin 5)) ⊆ Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N c, u ∈ e := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, a}, by simp [N], Finset.mem_insert_self _ _⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, w1}, by simp [N], Finset.mem_insert_self _ _⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, w3}, by simp [N], Finset.mem_insert_self _ _⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, w4}, by simp [N], Finset.mem_insert_self _ _⟩
      have h4 : 4 ≤ (Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N c, u ∈ e).card :=
        (by decide : ({(0 : Fin 5), 1, 3, 4} : Finset (Fin 5)).card = 4) ▸ Finset.card_le_card hsub
      omega
    have ha_rem : ((L.filter fun e => e.card = 2 ∧ a ∈ e) \ Finset.univ.biUnion N).card ≤ 7 := by
      rw [card_removed_eq N a hNsub hNmatch hNdisj]
      have h10 := deg_L2_le_of_mem_L3 L hsize hlin hcov haW
      have hsub : ({(0 : Fin 5), 3, 4} : Finset (Fin 5)) ⊆ Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N c, a ∈ e := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, a}, by simp [N], Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {a, y3}, by simp [N], Finset.mem_insert_self _ _⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {a, y4}, by simp [N], Finset.mem_insert_self _ _⟩
      have h3 : 3 ≤ (Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N c, a ∈ e).card :=
        (by decide : ({(0 : Fin 5), 3, 4} : Finset (Fin 5)).card = 3) ▸ Finset.card_le_card hsub
      omega
    refine E19H4CorePort.color_of_match_absorb_fournier L L (Finset.Subset.refl L) hsize 5 c5 N
      hc5 hNmatch hNL3 ?_ ?_
    · intro v
      by_cases hvu : v = u
      · subst hvu; omega
      · by_cases hva : v = a
        · subst hva; omega
        · have hvW := hWcov v hvu
          have h6 := hdeg6_of v (hP0_eq.symm ▸ Finset.mem_erase.mpr ⟨hva, hvW⟩)
            (hP1_eq.symm ▸ Finset.mem_erase.mpr ⟨hva, hvW⟩) (hP2_full.symm ▸ hvW)
          have hle := card_sdiff_le_self (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N)
          omega
    · intro B hB hBne
      have hBu : B ⊆ {u} := by
        intro v hvB; have hv_eq := (Finset.mem_filter.mp (hB hvB)).2
        by_contra hvu; have hvu' : v ≠ u := fun h => hvu (Finset.mem_singleton.mpr h)
        by_cases hva : v = a
        · subst hva; omega
        · have hvW := hWcov v hvu'
          have h6 := hdeg6_of v (hP0_eq.symm ▸ Finset.mem_erase.mpr ⟨hva, hvW⟩)
            (hP1_eq.symm ▸ Finset.mem_erase.mpr ⟨hva, hvW⟩) (hP2_full.symm ▸ hvW)
          have hle := card_sdiff_le_self (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N)
          omega
      exact forest_of_sub_singleton (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2) hBu hBne
  · have ha8 : (L.filter fun e => e.card = 2 ∧ a ∈ e).card ≤ 8 := by omega
    obtain ⟨w1, hw1_B1⟩ := Finset.card_pos.mp (by omega : 0 < B1.1.card)
    obtain ⟨w3, hw3_WB0, hw3_f⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({a, w1} : Finset (Fin 13))) (t := W \ B0.1) (by have := Finset.card_le_two (a := a) (b := w1); omega)
    obtain ⟨w4, hw4_WB1, hw4_f⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({a, w1, w3} : Finset (Fin 13))) (t := W \ B1.1) (by have := card_insert_le_3 a w1 w3; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw3_f hw4_f
    have hw1_ne_a : w1 ≠ a := fun h => ha_notB1 (h ▸ hw1_B1)
    have huw1 : u ≠ w1 := fun h => hu_notW (h ▸ hB1W hw1_B1)
    have huw3 : u ≠ w3 := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hw3_WB0).1)
    have huw4 : u ≠ w4 := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hw4_WB1).1)
    let N : Fin 5 → Finset (Finset (Fin 13)) := fun c =>
      match c.1 with | 0 => {{u, a}} | 1 => {{u, w1}} | 3 => {{u, w3}} | 4 => {{u, w4}} | _ => ∅
    have hNsub : ∀ c, ∀ e ∈ N c, e ∈ L ∧ e.card = 2 := by
      rintro ⟨c, hc⟩ e he; interval_cases c
      · rw [Finset.mem_singleton.mp he]; exact Finset.mem_filter.mp (pair_mem_L2_of_cone L hsize hcov hua hu_notW)
      · rw [Finset.mem_singleton.mp he]; exact Finset.mem_filter.mp (pair_mem_L2_of_cone L hsize hcov huw1 hu_notW)
      · simp [N] at he
      · rw [Finset.mem_singleton.mp he]; exact Finset.mem_filter.mp (pair_mem_L2_of_cone L hsize hcov huw3 hu_notW)
      · rw [Finset.mem_singleton.mp he]; exact Finset.mem_filter.mp (pair_mem_L2_of_cone L hsize hcov huw4 hu_notW)
    have hNmatch : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
      rintro ⟨c, hc⟩ e₁ h₁ e₂ h₂ hne; interval_cases c <;> dsimp only [N] at h₁ h₂ <;>
        first | exact (Finset.notMem_empty e₁ h₁).elim | exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
    have hNdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂) := by
      intro c₁ c₂ hne
      rw [Finset.disjoint_left]; intro e he1 he2
      have hmem : ∀ c : Fin 5, e ∈ N c →
          (c = 0 ∧ e = {u, a}) ∨ (c = 1 ∧ e = {u, w1}) ∨
          (c = 3 ∧ e = {u, w3}) ∨ (c = 4 ∧ e = {u, w4}) := by
        rintro ⟨k, hk⟩ hek; interval_cases k <;> dsimp only [N] at hek
        · exact Or.inl ⟨rfl, Finset.mem_singleton.mp hek⟩
        · exact Or.inr (Or.inl ⟨rfl, Finset.mem_singleton.mp hek⟩)
        · exact absurd hek (Finset.notMem_empty e)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, Finset.mem_singleton.mp hek⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, Finset.mem_singleton.mp hek⟩))
      rcases hmem c₁ he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hmem c₂ he2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      all_goals first
        | exact hne rfl
        | exact pair_ne_of_ne_right hua hw1_ne_a.symm h
        | exact pair_ne_of_ne_right hua hw3_f.1.symm h
        | exact pair_ne_of_ne_right hua hw4_f.1.symm h
        | exact pair_ne_of_ne_right huw1 hw1_ne_a h
        | exact pair_ne_of_ne_right huw1 hw3_f.2.symm h
        | exact pair_ne_of_ne_right huw1 hw4_f.2.1.symm h
        | exact pair_ne_of_ne_right huw3 hw3_f.1 h
        | exact pair_ne_of_ne_right huw3 hw3_f.2 h
        | exact pair_ne_of_ne_right huw3 hw4_f.2.2.symm h
        | exact pair_ne_of_ne_right huw4 hw4_f.1 h
        | exact pair_ne_of_ne_right huw4 hw4_f.2.1 h
        | exact pair_ne_of_ne_right huw4 hw4_f.2.2 h
    have hNL3 : ∀ (A : ↑L3) (e : Finset (Fin 13)), e ∈ N (c5 A) → Disjoint A.1 e := by
      intro A e he
      by_cases hAB0 : A = B0
      · subst hAB0; have h3 : c5 A = 3 := by simp [c5]
        rw [h3] at he; rw [Finset.mem_singleton.mp he, Finset.disjoint_right]
        intro z hz hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hu_notW (hB0W hzA)
        · exact (Finset.mem_sdiff.mp hw3_WB0).2 hzA
      · by_cases hAB1 : A = B1
        · subst hAB1; have h4 : c5 A = 4 := by simp [c5, hAB0]
          rw [h4] at he; rw [Finset.mem_singleton.mp he, Finset.disjoint_right]
          intro z hz hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hu_notW (hB1W hzA)
          · exact (Finset.mem_sdiff.mp hw4_WB1).2 hzA
        · have hcA : (c5 A).1 = (pc3 A).1 := by simp [c5, hAB0, hAB1]
          have hlt3 := (pc3 A).2
          interval_cases hv : (pc3 A).1
          · have hN0 : N (c5 A) = {{u, a}} := by dsimp only [N]; rw [hcA]; rfl
            rw [hN0, Finset.mem_singleton] at he; rw [he, Finset.disjoint_right]
            intro z hz hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1, A.2, hzA⟩)
            · exact haP0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, Fin.ext hv, hzA⟩)
          · have hN1 : N (c5 A) = {{u, w1}} := by dsimp only [N]; rw [hcA]; rfl
            rw [hN1, Finset.mem_singleton] at he; rw [he, Finset.disjoint_right]
            intro z hz hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1, A.2, hzA⟩)
            · exact Finset.disjoint_left.mp (hdisj_same A B1 hAB1 (by rw [hB1c]; exact Fin.ext hv)) hzA hw1_B1
          · have hN2 : N (c5 A) = ∅ := by dsimp only [N]; rw [hcA]; rfl
            rw [hN2] at he; simp at he
    have hu_rem : ((L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N).card ≤ 8 := by
      rw [card_removed_eq N u hNsub hNmatch hNdisj]
      have h12 := deg_L2_le_twelve L hsize hlin hcov u
      have hsub : ({(0 : Fin 5), 1, 3, 4} : Finset (Fin 5)) ⊆ Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N c, u ∈ e := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, a}, by simp [N], Finset.mem_insert_self _ _⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, w1}, by simp [N], Finset.mem_insert_self _ _⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, w3}, by simp [N], Finset.mem_insert_self _ _⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, w4}, by simp [N], Finset.mem_insert_self _ _⟩
      have h4 : 4 ≤ (Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N c, u ∈ e).card :=
        (by decide : ({(0 : Fin 5), 1, 3, 4} : Finset (Fin 5)).card = 4) ▸ Finset.card_le_card hsub
      omega
    have ha_rem : ((L.filter fun e => e.card = 2 ∧ a ∈ e) \ Finset.univ.biUnion N).card ≤ 7 := by
      rw [card_removed_eq N a hNsub hNmatch hNdisj]
      have h1 : 1 ≤ (Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N c, a ∈ e).card :=
        Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, a}, by simp [N], Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
      omega
    refine E19H4CorePort.color_of_match_absorb_fournier L L (Finset.Subset.refl L) hsize 5 c5 N
      hc5 hNmatch hNL3 ?_ ?_
    · intro v
      by_cases hvu : v = u
      · subst hvu; omega
      · by_cases hva : v = a
        · subst hva; omega
        · have hvW := hWcov v hvu
          have h6 := hdeg6_of v (hP0_eq.symm ▸ Finset.mem_erase.mpr ⟨hva, hvW⟩)
            (hP1_eq.symm ▸ Finset.mem_erase.mpr ⟨hva, hvW⟩) (hP2_full.symm ▸ hvW)
          have hle := card_sdiff_le_self (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N)
          omega
    · intro B hB hBne
      have hBu : B ⊆ {u} := by
        intro v hvB; have hv_eq := (Finset.mem_filter.mp (hB hvB)).2
        by_contra hvu; have hvu' : v ≠ u := fun h => hvu (Finset.mem_singleton.mpr h)
        by_cases hva : v = a
        · subst hva; omega
        · have hvW := hWcov v hvu'
          have h6 := hdeg6_of v (hP0_eq.symm ▸ Finset.mem_erase.mpr ⟨hva, hvW⟩)
            (hP1_eq.symm ▸ Finset.mem_erase.mpr ⟨hva, hvW⟩) (hP2_full.symm ▸ hvW)
          have hle := card_sdiff_le_self (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N)
          omega
      exact forest_of_sub_singleton (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2) hBu hBne

private lemma color_of_three_Ic (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (u : Fin 13)
    (hW12eq : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (hu_notW : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hWcov : ∀ v : Fin 13, v ≠ u → v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (pc3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 3)
    (hpc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → pc3 A ≠ pc3 B)
    (hR0_P : ((L.filter fun b => 3 ≤ b.card).biUnion id \ colSpan pc3 0).card ≤ 1)
    (hR1_P : ((L.filter fun b => 3 ≤ b.card).biUnion id \ colSpan pc3 1).card ≤ 1)
    (hP2_full : colSpan pc3 2 = (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hshared : ¬ ∃ a ∈ (L.filter fun b => 3 ≤ b.card).biUnion id, a ∉ colSpan pc3 0 ∧ a ∉ colSpan pc3 1) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let W := L3.biUnion id
  let P : Fin 3 → Finset (Fin 13) := colSpan pc3
  change W.card = 12 at hW12eq
  change u ∉ W at hu_notW
  change ∀ v : Fin 13, v ≠ u → v ∈ W at hWcov
  change (W \ P 0).card ≤ 1 at hR0_P
  change (W \ P 1).card ≤ 1 at hR1_P
  have hPsub : ∀ c, P c ⊆ W := fun c x hx => by
    obtain ⟨_, A, _, hxA⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨A.1, A.2, hxA⟩
  have hP0_11 : 11 ≤ (P 0).card := by have := card_sdiff_eq_sub_of_subset (hPsub 0); omega
  have hP1_11 : 11 ≤ (P 1).card := by have := card_sdiff_eq_sub_of_subset (hPsub 1); omega
  have hblk_avoid : ∀ (c : Fin 3) (h11 : 11 ≤ (P c).card) (p : Fin 13),
      ∃ B : ↑L3, pc3 B = c ∧ p ∉ B.1 := by
    intro c h11 p
    let Sc : Finset (Finset (Fin 13)) := (L3.attach.filter fun A => pc3 A = c).image Subtype.val
    have hScL : Sc ⊆ L := fun B hB => by
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hB
      exact (Finset.mem_filter.mp A.2).1
    have hSc_disj : ∀ A ∈ Sc, ∀ B ∈ Sc, A ≠ B → Disjoint A B := by
      intro A hA B hB hne
      obtain ⟨A', hA'f, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨B', hB'f, rfl⟩ := Finset.mem_image.mp hB
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne_int
      exact hpc3 A' B' (fun h => hne (congrArg Subtype.val h)) (Finset.nonempty_iff_ne_empty.mpr hne_int)
        ((Finset.mem_filter.mp hA'f).2.trans (Finset.mem_filter.mp hB'f).2.symm)
    have hSc_biU : Sc.biUnion id = P c := by
      ext x; simp only [Sc, P, colSpan, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_attach, true_and, Finset.mem_univ, id_eq]
      constructor
      · rintro ⟨_, ⟨A, hA, rfl⟩, hxA⟩; exact ⟨A, hA, hxA⟩
      · rintro ⟨A, hA, hxA⟩; exact ⟨A.1, ⟨A, hA, rfl⟩, hxA⟩
    obtain ⟨B, hBSc, hpB⟩ := exists_block_avoiding_pt L hle5 hScL hSc_disj (hSc_biU.symm ▸ h11) p
    obtain ⟨B', hB'f, rfl⟩ := Finset.mem_image.mp hBSc
    exact ⟨B', (Finset.mem_filter.mp hB'f).2, hpB⟩
  have hdeg8_of : ∀ (i j : Fin 3), i ≠ j → ∀ w, w ∈ P i → w ∈ P j →
      (L.filter fun e => e.card = 2 ∧ w ∈ e).card ≤ 8 := by
    intro i j hij w hwi hwj
    obtain ⟨_, A, hAc, hwA⟩ := Finset.mem_filter.mp hwi
    obtain ⟨_, B, hBc, hwB⟩ := Finset.mem_filter.mp hwj
    have hAB : A.1 ≠ B.1 := fun h => hij (hAc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hBc))
    exact deg_L2_le_of_two_L3 L hsize hlin hcov A.2 B.2 hAB hwA hwB
  have hdeg6_of : ∀ w, w ∈ P 0 → w ∈ P 1 → w ∈ P 2 →
      (L.filter fun e => e.card = 2 ∧ w ∈ e).card ≤ 6 := by
    intro w hw0 hw1 hw2
    obtain ⟨_, A, hAc, hwA⟩ := Finset.mem_filter.mp hw0
    obtain ⟨_, B, hBc, hwB⟩ := Finset.mem_filter.mp hw1
    obtain ⟨_, C, hCc, hwC⟩ := Finset.mem_filter.mp hw2
    have hAB : A.1 ≠ B.1 := fun h => absurd (hAc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hBc)) (by decide)
    have hAC : A.1 ≠ C.1 := fun h => absurd (hAc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hCc)) (by decide)
    have hBC : B.1 ≠ C.1 := fun h => absurd (hBc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hCc)) (by decide)
    exact deg_L2_le_of_three_L3 L hsize hlin hcov A.2 B.2 C.2 hAB hAC hBC hwA hwB hwC
  have hdisj_same : ∀ (A B : ↑L3), A ≠ B → pc3 A = pc3 B → Disjoint A.1 B.1 := by
    intro A B hne hc; rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra h; exact hpc3 A B hne (Finset.nonempty_iff_ne_empty.mpr h) hc
  change P 2 = W at hP2_full
  change ¬ ∃ a ∈ W, a ∉ P 0 ∧ a ∉ P 1 at hshared
  push Not at hshared
  -- Pick target point p1 (the unique element of W \ P 1, or u if empty) so B0 avoids p1, and p0 so B1 avoids p0!
  have hex_p0 : ∃ p0 : Fin 13, ∀ x ∈ W, x ∉ P 0 → x = p0 := by
    by_cases h : (W \ P 0).Nonempty
    · obtain ⟨a, ha⟩ := h
      refine ⟨a, fun x hxW hxP0 => ?_⟩
      by_contra hne
      have := Finset.one_lt_card.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxW, hxP0⟩, a, ha, hne⟩; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      exact ⟨u, fun x hxW hxP0 => absurd (Finset.mem_sdiff.mpr ⟨hxW, hxP0⟩) (h ▸ Finset.notMem_empty x)⟩
  have hex_p1 : ∃ p1 : Fin 13, ∀ x ∈ W, x ∉ P 1 → x = p1 := by
    by_cases h : (W \ P 1).Nonempty
    · obtain ⟨b, hb⟩ := h
      refine ⟨b, fun x hxW hxP1 => ?_⟩
      by_contra hne
      have := Finset.one_lt_card.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxW, hxP1⟩, b, hb, hne⟩; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      exact ⟨u, fun x hxW hxP1 => absurd (Finset.mem_sdiff.mpr ⟨hxW, hxP1⟩) (h ▸ Finset.notMem_empty x)⟩
  obtain ⟨p0, hp0⟩ := hex_p0
  obtain ⟨p1, hp1⟩ := hex_p1
  obtain ⟨B0, hB0c, hp1_notB0⟩ := hblk_avoid 0 hP0_11 p1
  obtain ⟨B1, hB1c, hp0_notB1⟩ := hblk_avoid 1 hP1_11 p0
  have hB0W : B0.1 ⊆ W := Finset.subset_biUnion_of_mem id B0.2
  have hB1W : B1.1 ⊆ W := Finset.subset_biUnion_of_mem id B1.2
  have hB0_3 : 3 ≤ B0.1.card := (Finset.mem_filter.mp B0.2).2
  have hB1_3 : 3 ≤ B1.1.card := (Finset.mem_filter.mp B1.2).2
  have hWB0_7 : 7 ≤ (W \ B0.1).card := by
    rw [card_sdiff_eq_sub_of_subset hB0W]; have := hle5 B0.1 (Finset.mem_filter.mp B0.2).1; omega
  have hWB1_7 : 7 ≤ (W \ B1.1).card := by
    rw [card_sdiff_eq_sub_of_subset hB1W]; have := hle5 B1.1 (Finset.mem_filter.mp B1.2).1; omega
  have hex_w0 : ∃ w0 ∈ W, (w0 ∉ P 0 ∨ w0 ∈ B0.1) ∧ (∀ x ∈ W, x ∉ P 0 → x = w0) ∧ (w0 ≠ p1 ∨ p1 ∈ P 1 ∨ p1 ∉ W) := by
    by_cases h0 : (W \ P 0).Nonempty
    · obtain ⟨a, ha⟩ := h0
      obtain ⟨haW, haP0⟩ := Finset.mem_sdiff.mp ha
      refine ⟨a, haW, Or.inl haP0, fun x hxW hxP0 => (hp0 x hxW hxP0).trans (hp0 a haW haP0).symm, ?_⟩
      by_cases hap1 : a = p1
      · right; left; rw [← hap1]; exact hshared a haW haP0
      · exact Or.inl hap1
    · rw [Finset.not_nonempty_iff_eq_empty] at h0
      obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < B0.1.card)
      refine ⟨w0, hB0W hw0, Or.inr hw0, fun x hxW hxP0 => absurd (Finset.mem_sdiff.mpr ⟨hxW, hxP0⟩) (h0 ▸ Finset.notMem_empty x),
        Or.inl (fun h => hp1_notB0 (h ▸ hw0))⟩
  obtain ⟨w0, hw0W, hw0_ok, hw0_all, hw0_p1⟩ := hex_w0
  have hex_w1 : ∃ w1 ∈ W, w1 ≠ w0 ∧ (w1 ∉ P 1 ∨ w1 ∈ B1.1) ∧ (∀ x ∈ W, x ∉ P 1 → x = w1) := by
    by_cases h1 : (W \ P 1).Nonempty
    · obtain ⟨b, hb⟩ := h1
      obtain ⟨hbW, hbP1⟩ := Finset.mem_sdiff.mp hb
      have hbp1 : b = p1 := hp1 b hbW hbP1
      have hbw0 : b ≠ w0 := by
        rcases hw0_p1 with hne | hp1m | hp1nW
        · exact fun h => hne (h.symm.trans hbp1)
        · exact absurd (hbp1 ▸ hp1m) hbP1
        · exact absurd (hbp1 ▸ hbW) hp1nW
      exact ⟨b, hbW, hbw0, Or.inl hbP1, fun x hxW hxP1 => (hp1 x hxW hxP1).trans hbp1.symm⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at h1
      obtain ⟨w1, hw1, hw1ne⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({w0} : Finset (Fin 13))) (t := B1.1) (by simp; omega)
      exact ⟨w1, hB1W hw1, fun h => hw1ne (Finset.mem_singleton.mpr h), Or.inr hw1,
        fun x hxW hxP1 => absurd (Finset.mem_sdiff.mpr ⟨hxW, hxP1⟩) (h1 ▸ Finset.notMem_empty x)⟩
  obtain ⟨w1, hw1W, hw1_ne_w0, hw1_ok, hw1_all⟩ := hex_w1
  obtain ⟨w3, hw3_WB0, hw3_f⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({w0, w1} : Finset (Fin 13))) (t := W \ B0.1) (by have := Finset.card_le_two (a := w0) (b := w1); omega)
  obtain ⟨w4, hw4_WB1, hw4_f⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({w0, w1, w3} : Finset (Fin 13))) (t := W \ B1.1) (by have := card_insert_le_3 w0 w1 w3; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw3_f hw4_f
  have huw0 : u ≠ w0 := fun h => hu_notW (h ▸ hw0W)
  have huw1 : u ≠ w1 := fun h => hu_notW (h ▸ hw1W)
  have huw3 : u ≠ w3 := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hw3_WB0).1)
  have huw4 : u ≠ w4 := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hw4_WB1).1)
  let c5 : ↑L3 → Fin 5 := fun A =>
    if A = B0 then 3 else if A = B1 then 4 else ⟨(pc3 A).1, by have := (pc3 A).2; omega⟩
  have hc5 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c5 A ≠ c5 B := by
    intro A B hne hm; dsimp only [c5]
    split_ifs <;> first
      | (subst_vars; exact absurd rfl hne)
      | decide
      | (intro h; have hv := congrArg Fin.val h; dsimp at hv; have := (pc3 A).2; have := (pc3 B).2; omega)
      | (intro h; exact hpc3 A B hne hm (Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h)))
  let N : Fin 5 → Finset (Finset (Fin 13)) := fun c =>
    match c.1 with | 0 => {{u, w0}} | 1 => {{u, w1}} | 3 => {{u, w3}} | 4 => {{u, w4}} | _ => ∅
  have hNsub : ∀ c, ∀ e ∈ N c, e ∈ L ∧ e.card = 2 := by
    rintro ⟨c, hc⟩ e he; interval_cases c
    · rw [Finset.mem_singleton.mp he]; exact Finset.mem_filter.mp (pair_mem_L2_of_cone L hsize hcov huw0 hu_notW)
    · rw [Finset.mem_singleton.mp he]; exact Finset.mem_filter.mp (pair_mem_L2_of_cone L hsize hcov huw1 hu_notW)
    · simp [N] at he
    · rw [Finset.mem_singleton.mp he]; exact Finset.mem_filter.mp (pair_mem_L2_of_cone L hsize hcov huw3 hu_notW)
    · rw [Finset.mem_singleton.mp he]; exact Finset.mem_filter.mp (pair_mem_L2_of_cone L hsize hcov huw4 hu_notW)
  have hNmatch : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    rintro ⟨c, hc⟩ e₁ h₁ e₂ h₂ hne; interval_cases c <;> dsimp only [N] at h₁ h₂ <;>
      first | exact (Finset.notMem_empty e₁ h₁).elim | exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
  have hNdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]; intro e he1 he2
    have hmem : ∀ c : Fin 5, e ∈ N c →
        (c = 0 ∧ e = {u, w0}) ∨ (c = 1 ∧ e = {u, w1}) ∨
        (c = 3 ∧ e = {u, w3}) ∨ (c = 4 ∧ e = {u, w4}) := by
      rintro ⟨k, hk⟩ hek; interval_cases k <;> dsimp only [N] at hek
      · exact Or.inl ⟨rfl, Finset.mem_singleton.mp hek⟩
      · exact Or.inr (Or.inl ⟨rfl, Finset.mem_singleton.mp hek⟩)
      · exact absurd hek (Finset.notMem_empty e)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Finset.mem_singleton.mp hek⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, Finset.mem_singleton.mp hek⟩))
    rcases hmem c₁ he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hmem c₂ he2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    all_goals first
      | exact hne rfl
      | exact pair_ne_of_ne_right huw0 hw1_ne_w0.symm h
      | exact pair_ne_of_ne_right huw0 hw3_f.1.symm h
      | exact pair_ne_of_ne_right huw0 hw4_f.1.symm h
      | exact pair_ne_of_ne_right huw1 hw1_ne_w0 h
      | exact pair_ne_of_ne_right huw1 hw3_f.2.symm h
      | exact pair_ne_of_ne_right huw1 hw4_f.2.1.symm h
      | exact pair_ne_of_ne_right huw3 hw3_f.1 h
      | exact pair_ne_of_ne_right huw3 hw3_f.2 h
      | exact pair_ne_of_ne_right huw3 hw4_f.2.2.symm h
      | exact pair_ne_of_ne_right huw4 hw4_f.1 h
      | exact pair_ne_of_ne_right huw4 hw4_f.2.1 h
      | exact pair_ne_of_ne_right huw4 hw4_f.2.2 h
  have hNL3 : ∀ (A : ↑L3) (e : Finset (Fin 13)), e ∈ N (c5 A) → Disjoint A.1 e := by
    intro A e he
    by_cases hAB0 : A = B0
    · subst hAB0; have h3 : c5 A = 3 := by simp [c5]
      rw [h3] at he; rw [Finset.mem_singleton.mp he, Finset.disjoint_right]
      intro z hz hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hu_notW (hB0W hzA)
      · exact (Finset.mem_sdiff.mp hw3_WB0).2 hzA
    · by_cases hAB1 : A = B1
      · subst hAB1; have h4 : c5 A = 4 := by simp [c5, hAB0]
        rw [h4] at he; rw [Finset.mem_singleton.mp he, Finset.disjoint_right]
        intro z hz hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hu_notW (hB1W hzA)
        · exact (Finset.mem_sdiff.mp hw4_WB1).2 hzA
      · have hcA : (c5 A).1 = (pc3 A).1 := by simp [c5, hAB0, hAB1]
        have hlt3 := (pc3 A).2
        interval_cases hv : (pc3 A).1
        · have hN0 : N (c5 A) = {{u, w0}} := by dsimp only [N]; rw [hcA]; rfl
          rw [hN0, Finset.mem_singleton] at he; rw [he, Finset.disjoint_right]
          intro z hz hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1, A.2, hzA⟩)
          · rcases hw0_ok with hnot0 | hw0B0
            · exact hnot0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, Fin.ext hv, hzA⟩)
            · exact Finset.disjoint_left.mp (hdisj_same A B0 hAB0 (by rw [hB0c]; exact Fin.ext hv)) hzA hw0B0
        · have hN1 : N (c5 A) = {{u, w1}} := by dsimp only [N]; rw [hcA]; rfl
          rw [hN1, Finset.mem_singleton] at he; rw [he, Finset.disjoint_right]
          intro z hz hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1, A.2, hzA⟩)
          · rcases hw1_ok with hnot1 | hw1B1
            · exact hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, Fin.ext hv, hzA⟩)
            · exact Finset.disjoint_left.mp (hdisj_same A B1 hAB1 (by rw [hB1c]; exact Fin.ext hv)) hzA hw1B1
        · have hN2 : N (c5 A) = ∅ := by dsimp only [N]; rw [hcA]; rfl
          rw [hN2] at he; simp at he
  have hu_rem : ((L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N).card ≤ 8 := by
    rw [card_removed_eq N u hNsub hNmatch hNdisj]
    have h12 := deg_L2_le_twelve L hsize hlin hcov u
    have hsub : ({(0 : Fin 5), 1, 3, 4} : Finset (Fin 5)) ⊆ Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N c, u ∈ e := by
      intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, w0}, by simp [N], Finset.mem_insert_self _ _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, w1}, by simp [N], Finset.mem_insert_self _ _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, w3}, by simp [N], Finset.mem_insert_self _ _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, w4}, by simp [N], Finset.mem_insert_self _ _⟩
    have h4 : 4 ≤ (Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N c, u ∈ e).card :=
      (by decide : ({(0 : Fin 5), 1, 3, 4} : Finset (Fin 5)).card = 4) ▸ Finset.card_le_card hsub
    omega
  have hw_rem7 : ∀ v : Fin 13, v ≠ u → ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 7 := by
    intro v hvu
    have hvW := hWcov v hvu
    by_cases hv0 : v ∈ P 0
    · by_cases hv1 : v ∈ P 1
      · exact (card_sdiff_le_self _ _).trans ((hdeg6_of v hv0 hv1 (hP2_full.symm ▸ hvW)).trans (by omega))
      · have hveq : v = w1 := hw1_all v hvW hv1
        rw [card_removed_eq N v hNsub hNmatch hNdisj]
        have h8 := hdeg8_of 0 2 (by decide) v hv0 (hP2_full.symm ▸ hvW)
        have h1 : 1 ≤ (Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N c, v ∈ e).card :=
          Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, w1}, by simp [N],
            hveq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
        omega
    · have hveq : v = w0 := hw0_all v hvW hv0
      have hv1 : v ∈ P 1 := hshared v hvW hv0
      rw [card_removed_eq N v hNsub hNmatch hNdisj]
      have h8 := hdeg8_of 1 2 (by decide) v hv1 (hP2_full.symm ▸ hvW)
      have h1 : 1 ≤ (Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N c, v ∈ e).card :=
        Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, w0}, by simp [N],
          hveq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
      omega
  refine E19H4CorePort.color_of_match_absorb_fournier L L (Finset.Subset.refl L) hsize 5 c5 N
    hc5 hNmatch hNL3 ?_ ?_
  · intro v
    by_cases hvu : v = u
    · subst hvu; omega
    · have := hw_rem7 v hvu; omega
  · intro B hB hBne
    have hBu : B ⊆ {u} := by
      intro v hvB; have hv_eq := (Finset.mem_filter.mp (hB hvB)).2
      by_contra hvu; have hvu' : v ≠ u := fun h => hvu (Finset.mem_singleton.mpr h)
      have := hw_rem7 v hvu'; omega
    exact forest_of_sub_singleton (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2) hBu hBne

private lemma color_of_three_IIa (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (u : Fin 13)
    (hW12eq : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (hu_notW : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hWcov : ∀ v : Fin 13, v ≠ u → v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (pc3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 3)
    (hpc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → pc3 A ≠ pc3 B)
    (hR0_P : ((L.filter fun b => 3 ≤ b.card).biUnion id \ colSpan pc3 0).card ≤ 1)
    (hR1_P : ((L.filter fun b => 3 ≤ b.card).biUnion id \ colSpan pc3 1).card ≤ 1)
    (htwo_ab : ∃ a ∈ (L.filter fun b => 3 ≤ b.card).biUnion id \ colSpan pc3 0,
      ∃ b ∈ (L.filter fun b => 3 ≤ b.card).biUnion id \ colSpan pc3 1, a ≠ b) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let W := L3.biUnion id
  let P : Fin 3 → Finset (Fin 13) := colSpan pc3
  change W.card = 12 at hW12eq
  change u ∉ W at hu_notW
  change ∀ v : Fin 13, v ≠ u → v ∈ W at hWcov
  change (W \ P 0).card ≤ 1 at hR0_P
  change (W \ P 1).card ≤ 1 at hR1_P
  have hPsub : ∀ c, P c ⊆ W := fun c x hx => by
    obtain ⟨_, A, _, hxA⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨A.1, A.2, hxA⟩
  have hP0_11 : 11 ≤ (P 0).card := by have := card_sdiff_eq_sub_of_subset (hPsub 0); omega
  have hP1_11 : 11 ≤ (P 1).card := by have := card_sdiff_eq_sub_of_subset (hPsub 1); omega
  have hblk_avoid : ∀ (c : Fin 3) (h11 : 11 ≤ (P c).card) (p : Fin 13),
      ∃ B : ↑L3, pc3 B = c ∧ p ∉ B.1 := by
    intro c h11 p
    let Sc : Finset (Finset (Fin 13)) := (L3.attach.filter fun A => pc3 A = c).image Subtype.val
    have hScL : Sc ⊆ L := fun B hB => by
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hB
      exact (Finset.mem_filter.mp A.2).1
    have hSc_disj : ∀ A ∈ Sc, ∀ B ∈ Sc, A ≠ B → Disjoint A B := by
      intro A hA B hB hne
      obtain ⟨A', hA'f, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨B', hB'f, rfl⟩ := Finset.mem_image.mp hB
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne_int
      exact hpc3 A' B' (fun h => hne (congrArg Subtype.val h)) (Finset.nonempty_iff_ne_empty.mpr hne_int)
        ((Finset.mem_filter.mp hA'f).2.trans (Finset.mem_filter.mp hB'f).2.symm)
    have hSc_biU : Sc.biUnion id = P c := by
      ext x; simp only [Sc, P, colSpan, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_attach, true_and, Finset.mem_univ, id_eq]
      constructor
      · rintro ⟨_, ⟨A, hA, rfl⟩, hxA⟩; exact ⟨A, hA, hxA⟩
      · rintro ⟨A, hA, hxA⟩; exact ⟨A.1, ⟨A, hA, rfl⟩, hxA⟩
    obtain ⟨B, hBSc, hpB⟩ := exists_block_avoiding_pt L hle5 hScL hSc_disj (hSc_biU.symm ▸ h11) p
    obtain ⟨B', hB'f, rfl⟩ := Finset.mem_image.mp hBSc
    exact ⟨B', (Finset.mem_filter.mp hB'f).2, hpB⟩
  have hdeg8_of : ∀ (i j : Fin 3), i ≠ j → ∀ w, w ∈ P i → w ∈ P j →
      (L.filter fun e => e.card = 2 ∧ w ∈ e).card ≤ 8 := by
    intro i j hij w hwi hwj
    obtain ⟨_, A, hAc, hwA⟩ := Finset.mem_filter.mp hwi
    obtain ⟨_, B, hBc, hwB⟩ := Finset.mem_filter.mp hwj
    have hAB : A.1 ≠ B.1 := fun h => hij (hAc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hBc))
    exact deg_L2_le_of_two_L3 L hsize hlin hcov A.2 B.2 hAB hwA hwB
  have hdeg6_of : ∀ w, w ∈ P 0 → w ∈ P 1 → w ∈ P 2 →
      (L.filter fun e => e.card = 2 ∧ w ∈ e).card ≤ 6 := by
    intro w hw0 hw1 hw2
    obtain ⟨_, A, hAc, hwA⟩ := Finset.mem_filter.mp hw0
    obtain ⟨_, B, hBc, hwB⟩ := Finset.mem_filter.mp hw1
    obtain ⟨_, C, hCc, hwC⟩ := Finset.mem_filter.mp hw2
    have hAB : A.1 ≠ B.1 := fun h => absurd (hAc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hBc)) (by decide)
    have hAC : A.1 ≠ C.1 := fun h => absurd (hAc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hCc)) (by decide)
    have hBC : B.1 ≠ C.1 := fun h => absurd (hBc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hCc)) (by decide)
    exact deg_L2_le_of_three_L3 L hsize hlin hcov A.2 B.2 C.2 hAB hAC hBC hwA hwB hwC
  have hdisj_same : ∀ (A B : ↑L3), A ≠ B → pc3 A = pc3 B → Disjoint A.1 B.1 := by
    intro A B hne hc; rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra h; exact hpc3 A B hne (Finset.nonempty_iff_ne_empty.mpr h) hc
  change ∃ a ∈ W \ P 0, ∃ b ∈ W \ P 1, a ≠ b at htwo_ab
  obtain ⟨a, ha_sd, b, hb_sd, hab⟩ := htwo_ab
  obtain ⟨haW, haP0⟩ := Finset.mem_sdiff.mp ha_sd
  obtain ⟨hbW, hbP1⟩ := Finset.mem_sdiff.mp hb_sd
  have hall0 : ∀ x ∈ W, x ∉ P 0 → x = a := fun x hxW hxP0 => by
    by_contra hne
    have := Finset.one_lt_card.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxW, hxP0⟩, a, ha_sd, hne⟩; omega
  have hall1 : ∀ x ∈ W, x ∉ P 1 → x = b := fun x hxW hxP1 => by
    by_contra hne
    have := Finset.one_lt_card.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxW, hxP1⟩, b, hb_sd, hne⟩; omega
  obtain ⟨B0, hB0c, hb_notB0⟩ := hblk_avoid 0 hP0_11 b
  have hB0_subP0 : B0.1 ⊆ P 0 := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, B0, hB0c, hx⟩
  have ha_notB0 : a ∉ B0.1 := fun h => haP0 (hB0_subP0 h)
  have hB0W : B0.1 ⊆ W := Finset.subset_biUnion_of_mem id B0.2
  have hWB0_7 : 7 ≤ (W \ B0.1).card := by
    rw [card_sdiff_eq_sub_of_subset hB0W]; have := hle5 B0.1 (Finset.mem_filter.mp B0.2).1; omega
  have hua : u ≠ a := fun h => hu_notW (h ▸ haW)
  have hub : u ≠ b := fun h => hu_notW (h ▸ hbW)
  let c4 : ↑L3 → Fin 4 := fun A => if A = B0 then 3 else ⟨(pc3 A).1, by have := (pc3 A).2; omega⟩
  have hc4 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c4 A ≠ c4 B := by
    intro A B hne hm; dsimp only [c4]
    split_ifs <;> first
      | (subst_vars; exact absurd rfl hne)
      | (intro h; have hv := congrArg Fin.val h; dsimp at hv; have := (pc3 A).2; have := (pc3 B).2; omega)
      | (intro h; exact hpc3 A B hne hm (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)))
  -- Helper to build matching in W \ B0 covering {a | deg≥9} and {b | deg≥9} plus one {u, w3}!
  have hN3_ex : ∃ M3 : Finset (Finset (Fin 13)),
      (∀ e ∈ M3, e ∈ L ∧ e.card = 2 ∧ Disjoint e B0.1) ∧
      (∀ e₁ ∈ M3, ∀ e₂ ∈ M3, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      ({u, a} : Finset (Fin 13)) ∉ M3 ∧ ({u, b} : Finset (Fin 13)) ∉ M3 ∧
      (∃ e ∈ M3, u ∈ e) ∧
      (9 ≤ (L.filter fun e => e.card = 2 ∧ a ∈ e).card → ∃ e ∈ M3, a ∈ e) ∧
      (9 ≤ (L.filter fun e => e.card = 2 ∧ b ∈ e).card → ∃ e ∈ M3, b ∈ e) := by
    by_cases ha9 : 9 ≤ (L.filter fun e => e.card = 2 ∧ a ∈ e).card
    · obtain ⟨ya, hya_s, hya_ne, hyaL2⟩ :=
        exists_G2_neighbor_avoid L ha9 (S := W \ B0.1) (forb := {b}) (by simp; omega)
          (Finset.mem_sdiff.mpr ⟨haW, ha_notB0⟩) (by simp [hab])
      obtain ⟨hya_WB0, hya_neb⟩ := Finset.mem_sdiff.mp hya_s
      have hya_ne_b : ya ≠ b := fun h => hya_neb (Finset.mem_singleton.mpr h)
      have huya : u ≠ ya := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hya_WB0).1)
      by_cases hb9 : 9 ≤ (L.filter fun e => e.card = 2 ∧ b ∈ e).card
      · obtain ⟨yb, hyb_s, hyb_ne, hybL2⟩ :=
          exists_G2_neighbor_avoid L hb9 (S := W \ B0.1) (forb := {a, ya})
            (by have := Finset.card_le_two (a := a) (b := ya); omega)
            (Finset.mem_sdiff.mpr ⟨hbW, hb_notB0⟩) (by simp [hab.symm, hya_ne_b.symm])
        obtain ⟨hyb_WB0, hyb_f⟩ := Finset.mem_sdiff.mp hyb_s
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hyb_f
        have huyb : u ≠ yb := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hyb_WB0).1)
        obtain ⟨w3, hw3_WB0, hw3_f⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := ({a, ya, b, yb} : Finset (Fin 13))) (t := W \ B0.1) (by have := card_insert_le_4 a ya b yb; omega)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw3_f
        have huw3 : u ≠ w3 := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hw3_WB0).1)
        refine ⟨{{a, ya}, {b, yb}, {u, w3}}, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · refine ⟨(Finset.mem_filter.mp hyaL2).1, (Finset.mem_filter.mp hyaL2).2, ?_⟩
            rw [Finset.disjoint_left]; intro z hz hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact ha_notB0 hzB; exact (Finset.mem_sdiff.mp hya_WB0).2 hzB
          · refine ⟨(Finset.mem_filter.mp hybL2).1, (Finset.mem_filter.mp hybL2).2, ?_⟩
            rw [Finset.disjoint_left]; intro z hz hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact hb_notB0 hzB; exact (Finset.mem_sdiff.mp hyb_WB0).2 hzB
          · have hL2 := pair_mem_L2_of_cone L hsize hcov huw3 hu_notW
            refine ⟨(Finset.mem_filter.mp hL2).1, (Finset.mem_filter.mp hL2).2, ?_⟩
            rw [Finset.disjoint_left]; intro z hz hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact hu_notW (hB0W hzB); exact (Finset.mem_sdiff.mp hw3_WB0).2 hzB
        · intro e₁ h₁ e₂ h₂ hne; simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
          rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
          · exact (hne rfl).elim
          · exact disjoint_pairs hab hyb_f.1.symm hya_ne_b hyb_f.2.symm
          · exact disjoint_pairs hua.symm hw3_f.1.symm huya.symm hw3_f.2.1.symm
          · exact (disjoint_pairs hab hyb_f.1.symm hya_ne_b hyb_f.2.symm).symm
          · exact (hne rfl).elim
          · exact disjoint_pairs hub.symm hw3_f.2.2.1.symm huyb.symm hw3_f.2.2.2.symm
          · exact (disjoint_pairs hua.symm hw3_f.1.symm huya.symm hw3_f.2.1.symm).symm
          · exact (disjoint_pairs hub.symm hw3_f.2.2.1.symm huyb.symm hw3_f.2.2.2.symm).symm
          · exact (hne rfl).elim
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨pair_ne_of_notMem_left hua huya, pair_ne_of_notMem_left hub huyb, pair_ne_of_ne_right hua hw3_f.1.symm⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨pair_ne_of_notMem_left hua huya, pair_ne_of_notMem_left hub huyb, pair_ne_of_ne_right hub hw3_f.2.2.1.symm⟩
        · exact ⟨{u, w3}, by simp, Finset.mem_insert_self _ _⟩
        · intro _; exact ⟨{a, ya}, by simp, Finset.mem_insert_self _ _⟩
        · intro _; exact ⟨{b, yb}, by simp, Finset.mem_insert_self _ _⟩
      · obtain ⟨w3, hw3_WB0, hw3_f⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := ({a, ya, b} : Finset (Fin 13))) (t := W \ B0.1) (by have := card_insert_le_3 a ya b; omega)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw3_f
        have huw3 : u ≠ w3 := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hw3_WB0).1)
        refine ⟨{{a, ya}, {u, w3}}, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h hb9⟩
        · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · refine ⟨(Finset.mem_filter.mp hyaL2).1, (Finset.mem_filter.mp hyaL2).2, ?_⟩
            rw [Finset.disjoint_left]; intro z hz hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact ha_notB0 hzB; exact (Finset.mem_sdiff.mp hya_WB0).2 hzB
          · have hL2 := pair_mem_L2_of_cone L hsize hcov huw3 hu_notW
            refine ⟨(Finset.mem_filter.mp hL2).1, (Finset.mem_filter.mp hL2).2, ?_⟩
            rw [Finset.disjoint_left]; intro z hz hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact hu_notW (hB0W hzB); exact (Finset.mem_sdiff.mp hw3_WB0).2 hzB
        · intro e₁ h₁ e₂ h₂ hne; simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
          rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
          · exact (hne rfl).elim
          · exact disjoint_pairs hua.symm hw3_f.1.symm huya.symm hw3_f.2.1.symm
          · exact (disjoint_pairs hua.symm hw3_f.1.symm huya.symm hw3_f.2.1.symm).symm
          · exact (hne rfl).elim
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨pair_ne_of_notMem_left hua huya, pair_ne_of_ne_right hua hw3_f.1.symm⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨pair_ne_of_notMem_left hua huya, pair_ne_of_ne_right hub hw3_f.2.2.symm⟩
        · exact ⟨{u, w3}, by simp, Finset.mem_insert_self _ _⟩
        · intro _; exact ⟨{a, ya}, by simp, Finset.mem_insert_self _ _⟩
    · by_cases hb9 : 9 ≤ (L.filter fun e => e.card = 2 ∧ b ∈ e).card
      · obtain ⟨yb, hyb_s, hyb_ne, hybL2⟩ :=
          exists_G2_neighbor_avoid L hb9 (S := W \ B0.1) (forb := {a}) (by simp; omega)
            (Finset.mem_sdiff.mpr ⟨hbW, hb_notB0⟩) (by simp [hab.symm])
        obtain ⟨hyb_WB0, _⟩ := Finset.mem_sdiff.mp hyb_s
        have huyb : u ≠ yb := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hyb_WB0).1)
        obtain ⟨w3, hw3_WB0, hw3_f⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := ({a, b, yb} : Finset (Fin 13))) (t := W \ B0.1) (by have := card_insert_le_3 a b yb; omega)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw3_f
        have huw3 : u ≠ w3 := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hw3_WB0).1)
        refine ⟨{{b, yb}, {u, w3}}, ?_, ?_, ?_, ?_, ?_, fun h => absurd h ha9, ?_⟩
        · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · refine ⟨(Finset.mem_filter.mp hybL2).1, (Finset.mem_filter.mp hybL2).2, ?_⟩
            rw [Finset.disjoint_left]; intro z hz hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact hb_notB0 hzB; exact (Finset.mem_sdiff.mp hyb_WB0).2 hzB
          · have hL2 := pair_mem_L2_of_cone L hsize hcov huw3 hu_notW
            refine ⟨(Finset.mem_filter.mp hL2).1, (Finset.mem_filter.mp hL2).2, ?_⟩
            rw [Finset.disjoint_left]; intro z hz hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact hu_notW (hB0W hzB); exact (Finset.mem_sdiff.mp hw3_WB0).2 hzB
        · intro e₁ h₁ e₂ h₂ hne; simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
          rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
          · exact (hne rfl).elim
          · exact disjoint_pairs hub.symm hw3_f.2.1.symm huyb.symm hw3_f.2.2.symm
          · exact (disjoint_pairs hub.symm hw3_f.2.1.symm huyb.symm hw3_f.2.2.symm).symm
          · exact (hne rfl).elim
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨pair_ne_of_notMem_left hub huyb, pair_ne_of_ne_right hua hw3_f.1.symm⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨pair_ne_of_notMem_left hub huyb, pair_ne_of_ne_right hub hw3_f.2.1.symm⟩
        · exact ⟨{u, w3}, by simp, Finset.mem_insert_self _ _⟩
        · intro _; exact ⟨{b, yb}, by simp, Finset.mem_insert_self _ _⟩
      · obtain ⟨w3, hw3_WB0, hw3_f⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := ({a, b} : Finset (Fin 13))) (t := W \ B0.1) (by have := Finset.card_le_two (a := a) (b := b); omega)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw3_f
        have huw3 : u ≠ w3 := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hw3_WB0).1)
        refine ⟨{{u, w3}}, ?_, ?_, ?_, ?_, ?_, fun h => absurd h ha9, fun h => absurd h hb9⟩
        · intro e he; rw [Finset.mem_singleton.mp he]
          have hL2 := pair_mem_L2_of_cone L hsize hcov huw3 hu_notW
          refine ⟨(Finset.mem_filter.mp hL2).1, (Finset.mem_filter.mp hL2).2, ?_⟩
          rw [Finset.disjoint_left]; intro z hz hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exact hu_notW (hB0W hzB); exact (Finset.mem_sdiff.mp hw3_WB0).2 hzB
        · intro e₁ h₁ e₂ h₂ hne; exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
        · simp [pair_ne_of_ne_right hua hw3_f.1.symm]
        · simp [pair_ne_of_ne_right hub hw3_f.2.symm]
        · exact ⟨{u, w3}, Finset.mem_singleton_self _, Finset.mem_insert_self _ _⟩
  obtain ⟨M3, hM3sub, hM3m, huaM3, hubM3, hM3u, hM3a, hM3b⟩ := hN3_ex
  let N : Fin 4 → Finset (Finset (Fin 13)) := fun c =>
    match c.1 with | 0 => {{u, a}} | 1 => {{u, b}} | 3 => M3 | _ => ∅
  have hNsub : ∀ c, ∀ e ∈ N c, e ∈ L ∧ e.card = 2 := by
    rintro ⟨c, hc⟩ e he; interval_cases c
    · rw [Finset.mem_singleton.mp he]; exact Finset.mem_filter.mp (pair_mem_L2_of_cone L hsize hcov hua hu_notW)
    · rw [Finset.mem_singleton.mp he]; exact Finset.mem_filter.mp (pair_mem_L2_of_cone L hsize hcov hub hu_notW)
    · simp [N] at he
    · exact ⟨(hM3sub e he).1, (hM3sub e he).2.1⟩
  have hNmatch : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    rintro ⟨c, hc⟩ e₁ h₁ e₂ h₂ hne; interval_cases c
    · exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
    · exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
    · simp [N] at h₁
    · exact hM3m e₁ h₁ e₂ h₂ hne
  have hNdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]; intro e he1 he2
    have hmem : ∀ c : Fin 4, e ∈ N c →
        (c = 0 ∧ e = {u, a}) ∨ (c = 1 ∧ e = {u, b}) ∨ (c = 3 ∧ e ∈ M3) := by
      rintro ⟨k, hk⟩ hek; interval_cases k <;> dsimp only [N] at hek
      · exact Or.inl ⟨rfl, Finset.mem_singleton.mp hek⟩
      · exact Or.inr (Or.inl ⟨rfl, Finset.mem_singleton.mp hek⟩)
      · exact absurd hek (Finset.notMem_empty e)
      · exact Or.inr (Or.inr ⟨rfl, hek⟩)
    rcases hmem c₁ he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h1⟩ <;>
    rcases hmem c₂ he2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h2⟩
    all_goals first
      | exact hne rfl
      | exact pair_ne_of_ne_right hua hab h
      | exact pair_ne_of_ne_right hub hab.symm h
      | exact huaM3 h2 | exact hubM3 h2
      | exact huaM3 (h ▸ h1) | exact hubM3 (h ▸ h1)
  have hNL3 : ∀ (A : ↑L3) (e : Finset (Fin 13)), e ∈ N (c4 A) → Disjoint A.1 e := by
    intro A e he
    by_cases hAB0 : A = B0
    · subst hAB0; have h3 : c4 A = 3 := by simp [c4]
      rw [h3] at he; exact (hM3sub e he).2.2.symm
    · have hcA : (c4 A).1 = (pc3 A).1 := by simp [c4, hAB0]
      have hlt3 := (pc3 A).2
      interval_cases hv : (pc3 A).1
      · have hN0 : N (c4 A) = {{u, a}} := by dsimp only [N]; rw [hcA]; rfl
        rw [hN0, Finset.mem_singleton] at he; rw [he, Finset.disjoint_right]
        intro z hz hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1, A.2, hzA⟩)
        · exact haP0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, Fin.ext hv, hzA⟩)
      · have hN1 : N (c4 A) = {{u, b}} := by dsimp only [N]; rw [hcA]; rfl
        rw [hN1, Finset.mem_singleton] at he; rw [he, Finset.disjoint_right]
        intro z hz hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1, A.2, hzA⟩)
        · exact hbP1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, Fin.ext hv, hzA⟩)
      · have hN2 : N (c4 A) = ∅ := by dsimp only [N]; rw [hcA]; rfl
        rw [hN2] at he; simp at he
  have hu_rem : ((L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N).card ≤ 9 := by
    rw [card_removed_eq N u hNsub hNmatch hNdisj]
    have h12 := deg_L2_le_twelve L hsize hlin hcov u
    have hsub : ({(0 : Fin 4), 1, 3} : Finset (Fin 4)) ⊆ Finset.univ.filter fun c : Fin 4 => ∃ e ∈ N c, u ∈ e := by
      intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, a}, by simp [N], Finset.mem_insert_self _ _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, b}, by simp [N], Finset.mem_insert_self _ _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM3u⟩
    have h3 : 3 ≤ (Finset.univ.filter fun c : Fin 4 => ∃ e ∈ N c, u ∈ e).card :=
      (by decide : ({(0 : Fin 4), 1, 3} : Finset (Fin 4)).card = 3) ▸ Finset.card_le_card hsub
    omega
  have hw_rem8 : ∀ v : Fin 13, v ≠ u → ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 8 := by
    intro v hvu; have hvW := hWcov v hvu
    by_cases hva : v = a
    · subst hva; rw [card_removed_eq N v hNsub hNmatch hNdisj]
      have h10 := deg_L2_le_of_mem_L3 L hsize hlin hcov haW
      by_cases ha9 : 9 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card
      · have hsub : ({(0 : Fin 4), 3} : Finset (Fin 4)) ⊆ Finset.univ.filter fun c : Fin 4 => ∃ e ∈ N c, v ∈ e := by
          intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, v}, by simp [N], Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM3a ha9⟩
        have h2 : 2 ≤ (Finset.univ.filter fun c : Fin 4 => ∃ e ∈ N c, v ∈ e).card :=
          (by decide : ({(0 : Fin 4), 3} : Finset (Fin 4)).card = 2) ▸ Finset.card_le_card hsub
        omega
      · omega
    · by_cases hvb : v = b
      · subst hvb; rw [card_removed_eq N v hNsub hNmatch hNdisj]
        have h10 := deg_L2_le_of_mem_L3 L hsize hlin hcov hbW
        by_cases hb9 : 9 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card
        · have hsub : ({(1 : Fin 4), 3} : Finset (Fin 4)) ⊆ Finset.univ.filter fun c : Fin 4 => ∃ e ∈ N c, v ∈ e := by
            intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, v}, by simp [N], Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM3b hb9⟩
          have h2 : 2 ≤ (Finset.univ.filter fun c : Fin 4 => ∃ e ∈ N c, v ∈ e).card :=
            (by decide : ({(1 : Fin 4), 3} : Finset (Fin 4)).card = 2) ▸ Finset.card_le_card hsub
          omega
        · omega
      · have hv0 : v ∈ P 0 := by by_contra h; exact hva (hall0 v hvW h)
        have hv1 : v ∈ P 1 := by by_contra h; exact hvb (hall1 v hvW h)
        exact (card_sdiff_le_self _ _).trans (hdeg8_of 0 1 (by decide) v hv0 hv1)
  refine E19H4CorePort.color_of_match_absorb_fournier L L (Finset.Subset.refl L) hsize 4 c4 N
    hc4 hNmatch hNL3 ?_ ?_
  · intro v; by_cases hvu : v = u
    · subst hvu; omega
    · have := hw_rem8 v hvu; omega
  · intro B hB hBne
    have hBu : B ⊆ {u} := by
      intro v hvB; have hv_eq := (Finset.mem_filter.mp (hB hvB)).2
      by_contra hvu; have hvu' : v ≠ u := fun h => hvu (Finset.mem_singleton.mpr h)
      have := hw_rem8 v hvu'; omega
    exact forest_of_sub_singleton (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2) hBu hBne

private lemma color_of_three_IIb (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (u : Fin 13)
    (hW12eq : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (hu_notW : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hWcov : ∀ v : Fin 13, v ≠ u → v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (pc3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 3)
    (hpc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → pc3 A ≠ pc3 B)
    (hR0_P : ((L.filter fun b => 3 ≤ b.card).biUnion id \ colSpan pc3 0).card ≤ 1)
    (hR1_P : ((L.filter fun b => 3 ≤ b.card).biUnion id \ colSpan pc3 1).card ≤ 1)
    (z2 : Fin 13)
    (hz2W : z2 ∈ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hz2P2 : z2 ∉ colSpan pc3 2)
    (htwo_ab : ¬ ∃ a ∈ (L.filter fun b => 3 ≤ b.card).biUnion id \ colSpan pc3 0,
      ∃ b ∈ (L.filter fun b => 3 ≤ b.card).biUnion id \ colSpan pc3 1, a ≠ b) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let W := L3.biUnion id
  let P : Fin 3 → Finset (Fin 13) := colSpan pc3
  change W.card = 12 at hW12eq
  change u ∉ W at hu_notW
  change ∀ v : Fin 13, v ≠ u → v ∈ W at hWcov
  change (W \ P 0).card ≤ 1 at hR0_P
  change (W \ P 1).card ≤ 1 at hR1_P
  have hPsub : ∀ c, P c ⊆ W := fun c x hx => by
    obtain ⟨_, A, _, hxA⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨A.1, A.2, hxA⟩
  have hP0_11 : 11 ≤ (P 0).card := by have := card_sdiff_eq_sub_of_subset (hPsub 0); omega
  have hP1_11 : 11 ≤ (P 1).card := by have := card_sdiff_eq_sub_of_subset (hPsub 1); omega
  have hblk_avoid : ∀ (c : Fin 3) (h11 : 11 ≤ (P c).card) (p : Fin 13),
      ∃ B : ↑L3, pc3 B = c ∧ p ∉ B.1 := by
    intro c h11 p
    let Sc : Finset (Finset (Fin 13)) := (L3.attach.filter fun A => pc3 A = c).image Subtype.val
    have hScL : Sc ⊆ L := fun B hB => by
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hB
      exact (Finset.mem_filter.mp A.2).1
    have hSc_disj : ∀ A ∈ Sc, ∀ B ∈ Sc, A ≠ B → Disjoint A B := by
      intro A hA B hB hne
      obtain ⟨A', hA'f, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨B', hB'f, rfl⟩ := Finset.mem_image.mp hB
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne_int
      exact hpc3 A' B' (fun h => hne (congrArg Subtype.val h)) (Finset.nonempty_iff_ne_empty.mpr hne_int)
        ((Finset.mem_filter.mp hA'f).2.trans (Finset.mem_filter.mp hB'f).2.symm)
    have hSc_biU : Sc.biUnion id = P c := by
      ext x; simp only [Sc, P, colSpan, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_attach, true_and, Finset.mem_univ, id_eq]
      constructor
      · rintro ⟨_, ⟨A, hA, rfl⟩, hxA⟩; exact ⟨A, hA, hxA⟩
      · rintro ⟨A, hA, hxA⟩; exact ⟨A.1, ⟨A, hA, rfl⟩, hxA⟩
    obtain ⟨B, hBSc, hpB⟩ := exists_block_avoiding_pt L hle5 hScL hSc_disj (hSc_biU.symm ▸ h11) p
    obtain ⟨B', hB'f, rfl⟩ := Finset.mem_image.mp hBSc
    exact ⟨B', (Finset.mem_filter.mp hB'f).2, hpB⟩
  have hdeg8_of : ∀ (i j : Fin 3), i ≠ j → ∀ w, w ∈ P i → w ∈ P j →
      (L.filter fun e => e.card = 2 ∧ w ∈ e).card ≤ 8 := by
    intro i j hij w hwi hwj
    obtain ⟨_, A, hAc, hwA⟩ := Finset.mem_filter.mp hwi
    obtain ⟨_, B, hBc, hwB⟩ := Finset.mem_filter.mp hwj
    have hAB : A.1 ≠ B.1 := fun h => hij (hAc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hBc))
    exact deg_L2_le_of_two_L3 L hsize hlin hcov A.2 B.2 hAB hwA hwB
  have hdeg6_of : ∀ w, w ∈ P 0 → w ∈ P 1 → w ∈ P 2 →
      (L.filter fun e => e.card = 2 ∧ w ∈ e).card ≤ 6 := by
    intro w hw0 hw1 hw2
    obtain ⟨_, A, hAc, hwA⟩ := Finset.mem_filter.mp hw0
    obtain ⟨_, B, hBc, hwB⟩ := Finset.mem_filter.mp hw1
    obtain ⟨_, C, hCc, hwC⟩ := Finset.mem_filter.mp hw2
    have hAB : A.1 ≠ B.1 := fun h => absurd (hAc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hBc)) (by decide)
    have hAC : A.1 ≠ C.1 := fun h => absurd (hAc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hCc)) (by decide)
    have hBC : B.1 ≠ C.1 := fun h => absurd (hBc.symm.trans ((congrArg pc3 (Subtype.ext h)).trans hCc)) (by decide)
    exact deg_L2_le_of_three_L3 L hsize hlin hcov A.2 B.2 C.2 hAB hAC hBC hwA hwB hwC
  have hdisj_same : ∀ (A B : ↑L3), A ≠ B → pc3 A = pc3 B → Disjoint A.1 B.1 := by
    intro A B hne hc; rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra h; exact hpc3 A B hne (Finset.nonempty_iff_ne_empty.mpr h) hc
  change z2 ∈ W at hz2W
  change z2 ∉ P 2 at hz2P2
  change ¬ ∃ a ∈ W \ P 0, ∃ b ∈ W \ P 1, a ≠ b at htwo_ab
  push Not at htwo_ab
  -- Swap 0 and 1 if needed so that if any point is outside P 0 ∩ P 1, it is outside P 0!
  have hex_one : ∃ (s0 s1 : Fin 3), s0 ≠ s1 ∧ s0 ≠ 2 ∧ s1 ≠ 2 ∧
      ∃ (a : Fin 13), (∀ x ∈ W, x ∉ P s0 ∩ P s1 → x = a) ∧ (a ∈ W → a ∉ P s0 ∩ P s1 → a ∉ P s0) := by
    by_cases h0 : (W \ P 0).Nonempty
    · obtain ⟨a, ha⟩ := h0
      refine ⟨0, 1, by decide, by decide, by decide, a, fun x hxW hxnot => ?_, fun _ _ => (Finset.mem_sdiff.mp ha).2⟩
      by_cases hx0 : x ∈ P 0
      · have hx1 : x ∉ P 1 := fun h => hxnot (Finset.mem_inter.mpr ⟨hx0, h⟩)
        exact (htwo_ab a ha x (Finset.mem_sdiff.mpr ⟨hxW, hx1⟩)).symm
      · by_contra hne
        have := Finset.one_lt_card.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxW, hx0⟩, a, ha, hne⟩; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at h0
      by_cases h1 : (W \ P 1).Nonempty
      · obtain ⟨b, hb⟩ := h1
        refine ⟨1, 0, by decide, by decide, by decide, b, fun x hxW hxnot => ?_, fun _ _ => (Finset.mem_sdiff.mp hb).2⟩
        have hx0 : x ∈ P 0 := by by_contra h; exact Finset.notMem_empty x (h0 ▸ Finset.mem_sdiff.mpr ⟨hxW, h⟩)
        have hx1 : x ∉ P 1 := fun h => hxnot (Finset.mem_inter.mpr ⟨h, hx0⟩)
        by_contra hne
        have := Finset.one_lt_card.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxW, hx1⟩, b, hb, hne⟩; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at h1
        refine ⟨0, 1, by decide, by decide, by decide, u, fun x hxW hxnot => ?_, fun huW' _ => absurd huW' hu_notW⟩
        have hx0 : x ∈ P 0 := by by_contra h; exact Finset.notMem_empty x (h0 ▸ Finset.mem_sdiff.mpr ⟨hxW, h⟩)
        have hx1 : x ∈ P 1 := by by_contra h; exact Finset.notMem_empty x (h1 ▸ Finset.mem_sdiff.mpr ⟨hxW, h⟩)
        exact absurd (Finset.mem_inter.mpr ⟨hx0, hx1⟩) hxnot
  obtain ⟨s0, s1, hs01, hs02, hs12, a, ha_uniq, ha_notS0⟩ := hex_one
  have hPs0_11 : 11 ≤ (P s0).card := by
    have h0or1 : s0 = 0 ∨ s0 = 1 := by
      fin_cases s0
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hs02
    rcases h0or1 with rfl | rfl; exact hP0_11; exact hP1_11
  obtain ⟨B0, hB0c, _⟩ := hblk_avoid s0 hPs0_11 u
  have hB0_subPs0 : B0.1 ⊆ P s0 := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, B0, hB0c, hx⟩
  have hB0W : B0.1 ⊆ W := Finset.subset_biUnion_of_mem id B0.2
  have hB0_3 : 3 ≤ B0.1.card := (Finset.mem_filter.mp B0.2).2
  have hWB0_7 : 7 ≤ (W \ B0.1).card := by
    rw [card_sdiff_eq_sub_of_subset hB0W]; have := hle5 B0.1 (Finset.mem_filter.mp B0.2).1; omega
  have huz2 : u ≠ z2 := fun h => hu_notW (h ▸ hz2W)
  let c4 : ↑L3 → Fin 4 := fun A => if A = B0 then 3 else ⟨(pc3 A).1, by have := (pc3 A).2; omega⟩
  have hc4 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c4 A ≠ c4 B := by
    intro A B hne hm; dsimp only [c4]
    split_ifs <;> first
      | (subst_vars; exact absurd rfl hne)
      | (intro h; have hv := congrArg Fin.val h; dsimp at hv; have := (pc3 A).2; have := (pc3 B).2; omega)
      | (intro h; exact hpc3 A B hne hm (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)))
  -- Choose w0 for color s0 and matching M3 for color 3 (covering u and, if a needs ≥ 2 matches, a)!
  have hbuild : ∃ (w0 : Fin 13) (M3 : Finset (Finset (Fin 13))),
      w0 ∈ W ∧ w0 ≠ z2 ∧ (w0 ∉ P s0 ∨ w0 ∈ B0.1) ∧
      (∀ e ∈ M3, e ∈ L ∧ e.card = 2 ∧ Disjoint e B0.1) ∧
      (∀ e₁ ∈ M3, ∀ e₂ ∈ M3, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      ({u, w0} : Finset (Fin 13)) ∉ M3 ∧ ({u, z2} : Finset (Fin 13)) ∉ M3 ∧
      (∃ e ∈ M3, u ∈ e) ∧
      (a ∈ W → a ∉ P s0 ∩ P s1 → 9 ≤ (L.filter fun e => e.card = 2 ∧ a ∈ e).card →
        (a = w0 ∨ a = z2) ∧ ∃ e ∈ M3, a ∈ e) := by
    by_cases ha_need : a ∈ W ∧ a ∉ P s0 ∩ P s1 ∧ 9 ≤ (L.filter fun e => e.card = 2 ∧ a ∈ e).card
    · obtain ⟨haW, haNotInt, ha9⟩ := ha_need
      have haS0 : a ∉ P s0 := ha_notS0 haW haNotInt
      have ha_notB0 : a ∉ B0.1 := fun h => haS0 (hB0_subPs0 h)
      have hua : u ≠ a := fun h => hu_notW (h ▸ haW)
      obtain ⟨ya, hya_WB0, hya_ne, hyaL2⟩ :=
        exists_G2_neighbor_in L ha9 (by omega) (Finset.mem_sdiff.mpr ⟨haW, ha_notB0⟩)
      have huya : u ≠ ya := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hya_WB0).1)
      by_cases haz2 : a = z2
      · obtain ⟨w0, hw0B0⟩ := Finset.card_pos.mp (by omega : 0 < B0.1.card)
        have hw0_nez2 : w0 ≠ z2 := fun h => ha_notB0 (haz2.symm ▸ h ▸ hw0B0)
        obtain ⟨w3, hw3_WB0, hw3_f⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := ({a, ya, w0, z2} : Finset (Fin 13))) (t := W \ B0.1) (by have := card_insert_le_4 a ya w0 z2; omega)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw3_f
        have huw0 : u ≠ w0 := fun h => hu_notW (h ▸ hB0W hw0B0)
        have huw3 : u ≠ w3 := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hw3_WB0).1)
        refine ⟨w0, {{a, ya}, {u, w3}}, hB0W hw0B0, hw0_nez2, Or.inr hw0B0, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · refine ⟨(Finset.mem_filter.mp hyaL2).1, (Finset.mem_filter.mp hyaL2).2, ?_⟩
            rw [Finset.disjoint_left]; intro z hz hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact ha_notB0 hzB; exact (Finset.mem_sdiff.mp hya_WB0).2 hzB
          · have hL2 := pair_mem_L2_of_cone L hsize hcov huw3 hu_notW
            refine ⟨(Finset.mem_filter.mp hL2).1, (Finset.mem_filter.mp hL2).2, ?_⟩
            rw [Finset.disjoint_left]; intro z hz hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact hu_notW (hB0W hzB); exact (Finset.mem_sdiff.mp hw3_WB0).2 hzB
        · intro e₁ h₁ e₂ h₂ hne; simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
          rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
          · exact (hne rfl).elim
          · exact disjoint_pairs hua.symm hw3_f.1.symm huya.symm hw3_f.2.1.symm
          · exact (disjoint_pairs hua.symm hw3_f.1.symm huya.symm hw3_f.2.1.symm).symm
          · exact (hne rfl).elim
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨pair_ne_of_notMem_left hua huya, pair_ne_of_ne_right huw0 hw3_f.2.2.1.symm⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨pair_ne_of_notMem_left hua huya, pair_ne_of_ne_right huz2 hw3_f.2.2.2.symm⟩
        · exact ⟨{u, w3}, by simp, Finset.mem_insert_self _ _⟩
        · intro _ _ _; exact ⟨Or.inr haz2, {a, ya}, by simp, Finset.mem_insert_self _ _⟩
      · obtain ⟨w3, hw3_WB0, hw3_f⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := ({a, ya, z2} : Finset (Fin 13))) (t := W \ B0.1) (by have := card_insert_le_3 a ya z2; omega)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw3_f
        have huw3 : u ≠ w3 := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hw3_WB0).1)
        refine ⟨a, {{a, ya}, {u, w3}}, haW, haz2, Or.inl haS0, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · refine ⟨(Finset.mem_filter.mp hyaL2).1, (Finset.mem_filter.mp hyaL2).2, ?_⟩
            rw [Finset.disjoint_left]; intro z hz hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact ha_notB0 hzB; exact (Finset.mem_sdiff.mp hya_WB0).2 hzB
          · have hL2 := pair_mem_L2_of_cone L hsize hcov huw3 hu_notW
            refine ⟨(Finset.mem_filter.mp hL2).1, (Finset.mem_filter.mp hL2).2, ?_⟩
            rw [Finset.disjoint_left]; intro z hz hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact hu_notW (hB0W hzB); exact (Finset.mem_sdiff.mp hw3_WB0).2 hzB
        · intro e₁ h₁ e₂ h₂ hne; simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
          rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
          · exact (hne rfl).elim
          · exact disjoint_pairs hua.symm hw3_f.1.symm huya.symm hw3_f.2.1.symm
          · exact (disjoint_pairs hua.symm hw3_f.1.symm huya.symm hw3_f.2.1.symm).symm
          · exact (hne rfl).elim
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨pair_ne_of_notMem_left hua huya, pair_ne_of_ne_right hua hw3_f.1.symm⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨pair_ne_of_notMem_left hua huya, pair_ne_of_ne_right huz2 hw3_f.2.2.symm⟩
        · exact ⟨{u, w3}, by simp, Finset.mem_insert_self _ _⟩
        · intro _ _ _; exact ⟨Or.inl rfl, {a, ya}, by simp, Finset.mem_insert_self _ _⟩
    · obtain ⟨w0, hw0B0, hw0_nez2⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := ({z2} : Finset (Fin 13))) (t := B0.1) (by simp; omega)
      have hw0z2 : w0 ≠ z2 := fun h => hw0_nez2 (Finset.mem_singleton.mpr h)
      obtain ⟨w3, hw3_WB0, hw3_f⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := ({w0, z2} : Finset (Fin 13))) (t := W \ B0.1) (by have := Finset.card_le_two (a := w0) (b := z2); omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw3_f
      have huw0 : u ≠ w0 := fun h => hu_notW (h ▸ hB0W hw0B0)
      have huw3 : u ≠ w3 := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hw3_WB0).1)
      refine ⟨w0, {{u, w3}}, hB0W hw0B0, hw0z2, Or.inr hw0B0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he; rw [Finset.mem_singleton.mp he]
        have hL2 := pair_mem_L2_of_cone L hsize hcov huw3 hu_notW
        refine ⟨(Finset.mem_filter.mp hL2).1, (Finset.mem_filter.mp hL2).2, ?_⟩
        rw [Finset.disjoint_left]; intro z hz hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hu_notW (hB0W hzB); exact (Finset.mem_sdiff.mp hw3_WB0).2 hzB
      · intro e₁ h₁ e₂ h₂ hne; exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
      · simp [pair_ne_of_ne_right huw0 hw3_f.1.symm]
      · simp [pair_ne_of_ne_right huz2 hw3_f.2.symm]
      · exact ⟨{u, w3}, Finset.mem_singleton_self _, Finset.mem_insert_self _ _⟩
      · intro h1 h2 h3; exact absurd ⟨h1, h2, h3⟩ ha_need
  obtain ⟨w0, M3, hw0W, hw0_nez2, hw0_ok, hM3sub, hM3m, hw0M3, hz2M3, hM3u, hM3a⟩ := hbuild
  have huw0 : u ≠ w0 := fun h => hu_notW (h ▸ hw0W)
  let s0_4 : Fin 4 := ⟨s0.1, by have := s0.2; omega⟩
  have hs0_ne2 : s0_4 ≠ (2 : Fin 4) := fun h => hs02 (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h))
  have hs0_ne3 : s0_4 ≠ (3 : Fin 4) := fun h => by have := congrArg Fin.val h; dsimp [s0_4] at this; have := s0.2; omega
  let N : Fin 4 → Finset (Finset (Fin 13)) := fun c =>
    if c = s0_4 then {{u, w0}} else if c = 2 then {{u, z2}} else if c = 3 then M3 else ∅
  have hNsub : ∀ c, ∀ e ∈ N c, e ∈ L ∧ e.card = 2 := by
    intro c e he; dsimp only [N] at he
    split_ifs at he with h1 h2 h3
    · rw [Finset.mem_singleton.mp he]; exact Finset.mem_filter.mp (pair_mem_L2_of_cone L hsize hcov huw0 hu_notW)
    · rw [Finset.mem_singleton.mp he]; exact Finset.mem_filter.mp (pair_mem_L2_of_cone L hsize hcov huz2 hu_notW)
    · exact ⟨(hM3sub e he).1, (hM3sub e he).2.1⟩
    · simp at he
  have hNmatch : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro c e₁ h₁ e₂ h₂ hne; dsimp only [N] at h₁ h₂
    split_ifs at h₁ h₂ with h1 h2 h3
    · exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
    · exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
    · exact hM3m e₁ h₁ e₂ h₂ hne
    · simp at h₁
  have hNdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂) := by
    intro c₁ c₂ hne; dsimp only [N]
    split_ifs <;> first
      | (subst_vars; exact absurd rfl hne)
      | exact Finset.disjoint_empty_left _
      | exact Finset.disjoint_empty_right _
      | exact Finset.disjoint_singleton.mpr (pair_ne_of_ne_right huw0 hw0_nez2)
      | exact Finset.disjoint_singleton.mpr (pair_ne_of_ne_right huz2 hw0_nez2.symm)
      | exact Finset.disjoint_singleton_left.mpr hw0M3
      | exact Finset.disjoint_singleton_left.mpr hz2M3
      | exact Finset.disjoint_singleton_right.mpr hw0M3
      | exact Finset.disjoint_singleton_right.mpr hz2M3
  have hNL3 : ∀ (A : ↑L3) (e : Finset (Fin 13)), e ∈ N (c4 A) → Disjoint A.1 e := by
    intro A e he
    by_cases hAB0 : A = B0
    · subst hAB0
      have hc3_eq : c4 A = 3 := by simp [c4]
      rw [hc3_eq] at he
      have hN3 : N 3 = M3 := by simp [N, hs0_ne3.symm]
      rw [hN3] at he
      exact (hM3sub e he).2.2.symm
    · have hc4_eq : c4 A = ⟨(pc3 A).1, by have := (pc3 A).2; omega⟩ := by simp [c4, hAB0]
      have hc4_ne3 : c4 A ≠ 3 := fun h => by
        have := congrArg Fin.val (hc4_eq.symm.trans h); dsimp at this; have := (pc3 A).2; omega
      dsimp only [N] at he
      by_cases h1 : c4 A = s0_4
      · rw [if_pos h1] at he
        have hpc : pc3 A = s0 := Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (hc4_eq.symm.trans h1))
        rw [Finset.mem_singleton.mp he, Finset.disjoint_right]
        intro z hz hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1, A.2, hzA⟩)
        · rcases hw0_ok with hnotS0 | hw0B0
          · exact hnotS0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hpc, hzA⟩)
          · exact Finset.disjoint_left.mp (hdisj_same A B0 hAB0 (hpc.trans hB0c.symm)) hzA hw0B0
      · by_cases h2 : c4 A = 2
        · rw [if_neg h1, if_pos h2] at he
          have hpc : pc3 A = 2 := Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (hc4_eq.symm.trans h2))
          rw [Finset.mem_singleton.mp he, Finset.disjoint_right]
          intro z hz hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1, A.2, hzA⟩)
          · exact hz2P2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hpc, hzA⟩)
        · rw [if_neg h1, if_neg h2, if_neg hc4_ne3] at he; simp at he
  have hu_rem : ((L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N).card ≤ 9 := by
    rw [card_removed_eq N u hNsub hNmatch hNdisj]
    have h12 := deg_L2_le_twelve L hsize hlin hcov u
    have hsub : ({s0_4, (2 : Fin 4), 3} : Finset (Fin 4)) ⊆ Finset.univ.filter fun c : Fin 4 => ∃ e ∈ N c, u ∈ e := by
      intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, w0}, by simp [N], Finset.mem_insert_self _ _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, z2}, by simp [N, hs0_ne2.symm], Finset.mem_insert_self _ _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [N, hs0_ne3.symm] using hM3u⟩
    have h3card : ({s0_4, (2 : Fin 4), 3} : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hs0_ne2, hs0_ne3]), Finset.card_pair (by decide)]
    have h3 : 3 ≤ (Finset.univ.filter fun c : Fin 4 => ∃ e ∈ N c, u ∈ e).card := h3card ▸ Finset.card_le_card hsub
    omega
  have hw_rem8 : ∀ v : Fin 13, v ≠ u → ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 8 := by
    intro v hvu; have hvW := hWcov v hvu
    by_cases hvInt : v ∈ P s0 ∩ P s1
    · obtain ⟨hv0, hv1⟩ := Finset.mem_inter.mp hvInt
      exact (card_sdiff_le_self _ _).trans (hdeg8_of s0 s1 hs01 v hv0 hv1)
    · have hva : v = a := ha_uniq v hvW hvInt
      subst hva
      by_cases ha9 : 9 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card
      · rw [card_removed_eq N v hNsub hNmatch hNdisj]
        have h10 := deg_L2_le_of_mem_L3 L hsize hlin hcov hvW
        obtain ⟨h_eq, hM3v⟩ := hM3a hvW hvInt ha9
        rcases h_eq with rfl | rfl
        · have hsub : ({s0_4, (3 : Fin 4)} : Finset (Fin 4)) ⊆ Finset.univ.filter fun c : Fin 4 => ∃ e ∈ N c, v ∈ e := by
            intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, v}, by simp [N], Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [N, hs0_ne3.symm] using hM3v⟩
          have h2 : 2 ≤ (Finset.univ.filter fun c : Fin 4 => ∃ e ∈ N c, v ∈ e).card :=
            (Finset.card_pair hs0_ne3).symm ▸ Finset.card_le_card hsub
          omega
        · have hsub : ({(2 : Fin 4), 3} : Finset (Fin 4)) ⊆ Finset.univ.filter fun c : Fin 4 => ∃ e ∈ N c, v ∈ e := by
            intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, v}, by simp [N, hs0_ne2.symm], Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [N, hs0_ne3.symm] using hM3v⟩
          have h2 : 2 ≤ (Finset.univ.filter fun c : Fin 4 => ∃ e ∈ N c, v ∈ e).card :=
            (by decide : ({(2 : Fin 4), 3} : Finset (Fin 4)).card = 2) ▸ Finset.card_le_card hsub
          omega
      · exact (card_sdiff_le_self _ _).trans (by omega)
  refine E19H4CorePort.color_of_match_absorb_fournier L L (Finset.Subset.refl L) hsize 4 c4 N
    hc4 hNmatch hNL3 ?_ ?_
  · intro v; by_cases hvu : v = u
    · subst hvu; omega
    · have := hw_rem8 v hvu; omega
  · intro B hB hBne
    have hBu : B ⊆ {u} := by
      intro v hvB; have hv_eq := (Finset.mem_filter.mp (hB hvB)).2
      by_contra hvu; have hvu' : v ≠ u := fun h => hvu (Finset.mem_singleton.mpr h)
      have := hw_rem8 v hvu'; omega
    exact forest_of_sub_singleton (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2) hBu hBne


lemma color_of_three_coloring_w12 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hW12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 3)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let W := L3.biUnion id
  change 12 ≤ W.card at hW12
  have hW_le : W.card ≤ 13 := (Finset.card_le_card (Finset.subset_univ W)).trans (by decide)
  by_cases hW13 : W.card = 13
  · have hWuniv : W = Finset.univ := Finset.eq_univ_of_card W (by rw [Fintype.card_fin]; exact hW13)
    exact color_of_three_max_matching L hsize hlin hcov c3 hc3 0
      (fun v _ => by show v ∈ W; rw [hWuniv]; exact Finset.mem_univ v)
      (Or.inl (by show (0 : Fin 13) ∈ W; rw [hWuniv]; exact Finset.mem_univ 0))
  have hW12eq : W.card = 12 := by omega
  have hcone_card : (Finset.univ \ W).card = 1 := by
    rw [card_sdiff_eq_sub_of_subset (Finset.subset_univ W), Finset.card_univ, Fintype.card_fin, hW12eq]
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcone_card
  have hu_notW : u ∉ W := (Finset.mem_sdiff.mp (hu_eq ▸ Finset.mem_singleton_self u)).2
  have hWcov : ∀ v : Fin 13, v ≠ u → v ∈ W := by
    intro v hvu; by_contra hnv
    have hv : v ∈ Finset.univ \ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnv⟩
    rw [hu_eq, Finset.mem_singleton] at hv; exact hvu hv
  let V : Fin 3 → Finset (Fin 13) := colSpan c3
  by_cases htwo : ∃ c₁ c₂ : Fin 3, c₁ ≠ c₂ ∧ 2 ≤ (W \ V c₁).card ∧ 2 ≤ (W \ V c₂).card
  · exact color_of_three_max_matching L hsize hlin hcov c3 hc3 u hWcov (Or.inr htwo)
  have hV_sub_W : ∀ c, V c ⊆ W := fun c x hx => by
    obtain ⟨_, A, _, hxA⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨A.1, A.2, hxA⟩
  have hex_big : ∃ c0 c1 c2 : Fin 3, c0 ≠ c1 ∧ c0 ≠ c2 ∧ c1 ≠ c2 ∧
      (W \ V c0).card ≤ 1 ∧ (W \ V c1).card ≤ 1 := by
    let Big := Finset.univ.filter fun c : Fin 3 => (W \ V c).card ≤ 1
    have hBig2 : 2 ≤ Big.card := by
      let Small := Finset.univ.filter fun c : Fin 3 => 2 ≤ (W \ V c).card
      have hSm1 : Small.card ≤ 1 := by
        by_contra hgt
        obtain ⟨c₁, h1, c₂, h2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Small.card)
        exact htwo ⟨c₁, c₂, hne, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
      have huB : Big ∪ Small = Finset.univ := by
        ext c; simp only [Big, Small, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (by omega)
      have hdB : Disjoint Big Small := by
        rw [Finset.disjoint_left]; intro c h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hc := Finset.card_union_of_disjoint hdB
      rw [huB, Finset.card_univ, Fintype.card_fin] at hc; omega
    obtain ⟨c0, hc0, c1, hc1, h01⟩ := Finset.one_lt_card.mp (by omega : 1 < Big.card)
    have hlt : ({c0, c1} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card := by
      rw [Finset.card_pair h01, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨c2, _, hc2not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hc2not
    exact ⟨c0, c1, c2, h01, hc2not.1.symm, hc2not.2.symm, (Finset.mem_filter.mp hc0).2, (Finset.mem_filter.mp hc1).2⟩
  obtain ⟨c0, c1, c2, h01, h02, h12, hR0_le, hR1_le⟩ := hex_big
  let perm : Fin 3 → Fin 3 := fun c => if c = c0 then 0 else if c = c1 then 1 else 2
  have hperm_inj : Function.Injective perm := by
    intro a b hab
    have h3 : ∀ x : Fin 3, x = c0 ∨ x = c1 ∨ x = c2 := fun x => by
      by_contra h; push Not at h
      have hsub : ({c0, c1, c2} : Finset (Fin 3)) ⊆ Finset.univ.erase x := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        rcases hz with rfl | rfl | rfl <;> exact Ne.symm (by tauto)
      have hc1 : ({c0, c1, c2} : Finset (Fin 3)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
      have hc2 : (Finset.univ.erase x : Finset (Fin 3)).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_card hsub; omega
    rcases h3 a with rfl | rfl | rfl <;> rcases h3 b with rfl | rfl | rfl <;>
      simp [perm, h01.symm, h02.symm, h12.symm] at hab ⊢
  let pc3 : ↑L3 → Fin 3 := fun A => perm (c3 A)
  have hpc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → pc3 A ≠ pc3 B :=
    fun A B hne hm h => hc3 A B hne hm (hperm_inj h)
  let P : Fin 3 → Finset (Fin 13) := colSpan pc3
  have hP0 : P 0 = V c0 := by
    ext x; simp only [P, V, colSpan, pc3, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨A, hA, hx⟩ <;> refine ⟨A, ?_, hx⟩
    · exact hperm_inj (hA.trans (by simp [perm]))
    · rw [hA]; simp [perm]
  have hP1 : P 1 = V c1 := by
    ext x; simp only [P, V, colSpan, pc3, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨A, hA, hx⟩ <;> refine ⟨A, ?_, hx⟩
    · exact hperm_inj (hA.trans (by simp [perm, h01.symm]))
    · rw [hA]; simp [perm, h01.symm]
  have hP2 : P 2 = V c2 := by
    ext x; simp only [P, V, colSpan, pc3, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨A, hA, hx⟩ <;> refine ⟨A, ?_, hx⟩
    · exact hperm_inj (hA.trans (by simp [perm, h02.symm, h12.symm]))
    · rw [hA]; simp [perm, h02.symm, h12.symm]
  have hPsub : ∀ c, P c ⊆ W := fun c x hx => by
    obtain ⟨_, A, _, hxA⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨A.1, A.2, hxA⟩
  have hR0_P : (W \ P 0).card ≤ 1 := hP0.symm ▸ hR0_le
  have hR1_P : (W \ P 1).card ≤ 1 := hP1.symm ▸ hR1_le
  by_cases hP2_full : P 2 = W
  · by_cases h01_full : P 0 = W ∧ P 1 = W
    · exact color_of_three_Ia L hsize hlin hcov hle5 u hW12eq hu_notW hWcov pc3 hpc3 hR0_P hR1_P hP2_full h01_full
    · by_cases hshared : ∃ a ∈ W, a ∉ P 0 ∧ a ∉ P 1
      · exact color_of_three_Ib L hsize hlin hcov hle5 u hW12eq hu_notW hWcov pc3 hpc3 hR0_P hR1_P hP2_full hshared
      · exact color_of_three_Ic L hsize hlin hcov hle5 u hW12eq hu_notW hWcov pc3 hpc3 hR0_P hR1_P hP2_full hshared
  · have hR2_ne : (W \ P 2).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hP2_full
      exact Finset.Subset.antisymm (hPsub 2) (fun x hx => by
        by_contra hnx; exact Finset.notMem_empty x (hemp ▸ Finset.mem_sdiff.mpr ⟨hx, hnx⟩))
    obtain ⟨z2, hz2⟩ := hR2_ne
    obtain ⟨hz2W, hz2P2⟩ := Finset.mem_sdiff.mp hz2
    by_cases htwo_ab : ∃ a ∈ W \ P 0, ∃ b ∈ W \ P 1, a ≠ b
    · exact color_of_three_IIa L hsize hlin hcov hle5 u hW12eq hu_notW hWcov pc3 hpc3 hR0_P hR1_P htwo_ab
    · exact color_of_three_IIb L hsize hlin hcov hle5 u hW12eq hu_notW hWcov pc3 hpc3 hR0_P hR1_P z2 hz2W hz2P2 htwo_ab
end E19H4Analytic

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1

open scoped Classical

/-- H1: `χ'(L₃) = 4` (`4`-colorable, `¬ 3-colorable`), `55 ≤ L.card`, `6 ≤ |L₃| ≤ 11`, `max|b| ≤ 5`, `12 ≤ |⋃ L₃|`, `NoMAF`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 13)),
          e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v : Fin 13,
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B : Finset (Fin 13),
          B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
    55 ≤ L.card →
    6 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 11 →
    (∀ b ∈ L, b.card ≤ 5) →
    12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 3,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `χ'(L₃) = 5` (`5`-colorable, `¬ 4-colorable`), `55 ≤ L.card`, `6 ≤ |L₃| ≤ 11`, `max|b| ≤ 5`, `12 ≤ |⋃ L₃|`, `NoMAF`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 13)),
          e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v : Fin 13,
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B : Finset (Fin 13),
          B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
    55 ≤ L.card →
    6 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 11 →
    (∀ b ∈ L, b.card ≤ 5) →
    12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `χ'(L₃) ≥ 6` (`¬ 5-colorable`) and `|⋃ L₃| = 12`, `55 ≤ L.card`, `6 ≤ |L₃| ≤ 11`, `max|b| ≤ 5`, `NoMAF`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 13)),
          e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v : Fin 13,
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B : Finset (Fin 13),
          B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
    55 ≤ L.card →
    6 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 11 →
    (∀ b ∈ L, b.card ≤ 5) →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: `χ'(L₃) ≥ 6` (`¬ 5-colorable`) and `|⋃ L₃| = 13`, `55 ≤ L.card`, `6 ≤ |L₃| ≤ 11`, `max|b| ≤ 5`, `NoMAF`. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 13)),
          e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v : Fin 13,
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B : Finset (Fin 13),
          B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
    55 ≤ L.card →
    6 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 11 →
    (∀ b ∈ L, b.card ≤ 5) →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 13 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 L hsize hlin hcov hle5 h55 hL3_6 hL3_11 hW12 hcore _ _
  -- Step 1: Close ALL 3-colorable (hence 1- and 2-colorable) L₃ spaces unconditionally!
  by_cases h3col : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 3,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  · obtain ⟨c3, hc3⟩ := h3col
    exact E19H4Analytic.color_of_three_coloring_w12 L hsize hlin hcov hle5 hW12 c3 hc3
  -- Step 2: Extract maximal peeled critical core M and close Peeled Match-Absorb-Fournier cases
  obtain ⟨S, hSL, hSL3, hSdeg, _, _, _⟩ := hcore
  obtain ⟨M, hML, hSM, hMdeg, hMext⟩ := E19H4CorePort.exists_maximal_peeled_core L S hSL hSdeg
  have hML3 : ∀ a ∈ L, 3 ≤ a.card → a ∈ M := fun a ha h3 => hSM (hSL3 a ha h3)
  by_cases hMAF : ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
      (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 13)),
        e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v : Fin 13,
        k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B : Finset (Fin 13),
        B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1
  · obtain ⟨k, c3, N, hc3, hNmatch, hNL3, hdeg, hforest⟩ := hMAF
    exact hMext (E19H4CorePort.color_of_match_absorb_fournier L M hML hsize k c3 N hc3 hNmatch hNL3 hdeg hforest)
  have hMpack : ∃ M' ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M') ∧
      (∀ a ∈ M', 13 ≤ ((M'.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 13)),
          e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v : Fin 13,
          k + ((M'.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B : Finset (Fin 13),
          B ⊆ Finset.univ.filter (fun v =>
            k + ((M'.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M'.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 :=
    ⟨M, hML, hML3, hMdeg, hMAF⟩
  -- Step 3: Split by χ'(L₃) = 4, χ'(L₃) = 5, (χ'(L₃) ≥ 6 ∧ |W| = 12), (χ'(L₃) ≥ 6 ∧ |W| = 13)
  by_cases h4col : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  · exact h1 L hsize hlin hcov hMpack h55 hL3_6 hL3_11 hle5 hW12 h3col h4col
  by_cases h5col : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  · exact h2 L hsize hlin hcov hMpack h55 hL3_6 hL3_11 hle5 hW12 h4col h5col
  have hW_le : ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 13 :=
    (Finset.card_le_card (Finset.subset_univ _)).trans (by decide)
  by_cases hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12
  · exact h3 L hsize hlin hcov hMpack h55 hL3_6 hL3_11 hle5 h5col hw12
  · have hw13 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 13 := by omega
    exact h4 L hsize hlin hcov hMpack h55 hL3_6 hL3_11 hle5 h5col hw13

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
