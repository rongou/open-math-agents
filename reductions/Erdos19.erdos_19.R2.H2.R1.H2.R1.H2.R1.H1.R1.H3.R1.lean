import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Child Reduction of `OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1.H3` (Pure `r`-Uniform Frontier, `r >= 3`)

100% pure combinatorics (ZERO reals, ZERO matrices, ZERO `Real.sqrt`, ZERO SAT, ZERO extra defs,
axioms strictly `[propext, Classical.choice, Quot.sound]`), fusing:
1. **`E19TutteBerge` + `MaximalPeelUPlus`** (sharp maximal-matching peeling):
   - Closes **ALL `r = 3` on `n = 15, 16`**, **`r = 4` on `n <= 30` (`S(2, 4, 28)`)**,
     **`r = 5` on `n <= 52` (`S(2, 5, 45)`)**, **`r = 6` on `n <= 75` (`S(2, 6, 66)`)**.
   - Closes **ALL `r >= 5` up to `phi^2 r^2 ~ 2.618 r^2`** (`uniform_all_r_golden_ratio_closure`).
   - Closes **ALL `r >= 4, n >= 2*r^2` up to `(r - 1)*|K| + (r - 1)*(r^2 - r + 1) <= (3*r - 5)*n` (`-> 3n`)**,
     plus sharp `U+_max_sharp` (`maximal_peel_uplus_closed_form`).
2. **`E19Wave7Finite`** (sharp `k = 9, D = 13` pair-coloring + `f_2(m) <= 19` + 2-stage maximal peeling):
   - Closes **ALL `r = 3, n = 17` (`|K| <= 44` via simple-graph parity cap) AND ALL `r = 3, n = 18` (`|K| <= 48`)**,
     pushing the entire `r = 3` open uniform frontier strictly to **`19 <= n` (`STS(19)`)**!
   - Closes **ALL `r = 4, n in {31, 32, 33}` (`|K| <= 82`)**, pushing `r = 4` strictly to **`34 <= n`**!
   - Closes **ALL `r >= 8` up to `3.000 r^2`** (`n <= 3*r^2 - 7*r - 2`, smashing `phi^2 r^2`) via
     two-stage `B_bound(4) + B_bound(3) + U+` (`uniform_all_r_3r2_closure`)!
3. **`E19Wave9OneMove`** (`Theorem W9-1MOVE-STAR` & `W9-1MOVE-UNIV`, online `1-MOVE` + minimum-degree-sum star bound):
   - Closes **`57.5%` of full `STS(n)` (`r = 3`)**, **`67.7%` of `S(2, 4, n)` (`r = 4`)**,
     **`74.0%` of `S(2, 5, n)` (`r = 5`)**, **`78.2%` of `S(2, 6, n)` (`r = 6`)**,
     **`86.8%` of `S(2, 10, n)` (`r = 10`)**, and **`-> 100%` of full `S(2, r, n)` as `r -> infinity`**!
4. **`group_pack_of_coloring`**: converts ANY proper `n`-edge-coloring of `K` directly into the target
   disjoint-group packing `G'`, leaving two ultra-clean coloring frontiers `H1` (`r = 3, 19 <= n`)
   and `H2` (`4 <= r`).
-/

namespace E19TutteBerge

open Finset
open scoped Classical


theorem matching_or_component_partition {n : ℕ} (k_col : ℕ) (K : Finset (Finset (Fin n)))
    (hgt : k_col < K.card) (hle : K.card ≤ 2 * k_col) :
    (∃ L R : Fin (K.card - k_col) → Finset (Fin n), (∀ i, L i ∈ K) ∧ (∀ i, R i ∈ K) ∧
      Function.Injective L ∧ Function.Injective R ∧ (∀ i j, L i ≠ R j) ∧
      ∀ i, Disjoint (L i) (R i)) ∨
    (∃ (S : Finset (Finset (Fin n))) (m : ℕ) (V : Fin m → Finset (Finset (Fin n))),
      S ⊆ K ∧
      (∀ c, (V c).Nonempty) ∧
      (∀ c, V c ⊆ K \ S) ∧
      (Finset.univ.biUnion V = K \ S) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B) ∧
      (k_col + 1 ≤ ∑ c : Fin m, ((V c).card + 1) / 2) ∧
      (∑ c : Fin m, (V c).card + S.card = K.card) ∧
      (∀ c, 2 ≤ (V c).card → ∃ A ∈ V c, ∃ B ∈ V c, Disjoint A B)) := by
  let G : SimpleGraph K :=
    { Adj := fun A B => A ≠ B ∧ Disjoint A.val B.val
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let d := 2 * k_col - K.card
  let G' : SimpleGraph (K ⊕ Fin d) :=
    { Adj := fun x y => match x, y with
        | Sum.inl a, Sum.inl b => G.Adj a b
        | Sum.inr i, Sum.inr j => i ≠ j
        | Sum.inl _, Sum.inr _ => True
        | Sum.inr _, Sum.inl _ => True
      symm := ⟨by
        intro x y h
        cases x <;> cases y <;> simp only at h ⊢
        · exact G.adj_symm h
        · exact h.symm⟩
      loopless := ⟨by
        intro x h
        cases x <;> simp only at h
        · exact G.loopless.irrefl _ h
        · exact h rfl⟩ }
  by_cases hpm : ∃ M : SimpleGraph.Subgraph G', M.IsPerfectMatching
  · left
    obtain ⟨M, hM⟩ := hpm
    have hex : ∀ x : K ⊕ Fin d, ∃! y, M.Adj x y := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
    choose partner hpart_adj hpart_uniq using hex
    have hpart_symm : ∀ x, partner (partner x) = x := by
      intro x
      exact (hpart_uniq (partner x) x (M.adj_symm (hpart_adj x))).symm
    have hpart_inj : Function.Injective partner := by
      intro x y h
      calc x = partner (partner x) := (hpart_symm x).symm
        _ = partner (partner y) := congrArg partner h
        _ = y := hpart_symm y
    have hpart_ne : ∀ x, partner x ≠ x := by
      intro x hEq
      have hadj := hpart_adj x
      rw [hEq] at hadj
      exact M.loopless.irrefl x hadj
    -- X = elements of K matched to another element of K
    let X : Finset K := Finset.univ.filter (fun a : K => ∃ b : K, partner (Sum.inl a) = Sum.inl b)
    let Y : Finset K := Finset.univ.filter (fun a : K => ∃ j : Fin d, partner (Sum.inl a) = Sum.inr j)
    have hXY_card : X.card + Y.card = K.card := by
      have hYeq : Y = Finset.univ.filter (fun a : K => ¬ ∃ b : K, partner (Sum.inl a) = Sum.inl b) := by
        ext a
        simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
        cases h : partner (Sum.inl a) with
        | inl b => simp
        | inr j => simp
      rw [hYeq]
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
        (p := fun a : K => ∃ b : K, partner (Sum.inl a) = Sum.inl b)
      simpa [X, Fintype.card_coe] using h
    have hY_le : Y.card ≤ d := by
      by_cases hYne : Y.Nonempty
      · obtain ⟨a₀, ha₀⟩ := hYne
        obtain ⟨j₀, _⟩ := (Finset.mem_filter.mp ha₀).2
        have hY_in : ∀ a ∈ Y, ∃ j : Fin d, partner (Sum.inl a) = Sum.inr j := fun a ha =>
          (Finset.mem_filter.mp ha).2
        choose f hf using hY_in
        have hcard : Y.card ≤ (Finset.univ : Finset (Fin d)).card := by
          refine Finset.card_le_card_of_injOn (fun a => if ha : a ∈ Y then f a ha else j₀) ?_ ?_
          · intro a _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
          · intro a₁ ha₁ a₂ ha₂ hEq
            have ha₁' : a₁ ∈ Y := Finset.mem_coe.mp ha₁
            have ha₂' : a₂ ∈ Y := Finset.mem_coe.mp ha₂
            simp only [dif_pos ha₁', dif_pos ha₂'] at hEq
            have h1 := hf a₁ ha₁'
            have h2 := hf a₂ ha₂'
            rw [hEq] at h1
            exact Sum.inl.inj (hpart_inj (h1.trans h2.symm))
        simpa using hcard
      · rw [Finset.not_nonempty_iff_eq_empty.mp hYne, Finset.card_empty]
        exact Nat.zero_le d
    have hX_ge : 2 * (K.card - k_col) ≤ X.card := by omega
    -- Restrict partner to a fixed-point-free involution g on X
    have hX_pair : ∀ a ∈ X, ∃ b ∈ X, partner (Sum.inl a) = Sum.inl b := by
      intro a ha
      obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
      have hbX : b ∈ X := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, a, ?_⟩
        rw [← hb, hpart_symm]
      exact ⟨b, hbX, hb⟩
    choose g hgX hg_eq using hX_pair
    -- Order K via Fintype.equivFin K and keep left endpoints `e a < e (g a)`
    let eK : K ≃ Fin K.card := Fintype.equivFinOfCardEq (Fintype.card_coe K)
    let LeftSet : Finset K := X.filter (fun a => ∃ ha : a ∈ X, eK a < eK (g a ha))
    let RightSet : Finset K := X.filter (fun a => ∃ ha : a ∈ X, eK (g a ha) < eK a)
    have hg_inv : ∀ a (ha : a ∈ X), g (g a ha) (hgX a ha) = a := by
      intro a ha
      have h1 := hg_eq (g a ha) (hgX a ha)
      rw [← hg_eq a ha, hpart_symm] at h1
      exact Sum.inl.inj h1.symm
    have hg_ne : ∀ a (ha : a ∈ X), g a ha ≠ a := by
      intro a ha hEq
      have h1 := hg_eq a ha
      rw [hEq] at h1
      exact hpart_ne (Sum.inl a) h1
    have hLR_card : LeftSet.card = RightSet.card := by
      refine Finset.card_bij (fun a ha => g a (Finset.mem_filter.mp ha).1) ?_ ?_ ?_
      · intro a ha
        obtain ⟨haX, _, hlt⟩ := Finset.mem_filter.mp ha
        refine Finset.mem_filter.mpr ⟨hgX a haX, hgX a haX, ?_⟩
        rw [hg_inv a haX]
        exact hlt
      · intro a₁ ha₁ a₂ ha₂ hEq
        have h1 := (Finset.mem_filter.mp ha₁).1
        have h2 := (Finset.mem_filter.mp ha₂).1
        calc a₁ = g (g a₁ h1) (hgX a₁ h1) := (hg_inv a₁ h1).symm
          _ = g (g a₂ h2) (hgX a₂ h2) := by
              congr 1
          _ = a₂ := hg_inv a₂ h2
      · intro b hb
        obtain ⟨hbX, _, hlt⟩ := Finset.mem_filter.mp hb
        refine ⟨g b hbX, Finset.mem_filter.mpr ⟨hgX b hbX, hgX b hbX, ?_⟩, hg_inv b hbX⟩
        rw [hg_inv b hbX]
        exact hlt
    have hLR_sum : LeftSet.card + RightSet.card = X.card := by
      have hReq : RightSet = X.filter (fun a => ¬ ∃ ha : a ∈ X, eK a < eK (g a ha)) := by
        ext a
        simp only [RightSet, Finset.mem_filter]
        constructor
        · rintro ⟨haX, _, hlt⟩
          refine ⟨haX, ?_⟩
          rintro ⟨_, hlt'⟩
          exact lt_asymm hlt hlt'
        · rintro ⟨haX, hnot⟩
          refine ⟨haX, haX, ?_⟩
          have hne : eK a ≠ eK (g a haX) := fun h => hg_ne a haX (eK.injective h).symm
          have hge : ¬ eK a < eK (g a haX) := fun h => hnot ⟨haX, h⟩
          exact lt_of_le_of_ne (not_lt.mp hge) hne.symm
      rw [hReq]
      exact Finset.card_filter_add_card_filter_not (s := X)
        (p := fun a => ∃ ha : a ∈ X, eK a < eK (g a ha))
    have hL_ge : K.card - k_col ≤ LeftSet.card := by omega
    let eL : Fin LeftSet.card ≃ LeftSet := (LeftSet.equivFin).symm
    let inc : Fin (K.card - k_col) → LeftSet := fun i => eL (Fin.castLE hL_ge i)
    have hinc_inj : Function.Injective inc := eL.injective.comp (Fin.castLE_injective hL_ge)
    let Lfun : Fin (K.card - k_col) → Finset (Fin n) := fun i => (inc i).1.1
    let Rfun : Fin (K.card - k_col) → Finset (Fin n) :=
      fun i => (g (inc i).1 (Finset.mem_filter.mp (inc i).2).1).1
    refine ⟨Lfun, Rfun, fun i => (inc i).1.2,
      fun i => (g (inc i).1 (Finset.mem_filter.mp (inc i).2).1).2, ?_, ?_, ?_, ?_⟩
    · intro i j hEq
      exact hinc_inj (Subtype.ext (Subtype.ext hEq))
    · intro i j hEq
      have hgi : g (inc i).1 (Finset.mem_filter.mp (inc i).2).1 =
          g (inc j).1 (Finset.mem_filter.mp (inc j).2).1 := Subtype.ext hEq
      have hiX := (Finset.mem_filter.mp (inc i).2).1
      have hjX := (Finset.mem_filter.mp (inc j).2).1
      have h1 := hg_eq (inc i).1 hiX
      have h2 := hg_eq (inc j).1 hjX
      rw [hgi] at h1
      exact hinc_inj (Subtype.ext (Sum.inl.inj (hpart_inj (h1.trans h2.symm))))
    · intro i j hEq
      have heqK : (inc i).1 = g (inc j).1 (Finset.mem_filter.mp (inc j).2).1 := Subtype.ext hEq
      obtain ⟨hiX, _, hlti⟩ := Finset.mem_filter.mp (inc i).2
      obtain ⟨hjX, _, hltj⟩ := Finset.mem_filter.mp (inc j).2
      have hgj_R : g (inc j).1 hjX ∈ RightSet := by
        refine Finset.mem_filter.mpr ⟨hgX _ hjX, hgX _ hjX, ?_⟩
        rw [hg_inv _ hjX]
        exact hltj
      rw [← heqK] at hgj_R
      obtain ⟨_, _, hlti'⟩ := Finset.mem_filter.mp hgj_R
      exact lt_asymm hlti hlti'
    · intro i
      have hiX := (Finset.mem_filter.mp (inc i).2).1
      have hadjM := hpart_adj (Sum.inl (inc i).1)
      have hadjG' := M.adj_sub hadjM
      rw [hg_eq (inc i).1 hiX] at hadjG'
      have hadjG : G.Adj (inc i).1 (g (inc i).1 hiX) := hadjG'
      exact hadjG.2
  · right
    have hviol_ex : ∃ U' : Set (K ⊕ Fin d), G'.IsTutteViolator U' := by
      by_contra hno
      push Not at hno
      exact hpm ((SimpleGraph.tutte (G := G')).mpr hno)
    obtain ⟨U', hviol⟩ := hviol_ex
    -- Step 1: All vertices of `Fin d` must lie in `U'`
    have hinr_sub : ∀ j : Fin d, Sum.inr j ∈ U' := by
      by_contra hnot
      push Not at hnot
      obtain ⟨j₀, hj₀⟩ := hnot
      let H := ((⊤ : G'.Subgraph).deleteVerts U').coe
      have hconn : ∀ v w : ((⊤ : G'.Subgraph).deleteVerts U').verts, H.Reachable v w := by
        intro v w
        have hmem : Sum.inr j₀ ∈ ((⊤ : G'.Subgraph).deleteVerts U').verts := by
          simp [hj₀]
        let z₀ : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inr j₀, hmem⟩
        have hadj_z : ∀ x : ((⊤ : G'.Subgraph).deleteVerts U').verts, x ≠ z₀ → H.Adj x z₀ := by
          intro x hxz
          have hne : x.1 ≠ Sum.inr j₀ := fun h => hxz (Subtype.ext h)
          have hxnotU : x.1 ∉ U' := by simpa using x.2
          have hgadj : G'.Adj x.1 (Sum.inr j₀) := by
            cases hx : x.1 with
            | inl a => trivial
            | inr j => exact fun h => hne (by rw [hx, h])
          simpa [H, z₀] using And.intro hxnotU (And.intro hj₀ hgadj)
        have hreach_z : ∀ x, H.Reachable x z₀ := by
          intro x
          by_cases hx : x = z₀
          · rw [hx]
          · exact (hadj_z x hx).reachable
        exact (hreach_z v).trans (hreach_z w).symm
      have hsub_cc : Subsingleton H.ConnectedComponent := by
        refine ⟨fun c₁ c₂ => ?_⟩
        induction c₁ using SimpleGraph.ConnectedComponent.ind with
        | _ v =>
          induction c₂ using SimpleGraph.ConnectedComponent.ind with
          | _ w => exact SimpleGraph.ConnectedComponent.sound (hconn v w)
      have hodd_le1 : H.oddComponents.ncard ≤ 1 := by
        calc H.oddComponents.ncard
            ≤ (Set.univ : Set H.ConnectedComponent).ncard := Set.ncard_le_ncard (Set.subset_univ _)
          _ = Nat.card H.ConnectedComponent := Set.ncard_univ _
          _ = Fintype.card H.ConnectedComponent := Nat.card_eq_fintype_card
          _ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub_cc
      have hviol' : U'.ncard < H.oddComponents.ncard := hviol
      have hU0 : U'.ncard = 0 := by omega
      have hodd1 : H.oddComponents.ncard = 1 := by omega
      have hUemp : U' = ∅ := (Set.ncard_eq_zero (Set.toFinite U')).mp hU0
      have hcard_H : Nat.card ((⊤ : G'.Subgraph).deleteVerts U').verts = 2 * k_col := by
        have hv_eq : ((⊤ : G'.Subgraph).deleteVerts U').verts = Set.univ := by
          simp [hUemp]
        rw [hv_eq, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
          Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
        omega
      have hodd_card := (SimpleGraph.odd_ncard_oddComponents (G := H)).mp (by rw [hodd1]; exact odd_one)
      rw [hcard_H] at hodd_card
      exact (Nat.not_even_iff_odd.mpr hodd_card) (even_two_mul k_col)
    -- Step 2: Project U' onto S <= K
    let S_K : Finset K := Finset.univ.filter (fun a : K => Sum.inl a ∈ U')
    let S : Finset (Finset (Fin n)) := S_K.image Subtype.val
    have hS_sub : S ⊆ K := by
      intro A hA
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
      exact a.2
    have hS_card : S.card = S_K.card := Finset.card_image_of_injective S_K Subtype.val_injective
    have hU'_card : U'.ncard = S.card + d := by
      rw [hS_card]
      have hUeq : U' = (Sum.inl '' (S_K : Set K)) ∪ (Sum.inr '' (Set.univ : Set (Fin d))) := by
        ext x
        cases x with
        | inl a => simp [S_K]
        | inr j => simp [hinr_sub j]
      rw [hUeq, Set.ncard_union_eq]
      · rw [Set.ncard_image_of_injective _ Sum.inl_injective,
            Set.ncard_image_of_injective _ Sum.inr_injective,
            Set.ncard_coe_finset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      · rw [Set.disjoint_left]
        rintro _ ⟨a, _, rfl⟩ ⟨j, _, h⟩
        exact Sum.inl_ne_inr h.symm
    -- Step 3: Connected components of H := ((top).deleteVerts U').coe
    let H := ((⊤ : G'.Subgraph).deleteVerts U').coe
    let m := Fintype.card H.ConnectedComponent
    let eCC : Fin m ≃ H.ConnectedComponent := (Fintype.equivFin H.ConnectedComponent).symm
    -- Each vertex v of H is necessarily of the form Sum.inl a with a not in S_K
    have hv_inl : ∀ v : ((⊤ : G'.Subgraph).deleteVerts U').verts, ∃ a : K, v.1 = Sum.inl a ∧ a ∉ S_K := by
      intro v
      cases hv : v.1 with
      | inl a =>
        refine ⟨a, rfl, ?_⟩
        intro haS
        have hvU : Sum.inl a ∉ U' := by
          have := v.2
          simp [hv] at this
          exact this
        exact hvU (Finset.mem_filter.mp haS).2
      | inr j =>
        have hvU : Sum.inr j ∉ U' := by
          have := v.2
          simp [hv] at this
          exact this
        exact (hvU (hinr_sub j)).elim
    let blockOf (v : ((⊤ : G'.Subgraph).deleteVerts U').verts) : Finset (Fin n) :=
      match v.1 with
      | Sum.inl a => a.1
      | Sum.inr _ => ∅
    have hblock_inj : Function.Injective blockOf := by
      intro v₁ v₂ hEq
      obtain ⟨a₁, ha₁, _⟩ := hv_inl v₁
      obtain ⟨a₂, ha₂, _⟩ := hv_inl v₂
      have h1 : blockOf v₁ = a₁.1 := by simp [blockOf, ha₁]
      have h2 : blockOf v₂ = a₂.1 := by simp [blockOf, ha₂]
      have haEq : a₁ = a₂ := Subtype.ext (by rw [← h1, ← h2, hEq])
      exact Subtype.ext (by rw [ha₁, ha₂, haEq])
    let V (c : Fin m) : Finset (Finset (Fin n)) :=
      (Finset.univ.filter (fun v => H.connectedComponentMk v = eCC c)).image blockOf
    have hV_card : ∀ c, (V c).card = (Finset.univ.filter (fun v => H.connectedComponentMk v = eCC c)).card :=
      fun c => Finset.card_image_of_injective _ hblock_inj
    have hV_supp_ncard : ∀ c, (V c).card = (eCC c).supp.ncard := by
      intro c
      rw [hV_card c, ← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
    refine ⟨S, m, V, hS_sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Nonempty
      intro c
      obtain ⟨v, hv⟩ := (eCC c).exists_rep
      exact ⟨blockOf v, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩⟩
    · -- V c <= K \ S
      intro c A hA
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨a, ha, hanS⟩ := hv_inl v
      have hb : blockOf v = a.1 := by simp [blockOf, ha]
      rw [hb]
      refine Finset.mem_sdiff.mpr ⟨a.2, ?_⟩
      intro haS
      obtain ⟨b, hbS, hba⟩ := Finset.mem_image.mp haS
      have hEq : a = b := Subtype.ext hba.symm
      exact hanS (hEq ▸ hbS)
    · -- biUnion V = K \ S
      ext A
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
      constructor
      · rintro ⟨c, hA⟩
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨a, ha, hanS⟩ := hv_inl v
        have hb : blockOf v = a.1 := by simp [blockOf, ha]
        rw [hb]
        refine ⟨a.2, ?_⟩
        intro haS
        obtain ⟨b, hbS, hba⟩ := Finset.mem_image.mp haS
        exact hanS ((Subtype.ext hba.symm : a = b) ▸ hbS)
      · rintro ⟨hAK, hAnS⟩
        let a : K := ⟨A, hAK⟩
        have ha_notU : Sum.inl a ∉ U' := by
          intro hU
          exact hAnS (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hU⟩, rfl⟩)
        let v : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inl a, by simp [ha_notU]⟩
        refine ⟨eCC.symm (H.connectedComponentMk v), ?_⟩
        refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp⟩, ?_⟩
        simp [blockOf, v, a]
    · -- Pairwise disjoint V c1, V c2
      intro c₁ c₂ hne
      rw [Finset.disjoint_left]
      intro A hA₁ hA₂
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hA₁
      obtain ⟨v₂, hv₂, hEq⟩ := Finset.mem_image.mp hA₂
      have hvEq : v₁ = v₂ := hblock_inj hEq.symm
      have hc₁ := (Finset.mem_filter.mp hv₁).2
      have hc₂ := (Finset.mem_filter.mp hv₂).2
      rw [hvEq] at hc₁
      exact hne (eCC.injective (hc₁.symm.trans hc₂))
    · -- No disjoint pairs across distinct components
      intro c₁ c₂ hne A hA B hB hDisj
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨a₁, ha₁, _⟩ := hv_inl v₁
      obtain ⟨a₂, ha₂, _⟩ := hv_inl v₂
      have hb₁ : blockOf v₁ = a₁.1 := by simp [blockOf, ha₁]
      have hb₂ : blockOf v₂ = a₂.1 := by simp [blockOf, ha₂]
      rw [hb₁, hb₂] at hDisj
      have ha_ne : a₁ ≠ a₂ := by
        intro hEq
        have hvEq : v₁ = v₂ := Subtype.ext (by rw [ha₁, ha₂, hEq])
        have hc₁ := (Finset.mem_filter.mp hv₁).2
        have hc₂ := (Finset.mem_filter.mp hv₂).2
        rw [hvEq] at hc₁
        exact hne (eCC.injective (hc₁.symm.trans hc₂))
      have hadj : H.Adj v₁ v₂ := by
        have hv1U : v₁.1 ∉ U' := by simpa using v₁.2
        have hv2U : v₂.1 ∉ U' := by simpa using v₂.2
        have hg : G'.Adj v₁.1 v₂.1 := by
          rw [ha₁, ha₂]
          exact (⟨ha_ne, hDisj⟩ : G.Adj a₁ a₂)
        simpa [H] using And.intro hv1U (And.intro hv2U hg)
      have hcc_eq : H.connectedComponentMk v₁ = H.connectedComponentMk v₂ :=
        SimpleGraph.ConnectedComponent.sound hadj.reachable
      have hc₁ := (Finset.mem_filter.mp hv₁).2
      have hc₂ := (Finset.mem_filter.mp hv₂).2
      exact hne (eCC.injective (hc₁.symm.trans (hcc_eq.trans hc₂)))
    · -- Tutte-Berge lower bound: n + 1 <= sum_c (|V c| + 1) / 2
      have hsum_V : ∑ c : Fin m, (V c).card = K.card - S.card := by
        have hpw : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint V := by
          intro c₁ _ c₂ _ hne
          change Disjoint (V c₁) (V c₂)
          rw [Finset.disjoint_left]
          intro A hA₁ hA₂
          obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hA₁
          obtain ⟨v₂, hv₂, hEq⟩ := Finset.mem_image.mp hA₂
          have hvEq : v₁ = v₂ := hblock_inj hEq.symm
          have hc₁ := (Finset.mem_filter.mp hv₁).2
          have hc₂ := (Finset.mem_filter.mp hv₂).2
          rw [hvEq] at hc₁
          exact hne (eCC.injective (hc₁.symm.trans hc₂))
        have hbiU : Finset.univ.biUnion V = K \ S := by
          ext A
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
          constructor
          · rintro ⟨c, hA⟩
            obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hA
            obtain ⟨a, ha, hanS⟩ := hv_inl v
            have hb : blockOf v = a.1 := by simp [blockOf, ha]
            rw [hb]
            refine ⟨a.2, ?_⟩
            intro haS
            obtain ⟨b, hbS, hba⟩ := Finset.mem_image.mp haS
            exact hanS ((Subtype.ext hba.symm : a = b) ▸ hbS)
          · rintro ⟨hAK, hAnS⟩
            let a : K := ⟨A, hAK⟩
            have ha_notU : Sum.inl a ∉ U' := by
              intro hU
              exact hAnS (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hU⟩, rfl⟩)
            let v : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inl a, by simp [ha_notU]⟩
            refine ⟨eCC.symm (H.connectedComponentMk v), ?_⟩
            refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp⟩, ?_⟩
            simp [blockOf, v, a]
        rw [← Finset.card_biUnion hpw, hbiU, Finset.card_sdiff_of_subset hS_sub]
      have hodd_count : ∑ c : Fin m, (if Odd (V c).card then 1 else 0) = H.oddComponents.ncard := by
        rw [Finset.sum_boole, Nat.cast_id]
        have hEq : H.oddComponents = eCC '' ((Finset.univ.filter (fun c : Fin m => Odd (V c).card)) : Set (Fin m)) := by
          ext cc
          simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hcc
            refine ⟨eCC.symm cc, ?_, by simp⟩
            rw [hV_supp_ncard]
            simpa using hcc
          · rintro ⟨c, hc, rfl⟩
            rw [hV_supp_ncard] at hc
            exact hc
        rw [hEq, Set.ncard_image_of_injective _ eCC.injective, Set.ncard_coe_finset]
      have h2sum : 2 * ∑ c : Fin m, ((V c).card + 1) / 2 =
          ∑ c : Fin m, (V c).card + ∑ c : Fin m, (if Odd (V c).card then 1 else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases ho : Odd (V c).card
        · obtain ⟨t, ht⟩ := ho
          rw [if_pos ⟨t, ht⟩, ht]
          omega
        · rw [if_neg ho]
          have hev : Even (V c).card := Nat.not_odd_iff_even.mp ho
          obtain ⟨t, ht⟩ := hev
          rw [ht]
          omega
      have hviol' : S.card + d < H.oddComponents.ncard := by
        rw [← hU'_card]
        exact hviol
      have hS_le : S.card ≤ K.card := Finset.card_le_card hS_sub
      rw [hsum_V, hodd_count] at h2sum
      omega
    · -- sum_c |V c| + S.card = K.card
      have hpw : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint V := by
        intro c₁ _ c₂ _ hne
        change Disjoint (V c₁) (V c₂)
        rw [Finset.disjoint_left]
        intro A hA₁ hA₂
        obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hA₁
        obtain ⟨v₂, hv₂, hEq⟩ := Finset.mem_image.mp hA₂
        have hvEq : v₁ = v₂ := hblock_inj hEq.symm
        have hc₁ := (Finset.mem_filter.mp hv₁).2
        have hc₂ := (Finset.mem_filter.mp hv₂).2
        rw [hvEq] at hc₁
        exact hne (eCC.injective (hc₁.symm.trans hc₂))
      have hbiU : Finset.univ.biUnion V = K \ S := by
        ext A
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
        constructor
        · rintro ⟨c, hA⟩
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨a, ha, hanS⟩ := hv_inl v
          have hb : blockOf v = a.1 := by simp [blockOf, ha]
          rw [hb]
          refine ⟨a.2, ?_⟩
          intro haS
          obtain ⟨b, hbS, hba⟩ := Finset.mem_image.mp haS
          exact hanS ((Subtype.ext hba.symm : a = b) ▸ hbS)
        · rintro ⟨hAK, hAnS⟩
          let a : K := ⟨A, hAK⟩
          have ha_notU : Sum.inl a ∉ U' := by
            intro hU
            exact hAnS (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hU⟩, rfl⟩)
          let v : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inl a, by simp [ha_notU]⟩
          refine ⟨eCC.symm (H.connectedComponentMk v), ?_⟩
          refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp⟩, ?_⟩
          simp [blockOf, v, a]
      rw [← Finset.card_biUnion hpw, hbiU, Finset.card_sdiff_of_subset hS_sub]
      have hS_le : S.card ≤ K.card := Finset.card_le_card hS_sub
      omega
    · -- Connectedness: any component V c of size >= 2 contains a disjoint pair
      intro c hc2
      obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp (by omega : 1 < (V c).card)
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hB
      have hv_ne : v₁ ≠ v₂ := fun h => hAB (by rw [h])
      have hcc_eq : H.connectedComponentMk v₁ = H.connectedComponentMk v₂ :=
        (Finset.mem_filter.mp hv₁).2.trans (Finset.mem_filter.mp hv₂).2.symm
      have hreach : H.Reachable v₁ v₂ := SimpleGraph.ConnectedComponent.eq.mp hcc_eq
      obtain ⟨w⟩ := hreach
      cases w with
      | nil => exact (hv_ne rfl).elim
      | @cons _ v' _ hadj _ =>
        have hcc' : H.connectedComponentMk v' = eCC c :=
          (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans (Finset.mem_filter.mp hv₁).2
        have hv'_mem : blockOf v' ∈ V c :=
          Finset.mem_image.mpr ⟨v', Finset.mem_filter.mpr ⟨Finset.mem_univ v', hcc'⟩, rfl⟩
        obtain ⟨a₁, ha₁, _⟩ := hv_inl v₁
        obtain ⟨a', ha', _⟩ := hv_inl v'
        have hadjG' : G'.Adj v₁.1 v'.1 := hadj.2.2
        rw [ha₁, ha'] at hadjG'
        have hdisj : Disjoint a₁.1 a'.1 := hadjG'.2
        have hb1 : blockOf v₁ = a₁.1 := by simp [blockOf, ha₁]
        have hb' : blockOf v' = a'.1 := by simp [blockOf, ha']
        exact ⟨blockOf v₁, hA, blockOf v', hv'_mem, by rw [hb1, hb']; exact hdisj⟩

end E19TutteBerge

namespace MaximalPeelUPlus

open Finset
open scoped Classical

/- ============================================================================
   SECTION 1: DEFINITIONS AND ELEMENTARY LINEAR HYPERGRAPH BOUNDS
   ============================================================================ -/





/-- **3-Line Maximal-Matching Degree-Drop Lemma** (ALL linear hypergraphs, uniform or non-uniform!):
Removing a maximal matching `M` from `K` drops `hitCount` by at least 1 for EVERY remaining block! -/
lemma maximal_matching_hit_drop {n : ℕ} {K M : Finset (Finset (Fin n))}
    (hmax : ((M ⊆ K ∧ ∀ _A₀ ∈ M, ∀ _B₀ ∈ M, _A₀ ≠ _B₀ → Disjoint _A₀ _B₀) ∧ ∀ _A₀ ∈ K \ M, ∃ _E₀ ∈ M, (_A₀ ∩ _E₀).Nonempty)) {A : Finset (Fin n)} (hA : A ∈ K \ M) :
    ((((K \ M)).erase A).filter (fun _B₀ => (A ∩ _B₀).Nonempty)).card + 1 ≤ (((K).erase A).filter (fun _B₀ => (A ∩ _B₀).Nonempty)).card := by
  obtain ⟨E, hEM, hAE⟩ := hmax.2 A hA
  have hEK : E ∈ K := hmax.1.1 hEM
  have hAnM : A ∉ M := (Finset.mem_sdiff.mp hA).2
  have hEA : E ≠ A := fun h => hAnM (h ▸ hEM)
  have hss : ((K \ M).erase A).filter (fun B => (A ∩ B).Nonempty) ⊂
      (K.erase A).filter (fun B => (A ∩ B).Nonempty) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro B hB
      obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
      obtain ⟨hBA, hBsdiff⟩ := Finset.mem_erase.mp hB1
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hBA, (Finset.mem_sdiff.mp hBsdiff).1⟩, hB2⟩
    · intro heq
      have hEin : E ∈ ((K \ M).erase A).filter (fun B => (A ∩ B).Nonempty) :=
        heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hEA, hEK⟩, hAE⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hEin).1).2).2 hEM
  exact Finset.card_lt_card hss

/-- Any matching `M₀ ⊆ K` extends to a maximal matching `M ⊆ K` with `M₀ ⊆ M`. -/
lemma exists_maximal_matching_superset {n : ℕ} (K : Finset (Finset (Fin n))) :
    ∀ (d : ℕ) (M₀ : Finset (Finset (Fin n))), K.card - M₀.card = d → (M₀ ⊆ K ∧ ∀ _A₀ ∈ M₀, ∀ _B₀ ∈ M₀, _A₀ ≠ _B₀ → Disjoint _A₀ _B₀) →
      ∃ M : Finset (Finset (Fin n)), ((M ⊆ K ∧ ∀ _A₀ ∈ M, ∀ _B₀ ∈ M, _A₀ ≠ _B₀ → Disjoint _A₀ _B₀) ∧ ∀ _A₀ ∈ K \ M, ∃ _E₀ ∈ M, (_A₀ ∩ _E₀).Nonempty) ∧ M₀ ⊆ M := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro M₀ hd hM₀
    by_cases hmax : ∀ A ∈ K \ M₀, ∃ E ∈ M₀, (A ∩ E).Nonempty
    · exact ⟨M₀, ⟨hM₀, hmax⟩, Finset.Subset.refl _⟩
    · push Not at hmax
      obtain ⟨A, hA, hAdisj⟩ := hmax
      obtain ⟨hAK, hAnM⟩ := Finset.mem_sdiff.mp hA
      have hM1 : ((insert A M₀) ⊆ K ∧ ∀ _A₀ ∈ (insert A M₀), ∀ _B₀ ∈ (insert A M₀), _A₀ ≠ _B₀ → Disjoint _A₀ _B₀) := by
        refine ⟨Finset.insert_subset hAK hM₀.1, ?_⟩
        intro X hX Y hY hXY
        rcases Finset.mem_insert.mp hX with rfl | hX' <;>
          rcases Finset.mem_insert.mp hY with rfl | hY'
        · exact (hXY rfl).elim
        · exact Finset.disjoint_iff_inter_eq_empty.mpr (hAdisj Y hY')
        · exact (Finset.disjoint_iff_inter_eq_empty.mpr (hAdisj X hX')).symm
        · exact hM₀.2 X hX' Y hY' hXY
      have hcard_le : M₀.card < K.card := by
        have hss : M₀ ⊂ K := Finset.ssubset_iff_subset_ne.mpr
          ⟨hM₀.1, fun h => hAnM (h ▸ hAK)⟩
        exact Finset.card_lt_card hss
      have hlt : K.card - (insert A M₀).card < d := by
        rw [Finset.card_insert_of_notMem hAnM]; omega
      obtain ⟨M, hMmax, hsub⟩ := ih _ hlt (insert A M₀) rfl hM1
      exact ⟨M, hMmax, (Finset.subset_insert A M₀).trans hsub⟩

/-- Adding a single matching color class `M` to a `(k)`-coloring of `K \ M` yields a `(k + 1)`-coloring of `K`. -/
lemma isColorable_of_peel_matching {n k : ℕ} {K M : Finset (Finset (Fin n))}
    (hM : (M ⊆ K ∧ ∀ _A₀ ∈ M, ∀ _B₀ ∈ M, _A₀ ≠ _B₀ → Disjoint _A₀ _B₀)) (hcol : (∃ col : {_A₀ // _A₀ ∈ (K \ M)} → Fin k, ∀ _A₀ _B₀ : {_A₀ // _A₀ ∈ (K \ M)}, _A₀ ≠ _B₀ → (_A₀.1 ∩ _B₀.1).Nonempty → col _A₀ ≠ col _B₀)) :
    (∃ col : {_A₀ // _A₀ ∈ K} → Fin (k + 1), ∀ _A₀ _B₀ : {_A₀ // _A₀ ∈ K}, _A₀ ≠ _B₀ → (_A₀.1 ∩ _B₀.1).Nonempty → col _A₀ ≠ col _B₀) := by
  obtain ⟨c, hc⟩ := hcol
  refine ⟨fun A => if h : A.1 ∈ M then Fin.last k else (c ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, h⟩⟩).castSucc, ?_⟩
  intro A B hAB hmeet
  by_cases hA : A.1 ∈ M <;> by_cases hB : B.1 ∈ M
  · exfalso
    have hdisj := hM.2 A.1 hA B.1 hB (fun h => hAB (Subtype.ext h))
    exact Finset.not_nonempty_iff_eq_empty.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj) hmeet
  · simp only [dif_pos hA, dif_neg hB]
    exact (Fin.castSucc_lt_last _).ne'
  · simp only [dif_neg hA, dif_pos hB]
    exact (Fin.castSucc_lt_last _).ne
  · simp only [dif_neg hA, dif_neg hB]
    intro heq
    have hce := Fin.castSucc_injective k heq
    exact hc ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hA⟩⟩ ⟨B.1, Finset.mem_sdiff.mpr ⟨B.2, hB⟩⟩
      (fun h => hAB (Subtype.ext (congrArg (fun z : ↥(K \ M) => z.1) h))) hmeet hce

/-- Trivial coloring when `K.card ≤ k`. -/
lemma isColorable_of_card_le {n k : ℕ} {K : Finset (Finset (Fin n))} (hle : K.card ≤ k) :
    (∃ col : {_A₀ // _A₀ ∈ K} → Fin k, ∀ _A₀ _B₀ : {_A₀ // _A₀ ∈ K}, _A₀ ≠ _B₀ → (_A₀.1 ∩ _B₀.1).Nonempty → col _A₀ ≠ col _B₀) := by
  let e := K.equivFin
  refine ⟨fun A => ⟨(e A).1, by omega⟩, fun A B hAB _ heq => ?_⟩
  dsimp only at heq
  have hv : (e A).1 = (e B).1 := congrArg (fun x : Fin k => x.1) heq
  exact hAB (e.injective (Fin.ext hv))

/-- Coloring from a disjoint pair-matching of size `K.card - k` when `k < K.card ≤ 2 * k`. -/
lemma isColorable_of_pair_matching {n k : ℕ} {K : Finset (Finset (Fin n))}
    (hgt : k < K.card) (hle : K.card ≤ 2 * k)
    (L R : Fin (K.card - k) → Finset (Fin n))
    (hL : ∀ i, L i ∈ K) (hR : ∀ i, R i ∈ K)
    (hLinj : Function.Injective L) (hRinj : Function.Injective R)
    (hLR : ∀ i j, L i ≠ R j) (hdisj : ∀ i, Disjoint (L i) (R i)) :
    (∃ col : {_A₀ // _A₀ ∈ K} → Fin k, ∀ _A₀ _B₀ : {_A₀ // _A₀ ∈ K}, _A₀ ≠ _B₀ → (_A₀.1 ∩ _B₀.1).Nonempty → col _A₀ ≠ col _B₀) := by
  let p := K.card - k
  let PL : Finset (Finset (Fin n)) := Finset.univ.image L
  let PR : Finset (Finset (Fin n)) := Finset.univ.image R
  have hPL_sub : PL ⊆ K := by
    intro A hA; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA; exact hL i
  have hPR_sub : PR ⊆ K := by
    intro A hA; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA; exact hR i
  have hdisj_LR : Disjoint PL PR := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp h2
    exact hLR i j hEq.symm
  have hPL_card : PL.card = p := by
    rw [Finset.card_image_of_injective _ hLinj, Finset.card_univ, Fintype.card_fin]
  have hPR_card : PR.card = p := by
    rw [Finset.card_image_of_injective _ hRinj, Finset.card_univ, Fintype.card_fin]
  let U := K \ (PL ∪ PR)
  have hU_card : U.card = k - p := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hPL_sub hPR_sub),
        Finset.card_union_of_disjoint hdisj_LR, hPL_card, hPR_card]
    omega
  let eU := U.equivFin
  let hcol_aux : ∀ A ∈ K, Fin k := fun A hAK =>
    if h1 : ∃ i : Fin p, L i = A then ⟨h1.choose.1, by omega⟩
    else if h2 : ∃ j : Fin p, R j = A then ⟨h2.choose.1, by omega⟩
    else
      have hAU : A ∈ U := by
        refine Finset.mem_sdiff.mpr ⟨hAK, ?_⟩
        simp only [PL, PR, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
        exact ⟨h1, h2⟩
      ⟨p + (eU ⟨A, hAU⟩).1, by have := (eU ⟨A, hAU⟩).2; omega⟩
  refine ⟨fun A => hcol_aux A.1 A.2, ?_⟩
  intro A B hAB hmeet heq
  have hAB_val : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
  dsimp only [hcol_aux] at heq
  split_ifs at heq with hA1 hB1 hB2 hA2 hB1' hB2' hB1'' hB2''
  · have hi : hA1.choose = hB1.choose := Fin.ext (congrArg (fun x : Fin k => x.1) heq)
    exact hAB_val (hA1.choose_spec.symm.trans (by rw [hi]; exact hB1.choose_spec))
  · have hi : hA1.choose = hB2.choose := Fin.ext (congrArg (fun x : Fin k => x.1) heq)
    have hdisj' := hdisj hA1.choose
    rw [hA1.choose_spec, hi, hB2.choose_spec] at hdisj'
    exact Finset.not_nonempty_iff_eq_empty.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj') hmeet
  · have hlt := hA1.choose.2
    have hv := congrArg (fun x : Fin k => x.1) heq; dsimp only at hv; omega
  · have hi : hA2.choose = hB1'.choose := Fin.ext (congrArg (fun x : Fin k => x.1) heq)
    have hdisj' := (hdisj hA2.choose).symm
    rw [hA2.choose_spec, hi, hB1'.choose_spec] at hdisj'
    exact Finset.not_nonempty_iff_eq_empty.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj') hmeet
  · have hi : hA2.choose = hB2'.choose := Fin.ext (congrArg (fun x : Fin k => x.1) heq)
    exact hAB_val (hA2.choose_spec.symm.trans (by rw [hi]; exact hB2'.choose_spec))
  · have hlt := hA2.choose.2
    have hv := congrArg (fun x : Fin k => x.1) heq; dsimp only at hv; omega
  · have hlt := hB1''.choose.2
    have hv := congrArg (fun x : Fin k => x.1) heq; dsimp only at hv; omega
  · have hlt := hB2''.choose.2
    have hv := congrArg (fun x : Fin k => x.1) heq; dsimp only at hv; omega
  · have hv := congrArg (fun x : Fin k => x.1) heq; dsimp only at hv
    have heU : eU ⟨A.1, _⟩ = eU ⟨B.1, _⟩ := Fin.ext (by omega)
    exact hAB_val (congrArg (fun x : ↥U => x.1) (eU.injective heU))

/-- Degree bound in an `r`-uniform linear hypergraph inside a vertex subset `W`. -/
lemma deg_le_div_in_subset {n r : ℕ} (hr : 2 ≤ r) {K : Finset (Finset (Fin n))}
    {W : Finset (Fin n)}
    (hunif : ∀ B ∈ K, B.card = r)
    (hsubW : ∀ B ∈ K, B ⊆ W)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1)
    (v : Fin n) :
    (K.filter (fun B => v ∈ B)).card ≤ (W.card - 1) / (r - 1) := by
  let Iv := K.filter (fun B => v ∈ B)
  by_cases hIv0 : Iv.card = 0
  · rw [hIv0]; exact Nat.zero_le _
  have hvW : v ∈ W := by
    obtain ⟨B, hB⟩ := Finset.card_pos.mp (by omega : 0 < Iv.card)
    exact hsubW B (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hB).2
  have hpw : (Iv : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v) := by
    intro B₁ h1 B₂ h2 hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    have hxv : x ≠ v := (Finset.mem_erase.mp hx1).1
    have hxB1 : x ∈ B₁ := (Finset.mem_erase.mp hx1).2
    have hxB2 : x ∈ B₂ := (Finset.mem_erase.mp hx2).2
    have hvB1 : v ∈ B₁ := (Finset.mem_filter.mp h1).2
    have hvB2 : v ∈ B₂ := (Finset.mem_filter.mp h2).2
    have hsub : ({x, v} : Finset (Fin n)) ⊆ B₁ ∩ B₂ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
    have hc2 : 2 ≤ (B₁ ∩ B₂).card := (Finset.card_pair hxv).symm ▸ Finset.card_le_card hsub
    have hle1 := hlin B₁ (Finset.mem_filter.mp h1).1 B₂ (Finset.mem_filter.mp h2).1 hne
    omega
  have hbiU_sub : Iv.biUnion (fun B => B.erase v) ⊆ W.erase v := by
    intro x hx
    obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxB).1,
      hsubW B (Finset.mem_filter.mp hB).1 (Finset.mem_erase.mp hxB).2⟩
  have hsum : Iv.card * (r - 1) ≤ W.card - 1 := by
    calc Iv.card * (r - 1)
        = ∑ B ∈ Iv, (B.erase v).card := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun B hB => ?_
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hB).2,
              hunif B (Finset.mem_filter.mp hB).1]
      _ = (Iv.biUnion (fun B => B.erase v)).card := (Finset.card_biUnion hpw).symm
      _ ≤ (W.erase v).card := Finset.card_le_card hbiU_sub
      _ = W.card - 1 := Finset.card_erase_of_mem hvW
  exact Nat.le_div_iff_mul_le (by omega) |>.mpr hsum

/-- Global `hitCount` upper bound in an `r`-uniform linear hypergraph on `Fin n`. -/
lemma hitCount_le_uniform {n r : ℕ} (hr : 2 ≤ r) {K : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K, B.card = r)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1)
    {A : Finset (Fin n)} (hA : A ∈ K) :
    (((K).erase A).filter (fun _B₀ => (A ∩ _B₀).Nonempty)).card ≤ r * ((n - r) / (r - 1)) := by
  have hsub : (K.erase A).filter (fun B => (A ∩ B).Nonempty) ⊆
      A.biUnion (fun v => (K.erase A).filter (fun B => v ∈ B)) := by
    intro B hB
    obtain ⟨hBe, hmeet⟩ := Finset.mem_filter.mp hB
    obtain ⟨v, hv⟩ := hmeet
    exact Finset.mem_biUnion.mpr ⟨v, (Finset.mem_inter.mp hv).1,
      Finset.mem_filter.mpr ⟨hBe, (Finset.mem_inter.mp hv).2⟩⟩
  have hdeg : ∀ v ∈ A, ((K.erase A).filter (fun B => v ∈ B)).card ≤ (n - r) / (r - 1) := by
    intro v hvA
    have h1 := deg_le_div_in_subset hr hunif (fun _ _ => Finset.subset_univ _) hlin v
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have hA_mem : A ∈ K.filter (fun B => v ∈ B) := Finset.mem_filter.mpr ⟨hA, hvA⟩
    have herase_eq : (K.erase A).filter (fun B => v ∈ B) = (K.filter (fun B => v ∈ B)).erase A := by
      ext B; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [herase_eq, Finset.card_erase_of_mem hA_mem]
    have hdiv : (n - 1) / (r - 1) - 1 = (n - r) / (r - 1) := by
      by_cases hnr : r ≤ n
      · have h2 : n - 1 = (n - r) + (r - 1) := by omega
        rw [h2, Nat.add_div_right _ (by omega : 0 < r - 1), Nat.add_sub_cancel]
      · have h1' : n - 1 < r - 1 := by omega
        have h2' : n - r = 0 := by omega
        rw [Nat.div_eq_of_lt h1', h2', Nat.zero_div]
    omega
  calc (((K).erase A).filter (fun _B₀ => (A ∩ _B₀).Nonempty)).card
      ≤ (A.biUnion (fun v => (K.erase A).filter (fun B => v ∈ B))).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ A, ((K.erase A).filter (fun B => v ∈ B)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ A, ((n - r) / (r - 1)) := Finset.sum_le_sum hdeg
    _ = A.card * ((n - r) / (r - 1)) := by rw [Finset.sum_const, smul_eq_mul]
    _ = r * ((n - r) / (r - 1)) := by rw [hunif A hA]

/-- Total block count bound in an `r`-uniform linear hypergraph on `Fin n`. -/
lemma card_le_of_uniform_linear {n r : ℕ} (hr : 2 ≤ r) {K : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K, B.card = r)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) :
    K.card ≤ (n * ((n - 1) / (r - 1))) / r := by
  have hsum : K.card * r ≤ n * ((n - 1) / (r - 1)) := by
    calc K.card * r
        = ∑ B ∈ K, B.card := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun B hB => (hunif B hB).symm
      _ = ∑ B ∈ K, ∑ v ∈ (Finset.univ : Finset (Fin n)), (if v ∈ B then 1 else 0) := by
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [← Finset.card_filter]; congr 1; ext v; simp
      _ = ∑ v ∈ (Finset.univ : Finset (Fin n)), ∑ B ∈ K, (if v ∈ B then 1 else 0) := Finset.sum_comm
      _ = ∑ v ∈ (Finset.univ : Finset (Fin n)), (K.filter (fun B => v ∈ B)).card := by
          refine Finset.sum_congr rfl fun v _ => by rw [← Finset.card_filter]
      _ ≤ ∑ _v ∈ (Finset.univ : Finset (Fin n)), ((n - 1) / (r - 1)) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have h1 := deg_le_div_in_subset hr hunif (fun _ _ => Finset.subset_univ _) hlin v
          simpa using h1
      _ = n * ((n - 1) / (r - 1)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.le_div_iff_mul_le (by omega) |>.mpr hsum

/-- Pairwise-intersecting `r`-uniform linear family inside `W` has size `≤ max ((|W| - 1)/(r - 1)) (r^2 - r + 1)`. -/
lemma pairwise_intersecting_card_le {n r : ℕ} (hr : 2 ≤ r) {I : Finset (Finset (Fin n))}
    {W : Finset (Fin n)}
    (hunif : ∀ B ∈ I, B.card = r)
    (hsubW : ∀ B ∈ I, B ⊆ W)
    (hlin : ∀ B₁ ∈ I, ∀ B₂ ∈ I, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1)
    (hint : ∀ B₁ ∈ I, ∀ B₂ ∈ I, (B₁ ∩ B₂).Nonempty) :
    I.card ≤ max ((W.card - 1) / (r - 1)) (r * r - r + 1) := by
  by_cases hstar : ∃ v : Fin n, ∀ B ∈ I, v ∈ B
  · obtain ⟨v, hv⟩ := hstar
    have heq : I.filter (fun B => v ∈ B) = I := Finset.filter_true_of_mem hv
    have hdeg := deg_le_div_in_subset hr hunif hsubW hlin v
    rw [heq] at hdeg
    exact hdeg.trans (le_max_left _ _)
  · push Not at hstar
    by_cases hI0 : I = ∅
    · subst hI0; simp
    obtain ⟨E₀, hE₀⟩ := Finset.nonempty_iff_ne_empty.mpr hI0
    have hdeg_le : ∀ v ∈ E₀, ((I.erase E₀).filter (fun B => v ∈ B)).card ≤ r - 1 := by
      intro v hvE₀
      obtain ⟨Ev, hEv, hvNot⟩ := hstar v
      have hEv_ne : Ev ≠ E₀ := fun h => hvNot (h ▸ hvE₀)
      -- Every B in I.erase E₀ containing v hits Ev \ {w₀} (at most |Ev| = r vertices; wait: E₀ itself hits Ev!)
      obtain ⟨w₀, hw₀⟩ := hint E₀ hE₀ Ev hEv
      have hw₀E₀ : w₀ ∈ E₀ := (Finset.mem_inter.mp hw₀).1
      have hw₀Ev : w₀ ∈ Ev := (Finset.mem_inter.mp hw₀).2
      have hv_ne_w₀ : v ≠ w₀ := fun h => hvNot (h ▸ hw₀Ev)
      let S := (I.erase E₀).filter (fun B => v ∈ B)
      have hmap : ∀ B ∈ S, ∃ w ∈ Ev.erase w₀, w ∈ B := by
        intro B hB
        have hBI : B ∈ I := (Finset.mem_erase.mp (Finset.mem_filter.mp hB).1).2
        have hBne : B ≠ E₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hB).1).1
        have hvB : v ∈ B := (Finset.mem_filter.mp hB).2
        obtain ⟨w, hw⟩ := hint B hBI Ev hEv
        have hwB : w ∈ B := (Finset.mem_inter.mp hw).1
        have hwEv : w ∈ Ev := (Finset.mem_inter.mp hw).2
        have hww₀ : w ≠ w₀ := by
          intro h; subst h
          have hsub : ({v, w} : Finset (Fin n)) ⊆ B ∩ E₀ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
          have hc2 : 2 ≤ (B ∩ E₀).card := (Finset.card_pair hv_ne_w₀).symm ▸ Finset.card_le_card hsub
          have hle1 := hlin B hBI E₀ hE₀ hBne
          omega
        exact ⟨w, Finset.mem_erase.mpr ⟨hww₀, hwEv⟩, hwB⟩
      have hle_ev : S.card ≤ (Ev.erase w₀).card := by
        refine Finset.card_le_card_of_injOn (fun B => if h : B ∈ S then (hmap B h).choose else v) ?_ ?_
        · intro B hB; have hB' : B ∈ S := Finset.mem_coe.mp hB
          change (if h : B ∈ S then (hmap B h).choose else v) ∈ Ev.erase w₀
          rw [dif_pos hB']; exact (hmap B hB').choose_spec.1
        · intro B₁ h1 B₂ h2 heq
          have h1' : B₁ ∈ S := Finset.mem_coe.mp h1
          have h2' : B₂ ∈ S := Finset.mem_coe.mp h2
          dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
          set w := (hmap B₁ h1').choose
          have hwB1 : w ∈ B₁ := (hmap B₁ h1').choose_spec.2
          have hwB2 : w ∈ B₂ := heq ▸ (hmap B₂ h2').choose_spec.2
          have hwEv : w ∈ Ev := (Finset.mem_erase.mp (hmap B₁ h1').choose_spec.1).2
          have hvw : v ≠ w := fun h => hvNot (h ▸ hwEv)
          by_contra hne
          have hsub : ({v, w} : Finset (Fin n)) ⊆ B₁ ∩ B₂ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1').2, (Finset.mem_filter.mp h2').2⟩
            · exact Finset.mem_inter.mpr ⟨hwB1, hwB2⟩
          have hc2 : 2 ≤ (B₁ ∩ B₂).card := (Finset.card_pair hvw).symm ▸ Finset.card_le_card hsub
          have hle1 := hlin B₁ (Finset.mem_erase.mp (Finset.mem_filter.mp h1').1).2
            B₂ (Finset.mem_erase.mp (Finset.mem_filter.mp h2').1).2 hne
          omega
      rw [Finset.card_erase_of_mem hw₀Ev, hunif Ev hEv] at hle_ev
      exact hle_ev
    have hcover : I.erase E₀ ⊆ E₀.biUnion (fun v => (I.erase E₀).filter (fun B => v ∈ B)) := by
      intro B hB
      obtain ⟨w, hw⟩ := hint E₀ hE₀ B (Finset.mem_erase.mp hB).2
      exact Finset.mem_biUnion.mpr ⟨w, (Finset.mem_inter.mp hw).1,
        Finset.mem_filter.mpr ⟨hB, (Finset.mem_inter.mp hw).2⟩⟩
    have hcard_er : (I.erase E₀).card ≤ r * (r - 1) := by
      calc (I.erase E₀).card
          ≤ (E₀.biUnion (fun v => (I.erase E₀).filter (fun B => v ∈ B))).card := Finset.card_le_card hcover
        _ ≤ ∑ v ∈ E₀, ((I.erase E₀).filter (fun B => v ∈ B)).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ E₀, (r - 1) := Finset.sum_le_sum hdeg_le
        _ = E₀.card * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ = r * (r - 1) := by rw [hunif E₀ hE₀]
    have hI_card : I.card = (I.erase E₀).card + 1 := (Finset.card_erase_add_one hE₀).symm
    have hmul : r * (r - 1) + 1 = r * r - r + 1 := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    exact (by omega : I.card ≤ r * r - r + 1).trans (le_max_right _ _)

/-- **Cross-Disjoint Bound**: Every `E ∈ J` hitting both disjoint `r`-sets `A, B` in a linear family gives `|J| ≤ r^2`. -/
lemma cross_disjoint_card_le {n r : ℕ} {J : Finset (Finset (Fin n))} {A B : Finset (Fin n)}
    (hAcard : A.card = r) (hBcard : B.card = r) (hdisj : Disjoint A B)
    (hlin : ∀ E₁ ∈ J, ∀ E₂ ∈ J, E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1)
    (hhitA : ∀ E ∈ J, (E ∩ A).Nonempty)
    (hhitB : ∀ E ∈ J, (E ∩ B).Nonempty) :
    J.card ≤ r * r := by
  by_cases hJ0 : J = ∅
  · subst hJ0; simp
  obtain ⟨E₀, hE₀⟩ := Finset.nonempty_iff_ne_empty.mpr hJ0
  let defP : Fin n × Fin n := ((hhitA E₀ hE₀).choose, (hhitB E₀ hE₀).choose)
  have hle : J.card ≤ (A ×ˢ B).card := by
    refine Finset.card_le_card_of_injOn
      (fun E => if h : E ∈ J then ((hhitA E h).choose, (hhitB E h).choose) else defP) ?_ ?_
    · intro E hE
      have hE' : E ∈ J := Finset.mem_coe.mp hE
      change (if h : E ∈ J then ((hhitA E h).choose, (hhitB E h).choose) else defP) ∈ A ×ˢ B
      rw [dif_pos hE', Finset.mem_product]
      exact ⟨(Finset.mem_inter.mp (hhitA E hE').choose_spec).2,
             (Finset.mem_inter.mp (hhitB E hE').choose_spec).2⟩
    · intro E₁ h1 E₂ h2 heq
      have h1' : E₁ ∈ J := Finset.mem_coe.mp h1
      have h2' : E₂ ∈ J := Finset.mem_coe.mp h2
      dsimp only at heq; rw [dif_pos h1', dif_pos h2', Prod.mk.injEq] at heq
      set a := (hhitA E₁ h1').choose
      set b := (hhitB E₁ h1').choose
      have ha1 : a ∈ E₁ := (Finset.mem_inter.mp (hhitA E₁ h1').choose_spec).1
      have haA : a ∈ A := (Finset.mem_inter.mp (hhitA E₁ h1').choose_spec).2
      have hb1 : b ∈ E₁ := (Finset.mem_inter.mp (hhitB E₁ h1').choose_spec).1
      have hbB : b ∈ B := (Finset.mem_inter.mp (hhitB E₁ h1').choose_spec).2
      have ha2 : a ∈ E₂ := heq.1 ▸ (Finset.mem_inter.mp (hhitA E₂ h2').choose_spec).1
      have hb2 : b ∈ E₂ := heq.2 ▸ (Finset.mem_inter.mp (hhitB E₂ h2').choose_spec).1
      have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj haA (h ▸ hbB)
      by_contra hne
      have hsub : ({a, b} : Finset (Fin n)) ⊆ E₁ ∩ E₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
      have hc2 : 2 ≤ (E₁ ∩ E₂).card := (Finset.card_pair hab).symm ▸ Finset.card_le_card hsub
      have hle1 := hlin E₁ h1' E₂ h2' hne
      omega
  rw [Finset.card_product, hAcard, hBcard] at hle
  exact hle

/-- **8-Line Transversal Intersecting Family Lemma (`|I| ≤ M(r) = max((r-1)^2, r^2 - r - 2)`):**
Any pairwise-intersecting `r`-uniform linear family `I` (`r ≥ 3`) whose blocks all hit two disjoint
`r`-sets `A, B` in singletons (`|E ∩ A| = 1`, `|E ∩ B| = 1`) has size at most `max((r-1)^2, r^2 - r - 2)`! -/

lemma transversal_intersecting_card_le_sq {n r : ℕ} (hr : 3 ≤ r)
    {I : Finset (Finset (Fin n))} {A B : Finset (Fin n)}
    (hAcard : A.card = r) (hBcard : B.card = r) (hdisj : Disjoint A B)
    (hunif : ∀ E ∈ I, E.card = r)
    (hlin : ∀ E₁ ∈ I, ∀ E₂ ∈ I, E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1)
    (hint : ∀ E₁ ∈ I, ∀ E₂ ∈ I, (E₁ ∩ E₂).Nonempty)
    (hEA1 : ∀ E ∈ I, (E ∩ A).card = 1)
    (hEB1 : ∀ E ∈ I, (E ∩ B).card = 1) :
    I.card ≤ (r - 1) * (r - 1) := by
  have hstar_le : r ≤ (r - 1) * (r - 1) := by
    have : (r - 1) * (r - 1) ≥ 2 * (r - 1) := Nat.mul_le_mul_right (r - 1) (by omega)
    omega
  -- Case 1: star on A
  by_cases hstarA : ∃ a ∈ A, ∀ E ∈ I, a ∈ E
  · obtain ⟨a, haA, haAll⟩ := hstarA
    have hleB : I.card ≤ B.card := by
      refine Finset.card_le_card_of_injOn
        (fun E => if h : E ∈ I then (Finset.card_pos.mp (by rw [hEB1 E h]; omega)).choose else a) ?_ ?_
      · intro E hE
        have hE' : E ∈ I := Finset.mem_coe.mp hE
        change (if h : E ∈ I then (Finset.card_pos.mp (by rw [hEB1 E h]; omega)).choose else a) ∈ B
        rw [dif_pos hE']
        exact (Finset.mem_inter.mp (Finset.card_pos.mp (by rw [hEB1 E hE']; omega)).choose_spec).2
      · intro E₁ h1 E₂ h2 heq
        have h1' : E₁ ∈ I := Finset.mem_coe.mp h1
        have h2' : E₂ ∈ I := Finset.mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        set b := (Finset.card_pos.mp (by rw [hEB1 E₁ h1']; omega)).choose
        have hb1 : b ∈ E₁ := (Finset.mem_inter.mp (Finset.card_pos.mp (by rw [hEB1 E₁ h1']; omega)).choose_spec).1
        have hbB : b ∈ B := (Finset.mem_inter.mp (Finset.card_pos.mp (by rw [hEB1 E₁ h1']; omega)).choose_spec).2
        have hb2 : b ∈ E₂ := heq ▸ (Finset.mem_inter.mp (Finset.card_pos.mp (by rw [hEB1 E₂ h2']; omega)).choose_spec).1
        have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj haA (h ▸ hbB)
        by_contra hne
        have hsub : ({a, b} : Finset (Fin n)) ⊆ E₁ ∩ E₂ := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨haAll E₁ h1', haAll E₂ h2'⟩
          · exact Finset.mem_inter.mpr ⟨hb1, hb2⟩
        have hc2 : 2 ≤ (E₁ ∩ E₂).card := (Finset.card_pair hab).symm ▸ Finset.card_le_card hsub
        have hle1 := hlin E₁ h1' E₂ h2' hne
        omega
    rw [hBcard] at hleB
    exact hleB.trans hstar_le
  -- Case 2: star on B
  by_cases hstarB : ∃ b ∈ B, ∀ E ∈ I, b ∈ E
  · obtain ⟨b, hbB, hbAll⟩ := hstarB
    have hleA : I.card ≤ A.card := by
      refine Finset.card_le_card_of_injOn
        (fun E => if h : E ∈ I then (Finset.card_pos.mp (by rw [hEA1 E h]; omega)).choose else b) ?_ ?_
      · intro E hE
        have hE' : E ∈ I := Finset.mem_coe.mp hE
        change (if h : E ∈ I then (Finset.card_pos.mp (by rw [hEA1 E h]; omega)).choose else b) ∈ A
        rw [dif_pos hE']
        exact (Finset.mem_inter.mp (Finset.card_pos.mp (by rw [hEA1 E hE']; omega)).choose_spec).2
      · intro E₁ h1 E₂ h2 heq
        have h1' : E₁ ∈ I := Finset.mem_coe.mp h1
        have h2' : E₂ ∈ I := Finset.mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        set a := (Finset.card_pos.mp (by rw [hEA1 E₁ h1']; omega)).choose
        have ha1 : a ∈ E₁ := (Finset.mem_inter.mp (Finset.card_pos.mp (by rw [hEA1 E₁ h1']; omega)).choose_spec).1
        have haA : a ∈ A := (Finset.mem_inter.mp (Finset.card_pos.mp (by rw [hEA1 E₁ h1']; omega)).choose_spec).2
        have ha2 : a ∈ E₂ := heq ▸ (Finset.mem_inter.mp (Finset.card_pos.mp (by rw [hEA1 E₂ h2']; omega)).choose_spec).1
        have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj haA (h ▸ hbB)
        by_contra hne
        have hsub : ({a, b} : Finset (Fin n)) ⊆ E₁ ∩ E₂ := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨ha1, ha2⟩
          · exact Finset.mem_inter.mpr ⟨hbAll E₁ h1', hbAll E₂ h2'⟩
        have hc2 : 2 ≤ (E₁ ∩ E₂).card := (Finset.card_pair hab).symm ▸ Finset.card_le_card hsub
        have hle1 := hlin E₁ h1' E₂ h2' hne
        omega
    rw [hAcard] at hleA
    exact hleA.trans hstar_le
  -- Case 3: neither star on A nor star on B
  push Not at hstarA hstarB
  -- Helper: for any a ∈ A and any E_out ∈ I with a ∉ E_out, each block through a hits a distinct vertex of E_out \ A
  have hhit_inj : ∀ a ∈ A, ∀ E_out ∈ I, a ∉ E_out →
      (I.filter (fun E => a ∈ E)).card ≤ (E_out \ A).card ∧
      ((I.filter (fun E => a ∈ E)).card = (E_out \ A).card →
        ∀ w ∈ E_out \ A, ∃ E ∈ I, a ∈ E ∧ w ∈ E) := by
    intro a haA E_out hEout haNot
    let Sa := I.filter (fun E => a ∈ E)
    have hmap : ∀ E ∈ Sa, ∃ w ∈ E_out \ A, w ∈ E := by
      intro E hE
      have hEI := (Finset.mem_filter.mp hE).1
      have haE := (Finset.mem_filter.mp hE).2
      obtain ⟨w, hw⟩ := hint E hEI E_out hEout
      have hwE := (Finset.mem_inter.mp hw).1
      have hwEo := (Finset.mem_inter.mp hw).2
      have hwNotA : w ∉ A := by
        intro hwA
        have hwa : w = a := Finset.card_le_one.mp (by rw [hEA1 E hEI])
          w (Finset.mem_inter.mpr ⟨hwE, hwA⟩) a (Finset.mem_inter.mpr ⟨haE, haA⟩)
        exact haNot (hwa ▸ hwEo)
      exact ⟨w, Finset.mem_sdiff.mpr ⟨hwEo, hwNotA⟩, hwE⟩
    let f : Finset (Fin n) → Fin n := fun E => if h : E ∈ Sa then (hmap E h).choose else a
    have hf_maps : Set.MapsTo f (Sa : Set (Finset (Fin n))) ((E_out \ A : Finset (Fin n)) : Set (Fin n)) := by
      intro E hE; have hE' : E ∈ Sa := Finset.mem_coe.mp hE
      change f E ∈ E_out \ A; dsimp only [f]; rw [dif_pos hE']; exact (hmap E hE').choose_spec.1
    have hf_inj : Set.InjOn f Sa := by
      intro E₁ h1 E₂ h2 heq
      have h1' : E₁ ∈ Sa := Finset.mem_coe.mp h1
      have h2' : E₂ ∈ Sa := Finset.mem_coe.mp h2
      dsimp only [f] at heq; rw [dif_pos h1', dif_pos h2'] at heq
      set w := (hmap E₁ h1').choose
      have hw1 : w ∈ E₁ := (hmap E₁ h1').choose_spec.2
      have hw2 : w ∈ E₂ := heq ▸ (hmap E₂ h2').choose_spec.2
      have hwNotA : w ∉ A := (Finset.mem_sdiff.mp (hmap E₁ h1').choose_spec.1).2
      have haw : a ≠ w := fun h => hwNotA (h ▸ haA)
      by_contra hne
      have hsub : ({a, w} : Finset (Fin n)) ⊆ E₁ ∩ E₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1').2, (Finset.mem_filter.mp h2').2⟩
        · exact Finset.mem_inter.mpr ⟨hw1, hw2⟩
      have hc2 : 2 ≤ (E₁ ∩ E₂).card := (Finset.card_pair haw).symm ▸ Finset.card_le_card hsub
      have hle1 := hlin E₁ (Finset.mem_filter.mp h1').1 E₂ (Finset.mem_filter.mp h2').1 hne
      omega
    have hle := Finset.card_le_card_of_injOn f hf_maps hf_inj
    refine ⟨hle, fun heq w hw => ?_⟩
    have himg_sub : Sa.image f ⊆ E_out \ A := by
      intro x hx; obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hx; exact hf_maps (Finset.mem_coe.mpr hE)
    have himg_eq : Sa.image f = E_out \ A :=
      Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injOn hf_inj, heq])
    obtain ⟨E, hESa, hfE⟩ := Finset.mem_image.mp (himg_eq.symm ▸ hw)
    dsimp only [f] at hfE; rw [dif_pos hESa] at hfE
    exact ⟨E, (Finset.mem_filter.mp hESa).1, (Finset.mem_filter.mp hESa).2, hfE ▸ (hmap E hESa).choose_spec.2⟩
  have hEo_card : ∀ E ∈ I, (E \ A).card = r - 1 := by
    intro E hE
    rw [Finset.card_sdiff, hunif E hE, Finset.inter_comm, hEA1 E hE]
  have hdegA : ∀ a ∈ A, (I.filter (fun E => a ∈ E)).card ≤ r - 1 := by
    intro a haA
    obtain ⟨Eo, hEo, haNot⟩ := hstarA a haA
    have h1 := (hhit_inj a haA Eo hEo haNot).1
    rw [hEo_card Eo hEo] at h1; exact h1
  have hdegB : ∀ b ∈ B, (I.filter (fun E => b ∈ E)).card ≤ r - 1 := by
    intro b hbB
    obtain ⟨Eo, hEo, hbNot⟩ := hstarB b hbB
    let Sb := I.filter (fun E => b ∈ E)
    have hmap : ∀ E ∈ Sb, ∃ w ∈ Eo \ B, w ∈ E := by
      intro E hE
      have hEI := (Finset.mem_filter.mp hE).1
      have hbE := (Finset.mem_filter.mp hE).2
      obtain ⟨w, hw⟩ := hint E hEI Eo hEo
      have hwE := (Finset.mem_inter.mp hw).1
      have hwEo := (Finset.mem_inter.mp hw).2
      have hwNotB : w ∉ B := by
        intro hwB
        have hwb : w = b := Finset.card_le_one.mp (by rw [hEB1 E hEI])
          w (Finset.mem_inter.mpr ⟨hwE, hwB⟩) b (Finset.mem_inter.mpr ⟨hbE, hbB⟩)
        exact hbNot (hwb ▸ hwEo)
      exact ⟨w, Finset.mem_sdiff.mpr ⟨hwEo, hwNotB⟩, hwE⟩
    have hle : Sb.card ≤ (Eo \ B).card := by
      refine Finset.card_le_card_of_injOn (fun E => if h : E ∈ Sb then (hmap E h).choose else b) ?_ ?_
      · intro E hE; have hE' : E ∈ Sb := Finset.mem_coe.mp hE
        change (if h : E ∈ Sb then (hmap E h).choose else b) ∈ Eo \ B
        rw [dif_pos hE']; exact (hmap E hE').choose_spec.1
      · intro E₁ h1 E₂ h2 heq
        have h1' : E₁ ∈ Sb := Finset.mem_coe.mp h1
        have h2' : E₂ ∈ Sb := Finset.mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        set w := (hmap E₁ h1').choose
        have hw1 := (hmap E₁ h1').choose_spec.2
        have hw2 : w ∈ E₂ := heq ▸ (hmap E₂ h2').choose_spec.2
        have hbw : b ≠ w := fun h => (Finset.mem_sdiff.mp (hmap E₁ h1').choose_spec.1).2 (show w ∈ B from h ▸ hbB)
        by_contra hne
        have hsub : ({b, w} : Finset (Fin n)) ⊆ E₁ ∩ E₂ := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1').2, (Finset.mem_filter.mp h2').2⟩
          · exact Finset.mem_inter.mpr ⟨hw1, hw2⟩
        have hc2 : 2 ≤ (E₁ ∩ E₂).card := (Finset.card_pair hbw).symm ▸ Finset.card_le_card hsub
        have hle1 := hlin E₁ (Finset.mem_filter.mp h1').1 E₂ (Finset.mem_filter.mp h2').1 hne
        omega
    rw [Finset.card_sdiff, hunif Eo hEo, Finset.inter_comm, hEB1 Eo hEo] at hle
    exact hle
  -- Sum of degrees on A equals I.card
  have hsumA : ∑ a ∈ A, (I.filter (fun E => a ∈ E)).card = I.card := by
    calc ∑ a ∈ A, (I.filter (fun E => a ∈ E)).card
        = ∑ a ∈ A, ∑ E ∈ I, (if a ∈ E then 1 else 0) :=
          Finset.sum_congr rfl fun a _ => by rw [Finset.card_filter]
      _ = ∑ E ∈ I, ∑ a ∈ A, (if a ∈ E then 1 else 0) := Finset.sum_comm
      _ = ∑ E ∈ I, (E ∩ A).card := by
          refine Finset.sum_congr rfl fun E _ => ?_
          rw [← Finset.card_filter]; congr 1; ext a; simp [Finset.mem_inter, and_comm]
      _ = ∑ _E ∈ I, 1 := Finset.sum_congr rfl fun E hE => hEA1 E hE
      _ = I.card := by simp
  -- Let T = {a ∈ A : deg_I(a) = r - 1}
  let T := A.filter (fun a => (I.filter (fun E => a ∈ E)).card = r - 1)
  have hT_le : T.card ≤ r := (Finset.card_le_card (Finset.filter_subset _ _)).trans (le_of_eq hAcard)
  -- Helper: if E_0 ∈ I has a_0 ∈ E_0 ∩ A and b_0 ∈ E_0 ∩ B, then every a ∈ T \ {a_0} has a distinct block through {a, b_0}
  have hT_boost : ∀ E₀ ∈ I, ∀ a₀ ∈ A, a₀ ∈ E₀ → (T.erase a₀).card + 1 ≤ r - 1 := by
    intro E₀ hE₀ a₀ ha₀A ha₀E₀
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by rw [hEB1 E₀ hE₀]; omega)
    have hb₀E₀ := (Finset.mem_inter.mp hb₀).1
    have hb₀B := (Finset.mem_inter.mp hb₀).2
    have hb₀_in_sdiff : b₀ ∈ E₀ \ A :=
      Finset.mem_sdiff.mpr ⟨hb₀E₀, fun h => Finset.disjoint_left.mp hdisj h hb₀B⟩
    have hforT : ∀ a ∈ T.erase a₀, ∃ E ∈ I, a ∈ E ∧ b₀ ∈ E := by
      intro a ha
      obtain ⟨haa₀, haT⟩ := Finset.mem_erase.mp ha
      have haA := (Finset.mem_filter.mp haT).1
      have haDeg := (Finset.mem_filter.mp haT).2
      have haNotE₀ : a ∉ E₀ := by
        intro haE₀
        have := Finset.card_le_one.mp (by rw [hEA1 E₀ hE₀])
          a (Finset.mem_inter.mpr ⟨haE₀, haA⟩) a₀ (Finset.mem_inter.mpr ⟨ha₀E₀, ha₀A⟩)
        exact haa₀ this
      exact (hhit_inj a haA E₀ hE₀ haNotE₀).2 (by rw [hEo_card E₀ hE₀]; exact haDeg) b₀ hb₀_in_sdiff
    -- Map insert a₀ (T.erase a₀) injectively into I.filter (fun E => b₀ ∈ E)
    have hinj_b₀ : (insert a₀ (T.erase a₀)).card ≤ (I.filter (fun E => b₀ ∈ E)).card := by
      refine Finset.card_le_card_of_injOn
        (fun a => if h : a ∈ T.erase a₀ then (hforT a h).choose else E₀) ?_ ?_
      · intro a ha
        change (if h : a ∈ T.erase a₀ then (hforT a h).choose else E₀) ∈ I.filter (fun E => b₀ ∈ E)
        by_cases h1 : a ∈ T.erase a₀
        · rw [dif_pos h1]; exact Finset.mem_filter.mpr ⟨(hforT a h1).choose_spec.1, (hforT a h1).choose_spec.2.2⟩
        · rw [dif_neg h1]; exact Finset.mem_filter.mpr ⟨hE₀, hb₀E₀⟩
      · intro a₁ h1 a₂ h2 heq
        have ha₁A : a₁ ∈ A := by
          rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact ha₀A
          · exact (Finset.mem_filter.mp (Finset.mem_erase.mp h1').2).1
        have ha₂A : a₂ ∈ A := by
          rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact ha₀A
          · exact (Finset.mem_filter.mp (Finset.mem_erase.mp h2').2).1
        set E := if h : a₁ ∈ T.erase a₀ then (hforT a₁ h).choose else E₀
        have hEI : E ∈ I := by
          dsimp only [E]; split_ifs with h
          · exact (hforT a₁ h).choose_spec.1
          · exact hE₀
        have ha₁E : a₁ ∈ E := by
          dsimp only [E]; split_ifs with h
          · exact (hforT a₁ h).choose_spec.2.1
          · have h1eq : a₁ = a₀ := (Finset.mem_insert.mp h1).resolve_right h
            exact h1eq ▸ ha₀E₀
        have ha₂E : a₂ ∈ E := by
          have heq' : (if h : a₂ ∈ T.erase a₀ then (hforT a₂ h).choose else E₀) = E := heq.symm
          rw [← heq']
          split_ifs with h
          · exact (hforT a₂ h).choose_spec.2.1
          · have h2eq : a₂ = a₀ := (Finset.mem_insert.mp h2).resolve_right h
            exact h2eq ▸ ha₀E₀
        exact Finset.card_le_one.mp (by rw [hEA1 E hEI])
          a₁ (Finset.mem_inter.mpr ⟨ha₁E, ha₁A⟩) a₂ (Finset.mem_inter.mpr ⟨ha₂E, ha₂A⟩)
    rw [Finset.card_insert_of_notMem (Finset.notMem_erase a₀ T)] at hinj_b₀
    exact hinj_b₀.trans (hdegB b₀ hb₀B)
  -- Sharp universal proof that I.card <= (r - 1) * (r - 1) for EVERY r >= 3!
  by_cases hT0 : T.card = 0
  · have hsum_le : I.card ≤ r * (r - 2) := by
      rw [← hsumA]
      calc ∑ a ∈ A, (I.filter (fun E => a ∈ E)).card
          ≤ ∑ _a ∈ A, (r - 2) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hle := hdegA a ha
            have hne : (I.filter (fun E => a ∈ E)).card ≠ r - 1 := by
              intro heq
              have haT : a ∈ T := Finset.mem_filter.mpr ⟨ha, heq⟩
              have hpos : 0 < T.card := Finset.card_pos.mpr ⟨a, haT⟩
              omega
            omega
        _ = A.card * (r - 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ = r * (r - 2) := by rw [hAcard]
    have halg : r * (r - 2) ≤ (r - 1) * (r - 1) := by
      zify [show 1 ≤ r by omega, show 2 ≤ r by omega]; nlinarith
    exact hsum_le.trans halg
  · have hTpos : 0 < T.card := Nat.pos_of_ne_zero hT0
    have hT_lt_r : T.card ≤ r - 1 := by
      by_contra hgt
      have hTr : T.card = r := by omega
      obtain ⟨a₁, ha₁T⟩ := Finset.card_pos.mp hTpos
      have hposI : 0 < (I.filter (fun E => a₁ ∈ E)).card := by
        rw [(Finset.mem_filter.mp ha₁T).2]; omega
      obtain ⟨E₀, hE₀f⟩ := Finset.card_pos.mp hposI
      have hE₀ := (Finset.mem_filter.mp hE₀f).1
      have ha₁E₀ := (Finset.mem_filter.mp hE₀f).2
      have ha₁A := (Finset.mem_filter.mp ha₁T).1
      have hcontra := hT_boost E₀ hE₀ a₁ ha₁A ha₁E₀
      rw [Finset.card_erase_of_mem ha₁T, hTr] at hcontra
      omega
    let I_in := I.filter (fun E => ¬ Disjoint E T)
    let I_out := I.filter (fun E => Disjoint E T)
    have hI_part : I.card = I_in.card + I_out.card := by
      have h := Finset.sum_filter_add_sum_filter_not I (fun E => Disjoint E T) (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
      change I_out.card + I_in.card = I.card at h
      omega
    have hI_in_card : I_in.card = T.card * (r - 1) := by
      have hsum_in : ∑ a ∈ T, (I.filter (fun E => a ∈ E)).card = I_in.card := by
        calc ∑ a ∈ T, (I.filter (fun E => a ∈ E)).card
            = ∑ a ∈ T, ∑ E ∈ I, (if a ∈ E then 1 else 0) :=
              Finset.sum_congr rfl fun a _ => by rw [Finset.card_filter]
          _ = ∑ E ∈ I, ∑ a ∈ T, (if a ∈ E then 1 else 0) := Finset.sum_comm
          _ = ∑ E ∈ I, (if ¬ Disjoint E T then 1 else 0) := by
              refine Finset.sum_congr rfl fun E hE => ?_
              rw [← Finset.card_filter]
              by_cases hd : Disjoint E T
              · rw [if_neg (not_not.mpr hd)]
                apply Finset.card_eq_zero.mpr
                rw [Finset.filter_eq_empty_iff]
                intro a haT haE
                exact Finset.disjoint_left.mp hd haE haT
              · rw [if_pos hd]
                rw [Finset.not_disjoint_iff] at hd
                obtain ⟨a₀, ha₀E, ha₀T⟩ := hd
                have ha₀A := (Finset.mem_filter.mp ha₀T).1
                have hfilt_eq : T.filter (fun a => a ∈ E) = {a₀} := by
                  ext a; simp only [Finset.mem_filter, Finset.mem_singleton]
                  constructor
                  · rintro ⟨haT, haE⟩
                    have haA := (Finset.mem_filter.mp haT).1
                    exact Finset.card_le_one.mp (by rw [hEA1 E hE])
                      a (Finset.mem_inter.mpr ⟨haE, haA⟩) a₀ (Finset.mem_inter.mpr ⟨ha₀E, ha₀A⟩)
                  · rintro rfl; exact ⟨ha₀T, ha₀E⟩
                rw [hfilt_eq, Finset.card_singleton]
          _ = I_in.card := by rw [← Finset.card_filter]
      rw [← hsum_in]
      calc ∑ a ∈ T, (I.filter (fun E => a ∈ E)).card
          = ∑ _a ∈ T, (r - 1) := Finset.sum_congr rfl fun a ha => (Finset.mem_filter.mp ha).2
        _ = T.card * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
    let U_B := B.filter (fun b => ∃ E ∈ I_out, b ∈ E)
    have hTB_hit : ∀ a ∈ T, ∀ b ∈ U_B, ∃ E ∈ I_in, a ∈ E ∧ b ∈ E := by
      intro a haT b hbU
      have haA := (Finset.mem_filter.mp haT).1
      have haDeg := (Finset.mem_filter.mp haT).2
      have hbB := (Finset.mem_filter.mp hbU).1
      obtain ⟨E₀, hE₀out, hbE₀⟩ := (Finset.mem_filter.mp hbU).2
      have hE₀I := (Finset.mem_filter.mp hE₀out).1
      have hE₀disj := (Finset.mem_filter.mp hE₀out).2
      have haNotE₀ : a ∉ E₀ := fun haE₀ => Finset.disjoint_left.mp hE₀disj haE₀ haT
      have hb_in_sdiff : b ∈ E₀ \ A :=
        Finset.mem_sdiff.mpr ⟨hbE₀, fun h => Finset.disjoint_left.mp hdisj h hbB⟩
      obtain ⟨E, hEI, haE, hbE⟩ :=
        (hhit_inj a haA E₀ hE₀I haNotE₀).2 (by rw [hEo_card E₀ hE₀I]; exact haDeg) b hb_in_sdiff
      have hEin : E ∈ I_in := Finset.mem_filter.mpr ⟨hEI, Finset.not_disjoint_iff.mpr ⟨a, haE, haT⟩⟩
      exact ⟨E, hEin, haE, hbE⟩
    have hUB_le : U_B.card ≤ r - 1 := by
      obtain ⟨a₁, ha₁T⟩ := Finset.card_pos.mp hTpos
      have hinj : U_B.card ≤ (I.filter (fun E => a₁ ∈ E)).card := by
        refine Finset.card_le_card_of_injOn
          (fun b => if h : b ∈ U_B then (hTB_hit a₁ ha₁T b h).choose else ∅) ?_ ?_
        · intro b hb
          have hb' : b ∈ U_B := Finset.mem_coe.mp hb
          change (if h : b ∈ U_B then (hTB_hit a₁ ha₁T b h).choose else ∅) ∈ I.filter (fun E => a₁ ∈ E)
          rw [dif_pos hb']
          have hs := (hTB_hit a₁ ha₁T b hb').choose_spec
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs.1).1, hs.2.1⟩
        · intro b₁ hb₁ b₂ hb₂ heq
          have hb₁' : b₁ ∈ U_B := Finset.mem_coe.mp hb₁
          have hb₂' : b₂ ∈ U_B := Finset.mem_coe.mp hb₂
          dsimp only at heq
          rw [dif_pos hb₁', dif_pos hb₂'] at heq
          set E := (hTB_hit a₁ ha₁T b₁ hb₁').choose
          have hEI : E ∈ I := (Finset.mem_filter.mp (hTB_hit a₁ ha₁T b₁ hb₁').choose_spec.1).1
          have hb₁E : b₁ ∈ E := (hTB_hit a₁ ha₁T b₁ hb₁').choose_spec.2.2
          have hb₂E : b₂ ∈ E := by
            have := (hTB_hit a₁ ha₁T b₂ hb₂').choose_spec.2.2
            exact heq ▸ this
          have hb₁B := (Finset.mem_filter.mp hb₁').1
          have hb₂B := (Finset.mem_filter.mp hb₂').1
          exact Finset.card_le_one.mp (by rw [hEB1 E hEI])
            b₁ (Finset.mem_inter.mpr ⟨hb₁E, hb₁B⟩) b₂ (Finset.mem_inter.mpr ⟨hb₂E, hb₂B⟩)
      rw [(Finset.mem_filter.mp ha₁T).2] at hinj
      exact hinj
    have hdeg_out_le : ∀ b ∈ U_B, (I_out.filter (fun E => b ∈ E)).card + T.card ≤ r - 1 := by
      intro b hbU
      have hbB := (Finset.mem_filter.mp hbU).1
      have hTin : T.card ≤ (I_in.filter (fun E => b ∈ E)).card := by
        refine Finset.card_le_card_of_injOn
          (fun a => if h : a ∈ T then (hTB_hit a h b hbU).choose else ∅) ?_ ?_
        · intro a ha
          have ha' : a ∈ T := Finset.mem_coe.mp ha
          change (if h : a ∈ T then (hTB_hit a h b hbU).choose else ∅) ∈ I_in.filter (fun E => b ∈ E)
          rw [dif_pos ha']
          have hs := (hTB_hit a ha' b hbU).choose_spec
          exact Finset.mem_filter.mpr ⟨hs.1, hs.2.2⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          have ha₁' : a₁ ∈ T := Finset.mem_coe.mp ha₁
          have ha₂' : a₂ ∈ T := Finset.mem_coe.mp ha₂
          dsimp only at heq
          rw [dif_pos ha₁', dif_pos ha₂'] at heq
          set E := (hTB_hit a₁ ha₁' b hbU).choose
          have hEI : E ∈ I := (Finset.mem_filter.mp (hTB_hit a₁ ha₁' b hbU).choose_spec.1).1
          have ha₁E : a₁ ∈ E := (hTB_hit a₁ ha₁' b hbU).choose_spec.2.1
          have ha₂E : a₂ ∈ E := by
            have := (hTB_hit a₂ ha₂' b hbU).choose_spec.2.1
            exact heq ▸ this
          have ha₁A := (Finset.mem_filter.mp ha₁').1
          have ha₂A := (Finset.mem_filter.mp ha₂').1
          exact Finset.card_le_one.mp (by rw [hEA1 E hEI])
            a₁ (Finset.mem_inter.mpr ⟨ha₁E, ha₁A⟩) a₂ (Finset.mem_inter.mpr ⟨ha₂E, ha₂A⟩)
      have hdisj_f : Disjoint (I_out.filter (fun E => b ∈ E)) (I_in.filter (fun E => b ∈ E)) := by
        rw [Finset.disjoint_left]
        intro E h1 h2
        have hd1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have hd2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        exact hd2 hd1
      have hsub_f : (I_out.filter (fun E => b ∈ E)) ∪ (I_in.filter (fun E => b ∈ E)) ⊆
          I.filter (fun E => b ∈ E) := by
        intro E hE
        rcases Finset.mem_union.mp hE with h1 | h2
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1, (Finset.mem_filter.mp h1).2⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1, (Finset.mem_filter.mp h2).2⟩
      have hsum_f : (I_out.filter (fun E => b ∈ E)).card + (I_in.filter (fun E => b ∈ E)).card ≤
          (I.filter (fun E => b ∈ E)).card := by
        rw [← Finset.card_union_of_disjoint hdisj_f]
        exact Finset.card_le_card hsub_f
      have hdb := hdegB b hbB
      omega
    have hI_out_sum : ∑ b ∈ U_B, (I_out.filter (fun E => b ∈ E)).card = I_out.card := by
      calc ∑ b ∈ U_B, (I_out.filter (fun E => b ∈ E)).card
          = ∑ b ∈ U_B, ∑ E ∈ I_out, (if b ∈ E then 1 else 0) :=
            Finset.sum_congr rfl fun b _ => by rw [Finset.card_filter]
        _ = ∑ E ∈ I_out, ∑ b ∈ U_B, (if b ∈ E then 1 else 0) := Finset.sum_comm
        _ = ∑ E ∈ I_out, 1 := by
            refine Finset.sum_congr rfl fun E hE => ?_
            have hEI := (Finset.mem_filter.mp hE).1
            rw [← Finset.card_filter]
            obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by rw [hEB1 E hEI]; omega)
            have hb₀E := (Finset.mem_inter.mp hb₀).1
            have hb₀B := (Finset.mem_inter.mp hb₀).2
            have hb₀U : b₀ ∈ U_B := Finset.mem_filter.mpr ⟨hb₀B, E, hE, hb₀E⟩
            have hfilt_eq : U_B.filter (fun b => b ∈ E) = {b₀} := by
              ext b; simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hbU, hbE⟩
                have hbB := (Finset.mem_filter.mp hbU).1
                exact Finset.card_le_one.mp (by rw [hEB1 E hEI])
                  b (Finset.mem_inter.mpr ⟨hbE, hbB⟩) b₀ (Finset.mem_inter.mpr ⟨hb₀E, hb₀B⟩)
              · rintro rfl; exact ⟨hb₀U, hb₀E⟩
            rw [hfilt_eq, Finset.card_singleton]
        _ = I_out.card := by simp
    have hI_out_le : I_out.card ≤ (r - 1) * (r - 1 - T.card) := by
      calc I_out.card
          = ∑ b ∈ U_B, (I_out.filter (fun E => b ∈ E)).card := hI_out_sum.symm
        _ ≤ ∑ _b ∈ U_B, (r - 1 - T.card) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have := hdeg_out_le b hb; omega
        _ = U_B.card * (r - 1 - T.card) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (r - 1) * (r - 1 - T.card) := Nat.mul_le_mul_right _ hUB_le
    rw [hI_part, hI_in_card]
    calc T.card * (r - 1) + I_out.card
        ≤ T.card * (r - 1) + (r - 1) * (r - 1 - T.card) := Nat.add_le_add_left hI_out_le _
      _ = (r - 1) * (T.card + (r - 1 - T.card)) := by ring
      _ = (r - 1) * (r - 1) := by rw [Nat.add_sub_cancel' hT_lt_r]


/- ============================================================================
   SECTION 2: PURE-COMBINATORIAL PAIR-COLORING THEOREM AFTER DEGREE DROP
   ============================================================================ -/


/-- **Pure-Combinatorial Pair-Coloring Theorem (`pair_color_of_hit_drop`):**
ZERO matrices, ZERO reals! Any `r`-uniform linear `K'` (`3 ≤ r`) with `|K'| ≤ 2 * k_col`
and `∀ A ∈ K', hitCount K' A ≤ D` is `k_col`-colorable (by pairs) whenever all 4 sharp
Tutte-Berge subcases are ruled out! -/
theorem pair_color_of_hit_drop {n r k_col D : ℕ} (hr : 3 ≤ r)
    {K' : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K', B.card = r)
    (hlin : ∀ B₁ ∈ K', ∀ B₂ ∈ K', B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1)
    (hcard_le : K'.card ≤ 2 * k_col)
    (hhit : ∀ A ∈ K', (((K').erase A).filter (fun _B₀ => (A ∩ _B₀).Nonempty)).card ≤ D)
    (hc_iso : max ((n - 1) / (r - 1)) (r * r - r + 1) < k_col)
    (hc_iia : D + (r * r + 2 * ((r - 1) * (r - 1))) / 3 < 2 * k_col)
    (hc_iib1 : r * r < k_col ∨ D + r * r < 2 * k_col)
    (hc_iib2 : ∀ qb dm : ℕ, 2 ≤ qb → 3 ≤ dm → qb * dm ≤ r * r → D + qb + dm - 1 < 2 * k_col) :
    (∃ col : {_A₀ // _A₀ ∈ K'} → Fin k_col, ∀ _A₀ _B₀ : {_A₀ // _A₀ ∈ K'}, _A₀ ≠ _B₀ → (_A₀.1 ∩ _B₀.1).Nonempty → col _A₀ ≠ col _B₀) := by
  by_cases hle_k : K'.card ≤ k_col
  · exact isColorable_of_card_le hle_k
  have hgt_k : k_col < K'.card := by omega
  rcases E19TutteBerge.matching_or_component_partition k_col K' hgt_k hcard_le with
    ⟨L, R, hL, hR, hLinj, hRinj, hLR, hdisj⟩ |
    ⟨S, m, V, hS_sub, hV_ne, hV_sub, hV_biU, hV_disj, hV_cross, hV_tb, hV_sum, hV_conn⟩
  · exact isColorable_of_pair_matching hgt_k hcard_le L R hL hR hLinj hRinj hLR hdisj
  · exfalso
    -- Express Tutte-Berge via odd component count
    have h2tb : 2 * k_col + 2 ≤ ∑ c : Fin m, (V c).card + (Finset.univ.filter (fun c : Fin m => Odd (V c).card)).card := by
      have h2sum : 2 * ∑ c : Fin m, ((V c).card + 1) / 2 =
          ∑ c : Fin m, (V c).card + (Finset.univ.filter (fun c : Fin m => Odd (V c).card)).card := by
        rw [Finset.mul_sum, Finset.card_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases ho : Odd (V c).card
        · obtain ⟨t, ht⟩ := ho; rw [if_pos ⟨t, ht⟩, ht]; omega
        · rw [if_neg ho]; obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp ho; rw [ht]; omega
      omega
    -- Subcase I: all components have size 1 => K' \ S is pairwise intersecting!
    by_cases hall1 : ∀ c : Fin m, (V c).card = 1
    · let H' := K' \ S
      have hH'_card : k_col + 1 ≤ H'.card := by
        have h1 : ∑ c : Fin m, ((V c).card + 1) / 2 = ∑ c : Fin m, (V c).card :=
          Finset.sum_congr rfl fun c _ => by rw [hall1 c]
        have h2 : ∑ c : Fin m, (V c).card = H'.card := by
          have : H'.card + S.card = K'.card := by
            rw [Finset.card_sdiff_of_subset hS_sub]
            have := Finset.card_le_card hS_sub; omega
          omega
        omega
      have hH'_int : ∀ B₁ ∈ H', ∀ B₂ ∈ H', (B₁ ∩ B₂).Nonempty := by
        intro B₁ h1 B₂ h2
        change B₁ ∈ K' \ S at h1; change B₂ ∈ K' \ S at h2
        rw [← hV_biU] at h1 h2
        obtain ⟨c₁, _, hB1⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨c₂, _, hB2⟩ := Finset.mem_biUnion.mp h2
        by_cases hc : c₁ = c₂
        · subst hc
          have hEq : B₁ = B₂ := Finset.card_le_one.mp (le_of_eq (hall1 c₁)) B₁ hB1 B₂ hB2
          subst hEq
          have hc3 : 0 < B₁.card := by rw [hunif B₁ (Finset.mem_sdiff.mp (hV_sub c₁ hB1)).1]; omega
          simpa using Finset.card_pos.mp hc3
        · exact Finset.not_disjoint_iff_nonempty_inter.mp (hV_cross c₁ c₂ hc B₁ hB1 B₂ hB2)
      have hbd := pairwise_intersecting_card_le (by omega : 2 ≤ r)
        (fun B hB => hunif B (Finset.mem_sdiff.mp hB).1)
        (fun _ _ => Finset.subset_univ _)
        (fun B₁ h1 B₂ h2 hne => hlin B₁ (Finset.mem_sdiff.mp h1).1 B₂ (Finset.mem_sdiff.mp h2).1 hne)
        hH'_int
      rw [Finset.card_univ, Fintype.card_fin] at hbd
      dsimp only [H'] at hH'_card hbd
      omega
    -- Subcase II: there exists a component c₁ of size >= 2!
    push Not at hall1
    obtain ⟨c₁, hc₁_ne1⟩ := hall1
    have hc₁_ge2 : 2 ≤ (V c₁).card := by
      have hpos : 0 < (V c₁).card := Finset.card_pos.mpr (hV_ne c₁)
      omega
    obtain ⟨A, hA, B, hB, hAB_disj⟩ := hV_conn c₁ hc₁_ge2
    have hAK' : A ∈ K' := (Finset.mem_sdiff.mp (hV_sub c₁ hA)).1
    have hBK' : B ∈ K' := (Finset.mem_sdiff.mp (hV_sub c₁ hB)).1
    have hAcard : A.card = r := hunif A hAK'
    have hBcard : B.card = r := hunif B hBK'
    let OtherC : Finset (Fin m) := Finset.univ.erase c₁
    let Hother : Finset (Finset (Fin n)) := OtherC.biUnion V
    have hpw_other : (OtherC : Set (Fin m)).PairwiseDisjoint V :=
      fun a _ b _ hne => hV_disj a b hne
    have hHother_card : Hother.card = ∑ c ∈ OtherC, (V c).card := Finset.card_biUnion hpw_other
    have hHother_sub : Hother ⊆ K' := by
      intro E hE
      obtain ⟨c, _, hEc⟩ := Finset.mem_biUnion.mp hE
      exact (Finset.mem_sdiff.mp (hV_sub c hEc)).1
    have hHother_hits : ∀ E ∈ Hother, (E ∩ A).card = 1 ∧ (E ∩ B).card = 1 := by
      intro E hE
      obtain ⟨c, hc, hEc⟩ := Finset.mem_biUnion.mp hE
      have hcc1 : c ≠ c₁ := (Finset.mem_erase.mp hc).1
      have hEK' := (Finset.mem_sdiff.mp (hV_sub c hEc)).1
      have hEA_ne : E ≠ A := fun h => Finset.disjoint_left.mp (hV_disj c c₁ hcc1) hEc (h ▸ hA)
      have hEB_ne : E ≠ B := fun h => Finset.disjoint_left.mp (hV_disj c c₁ hcc1) hEc (h ▸ hB)
      have hEA_meet := Finset.not_disjoint_iff_nonempty_inter.mp (hV_cross c c₁ hcc1 E hEc A hA)
      have hEB_meet := Finset.not_disjoint_iff_nonempty_inter.mp (hV_cross c c₁ hcc1 E hEc B hB)
      have hEA_le := hlin E hEK' A hAK' hEA_ne
      have hEB_le := hlin E hEK' B hBK' hEB_ne
      have hEA_pos := Finset.card_pos.mpr hEA_meet
      have hEB_pos := Finset.card_pos.mpr hEB_meet
      exact ⟨by omega, by omega⟩
    have hR_le : Hother.card ≤ r * r :=
      cross_disjoint_card_le hAcard hBcard hAB_disj
        (fun E₁ h1 E₂ h2 hne => hlin E₁ (hHother_sub h1) E₂ (hHother_sub h2) hne)
        (fun E hE => Finset.card_pos.mp (by rw [(hHother_hits E hE).1]; omega))
        (fun E hE => Finset.card_pos.mp (by rw [(hHother_hits E hE).2]; omega))
    -- Helper: any E ∈ V c (c ∈ OtherC) has hitCount K' E >= |V c₁| + Hother.card - |V c|
    have hhit_ge_of_other : ∀ c ∈ OtherC, ∀ E ∈ V c,
        (V c₁).card + Hother.card - (V c).card ≤ (((K').erase E).filter (fun _B₀ => (E ∩ _B₀).Nonempty)).card := by
      intro c hc E hEc
      have hEK' := (Finset.mem_sdiff.mp (hV_sub c hEc)).1
      let Rest := (Finset.univ.erase c).biUnion V
      have hRest_sub : Rest ⊆ (K'.erase E).filter (fun F => (E ∩ F).Nonempty) := by
        intro F hF
        obtain ⟨c', hc', hFc'⟩ := Finset.mem_biUnion.mp hF
        have hcc' : c' ≠ c := (Finset.mem_erase.mp hc').1
        have hFK' := (Finset.mem_sdiff.mp (hV_sub c' hFc')).1
        have hFE : F ≠ E := fun h => Finset.disjoint_left.mp (hV_disj c' c hcc') hFc' (h ▸ hEc)
        have hmeet := Finset.not_disjoint_iff_nonempty_inter.mp (hV_cross c c' hcc'.symm E hEc F hFc')
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hFE, hFK'⟩, hmeet⟩
      have hRest_card : Rest.card = (V c₁).card + Hother.card - (V c).card := by
        have hpw_all : ((Finset.univ.erase c : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint V :=
          fun a _ b _ hne => hV_disj a b hne
        rw [Finset.card_biUnion hpw_all, hHother_card]
        have htot1 := Finset.add_sum_erase Finset.univ (fun x => (V x).card) (Finset.mem_univ c)
        have htot2 := Finset.add_sum_erase Finset.univ (fun x => (V x).card) (Finset.mem_univ c₁)
        have hVc_le : (V c).card ≤ ∑ x ∈ OtherC, (V x).card :=
          Finset.single_le_sum (f := fun x => (V x).card) (fun _ _ => Nat.zero_le _) hc
        dsimp only [OtherC] at hVc_le
        change ∑ x ∈ Finset.univ.erase c, (V x).card = (V c₁).card + ∑ x ∈ Finset.univ.erase c₁, (V x).card - (V c).card
        omega
      rw [← hRest_card]
      exact Finset.card_le_card hRest_sub
    -- Split OtherC into singleton components IsoC and non-singleton odd components BigOddC
    let IsoC := OtherC.filter (fun c => (V c).card = 1)
    let BigOddC := OtherC.filter (fun c => Odd (V c).card ∧ 3 ≤ (V c).card)
    have hOdd_le : (Finset.univ.filter (fun c : Fin m => Odd (V c).card)).card ≤
        1 + IsoC.card + BigOddC.card := by
      have hsub_o : Finset.univ.filter (fun c : Fin m => Odd (V c).card) ⊆
          insert c₁ (IsoC ∪ BigOddC) := by
        intro c hc
        have hodd := (Finset.mem_filter.mp hc).2
        by_cases hcc1 : c = c₁
        · exact Finset.mem_insert.mpr (Or.inl hcc1)
        · apply Finset.mem_insert_of_mem
          have hcO : c ∈ OtherC := Finset.mem_erase.mpr ⟨hcc1, Finset.mem_univ c⟩
          obtain ⟨t, ht⟩ := hodd
          by_cases ht0 : t = 0
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcO, by omega⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcO, ⟨t, ht⟩, by omega⟩)
      calc (Finset.univ.filter (fun c : Fin m => Odd (V c).card)).card
          ≤ (insert c₁ (IsoC ∪ BigOddC)).card := Finset.card_le_card hsub_o
        _ ≤ 1 + (IsoC ∪ BigOddC).card := by have := Finset.card_insert_le c₁ (IsoC ∪ BigOddC); omega
        _ ≤ 1 + (IsoC.card + BigOddC.card) := Nat.add_le_add_left (Finset.card_union_le _ _) 1
        _ = 1 + IsoC.card + BigOddC.card := by omega
    have hsum_all : ∑ c : Fin m, (V c).card = (V c₁).card + Hother.card := by
      rw [hHother_card]; exact (Finset.add_sum_erase Finset.univ (fun x => (V x).card) (Finset.mem_univ c₁)).symm
    have hstar : 2 * k_col + 1 ≤ (V c₁).card + Hother.card + IsoC.card + BigOddC.card := by
      omega
    -- Bound IsoC.card + 3 * BigOddC.card ≤ Hother.card ≤ r * r
    have hIso_Big_disj : Disjoint IsoC BigOddC := by
      rw [Finset.disjoint_left]; intro c h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2.2; omega
    have hIso_Big_pack : IsoC.card + 3 * BigOddC.card ≤ r * r := by
      have h1 : IsoC.card + 3 * BigOddC.card ≤ ∑ c ∈ IsoC ∪ BigOddC, (V c).card := by
        rw [Finset.sum_union hIso_Big_disj]
        have ha : IsoC.card = ∑ c ∈ IsoC, (V c).card := by
          calc IsoC.card = ∑ _c ∈ IsoC, 1 := by simp
            _ = ∑ c ∈ IsoC, (V c).card := Finset.sum_congr rfl fun c hc => ((Finset.mem_filter.mp hc).2).symm
        have hb : 3 * BigOddC.card ≤ ∑ c ∈ BigOddC, (V c).card := by
          calc 3 * BigOddC.card = ∑ _c ∈ BigOddC, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ c ∈ BigOddC, (V c).card := Finset.sum_le_sum fun c hc => (Finset.mem_filter.mp hc).2.2
        omega
      have h2 : ∑ c ∈ IsoC ∪ BigOddC, (V c).card ≤ Hother.card := by
        rw [hHother_card]
        exact Finset.sum_le_sum_of_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      exact (h1.trans h2).trans hR_le
    -- Subcase IIa: IsoC.Nonempty
    by_cases hIso_ne : IsoC.Nonempty
    · -- All blocks in I_iso = IsoC.biUnion V form a pairwise-intersecting transversal family!
      let Iiso := IsoC.biUnion V
      have hIiso_card : Iiso.card = IsoC.card := by
        rw [Finset.card_biUnion (fun a _ b _ hne => hV_disj a b hne)]
        calc ∑ c ∈ IsoC, (V c).card = ∑ _c ∈ IsoC, 1 := Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp hc).2
          _ = IsoC.card := by simp
      have hIiso_sub_other : Iiso ⊆ Hother := Finset.biUnion_subset_biUnion_of_subset_left V (Finset.filter_subset _ _)
      have hIiso_int : ∀ E₁ ∈ Iiso, ∀ E₂ ∈ Iiso, (E₁ ∩ E₂).Nonempty := by
        intro E₁ h1 E₂ h2
        obtain ⟨d₁, hd₁, hE1⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨d₂, hd₂, hE2⟩ := Finset.mem_biUnion.mp h2
        by_cases hdeq : d₁ = d₂
        · subst hdeq
          have hEq : E₁ = E₂ := Finset.card_le_one.mp (le_of_eq (Finset.mem_filter.mp hd₁).2) E₁ hE1 E₂ hE2
          subst hEq
          simpa using Finset.card_pos.mp (by rw [hunif E₁ (hHother_sub (hIiso_sub_other h1))]; omega)
        · exact Finset.not_disjoint_iff_nonempty_inter.mp (hV_cross d₁ d₂ hdeq E₁ hE1 E₂ hE2)
      have hIso_le_M : IsoC.card ≤ ((r - 1) * (r - 1)) := by
        rw [← hIiso_card]
        exact transversal_intersecting_card_le_sq hr hAcard hBcard hAB_disj
          (fun E hE => hunif E (hHother_sub (hIiso_sub_other hE)))
          (fun E₁ h1 E₂ h2 hne => hlin E₁ (hHother_sub (hIiso_sub_other h1))
            E₂ (hHother_sub (hIiso_sub_other h2)) hne)
          hIiso_int
          (fun E hE => (hHother_hits E (hIiso_sub_other hE)).1)
          (fun E hE => (hHother_hits E (hIiso_sub_other hE)).2)
      have hsum_q : IsoC.card + BigOddC.card ≤ (r * r + 2 * ((r - 1) * (r - 1))) / 3 := by
        have h3 : (IsoC.card + BigOddC.card) * 3 ≤ r * r + 2 * ((r - 1) * (r - 1)) := by omega
        exact Nat.le_div_iff_mul_le (by omega) |>.mpr h3
      obtain ⟨c₀, hc₀⟩ := hIso_ne
      obtain ⟨E₀, hE₀⟩ := hV_ne c₀
      have hVc₀1 : (V c₀).card = 1 := (Finset.mem_filter.mp hc₀).2
      have hhit_lo := hhit_ge_of_other c₀ (Finset.mem_filter.mp hc₀).1 E₀ hE₀
      rw [hVc₀1] at hhit_lo
      have hhit_hi := hhit E₀ (Finset.mem_sdiff.mp (hV_sub c₀ hE₀)).1
      omega
    -- Subcase IIb: IsoC = ∅
    · have hIso0 : IsoC.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hIso_ne)
      rw [hIso0, add_zero] at hstar
      -- Must have BigOddC.card >= 1 (else |H'| <= 2*k_col contradicts 2*k_col + 1 <= |H'|)
      have hH'_le : (V c₁).card + Hother.card ≤ 2 * k_col := by
        rw [← hsum_all]; omega
      have hBig_pos : 1 ≤ BigOddC.card := by omega
      by_cases hBig1 : BigOddC.card = 1
      · -- Subcase IIb1: BigOddC has exactly 1 component d₁ (size >= 3)
        obtain ⟨d₁, hd₁_eq⟩ := Finset.card_eq_one.mp hBig1
        have hd₁_mem : d₁ ∈ BigOddC := hd₁_eq ▸ Finset.mem_singleton_self d₁
        have hd₁_other : d₁ ∈ OtherC := (Finset.mem_filter.mp hd₁_mem).1
        have hd₁_ne : d₁ ≠ c₁ := (Finset.mem_erase.mp hd₁_other).1
        have hd₁_ge3 : 3 ≤ (V d₁).card := (Finset.mem_filter.mp hd₁_mem).2.2
        rcases hc_iib1 with hrr_lt | hD_rr
        · -- Bound |V c₁| <= r^2 using disjoint pair A', B' in V d₁
          obtain ⟨A', hA', B', hB', hAB'_disj⟩ := hV_conn d₁ (by omega)
          have hA'K' := (Finset.mem_sdiff.mp (hV_sub d₁ hA')).1
          have hB'K' := (Finset.mem_sdiff.mp (hV_sub d₁ hB')).1
          have hVc1_le : (V c₁).card ≤ r * r :=
            cross_disjoint_card_le (hunif A' hA'K') (hunif B' hB'K') hAB'_disj
              (fun E₁ h1 E₂ h2 hne => hlin E₁ (Finset.mem_sdiff.mp (hV_sub c₁ h1)).1
                E₂ (Finset.mem_sdiff.mp (hV_sub c₁ h2)).1 hne)
              (fun E hE => Finset.not_disjoint_iff_nonempty_inter.mp (hV_cross c₁ d₁ hd₁_ne.symm E hE A' hA'))
              (fun E hE => Finset.not_disjoint_iff_nonempty_inter.mp (hV_cross c₁ d₁ hd₁_ne.symm E hE B' hB'))
          omega
        · -- Bound hitCount K' E for E ∈ V d₁
          obtain ⟨E₁, hE₁⟩ := hV_ne d₁
          have hhit_lo := hhit_ge_of_other d₁ hd₁_other E₁ hE₁
          have hhit_hi := hhit E₁ (Finset.mem_sdiff.mp (hV_sub d₁ hE₁)).1
          have hVd1_le : (V d₁).card ≤ r * r := by
            have h1 : (V d₁).card ≤ Hother.card := by
              rw [hHother_card]
              exact Finset.single_le_sum (f := fun x => (V x).card) (fun _ _ => Nat.zero_le _) hd₁_other
            exact h1.trans hR_le
          omega
      · -- Subcase IIb2: BigOddC.card >= 2 => pick smallest component d_min in BigOddC!
        have hBig_ge2 : 2 ≤ BigOddC.card := by omega
        obtain ⟨dmin, hdmin_mem, hdmin_le⟩ :=
          Finset.exists_min_image BigOddC (fun c => (V c).card) (Finset.card_pos.mp (by omega))
        have hdmin_ge3 : 3 ≤ (V dmin).card := (Finset.mem_filter.mp hdmin_mem).2.2
        have hprod_le : BigOddC.card * (V dmin).card ≤ r * r := by
          have h1 : BigOddC.card * (V dmin).card ≤ ∑ c ∈ BigOddC, (V c).card := by
            calc BigOddC.card * (V dmin).card = ∑ _c ∈ BigOddC, (V dmin).card := by
                  rw [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ c ∈ BigOddC, (V c).card := Finset.sum_le_sum hdmin_le
          have h2 : ∑ c ∈ BigOddC, (V c).card ≤ Hother.card := by
            rw [hHother_card]
            exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          exact (h1.trans h2).trans hR_le
        have hcontra := hc_iib2 BigOddC.card (V dmin).card hBig_ge2 hdmin_ge3 hprod_le
        obtain ⟨E₀, hE₀⟩ := hV_ne dmin
        have hhit_lo := hhit_ge_of_other dmin (Finset.mem_filter.mp hdmin_mem).1 E₀ hE₀
        have hhit_hi := hhit E₀ (Finset.mem_sdiff.mp (hV_sub dmin hE₀)).1
        omega

/- ============================================================================
   SECTION 3: MATCHING EXISTENCE BOUND `B_{s-1}(D)` AND MULTI-STAGE PEELING
   ============================================================================ -/


/-- **Matching Existence Lemma (`exists_matching_of_card_gt`):**
If `|K'| > matchingExistenceBound n r s D` (`3 ≤ r`, `3 ≤ s`, `∀ A ∈ K', hitCount K' A ≤ D`),
then `K'` contains a **MAXIMAL** matching `M` of size **`s ≤ M.card`**! -/
lemma exists_maximal_matching_of_card_gt {n r s D : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    {K' : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K', B.card = r)
    (hlin : ∀ B₁ ∈ K', ∀ B₂ ∈ K', B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1)
    (hhit : ∀ A ∈ K', (((K').erase A).filter (fun _B₀ => (A ∩ _B₀).Nonempty)).card ≤ D)
    (hgt : ((s - 2) + (s - 2) * D + if (s - 2) * r + r ≤ n then max ((n - (s - 2) * r - 1) / (r - 1)) (r * r - r + 1) else 0) < K'.card) :
    ∃ M : Finset (Finset (Fin n)), ((M ⊆ K' ∧ ∀ _A₀ ∈ M, ∀ _B₀ ∈ M, _A₀ ≠ _B₀ → Disjoint _A₀ _B₀) ∧ ∀ _A₀ ∈ K' \ M, ∃ _E₀ ∈ M, (_A₀ ∩ _E₀).Nonempty) ∧ s ≤ M.card := by
  -- Take a maximum-cardinality matching M in K'
  let MatchSet := K'.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
  have hemp : (∅ : Finset (Finset (Fin n))) ∈ MatchSet :=
    Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset K', fun _ h => (Finset.notMem_empty _ h).elim⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image MatchSet Finset.card ⟨∅, hemp⟩
  have hM_match : (M ⊆ K' ∧ ∀ _A₀ ∈ M, ∀ _B₀ ∈ M, _A₀ ≠ _B₀ → Disjoint _A₀ _B₀) :=
    ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hM_mem).1, (Finset.mem_filter.mp hM_mem).2⟩
  have hM_maximal : ((M ⊆ K' ∧ ∀ _A₀ ∈ M, ∀ _B₀ ∈ M, _A₀ ≠ _B₀ → Disjoint _A₀ _B₀) ∧ ∀ _A₀ ∈ K' \ M, ∃ _E₀ ∈ M, (_A₀ ∩ _E₀).Nonempty) := by
    refine ⟨hM_match, fun A hA => ?_⟩
    by_contra hnone; push Not at hnone
    obtain ⟨hAK, hAnM⟩ := Finset.mem_sdiff.mp hA
    have hins_mem : insert A M ∈ MatchSet := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hAK hM_match.1), ?_⟩
      intro X hX Y hY hXY
      rcases Finset.mem_insert.mp hX with rfl | hX' <;> rcases Finset.mem_insert.mp hY with rfl | hY'
      · exact (hXY rfl).elim
      · exact Finset.disjoint_iff_inter_eq_empty.mpr (hnone Y hY')
      · exact (Finset.disjoint_iff_inter_eq_empty.mpr (hnone X hX')).symm
      · exact hM_match.2 X hX' Y hY' hXY
    have hle := hM_max (insert A M) hins_mem
    rw [Finset.card_insert_of_notMem hAnM] at hle; omega
  by_cases hMs : s ≤ M.card
  · exact ⟨M, hM_maximal, hMs⟩
  exfalso
  -- M.card ≤ s - 1!
  by_cases hMle2 : M.card ≤ s - 2
  · -- Every A ∈ K' \ M hits some E ∈ M => K'.card ≤ M.card + M.card * D
    have hcov : K' \ M ⊆ M.biUnion (fun E => (K'.erase E).filter (fun A => (E ∩ A).Nonempty)) := by
      intro A hA
      obtain ⟨E, hEM, hAE⟩ := hM_maximal.2 A hA
      have hAE_ne : A ≠ E := fun h => (Finset.mem_sdiff.mp hA).2 (h ▸ hEM)
      exact Finset.mem_biUnion.mpr ⟨E, hEM, Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hAE_ne, (Finset.mem_sdiff.mp hA).1⟩, by rwa [Finset.inter_comm]⟩⟩
    have hsdiff_le : (K' \ M).card ≤ M.card * D := by
      calc (K' \ M).card
          ≤ (M.biUnion (fun E => (K'.erase E).filter (fun A => (E ∩ A).Nonempty))).card := Finset.card_le_card hcov
        _ ≤ ∑ E ∈ M, (((K').erase E).filter (fun _B₀ => (E ∩ _B₀).Nonempty)).card := Finset.card_biUnion_le
        _ ≤ ∑ _E ∈ M, D := Finset.sum_le_sum fun E hE => hhit E (hM_match.1 hE)
        _ = M.card * D := by rw [Finset.sum_const, smul_eq_mul]
    have hK_le : K'.card ≤ M.card + M.card * D := by
      have := Finset.card_sdiff_add_card_eq_card hM_match.1; omega
    have hmul_le : M.card * D ≤ (s - 2) * D := Nat.mul_le_mul_right D hMle2
    omega
  · -- M.card = s - 1: erase one block E_last to get M' of size s - 2!
    have hMeq : M.card = s - 1 := by omega
    obtain ⟨Elast, hElast⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
    let M' := M.erase Elast
    have hM'_card : M'.card = s - 2 := by rw [Finset.card_erase_of_mem hElast, hMeq]; omega
    have hM'_sub : M' ⊆ K' := (Finset.erase_subset _ _).trans hM_match.1
    let HitM' := M'.biUnion (fun E => (K'.erase E).filter (fun A => (E ∩ A).Nonempty))
    let DisjM' := (K' \ M').filter (fun A => ∀ E ∈ M', Disjoint A E)
    have hpart : K' \ M' ⊆ HitM' ∪ DisjM' := by
      intro A hA
      by_cases hd : ∀ E ∈ M', Disjoint A E
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, hd⟩)
      · push Not at hd
        obtain ⟨E, hEM', hnd⟩ := hd
        have hAE : A ≠ E := fun h => (Finset.mem_sdiff.mp hA).2 (h ▸ hEM')
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨E, hEM', Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hAE, (Finset.mem_sdiff.mp hA).1⟩, ?_⟩⟩)
        rw [Finset.inter_comm]; exact Finset.not_disjoint_iff_nonempty_inter.mp hnd
    have hHit_le : HitM'.card ≤ (s - 2) * D := by
      calc HitM'.card
          ≤ ∑ E ∈ M', (((K').erase E).filter (fun _B₀ => (E ∩ _B₀).Nonempty)).card := Finset.card_biUnion_le
        _ ≤ ∑ _E ∈ M', D := Finset.sum_le_sum fun E hE => hhit E (hM'_sub hE)
        _ = M'.card * D := by rw [Finset.sum_const, smul_eq_mul]
        _ = (s - 2) * D := by rw [hM'_card]
    -- All blocks in DisjM' lie in W = univ \ M'.biUnion id and are PAIRWISE INTERSECTING!
    let U := M'.biUnion id
    let W := Finset.univ \ U
    have hU_card : U.card = (s - 2) * r := by
      have hpw : (M' : Set (Finset (Fin n))).PairwiseDisjoint id :=
        fun A hA B hB hne => hM_match.2 A (Finset.mem_of_mem_erase hA) B (Finset.mem_of_mem_erase hB) hne
      rw [Finset.card_biUnion hpw]
      calc ∑ E ∈ M', E.card = ∑ _E ∈ M', r := Finset.sum_congr rfl fun E hE => hunif E (hM'_sub hE)
        _ = M'.card * r := by rw [Finset.sum_const, smul_eq_mul]
        _ = (s - 2) * r := by rw [hM'_card]
    have hW_card : W.card = n - (s - 2) * r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hU_card]
    have hDisj_subW : ∀ A ∈ DisjM', A ⊆ W := by
      intro A hA x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
      intro hxU
      obtain ⟨E, hEM', hxE⟩ := Finset.mem_biUnion.mp hxU
      exact Finset.disjoint_left.mp ((Finset.mem_filter.mp hA).2 E hEM') hx hxE
    have hDisj_int : ∀ A₁ ∈ DisjM', ∀ A₂ ∈ DisjM', (A₁ ∩ A₂).Nonempty := by
      intro A₁ h1 A₂ h2
      by_contra hno
      have hd12 : Disjoint A₁ A₂ := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hno)
      have hA1K : A₁ ∈ K' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1
      have hA2K : A₂ ∈ K' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1
      have hA1n : A₁ ∉ M' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2
      have hA2n : A₂ ∉ M' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2
      have hA12 : A₁ ≠ A₂ := by
        intro h; subst h
        have hc : 0 < A₁.card := by rw [hunif A₁ hA1K]; omega
        exact hno (by simpa using Finset.card_pos.mp hc)
      -- Adding A₁, A₂ to M' creates a matching of size s > s - 1 = M.card!
      let M2 := insert A₁ (insert A₂ M')
      have hM2_mem : M2 ∈ MatchSet := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset hA1K (Finset.insert_subset hA2K hM'_sub)), ?_⟩
        intro X hX Y hY hXY
        rcases Finset.mem_insert.mp hX with rfl | hX1
        · rcases Finset.mem_insert.mp hY with rfl | hY1
          · exact (hXY rfl).elim
          · rcases Finset.mem_insert.mp hY1 with rfl | hY2
            · exact hd12
            · exact (Finset.mem_filter.mp h1).2 Y hY2
        · rcases Finset.mem_insert.mp hX1 with rfl | hX2
          · rcases Finset.mem_insert.mp hY with rfl | hY1
            · exact hd12.symm
            · rcases Finset.mem_insert.mp hY1 with rfl | hY2
              · exact (hXY rfl).elim
              · exact (Finset.mem_filter.mp h2).2 Y hY2
          · rcases Finset.mem_insert.mp hY with rfl | hY1
            · exact ((Finset.mem_filter.mp h1).2 X hX2).symm
            · rcases Finset.mem_insert.mp hY1 with rfl | hY2
              · exact ((Finset.mem_filter.mp h2).2 X hX2).symm
              · exact hM_match.2 X (Finset.mem_of_mem_erase hX2) Y (Finset.mem_of_mem_erase hY2) hXY
      have hM2_card : M2.card = s := by
        rw [Finset.card_insert_of_notMem (by simp [hA12, hA1n]), Finset.card_insert_of_notMem hA2n, hM'_card]
        omega
      have hle := hM_max M2 hM2_mem
      rw [hM2_card, hMeq] at hle; omega
    have hDisj_le : DisjM'.card ≤
        if (s - 2) * r + r ≤ n then max ((n - (s - 2) * r - 1) / (r - 1)) (r * r - r + 1) else 0 := by
      split_ifs with hnr
      · have hbd := pairwise_intersecting_card_le (by omega : 2 ≤ r)
          (fun A hA => hunif A (Finset.mem_sdiff.mp (Finset.mem_filter.mp hA).1).1)
          hDisj_subW
          (fun A₁ h1 A₂ h2 hne => hlin A₁ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1
            A₂ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1 hne)
          hDisj_int
        rwa [hW_card] at hbd
      · by_contra hpos
        obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < DisjM'.card)
        have hleW := Finset.card_le_card (hDisj_subW A hA)
        rw [hunif A (Finset.mem_sdiff.mp (Finset.mem_filter.mp hA).1).1, hW_card] at hleW
        omega
    have hK_le : K'.card ≤ (s - 2) + (s - 2) * D +
        (if (s - 2) * r + r ≤ n then max ((n - (s - 2) * r - 1) / (r - 1)) (r * r - r + 1) else 0) := by
      have h1 := Finset.card_sdiff_add_card_eq_card hM'_sub
      have h2 := (Finset.card_le_card hpart).trans (Finset.card_union_le HitM' DisjM')
      omega
    omega

/- ============================================================================
   SECTION 4: MASTER PEELING THEOREMS (`U+_max_sharp` & `Multi_max_sharp`)
   ============================================================================ -/


lemma pairColorCapOK_mono {n r t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (h2 : (let k := n - t₂; let D := r * ((n - r) / (r - 1)) - t₂; max ((n - 1) / (r - 1)) (r * r - r + 1) < k ∧ D + (r * r + 2 * ((r - 1) * (r - 1))) / 3 < 2 * k ∧ (r * r < k ∨ D + r * r < 2 * k) ∧ (∀ qb dm : ℕ, 2 ≤ qb → 3 ≤ dm → qb * dm ≤ r * r → D + qb + dm - 1 < 2 * k))) :
    (let k := n - t₁; let D := r * ((n - r) / (r - 1)) - t₁; max ((n - 1) / (r - 1)) (r * r - r + 1) < k ∧ D + (r * r + 2 * ((r - 1) * (r - 1))) / 3 < 2 * k ∧ (r * r < k ∨ D + r * r < 2 * k) ∧ (∀ qb dm : ℕ, 2 ≤ qb → 3 ≤ dm → qb * dm ≤ r * r → D + qb + dm - 1 < 2 * k)) := by
  obtain ⟨h1, h2a, h2b, h2c⟩ := h2
  have hD : r * ((n - r) / (r - 1)) - t₁ ≤ (r * ((n - r) / (r - 1)) - t₂) + (t₂ - t₁) := by omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rcases h2b with ha | hb
    · left; omega
    · right; omega
  · intro qb dm hq hd hprod
    have := h2c qb dm hq hd hprod; omega

/-- **Multi-Stage Maximal-Matching Peeling Theorem (`Multi_max_sharp`):**
Given a schedule `sched : List ℕ` of matching sizes `s_i ≥ 3` (`t_max = sched.length`) such that:
1. `pairColorCapOK n r t_max` holds (so EVERY `t ≤ t_max` satisfies the sharpened pair-coloring bound!),
2. At each step `j < t_max` (having peeled `j` maximal matchings, `D_j = Hit_0 - j`),
   if `K_cur` still exceeds `2*(n - j)` then `K_cur` exceeds `matchingExistenceBound n r (sched[j]) D_j`,
   OR `K_cur` starts at `≤ 2*(n - t_max) + sched.sum` and step `j` keeps `K_cur` above `B_{s_j - 1}(D_j)`:
   Wait — cleanest general induction invariant: given a budget `T` steps and a target step function `s_at : ℕ → ℕ`! -/
theorem maximal_peel_general {n r : ℕ} (hr : 3 ≤ r)
    (T : ℕ) (hcap : (let k := n - T; let D := r * ((n - r) / (r - 1)) - T; max ((n - 1) / (r - 1)) (r * r - r + 1) < k ∧ D + (r * r + 2 * ((r - 1) * (r - 1))) / 3 < 2 * k ∧ (r * r < k ∨ D + r * r < 2 * k) ∧ (∀ qb dm : ℕ, 2 ≤ qb → 3 ≤ dm → qb * dm ≤ r * r → D + qb + dm - 1 < 2 * k)))
    (step_s : ℕ → ℕ)
    (hstep_ge3 : ∀ t < T, 3 ≤ step_s t)
    (hstep_bd : ∀ t < T, ∀ Ksz : ℕ, 2 * (n - t) < Ksz →
      Ksz ≤ 2 * (n - T) + ∑ j ∈ Finset.Ico t T, step_s j →
      (((step_s t) - 2) + ((step_s t) - 2) * (r * ((n - r) / (r - 1)) - t) + if ((step_s t) - 2) * r + r ≤ n then max ((n - ((step_s t) - 2) * r - 1) / (r - 1)) (r * r - r + 1) else 0) < Ksz) :
    ∀ (rem : ℕ) (t : ℕ) (K' : Finset (Finset (Fin n))),
      t + rem = T →
      (∀ B ∈ K', B.card = r) →
      (∀ B₁ ∈ K', ∀ B₂ ∈ K', B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) →
      (∀ A ∈ K', (((K').erase A).filter (fun _B₀ => (A ∩ _B₀).Nonempty)).card ≤ r * ((n - r) / (r - 1)) - t) →
      K'.card ≤ 2 * (n - T) + ∑ j ∈ Finset.Ico t T, step_s j →
      (∃ col : {_A₀ // _A₀ ∈ K'} → Fin (n - t), ∀ _A₀ _B₀ : {_A₀ // _A₀ ∈ K'}, _A₀ ≠ _B₀ → (_A₀.1 ∩ _B₀.1).Nonempty → col _A₀ ≠ col _B₀) := by
  intro rem
  induction rem with
  | zero =>
    intro t K' htr hunif hlin hhit hKcard
    have htT : t = T := by omega
    subst htT
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero] at hKcard
    obtain ⟨h1, h2, h3, h4⟩ := hcap
    exact pair_color_of_hit_drop hr hunif hlin hKcard hhit h1 h2 h3 h4
  | succ rem ih =>
    intro t K' htr hunif hlin hhit hKcard
    by_cases hle2 : K'.card ≤ 2 * (n - t)
    · obtain ⟨h1, h2, h3, h4⟩ := pairColorCapOK_mono (by omega : t ≤ T) hcap
      exact pair_color_of_hit_drop hr hunif hlin hle2 hhit h1 h2 h3 h4
    · have ht_lt : t < T := by omega
      have hgt2 : 2 * (n - t) < K'.card := by omega
      have hgt_bd := hstep_bd t ht_lt K'.card hgt2 hKcard
      obtain ⟨M, hMmax, hMcard⟩ := exists_maximal_matching_of_card_gt hr (hstep_ge3 t ht_lt)
        hunif hlin hhit hgt_bd
      let K'' := K' \ M
      have hK''_unif : ∀ B ∈ K'', B.card = r := fun B hB => hunif B (Finset.mem_sdiff.mp hB).1
      have hK''_lin : ∀ B₁ ∈ K'', ∀ B₂ ∈ K'', B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1 :=
        fun B₁ h1 B₂ h2 hne => hlin B₁ (Finset.mem_sdiff.mp h1).1 B₂ (Finset.mem_sdiff.mp h2).1 hne
      have hK''_hit : ∀ A ∈ K'', (((K'').erase A).filter (fun _B₀ => (A ∩ _B₀).Nonempty)).card ≤ r * ((n - r) / (r - 1)) - (t + 1) := by
        intro A hA
        have hdrop := maximal_matching_hit_drop hMmax hA
        have hold := hhit A (Finset.mem_sdiff.mp hA).1
        change ((((K' \ M)).erase A).filter (fun _B₀ => (A ∩ _B₀).Nonempty)).card ≤ _
        omega
      have hsum_split : ∑ j ∈ Finset.Ico t T, step_s j = step_s t + ∑ j ∈ Finset.Ico (t + 1) T, step_s j := by
        rw [← Finset.sum_eq_sum_Ico_succ_bot ht_lt]
      have hK''_card : K''.card ≤ 2 * (n - T) + ∑ j ∈ Finset.Ico (t + 1) T, step_s j := by
        have hsdiff := Finset.card_sdiff_of_subset hMmax.1.1
        have hM_le_K : M.card ≤ K'.card := Finset.card_le_card hMmax.1.1
        rw [hsum_split] at hKcard
        change (K' \ M).card ≤ _
        rw [hsdiff]
        omega
      have hcol'' := ih (t + 1) K'' (by omega) hK''_unif hK''_lin hK''_hit hK''_card
      have hnt : n - (t + 1) + 1 = n - t := by
        have h1 : max ((n - 1) / (r - 1)) (r * r - r + 1) < n - T := hcap.1
        omega
      rw [← hnt]
      exact isColorable_of_peel_matching hMmax.1 hcol''

/-- **THEOREM `U+_max_sharp` (1-Stage Maximal 3-Matching Peeling, ALL `r ≥ 3`, ALL `n`!):**
For ANY `r`-uniform linear hypergraph `K` on `Fin n` (`3 ≤ r`) and ANY `T : ℕ` with:
1. `pairColorCapOK n r T`,
2. `∀ t < T, matchingExistenceBound n r 3 (r * ((n - r) / (r - 1)) - t) ≤ 2 * (n - t)`,
3. `K.card ≤ 2 * n + T`,
`K` is properly **`n`-edge-colorable**!
(Asymptotically closes ALL `|K| ≤ ((3r - 5)/(r - 1)) n - O(r^2)` for ALL `n`!) -/
theorem maximal_peel_uplus_sharp {n r T : ℕ} (hr : 3 ≤ r)
    {K : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K, B.card = r)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1)
    (hcap : (let k := n - T; let D := r * ((n - r) / (r - 1)) - T; max ((n - 1) / (r - 1)) (r * r - r + 1) < k ∧ D + (r * r + 2 * ((r - 1) * (r - 1))) / 3 < 2 * k ∧ (r * r < k ∨ D + r * r < 2 * k) ∧ (∀ qb dm : ℕ, 2 ≤ qb → 3 ≤ dm → qb * dm ≤ r * r → D + qb + dm - 1 < 2 * k)))
    (hmatch : ∀ t < T, ((3 - 2) + (3 - 2) * (r * ((n - r) / (r - 1)) - t) + if (3 - 2) * r + r ≤ n then max ((n - (3 - 2) * r - 1) / (r - 1)) (r * r - r + 1) else 0) ≤ 2 * (n - t))
    (hcard : K.card ≤ 2 * n + T) :
    (∃ col : {_A₀ // _A₀ ∈ K} → Fin n, ∀ _A₀ _B₀ : {_A₀ // _A₀ ∈ K}, _A₀ ≠ _B₀ → (_A₀.1 ∩ _B₀.1).Nonempty → col _A₀ ≠ col _B₀) := by
  have hT_le_n : T ≤ n := by have := hcap.1; omega
  have hsum3 : ∀ t ≤ T, ∑ _j ∈ Finset.Ico t T, (3 : ℕ) = 3 * (T - t) := by
    intro t _; rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
  have hres := maximal_peel_general hr T hcap (fun _ => 3) (fun _ _ => le_rfl)
    (fun t ht Ksz hgt _ => lt_of_le_of_lt (hmatch t ht) hgt)
    T 0 K (zero_add T) hunif hlin
    (fun A hA => by simpa using hitCount_le_uniform (by omega : 2 ≤ r) hunif hlin hA)
    (by rw [hsum3 0 (Nat.zero_le T)]; omega)
  simpa using hres

/-- Clean closed-form single-inequality sufficient condition for `U+_max_sharp` (ALL `r ≥ 3`, ALL `n`)! -/
theorem maximal_peel_uplus_closed_form {n r T : ℕ} (hr : 3 ≤ r)
    {K : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K, B.card = r)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1)
    (hT_iso : T + max ((n - 1) / (r - 1)) (r * r - r + 1) < n)
    (hT_iia : T + r * ((n - r) / (r - 1)) + (r * r + 2 * ((r - 1) * (r - 1))) / 3 < 2 * n)
    (hT_iib1 : T + r * r < n ∨ T + r * ((n - r) / (r - 1)) + r * r < 2 * n)
    (hT_iib2 : T + r * ((n - r) / (r - 1)) + (r * r) / 2 + 2 < 2 * n)
    (hT_match : T + r * ((n - r) / (r - 1)) + max ((n - r - 1) / (r - 1)) (r * r - r + 1) ≤ 2 * n)
    (hcard : K.card ≤ 2 * n + T) :
    (∃ col : {_A₀ // _A₀ ∈ K} → Fin n, ∀ _A₀ _B₀ : {_A₀ // _A₀ ∈ K}, _A₀ ≠ _B₀ → (_A₀.1 ∩ _B₀.1).Nonempty → col _A₀ ≠ col _B₀) := by
  have hrr_le : r * r ≤ 2 * (r * r - r + 1) := by
    zify [show r ≤ r * r by nlinarith]; nlinarith
  have hM_le_rr : ((r - 1) * (r - 1)) ≤ r * r := by
    zify [show 1 ≤ r by omega]; nlinarith
  have hdiv3_le : (r * r + 2 * ((r - 1) * (r - 1))) / 3 ≤ r * r := by
    have : r * r + 2 * ((r - 1) * (r - 1)) ≤ 3 * (r * r) := by omega
    exact Nat.div_le_of_le_mul (by omega)
  have hhalf_le : (r * r) / 2 + 2 ≤ 2 * (r * r - r + 1) := by
    have h9 : 9 ≤ r * r := by nlinarith only [hr]
    omega
  have hT_lt_n : T + (r * r - r + 1) < n := lt_of_le_of_lt (Nat.add_le_add_left (le_max_right _ _) T) hT_iso
  have hcap : (let k := n - T; let D := r * ((n - r) / (r - 1)) - T; max ((n - 1) / (r - 1)) (r * r - r + 1) < k ∧ D + (r * r + 2 * ((r - 1) * (r - 1))) / 3 < 2 * k ∧ (r * r < k ∨ D + r * r < 2 * k) ∧ (∀ qb dm : ℕ, 2 ≤ qb → 3 ≤ dm → qb * dm ≤ r * r → D + qb + dm - 1 < 2 * k)) := by
    dsimp only
    refine ⟨by omega, ?_, ?_, ?_⟩
    · by_cases hTH : T ≤ r * ((n - r) / (r - 1)) <;> omega
    · rcases hT_iib1 with ha | hb
      · left; omega
      · right; by_cases hTH : T ≤ r * ((n - r) / (r - 1)) <;> omega
    · intro qb dm hq hd hprod
      have hqd : qb + dm ≤ (r * r) / 2 + 2 := by
        have h2 : 2 * (qb + dm) ≤ qb * dm + 4 := by
          have : (qb - 2) * (dm - 2) ≥ 0 := Nat.zero_le _
          zify [show 2 ≤ qb by omega, show 2 ≤ dm by omega] at this ⊢
          nlinarith
        omega
      by_cases hTH : T ≤ r * ((n - r) / (r - 1)) <;> omega
  have hmatch : ∀ t < T, ((3 - 2) + (3 - 2) * (r * ((n - r) / (r - 1)) - t) + if (3 - 2) * r + r ≤ n then max ((n - (3 - 2) * r - 1) / (r - 1)) (r * r - r + 1) else 0) ≤ 2 * (n - t) := by
    intro t ht
    simp only [show 3 - 2 = 1 from rfl, one_mul]
    have hdiv_mono : (n - r - 1) / (r - 1) ≤ (n - 1) / (r - 1) := Nat.div_le_div_right (by omega)
    have hmax_mono : max ((n - r - 1) / (r - 1)) (r * r - r + 1) ≤ max ((n - 1) / (r - 1)) (r * r - r + 1) :=
      max_le_max hdiv_mono le_rfl
    split_ifs
    · by_cases htH : t ≤ r * ((n - r) / (r - 1)) <;> omega
    · by_cases htH : t ≤ r * ((n - r) / (r - 1)) <;> omega
  exact maximal_peel_uplus_sharp hr hunif hlin hcap hmatch hcard



/- ============================================================================
   SECTION 5: EXPLICIT KERNEL-VERIFIED BREAKTHROUGH COROLLARIES
   (STS(15), r=3 n=16, r=4 n<=30 [S(2,4,28)], r=5 n<=52 [S(2,5,45)], r=6 n<=75 [S(2,6,66)])
   ============================================================================ -/

/-- **BREAKTHROUGH COROLLARY 1: ALL 3-UNIFORM LINEAR HYPERGRAPHS ON `n = 15` (ALL 80 `STS(15)`!) ARE 15-COLORABLE!** -/
theorem sts15_colorable {K : Finset (Finset (Fin 15))}
    (hunif : ∀ B ∈ K, B.card = 3)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) :
    (∃ col : {_A₀ // _A₀ ∈ K} → Fin 15, ∀ _A₀ _B₀ : {_A₀ // _A₀ ∈ K}, _A₀ ≠ _B₀ → (_A₀.1 ∩ _B₀.1).Nonempty → col _A₀ ≠ col _B₀) := by
  have hcard : K.card ≤ 35 := by
    have := card_le_of_uniform_linear (by omega : 2 ≤ 3) hunif hlin
    norm_num at this; exact this
  have hcap : (let k := 15 - 5; let D := 3 * ((15 - 3) / (3 - 1)) - 5; max ((15 - 1) / (3 - 1)) (3 * 3 - 3 + 1) < k ∧ D + (3 * 3 + 2 * ((3 - 1) * (3 - 1))) / 3 < 2 * k ∧ (3 * 3 < k ∨ D + 3 * 3 < 2 * k) ∧ (∀ qb dm : ℕ, 2 ≤ qb → 3 ≤ dm → qb * dm ≤ 3 * 3 → D + qb + dm - 1 < 2 * k)) := by
    dsimp only
    refine ⟨by omega, by omega, Or.inl (by omega), ?_⟩
    intro qb dm hq hd hprod
    have : qb ≤ 3 := by nlinarith
    have : dm ≤ 4 := by nlinarith
    omega
  refine maximal_peel_uplus_sharp (n := 15) (r := 3) (T := 5) le_rfl hunif hlin hcap ?_ (by omega)
  intro t ht
  norm_num
  omega

/-- **BREAKTHROUGH COROLLARY 2: ALL 3-UNIFORM LINEAR HYPERGRAPHS ON `n = 16` ARE 16-COLORABLE!** -/
theorem uniform_r3_n16_colorable {K : Finset (Finset (Fin 16))}
    (hunif : ∀ B ∈ K, B.card = 3)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) :
    (∃ col : {_A₀ // _A₀ ∈ K} → Fin 16, ∀ _A₀ _B₀ : {_A₀ // _A₀ ∈ K}, _A₀ ≠ _B₀ → (_A₀.1 ∩ _B₀.1).Nonempty → col _A₀ ≠ col _B₀) := by
  have hcard : K.card ≤ 37 := by
    have := card_le_of_uniform_linear (by omega : 2 ≤ 3) hunif hlin
    norm_num at this; exact this
  have hcap : (let k := 16 - 5; let D := 3 * ((16 - 3) / (3 - 1)) - 5; max ((16 - 1) / (3 - 1)) (3 * 3 - 3 + 1) < k ∧ D + (3 * 3 + 2 * ((3 - 1) * (3 - 1))) / 3 < 2 * k ∧ (3 * 3 < k ∨ D + 3 * 3 < 2 * k) ∧ (∀ qb dm : ℕ, 2 ≤ qb → 3 ≤ dm → qb * dm ≤ 3 * 3 → D + qb + dm - 1 < 2 * k)) := by
    dsimp only
    refine ⟨by omega, by omega, Or.inl (by omega), ?_⟩
    intro qb dm hq hd hprod
    have : qb ≤ 3 := by nlinarith
    have : dm ≤ 4 := by nlinarith
    omega
  refine maximal_peel_uplus_sharp (n := 16) (r := 3) (T := 5) le_rfl hunif hlin hcap ?_ (by omega)
  intro t ht
  norm_num
  omega

/-- **BREAKTHROUGH COROLLARY 3: ALL 4-UNIFORM LINEAR HYPERGRAPHS ON `n ∈ [25, 30]` (CLOSING `S(2, 4, 28)`!) ARE `n`-COLORABLE!** -/
theorem uniform_r4_25_to_30_colorable {n : ℕ} (hn1 : 25 ≤ n) (hn2 : n ≤ 30)
    {K : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K, B.card = 4)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) :
    (∃ col : {_A₀ // _A₀ ∈ K} → Fin n, ∀ _A₀ _B₀ : {_A₀ // _A₀ ∈ K}, _A₀ ≠ _B₀ → (_A₀.1 ∩ _B₀.1).Nonempty → col _A₀ ≠ col _B₀) := by
  have hcard := card_le_of_uniform_linear (by omega : 2 ≤ 4) hunif hlin
  interval_cases n
  · -- n = 25 (K <= 50 <= 2*25)
    exact maximal_peel_uplus_closed_form (T := 0) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · -- n = 26 (K <= 52 <= 2*26)
    exact maximal_peel_uplus_closed_form (T := 0) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · -- n = 27 (K <= 54 <= 2*27)
    exact maximal_peel_uplus_closed_form (T := 0) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · -- n = 28 (S(2,4,28)! K <= 63, T = 7!)
    exact maximal_peel_uplus_closed_form (T := 7) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · -- n = 29 (K <= 65, T = 7!)
    exact maximal_peel_uplus_closed_form (T := 7) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · -- n = 30 (K <= 67, T = 7!)
    exact maximal_peel_uplus_closed_form (T := 7) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)

/-- **BREAKTHROUGH COROLLARY 4: ALL 5-UNIFORM LINEAR HYPERGRAPHS ON `n ∈ [45, 52]` (PAST `2r^2 = 50`, CLOSING `S(2, 5, 45)`!) ARE `n`-COLORABLE!** -/
theorem uniform_r5_45_to_52_colorable {n : ℕ} (hn1 : 45 ≤ n) (hn2 : n ≤ 52)
    {K : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K, B.card = 5)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) :
    (∃ col : {_A₀ // _A₀ ∈ K} → Fin n, ∀ _A₀ _B₀ : {_A₀ // _A₀ ∈ K}, _A₀ ≠ _B₀ → (_A₀.1 ∩ _B₀.1).Nonempty → col _A₀ ≠ col _B₀) := by
  have hcard := card_le_of_uniform_linear (by omega : 2 ≤ 5) hunif hlin
  interval_cases n
  · -- n = 45 (S(2,5,45)! K <= 99, T = 9!)
    exact maximal_peel_uplus_closed_form (T := 9) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · -- n = 46 (K <= 101, T = 9!)
    exact maximal_peel_uplus_closed_form (T := 9) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · -- n = 47 (K <= 103, T = 9!)
    exact maximal_peel_uplus_closed_form (T := 9) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · -- n = 48 (K <= 105, T = 9!)
    exact maximal_peel_uplus_closed_form (T := 9) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · -- n = 49 (K <= 117, T = 19!)
    exact maximal_peel_uplus_closed_form (T := 19) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · -- n = 50 (2r^2! K <= 120, T = 20!)
    exact maximal_peel_uplus_closed_form (T := 20) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · -- n = 51 (K <= 122, T = 20!)
    exact maximal_peel_uplus_closed_form (T := 20) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · -- n = 52 (K <= 124, T = 20!)
    exact maximal_peel_uplus_closed_form (T := 20) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)

/-- **BREAKTHROUGH COROLLARY 5: ALL 6-UNIFORM LINEAR HYPERGRAPHS ON `n ∈ [66, 75]` (PAST `2r^2 = 72`, CLOSING `S(2, 6, 66)`!) ARE `n`-COLORABLE!** -/
theorem uniform_r6_66_to_75_colorable {n : ℕ} (hn1 : 66 ≤ n) (hn2 : n ≤ 75)
    {K : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K, B.card = 6)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) :
    (∃ col : {_A₀ // _A₀ ∈ K} → Fin n, ∀ _A₀ _B₀ : {_A₀ // _A₀ ∈ K}, _A₀ ≠ _B₀ → (_A₀.1 ∩ _B₀.1).Nonempty → col _A₀ ≠ col _B₀) := by
  have hcard := card_le_of_uniform_linear (by omega : 2 ≤ 6) hunif hlin
  interval_cases n
  · exact maximal_peel_uplus_closed_form (T := 11) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · exact maximal_peel_uplus_closed_form (T := 11) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · exact maximal_peel_uplus_closed_form (T := 11) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · exact maximal_peel_uplus_closed_form (T := 11) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · exact maximal_peel_uplus_closed_form (T := 11) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · exact maximal_peel_uplus_closed_form (T := 24) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · exact maximal_peel_uplus_closed_form (T := 24) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · exact maximal_peel_uplus_closed_form (T := 24) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · exact maximal_peel_uplus_closed_form (T := 25) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)
  · exact maximal_peel_uplus_closed_form (T := 25) (by omega) hunif hlin (by omega)
      (by omega) (Or.inl (by omega)) (by omega) (by omega) (by norm_num at hcard; omega)

/-- **BREAKTHROUGH COROLLARY 6 (ALL-`n`, ALL-`r ≥ 4` UNIVERSAL `((3r - 5)/(r - 1))n` DENSITY THEOREM):**
For EVERY `r ≥ 4` and EVERY `n ≥ 2 * r^2`, EVERY `r`-uniform linear hypergraph `K` on `Fin n` with
  `(r - 1) * |K| ≤ (3 * r - 5) * n - (r - 1) * (r^2 - r + 1)`
is properly `n`-edge-colorable! (Approaches **`3n`** as `r → ∞` — 100% pure combinatorics!) -/
theorem uniform_all_n_density_3r_minus_5 {n r : ℕ} (hr : 4 ≤ r) (hn : 2 * r * r ≤ n)
    {K : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K, B.card = r)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1)
    (hdens : (r - 1) * K.card + (r - 1) * (r * r - r + 1) ≤ (3 * r - 5) * n) :
    (∃ col : {_A₀ // _A₀ ∈ K} → Fin n, ∀ _A₀ _B₀ : {_A₀ // _A₀ ∈ K}, _A₀ ≠ _B₀ → (_A₀.1 ∩ _B₀.1).Nonempty → col _A₀ ≠ col _B₀) := by
  have hr_rr : r ≤ r * r := by nlinarith only [hr]
  have hr2_rr : r + 2 ≤ r * r := by nlinarith only [hr]
  have hrr_lt_n : r * r < n := by nlinarith only [hr, hn]
  have hr_lt_n : r + 1 ≤ n := by nlinarith only [hr, hn]
  have hdiv1 : (n - 1) / (r - 1) * (r - 1) ≤ n - 1 := Nat.div_mul_le_self _ _
  have hdiv2 : (n - r) / (r - 1) * (r - 1) ≤ n - r := Nat.div_mul_le_self _ _
  have hdiv3 : (n - r - 1) / (r - 1) * (r - 1) ≤ n - r - 1 := Nat.div_mul_le_self _ _
  have hmul_hit : (r - 1) * (r * ((n - r) / (r - 1))) ≤ r * (n - r) := by
    calc (r - 1) * (r * ((n - r) / (r - 1)))
        = r * (((n - r) / (r - 1)) * (r - 1)) := by ring
      _ ≤ r * (n - r) := Nat.mul_le_mul_left r hdiv2
  have hrr2 : 2 ≤ r * r - r := by zify [hr_rr]; nlinarith only [hr]
  have hrr1 : 1 ≤ r * r := by nlinarith only [hr]
  have hnr1 : 1 ≤ n - r := by omega
  have htrans_le : ((r - 1) * (r - 1)) ≤ r * r - r - 2 := by
    zify [show 1 ≤ r by omega, hr_rr, hrr2]; nlinarith only [hr]
  have hloss_le : (r * r + 2 * ((r - 1) * (r - 1))) / 3 ≤ r * r - 1 := by
    have : r * r + 2 * ((r - 1) * (r - 1)) ≤ 3 * (r * r - 1) := by
      zify [show 1 ≤ r by omega, hr_rr, hrr2, hrr1] at htrans_le ⊢
      nlinarith only [htrans_le, hr]
    exact Nat.div_le_of_le_mul (by omega)
  have hhalf_le : (r * r) / 2 + 2 ≤ r * r := by
    have : 4 ≤ r * r := by nlinarith only [hr]
    omega
  by_cases hle2 : K.card ≤ 2 * n
  · -- T = 0 suffices!
    have hT_iso : 0 + max ((n - 1) / (r - 1)) (r * r - r + 1) < n := by
      rw [zero_add, max_lt_iff]
      refine ⟨?_, by omega⟩
      have hlt := Nat.div_lt_self (show 0 < n - 1 by omega) (show 1 < r - 1 by omega)
      omega
    have hr_hit : r * ((n - r) / (r - 1)) + r * r < 2 * n := by
      zify [show 1 ≤ r by omega, show r ≤ n by omega] at hmul_hit hn hr ⊢
      nlinarith only [hmul_hit, hn, hr]
    have hmatch0 : 0 + r * ((n - r) / (r - 1)) + max ((n - r - 1) / (r - 1)) (r * r - r + 1) ≤ 2 * n := by
      have h1 : r * ((n - r) / (r - 1)) + (n - r - 1) / (r - 1) ≤ 2 * n := by
        zify [show 1 ≤ r by omega, show r ≤ n by omega, hnr1] at hmul_hit hdiv3 hn hr ⊢
        nlinarith only [hmul_hit, hdiv3, hn, hr]
      have h2 : r * ((n - r) / (r - 1)) + (r * r - r + 1) ≤ 2 * n := by omega
      omega
    exact maximal_peel_uplus_closed_form (T := 0) (by omega) hunif hlin hT_iso
      (by omega) (Or.inl (by omega)) (by omega) hmatch0 (by omega)
  · -- Peel T = K.card - 2 * n steps!
    let T := K.card - 2 * n
    have hT_def : K.card = 2 * n + T := by omega
    have hT_ub : (r - 1) * T + (r - 1) * (r * r - r + 1) ≤ (r - 3) * n := by
      have hdens' : (r - 1) * (2 * n + T) + (r - 1) * (r * r - r + 1) ≤ (3 * r - 5) * n := by
        rwa [← hT_def]
      zify [show 1 ≤ r by omega, show 3 ≤ r by omega, show 5 ≤ 3 * r by omega, hr_rr] at hdens' ⊢
      linarith only [hdens']
    have hT_iso : T + max ((n - 1) / (r - 1)) (r * r - r + 1) < n := by
      have h1 : T + (n - 1) / (r - 1) < n := by
        zify [show 1 ≤ r by omega, show 3 ≤ r by omega, show 1 ≤ n by omega, hr_rr] at hT_ub hdiv1 hn hr ⊢
        nlinarith only [hT_ub, hdiv1, hn, hr]
      have h2 : T + (r * r - r + 1) < n := by
        zify [show 1 ≤ r by omega, show 3 ≤ r by omega, hr_rr] at hT_ub hn hr ⊢
        nlinarith only [hT_ub, hn, hr]
      omega
    have hT_rr_hit : T + r * ((n - r) / (r - 1)) + r * r < 2 * n := by
      zify [show 1 ≤ r by omega, show 3 ≤ r by omega, show r ≤ n by omega, hr_rr] at hT_ub hmul_hit hn hr ⊢
      nlinarith only [hT_ub, hmul_hit, hn, hr]
    have hT_match : T + r * ((n - r) / (r - 1)) + max ((n - r - 1) / (r - 1)) (r * r - r + 1) ≤ 2 * n := by
      have h1 : T + r * ((n - r) / (r - 1)) + (n - r - 1) / (r - 1) ≤ 2 * n := by
        zify [show 1 ≤ r by omega, show 3 ≤ r by omega, show r ≤ n by omega, hnr1, hr_rr] at hT_ub hmul_hit hdiv3 hn hr ⊢
        nlinarith only [hT_ub, hmul_hit, hdiv3, hn, hr]
      have h2 : T + r * ((n - r) / (r - 1)) + (r * r - r + 1) ≤ 2 * n := by omega
      omega
    exact maximal_peel_uplus_closed_form (T := T) (by omega) hunif hlin
      hT_iso (by omega) (Or.inr hT_rr_hit) (by omega) hT_match (le_of_eq hT_def)


/- ============================================================================
   SECTION 8: CROWN JEWEL #2 — UNIVERSAL ALL-`r >= 5` GOLDEN-RATIO-SQUARED
   (`phi^2 r^2 = ((3 + sqrt 5)/2) r^2 ~ 2.618 r^2`) FULL STEINER SYSTEM CLOSURE!
   ============================================================================ -/

/-- **CROWN JEWEL #2 (`uniform_all_r_golden_ratio_closure`):**
For EVERY `r >= 5` and EVERY `n` satisfying `r * r + 1 ≤ n` and
`n * n + r * r * (r - 1) * (r - 2) ≤ (3 * r * r - 4 * r + 1) * n`,
EVERY `r`-uniform linear hypergraph `K` on `Fin n` is `n`-colorable! -/
theorem uniform_all_r_golden_ratio_closure {n r : ℕ} (hr : 5 ≤ r)
    (hn_lo : r * r + 1 ≤ n)
    (hn_hi : n * n + r * r * (r - 1) * (r - 2) ≤ (3 * r * r - 4 * r + 1) * n)
    {K : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K, B.card = r)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) :
    (∃ col : {_A₀ // _A₀ ∈ K} → Fin n, ∀ _A₀ _B₀ : {_A₀ // _A₀ ∈ K}, _A₀ ≠ _B₀ → (_A₀.1 ∩ _B₀.1).Nonempty → col _A₀ ≠ col _B₀) := by
  have hr_rr : r ≤ r * r := by nlinarith only [hr]
  have h4r_3rr : 4 * r ≤ 3 * r * r := by nlinarith only [hr]
  have hr_le_n : r ≤ n := by nlinarith only [hr, hn_lo]
  have hn_ub : n ≤ 3 * r * r - 4 * r + 1 := by
    have h1 : n * n ≤ (3 * r * r - 4 * r + 1) * n := le_trans (Nat.le_add_right _ _) hn_hi
    exact Nat.le_of_mul_le_mul_right h1 (by omega : 0 < n)
  have hΔ_le : (n - 1) / (r - 1) ≤ r * r - r + 1 := by
    refine Nat.div_le_of_le_mul ?_
    zify [show 1 ≤ r by omega, show 1 ≤ n by omega, hr_rr, h4r_3rr] at hn_ub hr ⊢
    nlinarith only [hn_ub, hr]
  have hΔrem_le : (n - r - 1) / (r - 1) ≤ r * r - r + 1 :=
    (Nat.div_le_div_right (by omega)).trans hΔ_le
  have hmax1 : max ((n - 1) / (r - 1)) (r * r - r + 1) = r * r - r + 1 := max_eq_right hΔ_le
  have hmax2 : max ((n - r - 1) / (r - 1)) (r * r - r + 1) = r * r - r + 1 := max_eq_right hΔrem_le
  have hdiv2 : (n - r) / (r - 1) * (r - 1) ≤ n - r := Nat.div_mul_le_self _ _
  have hmul_hit : (r - 1) * (r * ((n - r) / (r - 1))) ≤ r * (n - r) := by
    calc (r - 1) * (r * ((n - r) / (r - 1)))
        = r * (((n - r) / (r - 1)) * (r - 1)) := by ring
      _ ≤ r * (n - r) := Nat.mul_le_mul_left r hdiv2
  have hloss_le : (r * r + 2 * ((r - 1) * (r - 1))) / 3 ≤ r * r - r + 1 := by
    have h1 : r * r + 2 * ((r - 1) * (r - 1)) ≤ 3 * (r * r - r + 1) := by
      zify [show 1 ≤ r by omega, hr_rr]; nlinarith only [hr]
    exact Nat.div_le_of_le_mul (by omega)
  have hhalf_le : (r * r) / 2 + 2 ≤ r * r - r + 1 := by
    have h2 : r * r + 4 ≤ 2 * (r * r - r + 1) := by
      zify [hr_rr]; nlinarith only [hr]
    omega
  have hKcard := card_le_of_uniform_linear (by omega : 2 ≤ r) hunif hlin
  have hKmul : r * (r - 1) * K.card ≤ n * (n - 1) := by
    have h1 : r * K.card ≤ n * ((n - 1) / (r - 1)) := by
      have := Nat.mul_le_mul_left r hKcard
      exact this.trans (Nat.mul_div_le _ _)
    have h2 : (r - 1) * (r * K.card) ≤ n * (((n - 1) / (r - 1)) * (r - 1)) := by
      calc (r - 1) * (r * K.card) ≤ (r - 1) * (n * ((n - 1) / (r - 1))) := Nat.mul_le_mul_left _ h1
        _ = n * (((n - 1) / (r - 1)) * (r - 1)) := by ring
    have h3 : n * (((n - 1) / (r - 1)) * (r - 1)) ≤ n * (n - 1) :=
      Nat.mul_le_mul_left n (Nat.div_mul_le_self _ _)
    calc r * (r - 1) * K.card = (r - 1) * (r * K.card) := by ring
      _ ≤ n * (n - 1) := h2.trans h3
  by_cases hle2 : K.card ≤ 2 * n
  · have hmatch0 : 0 + r * ((n - r) / (r - 1)) + max ((n - r - 1) / (r - 1)) (r * r - r + 1) < 2 * n := by
      rw [zero_add, hmax2]
      have hmul : (r - 1) * (r * ((n - r) / (r - 1)) + (r * r - r + 1)) < (r - 1) * (2 * n) := by
        zify [show 1 ≤ r by omega, hr_le_n, hr_rr] at hmul_hit hn_lo hr ⊢
        nlinarith only [hmul_hit, hn_lo, hr]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hiso0 : 0 + max ((n - 1) / (r - 1)) (r * r - r + 1) < n := by
      rw [zero_add, hmax1]; omega
    exact maximal_peel_uplus_closed_form (T := 0) (by omega) hunif hlin hiso0
      (by rw [hmax2] at hmatch0; omega)
      (Or.inl (by omega))
      (by rw [hmax2] at hmatch0; omega)
      (le_of_lt hmatch0)
      (by omega)
  · let T := K.card - 2 * n
    have hT_def : K.card = 2 * n + T := by omega
    have hT_pos : 1 ≤ T := by omega
    have hn_gt_2rr : 2 * r * (r - 1) < n := by
      have hrr_pos : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
      have hgt : r * (r - 1) * (2 * n) < n * (n - 1) :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega : 2 * n < K.card) hrr_pos) hKmul
      have hgt2 : (2 * r * (r - 1)) * n < (n - 1) * n := by linarith
      have : 2 * r * (r - 1) < n - 1 := Nat.lt_of_mul_lt_mul_right hgt2
      omega
    have hT_ub : (r - 1) * T + r * (r - 1) * (r - 2) ≤ (r - 2) * n := by
      have h1 : r * ((r - 1) * T + r * (r - 1) * (r - 2)) ≤ r * ((r - 2) * n) := by
        rw [hT_def] at hKmul
        zify [show 1 ≤ r by omega, show 2 ≤ r by omega, show 1 ≤ n by omega, h4r_3rr] at hKmul hn_hi ⊢
        nlinarith only [hKmul, hn_hi]
      exact Nat.le_of_mul_le_mul_left h1 (by omega : 0 < r)
    have hT_match_lt : T + r * ((n - r) / (r - 1)) + (r * r - r + 1) < 2 * n := by
      have hmul : (r - 1) * (T + r * ((n - r) / (r - 1)) + (r * r - r + 1)) < (r - 1) * (2 * n) := by
        zify [show 1 ≤ r by omega, show 2 ≤ r by omega, hr_le_n, hr_rr] at hT_ub hmul_hit hr ⊢
        nlinarith only [hT_ub, hmul_hit, hr]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hT_rr_lt : T + r * r < n := by
      have hmul : (r - 1) * (T + r * r) < (r - 1) * n := by
        zify [show 1 ≤ r by omega, show 2 ≤ r by omega] at hT_ub hn_gt_2rr hr ⊢
        nlinarith only [hT_ub, hn_gt_2rr, hr]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hT_iso : T + max ((n - 1) / (r - 1)) (r * r - r + 1) < n := by
      rw [hmax1]; omega
    exact maximal_peel_uplus_closed_form (T := T) (by omega) hunif hlin hT_iso
      (by omega)
      (Or.inl hT_rr_lt)
      (by omega)
      (by rw [hmax2]; exact le_of_lt hT_match_lt)
      (le_of_eq hT_def)

/-- **UNIVERSAL CLEAN COROLLARY 1: ALL `r >= 5` CLOSED UP TO `n <= 2 * r^2`!** -/
theorem uniform_all_r_le_2r2 {n r : ℕ} (hr : 5 ≤ r) (hn1 : r * r + 1 ≤ n) (hn2 : n ≤ 2 * r * r)
    {K : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K, B.card = r)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) :
    (∃ col : {_A₀ // _A₀ ∈ K} → Fin n, ∀ _A₀ _B₀ : {_A₀ // _A₀ ∈ K}, _A₀ ≠ _B₀ → (_A₀.1 ∩ _B₀.1).Nonempty → col _A₀ ≠ col _B₀) := by
  refine uniform_all_r_golden_ratio_closure hr hn1 ?_ hunif hlin
  have h4r : 4 * r ≤ 3 * r * r := by nlinarith only [hr]
  zify [show 1 ≤ r by omega, show 2 ≤ r by omega, h4r] at hn1 hn2 hr ⊢
  have h1 : (n : ℤ) - 2 * (r : ℤ) ^ 2 ≤ 0 := by linarith
  have h2 : (0 : ℤ) ≤ (n : ℤ) - ((r : ℤ) ^ 2 - 4 * r + 1) := by nlinarith only [hn1, hr]
  have hprod : ((n : ℤ) - 2 * (r : ℤ) ^ 2) * ((n : ℤ) - ((r : ℤ) ^ 2 - 4 * r + 1)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h1 h2
  have hrem : (0 : ℤ) ≤ (r : ℤ) ^ 2 * ((r : ℤ) - 5) * (r : ℤ) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
  have hrem2 : (0 : ℤ) ≤ (r : ℤ) ^ 2 * ((r : ℤ) - 2) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith only [hprod, hrem, hrem2]

/-- **UNIVERSAL CLEAN COROLLARY 2: ALL `r >= 6` CLOSED UP TO `2 * n <= 5 * r^2 - 5 * r` (`~2.5 r^2`)!** -/
theorem uniform_all_r_5_halves_r2 {n r : ℕ} (hr : 6 ≤ r) (hn1 : r * r + 1 ≤ n)
    (hn2 : 2 * n ≤ 5 * r * r - 5 * r)
    {K : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K, B.card = r)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) :
    (∃ col : {_A₀ // _A₀ ∈ K} → Fin n, ∀ _A₀ _B₀ : {_A₀ // _A₀ ∈ K}, _A₀ ≠ _B₀ → (_A₀.1 ∩ _B₀.1).Nonempty → col _A₀ ≠ col _B₀) := by
  refine uniform_all_r_golden_ratio_closure (by omega) hn1 ?_ hunif hlin
  have h4r : 4 * r ≤ 3 * r * r := by nlinarith only [hr]
  have h5r : 5 * r ≤ 5 * r * r := by nlinarith only [hr]
  zify [show 1 ≤ r by omega, show 2 ≤ r by omega, h4r, h5r] at hn1 hn2 hr ⊢
  have hleft : (0 : ℤ) ≤ (2 * (n : ℤ) - ((r : ℤ) ^ 2 - 3 * r + 2)) := by nlinarith only [hn1, hr]
  have hright : (2 * (n : ℤ) - (5 * (r : ℤ) ^ 2 - 5 * r)) ≤ 0 := by linarith
  have hprod : (2 * (n : ℤ) - (5 * (r : ℤ) ^ 2 - 5 * r)) * (2 * (n : ℤ) - ((r : ℤ) ^ 2 - 3 * r + 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hright hleft
  have hrem1 : (0 : ℤ) ≤ ((r : ℤ) - 6) * (r : ℤ) ^ 3 :=
    mul_nonneg (by linarith) (pow_nonneg (by linarith) 3)
  have hrem2 : (0 : ℤ) ≤ 4 * (r : ℤ) ^ 2 * ((r : ℤ) - 5) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
  have hrem3 : (0 : ℤ) ≤ 4 * (r : ℤ) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  nlinarith only [hprod, hrem1, hrem2, hrem3]

end MaximalPeelUPlus

namespace E19Wave7Finite

open Finset
open scoped Classical

/-! ## Section 1: Sharp Pair-Coloring Upgrades (`r^2 <= k_col`, `Odd dm`, `k = 9, D = 13` for `r = 3`) -/

/-- **5-Line Pair-Overlap Lemma (`cross_disjoint_sum_le_2rr_sub_2`):**
If `A ⊥ B ∈ J₁` and `A' ⊥ B' ∈ J₂` (`r`-sets, `r ≥ 3`), `Disjoint J₁ J₂`, `J₁ ∪ J₂` is linear,
every block of `J₁` hits both `A', B'`, and every block of `J₂` hits both `A, B`, then
`J₁.card + J₂.card ≤ 2 * r * r - 2` (because both `{a₁, b₂}` and `{a₂, b₁}` lie in `(A' × B') ∩ (A × B)`!). -/
lemma cross_disjoint_sum_le_2rr_sub_2 {n r : ℕ} (_hr : 2 ≤ r)
    {J₁ J₂ : Finset (Finset (Fin n))} {A B A' B' : Finset (Fin n)}
    (_hA : A ∈ J₁) (_hB : B ∈ J₁) (hA' : A' ∈ J₂) (hB' : B' ∈ J₂)
    (hAc : A.card = r) (hBc : B.card = r) (hA'c : A'.card = r) (hB'c : B'.card = r)
    (hAB : Disjoint A B) (hA'B' : Disjoint A' B') (hJdisj : Disjoint J₁ J₂)
    (hlin : ∀ E₁ ∈ J₁ ∪ J₂, ∀ E₂ ∈ J₁ ∪ J₂, E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1)
    (h1 : ∀ E ∈ J₁, (E ∩ A').Nonempty ∧ (E ∩ B').Nonempty)
    (h2 : ∀ F ∈ J₂, (F ∩ A).Nonempty ∧ (F ∩ B).Nonempty) :
    J₁.card + J₂.card ≤ 2 * r * r - 2 := by
  have hex1 : ∀ E : {E // E ∈ J₁}, ∃ x ∈ A', ∃ y ∈ B', x ∈ E.1 ∧ y ∈ E.1 := fun E => by
    obtain ⟨x, hx⟩ := (h1 E.1 E.2).1
    obtain ⟨y, hy⟩ := (h1 E.1 E.2).2
    exact ⟨x, (mem_inter.mp hx).2, y, (mem_inter.mp hy).2, (mem_inter.mp hx).1, (mem_inter.mp hy).1⟩
  choose x1 hx1A' y1 hy1B' hx1E hy1E using hex1
  have hex2 : ∀ F : {F // F ∈ J₂}, ∃ u ∈ A, ∃ v ∈ B, u ∈ F.1 ∧ v ∈ F.1 := fun F => by
    obtain ⟨u, hu⟩ := (h2 F.1 F.2).1
    obtain ⟨v, hv⟩ := (h2 F.1 F.2).2
    exact ⟨u, (mem_inter.mp hu).2, v, (mem_inter.mp hv).2, (mem_inter.mp hu).1, (mem_inter.mp hv).1⟩
  choose u2 hu2A v2 hv2B hu2F hv2F using hex2
  let P₁ : Finset (Finset (Fin n)) := (A' ×ˢ B').image (fun p => {p.1, p.2})
  let P₂ : Finset (Finset (Fin n)) := (A ×ˢ B).image (fun p => {p.1, p.2})
  let f : {E // E ∈ J₁ ∪ J₂} → Finset (Fin n) := fun E =>
    if h : E.1 ∈ J₁ then {x1 ⟨E.1, h⟩, y1 ⟨E.1, h⟩}
    else {u2 ⟨E.1, (mem_union.mp E.2).resolve_left h⟩, v2 ⟨E.1, (mem_union.mp E.2).resolve_left h⟩}
  have hf_sub_E : ∀ E : {E // E ∈ J₁ ∪ J₂}, f E ⊆ E.1 ∧ (f E).card = 2 := by
    intro E
    dsimp only [f]
    by_cases hE1 : E.1 ∈ J₁
    · rw [dif_pos hE1]
      have hne : x1 ⟨E.1, hE1⟩ ≠ y1 ⟨E.1, hE1⟩ := fun e =>
        disjoint_left.mp hA'B' (hx1A' ⟨E.1, hE1⟩) (e ▸ hy1B' ⟨E.1, hE1⟩)
      exact ⟨insert_subset (hx1E _) (singleton_subset_iff.mpr (hy1E _)), card_pair hne⟩
    · rw [dif_neg hE1]
      have hE2 : E.1 ∈ J₂ := (mem_union.mp E.2).resolve_left hE1
      have hne : u2 ⟨E.1, hE2⟩ ≠ v2 ⟨E.1, hE2⟩ := fun e =>
        disjoint_left.mp hAB (hu2A ⟨E.1, hE2⟩) (e ▸ hv2B ⟨E.1, hE2⟩)
      exact ⟨insert_subset (hu2F _) (singleton_subset_iff.mpr (hv2F _)), card_pair hne⟩
  have hf_mem : ∀ E : {E // E ∈ J₁ ∪ J₂}, f E ∈ P₁ ∪ P₂ := by
    intro E
    dsimp only [f]
    by_cases hE1 : E.1 ∈ J₁
    · rw [dif_pos hE1]
      exact mem_union_left _ (mem_image.mpr ⟨(x1 ⟨E.1, hE1⟩, y1 ⟨E.1, hE1⟩),
        mem_product.mpr ⟨hx1A' _, hy1B' _⟩, rfl⟩)
    · rw [dif_neg hE1]
      have hE2 : E.1 ∈ J₂ := (mem_union.mp E.2).resolve_left hE1
      exact mem_union_right _ (mem_image.mpr ⟨(u2 ⟨E.1, hE2⟩, v2 ⟨E.1, hE2⟩),
        mem_product.mpr ⟨hu2A _, hv2B _⟩, rfl⟩)
  have hf_inj : Function.Injective f := by
    intro E₁ E₂ heq
    by_contra hne
    have hsub : f E₁ ⊆ E₁.1 ∩ E₂.1 := subset_inter (hf_sub_E E₁).1 (heq ▸ (hf_sub_E E₂).1)
    have hle := (card_le_card hsub).trans (hlin E₁.1 E₁.2 E₂.1 E₂.2 (fun e => hne (Subtype.ext e)))
    rw [(hf_sub_E E₁).2] at hle; omega
  have hcard_le : (J₁ ∪ J₂).card ≤ (P₁ ∪ P₂).card := by
    have h1 := Fintype.card_le_of_injective (fun E : {E // E ∈ J₁ ∪ J₂} => (⟨f E, hf_mem E⟩ : {p // p ∈ P₁ ∪ P₂}))
      (fun E₁ E₂ h => hf_inj (congrArg Subtype.val h))
    simpa only [Fintype.card_coe] using h1
  -- Show `2 ≤ (P₁ ∩ P₂).card` via `{a₁, b₂}` and `{a₂, b₁}`!
  obtain ⟨a₁, ha₁⟩ := (h2 A' hA').1
  obtain ⟨b₁, hb₁⟩ := (h2 A' hA').2
  obtain ⟨a₂, ha₂⟩ := (h2 B' hB').1
  obtain ⟨b₂, hb₂⟩ := (h2 B' hB').2
  have ha₁A' : a₁ ∈ A' := (mem_inter.mp ha₁).1
  have ha₁A  : a₁ ∈ A  := (mem_inter.mp ha₁).2
  have hb₁A' : b₁ ∈ A' := (mem_inter.mp hb₁).1
  have hb₁B  : b₁ ∈ B  := (mem_inter.mp hb₁).2
  have ha₂B' : a₂ ∈ B' := (mem_inter.mp ha₂).1
  have ha₂A  : a₂ ∈ A  := (mem_inter.mp ha₂).2
  have hb₂B' : b₂ ∈ B' := (mem_inter.mp hb₂).1
  have hb₂B  : b₂ ∈ B  := (mem_inter.mp hb₂).2
  have hp1_mem : ({a₁, b₂} : Finset (Fin n)) ∈ P₁ ∩ P₂ := mem_inter.mpr
    ⟨mem_image.mpr ⟨(a₁, b₂), mem_product.mpr ⟨ha₁A', hb₂B'⟩, rfl⟩,
     mem_image.mpr ⟨(a₁, b₂), mem_product.mpr ⟨ha₁A, hb₂B⟩, rfl⟩⟩
  have hp2_mem : ({a₂, b₁} : Finset (Fin n)) ∈ P₁ ∩ P₂ := mem_inter.mpr
    ⟨mem_image.mpr ⟨(b₁, a₂), mem_product.mpr ⟨hb₁A', ha₂B'⟩, pair_comm b₁ a₂⟩,
     mem_image.mpr ⟨(a₂, b₁), mem_product.mpr ⟨ha₂A, hb₁B⟩, rfl⟩⟩
  have hp1_ne_p2 : ({a₁, b₂} : Finset (Fin n)) ≠ {a₂, b₁} := by
    intro heq
    have ha₁_in : a₁ ∈ ({a₂, b₁} : Finset (Fin n)) := heq ▸ mem_insert_self a₁ {b₂}
    rcases mem_insert.mp ha₁_in with h1 | h2
    · exact disjoint_left.mp hA'B' ha₁A' (h1 ▸ ha₂B')
    · exact disjoint_left.mp hAB ha₁A (mem_singleton.mp h2 ▸ hb₁B)
  have hinter_ge2 : 2 ≤ (P₁ ∩ P₂).card := by
    have hsub : ({({a₁, b₂} : Finset (Fin n)), {a₂, b₁}} : Finset (Finset (Fin n))) ⊆ P₁ ∩ P₂ :=
      insert_subset hp1_mem (singleton_subset_iff.mpr hp2_mem)
    have hle := card_le_card hsub
    rwa [card_pair hp1_ne_p2] at hle
  have hP1_le : P₁.card ≤ r * r := by
    calc P₁.card ≤ (A' ×ˢ B').card := card_image_le
      _ = A'.card * B'.card := card_product A' B'
      _ = r * r := by rw [hA'c, hB'c]
  have hP2_le : P₂.card ≤ r * r := by
    calc P₂.card ≤ (A ×ˢ B).card := card_image_le
      _ = A.card * B.card := card_product A B
      _ = r * r := by rw [hAc, hBc]
  have hunion_id := card_union_add_card_inter P₁ P₂
  have hJunion : (J₁ ∪ J₂).card = J₁.card + J₂.card := card_union_of_disjoint hJdisj
  have h2rr : 2 * r * r = r * r + r * r := by ring
  omega

/-- **20-Line `r = 3` Full-Cross `Iiso` Killer (`iiso_card_le_2_of_full_cross_r3`):**
For `r = 3`, rules out the unique tight boundary case of `k = 9, D = 13` (`|V₁| = 5, |V₂| = 5, |I| = 4`):
if `V₁, V₂, I` are pairwise disjoint 3-uniform linear families with `A ⊥ B ∈ V₁`, `A' ⊥ B' ∈ V₂`,
`(V₁ ∪ I).card = 9` all hitting `A', B'`, `(V₂ ∪ I).card = 9` all hitting `A, B`, and `I` pairwise
intersecting, then `I.card ≤ 2` (so `I.card = 4` is IMPOSSIBLE!). -/
lemma iiso_card_le_2_of_full_cross_r3 {n : ℕ}
    {V₁ V₂ I : Finset (Finset (Fin n))} {A B A' B' : Finset (Fin n)}
    (hA : A ∈ V₁) (hB : B ∈ V₁) (hA' : A' ∈ V₂) (hB' : B' ∈ V₂)
    (hAB : Disjoint A B) (hA'B' : Disjoint A' B')
    (hd12 : Disjoint V₁ V₂) (hd1I : Disjoint V₁ I) (hd2I : Disjoint V₂ I)
    (hunif : ∀ E ∈ V₁ ∪ V₂ ∪ I, E.card = 3)
    (hlin : ∀ E₁ ∈ V₁ ∪ V₂ ∪ I, ∀ E₂ ∈ V₁ ∪ V₂ ∪ I, E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1)
    (hIint : ∀ E₁ ∈ I, ∀ E₂ ∈ I, (E₁ ∩ E₂).Nonempty)
    (h1hit : ∀ E ∈ V₁ ∪ I, (E ∩ A').Nonempty ∧ (E ∩ B').Nonempty)
    (h2hit : ∀ E ∈ V₂ ∪ I, (E ∩ A).Nonempty ∧ (E ∩ B).Nonempty)
    (hc1 : (V₁ ∪ I).card = 9) (hc2 : (V₂ ∪ I).card = 9) :
    I.card ≤ 2 := by
  have hA_in : A ∈ V₁ ∪ V₂ ∪ I := mem_union_left _ (mem_union_left _ hA)
  have hB_in : B ∈ V₁ ∪ V₂ ∪ I := mem_union_left _ (mem_union_left _ hB)
  have hA'_in : A' ∈ V₁ ∪ V₂ ∪ I := mem_union_left _ (mem_union_right _ hA')
  have hB'_in : B' ∈ V₁ ∪ V₂ ∪ I := mem_union_left _ (mem_union_right _ hB')
  have hAc : A.card = 3 := hunif A hA_in
  have hBc : B.card = 3 := hunif B hB_in
  have hA'c : A'.card = 3 := hunif A' hA'_in
  have hB'c : B'.card = 3 := hunif B' hB'_in
  -- Helper: any 9-element linear family hitting disjoint 3-sets `X ⊥ Y` covers EVERY pair `(x, y) ∈ X × Y`!
  have hcover : ∀ (S : Finset (Finset (Fin n))) (X Y : Finset (Fin n)),
      S ⊆ V₁ ∪ V₂ ∪ I → X.card = 3 → Y.card = 3 → Disjoint X Y → S.card = 9 →
      (∀ E ∈ S, (E ∩ X).Nonempty ∧ (E ∩ Y).Nonempty) →
      ∀ x ∈ X, ∀ y ∈ Y, ∃ E ∈ S, x ∈ E ∧ y ∈ E := by
    intro S X Y hSsub hXc hYc hXY hSc hShit x hx y hy
    have hex : ∀ E : {E // E ∈ S}, ∃ p : Fin n × Fin n, p ∈ X ×ˢ Y ∧ p.1 ∈ E.1 ∧ p.2 ∈ E.1 := fun E => by
      obtain ⟨u, hu⟩ := (hShit E.1 E.2).1
      obtain ⟨v, hv⟩ := (hShit E.1 E.2).2
      exact ⟨(u, v), mem_product.mpr ⟨(mem_inter.mp hu).2, (mem_inter.mp hv).2⟩,
        (mem_inter.mp hu).1, (mem_inter.mp hv).1⟩
    choose f hfXY hf1 hf2 using hex
    have hfinj : Function.Injective (fun E : {E // E ∈ S} => (⟨f E, hfXY E⟩ : {p // p ∈ X ×ˢ Y})) := by
      intro E₁ E₂ heq
      by_contra hne
      have hfeq : f E₁ = f E₂ := congrArg Subtype.val heq
      have hne12 : (f E₁).1 ≠ (f E₁).2 := fun e =>
        disjoint_left.mp hXY (mem_product.mp (hfXY E₁)).1 (e ▸ (mem_product.mp (hfXY E₁)).2)
      have hsub : ({(f E₁).1, (f E₁).2} : Finset (Fin n)) ⊆ E₁.1 ∩ E₂.1 :=
        insert_subset (mem_inter.mpr ⟨hf1 E₁, hfeq ▸ hf1 E₂⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hf2 E₁, hfeq ▸ hf2 E₂⟩))
      have hle := (card_le_card hsub).trans (hlin E₁.1 (hSsub E₁.2) E₂.1 (hSsub E₂.2) (fun e => hne (Subtype.ext e)))
      rw [card_pair hne12] at hle; omega
    have hcard_eq : Fintype.card {E // E ∈ S} = Fintype.card {p // p ∈ X ×ˢ Y} := by
      simp only [Fintype.card_coe, hSc, card_product, hXc, hYc]
    have hsurj := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hfinj, hcard_eq⟩ |>.2
    obtain ⟨E, hE⟩ := hsurj ⟨(x, y), mem_product.mpr ⟨hx, hy⟩⟩
    have hfeq : f E = (x, y) := congrArg Subtype.val hE
    have h1 := hf1 E; have h2 := hf2 E
    rw [hfeq] at h1 h2
    exact ⟨E.1, E.2, h1, h2⟩
  -- Pick the 4 intersection vertices `a₁, b₁, a₂, b₂`!
  obtain ⟨a₁, ha₁⟩ := (h2hit A' (mem_union_left _ hA')).1
  obtain ⟨b₁, hb₁⟩ := (h2hit A' (mem_union_left _ hA')).2
  obtain ⟨a₂, ha₂⟩ := (h2hit B' (mem_union_left _ hB')).1
  obtain ⟨b₂, hb₂⟩ := (h2hit B' (mem_union_left _ hB')).2
  have ha₁A' : a₁ ∈ A' := (mem_inter.mp ha₁).1
  have ha₁A  : a₁ ∈ A  := (mem_inter.mp ha₁).2
  have hb₁A' : b₁ ∈ A' := (mem_inter.mp hb₁).1
  have hb₁B  : b₁ ∈ B  := (mem_inter.mp hb₁).2
  have ha₂B' : a₂ ∈ B' := (mem_inter.mp ha₂).1
  have ha₂A  : a₂ ∈ A  := (mem_inter.mp ha₂).2
  have hb₂B' : b₂ ∈ B' := (mem_inter.mp hb₂).1
  have hb₂B  : b₂ ∈ B  := (mem_inter.mp hb₂).2
  have ha₁_ne_a₂ : a₁ ≠ a₂ := fun e => disjoint_left.mp hA'B' ha₁A' (e ▸ ha₂B')
  have hb₁_ne_b₂ : b₁ ≠ b₂ := fun e => disjoint_left.mp hA'B' hb₁A' (e ▸ hb₂B')
  have ha₁_ne_b₁ : a₁ ≠ b₁ := fun e => disjoint_left.mp hAB ha₁A (e ▸ hb₁B)
  have ha₁_ne_b₂ : a₁ ≠ b₂ := fun e => disjoint_left.mp hAB ha₁A (e ▸ hb₂B)
  have ha₂_ne_b₁ : a₂ ≠ b₁ := fun e => disjoint_left.mp hAB ha₂A (e ▸ hb₁B)
  have ha₂_ne_b₂ : a₂ ≠ b₂ := fun e => disjoint_left.mp hAB ha₂A (e ▸ hb₂B)
  -- Helper: any block in `V₁ ∪ I` and block in `V₂ ∪ I` sharing a pair `{u, v}` (`u ≠ v`) must coincide and lie in `I`!
  have h1sub : V₁ ∪ I ⊆ V₁ ∪ V₂ ∪ I := fun E hE => by
    rcases mem_union.mp hE with h1 | h2
    · exact mem_union_left _ (mem_union_left _ h1)
    · exact mem_union_right _ h2
  have h2sub : V₂ ∪ I ⊆ V₁ ∪ V₂ ∪ I := fun E hE => by
    rcases mem_union.mp hE with h1 | h2
    · exact mem_union_left _ (mem_union_right _ h1)
    · exact mem_union_right _ h2
  have hpair_in_I : ∀ u v : Fin n, u ≠ v →
      (∃ E₁ ∈ V₁ ∪ I, u ∈ E₁ ∧ v ∈ E₁) → (∃ E₂ ∈ V₂ ∪ I, u ∈ E₂ ∧ v ∈ E₂) →
      ∃ E ∈ I, u ∈ E ∧ v ∈ E := by
    rintro u v huv ⟨E₁, hE₁, hu1, hv1⟩ ⟨E₂, hE₂, hu2, hv2⟩
    have hEq : E₁ = E₂ := by
      by_contra hne
      have hsub : ({u, v} : Finset (Fin n)) ⊆ E₁ ∩ E₂ :=
        insert_subset (mem_inter.mpr ⟨hu1, hu2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv1, hv2⟩))
      have hle := (card_le_card hsub).trans (hlin E₁ (h1sub hE₁) E₂ (h2sub hE₂) hne)
      rw [card_pair huv] at hle; omega
    subst hEq
    rcases mem_union.mp hE₁ with hV1 | hI
    · rcases mem_union.mp hE₂ with hV2 | hI
      · exact (disjoint_left.mp hd12 hV1 hV2).elim
      · exact ⟨E₁, hI, hu1, hv1⟩
    · exact ⟨E₁, hI, hu1, hv1⟩
  obtain ⟨E₁, hE₁I, ha₁E₁, hb₂E₁⟩ := hpair_in_I a₁ b₂ ha₁_ne_b₂
    (hcover (V₁ ∪ I) A' B' h1sub hA'c hB'c hA'B' hc1 h1hit a₁ ha₁A' b₂ hb₂B')
    (hcover (V₂ ∪ I) A B h2sub hAc hBc hAB hc2 h2hit a₁ ha₁A b₂ hb₂B)
  obtain ⟨F₁, hF₁I, ha₂F₁, hb₁F₁⟩ := hpair_in_I a₂ b₁ ha₂_ne_b₁
    (hcover (V₁ ∪ I) A' B' h1sub hA'c hB'c hA'B' hc1 h1hit b₁ hb₁A' a₂ ha₂B' |>.imp fun E hE => ⟨hE.1, hE.2.2, hE.2.1⟩)
    (hcover (V₂ ∪ I) A B h2sub hAc hBc hAB hc2 h2hit a₂ ha₂A b₁ hb₁B)
  -- `E₁ ∩ F₁` gives a common 3rd vertex `w ∉ A ∪ B ∪ A' ∪ B'`!
  obtain ⟨w, hwEF⟩ := hIint E₁ hE₁I F₁ hF₁I
  have hwE₁ : w ∈ E₁ := (mem_inter.mp hwEF).1
  have hwF₁ : w ∈ F₁ := (mem_inter.mp hwEF).2
  have hE₁_in : E₁ ∈ V₁ ∪ V₂ ∪ I := mem_union_right _ hE₁I
  have hF₁_in : F₁ ∈ V₁ ∪ V₂ ∪ I := mem_union_right _ hF₁I
  have hw_not_A : w ∉ A := fun hwA => by
    have hE₁neA : E₁ ≠ A := fun e => disjoint_right.mp hd1I hE₁I (e ▸ hA)
    have hF₁neA : F₁ ≠ A := fun e => disjoint_right.mp hd1I hF₁I (e ▸ hA)
    by_cases h1 : w = a₁
    · have hsub : ({a₁, a₂} : Finset (Fin n)) ⊆ F₁ ∩ A :=
        insert_subset (mem_inter.mpr ⟨h1 ▸ hwF₁, ha₁A⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha₂F₁, ha₂A⟩))
      have hle := (card_le_card hsub).trans (hlin F₁ hF₁_in A hA_in hF₁neA)
      rw [card_pair ha₁_ne_a₂] at hle; omega
    · have hsub : ({a₁, w} : Finset (Fin n)) ⊆ E₁ ∩ A :=
        insert_subset (mem_inter.mpr ⟨ha₁E₁, ha₁A⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwE₁, hwA⟩))
      have hle := (card_le_card hsub).trans (hlin E₁ hE₁_in A hA_in hE₁neA)
      rw [card_pair (Ne.symm h1)] at hle; omega
  have hw_not_B : w ∉ B := fun hwB => by
    have hE₁neB : E₁ ≠ B := fun e => disjoint_right.mp hd1I hE₁I (e ▸ hB)
    have hF₁neB : F₁ ≠ B := fun e => disjoint_right.mp hd1I hF₁I (e ▸ hB)
    by_cases h1 : w = b₂
    · have hsub : ({b₁, b₂} : Finset (Fin n)) ⊆ F₁ ∩ B :=
        insert_subset (mem_inter.mpr ⟨hb₁F₁, hb₁B⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h1 ▸ hwF₁, hb₂B⟩))
      have hle := (card_le_card hsub).trans (hlin F₁ hF₁_in B hB_in hF₁neB)
      rw [card_pair hb₁_ne_b₂] at hle; omega
    · have hsub : ({b₂, w} : Finset (Fin n)) ⊆ E₁ ∩ B :=
        insert_subset (mem_inter.mpr ⟨hb₂E₁, hb₂B⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwE₁, hwB⟩))
      have hle := (card_le_card hsub).trans (hlin E₁ hE₁_in B hB_in hE₁neB)
      rw [card_pair (Ne.symm h1)] at hle; omega
  have hw_not_A' : w ∉ A' := fun hwA' => by
    have hE₁neA' : E₁ ≠ A' := fun e => disjoint_right.mp hd2I hE₁I (e ▸ hA')
    have hF₁neA' : F₁ ≠ A' := fun e => disjoint_right.mp hd2I hF₁I (e ▸ hA')
    by_cases h1 : w = a₁
    · have hsub : ({a₁, b₁} : Finset (Fin n)) ⊆ F₁ ∩ A' :=
        insert_subset (mem_inter.mpr ⟨h1 ▸ hwF₁, ha₁A'⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb₁F₁, hb₁A'⟩))
      have hle := (card_le_card hsub).trans (hlin F₁ hF₁_in A' hA'_in hF₁neA')
      rw [card_pair ha₁_ne_b₁] at hle; omega
    · have hsub : ({a₁, w} : Finset (Fin n)) ⊆ E₁ ∩ A' :=
        insert_subset (mem_inter.mpr ⟨ha₁E₁, ha₁A'⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwE₁, hwA'⟩))
      have hle := (card_le_card hsub).trans (hlin E₁ hE₁_in A' hA'_in hE₁neA')
      rw [card_pair (Ne.symm h1)] at hle; omega
  have hw_not_B' : w ∉ B' := fun hwB' => by
    have hE₁neB' : E₁ ≠ B' := fun e => disjoint_right.mp hd2I hE₁I (e ▸ hB')
    have hF₁neB' : F₁ ≠ B' := fun e => disjoint_right.mp hd2I hF₁I (e ▸ hB')
    by_cases h1 : w = b₂
    · have hsub : ({a₂, b₂} : Finset (Fin n)) ⊆ F₁ ∩ B' :=
        insert_subset (mem_inter.mpr ⟨ha₂F₁, ha₂B'⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h1 ▸ hwF₁, hb₂B'⟩))
      have hle := (card_le_card hsub).trans (hlin F₁ hF₁_in B' hB'_in hF₁neB')
      rw [card_pair ha₂_ne_b₂] at hle; omega
    · have hsub : ({b₂, w} : Finset (Fin n)) ⊆ E₁ ∩ B' :=
        insert_subset (mem_inter.mpr ⟨hb₂E₁, hb₂B'⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwE₁, hwB'⟩))
      have hle := (card_le_card hsub).trans (hlin E₁ hE₁_in B' hB'_in hE₁neB')
      rw [card_pair (Ne.symm h1)] at hle; omega
  have hE₁_eq : E₁ = {a₁, b₂, w} := by
    have hsub : ({a₁, b₂, w} : Finset (Fin n)) ⊆ E₁ :=
      insert_subset ha₁E₁ (insert_subset hb₂E₁ (singleton_subset_iff.mpr hwE₁))
    have hc3 : ({a₁, b₂, w} : Finset (Fin n)).card = 3 := by
      have hn1 : a₁ ∉ ({b₂, w} : Finset (Fin n)) := by
        simp only [mem_insert, mem_singleton]; rintro (rfl | rfl)
        · exact ha₁_ne_b₂ rfl
        · exact hw_not_A ha₁A
      have hn2 : b₂ ≠ w := fun e => hw_not_B (e ▸ hb₂B)
      rw [card_insert_of_notMem hn1, card_pair hn2]
    exact eq_of_subset_of_card_le hsub (by rw [hc3, hunif E₁ hE₁_in]) |>.symm
  have hF₁_eq : F₁ = {a₂, b₁, w} := by
    have hsub : ({a₂, b₁, w} : Finset (Fin n)) ⊆ F₁ :=
      insert_subset ha₂F₁ (insert_subset hb₁F₁ (singleton_subset_iff.mpr hwF₁))
    have hc3 : ({a₂, b₁, w} : Finset (Fin n)).card = 3 := by
      have hn1 : a₂ ∉ ({b₁, w} : Finset (Fin n)) := by
        simp only [mem_insert, mem_singleton]; rintro (rfl | rfl)
        · exact ha₂_ne_b₁ rfl
        · exact hw_not_A ha₂A
      have hn2 : b₁ ≠ w := fun e => hw_not_B (e ▸ hb₁B)
      rw [card_insert_of_notMem hn1, card_pair hn2]
    exact eq_of_subset_of_card_le hsub (by rw [hc3, hunif F₁ hF₁_in]) |>.symm
  -- Show `I ⊆ {E₁, F₁}` (so `I.card ≤ 2`)!
  have hI_sub : I ⊆ {E₁, F₁} := by
    intro G hGI
    by_contra hnot
    have hGE₁ : G ≠ E₁ := fun e => hnot (mem_insert.mpr (Or.inl e))
    have hGF₁ : G ≠ F₁ := fun e => hnot (mem_insert.mpr (Or.inr (mem_singleton.mpr e)))
    have hG_in : G ∈ V₁ ∪ V₂ ∪ I := mem_union_right _ hGI
    have hGc : G.card = 3 := hunif G hG_in
    have hGA : G ≠ A := fun e => disjoint_right.mp hd1I hGI (e ▸ hA)
    have hGB : G ≠ B := fun e => disjoint_right.mp hd1I hGI (e ▸ hB)
    have hGA' : G ≠ A' := fun e => disjoint_right.mp hd2I hGI (e ▸ hA')
    have hGB' : G ≠ B' := fun e => disjoint_right.mp hd2I hGI (e ▸ hB')
    -- `G` hits `A, B, A', B'`!
    obtain ⟨ga, hga⟩ := (h2hit G (mem_union_right _ hGI)).1
    obtain ⟨gb, hgb⟩ := (h2hit G (mem_union_right _ hGI)).2
    obtain ⟨ga', hga'⟩ := (h1hit G (mem_union_right _ hGI)).1
    obtain ⟨gb', hgb'⟩ := (h1hit G (mem_union_right _ hGI)).2
    have hgaG := (mem_inter.mp hga).1; have hgaA := (mem_inter.mp hga).2
    have hgbG := (mem_inter.mp hgb).1; have hgbB := (mem_inter.mp hgb).2
    have hga'G := (mem_inter.mp hga').1; have hga'A' := (mem_inter.mp hga').2
    have hgb'G := (mem_inter.mp hgb').1; have hgb'B' := (mem_inter.mp hgb').2
    -- Helper: if `x ∈ G ∩ X` and `y ∈ G ∩ X` (`X ∈ {A, B, A', B'}`), then `x = y` by linearity!
    have huniq_in : ∀ (X : Finset (Fin n)), X ∈ V₁ ∪ V₂ ∪ I → G ≠ X → ∀ x ∈ G, ∀ y ∈ G, x ∈ X → y ∈ X → x = y := by
      intro X hXin hGX x hxG y hyG hxX hyX
      exact card_le_one.mp (hlin G hG_in X hXin hGX) x (mem_inter.mpr ⟨hxG, hxX⟩) y (mem_inter.mpr ⟨hyG, hyX⟩)
    -- Helper: any 4 vertices `{ga, gb, ga', gb'} ⊆ G` of a 3-set must have a collision, forcing one of `{a₁, b₁, a₂, b₂} ∈ G`!
    have hcol4 : a₁ ∈ G ∨ b₁ ∈ G ∨ a₂ ∈ G ∨ b₂ ∈ G := by
      by_contra hnone
      push Not at hnone
      obtain ⟨hna₁, hnb₁, hna₂, hnb₂⟩ := hnone
      have h1 : ga ≠ gb := fun e => disjoint_left.mp hAB hgaA (e ▸ hgbB)
      have h2 : ga' ≠ gb' := fun e => disjoint_left.mp hA'B' hga'A' (e ▸ hgb'B')
      have h3 : ga ≠ ga' := fun e => hna₁ (by
        have heq := card_le_one.mp (hlin A hA_in A' hA'_in (fun h => disjoint_left.mp hd12 hA (h ▸ hA')))
          ga (mem_inter.mpr ⟨hgaA, e ▸ hga'A'⟩) a₁ (mem_inter.mpr ⟨ha₁A, ha₁A'⟩)
        rwa [← heq])
      have h4 : ga ≠ gb' := fun e => hna₂ (by
        have heq := card_le_one.mp (hlin A hA_in B' hB'_in (fun h => disjoint_left.mp hd12 hA (h ▸ hB')))
          ga (mem_inter.mpr ⟨hgaA, e ▸ hgb'B'⟩) a₂ (mem_inter.mpr ⟨ha₂A, ha₂B'⟩)
        rwa [← heq])
      have h5 : gb ≠ ga' := fun e => hnb₁ (by
        have heq := card_le_one.mp (hlin B hB_in A' hA'_in (fun h => disjoint_left.mp hd12 hB (h ▸ hA')))
          gb (mem_inter.mpr ⟨hgbB, e ▸ hga'A'⟩) b₁ (mem_inter.mpr ⟨hb₁B, hb₁A'⟩)
        rwa [← heq])
      have h6 : gb ≠ gb' := fun e => hnb₂ (by
        have heq := card_le_one.mp (hlin B hB_in B' hB'_in (fun h => disjoint_left.mp hd12 hB (h ▸ hB')))
          gb (mem_inter.mpr ⟨hgbB, e ▸ hgb'B'⟩) b₂ (mem_inter.mpr ⟨hb₂B, hb₂B'⟩)
        rwa [← heq])
      have hsub4 : ({ga, gb, ga', gb'} : Finset (Fin n)) ⊆ G :=
        insert_subset hgaG (insert_subset hgbG (insert_subset hga'G (singleton_subset_iff.mpr hgb'G)))
      have hc4 : ({ga, gb, ga', gb'} : Finset (Fin n)).card = 4 := by
        rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; tauto),
            card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; tauto),
            card_pair h2]
      have hle := card_le_card hsub4; omega
    -- In all 4 cases (`a₁ ∈ G`, `b₁ ∈ G`, `a₂ ∈ G`, `b₂ ∈ G`), `G` is disjoint from either `F₁` or `E₁`!
    rcases hcol4 with ha₁G | hb₁G | ha₂G | hb₂G
    · -- `a₁ ∈ G`: then `G = {a₁, gb, gb'}` disjoint from `F₁ = {a₂, b₁, w}`!
      have hgb_ne_b₁ : gb ≠ b₁ := fun e => by
        have hsub : ({a₁, b₁} : Finset (Fin n)) ⊆ G ∩ A' :=
          insert_subset (mem_inter.mpr ⟨ha₁G, ha₁A'⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨e ▸ hgbG, hb₁A'⟩))
        have hle := (card_le_card hsub).trans (hlin G hG_in A' hA'_in hGA'); rw [card_pair ha₁_ne_b₁] at hle; omega
      have hgb_ne_b₂ : gb ≠ b₂ := fun e => by
        have hsub : ({a₁, b₂} : Finset (Fin n)) ⊆ G ∩ E₁ :=
          insert_subset (mem_inter.mpr ⟨ha₁G, ha₁E₁⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨e ▸ hgbG, hb₂E₁⟩))
        have hle := (card_le_card hsub).trans (hlin G hG_in E₁ hE₁_in hGE₁); rw [card_pair ha₁_ne_b₂] at hle; omega
      have hgb'_ne_a₂ : gb' ≠ a₂ := fun e => by
        have hsub : ({a₁, a₂} : Finset (Fin n)) ⊆ G ∩ A :=
          insert_subset (mem_inter.mpr ⟨ha₁G, ha₁A⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨e ▸ hgb'G, ha₂A⟩))
        have hle := (card_le_card hsub).trans (hlin G hG_in A hA_in hGA); rw [card_pair ha₁_ne_a₂] at hle; omega
      have hgb'_ne_b₂ : gb' ≠ b₂ := fun e => by
        have hsub : ({a₁, b₂} : Finset (Fin n)) ⊆ G ∩ E₁ :=
          insert_subset (mem_inter.mpr ⟨ha₁G, ha₁E₁⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨e ▸ hgb'G, hb₂E₁⟩))
        have hle := (card_le_card hsub).trans (hlin G hG_in E₁ hE₁_in hGE₁); rw [card_pair ha₁_ne_b₂] at hle; omega
      have hgb_ne_gb' : gb ≠ gb' := fun e => hgb_ne_b₂ (card_le_one.mp
        (hlin B hB_in B' hB'_in (fun h => disjoint_left.mp hd12 hB (h ▸ hB')))
        gb (mem_inter.mpr ⟨hgbB, e ▸ hgb'B'⟩) b₂ (mem_inter.mpr ⟨hb₂B, hb₂B'⟩))
      have hGeq : G = {a₁, gb, gb'} := by
        have hsub : ({a₁, gb, gb'} : Finset (Fin n)) ⊆ G :=
          insert_subset ha₁G (insert_subset hgbG (singleton_subset_iff.mpr hgb'G))
        have hn1 : a₁ ∉ ({gb, gb'} : Finset (Fin n)) := by
          simp only [mem_insert, mem_singleton]; rintro (rfl | rfl)
          · exact disjoint_left.mp hAB ha₁A hgbB
          · exact disjoint_left.mp hA'B' ha₁A' hgb'B'
        have hc3 : ({a₁, gb, gb'} : Finset (Fin n)).card = 3 := by
          rw [card_insert_of_notMem hn1, card_pair hgb_ne_gb']
        exact eq_of_subset_of_card_le hsub (by rw [hc3, hGc]) |>.symm
      obtain ⟨z, hz⟩ := hIint G hGI F₁ hF₁I
      rw [hGeq, hF₁_eq] at hz
      have hz1 := (mem_inter.mp hz).1; have hz2 := (mem_inter.mp hz).2
      simp only [mem_insert, mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h
      · exact ha₁_ne_a₂ h
      · exact ha₁_ne_b₁ h
      · exact hw_not_A (h ▸ ha₁A)
      · exact disjoint_left.mp hAB ha₂A (h ▸ hgbB)
      · exact hgb_ne_b₁ h
      · exact hw_not_B (h ▸ hgbB)
      · exact hgb'_ne_a₂ h
      · exact disjoint_left.mp hA'B' hb₁A' (h ▸ hgb'B')
      · exact hw_not_B' (h ▸ hgb'B')
    · -- `b₁ ∈ G`: then `G = {b₁, ga, gb'}` disjoint from `E₁ = {a₁, b₂, w}`!
      have hga_ne_a₁ : ga ≠ a₁ := fun e => by
        have hsub : ({a₁, b₁} : Finset (Fin n)) ⊆ G ∩ A' :=
          insert_subset (mem_inter.mpr ⟨e ▸ hgaG, ha₁A'⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb₁G, hb₁A'⟩))
        have hle := (card_le_card hsub).trans (hlin G hG_in A' hA'_in hGA'); rw [card_pair ha₁_ne_b₁] at hle; omega
      have hga_ne_a₂ : ga ≠ a₂ := fun e => by
        have hsub : ({a₂, b₁} : Finset (Fin n)) ⊆ G ∩ F₁ :=
          insert_subset (mem_inter.mpr ⟨e ▸ hgaG, ha₂F₁⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb₁G, hb₁F₁⟩))
        have hle := (card_le_card hsub).trans (hlin G hG_in F₁ hF₁_in hGF₁); rw [card_pair ha₂_ne_b₁] at hle; omega
      have hgb'_ne_a₂ : gb' ≠ a₂ := fun e => by
        have hsub : ({a₂, b₁} : Finset (Fin n)) ⊆ G ∩ F₁ :=
          insert_subset (mem_inter.mpr ⟨e ▸ hgb'G, ha₂F₁⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb₁G, hb₁F₁⟩))
        have hle := (card_le_card hsub).trans (hlin G hG_in F₁ hF₁_in hGF₁); rw [card_pair ha₂_ne_b₁] at hle; omega
      have hgb'_ne_b₂ : gb' ≠ b₂ := fun e => by
        have hsub : ({b₁, b₂} : Finset (Fin n)) ⊆ G ∩ B :=
          insert_subset (mem_inter.mpr ⟨hb₁G, hb₁B⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨e ▸ hgb'G, hb₂B⟩))
        have hle := (card_le_card hsub).trans (hlin G hG_in B hB_in hGB); rw [card_pair hb₁_ne_b₂] at hle; omega
      have hga_ne_gb' : ga ≠ gb' := fun e => hga_ne_a₂ (card_le_one.mp
        (hlin A hA_in B' hB'_in (fun h => disjoint_left.mp hd12 hA (h ▸ hB')))
        ga (mem_inter.mpr ⟨hgaA, e ▸ hgb'B'⟩) a₂ (mem_inter.mpr ⟨ha₂A, ha₂B'⟩))
      have hGeq : G = {b₁, ga, gb'} := by
        have hsub : ({b₁, ga, gb'} : Finset (Fin n)) ⊆ G :=
          insert_subset hb₁G (insert_subset hgaG (singleton_subset_iff.mpr hgb'G))
        have hn1 : b₁ ∉ ({ga, gb'} : Finset (Fin n)) := by
          simp only [mem_insert, mem_singleton]; rintro (rfl | rfl)
          · exact disjoint_left.mp hAB hgaA hb₁B
          · exact disjoint_left.mp hA'B' hb₁A' hgb'B'
        have hc3 : ({b₁, ga, gb'} : Finset (Fin n)).card = 3 := by
          rw [card_insert_of_notMem hn1, card_pair hga_ne_gb']
        exact eq_of_subset_of_card_le hsub (by rw [hc3, hGc]) |>.symm
      obtain ⟨z, hz⟩ := hIint G hGI E₁ hE₁I
      rw [hGeq, hE₁_eq] at hz
      have hz1 := (mem_inter.mp hz).1; have hz2 := (mem_inter.mp hz).2
      simp only [mem_insert, mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h
      · exact ha₁_ne_b₁ h.symm
      · exact hb₁_ne_b₂ h
      · exact hw_not_B (h ▸ hb₁B)
      · exact hga_ne_a₁ h
      · exact disjoint_left.mp hAB hgaA (h ▸ hb₂B)
      · exact hw_not_A (h ▸ hgaA)
      · exact disjoint_left.mp hA'B' ha₁A' (h ▸ hgb'B')
      · exact hgb'_ne_b₂ h
      · exact hw_not_B' (h ▸ hgb'B')
    · -- `a₂ ∈ G`: then `G = {a₂, gb, ga'}` disjoint from `E₁ = {a₁, b₂, w}`!
      have hgb_ne_b₁ : gb ≠ b₁ := fun e => by
        have hsub : ({a₂, b₁} : Finset (Fin n)) ⊆ G ∩ F₁ :=
          insert_subset (mem_inter.mpr ⟨ha₂G, ha₂F₁⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨e ▸ hgbG, hb₁F₁⟩))
        have hle := (card_le_card hsub).trans (hlin G hG_in F₁ hF₁_in hGF₁); rw [card_pair ha₂_ne_b₁] at hle; omega
      have hgb_ne_b₂ : gb ≠ b₂ := fun e => by
        have hsub : ({a₂, b₂} : Finset (Fin n)) ⊆ G ∩ B' :=
          insert_subset (mem_inter.mpr ⟨ha₂G, ha₂B'⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨e ▸ hgbG, hb₂B'⟩))
        have hle := (card_le_card hsub).trans (hlin G hG_in B' hB'_in hGB'); rw [card_pair ha₂_ne_b₂] at hle; omega
      have hga'_ne_a₁ : ga' ≠ a₁ := fun e => by
        have hsub : ({a₁, a₂} : Finset (Fin n)) ⊆ G ∩ A :=
          insert_subset (mem_inter.mpr ⟨e ▸ hga'G, ha₁A⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha₂G, ha₂A⟩))
        have hle := (card_le_card hsub).trans (hlin G hG_in A hA_in hGA); rw [card_pair ha₁_ne_a₂] at hle; omega
      have hga'_ne_b₁ : ga' ≠ b₁ := fun e => by
        have hsub : ({a₂, b₁} : Finset (Fin n)) ⊆ G ∩ F₁ :=
          insert_subset (mem_inter.mpr ⟨ha₂G, ha₂F₁⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨e ▸ hga'G, hb₁F₁⟩))
        have hle := (card_le_card hsub).trans (hlin G hG_in F₁ hF₁_in hGF₁); rw [card_pair ha₂_ne_b₁] at hle; omega
      have hgb_ne_ga' : gb ≠ ga' := fun e => hgb_ne_b₁ (card_le_one.mp
        (hlin B hB_in A' hA'_in (fun h => disjoint_left.mp hd12 hB (h ▸ hA')))
        gb (mem_inter.mpr ⟨hgbB, e ▸ hga'A'⟩) b₁ (mem_inter.mpr ⟨hb₁B, hb₁A'⟩))
      have hGeq : G = {a₂, gb, ga'} := by
        have hsub : ({a₂, gb, ga'} : Finset (Fin n)) ⊆ G :=
          insert_subset ha₂G (insert_subset hgbG (singleton_subset_iff.mpr hga'G))
        have hn1 : a₂ ∉ ({gb, ga'} : Finset (Fin n)) := by
          simp only [mem_insert, mem_singleton]; rintro (rfl | rfl)
          · exact disjoint_left.mp hAB ha₂A hgbB
          · exact disjoint_left.mp hA'B' hga'A' ha₂B'
        have hc3 : ({a₂, gb, ga'} : Finset (Fin n)).card = 3 := by
          rw [card_insert_of_notMem hn1, card_pair hgb_ne_ga']
        exact eq_of_subset_of_card_le hsub (by rw [hc3, hGc]) |>.symm
      obtain ⟨z, hz⟩ := hIint G hGI E₁ hE₁I
      rw [hGeq, hE₁_eq] at hz
      have hz1 := (mem_inter.mp hz).1; have hz2 := (mem_inter.mp hz).2
      simp only [mem_insert, mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h
      · exact ha₁_ne_a₂ h.symm
      · exact ha₂_ne_b₂ h
      · exact hw_not_A (h ▸ ha₂A)
      · exact disjoint_left.mp hAB ha₁A (h ▸ hgbB)
      · exact hgb_ne_b₂ h
      · exact hw_not_B (h ▸ hgbB)
      · exact hga'_ne_a₁ h
      · exact disjoint_left.mp hA'B' hga'A' (h ▸ hb₂B')
      · exact hw_not_A' (h ▸ hga'A')
    · -- `b₂ ∈ G`: then `G = {b₂, ga, ga'}` disjoint from `F₁ = {a₂, b₁, w}`!
      have hga_ne_a₁ : ga ≠ a₁ := fun e => by
        have hsub : ({a₁, b₂} : Finset (Fin n)) ⊆ G ∩ E₁ :=
          insert_subset (mem_inter.mpr ⟨e ▸ hgaG, ha₁E₁⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb₂G, hb₂E₁⟩))
        have hle := (card_le_card hsub).trans (hlin G hG_in E₁ hE₁_in hGE₁); rw [card_pair ha₁_ne_b₂] at hle; omega
      have hga_ne_a₂ : ga ≠ a₂ := fun e => by
        have hsub : ({a₂, b₂} : Finset (Fin n)) ⊆ G ∩ B' :=
          insert_subset (mem_inter.mpr ⟨e ▸ hgaG, ha₂B'⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb₂G, hb₂B'⟩))
        have hle := (card_le_card hsub).trans (hlin G hG_in B' hB'_in hGB'); rw [card_pair ha₂_ne_b₂] at hle; omega
      have hga'_ne_a₁ : ga' ≠ a₁ := fun e => by
        have hsub : ({a₁, b₂} : Finset (Fin n)) ⊆ G ∩ E₁ :=
          insert_subset (mem_inter.mpr ⟨e ▸ hga'G, ha₁E₁⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb₂G, hb₂E₁⟩))
        have hle := (card_le_card hsub).trans (hlin G hG_in E₁ hE₁_in hGE₁); rw [card_pair ha₁_ne_b₂] at hle; omega
      have hga'_ne_b₁ : ga' ≠ b₁ := fun e => by
        have hsub : ({b₁, b₂} : Finset (Fin n)) ⊆ G ∩ B :=
          insert_subset (mem_inter.mpr ⟨e ▸ hga'G, hb₁B⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb₂G, hb₂B⟩))
        have hle := (card_le_card hsub).trans (hlin G hG_in B hB_in hGB); rw [card_pair hb₁_ne_b₂] at hle; omega
      have hga_ne_ga' : ga ≠ ga' := fun e => hga_ne_a₁ (card_le_one.mp
        (hlin A hA_in A' hA'_in (fun h => disjoint_left.mp hd12 hA (h ▸ hA')))
        ga (mem_inter.mpr ⟨hgaA, e ▸ hga'A'⟩) a₁ (mem_inter.mpr ⟨ha₁A, ha₁A'⟩))
      have hGeq : G = {b₂, ga, ga'} := by
        have hsub : ({b₂, ga, ga'} : Finset (Fin n)) ⊆ G :=
          insert_subset hb₂G (insert_subset hgaG (singleton_subset_iff.mpr hga'G))
        have hn1 : b₂ ∉ ({ga, ga'} : Finset (Fin n)) := by
          simp only [mem_insert, mem_singleton]; rintro (rfl | rfl)
          · exact disjoint_left.mp hAB hgaA hb₂B
          · exact disjoint_left.mp hA'B' hga'A' hb₂B'
        have hc3 : ({b₂, ga, ga'} : Finset (Fin n)).card = 3 := by
          rw [card_insert_of_notMem hn1, card_pair hga_ne_ga']
        exact eq_of_subset_of_card_le hsub (by rw [hc3, hGc]) |>.symm
      obtain ⟨z, hz⟩ := hIint G hGI F₁ hF₁I
      rw [hGeq, hF₁_eq] at hz
      have hz1 := (mem_inter.mp hz).1; have hz2 := (mem_inter.mp hz).2
      simp only [mem_insert, mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h
      · exact ha₂_ne_b₂ h.symm
      · exact hb₁_ne_b₂ h.symm
      · exact hw_not_B (h ▸ hb₂B)
      · exact hga_ne_a₂ h
      · exact disjoint_left.mp hAB hgaA (h ▸ hb₁B)
      · exact hw_not_A (h ▸ hgaA)
      · exact disjoint_left.mp hA'B' hga'A' (h ▸ ha₂B')
      · exact hga'_ne_b₁ h
      · exact hw_not_A' (h ▸ hga'A')
  exact (card_le_card hI_sub).trans (card_le_two)

/-- **Upgraded Pair-Coloring Theorem (`pair_color_r3_k9_D13`):**
For `r = 3`, `n ∈ {17, 18}` (more generally any `n ≤ 18`), EVERY 3-uniform linear hypergraph `K'`
with `K'.card ≤ 18` and `∀ A ∈ K', hitCount K' A ≤ 13` is properly **`9`-edge-colorable**! -/
theorem pair_color_r3_k9_D13 {n : ℕ} (hn : n ≤ 18)
    {K' : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K', B.card = 3)
    (hlin : ∀ B₁ ∈ K', ∀ B₂ ∈ K', B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1)
    (hhit : ∀ A ∈ K', ((K'.erase A).filter (fun B => (A ∩ B).Nonempty)).card ≤ 13)
    (hcard : K'.card ≤ 18) :
    ∃ col : {A // A ∈ K'} → Fin 9, ∀ A B : {A // A ∈ K'}, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B := by
  by_cases hle : K'.card ≤ 9
  · exact MaximalPeelUPlus.isColorable_of_card_le hle
  have hgt_k : 9 < K'.card := by omega
  rcases E19TutteBerge.matching_or_component_partition 9 K' hgt_k hcard with
    ⟨L, R, hL, hR, hLinj, hRinj, hLR, hdisj⟩ |
    ⟨S, m, V, hSK', hV_ne, hV_sub, hV_cov, hV_disj, hV_cross, hTB, hV_sum, hV_conn⟩
  · exact MaximalPeelUPlus.isColorable_of_pair_matching hgt_k hcard L R hL hR hLinj hRinj hLR hdisj
  · exfalso
    have hsum_card : ∑ c : Fin m, (V c).card = K'.card - S.card := by
      rw [← card_biUnion (fun a _ b _ hne => hV_disj a b hne), hV_cov, card_sdiff_of_subset hSK']
    have hTB_even : 20 ≤ (∑ c : Fin m, (V c).card) + (univ.filter (fun c : Fin m => Odd (V c).card)).card := by
      have h2sum : 2 * ∑ c : Fin m, ((V c).card + 1) / 2 =
          ∑ c : Fin m, (V c).card + (univ.filter (fun c : Fin m => Odd (V c).card)).card := by
        rw [mul_sum, card_filter, ← sum_add_distrib]
        refine sum_congr rfl fun c _ => ?_
        by_cases ho : Odd (V c).card
        · obtain ⟨t, ht⟩ := ho; rw [if_pos ⟨t, ht⟩, ht]; omega
        · rw [if_neg ho]; obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp ho; rw [ht]; omega
      omega
    -- Case I: Every component has size 1 => `K' \ S` is pairwise intersecting, size ≤ `max ((n-1)/2) 7 ≤ 8 < 9`!
    by_cases hall1 : ∀ c : Fin m, (V c).card = 1
    · have hsum_m : (K' \ S).card = m := by
        rw [← hV_cov, card_biUnion (fun a _ b _ hne => hV_disj a b hne)]
        calc ∑ c : Fin m, (V c).card = ∑ _c : Fin m, 1 := sum_congr rfl fun c _ => hall1 c
          _ = m := by simp
      have hK'S_int : ∀ A ∈ K' \ S, ∀ B ∈ K' \ S, (A ∩ B).Nonempty := by
        intro A hA B hB
        rw [← hV_cov] at hA hB
        obtain ⟨c₁, _, hAc1⟩ := mem_biUnion.mp hA
        obtain ⟨c₂, _, hBc2⟩ := mem_biUnion.mp hB
        by_cases hceq : c₁ = c₂
        · subst hceq
          have hEq : A = B := card_le_one.mp (le_of_eq (hall1 c₁)) A hAc1 B hBc2
          subst hEq; exact card_pos.mp (by rw [inter_self, hunif A (sdiff_subset (hV_sub c₁ hAc1))]; omega)
        · exact not_disjoint_iff_nonempty_inter.mp (hV_cross c₁ c₂ hceq A hAc1 B hBc2)
      have hm_le8 : m ≤ 8 := by
        rw [← hsum_m]
        have h1 := MaximalPeelUPlus.pairwise_intersecting_card_le (n := n) (r := 3) (by omega)
          (fun A hA => hunif A (sdiff_subset hA)) (fun _ _ => subset_univ _)
          (fun A hA B hB hne => hlin A (sdiff_subset hA) B (sdiff_subset hB) hne) hK'S_int
        rw [card_univ, Fintype.card_fin] at h1
        have hdiv : (n - 1) / 2 ≤ 8 := by omega
        omega
      have hodd_le_m : (univ.filter (fun c : Fin m => Odd (V c).card)).card ≤ m :=
        (card_le_card (subset_univ _)).trans (by simp)
      have hsum_eq_m : ∑ c : Fin m, (V c).card = m := by simp [hall1]
      omega
    -- Case II: Some component `c₁` has `(V c₁).card ≥ 2`, hence contains a disjoint pair `A ⊥ B`!
    · push Not at hall1
      obtain ⟨c₁, hc₁_ne1⟩ := hall1
      have hc₁_ge2 : 2 ≤ (V c₁).card := by have := card_pos.mpr (hV_ne c₁); omega
      obtain ⟨A, hA, B, hB, hAB_disj⟩ := hV_conn c₁ hc₁_ge2
      have hAK' : A ∈ K' := (mem_sdiff.mp (hV_sub c₁ hA)).1
      have hBK' : B ∈ K' := (mem_sdiff.mp (hV_sub c₁ hB)).1
      let OtherC : Finset (Fin m) := univ.erase c₁
      let Hother : Finset (Finset (Fin n)) := OtherC.biUnion V
      have hHother_card : Hother.card = ∑ c ∈ OtherC, (V c).card :=
        card_biUnion (fun a _ b _ hne => hV_disj a b hne)
      have hHother_sub : Hother ⊆ K' := fun E hE => by
        obtain ⟨c, _, hEc⟩ := mem_biUnion.mp hE; exact (mem_sdiff.mp (hV_sub c hEc)).1
      have hHother_disj_Vc1 : Disjoint (V c₁) Hother := by
        refine disjoint_right.mpr fun E hE hEc1 => ?_
        obtain ⟨c, hcO, hEc⟩ := mem_biUnion.mp hE
        exact disjoint_left.mp (hV_disj c₁ c (mem_erase.mp hcO).1.symm) hEc1 hEc
      have hHother_hits : ∀ E ∈ Hother, (E ∩ A).Nonempty ∧ (E ∩ B).Nonempty := by
        intro E hE
        obtain ⟨c, hcO, hEc⟩ := mem_biUnion.mp hE
        have hcne : c ≠ c₁ := (mem_erase.mp hcO).1
        exact ⟨not_disjoint_iff_nonempty_inter.mp (hV_cross c c₁ hcne E hEc A hA),
               not_disjoint_iff_nonempty_inter.mp (hV_cross c c₁ hcne E hEc B hB)⟩
      have hR_le9 : Hother.card ≤ 9 :=
        MaximalPeelUPlus.cross_disjoint_card_le (hunif A hAK') (hunif B hBK') hAB_disj
          (fun E₁ h1 E₂ h2 hne => hlin E₁ (hHother_sub h1) E₂ (hHother_sub h2) hne)
          (fun E hE => (hHother_hits E hE).1) (fun E hE => (hHother_hits E hE).2)
      -- Helper: for ANY `d ∈ OtherC` and `E ∈ V d`, `hitCount K' E ≥ (V c₁).card + Hother.card - (V d).card`!
      have hhit_ge : ∀ d ∈ OtherC, ∀ E ∈ V d, (V c₁).card + Hother.card - (V d).card ≤ 13 := by
        intro d hdO E hEd
        have hEK' : E ∈ K' := (mem_sdiff.mp (hV_sub d hEd)).1
        have hVd_sub : V d ⊆ K' \ S := hV_sub d
        have hsub : (K' \ S) \ V d ⊆ (K'.erase E).filter (fun F => (E ∩ F).Nonempty) := by
          intro F hF
          have hFK'S := (mem_sdiff.mp hF).1
          have hFnotVd := (mem_sdiff.mp hF).2
          have hFE : F ≠ E := fun e => hFnotVd (e ▸ hEd)
          rw [← hV_cov] at hFK'S
          obtain ⟨c, _, hFc⟩ := mem_biUnion.mp hFK'S
          have hcd : d ≠ c := fun e => hFnotVd (e ▸ hFc)
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨hFE, (mem_sdiff.mp (hV_sub c hFc)).1⟩,
            not_disjoint_iff_nonempty_inter.mp (hV_cross d c hcd E hEd F hFc)⟩
        have hcard_sd : ((K' \ S) \ V d).card = (V c₁).card + Hother.card - (V d).card := by
          rw [card_sdiff_of_subset hVd_sub, card_sdiff_of_subset hSK', ← hsum_card]
          have hsum_all : ∑ c : Fin m, (V c).card = (V c₁).card + Hother.card := by
            rw [hHother_card]; exact (add_sum_erase univ (fun x => (V x).card) (mem_univ c₁)).symm
          rw [hsum_all]
        exact hcard_sd ▸ (card_le_card hsub).trans (hhit E hEK')
      -- Helper: for ANY `d ∈ OtherC` with `2 ≤ (V d).card`, `(V c₁).card + Hother.card - (V d).card ≤ 9`!
      have hcross_other : ∀ d ∈ OtherC, 2 ≤ (V d).card → (V c₁).card + Hother.card - (V d).card ≤ 9 := by
        intro d hdO hd2
        obtain ⟨A', hA', B', hB', hA'B'_disj⟩ := hV_conn d hd2
        have hA'K' := (mem_sdiff.mp (hV_sub d hA')).1
        have hB'K' := (mem_sdiff.mp (hV_sub d hB')).1
        let J := (K' \ S) \ V d
        have hJ_card : J.card = (V c₁).card + Hother.card - (V d).card := by
          rw [card_sdiff_of_subset (hV_sub d), card_sdiff_of_subset hSK', ← hsum_card]
          have hsum_all : ∑ c : Fin m, (V c).card = (V c₁).card + Hother.card := by
            rw [hHother_card]; exact (add_sum_erase univ (fun x => (V x).card) (mem_univ c₁)).symm
          rw [hsum_all]
        rw [← hJ_card]
        refine MaximalPeelUPlus.cross_disjoint_card_le (hunif A' hA'K') (hunif B' hB'K') hA'B'_disj
          (fun E₁ h1 E₂ h2 hne => hlin E₁ (sdiff_subset (sdiff_subset h1)) E₂ (sdiff_subset (sdiff_subset h2)) hne)
          ?_ ?_
        · intro E hE
          have hEK'S := (mem_sdiff.mp hE).1; have hEnotVd := (mem_sdiff.mp hE).2
          rw [← hV_cov] at hEK'S; obtain ⟨c, _, hEc⟩ := mem_biUnion.mp hEK'S
          have hcd : c ≠ d := fun e => hEnotVd (e ▸ hEc)
          exact not_disjoint_iff_nonempty_inter.mp (hV_cross c d hcd E hEc A' hA')
        · intro E hE
          have hEK'S := (mem_sdiff.mp hE).1; have hEnotVd := (mem_sdiff.mp hE).2
          rw [← hV_cov] at hEK'S; obtain ⟨c, _, hEc⟩ := mem_biUnion.mp hEK'S
          have hcd : c ≠ d := fun e => hEnotVd (e ▸ hEc)
          exact not_disjoint_iff_nonempty_inter.mp (hV_cross c d hcd E hEc B' hB')
      let IsoC : Finset (Fin m) := OtherC.filter (fun c => (V c).card = 1)
      let BigOddC : Finset (Fin m) := OtherC.filter (fun c => Odd (V c).card ∧ 3 ≤ (V c).card)
      have hodd_split : (univ.filter (fun c : Fin m => Odd (V c).card)).card ≤ 1 + IsoC.card + BigOddC.card := by
        have hsub_o : univ.filter (fun c : Fin m => Odd (V c).card) ⊆ insert c₁ (IsoC ∪ BigOddC) := by
          intro c hc
          have hodd := (mem_filter.mp hc).2
          by_cases hcc1 : c = c₁
          · exact mem_insert.mpr (Or.inl hcc1)
          · apply mem_insert_of_mem
            have hcO : c ∈ OtherC := mem_erase.mpr ⟨hcc1, mem_univ c⟩
            obtain ⟨t, ht⟩ := hodd
            by_cases ht0 : t = 0
            · exact mem_union_left _ (mem_filter.mpr ⟨hcO, by omega⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨hcO, ⟨t, ht⟩, by omega⟩)
        calc (univ.filter (fun c : Fin m => Odd (V c).card)).card
            ≤ (insert c₁ (IsoC ∪ BigOddC)).card := card_le_card hsub_o
          _ ≤ 1 + (IsoC ∪ BigOddC).card := by have := card_insert_le c₁ (IsoC ∪ BigOddC); omega
          _ ≤ 1 + (IsoC.card + BigOddC.card) := Nat.add_le_add_left (card_union_le _ _) 1
          _ = 1 + IsoC.card + BigOddC.card := by omega
      have hsum_all : ∑ c : Fin m, (V c).card = (V c₁).card + Hother.card := by
        rw [hHother_card]; exact (add_sum_erase univ (fun x => (V x).card) (mem_univ c₁)).symm
      have hstar : 19 ≤ (V c₁).card + Hother.card + IsoC.card + BigOddC.card := by omega
      have hIso_Big_disj : Disjoint IsoC BigOddC := disjoint_left.mpr fun c h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.2; omega
      have hIso_Big_pack : IsoC.card + 3 * BigOddC.card ≤ Hother.card := by
        have h1 : IsoC.card + 3 * BigOddC.card ≤ ∑ c ∈ IsoC ∪ BigOddC, (V c).card := by
          rw [sum_union hIso_Big_disj]
          have ha : IsoC.card = ∑ c ∈ IsoC, (V c).card := by
            calc IsoC.card = ∑ _c ∈ IsoC, 1 := by simp
              _ = ∑ c ∈ IsoC, (V c).card := sum_congr rfl fun c hc => ((mem_filter.mp hc).2).symm
          have hb : 3 * BigOddC.card ≤ ∑ c ∈ BigOddC, (V c).card := by
            calc 3 * BigOddC.card = ∑ _c ∈ BigOddC, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ c ∈ BigOddC, (V c).card := sum_le_sum fun c hc => (mem_filter.mp hc).2.2
          omega
        exact h1.trans (by rw [hHother_card]; exact sum_le_sum_of_subset (union_subset (filter_subset _ _) (filter_subset _ _)))
      -- Subcase IIa vs Subcase IIb!
      by_cases hIso_ne : IsoC.Nonempty
      · -- Subcase IIa: `IsoC` nonempty => `Iiso` is transversal intersecting, so `IsoC.card ≤ 4` and `(V c₁).card + Hother.card ≤ 14`!
        let Iiso := IsoC.biUnion V
        have hIiso_card : Iiso.card = IsoC.card := by
          rw [card_biUnion (fun a _ b _ hne => hV_disj a b hne)]
          calc ∑ c ∈ IsoC, (V c).card = ∑ _c ∈ IsoC, 1 := sum_congr rfl fun c hc => (mem_filter.mp hc).2
            _ = IsoC.card := by simp
        have hIiso_sub_other : Iiso ⊆ Hother := biUnion_subset_biUnion_of_subset_left V (filter_subset _ _)
        have hIiso_int : ∀ E₁ ∈ Iiso, ∀ E₂ ∈ Iiso, (E₁ ∩ E₂).Nonempty := by
          intro E₁ h1 E₂ h2
          obtain ⟨d₁, hd₁, hE1⟩ := mem_biUnion.mp h1
          obtain ⟨d₂, hd₂, hE2⟩ := mem_biUnion.mp h2
          by_cases hdeq : d₁ = d₂
          · subst hdeq
            have hEq : E₁ = E₂ := card_le_one.mp (le_of_eq (mem_filter.mp hd₁).2) E₁ hE1 E₂ hE2
            subst hEq; exact card_pos.mp (by rw [inter_self, hunif E₁ (hHother_sub (hIiso_sub_other h1))]; omega)
          · exact not_disjoint_iff_nonempty_inter.mp (hV_cross d₁ d₂ hdeq E₁ hE1 E₂ hE2)
        have hIso_le4 : IsoC.card ≤ 4 := by
          rw [← hIiso_card]
          exact MaximalPeelUPlus.transversal_intersecting_card_le_sq (by omega : 3 ≤ 3) (hunif A hAK') (hunif B hBK') hAB_disj
            (fun E hE => hunif E (hHother_sub (hIiso_sub_other hE)))
            (fun E₁ h1 E₂ h2 hne => hlin E₁ (hHother_sub (hIiso_sub_other h1)) E₂ (hHother_sub (hIiso_sub_other h2)) hne)
            hIiso_int
            (fun E hE => le_antisymm (hlin E (hHother_sub (hIiso_sub_other hE)) A hAK'
              (fun e => disjoint_left.mp hHother_disj_Vc1 hA (e ▸ hIiso_sub_other hE)))
              (card_pos.mpr (hHother_hits E (hIiso_sub_other hE)).1))
            (fun E hE => le_antisymm (hlin E (hHother_sub (hIiso_sub_other hE)) B hBK'
              (fun e => disjoint_left.mp hHother_disj_Vc1 hB (e ▸ hIiso_sub_other hE)))
              (card_pos.mpr (hHother_hits E (hIiso_sub_other hE)).2))
        obtain ⟨c₀, hc₀⟩ := hIso_ne
        obtain ⟨E₀, hE₀⟩ := hV_ne c₀
        have hH_le14 : (V c₁).card + Hother.card ≤ 14 := by
          have := hhit_ge c₀ (mem_filter.mp hc₀).1 E₀ hE₀
          rw [(mem_filter.mp hc₀).2] at this; omega
        -- Check `BigOddC.card`: `0` -> `14+4=18<19`; `≥ 2` -> `dmin` has size 3, `|V c₁|+|Hother| ≤ 12`, `12+5=17<19`; `= 1` -> `IsoC=4, |V d₁|=5, |V c₁|=5` -> killed by `iiso_card_le_2_of_full_cross_r3`!
        by_cases hBig0 : BigOddC.card = 0
        · omega
        · obtain ⟨dmin, hdmin_mem, hdmin_le⟩ := exists_min_image BigOddC (fun c => (V c).card) (card_pos.mp (by omega))
          have hdmin_other : dmin ∈ OtherC := (mem_filter.mp hdmin_mem).1
          have hdmin_ge3 : 3 ≤ (V dmin).card := (mem_filter.mp hdmin_mem).2.2
          have hdmin_odd : Odd (V dmin).card := (mem_filter.mp hdmin_mem).2.1
          have hcross_d : (V c₁).card + Hother.card - (V dmin).card ≤ 9 := hcross_other dmin hdmin_other (by omega)
          have hpack_d : IsoC.card + BigOddC.card * (V dmin).card ≤ Hother.card := by
            have h1 : IsoC.card + BigOddC.card * (V dmin).card ≤ ∑ c ∈ IsoC ∪ BigOddC, (V c).card := by
              rw [sum_union hIso_Big_disj]
              have ha : IsoC.card = ∑ c ∈ IsoC, (V c).card := by
                calc IsoC.card = ∑ _c ∈ IsoC, 1 := by simp
                  _ = ∑ c ∈ IsoC, (V c).card := sum_congr rfl fun c hc => ((mem_filter.mp hc).2).symm
              have hb : BigOddC.card * (V dmin).card ≤ ∑ c ∈ BigOddC, (V c).card := by
                calc BigOddC.card * (V dmin).card = ∑ _c ∈ BigOddC, (V dmin).card := by rw [sum_const, smul_eq_mul]
                  _ ≤ ∑ c ∈ BigOddC, (V c).card := sum_le_sum hdmin_le
              omega
            exact h1.trans (by rw [hHother_card]; exact sum_le_sum_of_subset (union_subset (filter_subset _ _) (filter_subset _ _)))
          by_cases hBig2 : 2 ≤ BigOddC.card
          · have hIso_pos : 1 ≤ IsoC.card := card_pos.mpr ⟨c₀, hc₀⟩
            have hdmin_eq3 : (V dmin).card = 3 := by
              by_contra hne
              have h5 : 5 ≤ (V dmin).card := by rcases hdmin_odd with ⟨t, ht⟩; omega
              nlinarith only [hpack_d, hR_le9, hBig2, h5]
            have hBig_eq2 : BigOddC.card = 2 := by nlinarith only [hpack_d, hR_le9, hBig2, hdmin_eq3, hIso_pos]
            omega
          · have hBig1 : BigOddC.card = 1 := by omega
            have hIso_eq4 : IsoC.card = 4 := by omega
            have hH_eq14 : (V c₁).card + Hother.card = 14 := by omega
            have hdmin_ge5 : 5 ≤ (V dmin).card := by omega
            have hdmin_eq5 : (V dmin).card = 5 := by
              have : IsoC.card + 1 * (V dmin).card ≤ Hother.card := hBig1 ▸ hpack_d
              omega
            have hR_eq9 : Hother.card = 9 := by
              have : IsoC.card + 1 * (V dmin).card ≤ Hother.card := hBig1 ▸ hpack_d
              omega
            have hVc1_eq5 : (V c₁).card = 5 := by omega
            -- Apply `iiso_card_le_2_of_full_cross_r3` to `V c₁`, `V dmin`, `Iiso`!
            obtain ⟨A', hA', B', hB', hA'B'_disj⟩ := hV_conn dmin (by omega)
            have hd_c1_dmin : Disjoint (V c₁) (V dmin) := hV_disj c₁ dmin (mem_erase.mp hdmin_other).1.symm
            have hd_c1_I : Disjoint (V c₁) Iiso := disjoint_of_subset_right hIiso_sub_other hHother_disj_Vc1
            have hd_dmin_I : Disjoint (V dmin) Iiso := by
              refine disjoint_right.mpr fun E hEI hEd => ?_
              obtain ⟨c, hcI, hEc⟩ := mem_biUnion.mp hEI
              have hne : dmin ≠ c := fun e => by have := (mem_filter.mp hcI).2; rw [← e] at this; omega
              exact disjoint_left.mp (hV_disj dmin c hne) hEd hEc
            have hU_sub : V c₁ ∪ V dmin ∪ Iiso ⊆ K' := by
              intro E hE
              rcases mem_union.mp hE with h12 | hI
              · rcases mem_union.mp h12 with h1 | h2
                · exact (mem_sdiff.mp (hV_sub c₁ h1)).1
                · exact (mem_sdiff.mp (hV_sub dmin h2)).1
              · exact hHother_sub (hIiso_sub_other hI)
            have hIiso_le2 := iiso_card_le_2_of_full_cross_r3 hA hB hA' hB' hAB_disj hA'B'_disj
              hd_c1_dmin hd_c1_I hd_dmin_I
              (fun E hE => hunif E (hU_sub hE))
              (fun E₁ h1 E₂ h2 hne => hlin E₁ (hU_sub h1) E₂ (hU_sub h2) hne)
              hIiso_int
              (fun E hE => by
                rcases mem_union.mp hE with h1 | hI
                · have hne : c₁ ≠ dmin := (mem_erase.mp hdmin_other).1.symm
                  exact ⟨not_disjoint_iff_nonempty_inter.mp (hV_cross c₁ dmin hne E h1 A' hA'),
                         not_disjoint_iff_nonempty_inter.mp (hV_cross c₁ dmin hne E h1 B' hB')⟩
                · obtain ⟨c, hcI, hEc⟩ := mem_biUnion.mp hI
                  have hne : c ≠ dmin := fun e => by have := (mem_filter.mp hcI).2; rw [e] at this; omega
                  exact ⟨not_disjoint_iff_nonempty_inter.mp (hV_cross c dmin hne E hEc A' hA'),
                         not_disjoint_iff_nonempty_inter.mp (hV_cross c dmin hne E hEc B' hB')⟩)
              (fun E hE => by
                rcases mem_union.mp hE with h2 | hI
                · have hne : dmin ≠ c₁ := (mem_erase.mp hdmin_other).1
                  exact ⟨not_disjoint_iff_nonempty_inter.mp (hV_cross dmin c₁ hne E h2 A hA),
                         not_disjoint_iff_nonempty_inter.mp (hV_cross dmin c₁ hne E h2 B hB)⟩
                · exact hHother_hits E (hIiso_sub_other hI))
              (by rw [card_union_of_disjoint hd_c1_I, hVc1_eq5, hIiso_card, hIso_eq4])
              (by rw [card_union_of_disjoint hd_dmin_I, hdmin_eq5, hIiso_card, hIso_eq4])
            omega
      · -- Subcase IIb: `IsoC = ∅`!
        have hIso0 : IsoC.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hIso_ne)
        rw [hIso0, add_zero] at hstar
        have hBig_pos : 1 ≤ BigOddC.card := by omega
        by_cases hBig1 : BigOddC.card = 1
        · -- Subcase IIb1: `18 ≤ (V c₁).card + Hother.card`, killed by `cross_disjoint_sum_le_2rr_sub_2` (`≤ 16`)!
          obtain ⟨d₁, hd₁_eq⟩ := card_eq_one.mp hBig1
          have hd₁_mem : d₁ ∈ BigOddC := hd₁_eq ▸ mem_singleton_self d₁
          have hd₁_other : d₁ ∈ OtherC := (mem_filter.mp hd₁_mem).1
          have hd₁_ne : d₁ ≠ c₁ := (mem_erase.mp hd₁_other).1
          have hd₁_ge3 : 3 ≤ (V d₁).card := (mem_filter.mp hd₁_mem).2.2
          obtain ⟨A', hA', B', hB', hA'B'_disj⟩ := hV_conn d₁ (by omega)
          have hA'_H : A' ∈ Hother := mem_biUnion.mpr ⟨d₁, hd₁_other, hA'⟩
          have hB'_H : B' ∈ Hother := mem_biUnion.mpr ⟨d₁, hd₁_other, hB'⟩
          have hsum16 := cross_disjoint_sum_le_2rr_sub_2 (r := 3) (by omega)
            hA hB hA'_H hB'_H (hunif A hAK') (hunif B hBK')
            (hunif A' (hHother_sub hA'_H)) (hunif B' (hHother_sub hB'_H))
            hAB_disj hA'B'_disj hHother_disj_Vc1
            (fun E₁ h1 E₂ h2 hne => by
              have hsub : V c₁ ∪ Hother ⊆ K' := union_subset (fun E hE => (mem_sdiff.mp (hV_sub c₁ hE)).1) hHother_sub
              exact hlin E₁ (hsub h1) E₂ (hsub h2) hne)
            (fun E hE => ⟨not_disjoint_iff_nonempty_inter.mp (hV_cross c₁ d₁ hd₁_ne.symm E hE A' hA'),
                          not_disjoint_iff_nonempty_inter.mp (hV_cross c₁ d₁ hd₁_ne.symm E hE B' hB')⟩)
            hHother_hits
          omega
        · -- Subcase IIb2: `BigOddC.card ≥ 2`, killed by `hcross_other` (`≤ 9 + 3 + 3 = 15 < 19`)!
          have hBig2 : 2 ≤ BigOddC.card := by omega
          obtain ⟨dmin, hdmin_mem, hdmin_le⟩ := exists_min_image BigOddC (fun c => (V c).card) (card_pos.mp (by omega))
          have hdmin_other : dmin ∈ OtherC := (mem_filter.mp hdmin_mem).1
          have hdmin_odd : Odd (V dmin).card := (mem_filter.mp hdmin_mem).2.1
          have hdmin_ge3 : 3 ≤ (V dmin).card := (mem_filter.mp hdmin_mem).2.2
          have hprod : BigOddC.card * (V dmin).card ≤ 9 := by
            have h1 : BigOddC.card * (V dmin).card ≤ ∑ c ∈ BigOddC, (V c).card := by
              calc BigOddC.card * (V dmin).card = ∑ _c ∈ BigOddC, (V dmin).card := by rw [sum_const, smul_eq_mul]
                _ ≤ ∑ c ∈ BigOddC, (V c).card := sum_le_sum hdmin_le
            have h2 : ∑ c ∈ BigOddC, (V c).card ≤ Hother.card := by
              rw [hHother_card]; exact sum_le_sum_of_subset (filter_subset _ _)
            exact (h1.trans h2).trans hR_le9
          have hcross_d := hcross_other dmin hdmin_other (by omega)
          have hdmin_eq3 : (V dmin).card = 3 := by
            by_contra hne
            have h5 : 5 ≤ (V dmin).card := by rcases hdmin_odd with ⟨t, ht⟩; omega
            nlinarith only [hprod, hBig2, h5]
          have hBig_le3 : BigOddC.card ≤ 3 := by nlinarith only [hprod, hdmin_eq3]
          omega

/-! ## Section 2: Star Min-HitCount + Divisibility Extractor & `r = 4, n ∈ [31, 33]` Closure -/

/-- Exact hitCount identity for `r`-uniform linear hypergraphs:
`hitCount K A + r = ∑ v ∈ A, deg_K(v)`! -/
lemma hitCount_add_r_eq_sum_deg {n r : ℕ}
    {K : Finset (Finset (Fin n))} (hunif : ∀ B ∈ K, B.card = r)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1)
    {A : Finset (Fin n)} (hAK : A ∈ K) :
    ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card + r =
    ∑ v ∈ A, (K.filter (fun B => v ∈ B)).card := by
  have hdisj : (A : Set (Fin n)).PairwiseDisjoint (fun v => (K.erase A).filter (fun B => v ∈ B)) := by
    intro u hu v hv huv
    refine disjoint_left.mpr fun B hBu hBv => ?_
    have hBK' := (mem_filter.mp hBu).1
    have hsub : ({u, v} : Finset (Fin n)) ⊆ A ∩ B :=
      insert_subset (mem_inter.mpr ⟨hu, (mem_filter.mp hBu).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv, (mem_filter.mp hBv).2⟩))
    have hle := (card_le_card hsub).trans (hlin A hAK B (erase_subset _ _ hBK') (mem_erase.mp hBK').1.symm)
    rw [card_pair huv] at hle; omega
  have hbiU : A.biUnion (fun v => (K.erase A).filter (fun B => v ∈ B)) =
      (K.erase A).filter (fun B => (A ∩ B).Nonempty) := by
    ext B
    simp only [mem_biUnion, mem_filter, Finset.Nonempty, mem_inter]
    constructor
    · rintro ⟨v, hvA, hBK', hvB⟩; exact ⟨hBK', v, hvA, hvB⟩
    · rintro ⟨hBK', v, hvA, hvB⟩; exact ⟨v, hvA, hBK', hvB⟩
  have hcard_bi : ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card =
      ∑ v ∈ A, ((K.erase A).filter (fun B => v ∈ B)).card := by
    rw [← hbiU, card_biUnion hdisj]
  have hpt : ∀ v ∈ A, ((K.erase A).filter (fun B => v ∈ B)).card + 1 =
      (K.filter (fun B => v ∈ B)).card := by
    intro v hvA
    have heq : (K.erase A).filter (fun B => v ∈ B) = (K.filter (fun B => v ∈ B)).erase A := by
      ext B; simp only [mem_filter, mem_erase]; tauto
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hAK, hvA⟩)]
    have hpos : 0 < (K.filter (fun B => v ∈ B)).card := card_pos.mpr ⟨A, mem_filter.mpr ⟨hAK, hvA⟩⟩
    omega
  rw [hcard_bi]
  calc (∑ v ∈ A, ((K.erase A).filter (fun B => v ∈ B)).card) + r
      = (∑ v ∈ A, ((K.erase A).filter (fun B => v ∈ B)).card) + ∑ _v ∈ A, 1 := by
        rw [sum_const, smul_eq_mul, mul_one, hunif A hAK]
    _ = ∑ v ∈ A, (((K.erase A).filter (fun B => v ∈ B)).card + 1) := sum_add_distrib.symm
    _ = ∑ v ∈ A, (K.filter (fun B => v ∈ B)).card := sum_congr rfl hpt

/-- **Star Min-HitCount + Divisibility Lemma (`exists_min_hitCount_star`):**
In ANY nonempty `r`-uniform linear hypergraph `K` on `Fin n` (`2 ≤ r`) with `U ⊆ univ` containing
every block of `K` (`∀ B ∈ K, B ⊆ U`, `|U| = u`), there exist `A ∈ K` and `m : ℕ` with:
1. `1 ≤ m` and `m ≤ (u - 1) / (r - 1)`,
2. `r * K.card ≤ u * m`,
3. `hitCount K A + r ≤ r * m` (and if `¬ (m ∣ r * K.card)` then `hitCount K A + r + 1 ≤ r * m`!),
4. `m * (hitCount K A + r + 1) ≤ m * m + r * K.card`! -/
lemma exists_min_hitCount_star {n r : ℕ} (hr : 2 ≤ r)
    {U : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hKne : K.Nonempty)
    (hKU : ∀ B ∈ K, B ⊆ U) (hunif : ∀ B ∈ K, B.card = r)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) :
    ∃ A ∈ K, ∃ m : ℕ,
      1 ≤ m ∧ m ≤ (U.card - 1) / (r - 1) ∧ r * K.card ≤ U.card * m ∧
      ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card + r ≤ r * m ∧
      (¬ (m ∣ r * K.card) → ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card + r + 1 ≤ r * m) ∧
      m * (((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card + r + 1) ≤ m * m + r * K.card := by
  obtain ⟨A, hAK, hAmin⟩ := exists_min_image K (fun B => ∑ v ∈ B, (K.filter (fun E => v ∈ E)).card) hKne
  have hUne : U.Nonempty := by
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [hunif A hAK]; omega)
    exact ⟨v, hKU A hAK hv⟩
  obtain ⟨vstar, hvstarU, hvmax⟩ := exists_max_image U (fun v => (K.filter (fun E => v ∈ E)).card) hUne
  let Sstar := K.filter (fun E => vstar ∈ E)
  let m := Sstar.card
  have hD_eq := hitCount_add_r_eq_sum_deg hunif hlin hAK
  have hm1 : 1 ≤ m := by
    obtain ⟨v0, hv0⟩ := card_pos.mp (by rw [hunif A hAK]; omega)
    have hpos : 0 < (K.filter (fun E => v0 ∈ E)).card := card_pos.mpr ⟨A, mem_filter.mpr ⟨hAK, hv0⟩⟩
    have hle := hvmax v0 (hKU A hAK hv0)
    change (K.filter (fun E => v0 ∈ E)).card ≤ m at hle
    omega
  have hm2 : m ≤ (U.card - 1) / (r - 1) := by
    have hpw : (Sstar : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase vstar) := by
      intro B₁ hB₁ B₂ hB₂ hne
      refine disjoint_left.mpr fun w hw1 hw2 => ?_
      have hsub : ({vstar, w} : Finset (Fin n)) ⊆ B₁ ∩ B₂ :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp hB₁).2, (mem_filter.mp hB₂).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
      have hle := (card_le_card hsub).trans (hlin B₁ (mem_filter.mp hB₁).1 B₂ (mem_filter.mp hB₂).1 hne)
      rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
    have hsub : Sstar.biUnion (fun B => B.erase vstar) ⊆ U.erase vstar := by
      intro w hw; obtain ⟨B, hBS, hwB⟩ := mem_biUnion.mp hw
      exact mem_erase.mpr ⟨(mem_erase.mp hwB).1, hKU B (mem_filter.mp hBS).1 (erase_subset _ _ hwB)⟩
    have hbi := card_biUnion hpw
    have hle := card_le_card hsub
    rw [card_erase_of_mem hvstarU] at hle
    have hsum : ∑ B ∈ Sstar, (B.erase vstar).card = m * (r - 1) := by
      calc ∑ B ∈ Sstar, (B.erase vstar).card = ∑ _B ∈ Sstar, (r - 1) :=
            sum_congr rfl fun B hB => by rw [card_erase_of_mem (mem_filter.mp hB).2, hunif B (mem_filter.mp hB).1]
        _ = m * (r - 1) := by simp [m]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < r - 1)).mpr (by rw [← hsum, ← hbi]; exact hle)
  have hsum_U : ∑ w ∈ U, (K.filter (fun E => w ∈ E)).card = r * K.card := by
    calc ∑ w ∈ U, (K.filter (fun E => w ∈ E)).card
        = ∑ w ∈ U, ∑ E ∈ K, if w ∈ E then 1 else 0 := sum_congr rfl fun w _ => by rw [card_filter]
      _ = ∑ E ∈ K, ∑ w ∈ U, if w ∈ E then 1 else 0 := sum_comm
      _ = ∑ E ∈ K, E.card := sum_congr rfl fun E hE => by
          rw [← card_filter]; congr 1; ext w; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hw => hKU E hE hw
      _ = ∑ _E ∈ K, r := sum_congr rfl hunif
      _ = r * K.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hrK_le_Um : r * K.card ≤ U.card * m := by
    rw [← hsum_U]
    calc ∑ w ∈ U, (K.filter (fun E => w ∈ E)).card ≤ ∑ _w ∈ U, m := sum_le_sum hvmax
      _ = U.card * m := by simp
  have hD_rm : ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card + r ≤ r * m := by
    rw [hD_eq]
    calc ∑ v ∈ A, (K.filter (fun B => v ∈ B)).card ≤ ∑ _v ∈ A, m := sum_le_sum fun v hv => hvmax v (hKU A hAK hv)
      _ = r * m := by rw [sum_const, smul_eq_mul, hunif A hAK]
  have hdiv_bonus : ¬ (m ∣ r * K.card) →
      ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card + r + 1 ≤ r * m := by
    intro hndiv
    -- Must exist `v₀ ∈ U` with `1 ≤ deg(v₀) < m`!
    have hex_v0 : ∃ v₀ ∈ U, 1 ≤ (K.filter (fun E => v₀ ∈ E)).card ∧ (K.filter (fun E => v₀ ∈ E)).card < m := by
      by_contra hall
      push Not at hall
      have h0m : ∀ w ∈ U, (K.filter (fun E => w ∈ E)).card = if (K.filter (fun E => w ∈ E)).card = m then m else 0 := by
        intro w hw
        have hle : (K.filter (fun E => w ∈ E)).card ≤ m := hvmax w hw
        by_cases heq : (K.filter (fun E => w ∈ E)).card = m
        · rw [if_pos heq]; exact heq
        · rw [if_neg heq]
          by_cases h1 : 1 ≤ (K.filter (fun E => w ∈ E)).card
          · exact absurd (hall w hw h1) (by omega)
          · omega
      have hsum_mul : r * K.card = (U.filter (fun w => (K.filter (fun E => w ∈ E)).card = m)).card * m := by
        rw [← hsum_U, sum_congr rfl h0m, ← sum_filter, sum_const, smul_eq_mul]
      exact hndiv ⟨(U.filter (fun w => (K.filter (fun E => w ∈ E)).card = m)).card, by rw [hsum_mul, mul_comm]⟩
    obtain ⟨v₀, _, hv0_pos, hv0_lt⟩ := hex_v0
    obtain ⟨B₀, hB₀⟩ := card_pos.mp hv0_pos
    have hB₀K := (mem_filter.mp hB₀).1
    have hv₀B₀ := (mem_filter.mp hB₀).2
    have hB₀_sum : ∑ v ∈ B₀, (K.filter (fun E => v ∈ E)).card ≤ r * m - 1 := by
      rw [← add_sum_erase B₀ (fun v => (K.filter (fun E => v ∈ E)).card) hv₀B₀]
      have hrest : ∑ v ∈ B₀.erase v₀, (K.filter (fun E => v ∈ E)).card ≤ (r - 1) * m := by
        calc ∑ v ∈ B₀.erase v₀, (K.filter (fun E => v ∈ E)).card
            ≤ ∑ _v ∈ B₀.erase v₀, m := sum_le_sum fun v hv => hvmax v (hKU B₀ hB₀K (erase_subset _ _ hv))
          _ = (r - 1) * m := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv₀B₀, hunif B₀ hB₀K]
      have hmul : (r - 1) * m + m = r * m := by zify [show 1 ≤ r by omega]; ring
      omega
    have hAmin_B₀ := hAmin B₀ hB₀K
    rw [← hD_eq] at hAmin_B₀
    have hrm_pos : 1 ≤ r * m := by nlinarith only [hr, hm1]
    omega
  have hstar_bd : m * (((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card + r + 1) ≤ m * m + r * K.card := by
    have hpw : (Sstar : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase vstar) := by
      intro B₁ hB₁ B₂ hB₂ hne
      refine disjoint_left.mpr fun w hw1 hw2 => ?_
      have hsub : ({vstar, w} : Finset (Fin n)) ⊆ B₁ ∩ B₂ :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp hB₁).2, (mem_filter.mp hB₂).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
      have hle := (card_le_card hsub).trans (hlin B₁ (mem_filter.mp hB₁).1 B₂ (mem_filter.mp hB₂).1 hne)
      rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
    have hsub : Sstar.biUnion (fun B => B.erase vstar) ⊆ U.erase vstar := by
      intro w hw; obtain ⟨B, hBS, hwB⟩ := mem_biUnion.mp hw
      exact mem_erase.mpr ⟨(mem_erase.mp hwB).1, hKU B (mem_filter.mp hBS).1 (erase_subset _ _ hwB)⟩
    have h1 : m * (∑ v ∈ A, (K.filter (fun E => v ∈ E)).card) ≤
        ∑ B ∈ Sstar, ∑ w ∈ B, (K.filter (fun E => w ∈ E)).card := by
      calc m * (∑ v ∈ A, (K.filter (fun E => v ∈ E)).card)
          = ∑ _B ∈ Sstar, (∑ v ∈ A, (K.filter (fun E => v ∈ E)).card) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ B ∈ Sstar, ∑ w ∈ B, (K.filter (fun E => w ∈ E)).card :=
            sum_le_sum fun B hB => hAmin B (mem_filter.mp hB).1
    have h2 : ∑ B ∈ Sstar, ∑ w ∈ B, (K.filter (fun E => w ∈ E)).card =
        m * m + ∑ B ∈ Sstar, ∑ w ∈ B.erase vstar, (K.filter (fun E => w ∈ E)).card := by
      have hpt : ∀ B ∈ Sstar, ∑ w ∈ B, (K.filter (fun E => w ∈ E)).card =
          m + ∑ w ∈ B.erase vstar, (K.filter (fun E => w ∈ E)).card := fun B hB =>
        (add_sum_erase B (fun w => (K.filter (fun E => w ∈ E)).card) (mem_filter.mp hB).2).symm
      rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul]
    have h3 : (∑ B ∈ Sstar, ∑ w ∈ B.erase vstar, (K.filter (fun E => w ∈ E)).card) + m ≤ r * K.card := by
      calc (∑ B ∈ Sstar, ∑ w ∈ B.erase vstar, (K.filter (fun E => w ∈ E)).card) + m
          = (∑ w ∈ Sstar.biUnion (fun B => B.erase vstar), (K.filter (fun E => w ∈ E)).card) + m := by
            rw [sum_biUnion hpw]
        _ ≤ (∑ w ∈ U.erase vstar, (K.filter (fun E => w ∈ E)).card) + m :=
            Nat.add_le_add_right (sum_le_sum_of_subset hsub) m
        _ = ∑ w ∈ U, (K.filter (fun E => w ∈ E)).card := by
            rw [Nat.add_comm]; exact add_sum_erase U (fun w => (K.filter (fun E => w ∈ E)).card) hvstarU
        _ = r * K.card := hsum_U
    rw [hD_eq]; linarith only [h1, h2, h3]
  exact ⟨A, hAK, m, hm1, hm2, hrK_le_Um, hD_rm, hdiv_bonus, hstar_bd⟩

/-- **2-Step Star Matching Extractor (ALL `r ≥ 3`, ALL `n`):**
If `K` (`r`-uniform linear on `Fin n`, `hitCount ≤ D`) has `A ∈ K` with `K₁ := {B ∈ K | Disjoint A B}`
having `K₁.card > max ((n - r - 1)/(r - 1)) (r^2 - r + 1)`, then `K` has a maximal `3`-matching;
and if `K₁` further has `A₂ ∈ K₁` with `K₂ := {B ∈ K₁ | Disjoint A₂ B}` having
`K₂.card > max ((n - 2*r - 1)/(r - 1)) (r^2 - r + 1)`, then `K` has a maximal `4`-matching! -/
lemma exists_maximal_m3_of_disj {n r : ℕ} (hr : 3 ≤ r)
    {K : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K, B.card = r)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1)
    {A : Finset (Fin n)} (hAK : A ∈ K)
    (hdisj_gt : max ((n - r - 1) / (r - 1)) (r * r - r + 1) < (K.filter (fun B => Disjoint A B)).card) :
    ∃ M : Finset (Finset (Fin n)),
      ((M ⊆ K ∧ ∀ _A₀ ∈ M, ∀ _B₀ ∈ M, _A₀ ≠ _B₀ → Disjoint _A₀ _B₀) ∧
       ∀ _A₀ ∈ K \ M, ∃ _E₀ ∈ M, (_A₀ ∩ _E₀).Nonempty) ∧ 3 ≤ M.card := by
  let K₁ := K.filter (fun B => Disjoint A B)
  have hK₁_gt : max ((n - r - 1) / (r - 1)) (r * r - r + 1) < K₁.card := hdisj_gt
  have hnot_int : ¬ ∀ B₁ ∈ K₁, ∀ B₂ ∈ K₁, (B₁ ∩ B₂).Nonempty := by
    intro hint
    -- Every block of `K₁` lives in `univ \ A` (size `n - r`), so vertex deg ≤ `(n - r - 1) / (r - 1)`!
    have hle : K₁.card ≤ max ((n - r - 1) / (r - 1)) (r * r - r + 1) := by
      by_cases hstar : ∃ v : Fin n, ∀ B ∈ K₁, v ∈ B
      · obtain ⟨v, hv⟩ := hstar
        have hv_notA : v ∉ A := by
          obtain ⟨B₀, hB₀⟩ := card_pos.mp (by omega : 0 < K₁.card)
          exact disjoint_right.mp (mem_filter.mp hB₀).2 (hv B₀ hB₀)
        have hpw : (K₁ : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v) := by
          intro B₁ h1 B₂ h2 hne
          refine disjoint_left.mpr fun w hw1 hw2 => ?_
          have hsub : ({v, w} : Finset (Fin n)) ⊆ B₁ ∩ B₂ :=
            insert_subset (mem_inter.mpr ⟨hv B₁ h1, hv B₂ h2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
          have hle := (card_le_card hsub).trans (hlin B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1 hne)
          rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
        have hsub : K₁.biUnion (fun B => B.erase v) ⊆ (univ \ A).erase v := by
          intro w hw; obtain ⟨B, hB, hwB⟩ := mem_biUnion.mp hw
          exact mem_erase.mpr ⟨(mem_erase.mp hwB).1, mem_sdiff.mpr ⟨mem_univ w, fun hwA =>
            disjoint_left.mp (mem_filter.mp hB).2 hwA (erase_subset _ _ hwB)⟩⟩
        have hcard_le := card_le_card hsub
        rw [card_biUnion hpw, card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ v, hv_notA⟩),
            card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hunif A hAK] at hcard_le
        have hsum : ∑ B ∈ K₁, (B.erase v).card = K₁.card * (r - 1) := by
          calc ∑ B ∈ K₁, (B.erase v).card = ∑ _B ∈ K₁, (r - 1) :=
                sum_congr rfl fun B hB => by rw [card_erase_of_mem (hv B hB), hunif B (mem_filter.mp hB).1]
            _ = K₁.card * (r - 1) := by simp
        have hdiv : K₁.card ≤ (n - r - 1) / (r - 1) :=
          (Nat.le_div_iff_mul_le (by omega : 0 < r - 1)).mpr (by rw [← hsum]; exact hcard_le)
        exact hdiv.trans (le_max_left _ _)
      · -- Non-star intersecting linear `r`-uniform family has size `≤ r^2 - r + 1`!
        obtain ⟨B₀, hB₀⟩ := card_pos.mp (by omega : 0 < K₁.card)
        have hcov : ∀ v ∈ B₀, ∃ B ∈ K₁, v ∉ B := fun v _ => by
          by_contra hall; push Not at hall; exact hstar ⟨v, hall⟩
        have hdeg_le : ∀ v ∈ B₀, (K₁.filter (fun B => v ∈ B)).card ≤ r := by
          intro v hv
          obtain ⟨Bv, hBv, hv_not⟩ := hcov v hv
          have hex : ∀ E : {E // E ∈ K₁.filter (fun B => v ∈ B)}, ∃ w ∈ Bv, w ∈ E.1 := fun E => by
            obtain ⟨w, hw⟩ := hint E.1 (mem_filter.mp E.2).1 Bv hBv
            exact ⟨w, (mem_inter.mp hw).2, (mem_inter.mp hw).1⟩
          choose f hfBv hfE using hex
          have hfinj : Function.Injective (fun E : {E // E ∈ K₁.filter (fun B => v ∈ B)} => (⟨f E, hfBv E⟩ : {w // w ∈ Bv})) := by
            intro E₁ E₂ heq; by_contra hne
            have hfeq : f E₁ = f E₂ := congrArg Subtype.val heq
            have hvf : v ≠ f E₁ := fun e => hv_not (e ▸ hfBv E₁)
            have hsub : ({v, f E₁} : Finset (Fin n)) ⊆ E₁.1 ∩ E₂.1 :=
              insert_subset (mem_inter.mpr ⟨(mem_filter.mp E₁.2).2, (mem_filter.mp E₂.2).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hfE E₁, hfeq ▸ hfE E₂⟩))
            have hle := (card_le_card hsub).trans
              (hlin E₁.1 (mem_filter.mp (mem_filter.mp E₁.2).1).1 E₂.1 (mem_filter.mp (mem_filter.mp E₂.2).1).1 (fun e => hne (Subtype.ext e)))
            rw [card_pair hvf] at hle; omega
          have hcard := Fintype.card_le_of_injective _ hfinj
          simp only [Fintype.card_coe, hunif Bv (mem_filter.mp hBv).1] at hcard; exact hcard
        have hK₁_sub : K₁.erase B₀ ⊆ B₀.biUnion (fun v => (K₁.erase B₀).filter (fun B => v ∈ B)) := by
          intro B hB; obtain ⟨v, hv⟩ := hint B (erase_subset _ _ hB) B₀ hB₀
          exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).2, mem_filter.mpr ⟨hB, (mem_inter.mp hv).1⟩⟩
        have hcard_er : (K₁.erase B₀).card ≤ r * (r - 1) := by
          calc (K₁.erase B₀).card ≤ (B₀.biUnion (fun v => (K₁.erase B₀).filter (fun B => v ∈ B))).card := card_le_card hK₁_sub
            _ ≤ ∑ v ∈ B₀, ((K₁.erase B₀).filter (fun B => v ∈ B)).card := card_biUnion_le
            _ ≤ ∑ _v ∈ B₀, (r - 1) := sum_le_sum fun v hv => by
                have h1 := hdeg_le v hv
                have heq : (K₁.erase B₀).filter (fun B => v ∈ B) = (K₁.filter (fun B => v ∈ B)).erase B₀ := by
                  ext E; simp only [mem_filter, mem_erase]; tauto
                rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hB₀, hv⟩)]; omega
            _ = r * (r - 1) := by rw [sum_const, smul_eq_mul, hunif B₀ (mem_filter.mp hB₀).1]
        have hr_le_rr : r ≤ r * r := by nlinarith only [hr]
        rw [card_erase_of_mem hB₀] at hcard_er
        have hmul : r * (r - 1) = r * r - r := by rw [Nat.mul_sub_left_distrib, mul_one]
        have hle1 : K₁.card ≤ r * r - r + 1 := by omega
        exact hle1.trans (le_max_right _ _)
    omega
  push Not at hnot_int
  obtain ⟨B₁, hB₁, B₂, hB₂, hB12_emp⟩ := hnot_int
  have hB12_disj : Disjoint B₁ B₂ := disjoint_iff_inter_eq_empty.mpr hB12_emp
  have hAB1 : Disjoint A B₁ := (mem_filter.mp hB₁).2
  have hAB2 : Disjoint A B₂ := (mem_filter.mp hB₂).2
  have hAneB1 : A ≠ B₁ := fun e => by
    have := card_pos.mp (by rw [hunif A hAK]; omega : 0 < A.card)
    obtain ⟨x, hx⟩ := this; exact disjoint_left.mp hAB1 hx (e ▸ hx)
  have hAneB2 : A ≠ B₂ := fun e => by
    have := card_pos.mp (by rw [hunif A hAK]; omega : 0 < A.card)
    obtain ⟨x, hx⟩ := this; exact disjoint_left.mp hAB2 hx (e ▸ hx)
  have hB1neB2 : B₁ ≠ B₂ := fun e => by
    have := card_pos.mp (by rw [hunif B₁ (mem_filter.mp hB₁).1]; omega : 0 < B₁.card)
    obtain ⟨x, hx⟩ := this; exact disjoint_left.mp hB12_disj hx (e ▸ hx)
  let M₀ : Finset (Finset (Fin n)) := {A, B₁, B₂}
  have hM₀_match : M₀ ⊆ K ∧ ∀ X ∈ M₀, ∀ Y ∈ M₀, X ≠ Y → Disjoint X Y := by
    refine ⟨insert_subset hAK (insert_subset (mem_filter.mp hB₁).1 (singleton_subset_iff.mpr (mem_filter.mp hB₂).1)), ?_⟩
    intro X hX Y hY hne
    simp only [M₀, mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hAB1
    · exact hAB2
    · exact hAB1.symm
    · exact absurd rfl hne
    · exact hB12_disj
    · exact hAB2.symm
    · exact hB12_disj.symm
    · exact absurd rfl hne
  have hM₀_card : M₀.card = 3 := by
    dsimp only [M₀]
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; exact fun h => h.elim hAneB1 hAneB2),
        card_pair hB1neB2]
  obtain ⟨M, hMmax, hM₀M⟩ := MaximalPeelUPlus.exists_maximal_matching_superset K (K.card - M₀.card) M₀ rfl hM₀_match
  exact ⟨M, hMmax, hM₀_card ▸ card_le_card hM₀M⟩

/-- **2-Step `4`-Matching Extractor (`exists_maximal_m4_of_two_steps`):**
If `A ∈ K` and `A₂ ∈ K₁ := {B ∈ K | Disjoint A B}` leave `> max ((n - 2*r - 1)/(r - 1)) (r^2 - r + 1)`
blocks disjoint from `A` and `A₂`, then `K` has a maximal `4`-matching! -/
lemma exists_maximal_m4_of_two_steps {n r : ℕ} (hr : 3 ≤ r)
    {K : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K, B.card = r)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1)
    {A A₂ : Finset (Fin n)} (hAK : A ∈ K) (hA₂K : A₂ ∈ K) (hAA₂ : Disjoint A A₂)
    (hdisj_gt : max ((n - 2 * r - 1) / (r - 1)) (r * r - r + 1) <
      ((K.filter (fun B => Disjoint A B)).filter (fun B => Disjoint A₂ B)).card) :
    ∃ M : Finset (Finset (Fin n)),
      ((M ⊆ K ∧ ∀ _A₀ ∈ M, ∀ _B₀ ∈ M, _A₀ ≠ _B₀ → Disjoint _A₀ _B₀) ∧
       ∀ _A₀ ∈ K \ M, ∃ _E₀ ∈ M, (_A₀ ∩ _E₀).Nonempty) ∧ 4 ≤ M.card := by
  let K₂ := (K.filter (fun B => Disjoint A B)).filter (fun B => Disjoint A₂ B)
  have hK₂_gt : max ((n - 2 * r - 1) / (r - 1)) (r * r - r + 1) < K₂.card := hdisj_gt
  have hnot_int : ¬ ∀ B₁ ∈ K₂, ∀ B₂ ∈ K₂, (B₁ ∩ B₂).Nonempty := by
    intro hint
    have hle : K₂.card ≤ max ((n - 2 * r - 1) / (r - 1)) (r * r - r + 1) := by
      by_cases hstar : ∃ v : Fin n, ∀ B ∈ K₂, v ∈ B
      · obtain ⟨v, hv⟩ := hstar
        obtain ⟨B₀, hB₀⟩ := card_pos.mp (by omega : 0 < K₂.card)
        have hv_notAA2 : v ∉ A ∪ A₂ := by
          intro hmem; rcases mem_union.mp hmem with h1 | h2
          · exact disjoint_left.mp (mem_filter.mp (mem_filter.mp hB₀).1).2 h1 (hv B₀ hB₀)
          · exact disjoint_left.mp (mem_filter.mp hB₀).2 h2 (hv B₀ hB₀)
        have hpw : (K₂ : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v) := by
          intro B₁ h1 B₂ h2 hne
          refine disjoint_left.mpr fun w hw1 hw2 => ?_
          have hsub : ({v, w} : Finset (Fin n)) ⊆ B₁ ∩ B₂ :=
            insert_subset (mem_inter.mpr ⟨hv B₁ h1, hv B₂ h2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
          have hle := (card_le_card hsub).trans
            (hlin B₁ (mem_filter.mp (mem_filter.mp h1).1).1 B₂ (mem_filter.mp (mem_filter.mp h2).1).1 hne)
          rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
        have hsub : K₂.biUnion (fun B => B.erase v) ⊆ (univ \ (A ∪ A₂)).erase v := by
          intro w hw; obtain ⟨B, hB, hwB⟩ := mem_biUnion.mp hw
          refine mem_erase.mpr ⟨(mem_erase.mp hwB).1, mem_sdiff.mpr ⟨mem_univ w, fun hmem => ?_⟩⟩
          rcases mem_union.mp hmem with h1 | h2
          · exact disjoint_left.mp (mem_filter.mp (mem_filter.mp hB).1).2 h1 (erase_subset _ _ hwB)
          · exact disjoint_left.mp (mem_filter.mp hB).2 h2 (erase_subset _ _ hwB)
        have hcard_le := card_le_card hsub
        rw [card_biUnion hpw, card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ v, hv_notAA2⟩),
            card_sdiff_of_subset (subset_univ (A ∪ A₂)), card_union_of_disjoint hAA₂,
            card_univ, Fintype.card_fin, hunif A hAK, hunif A₂ hA₂K, show r + r = 2 * r by omega] at hcard_le
        have hsum : ∑ B ∈ K₂, (B.erase v).card = K₂.card * (r - 1) := by
          calc ∑ B ∈ K₂, (B.erase v).card = ∑ _B ∈ K₂, (r - 1) :=
                sum_congr rfl fun B hB => by
                  rw [card_erase_of_mem (hv B hB), hunif B (mem_filter.mp (mem_filter.mp hB).1).1]
            _ = K₂.card * (r - 1) := by simp
        have hdiv : K₂.card ≤ (n - 2 * r - 1) / (r - 1) :=
          (Nat.le_div_iff_mul_le (by omega : 0 < r - 1)).mpr (by rw [← hsum]; exact hcard_le)
        exact hdiv.trans (le_max_left _ _)
      · obtain ⟨B₀, hB₀⟩ := card_pos.mp (by omega : 0 < K₂.card)
        have hcov : ∀ v ∈ B₀, ∃ B ∈ K₂, v ∉ B := fun v _ => by
          by_contra hall; push Not at hall; exact hstar ⟨v, hall⟩
        have hdeg_le : ∀ v ∈ B₀, (K₂.filter (fun B => v ∈ B)).card ≤ r := by
          intro v hv
          obtain ⟨Bv, hBv, hv_not⟩ := hcov v hv
          have hex : ∀ E : {E // E ∈ K₂.filter (fun B => v ∈ B)}, ∃ w ∈ Bv, w ∈ E.1 := fun E => by
            obtain ⟨w, hw⟩ := hint E.1 (mem_filter.mp E.2).1 Bv hBv
            exact ⟨w, (mem_inter.mp hw).2, (mem_inter.mp hw).1⟩
          choose f hfBv hfE using hex
          have hfinj : Function.Injective (fun E : {E // E ∈ K₂.filter (fun B => v ∈ B)} => (⟨f E, hfBv E⟩ : {w // w ∈ Bv})) := by
            intro E₁ E₂ heq; by_contra hne
            have hfeq : f E₁ = f E₂ := congrArg Subtype.val heq
            have hvf : v ≠ f E₁ := fun e => hv_not (e ▸ hfBv E₁)
            have hsub : ({v, f E₁} : Finset (Fin n)) ⊆ E₁.1 ∩ E₂.1 :=
              insert_subset (mem_inter.mpr ⟨(mem_filter.mp E₁.2).2, (mem_filter.mp E₂.2).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hfE E₁, hfeq ▸ hfE E₂⟩))
            have hle := (card_le_card hsub).trans
              (hlin E₁.1 (mem_filter.mp (mem_filter.mp (mem_filter.mp E₁.2).1).1).1
                E₂.1 (mem_filter.mp (mem_filter.mp (mem_filter.mp E₂.2).1).1).1 (fun e => hne (Subtype.ext e)))
            rw [card_pair hvf] at hle; omega
          have hcard := Fintype.card_le_of_injective _ hfinj
          simp only [Fintype.card_coe, hunif Bv (mem_filter.mp (mem_filter.mp hBv).1).1] at hcard; exact hcard
        have hK₂_sub : K₂.erase B₀ ⊆ B₀.biUnion (fun v => (K₂.erase B₀).filter (fun B => v ∈ B)) := by
          intro B hB; obtain ⟨v, hv⟩ := hint B (erase_subset _ _ hB) B₀ hB₀
          exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).2, mem_filter.mpr ⟨hB, (mem_inter.mp hv).1⟩⟩
        have hcard_er : (K₂.erase B₀).card ≤ r * (r - 1) := by
          calc (K₂.erase B₀).card ≤ (B₀.biUnion (fun v => (K₂.erase B₀).filter (fun B => v ∈ B))).card := card_le_card hK₂_sub
            _ ≤ ∑ v ∈ B₀, ((K₂.erase B₀).filter (fun B => v ∈ B)).card := card_biUnion_le
            _ ≤ ∑ _v ∈ B₀, (r - 1) := sum_le_sum fun v hv => by
                have h1 := hdeg_le v hv
                have heq : (K₂.erase B₀).filter (fun B => v ∈ B) = (K₂.filter (fun B => v ∈ B)).erase B₀ := by
                  ext E; simp only [mem_filter, mem_erase]; tauto
                rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hB₀, hv⟩)]; omega
            _ = r * (r - 1) := by rw [sum_const, smul_eq_mul, hunif B₀ (mem_filter.mp (mem_filter.mp hB₀).1).1]
        have hr_le_rr : r ≤ r * r := by nlinarith only [hr]
        rw [card_erase_of_mem hB₀] at hcard_er
        have hmul : r * (r - 1) = r * r - r := by rw [Nat.mul_sub_left_distrib, mul_one]
        exact (by omega : K₂.card ≤ r * r - r + 1).trans (le_max_right _ _)
    omega
  push Not at hnot_int
  obtain ⟨B₁, hB₁, B₂, hB₂, hB12_emp⟩ := hnot_int
  have hB12_disj : Disjoint B₁ B₂ := disjoint_iff_inter_eq_empty.mpr hB12_emp
  have hAB1 : Disjoint A B₁ := (mem_filter.mp (mem_filter.mp hB₁).1).2
  have hAB2 : Disjoint A B₂ := (mem_filter.mp (mem_filter.mp hB₂).1).2
  have hA2B1 : Disjoint A₂ B₁ := (mem_filter.mp hB₁).2
  have hA2B2 : Disjoint A₂ B₂ := (mem_filter.mp hB₂).2
  have hB1K := (mem_filter.mp (mem_filter.mp hB₁).1).1
  have hB2K := (mem_filter.mp (mem_filter.mp hB₂).1).1
  have hne_of_disj : ∀ X Y : Finset (Fin n), X ∈ K → Disjoint X Y → X ≠ Y := fun X Y hXK hD e => by
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [hunif X hXK]; omega : 0 < X.card)
    exact disjoint_left.mp hD hx (e ▸ hx)
  let M₀ : Finset (Finset (Fin n)) := {A, A₂, B₁, B₂}
  have hM₀_match : M₀ ⊆ K ∧ ∀ X ∈ M₀, ∀ Y ∈ M₀, X ≠ Y → Disjoint X Y := by
    refine ⟨insert_subset hAK (insert_subset hA₂K (insert_subset hB1K (singleton_subset_iff.mpr hB2K))), ?_⟩
    intro X hX Y hY hne
    simp only [M₀, mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hAA₂
    · exact hAB1
    · exact hAB2
    · exact hAA₂.symm
    · exact absurd rfl hne
    · exact hA2B1
    · exact hA2B2
    · exact hAB1.symm
    · exact hA2B1.symm
    · exact absurd rfl hne
    · exact hB12_disj
    · exact hAB2.symm
    · exact hA2B2.symm
    · exact hB12_disj.symm
    · exact absurd rfl hne
  have hM₀_card : M₀.card = 4 := by
    dsimp only [M₀]
    have h1 := hne_of_disj A A₂ hAK hAA₂; have h2 := hne_of_disj A B₁ hAK hAB1
    have h3 := hne_of_disj A B₂ hAK hAB2; have h4 := hne_of_disj A₂ B₁ hA₂K hA2B1
    have h5 := hne_of_disj A₂ B₂ hA₂K hA2B2; have h6 := hne_of_disj B₁ B₂ hB1K hB12_disj
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; tauto),
        card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; tauto),
        card_pair h6]
  obtain ⟨M, hMmax, hM₀M⟩ := MaximalPeelUPlus.exists_maximal_matching_superset K (K.card - M₀.card) M₀ rfl hM₀_match
  exact ⟨M, hMmax, hM₀_card ▸ card_le_card hM₀M⟩

/-- General star-guided maximal peeling loop: peels `rem_steps` maximal matchings dropping
`|K'|` below `cap_at (t_done + rem_steps)` and `hitCount` to `D_cur - rem_steps`, then calls `hbase`! -/
lemma peel_maximal_steps {n r : ℕ}
    (cap_at : ℕ → ℕ) :
    ∀ (rem_steps : ℕ) (t_done : ℕ) (D_cur : ℕ) (K : Finset (Finset (Fin n))),
      (∀ B ∈ K, B.card = r) →
      (∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) →
      (∀ A ∈ K, ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card ≤ D_cur) →
      K.card ≤ cap_at t_done →
      (∀ j, t_done ≤ j → j < t_done + rem_steps →
        ∀ (K' : Finset (Finset (Fin n))),
          (∀ B ∈ K', B.card = r) →
          (∀ B₁ ∈ K', ∀ B₂ ∈ K', B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) →
          (∀ A ∈ K', ((K'.erase A).filter (fun B => (A ∩ B).Nonempty)).card ≤ D_cur - (j - t_done)) →
          cap_at (j + 1) < K'.card → K'.card ≤ cap_at j →
          ∃ M : Finset (Finset (Fin n)),
            ((M ⊆ K' ∧ ∀ _A₀ ∈ M, ∀ _B₀ ∈ M, _A₀ ≠ _B₀ → Disjoint _A₀ _B₀) ∧
             ∀ _A₀ ∈ K' \ M, ∃ _E₀ ∈ M, (_A₀ ∩ _E₀).Nonempty) ∧
            K'.card - M.card ≤ cap_at (j + 1)) →
      (∀ (K' : Finset (Finset (Fin n))),
        (∀ B ∈ K', B.card = r) →
        (∀ B₁ ∈ K', ∀ B₂ ∈ K', B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) →
        (∀ A ∈ K', ((K'.erase A).filter (fun B => (A ∩ B).Nonempty)).card ≤ D_cur - rem_steps) →
        K'.card ≤ cap_at (t_done + rem_steps) →
        ∃ col : {A // A ∈ K'} → Fin (n - (t_done + rem_steps)),
          ∀ A B : {A // A ∈ K'}, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B) →
      t_done + rem_steps ≤ n →
      ∃ col : {A // A ∈ K} → Fin (n - t_done),
        ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B := by
  intro rem_steps
  induction rem_steps with
  | zero =>
    intro t_done D_cur K hunif hlin hhit hcard _ hbase _
    simpa only [Nat.add_zero, Nat.sub_zero] using hbase K hunif hlin hhit hcard
  | succ rem ih =>
    intro t_done D_cur K hunif hlin hhit hcard hpeel hbase htn
    by_cases hle : K.card ≤ cap_at (t_done + 1)
    · obtain ⟨M, hMmax, _⟩ := MaximalPeelUPlus.exists_maximal_matching_superset K (K.card - (∅ : Finset (Finset (Fin n))).card) ∅ rfl
        ⟨empty_subset _, fun _ h => (notMem_empty _ h).elim⟩
      have hdrop : ∀ A ∈ K \ M, (((K \ M).erase A).filter (fun B => (A ∩ B).Nonempty)).card ≤ D_cur - 1 := fun A hA => by
        have h1 := MaximalPeelUPlus.maximal_matching_hit_drop hMmax hA
        have h2 := hhit A (sdiff_subset hA)
        omega
      have hcol_rest := ih (t_done + 1) (D_cur - 1) (K \ M)
        (fun B hB => hunif B (sdiff_subset hB))
        (fun B₁ h1 B₂ h2 => hlin B₁ (sdiff_subset h1) B₂ (sdiff_subset h2))
        hdrop ((card_le_card sdiff_subset).trans hle)
        (fun j hj1 hj2 K' hu hl hh hgt hle' => hpeel j (by omega) (by omega) K' hu hl
          (fun A hA => (hh A hA).trans (by omega)) hgt hle')
        (fun K' hu hl hh hc => by
          have hidx : t_done + 1 + rem = t_done + (rem + 1) := by omega
          rw [hidx] at hc ⊢
          exact hbase K' hu hl (fun A hA => (hh A hA).trans (by omega)) hc)
        (by omega)
      have hcol_up := MaximalPeelUPlus.isColorable_of_peel_matching hMmax.1 hcol_rest
      have hsub : n - (t_done + 1) + 1 = n - t_done := by omega
      rwa [hsub] at hcol_up
    · obtain ⟨M, hMmax, hnext⟩ := hpeel t_done le_rfl (by omega) K hunif hlin
        (by simpa only [Nat.sub_self, Nat.sub_zero] using hhit) (by omega) hcard
      have hdrop : ∀ A ∈ K \ M, (((K \ M).erase A).filter (fun B => (A ∩ B).Nonempty)).card ≤ D_cur - 1 := fun A hA => by
        have h1 := MaximalPeelUPlus.maximal_matching_hit_drop hMmax hA
        have h2 := hhit A (sdiff_subset hA)
        omega
      have hcard_next : (K \ M).card ≤ cap_at (t_done + 1) := by
        rw [card_sdiff_of_subset hMmax.1.1]; exact hnext
      have hcol_rest := ih (t_done + 1) (D_cur - 1) (K \ M)
        (fun B hB => hunif B (sdiff_subset hB))
        (fun B₁ h1 B₂ h2 => hlin B₁ (sdiff_subset h1) B₂ (sdiff_subset h2))
        hdrop hcard_next
        (fun j hj1 hj2 K' hu hl hh hgt hle' => hpeel j (by omega) (by omega) K' hu hl
          (fun A hA => (hh A hA).trans (by omega)) hgt hle')
        (fun K' hu hl hh hc => by
          have hidx : t_done + 1 + rem = t_done + (rem + 1) := by omega
          rw [hidx] at hc ⊢
          exact hbase K' hu hl (fun A hA => (hh A hA).trans (by omega)) hc)
        (by omega)
      have hcol_up := MaximalPeelUPlus.isColorable_of_peel_matching hMmax.1 hcol_rest
      have hsub : n - (t_done + 1) + 1 = n - t_done := by omega
      rwa [hsub] at hcol_up

/-- Helper: `card_filter_disjoint_eq` relating `(K.filter (Disjoint A ·)).card` and `hitCount K A`! -/
lemma card_disjoint_add_hitCount {n : ℕ} {K : Finset (Finset (Fin n))} {A : Finset (Fin n)} (hAK : A ∈ K)
    (hAne : A.Nonempty) :
    (K.filter (fun B => Disjoint A B)).card + ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card + 1 = K.card := by
  have hA_not : A ∉ K.filter (fun B => Disjoint A B) := fun h => by
    obtain ⟨x, hx⟩ := hAne; exact disjoint_left.mp (mem_filter.mp h).2 hx hx
  have heq : K.filter (fun B => Disjoint A B) = (K.erase A).filter (fun B => ¬ (A ∩ B).Nonempty) := by
    ext B; simp only [mem_filter, mem_erase, not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty]
    constructor
    · rintro ⟨hBK, hD⟩; exact ⟨⟨fun e => hA_not (mem_filter.mpr ⟨hAK, e ▸ hD⟩), hBK⟩, hD⟩
    · rintro ⟨⟨_, hBK⟩, hD⟩; exact ⟨hBK, hD⟩
  rw [heq]
  have hsplit := card_filter_add_card_filter_not (s := K.erase A) (p := fun B => (A ∩ B).Nonempty)
  rw [card_erase_of_mem hAK] at hsplit
  have hpos : 0 < K.card := card_pos.mpr ⟨A, hAK⟩
  omega

/-- **WAVE 7 BREAKTHROUGH COROLLARY (`uniform_r4_31_to_33_colorable`):**
ALL 4-uniform linear hypergraphs on `n ∈ {31, 32, 33}` (pushing `r = 4` from `n ≤ 30` to `n ≤ 33`!)
are unconditionally properly `n`-edge-colorable! -/
theorem uniform_r4_31_to_33_colorable {n : ℕ} (hn1 : 31 ≤ n) (hn2 : n ≤ 33)
    {K : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K, B.card = 4)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) :
    ∃ col : {A // A ∈ K} → Fin n, ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B := by
  have hcard0 := MaximalPeelUPlus.card_le_of_uniform_linear (by omega : 2 ≤ 4) hunif hlin
  have hhit0 : ∀ A ∈ K, ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card ≤ 36 := fun A hA => by
    have h1 := MaximalPeelUPlus.hitCount_le_uniform (by omega : 2 ≤ 4) hunif hlin hA
    have : (n - 4) / 3 ≤ 9 := by omega
    omega
  -- Helper for 4-matching when `K'` on `Fin n` (`n ∈ [31,33]`) has `72 ≤ K'.card` (or `70 ≤ K'.card` when `n = 31` -> wait: `70 ≤` on `n=31` is `73` and `77`, so `72 ≤ K'.card` suffices for ALL `n ∈ [31, 33]`!)
  have hm4_of_ge72 : ∀ (K' : Finset (Finset (Fin n))),
      (∀ B ∈ K', B.card = 4) → (∀ B₁ ∈ K', ∀ B₂ ∈ K', B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) →
      72 ≤ K'.card →
      ∃ M : Finset (Finset (Fin n)),
        ((M ⊆ K' ∧ ∀ _A₀ ∈ M, ∀ _B₀ ∈ M, _A₀ ≠ _B₀ → Disjoint _A₀ _B₀) ∧
         ∀ _A₀ ∈ K' \ M, ∃ _E₀ ∈ M, (_A₀ ∩ _E₀).Nonempty) ∧ 4 ≤ M.card := by
    intro K' hu hl hge72
    obtain ⟨A, hAK', m, hm1, hm2, _, hDrm, _, hstar⟩ :=
      exists_min_hitCount_star (by omega : 2 ≤ 4) (U := univ) (card_pos.mp (by omega))
        (fun _ _ => subset_univ _) hu hl
    have hm_le10 : m ≤ 10 := by rw [card_univ, Fintype.card_fin] at hm2; omega
    let K₁ := K'.filter (fun B => Disjoint A B)
    have hdisj1 := card_disjoint_add_hitCount hAK' (card_pos.mp (by rw [hu A hAK']; omega))
    have hK₁_ge38 : 38 ≤ K₁.card := by
      have hhit_le : ((K'.erase A).filter (fun B => (A ∩ B).Nonempty)).card + 39 ≤ K'.card := by
        interval_cases m <;> omega
      dsimp only [K₁]; omega
    obtain ⟨A₂, hA₂K₁, m₂, hm₂1, hm₂2, _, hD₂rm, _, hstar₂⟩ :=
      exists_min_hitCount_star (by omega : 2 ≤ 4) (U := univ \ A) (card_pos.mp (by omega))
        (fun B hB x hx => mem_sdiff.mpr ⟨mem_univ x, fun hxA => disjoint_left.mp (mem_filter.mp hB).2 hxA hx⟩)
        (fun B hB => hu B (mem_filter.mp hB).1)
        (fun B₁ h1 B₂ h2 => hl B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1)
    have hU₁_card : (univ \ A).card = n - 4 := by
      rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hu A hAK']
    have hm₂_le9 : m₂ ≤ 9 := by rw [hU₁_card] at hm₂2; omega
    have hdisj2 := card_disjoint_add_hitCount hA₂K₁ (card_pos.mp (by rw [hu A₂ (mem_filter.mp hA₂K₁).1]; omega))
    dsimp only [K₁] at hK₁_ge38
    have hK₂_gt13 : 13 < ((K'.filter (fun B => Disjoint A B)).filter (fun B => Disjoint A₂ B)).card := by
      have h2_le : (((K'.filter (fun B => Disjoint A B)).erase A₂).filter (fun B => (A₂ ∩ B).Nonempty)).card + 14 < (K'.filter (fun B => Disjoint A B)).card := by
        interval_cases m₂ <;> omega
      omega
    exact exists_maximal_m4_of_two_steps (by omega) hu hl hAK' (mem_filter.mp hA₂K₁).1
      (mem_filter.mp hA₂K₁).2 (by change max ((n - 2 * 4 - 1) / 3) 13 < _; omega)
  -- Helper for 3-matching when `K'` on `Fin n` (`n ∈ [31,33]`) has `38 ≤ K'.card`!
  have hm3_of_ge38 : ∀ (K' : Finset (Finset (Fin n))),
      (∀ B ∈ K', B.card = 4) → (∀ B₁ ∈ K', ∀ B₂ ∈ K', B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) →
      38 ≤ K'.card →
      ∃ M : Finset (Finset (Fin n)),
        ((M ⊆ K' ∧ ∀ _A₀ ∈ M, ∀ _B₀ ∈ M, _A₀ ≠ _B₀ → Disjoint _A₀ _B₀) ∧
         ∀ _A₀ ∈ K' \ M, ∃ _E₀ ∈ M, (_A₀ ∩ _E₀).Nonempty) ∧ 3 ≤ M.card := by
    intro K' hu hl hge38
    obtain ⟨A, hAK', m, hm1, hm2, _, hDrm, _, hstar⟩ :=
      exists_min_hitCount_star (by omega : 2 ≤ 4) (U := univ) (card_pos.mp (by omega))
        (fun _ _ => subset_univ _) hu hl
    have hm_le10 : m ≤ 10 := by rw [card_univ, Fintype.card_fin] at hm2; omega
    have hdisj1 := card_disjoint_add_hitCount hAK' (card_pos.mp (by rw [hu A hAK']; omega))
    have hK₁_gt13 : 13 < (K'.filter (fun B => Disjoint A B)).card := by
      have : ((K'.erase A).filter (fun B => (A ∩ B).Nonempty)).card + 14 < K'.card := by
        interval_cases m <;> omega
      omega
    exact exists_maximal_m3_of_disj (by omega) hu hl hAK' (by change max ((n - 4 - 1) / 3) 13 < _; omega)
  -- Run `peel_maximal_steps` with `T = 13` steps (`n = 31`: `[4,4,3×11]`; `n = 32,33`: `[4,4,4,3×10]`)!
  have hbase_13 : ∀ (K' : Finset (Finset (Fin n))),
      (∀ B ∈ K', B.card = 4) → (∀ B₁ ∈ K', ∀ B₂ ∈ K', B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) →
      (∀ A ∈ K', ((K'.erase A).filter (fun B => (A ∩ B).Nonempty)).card ≤ 36 - 13) →
      K'.card ≤ 2 * (n - 13) →
      ∃ col : {A // A ∈ K'} → Fin (n - 13),
        ∀ A B : {A // A ∈ K'}, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B := by
    intro K' hu hl hh hc
    refine MaximalPeelUPlus.pair_color_of_hit_drop (by omega : 3 ≤ 4) hu hl hc hh
      (by change max ((n - 1) / 3) 13 < n - 13; omega)
      (by omega) (Or.inl (by omega)) ?_
    intro qb dm hq hd hprod
    have : qb ≤ 5 := by nlinarith
    have : dm ≤ 8 := by nlinarith
    omega
  interval_cases n
  · -- n = 31 (`K.card ≤ 77`, plan `[4, 4, 3×11]`, end `77 - 41 = 36 = 2 * 18`!)
    have hK77 : K.card ≤ 77 := by norm_num at hcard0; exact hcard0
    let cap_at : ℕ → ℕ := fun j => if j < 2 then 77 - 4 * j else 69 - 3 * (j - 2)
    have hres := peel_maximal_steps (n := 31) (r := 4) cap_at 13 0 36 K hunif hlin hhit0
      (by simpa [cap_at] using hK77)
      (fun j _ hj K' hu hl _ hgt hle' => by
        dsimp only [cap_at] at hgt hle'
        by_cases hge72 : 72 ≤ K'.card
        · obtain ⟨M, hM, hM4⟩ := hm4_of_ge72 K' hu hl hge72
          exact ⟨M, hM, by dsimp only [cap_at]; split_ifs at hgt hle' ⊢ <;> omega⟩
        · by_cases hge38 : 38 ≤ K'.card
          · obtain ⟨M, hM, hM3⟩ := hm3_of_ge38 K' hu hl hge38
            exact ⟨M, hM, by dsimp only [cap_at]; split_ifs at hgt hle' ⊢ <;> omega⟩
          · have hK'ne : K'.Nonempty := card_pos.mp (by split_ifs at hgt <;> omega)
            obtain ⟨A, hAK'⟩ := hK'ne
            obtain ⟨M, hMmax, hsub⟩ := MaximalPeelUPlus.exists_maximal_matching_superset K' (K'.card - 1) {A}
              (by rw [card_singleton]) ⟨singleton_subset_iff.mpr hAK', fun x hx y hy hne => (hne (by rw [mem_singleton.mp hx, mem_singleton.mp hy])).elim⟩
            have hM1 : 1 ≤ M.card := card_pos.mpr ⟨A, hsub (mem_singleton_self A)⟩
            exact ⟨M, hMmax, by dsimp only [cap_at]; split_ifs at hgt hle' ⊢ <;> omega⟩)
      (fun K' hu hl hh hc => hbase_13 K' hu hl hh (by dsimp only [cap_at] at hc; norm_num at hc ⊢; omega))
      (by omega)
    simpa using hres
  · -- n = 32 (`K.card ≤ 80`, plan `[4, 4, 4, 3×10]`, end `80 - 42 = 38 = 2 * 19`!)
    have hK80 : K.card ≤ 80 := by norm_num at hcard0; exact hcard0
    let cap_at : ℕ → ℕ := fun j => if j < 3 then 80 - 4 * j else 68 - 3 * (j - 3)
    have hres := peel_maximal_steps (n := 32) (r := 4) cap_at 13 0 36 K hunif hlin hhit0
      (by simpa [cap_at] using hK80)
      (fun j _ hj K' hu hl _ hgt hle' => by
        dsimp only [cap_at] at hgt hle'
        by_cases hge72 : 72 ≤ K'.card
        · obtain ⟨M, hM, hM4⟩ := hm4_of_ge72 K' hu hl hge72
          exact ⟨M, hM, by dsimp only [cap_at]; split_ifs at hgt hle' ⊢ <;> omega⟩
        · have hge38 : 38 ≤ K'.card := by split_ifs at hgt <;> omega
          obtain ⟨M, hM, hM3⟩ := hm3_of_ge38 K' hu hl hge38
          exact ⟨M, hM, by dsimp only [cap_at]; split_ifs at hgt hle' ⊢ <;> omega⟩)
      (fun K' hu hl hh hc => hbase_13 K' hu hl hh (by dsimp only [cap_at] at hc; norm_num at hc ⊢; omega))
      (by omega)
    simpa using hres
  · -- n = 33 (`K.card ≤ 82`, plan `[4, 4, 4, 3×10]`, end `82 - 42 = 40 = 2 * 20`!)
    have hK82 : K.card ≤ 82 := by norm_num at hcard0; exact hcard0
    let cap_at : ℕ → ℕ := fun j => if j < 3 then 82 - 4 * j else 70 - 3 * (j - 3)
    have hres := peel_maximal_steps (n := 33) (r := 4) cap_at 13 0 36 K hunif hlin hhit0
      (by simpa [cap_at] using hK82)
      (fun j _ hj K' hu hl _ hgt hle' => by
        dsimp only [cap_at] at hgt hle'
        by_cases hge72 : 72 ≤ K'.card
        · obtain ⟨M, hM, hM4⟩ := hm4_of_ge72 K' hu hl hge72
          exact ⟨M, hM, by dsimp only [cap_at]; split_ifs at hgt hle' ⊢ <;> omega⟩
        · have hge38 : 38 ≤ K'.card := by split_ifs at hgt <;> omega
          obtain ⟨M, hM, hM3⟩ := hm3_of_ge38 K' hu hl hge38
          exact ⟨M, hM, by dsimp only [cap_at]; split_ifs at hgt hle' ⊢ <;> omega⟩)
      (fun K' hu hl hh hc => hbase_13 K' hu hl hh (by dsimp only [cap_at] at hc; norm_num at hc ⊢; omega))
      (by omega)
    simpa using hres


/-! ## Section 3: `r = 3, n = 17` Parity Cap, `f_2(m) ≤ 19` (`m ≤ 15`), and `r = 3, n ∈ {17, 18}` Closure -/

/-- **Simple-Graph Parity Cap (`card_le_44_of_r3_n17`):**
Every 3-uniform linear hypergraph `K` on `Fin 17` has `K.card ≤ 44` (`45` is impossible:
`3 * 45 = 135 = 17 * 8 - 1` with every `deg ≤ 8` forces one vertex `v₀` of degree `7`
and 16 vertices of degree `8`; `v₀` misses some neighbor `w ≠ v₀`, contradicting `deg w = 8`). -/
theorem card_le_44_of_r3_n17 {K : Finset (Finset (Fin 17))}
    (hunif : ∀ B ∈ K, B.card = 3)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) :
    K.card ≤ 44 := by
  have hbi : ∀ v : Fin 17,
      ((K.filter (fun B => v ∈ B)).biUnion (fun B => B.erase v)).card =
      2 * (K.filter (fun B => v ∈ B)).card := by
    intro v
    have hpw : ((K.filter (fun B => v ∈ B)) : Set (Finset (Fin 17))).PairwiseDisjoint (fun B => B.erase v) := by
      intro B₁ h1 B₂ h2 hne
      refine disjoint_left.mpr fun w hw1 hw2 => ?_
      have hsub : ({v, w} : Finset (Fin 17)) ⊆ B₁ ∩ B₂ :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
      have hle := (card_le_card hsub).trans (hlin B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1 hne)
      rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
    rw [card_biUnion hpw]
    calc ∑ B ∈ K.filter (fun B => v ∈ B), (B.erase v).card
        = ∑ _B ∈ K.filter (fun B => v ∈ B), 2 :=
          sum_congr rfl fun B hB => by rw [card_erase_of_mem (mem_filter.mp hB).2, hunif B (mem_filter.mp hB).1]
      _ = 2 * (K.filter (fun B => v ∈ B)).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsub : ∀ v : Fin 17, (K.filter (fun B => v ∈ B)).biUnion (fun B => B.erase v) ⊆ univ.erase v := by
    intro v w hw
    obtain ⟨_, _, hw'⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨(mem_erase.mp hw').1, mem_univ w⟩
  have hdeg_le8 : ∀ v : Fin 17, (K.filter (fun B => v ∈ B)).card ≤ 8 := by
    intro v
    have h1 := card_le_card (hsub v)
    rw [hbi v, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at h1
    omega
  have hsum_deg : ∑ v : Fin 17, (K.filter (fun B => v ∈ B)).card = 3 * K.card := by
    calc ∑ v : Fin 17, (K.filter (fun B => v ∈ B)).card
        = ∑ v : Fin 17, ∑ B ∈ K, if v ∈ B then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
      _ = ∑ B ∈ K, ∑ v : Fin 17, if v ∈ B then 1 else 0 := sum_comm
      _ = ∑ B ∈ K, B.card := sum_congr rfl fun B _ => by rw [← card_filter]; simp
      _ = ∑ _B ∈ K, 3 := sum_congr rfl hunif
      _ = 3 * K.card := by rw [sum_const, smul_eq_mul, mul_comm]
  by_contra hgt
  push Not at hgt
  have hsum_add : (∑ v : Fin 17, (8 - (K.filter (fun B => v ∈ B)).card)) +
      (∑ v : Fin 17, (K.filter (fun B => v ∈ B)).card) = 136 := by
    rw [← sum_add_distrib]
    calc ∑ v : Fin 17, ((8 - (K.filter (fun B => v ∈ B)).card) + (K.filter (fun B => v ∈ B)).card)
        = ∑ _v : Fin 17, 8 := sum_congr rfl fun v _ => by have := hdeg_le8 v; omega
      _ = 136 := by simp
  have hdef_eq1 : ∑ v : Fin 17, (8 - (K.filter (fun B => v ∈ B)).card) = 1 := by omega
  have hex_v0 : ∃ v₀ : Fin 17, 8 - (K.filter (fun B => v₀ ∈ B)).card ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ v : Fin 17, (8 - (K.filter (fun B => v ∈ B)).card) = 0 := sum_eq_zero fun v _ => hall v
    omega
  obtain ⟨v₀, hv₀_ne⟩ := hex_v0
  have hsplit := add_sum_erase (univ : Finset (Fin 17)) (fun v => 8 - (K.filter (fun B => v ∈ B)).card) (mem_univ v₀)
  rw [hdef_eq1] at hsplit
  have hdeg_v0 : (K.filter (fun B => v₀ ∈ B)).card = 7 := by have := hdeg_le8 v₀; omega
  have hrest_zero : ∑ v ∈ univ.erase v₀, (8 - (K.filter (fun B => v ∈ B)).card) = 0 := by omega
  have hdeg_other : ∀ w : Fin 17, w ≠ v₀ → (K.filter (fun B => w ∈ B)).card = 8 := by
    intro w hw
    have h0 := (sum_eq_zero_iff.mp hrest_zero) w (mem_erase.mpr ⟨hw, mem_univ w⟩)
    have hle := hdeg_le8 w; omega
  have hlt : ((K.filter (fun B => v₀ ∈ B)).biUnion (fun B => B.erase v₀)).card < (univ.erase v₀).card := by
    rw [hbi v₀, hdeg_v0, card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]; omega
  obtain ⟨w, hw_er, hw_not⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hw_ne : w ≠ v₀ := (mem_erase.mp hw_er).1
  have hfull_w : (K.filter (fun B => w ∈ B)).biUnion (fun B => B.erase w) = univ.erase w := by
    refine eq_of_subset_of_card_le (hsub w) ?_
    rw [hbi w, hdeg_other w hw_ne, card_erase_of_mem (mem_univ w), card_univ, Fintype.card_fin]
  have hv₀_in : v₀ ∈ (K.filter (fun B => w ∈ B)).biUnion (fun B => B.erase w) := by
    rw [hfull_w]; exact mem_erase.mpr ⟨hw_ne.symm, mem_univ v₀⟩
  obtain ⟨B, hBw, hv₀B⟩ := mem_biUnion.mp hv₀_in
  exact hw_not (mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨(mem_filter.mp hBw).1, (mem_erase.mp hv₀B).2⟩,
    mem_erase.mpr ⟨hw_ne, (mem_filter.mp hBw).2⟩⟩)

/-- Helper 1 for `nu_le_2_r3_card_le_19`: cross-family `TBC` between disjoint 3-sets `B, C`. -/
private lemma r3_cross_bounds {n : ℕ} {B C : Finset (Fin n)} {TBC : Finset (Finset (Fin n))}
    (hBc : B.card = 3) (hCc : C.card = 3) (hBC : Disjoint B C)
    (hlin : ∀ Z₁ ∈ TBC, ∀ Z₂ ∈ TBC, Z₁ ≠ Z₂ → (Z₁ ∩ Z₂).card ≤ 1)
    (hZBC : ∀ Z ∈ TBC, (Z ∩ B).Nonempty ∧ (Z ∩ C).Nonempty) :
    TBC.card ≤ 9 ∧
    (∀ w : Fin n, w ∉ B → (TBC.filter (fun Z => w ∈ Z)).card ≤ 3) ∧
    (∀ vB ∈ B, ∀ vC ∈ C, TBC.card ≤ (TBC.filter (fun Z => vB ∈ Z)).card + (TBC.filter (fun Z => vC ∈ Z)).card + 4) ∧
    (∀ vC ∈ C, TBC.card ≤ (TBC.filter (fun Z => vC ∈ Z)).card + 6) := by
  have hex : ∀ Z : {Z // Z ∈ TBC}, ∃ p : Fin n × Fin n, p.1 ∈ Z.1 ∩ B ∧ p.2 ∈ Z.1 ∩ C := fun Z => by
    obtain ⟨b, hb⟩ := (hZBC Z.1 Z.2).1
    obtain ⟨c, hc⟩ := (hZBC Z.1 Z.2).2
    exact ⟨(b, c), hb, hc⟩
  choose f hfb hfc using hex
  have hfinj : ∀ Z₁ Z₂ : {Z // Z ∈ TBC}, f Z₁ = f Z₂ → Z₁ = Z₂ := by
    intro Z₁ Z₂ heq
    by_contra hne
    have hne' : Z₁.1 ≠ Z₂.1 := fun e => hne (Subtype.ext e)
    have hbc_ne : (f Z₁).1 ≠ (f Z₁).2 := fun e =>
      disjoint_left.mp hBC (mem_inter.mp (hfb Z₁)).2 (e ▸ (mem_inter.mp (hfc Z₁)).2)
    have hsub : ({(f Z₁).1, (f Z₁).2} : Finset (Fin n)) ⊆ Z₁.1 ∩ Z₂.1 :=
      insert_subset (mem_inter.mpr ⟨(mem_inter.mp (hfb Z₁)).1, heq ▸ (mem_inter.mp (hfb Z₂)).1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (hfc Z₁)).1, heq ▸ (mem_inter.mp (hfc Z₂)).1⟩))
    have hle := (card_le_card hsub).trans (hlin Z₁.1 Z₁.2 Z₂.1 Z₂.2 hne')
    rw [card_pair hbc_ne] at hle; omega
  have hcard9 : TBC.card ≤ 9 := by
    have h1 : (univ.image f).card = TBC.card := by
      rw [card_image_of_injective _ (fun _ _ h => hfinj _ _ h), card_univ, Fintype.card_coe]
    have hsub : univ.image f ⊆ B ×ˢ C := by
      intro p hp; obtain ⟨Z, _, rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨(mem_inter.mp (hfb Z)).2, (mem_inter.mp (hfc Z)).2⟩
    have h2 := card_le_card hsub
    rw [h1, card_product, hBc, hCc] at h2; exact h2
  have hdegW : ∀ w : Fin n, w ∉ B → (TBC.filter (fun Z => w ∈ Z)).card ≤ 3 := by
    intro w hwB
    let S : Finset {Z // Z ∈ TBC} := univ.filter (fun Z => w ∈ Z.1)
    have hSc : S.card = (TBC.filter (fun Z => w ∈ Z)).card := by
      refine card_bij (fun Z _ => Z.1) (fun Z hZ => mem_filter.mpr ⟨Z.2, (mem_filter.mp hZ).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun Z hZ => ⟨⟨Z, (mem_filter.mp hZ).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hZ).2⟩, rfl⟩)
    rw [← hSc]
    have hinj : Set.InjOn (fun Z : {Z // Z ∈ TBC} => (f Z).1) (S : Set {Z // Z ∈ TBC}) := by
      intro Z₁ h1 Z₂ h2 heq
      dsimp only at heq
      by_contra hne
      have hwb_ne : w ≠ (f Z₁).1 := fun e => hwB (e ▸ (mem_inter.mp (hfb Z₁)).2)
      have hsub : ({w, (f Z₁).1} : Finset (Fin n)) ⊆ Z₁.1 ∩ Z₂.1 :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (hfb Z₁)).1, heq ▸ (mem_inter.mp (hfb Z₂)).1⟩))
      have hle := (card_le_card hsub).trans (hlin Z₁.1 Z₁.2 Z₂.1 Z₂.2 (fun e => hne (Subtype.ext e)))
      rw [card_pair hwb_ne] at hle; omega
    have hsub : S.image (fun Z => (f Z).1) ⊆ B := by
      intro b hb; obtain ⟨Z, _, rfl⟩ := mem_image.mp hb; exact (mem_inter.mp (hfb Z)).2
    calc S.card = (S.image (fun Z => (f Z).1)).card := (card_image_of_injOn hinj).symm
      _ ≤ B.card := card_le_card hsub
      _ = 3 := hBc
  have hcov4 : ∀ vB ∈ B, ∀ vC ∈ C,
      TBC.card ≤ (TBC.filter (fun Z => vB ∈ Z)).card + (TBC.filter (fun Z => vC ∈ Z)).card + 4 := by
    intro vB hvB vC hvC
    let Srem : Finset {Z // Z ∈ TBC} := univ.filter (fun Z => vB ∉ Z.1 ∧ vC ∉ Z.1)
    have hrem_le4 : Srem.card ≤ 4 := by
      have hsub : Srem.image f ⊆ (B.erase vB) ×ˢ (C.erase vC) := by
        intro p hp; obtain ⟨Z, hZS, rfl⟩ := mem_image.mp hp
        have h1 := (mem_filter.mp hZS).2
        exact mem_product.mpr ⟨mem_erase.mpr ⟨fun e => h1.1 (e ▸ (mem_inter.mp (hfb Z)).1), (mem_inter.mp (hfb Z)).2⟩,
          mem_erase.mpr ⟨fun e => h1.2 (e ▸ (mem_inter.mp (hfc Z)).1), (mem_inter.mp (hfc Z)).2⟩⟩
      calc Srem.card = (Srem.image f).card := (card_image_of_injOn (fun _ _ _ _ h => hfinj _ _ h)).symm
        _ ≤ ((B.erase vB) ×ˢ (C.erase vC)).card := card_le_card hsub
        _ = 4 := by rw [card_product, card_erase_of_mem hvB, card_erase_of_mem hvC, hBc, hCc]
    have hrem_eq : Srem.card = (TBC.filter (fun Z => vB ∉ Z ∧ vC ∉ Z)).card := by
      refine card_bij (fun Z _ => Z.1) (fun Z hZ => mem_filter.mpr ⟨Z.2, (mem_filter.mp hZ).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun Z hZ => ⟨⟨Z, (mem_filter.mp hZ).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hZ).2⟩, rfl⟩)
    have hcov : TBC ⊆ (TBC.filter (fun Z => vB ∈ Z)) ∪ (TBC.filter (fun Z => vC ∈ Z)) ∪
        (TBC.filter (fun Z => vB ∉ Z ∧ vC ∉ Z)) := by
      intro Z hZ
      by_cases h1 : vB ∈ Z
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hZ, h1⟩))
      · by_cases h2 : vC ∈ Z
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hZ, h2⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hZ, h1, h2⟩)
    have hle := (card_le_card hcov).trans (card_union_le _ _)
    have hle2 := card_union_le (TBC.filter (fun Z => vB ∈ Z)) (TBC.filter (fun Z => vC ∈ Z))
    omega
  have hcov6 : ∀ vC ∈ C, TBC.card ≤ (TBC.filter (fun Z => vC ∈ Z)).card + 6 := by
    intro vC hvC
    let Srem : Finset {Z // Z ∈ TBC} := univ.filter (fun Z => vC ∉ Z.1)
    have hrem_le6 : Srem.card ≤ 6 := by
      have hsub : Srem.image f ⊆ B ×ˢ (C.erase vC) := by
        intro p hp; obtain ⟨Z, hZS, rfl⟩ := mem_image.mp hp
        exact mem_product.mpr ⟨(mem_inter.mp (hfb Z)).2,
          mem_erase.mpr ⟨fun e => (mem_filter.mp hZS).2 (e ▸ (mem_inter.mp (hfc Z)).1), (mem_inter.mp (hfc Z)).2⟩⟩
      calc Srem.card = (Srem.image f).card := (card_image_of_injOn (fun _ _ _ _ h => hfinj _ _ h)).symm
        _ ≤ (B ×ˢ (C.erase vC)).card := card_le_card hsub
        _ = 6 := by rw [card_product, card_erase_of_mem hvC, hBc, hCc]
    have hrem_eq : Srem.card = (TBC.filter (fun Z => vC ∉ Z)).card := by
      refine card_bij (fun Z _ => Z.1) (fun Z hZ => mem_filter.mpr ⟨Z.2, (mem_filter.mp hZ).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun Z hZ => ⟨⟨Z, (mem_filter.mp hZ).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hZ).2⟩, rfl⟩)
    have hsp := card_filter_add_card_filter_not (s := TBC) (p := fun Z => vC ∈ Z)
    omega
  exact ⟨hcard9, hdegW, hcov4, hcov6⟩

/-- Helper 2 for `nu_le_2_r3_card_le_19`: star packing at a single vertex `vB ∈ B` inside `W` (and `W \ F`). -/
private lemma r3_star_pack {n : ℕ} {B C W : Finset (Fin n)} {vB : Fin n}
    {TB TBC : Finset (Finset (Fin n))}
    (hvB : vB ∈ B) (hBC : Disjoint B C) (hBW : Disjoint B W) (hCW : Disjoint C W)
    (hTB_star : ∀ X ∈ TB, vB ∈ X ∧ X.card = 3 ∧ (X ∩ B).card = 1 ∧ X ⊆ B ∪ W)
    (hTBC_prop : ∀ Z ∈ TBC, Z.card = 3 ∧ (Z ∩ B).card = 1 ∧ (Z ∩ C).card = 1 ∧ Z ⊆ B ∪ C ∪ W)
    (hlin : ∀ E₁ ∈ TB ∪ TBC, ∀ E₂ ∈ TB ∪ TBC, E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1) :
    2 * TB.card + (TBC.filter (fun Z => vB ∈ Z)).card ≤ W.card ∧
    (∀ F : Finset (Fin n), F ⊆ W →
      (∀ X ∈ TB, (X ∩ (W \ F)).Nonempty) →
      (∀ Z ∈ TBC, Disjoint Z F) →
      TB.card + (TBC.filter (fun Z => vB ∈ Z)).card ≤ (W \ F).card) := by
  have hdisj_TB_TBC : Disjoint TB TBC := by
    refine disjoint_left.mpr fun X hX hZ => ?_
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [(hTBC_prop X hZ).2.2.1]; omega)
    have hxC := (mem_inter.mp hx).2
    rcases mem_union.mp ((hTB_star X hX).2.2.2 (mem_inter.mp hx).1) with hxB | hxW
    · exact disjoint_left.mp hBC hxB hxC
    · exact disjoint_left.mp hCW hxC hxW
  let S := TB ∪ (TBC.filter (fun Z => vB ∈ Z))
  have hS_disj : Disjoint TB (TBC.filter (fun Z => vB ∈ Z)) :=
    disjoint_of_subset_right (filter_subset _ _) hdisj_TB_TBC
  have hS_vB : ∀ E ∈ S, vB ∈ E := fun E hE => by
    rcases mem_union.mp hE with h1 | h2
    · exact (hTB_star E h1).1
    · exact (mem_filter.mp h2).2
  have hS_sub : S ⊆ TB ∪ TBC := union_subset_union_right (filter_subset _ _)
  have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun E => E ∩ W) := by
    intro E₁ h1 E₂ h2 hne
    refine disjoint_left.mpr fun w hw1 hw2 => ?_
    have hvne : vB ≠ w := fun e => disjoint_left.mp hBW hvB (e ▸ (mem_inter.mp hw1).2)
    have hsub : ({vB, w} : Finset (Fin n)) ⊆ E₁ ∩ E₂ :=
      insert_subset (mem_inter.mpr ⟨hS_vB E₁ h1, hS_vB E₂ h2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hw1).1, (mem_inter.mp hw2).1⟩))
    have hle := (card_le_card hsub).trans (hlin E₁ (hS_sub h1) E₂ (hS_sub h2) hne)
    rw [card_pair hvne] at hle; omega
  have hXW2 : ∀ X ∈ TB, (X ∩ W).card = 2 := by
    intro X hX
    obtain ⟨_, hXc, hXBc, hXsub⟩ := hTB_star X hX
    have heq : X ∩ W = X \ (X ∩ B) := by
      ext w; simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨hwX, hwW⟩; exact ⟨hwX, fun h => disjoint_left.mp hBW h.2 hwW⟩
      · rintro ⟨hwX, hnot⟩
        rcases mem_union.mp (hXsub hwX) with hwB | hwW
        · exact (hnot ⟨hwX, hwB⟩).elim
        · exact ⟨hwX, hwW⟩
    rw [heq, card_sdiff_of_subset inter_subset_left, hXc, hXBc]
  have hZW1 : ∀ Z ∈ TBC, (Z ∩ W).card = 1 := by
    intro Z hZ
    obtain ⟨hZc, hZBc, hZCc, hZsub⟩ := hTBC_prop Z hZ
    have hdBC : Disjoint (Z ∩ B) (Z ∩ C) :=
      disjoint_left.mpr fun x h1 h2 => disjoint_left.mp hBC (mem_inter.mp h1).2 (mem_inter.mp h2).2
    have heq : Z ∩ W = Z \ ((Z ∩ B) ∪ (Z ∩ C)) := by
      ext w; simp only [mem_inter, mem_sdiff, mem_union]
      constructor
      · rintro ⟨hwZ, hwW⟩
        refine ⟨hwZ, ?_⟩
        rintro (⟨_, hwB⟩ | ⟨_, hwC⟩)
        · exact disjoint_left.mp hBW hwB hwW
        · exact disjoint_left.mp hCW hwC hwW
      · rintro ⟨hwZ, hnot⟩
        rcases mem_union.mp (hZsub hwZ) with hBC' | hwW
        · rcases mem_union.mp hBC' with hwB | hwC
          · exact (hnot (Or.inl ⟨hwZ, hwB⟩)).elim
          · exact (hnot (Or.inr ⟨hwZ, hwC⟩)).elim
        · exact ⟨hwZ, hwW⟩
    rw [heq, card_sdiff_of_subset (union_subset inter_subset_left inter_subset_left),
      card_union_of_disjoint hdBC, hZc, hZBc, hZCc]
  refine ⟨?_, ?_⟩
  · have hsum : ∑ E ∈ S, (E ∩ W).card = 2 * TB.card + (TBC.filter (fun Z => vB ∈ Z)).card := by
      rw [sum_union hS_disj]
      have h1 : ∑ X ∈ TB, (X ∩ W).card = 2 * TB.card := by
        rw [sum_congr rfl hXW2, sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ Z ∈ TBC.filter (fun Z => vB ∈ Z), (Z ∩ W).card = (TBC.filter (fun Z => vB ∈ Z)).card := by
        rw [sum_congr rfl fun Z hZ => hZW1 Z (mem_filter.mp hZ).1, sum_const, smul_eq_mul, mul_one]
      omega
    have hsub : S.biUnion (fun E => E ∩ W) ⊆ W := by
      intro w hw; obtain ⟨_, _, hw'⟩ := mem_biUnion.mp hw; exact (mem_inter.mp hw').2
    rw [← hsum, ← card_biUnion hpw]
    exact card_le_card hsub
  · intro F _ hXWF hZdisjF
    have hpwF : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun E => E ∩ (W \ F)) := fun E₁ h1 E₂ h2 hne =>
      (hpw h1 h2 hne).mono (inter_subset_inter_left sdiff_subset) (inter_subset_inter_left sdiff_subset)
    have hge1 : ∀ E ∈ S, 1 ≤ (E ∩ (W \ F)).card := by
      intro E hE
      rcases mem_union.mp hE with hX | hZ
      · exact card_pos.mpr (hXWF E hX)
      · have hZ' := (mem_filter.mp hZ).1
        have heq : E ∩ (W \ F) = E ∩ W := by
          ext w; simp only [mem_inter, mem_sdiff]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hF => disjoint_left.mp (hZdisjF E hZ') h1 hF⟩⟩
        rw [heq, hZW1 E hZ']
    have hsub : S.biUnion (fun E => E ∩ (W \ F)) ⊆ W \ F := by
      intro w hw; obtain ⟨_, _, hw'⟩ := mem_biUnion.mp hw; exact (mem_inter.mp hw').2
    calc TB.card + (TBC.filter (fun Z => vB ∈ Z)).card
        = S.card := (card_union_of_disjoint hS_disj).symm
      _ = ∑ _E ∈ S, 1 := by simp
      _ ≤ ∑ E ∈ S, (E ∩ (W \ F)).card := sum_le_sum hge1
      _ = (S.biUnion (fun E => E ∩ (W \ F))).card := (card_biUnion hpwF).symm
      _ ≤ (W \ F).card := card_le_card hsub

/-- Helper 3 for `nu_le_2_r3_card_le_19`: structure of a non-star intersecting 3-uniform family `TB`
hitting 3-set `B` in 1 vertex and `W` in 2 vertices. -/
private lemma r3_nonstar_props {n : ℕ} {B C W : Finset (Fin n)}
    {TB TC TBC : Finset (Finset (Fin n))}
    (hBc : B.card = 3) (hBC : Disjoint B C) (hBW : Disjoint B W) (hCW : Disjoint C W)
    (hTB_prop : ∀ X ∈ TB, X.card = 3 ∧ (X ∩ B).card = 1 ∧ X ⊆ B ∪ W)
    (hTC_prop : ∀ Y ∈ TC, Y.card = 3 ∧ (Y ∩ C).card = 1 ∧ Y ⊆ C ∪ W)
    (hTBC_prop : ∀ Z ∈ TBC, Z.card = 3 ∧ (Z ∩ B).card = 1 ∧ (Z ∩ C).card = 1 ∧ Z ⊆ B ∪ C ∪ W)
    (hTB_int : ∀ X₁ ∈ TB, ∀ X₂ ∈ TB, (X₁ ∩ X₂).Nonempty)
    (hTB_nonstar : ¬ ∃ u ∈ B, ∀ X ∈ TB, u ∈ X)
    (hlin : ∀ E₁ ∈ TB ∪ TC ∪ TBC, ∀ E₂ ∈ TB ∪ TC ∪ TBC, E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1)
    (hno3 : ¬ ∃ X ∈ TB, ∃ Y ∈ TC, ∃ Z ∈ TBC, Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z) :
    (∀ u ∈ B, (TB.filter (fun X => u ∈ X)).card ≤ 2) ∧ TB.card ≤ 6 ∧
    (5 ≤ TB.card → ∃ F : Finset (Fin n), F ⊆ W ∧ F.card = 4 ∧
      (∀ X ∈ TB, X ∩ W ⊆ F) ∧
      2 * TB.card + (TBC.filter (fun Z => (Z ∩ F).Nonempty)).card ≤ 12 ∧
      TB.card + (TC.filter (fun Y => Y ∩ W ⊆ F)).card ≤ 6 ∧
      (∀ Z ∈ TBC, Disjoint Z F → ∀ Y ∈ TC, ¬ (Y ∩ W ⊆ F) → (Y ∩ Z).Nonempty)) := by
  have hXW2 : ∀ X ∈ TB, (X ∩ W).card = 2 := by
    intro X hX; obtain ⟨hXc, hXBc, hXsub⟩ := hTB_prop X hX
    have heq : X ∩ W = X \ (X ∩ B) := by
      ext w; simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨hwX, hwW⟩; exact ⟨hwX, fun h => disjoint_left.mp hBW h.2 hwW⟩
      · rintro ⟨hwX, hnot⟩
        rcases mem_union.mp (hXsub hwX) with hwB | hwW
        · exact (hnot ⟨hwX, hwB⟩).elim
        · exact ⟨hwX, hwW⟩
    rw [heq, card_sdiff_of_subset inter_subset_left, hXc, hXBc]
  have hYW2 : ∀ Y ∈ TC, (Y ∩ W).card = 2 := by
    intro Y hY; obtain ⟨hYc, hYCc, hYsub⟩ := hTC_prop Y hY
    have heq : Y ∩ W = Y \ (Y ∩ C) := by
      ext w; simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨hwY, hwW⟩; exact ⟨hwY, fun h => disjoint_left.mp hCW h.2 hwW⟩
      · rintro ⟨hwY, hnot⟩
        rcases mem_union.mp (hYsub hwY) with hwC | hwW
        · exact (hnot ⟨hwY, hwC⟩).elim
        · exact ⟨hwY, hwW⟩
    rw [heq, card_sdiff_of_subset inter_subset_left, hYc, hYCc]
  have hZW1 : ∀ Z ∈ TBC, (Z ∩ W).card = 1 := by
    intro Z hZ; obtain ⟨hZc, hZBc, hZCc, hZsub⟩ := hTBC_prop Z hZ
    have hdBC : Disjoint (Z ∩ B) (Z ∩ C) :=
      disjoint_left.mpr fun x h1 h2 => disjoint_left.mp hBC (mem_inter.mp h1).2 (mem_inter.mp h2).2
    have heq : Z ∩ W = Z \ ((Z ∩ B) ∪ (Z ∩ C)) := by
      ext w; simp only [mem_inter, mem_sdiff, mem_union]
      constructor
      · rintro ⟨hwZ, hwW⟩
        refine ⟨hwZ, ?_⟩
        rintro (⟨_, hwB⟩ | ⟨_, hwC⟩)
        · exact disjoint_left.mp hBW hwB hwW
        · exact disjoint_left.mp hCW hwC hwW
      · rintro ⟨hwZ, hnot⟩
        rcases mem_union.mp (hZsub hwZ) with hBC' | hwW
        · rcases mem_union.mp hBC' with hwB | hwC
          · exact (hnot (Or.inl ⟨hwZ, hwB⟩)).elim
          · exact (hnot (Or.inr ⟨hwZ, hwC⟩)).elim
        · exact ⟨hwZ, hwW⟩
    rw [heq, card_sdiff_of_subset (union_subset inter_subset_left inter_subset_left),
      card_union_of_disjoint hdBC, hZc, hZBc, hZCc]
  have hTB_lin : ∀ X₁ ∈ TB, ∀ X₂ ∈ TB, X₁ ≠ X₂ → (X₁ ∩ X₂).card ≤ 1 := fun X₁ h1 X₂ h2 =>
    hlin X₁ (mem_union_left _ (mem_union_left _ h1)) X₂ (mem_union_left _ (mem_union_left _ h2))
  -- 1. Every `u ∈ B` has `deg_TB(u) ≤ 2`!
  have hdeg_le2 : ∀ u ∈ B, (TB.filter (fun X => u ∈ X)).card ≤ 2 := by
    intro u huB
    have hex_avoid : ∃ X' ∈ TB, u ∉ X' := by
      by_contra hall; push Not at hall; exact hTB_nonstar ⟨u, huB, hall⟩
    obtain ⟨X', hX'TB, huX'⟩ := hex_avoid
    let Su := TB.filter (fun X => u ∈ X)
    have hex_w : ∀ X : {X // X ∈ Su}, ∃ w ∈ X' ∩ W, w ∈ X.1 := fun X => by
      have hXTB := (mem_filter.mp X.2).1
      have huX := (mem_filter.mp X.2).2
      obtain ⟨w, hw⟩ := hTB_int X.1 hXTB X' hX'TB
      have hwX := (mem_inter.mp hw).1
      have hwX' := (mem_inter.mp hw).2
      rcases mem_union.mp ((hTB_prop X.1 hXTB).2.2 hwX) with hwB | hwW
      · have heq : w = u := card_le_one.mp (le_of_eq (hTB_prop X.1 hXTB).2.1) w (mem_inter.mpr ⟨hwX, hwB⟩)
          u (mem_inter.mpr ⟨huX, huB⟩)
        exact (huX' (heq ▸ hwX')).elim
      · exact ⟨w, mem_inter.mpr ⟨hwX', hwW⟩, hwX⟩
    choose fw hfwX'W hfwX using hex_w
    have hinj : Function.Injective fw := by
      intro X₁ X₂ heq
      by_contra hne
      have hne' : X₁.1 ≠ X₂.1 := fun e => hne (Subtype.ext e)
      have huw : u ≠ fw X₁ := fun e => disjoint_left.mp hBW huB (e ▸ (mem_inter.mp (hfwX'W X₁)).2)
      have hsub : ({u, fw X₁} : Finset (Fin n)) ⊆ X₁.1 ∩ X₂.1 :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp X₁.2).2, (mem_filter.mp X₂.2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hfwX X₁, heq ▸ hfwX X₂⟩))
      have hle := (card_le_card hsub).trans (hTB_lin X₁.1 (mem_filter.mp X₁.2).1 X₂.1 (mem_filter.mp X₂.2).1 hne')
      rw [card_pair huw] at hle; omega
    have hsub : univ.image fw ⊆ X' ∩ W := by
      intro w hw; obtain ⟨X, _, rfl⟩ := mem_image.mp hw; exact hfwX'W X
    calc Su.card = (univ.image fw).card := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
      _ ≤ (X' ∩ W).card := card_le_card hsub
      _ = 2 := hXW2 X' hX'TB
  -- 2. `TB.card = ∑ u ∈ B, deg_TB(u) ≤ 6`!
  have hTB_sum : TB.card = ∑ u ∈ B, (TB.filter (fun X => u ∈ X)).card := by
    have hpw : (B : Set (Fin n)).PairwiseDisjoint (fun u => TB.filter (fun X => u ∈ X)) := by
      intro u hu v hv huv
      refine disjoint_left.mpr fun X hXu hXv => huv ?_
      exact card_le_one.mp (le_of_eq (hTB_prop X (mem_filter.mp hXu).1).2.1)
        u (mem_inter.mpr ⟨(mem_filter.mp hXu).2, hu⟩) v (mem_inter.mpr ⟨(mem_filter.mp hXv).2, hv⟩)
    have hbiU : B.biUnion (fun u => TB.filter (fun X => u ∈ X)) = TB := by
      ext X; simp only [mem_biUnion, mem_filter]
      constructor
      · rintro ⟨_, _, hX, _⟩; exact hX
      · intro hX
        obtain ⟨u, hu⟩ := card_pos.mp (by rw [(hTB_prop X hX).2.1]; omega)
        exact ⟨u, (mem_inter.mp hu).2, hX, (mem_inter.mp hu).1⟩
    conv_lhs => rw [← hbiU]
    rw [card_biUnion hpw]
  have hTB_le6 : TB.card ≤ 6 := by
    rw [hTB_sum]
    calc ∑ u ∈ B, (TB.filter (fun X => u ∈ X)).card ≤ ∑ _u ∈ B, 2 := sum_le_sum hdeg_le2
      _ = 6 := by rw [sum_const, smul_eq_mul, hBc]
  refine ⟨hdeg_le2, hTB_le6, ?_⟩
  -- 3. `5 ≤ TB.card` structure (`F` of size 4)!
  intro hge5
  have hex_u0 : ∃ u₀ ∈ B, (TB.filter (fun X => u₀ ∈ X)).card = 2 := by
    by_contra hall
    push Not at hall
    have hle1 : ∀ u ∈ B, (TB.filter (fun X => u ∈ X)).card ≤ 1 := fun u hu => by
      have := hdeg_le2 u hu; have := hall u hu; omega
    have hle3 : TB.card ≤ 3 := by
      rw [hTB_sum]
      calc ∑ u ∈ B, (TB.filter (fun X => u ∈ X)).card ≤ ∑ _u ∈ B, 1 := sum_le_sum hle1
        _ = 3 := by rw [sum_const, smul_eq_mul, hBc]
    omega
  obtain ⟨u₀, hu₀B, hu₀_card2⟩ := hex_u0
  obtain ⟨X₁, X₂, hX12_ne, hSu0_eq⟩ := card_eq_two.mp hu₀_card2
  have hX1_mem : X₁ ∈ TB.filter (fun X => u₀ ∈ X) := by rw [hSu0_eq]; exact mem_insert_self _ _
  have hX2_mem : X₂ ∈ TB.filter (fun X => u₀ ∈ X) := by rw [hSu0_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hX1TB := (mem_filter.mp hX1_mem).1
  have hu0X1 := (mem_filter.mp hX1_mem).2
  have hX2TB := (mem_filter.mp hX2_mem).1
  have hu0X2 := (mem_filter.mp hX2_mem).2
  let F := (X₁ ∩ W) ∪ (X₂ ∩ W)
  have hFW : F ⊆ W := union_subset inter_subset_right inter_subset_right
  have hX12W_disj : Disjoint (X₁ ∩ W) (X₂ ∩ W) := by
    refine disjoint_left.mpr fun w hw1 hw2 => ?_
    have huw : u₀ ≠ w := fun e => disjoint_left.mp hBW hu₀B (e ▸ (mem_inter.mp hw1).2)
    have hsub : ({u₀, w} : Finset (Fin n)) ⊆ X₁ ∩ X₂ :=
      insert_subset (mem_inter.mpr ⟨hu0X1, hu0X2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hw1).1, (mem_inter.mp hw2).1⟩))
    have hle := (card_le_card hsub).trans (hTB_lin X₁ hX1TB X₂ hX2TB hX12_ne)
    rw [card_pair huw] at hle; omega
  have hFc : F.card = 4 := by
    rw [card_union_of_disjoint hX12W_disj, hXW2 X₁ hX1TB, hXW2 X₂ hX2TB]
  have hTB_in_F : ∀ X ∈ TB, X ∩ W ⊆ F := by
    intro X hX
    by_cases hu0X : u₀ ∈ X
    · have hXin : X ∈ ({X₁, X₂} : Finset (Finset (Fin n))) := by rw [← hSu0_eq]; exact mem_filter.mpr ⟨hX, hu0X⟩
      rcases mem_insert.mp hXin with rfl | hX2'
      · exact subset_union_left
      · rw [mem_singleton.mp hX2']; exact subset_union_right
    · obtain ⟨w₁, hw1⟩ := hTB_int X hX X₁ hX1TB
      obtain ⟨w₂, hw2⟩ := hTB_int X hX X₂ hX2TB
      have hw1W : w₁ ∈ X₁ ∩ W := by
        rcases mem_union.mp ((hTB_prop X₁ hX1TB).2.2 (mem_inter.mp hw1).2) with hwB | hwW
        · have heq : w₁ = u₀ := card_le_one.mp (le_of_eq (hTB_prop X₁ hX1TB).2.1)
            w₁ (mem_inter.mpr ⟨(mem_inter.mp hw1).2, hwB⟩) u₀ (mem_inter.mpr ⟨hu0X1, hu₀B⟩)
          exact (hu0X (heq ▸ (mem_inter.mp hw1).1)).elim
        · exact mem_inter.mpr ⟨(mem_inter.mp hw1).2, hwW⟩
      have hw2W : w₂ ∈ X₂ ∩ W := by
        rcases mem_union.mp ((hTB_prop X₂ hX2TB).2.2 (mem_inter.mp hw2).2) with hwB | hwW
        · have heq : w₂ = u₀ := card_le_one.mp (le_of_eq (hTB_prop X₂ hX2TB).2.1)
            w₂ (mem_inter.mpr ⟨(mem_inter.mp hw2).2, hwB⟩) u₀ (mem_inter.mpr ⟨hu0X2, hu₀B⟩)
          exact (hu0X (heq ▸ (mem_inter.mp hw2).1)).elim
        · exact mem_inter.mpr ⟨(mem_inter.mp hw2).2, hwW⟩
      have hw12_ne : w₁ ≠ w₂ := fun e => disjoint_left.mp hX12W_disj hw1W (e ▸ hw2W)
      have hsub2 : ({w₁, w₂} : Finset (Fin n)) ⊆ X ∩ W :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp hw1).1, (mem_inter.mp hw1W).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hw2).1, (mem_inter.mp hw2W).2⟩))
      have heq2 : ({w₁, w₂} : Finset (Fin n)) = X ∩ W :=
        eq_of_subset_of_card_le hsub2 (by rw [card_pair hw12_ne, hXW2 X hX])
      rw [← heq2]
      exact insert_subset (mem_union_left _ hw1W) (singleton_subset_iff.mpr (mem_union_right _ hw2W))
  -- 4. Pair count in `B ×ˢ F`: `2 * TB.card + |TBC hitting F| ≤ 12`!
  have hBF_count : 2 * TB.card + (TBC.filter (fun Z => (Z ∩ F).Nonempty)).card ≤ 12 := by
    have hdisj_TB_TBC : Disjoint TB TBC := by
      refine disjoint_left.mpr fun X hX hZ => ?_
      obtain ⟨c, hc⟩ := card_pos.mp (by rw [(hTBC_prop X hZ).2.2.1]; omega)
      rcases mem_union.mp ((hTB_prop X hX).2.2 (mem_inter.mp hc).1) with hcB | hcW
      · exact disjoint_left.mp hBC hcB (mem_inter.mp hc).2
      · exact disjoint_left.mp hCW (mem_inter.mp hc).2 hcW
    let SF := TB ∪ TBC.filter (fun Z => (Z ∩ F).Nonempty)
    have hSF_disj : Disjoint TB (TBC.filter (fun Z => (Z ∩ F).Nonempty)) :=
      disjoint_of_subset_right (filter_subset _ _) hdisj_TB_TBC
    have hSF_sub : SF ⊆ TB ∪ TC ∪ TBC := union_subset
      (subset_union_left.trans subset_union_left)
      ((filter_subset _ _).trans subset_union_right)
    have hpw : (SF : Set (Finset (Fin n))).PairwiseDisjoint (fun E => (E ∩ B) ×ˢ (E ∩ F)) := by
      intro E₁ h1 E₂ h2 hne
      refine disjoint_left.mpr fun p hp1 hp2 => ?_
      obtain ⟨hb1, hf1⟩ := mem_product.mp hp1
      obtain ⟨hb2, hf2⟩ := mem_product.mp hp2
      have hbf_ne : p.1 ≠ p.2 := fun e => disjoint_left.mp hBW (mem_inter.mp hb1).2 (e ▸ hFW (mem_inter.mp hf1).2)
      have hsub : ({p.1, p.2} : Finset (Fin n)) ⊆ E₁ ∩ E₂ :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp hb1).1, (mem_inter.mp hb2).1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hf1).1, (mem_inter.mp hf2).1⟩))
      have hle := (card_le_card hsub).trans (hlin E₁ (hSF_sub h1) E₂ (hSF_sub h2) hne)
      rw [card_pair hbf_ne] at hle; omega
    have hsum : ∑ E ∈ SF, ((E ∩ B) ×ˢ (E ∩ F)).card =
        2 * TB.card + (TBC.filter (fun Z => (Z ∩ F).Nonempty)).card := by
      rw [sum_union hSF_disj]
      have h1 : ∑ X ∈ TB, ((X ∩ B) ×ˢ (X ∩ F)).card = 2 * TB.card := by
        calc ∑ X ∈ TB, ((X ∩ B) ×ˢ (X ∩ F)).card
            = ∑ _X ∈ TB, 2 := sum_congr rfl fun X hX => by
              have hXF : X ∩ F = X ∩ W := subset_antisymm (inter_subset_inter_left hFW)
                (subset_inter inter_subset_left (hTB_in_F X hX))
              rw [card_product, (hTB_prop X hX).2.1, hXF, hXW2 X hX]
          _ = 2 * TB.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ Z ∈ TBC.filter (fun Z => (Z ∩ F).Nonempty), ((Z ∩ B) ×ˢ (Z ∩ F)).card =
          (TBC.filter (fun Z => (Z ∩ F).Nonempty)).card := by
        calc ∑ Z ∈ TBC.filter (fun Z => (Z ∩ F).Nonempty), ((Z ∩ B) ×ˢ (Z ∩ F)).card
            = ∑ _Z ∈ TBC.filter (fun Z => (Z ∩ F).Nonempty), 1 := sum_congr rfl fun Z hZ => by
              have hZ1 := (mem_filter.mp hZ).1
              have hZFc : (Z ∩ F).card = 1 := le_antisymm
                ((card_le_card (inter_subset_inter_left hFW)).trans (le_of_eq (hZW1 Z hZ1)))
                (card_pos.mpr (mem_filter.mp hZ).2)
              rw [card_product, (hTBC_prop Z hZ1).2.1, hZFc]
          _ = (TBC.filter (fun Z => (Z ∩ F).Nonempty)).card := by simp
      omega
    have hsub : SF.biUnion (fun E => (E ∩ B) ×ˢ (E ∩ F)) ⊆ B ×ˢ F := by
      intro p hp; obtain ⟨_, _, hp'⟩ := mem_biUnion.mp hp
      exact mem_product.mpr ⟨(mem_inter.mp (mem_product.mp hp').1).2, (mem_inter.mp (mem_product.mp hp').2).2⟩
    have hle := card_le_card hsub
    rw [card_biUnion hpw, hsum, card_product, hBc, hFc] at hle; exact hle
  -- 5. Unordered pair count in `F`: `TB.card + |TC with Y ∩ W ⊆ F| ≤ 6`!
  have hF2_count : TB.card + (TC.filter (fun Y => Y ∩ W ⊆ F)).card ≤ 6 := by
    have hdisj_TB_TC : Disjoint TB TC := by
      refine disjoint_left.mpr fun X hX hY => ?_
      obtain ⟨b, hb⟩ := card_pos.mp (by rw [(hTB_prop X hX).2.1]; omega)
      rcases mem_union.mp ((hTC_prop X hY).2.2 (mem_inter.mp hb).1) with hbC | hbW
      · exact disjoint_left.mp hBC (mem_inter.mp hb).2 hbC
      · exact disjoint_left.mp hBW (mem_inter.mp hb).2 hbW
    let S2 := TB ∪ TC.filter (fun Y => Y ∩ W ⊆ F)
    have hS2_disj : Disjoint TB (TC.filter (fun Y => Y ∩ W ⊆ F)) :=
      disjoint_of_subset_right (filter_subset _ _) hdisj_TB_TC
    have hS2_sub : S2 ⊆ TB ∪ TC ∪ TBC := union_subset
      (subset_union_left.trans subset_union_left)
      (((filter_subset _ _).trans subset_union_right).trans subset_union_left)
    have hinj : Set.InjOn (fun E => E ∩ W) (S2 : Set (Finset (Fin n))) := by
      intro E₁ h1 E₂ h2 heq
      dsimp only at heq
      by_contra hne
      have hsub : E₁ ∩ W ⊆ E₁ ∩ E₂ := subset_inter inter_subset_left (heq ▸ inter_subset_left)
      have hc2 : (E₁ ∩ W).card = 2 := by
        rcases mem_union.mp h1 with hX | hY
        · exact hXW2 E₁ hX
        · exact hYW2 E₁ (mem_filter.mp hY).1
      have hle := (card_le_card hsub).trans (hlin E₁ (hS2_sub h1) E₂ (hS2_sub h2) hne)
      omega
    have hsub : S2.image (fun E => E ∩ W) ⊆ F.powersetCard 2 := by
      intro P hP; obtain ⟨E, hES2, rfl⟩ := mem_image.mp hP
      rw [mem_powersetCard]
      rcases mem_union.mp hES2 with hX | hY
      · exact ⟨hTB_in_F E hX, hXW2 E hX⟩
      · exact ⟨(mem_filter.mp hY).2, hYW2 E (mem_filter.mp hY).1⟩
    calc TB.card + (TC.filter (fun Y => Y ∩ W ⊆ F)).card
        = S2.card := (card_union_of_disjoint hS2_disj).symm
      _ = (S2.image (fun E => E ∩ W)).card := (card_image_of_injOn hinj).symm
      _ ≤ (F.powersetCard 2).card := card_le_card hsub
      _ = 6 := by rw [card_powersetCard, hFc]; decide
  -- 6. Mandatory intersection: every `Z ∈ TBC` avoiding `F` hits every `Y ∈ TC` with `¬ (Y ∩ W ⊆ F)`!
  have hmust_hit : ∀ Z ∈ TBC, Disjoint Z F → ∀ Y ∈ TC, ¬ (Y ∩ W ⊆ F) → (Y ∩ Z).Nonempty := by
    intro Z hZ hZF Y hY hYF
    by_contra hnot
    have hYZ : Disjoint Y Z := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)
    obtain ⟨bZ, hbZ_eq⟩ := card_eq_one.mp (hTBC_prop Z hZ).2.1
    have hbZB : bZ ∈ B := (mem_inter.mp (by rw [hbZ_eq]; exact mem_singleton_self bZ)).2
    let TB' := TB.filter (fun X => bZ ∉ X)
    have hTB'_ge3 : 3 ≤ TB'.card := by
      have hsp := card_filter_add_card_filter_not (s := TB) (p := fun X => bZ ∈ X)
      have hle2 := hdeg_le2 bZ hbZB
      dsimp only [TB']; omega
    have hTB'_disj_Z : ∀ X ∈ TB', Disjoint X Z := by
      intro X hX
      refine disjoint_left.mpr fun x hxX hxZ => ?_
      have hXTB := (mem_filter.mp hX).1
      rcases mem_union.mp ((hTB_prop X hXTB).2.2 hxX) with hxB | hxW
      · have hxbZ : x = bZ := mem_singleton.mp (hbZ_eq ▸ mem_inter.mpr ⟨hxZ, hxB⟩)
        exact (mem_filter.mp hX).2 (hxbZ ▸ hxX)
      · exact disjoint_left.mp hZF hxZ (hTB_in_F X hXTB (mem_inter.mpr ⟨hxX, hxW⟩))
    have hYF_le1 : (Y ∩ F).card ≤ 1 := by
      by_contra hgt1
      have hsub1 : Y ∩ F ⊆ Y ∩ W := inter_subset_inter_left hFW
      have heq1 : Y ∩ F = Y ∩ W := eq_of_subset_of_card_le hsub1 (by rw [hYW2 Y hY]; omega)
      exact hYF (heq1 ▸ inter_subset_right)
    let TBhit := TB'.filter (fun X => (X ∩ Y).Nonempty)
    have hhit_le2 : TBhit.card ≤ 2 := by
      by_cases hYF0 : (Y ∩ F).card = 0
      · have h0 : TBhit = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro X hX
          obtain ⟨x, hx⟩ := (mem_filter.mp hX).2
          have hXTB := (mem_filter.mp (mem_filter.mp hX).1).1
          have hxY := (mem_inter.mp hx).2
          rcases mem_union.mp ((hTB_prop X hXTB).2.2 (mem_inter.mp hx).1) with hxB | hxW
          · rcases mem_union.mp ((hTC_prop Y hY).2.2 hxY) with hxC | hxW'
            · exact disjoint_left.mp hBC hxB hxC
            · exact disjoint_left.mp hBW hxB hxW'
          · have hxF : x ∈ Y ∩ F := mem_inter.mpr ⟨hxY, hTB_in_F X hXTB (mem_inter.mpr ⟨(mem_inter.mp hx).1, hxW⟩)⟩
            have := card_pos.mpr ⟨x, hxF⟩; omega
        rw [h0]; simp
      · have hYF1 : (Y ∩ F).card = 1 := by omega
        obtain ⟨f₀, hf₀_eq⟩ := card_eq_one.mp hYF1
        have hf₀F : f₀ ∈ F := (mem_inter.mp (by rw [hf₀_eq]; exact mem_singleton_self f₀)).2
        have hX_has_f0 : ∀ X ∈ TBhit, f₀ ∈ X := by
          intro X hX
          obtain ⟨x, hx⟩ := (mem_filter.mp hX).2
          have hXTB := (mem_filter.mp (mem_filter.mp hX).1).1
          have hxY := (mem_inter.mp hx).2
          rcases mem_union.mp ((hTB_prop X hXTB).2.2 (mem_inter.mp hx).1) with hxB | hxW
          · rcases mem_union.mp ((hTC_prop Y hY).2.2 hxY) with hxC | hxW'
            · exact (disjoint_left.mp hBC hxB hxC).elim
            · exact (disjoint_left.mp hBW hxB hxW').elim
          · have hxf0 : x = f₀ := mem_singleton.mp (hf₀_eq ▸ mem_inter.mpr ⟨hxY, hTB_in_F X hXTB (mem_inter.mpr ⟨(mem_inter.mp hx).1, hxW⟩)⟩)
            exact hxf0 ▸ (mem_inter.mp hx).1
        have hex_b : ∀ X : {X // X ∈ TBhit}, ∃ b ∈ B.erase bZ, b ∈ X.1 := fun X => by
          have hXTB' := (mem_filter.mp X.2).1
          have hXTB := (mem_filter.mp hXTB').1
          obtain ⟨b, hb⟩ := card_pos.mp (by rw [(hTB_prop X.1 hXTB).2.1]; omega)
          exact ⟨b, mem_erase.mpr ⟨fun e => (mem_filter.mp hXTB').2 (e ▸ (mem_inter.mp hb).1), (mem_inter.mp hb).2⟩, (mem_inter.mp hb).1⟩
        choose fb hfbEr hfbX using hex_b
        have hinj : Function.Injective fb := by
          intro X₁ X₂ heq
          by_contra hne
          have hbf_ne : fb X₁ ≠ f₀ := fun e => disjoint_left.mp hBW (erase_subset _ _ (hfbEr X₁)) (e ▸ hFW hf₀F)
          have hsub : ({fb X₁, f₀} : Finset (Fin n)) ⊆ X₁.1 ∩ X₂.1 :=
            insert_subset (mem_inter.mpr ⟨hfbX X₁, heq ▸ hfbX X₂⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hX_has_f0 X₁.1 X₁.2, hX_has_f0 X₂.1 X₂.2⟩))
          have hle := (card_le_card hsub).trans (hTB_lin X₁.1 (mem_filter.mp (mem_filter.mp X₁.2).1).1
            X₂.1 (mem_filter.mp (mem_filter.mp X₂.2).1).1 (fun e => hne (Subtype.ext e)))
          rw [card_pair hbf_ne] at hle; omega
        have hsub : univ.image fb ⊆ B.erase bZ := by
          intro b hb; obtain ⟨X, _, rfl⟩ := mem_image.mp hb; exact hfbEr X
        calc TBhit.card = (univ.image fb).card := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
          _ ≤ (B.erase bZ).card := card_le_card hsub
          _ = 2 := by rw [card_erase_of_mem hbZB, hBc]
    obtain ⟨X, hXTB', hXnot⟩ := exists_mem_notMem_of_card_lt_card (by omega : TBhit.card < TB'.card)
    have hXY : Disjoint X Y := by
      rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
      intro hne; exact hXnot (mem_filter.mpr ⟨hXTB', hne⟩)
    exact hno3 ⟨X, (mem_filter.mp hXTB').1, Y, hY, Z, hZ, hXY, hTB'_disj_Z X hXTB', hYZ⟩
  exact ⟨F, hFW, hFc, hTB_in_F, hBF_count, hF2_count, hmust_hit⟩

/-- Helper 4 for `nu_le_2_r3_card_le_19`: at most 5 blocks of `TBC` can intersect BOTH of two
distinct intersecting blocks `Y₁, Y₂ ∈ TC`. -/
private lemma r3_tbc_hit_two_le_5 {n : ℕ} {B C W : Finset (Fin n)}
    {TBC : Finset (Finset (Fin n))} {Y₁ Y₂ : Finset (Fin n)}
    (hBc : B.card = 3) (hCc : C.card = 3) (hBC : Disjoint B C) (hBW : Disjoint B W) (hCW : Disjoint C W)
    (hY1 : Y₁.card = 3 ∧ (Y₁ ∩ C).card = 1 ∧ Y₁ ⊆ C ∪ W)
    (hY2 : Y₂.card = 3 ∧ (Y₂ ∩ C).card = 1 ∧ Y₂ ⊆ C ∪ W)
    (_hYne : Y₁ ≠ Y₂) (hYint : (Y₁ ∩ Y₂).Nonempty) (hYlin : (Y₁ ∩ Y₂).card ≤ 1)
    (hTBC_prop : ∀ Z ∈ TBC, Z.card = 3 ∧ (Z ∩ B).card = 1 ∧ (Z ∩ C).card = 1 ∧ Z ⊆ B ∪ C ∪ W)
    (hlin : ∀ Z₁ ∈ TBC, ∀ Z₂ ∈ TBC, Z₁ ≠ Z₂ → (Z₁ ∩ Z₂).card ≤ 1) :
    (TBC.filter (fun Z => (Z ∩ Y₁).Nonempty ∧ (Z ∩ Y₂).Nonempty)).card ≤ 5 := by
  have hdegW : ∀ w : Fin n, w ∉ B → (TBC.filter (fun Z => w ∈ Z)).card ≤ 3 :=
    (r3_cross_bounds hBc hCc hBC hlin (fun Z hZ =>
      ⟨card_pos.mp (by rw [(hTBC_prop Z hZ).2.1]; omega),
       card_pos.mp (by rw [(hTBC_prop Z hZ).2.2.1]; omega)⟩)).2.1
  have hZW1 : ∀ Z ∈ TBC, (Z ∩ W).card = 1 := by
    intro Z hZ; obtain ⟨hZc, hZBc, hZCc, hZsub⟩ := hTBC_prop Z hZ
    have hdBC : Disjoint (Z ∩ B) (Z ∩ C) :=
      disjoint_left.mpr fun x h1 h2 => disjoint_left.mp hBC (mem_inter.mp h1).2 (mem_inter.mp h2).2
    have heq : Z ∩ W = Z \ ((Z ∩ B) ∪ (Z ∩ C)) := by
      ext w; simp only [mem_inter, mem_sdiff, mem_union]
      constructor
      · rintro ⟨hwZ, hwW⟩
        refine ⟨hwZ, ?_⟩
        rintro (⟨_, hwB⟩ | ⟨_, hwC⟩)
        · exact disjoint_left.mp hBW hwB hwW
        · exact disjoint_left.mp hCW hwC hwW
      · rintro ⟨hwZ, hnot⟩
        rcases mem_union.mp (hZsub hwZ) with hBC' | hwW
        · rcases mem_union.mp hBC' with hwB | hwC
          · exact (hnot (Or.inl ⟨hwZ, hwB⟩)).elim
          · exact (hnot (Or.inr ⟨hwZ, hwC⟩)).elim
        · exact ⟨hwZ, hwW⟩
    rw [heq, card_sdiff_of_subset (union_subset inter_subset_left inter_subset_left),
      card_union_of_disjoint hdBC, hZc, hZBc, hZCc]
  have hpair_le1 : ∀ a b : Fin n, a ≠ b → (TBC.filter (fun Z => a ∈ Z ∧ b ∈ Z)).card ≤ 1 := by
    intro a b hab
    refine card_le_one.mpr fun Z₁ h1 Z₂ h2 => ?_
    by_contra hne
    have hsub : ({a, b} : Finset (Fin n)) ⊆ Z₁ ∩ Z₂ :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩))
    have hle := (card_le_card hsub).trans (hlin Z₁ (mem_filter.mp h1).1 Z₂ (mem_filter.mp h2).1 hne)
    rw [card_pair hab] at hle; omega
  let H := TBC.filter (fun Z => (Z ∩ Y₁).Nonempty ∧ (Z ∩ Y₂).Nonempty)
  obtain ⟨p, hp_eq⟩ := card_eq_one.mp (le_antisymm hYlin (card_pos.mpr hYint))
  have hpY1 : p ∈ Y₁ := (mem_inter.mp (by rw [hp_eq]; exact mem_singleton_self p)).1
  have hpY2 : p ∈ Y₂ := (mem_inter.mp (by rw [hp_eq]; exact mem_singleton_self p)).2
  have hp_notB : p ∉ B := fun hpB => by
    rcases mem_union.mp (hY1.2.2 hpY1) with hpC | hpW
    · exact disjoint_left.mp hBC hpB hpC
    · exact disjoint_left.mp hBW hpB hpW
  by_cases hpC : p ∈ C
  · -- Case 1: `p ∈ C`, so every `Z ∈ H` must contain `p` (else `Z ∩ W` hits both `Y₁ \ C` and `Y₂ \ C`, impossible!)
    have hH_sub : H ⊆ TBC.filter (fun Z => p ∈ Z) := by
      intro Z hZ
      have hZTBC := (mem_filter.mp hZ).1
      refine mem_filter.mpr ⟨hZTBC, ?_⟩
      by_contra hpZ
      obtain ⟨x₁, hx1⟩ := (mem_filter.mp hZ).2.1
      obtain ⟨x₂, hx2⟩ := (mem_filter.mp hZ).2.2
      have hx1W : x₁ ∈ Z ∩ W := by
        rcases mem_union.mp (hY1.2.2 (mem_inter.mp hx1).2) with hxC | hxW
        · have heq : x₁ = p := card_le_one.mp (le_of_eq hY1.2.1)
            x₁ (mem_inter.mpr ⟨(mem_inter.mp hx1).2, hxC⟩) p (mem_inter.mpr ⟨hpY1, hpC⟩)
          exact (hpZ (heq ▸ (mem_inter.mp hx1).1)).elim
        · exact mem_inter.mpr ⟨(mem_inter.mp hx1).1, hxW⟩
      have hx2W : x₂ ∈ Z ∩ W := by
        rcases mem_union.mp (hY2.2.2 (mem_inter.mp hx2).2) with hxC | hxW
        · have heq : x₂ = p := card_le_one.mp (le_of_eq hY2.2.1)
            x₂ (mem_inter.mpr ⟨(mem_inter.mp hx2).2, hxC⟩) p (mem_inter.mpr ⟨hpY2, hpC⟩)
          exact (hpZ (heq ▸ (mem_inter.mp hx2).1)).elim
        · exact mem_inter.mpr ⟨(mem_inter.mp hx2).1, hxW⟩
      have hx12 : x₁ = x₂ := card_le_one.mp (le_of_eq (hZW1 Z hZTBC)) x₁ hx1W x₂ hx2W
      have hx1p : x₁ = p := mem_singleton.mp (hp_eq ▸ mem_inter.mpr ⟨(mem_inter.mp hx1).2, hx12 ▸ (mem_inter.mp hx2).2⟩)
      exact hpZ (hx1p ▸ (mem_inter.mp hx1).1)
    exact ((card_le_card hH_sub).trans (hdegW p hp_notB)).trans (by omega)
  · -- Case 2: `p ∈ W`, so `Y₁ = {c₁, p, y₁}` and `Y₂ = {c₂, p, y₂}` with `c₁ ≠ c₂`, `y₁ ≠ y₂`!
    obtain ⟨c₁, hc1_eq⟩ := card_eq_one.mp hY1.2.1
    obtain ⟨c₂, hc2_eq⟩ := card_eq_one.mp hY2.2.1
    have hc1Y1 : c₁ ∈ Y₁ := (mem_inter.mp (by rw [hc1_eq]; exact mem_singleton_self c₁)).1
    have hc1C : c₁ ∈ C := (mem_inter.mp (by rw [hc1_eq]; exact mem_singleton_self c₁)).2
    have hc2Y2 : c₂ ∈ Y₂ := (mem_inter.mp (by rw [hc2_eq]; exact mem_singleton_self c₂)).1
    have hc2C : c₂ ∈ C := (mem_inter.mp (by rw [hc2_eq]; exact mem_singleton_self c₂)).2
    have hc12_ne : c₁ ≠ c₂ := fun e => hpC (by
      have : c₁ = p := mem_singleton.mp (hp_eq ▸ mem_inter.mpr ⟨hc1Y1, e ▸ hc2Y2⟩)
      exact this ▸ hc1C)
    have hp_ne_c1 : p ≠ c₁ := fun e => hpC (e ▸ hc1C)
    have hp_ne_c2 : p ≠ c₂ := fun e => hpC (e ▸ hc2C)
    obtain ⟨y₁, hy1_eq⟩ := card_eq_one.mp (show ((Y₁.erase c₁).erase p).card = 1 by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hp_ne_c1, hpY1⟩), card_erase_of_mem hc1Y1, hY1.1])
    obtain ⟨y₂, hy2_eq⟩ := card_eq_one.mp (show ((Y₂.erase c₂).erase p).card = 1 by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hp_ne_c2, hpY2⟩), card_erase_of_mem hc2Y2, hY2.1])
    have hy1_mem : y₁ ∈ (Y₁.erase c₁).erase p := by rw [hy1_eq]; exact mem_singleton_self y₁
    have hy2_mem : y₂ ∈ (Y₂.erase c₂).erase p := by rw [hy2_eq]; exact mem_singleton_self y₂
    have hy1Y1 : y₁ ∈ Y₁ := erase_subset _ _ (erase_subset _ _ hy1_mem)
    have hy2Y2 : y₂ ∈ Y₂ := erase_subset _ _ (erase_subset _ _ hy2_mem)
    have hy1_notC : y₁ ∉ C := fun hC => (mem_erase.mp (erase_subset _ _ hy1_mem)).1
      (mem_singleton.mp (hc1_eq ▸ mem_inter.mpr ⟨hy1Y1, hC⟩))
    have hy2_notC : y₂ ∉ C := fun hC => (mem_erase.mp (erase_subset _ _ hy2_mem)).1
      (mem_singleton.mp (hc2_eq ▸ mem_inter.mpr ⟨hy2Y2, hC⟩))
    have hy1W : y₁ ∈ W := by rcases mem_union.mp (hY1.2.2 hy1Y1) with hC | hW; exact (hy1_notC hC).elim; exact hW
    have hy2W : y₂ ∈ W := by rcases mem_union.mp (hY2.2.2 hy2Y2) with hC | hW; exact (hy2_notC hC).elim; exact hW
    have hy12_ne : y₁ ≠ y₂ := fun e => (mem_erase.mp hy1_mem).1
      (mem_singleton.mp (hp_eq ▸ mem_inter.mpr ⟨hy1Y1, e ▸ hy2Y2⟩))
    have hY1_mem_or : ∀ x ∈ Y₁, x = c₁ ∨ x = p ∨ x = y₁ := fun x hx => by
      by_cases h1 : x = c₁
      · exact Or.inl h1
      · by_cases h2 : x = p
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (mem_singleton.mp (hy1_eq ▸ mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hx⟩⟩)))
    have hY2_mem_or : ∀ x ∈ Y₂, x = c₂ ∨ x = p ∨ x = y₂ := fun x hx => by
      by_cases h1 : x = c₂
      · exact Or.inl h1
      · by_cases h2 : x = p
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (mem_singleton.mp (hy2_eq ▸ mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hx⟩⟩)))
    have hH_sub : H ⊆ (TBC.filter (fun Z => p ∈ Z)) ∪
        (TBC.filter (fun Z => c₁ ∈ Z ∧ y₂ ∈ Z)) ∪ (TBC.filter (fun Z => c₂ ∈ Z ∧ y₁ ∈ Z)) := by
      intro Z hZ
      have hZTBC := (mem_filter.mp hZ).1
      by_cases hpZ : p ∈ Z
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hZTBC, hpZ⟩))
      · obtain ⟨x₁, hx1⟩ := (mem_filter.mp hZ).2.1
        obtain ⟨x₂, hx2⟩ := (mem_filter.mp hZ).2.2
        have hx1_or := hY1_mem_or x₁ (mem_inter.mp hx1).2
        have hx2_or := hY2_mem_or x₂ (mem_inter.mp hx2).2
        have hx1Z := (mem_inter.mp hx1).1
        have hx2Z := (mem_inter.mp hx2).1
        rcases hx1_or with hx1e | hx1e | hx1e
        · -- `c₁ ∈ Z`: then `c₂ ∉ Z` (since `(Z ∩ C).card = 1`), so `x₂ = y₂`!
          rw [hx1e] at hx1Z
          have hx2_y2 : x₂ = y₂ := by
            rcases hx2_or with hx2e | hx2e | hx2e
            · rw [hx2e] at hx2Z
              exact (hc12_ne (card_le_one.mp (le_of_eq (hTBC_prop Z hZTBC).2.2.1)
                c₁ (mem_inter.mpr ⟨hx1Z, hc1C⟩) c₂ (mem_inter.mpr ⟨hx2Z, hc2C⟩))).elim
            · rw [hx2e] at hx2Z; exact (hpZ hx2Z).elim
            · exact hx2e
          exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hZTBC, hx1Z, hx2_y2 ▸ hx2Z⟩))
        · rw [hx1e] at hx1Z; exact (hpZ hx1Z).elim
        · -- `y₁ ∈ Z`: if `x₂ = c₂` we're in 3rd piece; `x₂ = p` impossible; `x₂ = y₂` impossible (`(Z ∩ W).card = 1`)!
          rw [hx1e] at hx1Z
          rcases hx2_or with hx2e | hx2e | hx2e
          · rw [hx2e] at hx2Z; exact mem_union_right _ (mem_filter.mpr ⟨hZTBC, hx2Z, hx1Z⟩)
          · rw [hx2e] at hx2Z; exact (hpZ hx2Z).elim
          · rw [hx2e] at hx2Z
            exact (hy12_ne (card_le_one.mp (le_of_eq (hZW1 Z hZTBC))
              y₁ (mem_inter.mpr ⟨hx1Z, hy1W⟩) y₂ (mem_inter.mpr ⟨hx2Z, hy2W⟩))).elim
    have hle1 := (card_le_card hH_sub).trans (card_union_le _ _)
    have hle2 := card_union_le (TBC.filter (fun Z => p ∈ Z)) (TBC.filter (fun Z => c₁ ∈ Z ∧ y₂ ∈ Z))
    have hc0 := hdegW p hp_notB
    have hc1 := hpair_le1 c₁ y₂ (fun e => hy2_notC (e ▸ hc1C))
    have hc2 := hpair_le1 c₂ y₁ (fun e => hy1_notC (e ▸ hc2C))
    dsimp only [H] at hle1; omega

/-- **Exact `f_2(m) ≤ 19` Matching Bound (`nu_le_2_r3_card_le_19`):**
Any 3-uniform linear hypergraph `K₁` inside a ground set `U` of size `U.card ≤ 15`
with NO `3`-matching has `K₁.card ≤ 19`! -/
theorem nu_le_2_r3_card_le_19 {n : ℕ} {U : Finset (Fin n)} {K₁ : Finset (Finset (Fin n))}
    (hU : U.card ≤ 15)
    (hsub : ∀ A ∈ K₁, A ⊆ U)
    (hunif : ∀ A ∈ K₁, A.card = 3)
    (hlin : ∀ A ∈ K₁, ∀ B ∈ K₁, A ≠ B → (A ∩ B).card ≤ 1)
    (hno3 : ¬ ∃ A ∈ K₁, ∃ B ∈ K₁, ∃ C ∈ K₁, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) :
    K₁.card ≤ 19 := by
  by_cases hpair : ∃ B ∈ K₁, ∃ C ∈ K₁, Disjoint B C
  swap
  · -- `ν(K₁) ≤ 1`: pairwise intersecting inside `U` (`|U| ≤ 15`) -> `K₁.card ≤ 1 + 3 * 6 = 19`!
    by_cases hKne : K₁.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hKne]; simp
    obtain ⟨A, hAK⟩ := hKne
    have hcov : K₁.erase A ⊆ A.biUnion (fun v => (K₁.erase A).filter (fun E => v ∈ E)) := by
      intro E hE
      have hne : (A ∩ E).Nonempty := by
        rw [← not_disjoint_iff_nonempty_inter]
        intro hd; exact hpair ⟨A, hAK, E, erase_subset _ _ hE, hd⟩
      obtain ⟨v, hv⟩ := hne
      exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_filter.mpr ⟨hE, (mem_inter.mp hv).2⟩⟩
    have hdeg_le6 : ∀ v ∈ A, ((K₁.erase A).filter (fun E => v ∈ E)).card ≤ 6 := by
      intro v hvA
      let S := (K₁.erase A).filter (fun E => v ∈ E)
      have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun E => E.erase v) := by
        intro E₁ h1 E₂ h2 hne
        refine disjoint_left.mpr fun w hw1 hw2 => ?_
        have hsub2 : ({v, w} : Finset (Fin n)) ⊆ E₁ ∩ E₂ :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
        have hle := (card_le_card hsub2).trans (hlin E₁ (erase_subset _ _ (mem_filter.mp h1).1)
          E₂ (erase_subset _ _ (mem_filter.mp h2).1) hne)
        rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
      have hsubU : S.biUnion (fun E => E.erase v) ⊆ U \ A := by
        intro w hw
        obtain ⟨E, hES, hwE⟩ := mem_biUnion.mp hw
        refine mem_sdiff.mpr ⟨hsub E (erase_subset _ _ (mem_filter.mp hES).1) (erase_subset _ _ hwE), fun hwA => ?_⟩
        have hsub2 : ({v, w} : Finset (Fin n)) ⊆ A ∩ E :=
          insert_subset (mem_inter.mpr ⟨hvA, (mem_filter.mp hES).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwA, (mem_erase.mp hwE).2⟩))
        have hle := (card_le_card hsub2).trans (hlin A hAK E (erase_subset _ _ (mem_filter.mp hES).1)
          (mem_erase.mp (mem_filter.mp hES).1).1.symm)
        rw [card_pair (mem_erase.mp hwE).1.symm] at hle; omega
      have hcard_bi : (S.biUnion (fun E => E.erase v)).card = 2 * S.card := by
        rw [card_biUnion hpw]
        calc ∑ E ∈ S, (E.erase v).card = ∑ _E ∈ S, 2 :=
              sum_congr rfl fun E hE => by rw [card_erase_of_mem (mem_filter.mp hE).2, hunif E (erase_subset _ _ (mem_filter.mp hE).1)]
          _ = 2 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hle := card_le_card hsubU
      rw [hcard_bi, card_sdiff_of_subset (hsub A hAK), hunif A hAK] at hle
      dsimp only [S] at hle; omega
    have hK_er : (K₁.erase A).card ≤ 18 := by
      calc (K₁.erase A).card ≤ (A.biUnion (fun v => (K₁.erase A).filter (fun E => v ∈ E))).card := card_le_card hcov
        _ ≤ ∑ v ∈ A, ((K₁.erase A).filter (fun E => v ∈ E)).card := card_biUnion_le
        _ ≤ ∑ _v ∈ A, 6 := sum_le_sum hdeg_le6
        _ = 18 := by rw [sum_const, smul_eq_mul, hunif A hAK]
    have h1 := card_erase_of_mem hAK
    have hpos := card_pos.mpr ⟨A, hAK⟩; omega
  -- Main case: pick disjoint pair `B ⊥ C` in `K₁` and partition `K₁ \ {B, C} = TB ∪ TC ∪ TBC`!
  obtain ⟨B, hBK, C, hCK, hBC⟩ := hpair
  have hBc : B.card = 3 := hunif B hBK
  have hCc : C.card = 3 := hunif C hCK
  have hBC_ne : B ≠ C := fun e => by
    have : B = ∅ := disjoint_self.mp (e ▸ hBC)
    rw [this] at hBc; simp at hBc
  let W := U \ (B ∪ C)
  have hW_card : W.card ≤ 9 := by
    rw [card_sdiff_of_subset (union_subset (hsub B hBK) (hsub C hCK)), card_union_of_disjoint hBC, hBc, hCc]; omega
  have hBW : Disjoint B W := disjoint_left.mpr fun x hxB hxW => (mem_sdiff.mp hxW).2 (mem_union_left _ hxB)
  have hCW : Disjoint C W := disjoint_left.mpr fun x hxC hxW => (mem_sdiff.mp hxW).2 (mem_union_right _ hxC)
  let Rest := (K₁.erase B).erase C
  have hRest_card : K₁.card = 2 + Rest.card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hBC_ne.symm, hCK⟩), card_erase_of_mem hBK]
    have h2 : 2 ≤ K₁.card := by
      have : ({B, C} : Finset (Finset (Fin n))) ⊆ K₁ := insert_subset hBK (singleton_subset_iff.mpr hCK)
      have := card_le_card this; rw [card_pair hBC_ne] at this; exact this
    omega
  let TB := Rest.filter (fun X => (X ∩ B).Nonempty ∧ Disjoint X C)
  let TC := Rest.filter (fun X => Disjoint X B ∧ (X ∩ C).Nonempty)
  let TBC := Rest.filter (fun X => (X ∩ B).Nonempty ∧ (X ∩ C).Nonempty)
  have hTB_sub : TB ⊆ K₁ := (filter_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have hTC_sub : TC ⊆ K₁ := (filter_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have hTBC_sub : TBC ⊆ K₁ := (filter_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have hTB_TC : Disjoint TB TC := disjoint_left.mpr fun X h1 h2 =>
    (not_disjoint_iff_nonempty_inter.mpr (mem_filter.mp h1).2.1) (mem_filter.mp h2).2.1
  have hTB_TBC : Disjoint TB TBC := disjoint_left.mpr fun X h1 h2 =>
    (not_disjoint_iff_nonempty_inter.mpr (mem_filter.mp h2).2.2) (mem_filter.mp h1).2.2
  have hTC_TBC : Disjoint TC TBC := disjoint_left.mpr fun X h1 h2 =>
    (not_disjoint_iff_nonempty_inter.mpr (mem_filter.mp h2).2.1) (mem_filter.mp h1).2.1
  have hRest_eq : Rest = TB ∪ TC ∪ TBC := by
    ext X; simp only [mem_union, TB, TC, TBC, mem_filter]
    constructor
    · intro hX
      by_cases hXB : (X ∩ B).Nonempty
      · by_cases hXC : (X ∩ C).Nonempty
        · exact Or.inr ⟨hX, hXB, hXC⟩
        · exact Or.inl (Or.inl ⟨hX, hXB, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hXC)⟩)
      · by_cases hXC : (X ∩ C).Nonempty
        · exact Or.inl (Or.inr ⟨hX, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hXB), hXC⟩)
        · exact (hno3 ⟨B, hBK, C, hCK, X, (erase_subset _ _ (erase_subset _ _ hX)), hBC,
            (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hXB)).symm,
            (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hXC)).symm⟩).elim
    · rintro ((⟨hX, _⟩ | ⟨hX, _⟩) | ⟨hX, _⟩) <;> exact hX
  have hK1_sum : K₁.card = 2 + TB.card + TC.card + TBC.card := by
    have h1 : Rest.card = TB.card + TC.card + TBC.card := by
      rw [hRest_eq, card_union_of_disjoint (disjoint_union_left.mpr ⟨hTB_TBC, hTC_TBC⟩),
        card_union_of_disjoint hTB_TC]
    omega
  -- Verify properties of `TB`, `TC`, `TBC`
  have hTB_prop : ∀ X ∈ TB, X.card = 3 ∧ (X ∩ B).card = 1 ∧ X ⊆ B ∪ W := by
    intro X hX
    have hXR := (mem_filter.mp hX).1
    have hXK := hTB_sub hX
    have hXneB : X ≠ B := (mem_erase.mp (erase_subset _ _ hXR)).1
    refine ⟨hunif X hXK, le_antisymm (hlin X hXK B hBK hXneB) (card_pos.mpr (mem_filter.mp hX).2.1), fun x hx => ?_⟩
    by_cases hxB : x ∈ B
    · exact mem_union_left _ hxB
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hsub X hXK hx, fun h => by
        rcases mem_union.mp h with h1 | h2
        · exact hxB h1
        · exact disjoint_left.mp (mem_filter.mp hX).2.2 hx h2⟩)
  have hTC_prop : ∀ Y ∈ TC, Y.card = 3 ∧ (Y ∩ C).card = 1 ∧ Y ⊆ C ∪ W := by
    intro Y hY
    have hYR := (mem_filter.mp hY).1
    have hYK := hTC_sub hY
    have hYneC : Y ≠ C := (mem_erase.mp hYR).1
    refine ⟨hunif Y hYK, le_antisymm (hlin Y hYK C hCK hYneC) (card_pos.mpr (mem_filter.mp hY).2.2), fun x hx => ?_⟩
    by_cases hxC : x ∈ C
    · exact mem_union_left _ hxC
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hsub Y hYK hx, fun h => by
        rcases mem_union.mp h with h1 | h2
        · exact disjoint_left.mp (mem_filter.mp hY).2.1 hx h1
        · exact hxC h2⟩)
  have hTBC_prop : ∀ Z ∈ TBC, Z.card = 3 ∧ (Z ∩ B).card = 1 ∧ (Z ∩ C).card = 1 ∧ Z ⊆ B ∪ C ∪ W := by
    intro Z hZ
    have hZR := (mem_filter.mp hZ).1
    have hZK := hTBC_sub hZ
    have hZneC : Z ≠ C := (mem_erase.mp hZR).1
    have hZneB : Z ≠ B := (mem_erase.mp (erase_subset _ _ hZR)).1
    refine ⟨hunif Z hZK, le_antisymm (hlin Z hZK B hBK hZneB) (card_pos.mpr (mem_filter.mp hZ).2.1),
      le_antisymm (hlin Z hZK C hCK hZneC) (card_pos.mpr (mem_filter.mp hZ).2.2), fun x hx => ?_⟩
    by_cases hxBC : x ∈ B ∪ C
    · exact mem_union_left _ hxBC
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hsub Z hZK hx, hxBC⟩)
  have hTB_int : ∀ X₁ ∈ TB, ∀ X₂ ∈ TB, (X₁ ∩ X₂).Nonempty := fun X₁ h1 X₂ h2 => by
    rw [← not_disjoint_iff_nonempty_inter]
    intro hd; exact hno3 ⟨X₁, hTB_sub h1, X₂, hTB_sub h2, C, hCK, hd, (mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩
  have hTC_int : ∀ Y₁ ∈ TC, ∀ Y₂ ∈ TC, (Y₁ ∩ Y₂).Nonempty := fun Y₁ h1 Y₂ h2 => by
    rw [← not_disjoint_iff_nonempty_inter]
    intro hd; exact hno3 ⟨Y₁, hTC_sub h1, Y₂, hTC_sub h2, B, hBK, hd, (mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1⟩
  have hTBC_lin : ∀ Z₁ ∈ TBC, ∀ Z₂ ∈ TBC, Z₁ ≠ Z₂ → (Z₁ ∩ Z₂).card ≤ 1 :=
    fun Z₁ h1 Z₂ h2 => hlin Z₁ (hTBC_sub h1) Z₂ (hTBC_sub h2)
  have hcross := r3_cross_bounds hBc hCc hBC hTBC_lin (fun Z hZ => (mem_filter.mp hZ).2)
  have hcross_sym := r3_cross_bounds hCc hBc hBC.symm hTBC_lin (fun Z hZ => ⟨(mem_filter.mp hZ).2.2, (mem_filter.mp hZ).2.1⟩)
  have hTBC_le9 : TBC.card ≤ 9 := hcross.1
  have hall_lin : ∀ E₁ ∈ TB ∪ TC ∪ TBC, ∀ E₂ ∈ TB ∪ TC ∪ TBC, E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1 := fun E₁ h1 E₂ h2 =>
    hlin E₁ (by rw [← hRest_eq] at h1; exact erase_subset _ _ (erase_subset _ _ h1))
      E₂ (by rw [← hRest_eq] at h2; exact erase_subset _ _ (erase_subset _ _ h2))
  have hall_lin_sym : ∀ E₁ ∈ TC ∪ TB ∪ TBC, ∀ E₂ ∈ TC ∪ TB ∪ TBC, E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1 := fun E₁ h1 E₂ h2 => by
    have h1' : E₁ ∈ TB ∪ TC ∪ TBC := by rcases mem_union.mp h1 with h | h; exact mem_union_left _ (by rw [union_comm]; exact h); exact mem_union_right _ h
    have h2' : E₂ ∈ TB ∪ TC ∪ TBC := by rcases mem_union.mp h2 with h | h; exact mem_union_left _ (by rw [union_comm]; exact h); exact mem_union_right _ h
    exact hall_lin E₁ h1' E₂ h2'
  have hno3_B : ¬ ∃ X ∈ TB, ∃ Y ∈ TC, ∃ Z ∈ TBC, Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z := by
    rintro ⟨X, hX, Y, hY, Z, hZ, h1, h2, h3⟩; exact hno3 ⟨X, hTB_sub hX, Y, hTC_sub hY, Z, hTBC_sub hZ, h1, h2, h3⟩
  have hno3_C : ¬ ∃ Y ∈ TC, ∃ X ∈ TB, ∃ Z ∈ TBC, Disjoint Y X ∧ Disjoint Y Z ∧ Disjoint X Z := by
    rintro ⟨Y, hY, X, hX, Z, hZ, h1, h2, h3⟩; exact hno3 ⟨X, hTB_sub hX, Y, hTC_sub hY, Z, hTBC_sub hZ, h1.symm, h3, h2⟩
  -- Symmetric helper for Case 3 (`TB` non-star, `TC` star) and Case 4 (`TB`, `TC` both non-star)!
  have hcase_nonstar_star : ∀ {B' C' : Finset (Fin n)} {TB' TC' TBC' : Finset (Finset (Fin n))} {vC' : Fin n},
      B'.card = 3 → C'.card = 3 → Disjoint B' C' → Disjoint B' W → Disjoint C' W → vC' ∈ C' →
      (∀ X ∈ TB', X.card = 3 ∧ (X ∩ B').card = 1 ∧ X ⊆ B' ∪ W) →
      (∀ Y ∈ TC', vC' ∈ Y ∧ Y.card = 3 ∧ (Y ∩ C').card = 1 ∧ Y ⊆ C' ∪ W) →
      (∀ Z ∈ TBC', Z.card = 3 ∧ (Z ∩ B').card = 1 ∧ (Z ∩ C').card = 1 ∧ Z ⊆ B' ∪ C' ∪ W) →
      (∀ X₁ ∈ TB', ∀ X₂ ∈ TB', (X₁ ∩ X₂).Nonempty) →
      (¬ ∃ u ∈ B', ∀ X ∈ TB', u ∈ X) →
      (∀ E₁ ∈ TB' ∪ TC' ∪ TBC', ∀ E₂ ∈ TB' ∪ TC' ∪ TBC', E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1) →
      (¬ ∃ X ∈ TB', ∃ Y ∈ TC', ∃ Z ∈ TBC', Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z) →
      TB'.card + TC'.card + TBC'.card ≤ 17 := by
    intro B' C' TB' TC' TBC' vC' hB'c hC'c hB'C' hB'W hC'W hvC' hTB'p hTC'p hTBC'p hTB'i hTB'ns hlin' hno3'
    have hns := r3_nonstar_props hB'c hB'C' hB'W hC'W hTB'p (fun Y hY => (hTC'p Y hY).2) hTBC'p hTB'i hTB'ns hlin' hno3'
    have hsp := r3_star_pack hvC' hB'C'.symm hC'W hB'W hTC'p
      (fun Z hZ => ⟨(hTBC'p Z hZ).1, (hTBC'p Z hZ).2.2.1, (hTBC'p Z hZ).2.1, by rw [union_comm C' B']; exact (hTBC'p Z hZ).2.2.2⟩)
      (fun E₁ h1 E₂ h2 => hlin' E₁ (by rcases mem_union.mp h1 with h | h; exact mem_union_left _ (mem_union_right _ h); exact mem_union_right _ h)
        E₂ (by rcases mem_union.mp h2 with h | h; exact mem_union_left _ (mem_union_right _ h); exact mem_union_right _ h))
    have hcr := r3_cross_bounds hB'c hC'c hB'C'
      (fun Z₁ h1 Z₂ h2 => hlin' Z₁ (mem_union_right _ h1) Z₂ (mem_union_right _ h2))
      (fun Z hZ => ⟨card_pos.mp (by rw [(hTBC'p Z hZ).2.1]; omega), card_pos.mp (by rw [(hTBC'p Z hZ).2.2.1]; omega)⟩)
    have hcov6 := hcr.2.2.2 vC' hvC'
    have h9 := hcr.1
    by_cases hTB6 : TB'.card = 6
    · obtain ⟨F, hFW, hFc, _, hBF, hF2, _⟩ := hns.2.2 (by omega)
      have hZdisjF : ∀ Z ∈ TBC', Disjoint Z F := fun Z hZ => by
        rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
        intro hne
        have : 0 < (TBC'.filter (fun Z => (Z ∩ F).Nonempty)).card := card_pos.mpr ⟨Z, mem_filter.mpr ⟨hZ, hne⟩⟩
        omega
      have hYWF : ∀ Y ∈ TC', (Y ∩ (W \ F)).Nonempty := fun Y hY => by
        have hnotF : ¬ (Y ∩ W ⊆ F) := fun hsubF => by
          have : 0 < (TC'.filter (fun Y => Y ∩ W ⊆ F)).card := card_pos.mpr ⟨Y, mem_filter.mpr ⟨hY, hsubF⟩⟩
          omega
        obtain ⟨w, hwYW, hwF⟩ := not_subset.mp hnotF
        exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hwYW).1, mem_sdiff.mpr ⟨(mem_inter.mp hwYW).2, hwF⟩⟩⟩
      have hpackF := hsp.2 F hFW hYWF hZdisjF
      rw [card_sdiff_of_subset hFW, hFc] at hpackF
      omega
    · have hTB5 : TB'.card ≤ 5 := by have := hns.2.1; omega
      have hpackW := hsp.1
      omega
  have hcase_nonstar_both_ge5 : ∀ {B' C' : Finset (Fin n)} {TB' TC' TBC' : Finset (Finset (Fin n))},
      B'.card = 3 → C'.card = 3 → Disjoint B' C' → Disjoint B' W → Disjoint C' W →
      (∀ X ∈ TB', X.card = 3 ∧ (X ∩ B').card = 1 ∧ X ⊆ B' ∪ W) →
      (∀ Y ∈ TC', Y.card = 3 ∧ (Y ∩ C').card = 1 ∧ Y ⊆ C' ∪ W) →
      (∀ Z ∈ TBC', Z.card = 3 ∧ (Z ∩ B').card = 1 ∧ (Z ∩ C').card = 1 ∧ Z ⊆ B' ∪ C' ∪ W) →
      (∀ X₁ ∈ TB', ∀ X₂ ∈ TB', (X₁ ∩ X₂).Nonempty) →
      (∀ Y₁ ∈ TC', ∀ Y₂ ∈ TC', (Y₁ ∩ Y₂).Nonempty) →
      (¬ ∃ u ∈ B', ∀ X ∈ TB', u ∈ X) → (¬ ∃ u ∈ C', ∀ Y ∈ TC', u ∈ Y) →
      (∀ E₁ ∈ TB' ∪ TC' ∪ TBC', ∀ E₂ ∈ TB' ∪ TC' ∪ TBC', E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1) →
      (¬ ∃ X ∈ TB', ∃ Y ∈ TC', ∃ Z ∈ TBC', Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z) →
      5 ≤ TB'.card → TC'.card ≤ TB'.card →
      TB'.card + TC'.card + TBC'.card ≤ 17 := by
    intro B' C' TB' TC' TBC' hB'c hC'c hB'C' hB'W hC'W hTB'p hTC'p hTBC'p hTB'i hTC'i hTB'ns hTC'ns hlin' hno3' hge5 hle_sym
    have hns := r3_nonstar_props hB'c hB'C' hB'W hC'W hTB'p hTC'p hTBC'p hTB'i hTB'ns hlin' hno3'
    have hTBC_lin' : ∀ Z₁ ∈ TBC', ∀ Z₂ ∈ TBC', Z₁ ≠ Z₂ → (Z₁ ∩ Z₂).card ≤ 1 :=
      fun Z₁ h1 Z₂ h2 => hlin' Z₁ (mem_union_right _ h1) Z₂ (mem_union_right _ h2)
    have h9 : TBC'.card ≤ 9 := (r3_cross_bounds hB'c hC'c hB'C' hTBC_lin'
      (fun Z hZ => ⟨card_pos.mp (by rw [(hTBC'p Z hZ).2.1]; omega), card_pos.mp (by rw [(hTBC'p Z hZ).2.2.1]; omega)⟩)).1
    obtain ⟨F, _, _, _, hBF, hF2, hmust⟩ := hns.2.2 hge5
    by_cases hTB6 : TB'.card = 6
    · -- `TB' = 6`: if `TC' ≤ 2`, `6 + 2 + 9 = 17`; else pick distinct `Y₁, Y₂ ∈ TC'`, all `TBC'` hit both -> `TBC' ≤ 5`!
      by_cases hTC2 : TC'.card ≤ 2
      · omega
      · obtain ⟨Y₁, hY1, Y₂, hY2, hYne⟩ := one_lt_card.mp (by omega : 1 < TC'.card)
        have hY1nF : ¬ (Y₁ ∩ W ⊆ F) := fun h => by
          have : 0 < (TC'.filter (fun Y => Y ∩ W ⊆ F)).card := card_pos.mpr ⟨Y₁, mem_filter.mpr ⟨hY1, h⟩⟩
          omega
        have hY2nF : ¬ (Y₂ ∩ W ⊆ F) := fun h => by
          have : 0 < (TC'.filter (fun Y => Y ∩ W ⊆ F)).card := card_pos.mpr ⟨Y₂, mem_filter.mpr ⟨hY2, h⟩⟩
          omega
        have hsub : TBC' ⊆ TBC'.filter (fun Z => (Z ∩ Y₁).Nonempty ∧ (Z ∩ Y₂).Nonempty) := fun Z hZ => by
          have hZF : Disjoint Z F := by
            rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
            intro hne
            have : 0 < (TBC'.filter (fun Z => (Z ∩ F).Nonempty)).card := card_pos.mpr ⟨Z, mem_filter.mpr ⟨hZ, hne⟩⟩
            omega
          exact mem_filter.mpr ⟨hZ, by rw [inter_comm]; exact hmust Z hZ hZF Y₁ hY1 hY1nF,
            by rw [inter_comm]; exact hmust Z hZ hZF Y₂ hY2 hY2nF⟩
        have hle5 := (card_le_card hsub).trans (r3_tbc_hit_two_le_5 hB'c hC'c hB'C' hB'W hC'W
          (hTC'p Y₁ hY1) (hTC'p Y₂ hY2) hYne (hTC'i Y₁ hY1 Y₂ hY2)
          (hlin' Y₁ (mem_union_left _ (mem_union_right _ hY1)) Y₂ (mem_union_left _ (mem_union_right _ hY2)) hYne)
          hTBC'p hTBC_lin')
        omega
    · -- `TB' = 5`, `TC' ≤ 5`: if `TC' ≤ 2`, `5 + 2 + 9 = 16 ≤ 17`; else `≥ 2` blocks of `TC'` avoid `⊆ F`, so `TBC' ≤ 2 + 5 = 7`!
      have hTB5 : TB'.card = 5 := by have := hns.2.1; omega
      by_cases hTC2 : TC'.card ≤ 2
      · omega
      · let TCgood := TC'.filter (fun Y => ¬ (Y ∩ W ⊆ F))
        have hgood_ge2 : 2 ≤ TCgood.card := by
          have hsp := card_filter_add_card_filter_not (s := TC') (p := fun Y => Y ∩ W ⊆ F)
          dsimp only [TCgood]; omega
        obtain ⟨Y₁, hY1g, Y₂, hY2g, hYne⟩ := one_lt_card.mp (by omega : 1 < TCgood.card)
        have hY1 := (mem_filter.mp hY1g).1; have hY1nF := (mem_filter.mp hY1g).2
        have hY2 := (mem_filter.mp hY2g).1; have hY2nF := (mem_filter.mp hY2g).2
        have hsub : TBC'.filter (fun Z => ¬ (Z ∩ F).Nonempty) ⊆
            TBC'.filter (fun Z => (Z ∩ Y₁).Nonempty ∧ (Z ∩ Y₂).Nonempty) := fun Z hZ => by
          have hZTBC := (mem_filter.mp hZ).1
          have hZF : Disjoint Z F := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp (mem_filter.mp hZ).2)
          exact mem_filter.mpr ⟨hZTBC, by rw [inter_comm]; exact hmust Z hZTBC hZF Y₁ hY1 hY1nF,
            by rw [inter_comm]; exact hmust Z hZTBC hZF Y₂ hY2 hY2nF⟩
        have hle5 := (card_le_card hsub).trans (r3_tbc_hit_two_le_5 hB'c hC'c hB'C' hB'W hC'W
          (hTC'p Y₁ hY1) (hTC'p Y₂ hY2) hYne (hTC'i Y₁ hY1 Y₂ hY2)
          (hlin' Y₁ (mem_union_left _ (mem_union_right _ hY1)) Y₂ (mem_union_left _ (mem_union_right _ hY2)) hYne)
          hTBC'p hTBC_lin')
        have hspZ := card_filter_add_card_filter_not (s := TBC') (p := fun Z => (Z ∩ F).Nonempty)
        omega
  -- Dispatch the 4 cases: `(star/nonstar)` for `TB` × `(star/nonstar)` for `TC`!
  by_cases hTB_st : ∃ vB ∈ B, ∀ X ∈ TB, vB ∈ X
  · obtain ⟨vB, hvB, hTB_vB⟩ := hTB_st
    by_cases hTC_st : ∃ vC ∈ C, ∀ Y ∈ TC, vC ∈ Y
    · -- Case 2: BOTH stars!
      obtain ⟨vC, hvC, hTC_vC⟩ := hTC_st
      have hspB := (r3_star_pack hvB hBC hBW hCW
        (fun X hX => ⟨hTB_vB X hX, hTB_prop X hX⟩) hTBC_prop
        (fun E₁ h1 E₂ h2 => hall_lin E₁ (by rcases mem_union.mp h1 with h | h; exact mem_union_left _ (mem_union_left _ h); exact mem_union_right _ h)
          E₂ (by rcases mem_union.mp h2 with h | h; exact mem_union_left _ (mem_union_left _ h); exact mem_union_right _ h))).1
      have hspC := (r3_star_pack hvC hBC.symm hCW hBW
        (fun Y hY => ⟨hTC_vC Y hY, hTC_prop Y hY⟩)
        (fun Z hZ => ⟨(hTBC_prop Z hZ).1, (hTBC_prop Z hZ).2.2.1, (hTBC_prop Z hZ).2.1, by rw [union_comm C B]; exact (hTBC_prop Z hZ).2.2.2⟩)
        (fun E₁ h1 E₂ h2 => hall_lin E₁ (by rcases mem_union.mp h1 with h | h; exact mem_union_left _ (mem_union_right _ h); exact mem_union_right _ h)
          E₂ (by rcases mem_union.mp h2 with h | h; exact mem_union_left _ (mem_union_right _ h); exact mem_union_right _ h))).1
      have hcov4 := hcross.2.2.1 vB hvB vC hvC
      omega
    · -- Case 3b: `TB` star, `TC` non-star!
      have hle17 := hcase_nonstar_star hCc hBc hBC.symm hCW hBW hvB hTC_prop
        (fun X hX => ⟨hTB_vB X hX, hTB_prop X hX⟩)
        (fun Z hZ => ⟨(hTBC_prop Z hZ).1, (hTBC_prop Z hZ).2.2.1, (hTBC_prop Z hZ).2.1, by rw [union_comm C B]; exact (hTBC_prop Z hZ).2.2.2⟩)
        hTC_int hTC_st hall_lin_sym hno3_C
      omega
  · by_cases hTC_st : ∃ vC ∈ C, ∀ Y ∈ TC, vC ∈ Y
    · -- Case 3a: `TB` non-star, `TC` star!
      obtain ⟨vC, hvC, hTC_vC⟩ := hTC_st
      have hle17 := hcase_nonstar_star hBc hCc hBC hBW hCW hvC hTB_prop
        (fun Y hY => ⟨hTC_vC Y hY, hTC_prop Y hY⟩) hTBC_prop hTB_int hTB_st hall_lin hno3_B
      omega
    · -- Case 4: BOTH non-star!
      by_cases hboth4 : TB.card ≤ 4 ∧ TC.card ≤ 4
      · omega
      · by_cases hBgeC : TC.card ≤ TB.card
        · have hle17 := hcase_nonstar_both_ge5 hBc hCc hBC hBW hCW hTB_prop hTC_prop hTBC_prop
            hTB_int hTC_int hTB_st hTC_st hall_lin hno3_B (by omega) hBgeC
          omega
        · have hle17 := hcase_nonstar_both_ge5 hCc hBc hBC.symm hCW hBW hTC_prop hTB_prop
            (fun Z hZ => ⟨(hTBC_prop Z hZ).1, (hTBC_prop Z hZ).2.2.1, (hTBC_prop Z hZ).2.1, by rw [union_comm C B]; exact (hTBC_prop Z hZ).2.2.2⟩)
            hTC_int hTB_int hTC_st hTB_st hall_lin_sym hno3_C (by omega) (by omega)
          omega

/-- **MAIN CLOSURE 2 (`uniform_r3_n17_18_colorable`):**
For EVERY `n ∈ {17, 18}`, EVERY 3-uniform linear hypergraph `K` on `Fin n` is `n`-colorable! -/
theorem uniform_r3_n17_18_colorable {n : ℕ} (hn1 : 17 ≤ n) (hn2 : n ≤ 18)
    {K : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K, B.card = 3)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) :
    ∃ col : {A // A ∈ K} → Fin n,
      ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B := by
  have hhit0 : ∀ A ∈ K, ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card ≤ 21 := fun A hA => by
    have h1 := MaximalPeelUPlus.hitCount_le_uniform (by omega : 2 ≤ 3) hunif hlin hA
    have : (n - 3) / 2 ≤ 7 := by omega
    omega
  -- Helper 1: `40 ≤ K'.card` -> maximal `4`-matching (via `exists_min_hitCount_star` + `nu_le_2_r3_card_le_19`)!
  have hm4_of_ge40 : ∀ (K' : Finset (Finset (Fin n))),
      (∀ B ∈ K', B.card = 3) → (∀ B₁ ∈ K', ∀ B₂ ∈ K', B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) →
      40 ≤ K'.card →
      ∃ M : Finset (Finset (Fin n)),
        ((M ⊆ K' ∧ ∀ _A₀ ∈ M, ∀ _B₀ ∈ M, _A₀ ≠ _B₀ → Disjoint _A₀ _B₀) ∧
         ∀ _A₀ ∈ K' \ M, ∃ _E₀ ∈ M, (_A₀ ∩ _E₀).Nonempty) ∧ 4 ≤ M.card := by
    intro K' hu hl hge40
    obtain ⟨A, hAK', m, hm1, hm2, _, hDrm, _, hstar⟩ :=
      exists_min_hitCount_star (by omega : 2 ≤ 3) (U := univ) (card_pos.mp (by omega))
        (fun _ _ => subset_univ _) hu hl
    have hm_le8 : m ≤ 8 := by rw [card_univ, Fintype.card_fin] at hm2; omega
    have hdisj1 := card_disjoint_add_hitCount hAK' (card_pos.mp (by rw [hu A hAK']; omega))
    let K₁ := K'.filter (fun B => Disjoint A B)
    have hK₁_gt19 : 19 < K₁.card := by
      have hhit_le : ((K'.erase A).filter (fun B => (A ∩ B).Nonempty)).card + 21 ≤ K'.card := by
        interval_cases m <;> omega
      dsimp only [K₁]; omega
    have hex3 : ∃ B ∈ K₁, ∃ C ∈ K₁, ∃ D ∈ K₁, Disjoint B C ∧ Disjoint B D ∧ Disjoint C D := by
      by_contra hno3
      have hle19 := nu_le_2_r3_card_le_19 (U := univ \ A)
        (by rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hu A hAK']; omega)
        (fun B hB x hx => mem_sdiff.mpr ⟨mem_univ x, fun hxA => disjoint_left.mp (mem_filter.mp hB).2 hxA hx⟩)
        (fun B hB => hu B (mem_filter.mp hB).1)
        (fun B₁ h1 B₂ h2 => hl B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1)
        hno3
      dsimp only [K₁] at hK₁_gt19 hle19; omega
    obtain ⟨B, hBK₁, C, hCK₁, D, hDK₁, hBC, hBD, hCD⟩ := hex3
    have hBK' := (mem_filter.mp hBK₁).1; have hAB := (mem_filter.mp hBK₁).2
    have hCK' := (mem_filter.mp hCK₁).1; have hAC := (mem_filter.mp hCK₁).2
    have hDK' := (mem_filter.mp hDK₁).1; have hAD := (mem_filter.mp hDK₁).2
    have hne_of_disj : ∀ X Y : Finset (Fin n), X ∈ K' → Disjoint X Y → X ≠ Y := fun X Y hX hd e => by
      have : X = ∅ := disjoint_self.mp (e ▸ hd)
      have hc := hu X hX; rw [this] at hc; simp at hc
    have hM₀_card : ({A, B, C, D} : Finset (Finset (Fin n))).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hne_of_disj C D hCK' hCD]
      · simp [hne_of_disj B C hBK' hBC, hne_of_disj B D hBK' hBD]
      · simp [hne_of_disj A B hAK' hAB, hne_of_disj A C hAK' hAC, hne_of_disj A D hAK' hAD]
    have hM₀ : ({A, B, C, D} : Finset (Finset (Fin n))) ⊆ K' ∧
        ∀ X ∈ ({A, B, C, D} : Finset (Finset (Fin n))), ∀ Y ∈ ({A, B, C, D} : Finset (Finset (Fin n))),
          X ≠ Y → Disjoint X Y := by
      refine ⟨insert_subset hAK' (insert_subset hBK' (insert_subset hCK' (singleton_subset_iff.mpr hDK'))), ?_⟩
      intro X hX Y hY hne
      simp only [mem_insert, mem_singleton] at hX hY
      rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact hAB
      · exact hAC
      · exact hAD
      · exact hAB.symm
      · exact (hne rfl).elim
      · exact hBC
      · exact hBD
      · exact hAC.symm
      · exact hBC.symm
      · exact (hne rfl).elim
      · exact hCD
      · exact hAD.symm
      · exact hBD.symm
      · exact hCD.symm
      · exact (hne rfl).elim
    obtain ⟨M, hMmax, hsub⟩ := MaximalPeelUPlus.exists_maximal_matching_superset K' (K'.card - 4) {A, B, C, D}
      (by rw [hM₀_card]) hM₀
    exact ⟨M, hMmax, hM₀_card ▸ card_le_card hsub⟩
  -- Helper 2: `21 ≤ K'.card` -> maximal `3`-matching!
  have hm3_of_ge21 : ∀ (K' : Finset (Finset (Fin n))),
      (∀ B ∈ K', B.card = 3) → (∀ B₁ ∈ K', ∀ B₂ ∈ K', B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) →
      21 ≤ K'.card →
      ∃ M : Finset (Finset (Fin n)),
        ((M ⊆ K' ∧ ∀ _A₀ ∈ M, ∀ _B₀ ∈ M, _A₀ ≠ _B₀ → Disjoint _A₀ _B₀) ∧
         ∀ _A₀ ∈ K' \ M, ∃ _E₀ ∈ M, (_A₀ ∩ _E₀).Nonempty) ∧ 3 ≤ M.card := by
    intro K' hu hl hge21
    obtain ⟨A, hAK', m, hm1, hm2, _, hDrm, _, hstar⟩ :=
      exists_min_hitCount_star (by omega : 2 ≤ 3) (U := univ) (card_pos.mp (by omega))
        (fun _ _ => subset_univ _) hu hl
    have hm_le8 : m ≤ 8 := by rw [card_univ, Fintype.card_fin] at hm2; omega
    have hdisj1 := card_disjoint_add_hitCount hAK' (card_pos.mp (by rw [hu A hAK']; omega))
    have hK₁_gt7 : 7 < (K'.filter (fun B => Disjoint A B)).card := by
      have : ((K'.erase A).filter (fun B => (A ∩ B).Nonempty)).card + 9 ≤ K'.card := by
        interval_cases m <;> omega
      omega
    exact exists_maximal_m3_of_disj (by omega) hu hl hAK' (by change max ((n - 3 - 1) / 2) 7 < _; omega)
  -- Helper 3: `9 ≤ K'.card` -> maximal `2`-matching!
  have hm2_of_ge9 : ∀ (K' : Finset (Finset (Fin n))),
      (∀ B ∈ K', B.card = 3) → (∀ B₁ ∈ K', ∀ B₂ ∈ K', B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) →
      9 ≤ K'.card →
      ∃ M : Finset (Finset (Fin n)),
        ((M ⊆ K' ∧ ∀ _A₀ ∈ M, ∀ _B₀ ∈ M, _A₀ ≠ _B₀ → Disjoint _A₀ _B₀) ∧
         ∀ _A₀ ∈ K' \ M, ∃ _E₀ ∈ M, (_A₀ ∩ _E₀).Nonempty) ∧ 2 ≤ M.card := by
    intro K' hu hl hge9
    have hex2 : ∃ A ∈ K', ∃ B ∈ K', Disjoint A B := by
      by_contra hno2
      have hint : ∀ A ∈ K', ∀ B ∈ K', (A ∩ B).Nonempty := fun A hA B hB => by
        rw [← not_disjoint_iff_nonempty_inter]; intro hd; exact hno2 ⟨A, hA, B, hB, hd⟩
      have hle := MaximalPeelUPlus.pairwise_intersecting_card_le (n := n) (r := 3) (by omega)
        hu (fun _ _ => subset_univ _) hl hint
      rw [card_univ, Fintype.card_fin] at hle
      have : (n - 1) / 2 ≤ 8 := by omega
      omega
    obtain ⟨A, hAK', B, hBK', hAB⟩ := hex2
    have hne : A ≠ B := fun e => by
      have : A = ∅ := disjoint_self.mp (e ▸ hAB)
      have hc := hu A hAK'; rw [this] at hc; simp at hc
    have hM₀ : ({A, B} : Finset (Finset (Fin n))) ⊆ K' ∧
        ∀ X ∈ ({A, B} : Finset (Finset (Fin n))), ∀ Y ∈ ({A, B} : Finset (Finset (Fin n))),
          X ≠ Y → Disjoint X Y := by
      refine ⟨insert_subset hAK' (singleton_subset_iff.mpr hBK'), fun X hX Y hY hXY => ?_⟩
      simp only [mem_insert, mem_singleton] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact (hXY rfl).elim
      · exact hAB
      · exact hAB.symm
      · exact (hXY rfl).elim
    obtain ⟨M, hMmax, hsub⟩ := MaximalPeelUPlus.exists_maximal_matching_superset K' (K'.card - 2) {A, B}
      (by rw [card_pair hne]) hM₀
    exact ⟨M, hMmax, by have := card_le_card hsub; rw [card_pair hne] at this; exact this⟩
  interval_cases n
  · -- `n = 17`: `|K| ≤ 44` via `card_le_44_of_r3_n17`, peel `[4, 4, 3×6]` (`T = 8`) down to `18 = 2*9`, `D = 13`!
    have hK44 : K.card ≤ 44 := card_le_44_of_r3_n17 hunif hlin
    let cap_at : ℕ → ℕ := fun j => if j < 2 then 44 - 4 * j else 36 - 3 * (j - 2)
    have hres := peel_maximal_steps (n := 17) (r := 3) cap_at 8 0 21 K hunif hlin hhit0
      (by simpa [cap_at] using hK44)
      (fun j _ hj K' hu hl _ hgt hle' => by
        dsimp only [cap_at] at hgt hle'
        by_cases hge40 : 40 ≤ K'.card
        · obtain ⟨M, hM, hM4⟩ := hm4_of_ge40 K' hu hl hge40
          exact ⟨M, hM, by dsimp only [cap_at]; split_ifs at hgt hle' ⊢ <;> omega⟩
        · by_cases hge21 : 21 ≤ K'.card
          · obtain ⟨M, hM, hM3⟩ := hm3_of_ge21 K' hu hl hge21
            exact ⟨M, hM, by dsimp only [cap_at]; split_ifs at hgt hle' ⊢ <;> omega⟩
          · have hge9 : 9 ≤ K'.card := by split_ifs at hgt <;> omega
            obtain ⟨M, hM, hM2⟩ := hm2_of_ge9 K' hu hl hge9
            exact ⟨M, hM, by dsimp only [cap_at]; split_ifs at hgt hle' ⊢ <;> omega⟩)
      (fun K' hu hl hh hc => pair_color_r3_k9_D13 (by omega) hu hl hh
        (by dsimp only [cap_at] at hc; norm_num at hc; exact hc))
      (by omega)
    simpa using hres
  · -- `n = 18`: `|K| ≤ 48`, peel `[4, 4, 4, 3×6]` (`T = 9`) down to `18 = 2*9`, `D = 12 ≤ 13`!
    have hK48 : K.card ≤ 48 := by
      have h1 := MaximalPeelUPlus.card_le_of_uniform_linear (by omega : 2 ≤ 3) hunif hlin
      norm_num at h1; exact h1
    let cap_at : ℕ → ℕ := fun j => if j < 3 then 48 - 4 * j else 36 - 3 * (j - 3)
    have hres := peel_maximal_steps (n := 18) (r := 3) cap_at 9 0 21 K hunif hlin hhit0
      (by simpa [cap_at] using hK48)
      (fun j _ hj K' hu hl _ hgt hle' => by
        dsimp only [cap_at] at hgt hle'
        by_cases hge40 : 40 ≤ K'.card
        · obtain ⟨M, hM, hM4⟩ := hm4_of_ge40 K' hu hl hge40
          exact ⟨M, hM, by dsimp only [cap_at]; split_ifs at hgt hle' ⊢ <;> omega⟩
        · by_cases hge21 : 21 ≤ K'.card
          · obtain ⟨M, hM, hM3⟩ := hm3_of_ge21 K' hu hl hge21
            exact ⟨M, hM, by dsimp only [cap_at]; split_ifs at hgt hle' ⊢ <;> omega⟩
          · have hge9 : 9 ≤ K'.card := by split_ifs at hgt <;> omega
            obtain ⟨M, hM, hM2⟩ := hm2_of_ge9 K' hu hl hge9
            exact ⟨M, hM, by dsimp only [cap_at]; split_ifs at hgt hle' ⊢ <;> omega⟩)
      (fun K' hu hl hh hc => pair_color_r3_k9_D13 (by omega) hu hl
        (fun A hA => (hh A hA).trans (by omega))
        (by dsimp only [cap_at] at hc; norm_num at hc; exact hc))
      (by omega)
    simpa using hres

/-- Direct corollary for `r = 3, n = 17`. -/
theorem uniform_r3_n17_colorable {K : Finset (Finset (Fin 17))}
    (hunif : ∀ B ∈ K, B.card = 3)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) :
    ∃ col : {A // A ∈ K} → Fin 17,
      ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B :=
  uniform_r3_n17_18_colorable (by omega) (by omega) hunif hlin

/-- Direct corollary for `r = 3, n = 18`. -/
theorem uniform_r3_n18_colorable {K : Finset (Finset (Fin 18))}
    (hunif : ∀ B ∈ K, B.card = 3)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) :
    ∃ col : {A // A ∈ K} → Fin 18,
      ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B :=
  uniform_r3_n17_18_colorable (by omega) (by omega) hunif hlin

/-! ## Section 4: Universal All-`r >= 8` `3.000 r²` Full Steiner Closure (`B_bound(4) + B_bound(3) + U+`) -/

/-- **UNIVERSAL `3.000 r²` CLOSURE (`uniform_all_r_3r2_closure`):**
For EVERY `r ≥ 8` and EVERY `n` with `r² + 1 ≤ n` and
`n² + 3 r⁴ + 12 r² ≤ (4 r² - 8 r + 1) n + 10 r³ + 9 r` (approaching `3.000 r²` as `r → ∞`,
strictly beating `φ² r² ≈ 2.618 r²`!), EVERY `r`-uniform linear hypergraph `K` on `Fin n`
is `n`-colorable via two-stage maximal `4`-matching + `3`-matching peeling + `U+`! -/
theorem uniform_all_r_3r2_closure {n r : ℕ} (hr : 8 ≤ r)
    (hn_lo : r * r + 1 ≤ n)
    (hn_hi : n * n + 3 * r * r * r * r + 12 * r * r ≤ (4 * r * r - 8 * r + 1) * n + 10 * r * r * r + 9 * r)
    {K : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K, B.card = r)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) :
    ∃ col : {A // A ∈ K} → Fin n,
      ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B := by
  by_cases hn_le2 : n ≤ 2 * r * r
  · exact MaximalPeelUPlus.uniform_all_r_le_2r2 (by omega) hn_lo hn_le2 hunif hlin
  have hn_gt2 : 2 * r * r < n := by omega
  have hr_rr : r ≤ r * r := by nlinarith only [hr]
  have h8r_4rr : 8 * r ≤ 4 * r * r := by nlinarith only [hr]
  have hr_le_n : r ≤ n := by nlinarith only [hr, hn_lo]
  have hn_lt3 : n < 3 * r * r := by
    by_contra hge3
    push Not at hge3
    have hprod : (0 : ℤ) ≤ ((n : ℤ) - 3 * (r : ℤ) ^ 2) * ((n : ℤ) - (r : ℤ) ^ 2) :=
      mul_nonneg (by zify at hge3 ⊢; nlinarith only [hge3]) (by zify at hge3 hr ⊢; nlinarith only [hge3, hr])
    zify [h8r_4rr] at hn_hi hge3 hr ⊢
    nlinarith only [hn_hi, hprod, hge3, hr]
  let L := r * r - r + 1
  let D₀ := r * ((n - r) / (r - 1))
  have hL_ge0 : (n - 1) / (r - 1) ≤ L := by
    refine Nat.div_le_of_le_mul ?_
    dsimp only [L]
    zify [show 1 ≤ r by omega, show 1 ≤ n by omega, hr_rr] at hn_lt3 hr ⊢
    nlinarith only [hn_lt3, hr]
  have hL_ge1 : (n - r - 1) / (r - 1) ≤ L := (Nat.div_le_div_right (by omega)).trans hL_ge0
  have hL_ge2 : (n - 2 * r - 1) / (r - 1) ≤ L := (Nat.div_le_div_right (by omega)).trans hL_ge0
  have hmax0 : max ((n - 1) / (r - 1)) L = L := max_eq_right hL_ge0
  have hmax1 : max ((n - r - 1) / (r - 1)) L = L := max_eq_right hL_ge1
  have hmax2 : max ((n - 2 * r - 1) / (r - 1)) L = L := max_eq_right hL_ge2
  have hhit0 : ∀ A ∈ K, ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card ≤ D₀ :=
    fun A hA => MaximalPeelUPlus.hitCount_le_uniform (by omega) hunif hlin hA
  have hD0_ub : (r - 1) * D₀ ≤ r * (n - r) := by
    dsimp only [D₀]
    calc (r - 1) * (r * ((n - r) / (r - 1))) = r * (((n - r) / (r - 1)) * (r - 1)) := by ring
      _ ≤ r * (n - r) := Nat.mul_le_mul_left r (Nat.div_mul_le_self _ _)
  have hD0_lb : r * (n - r) ≤ (r - 1) * D₀ + r * (r - 1) := by
    have hmod := Nat.div_add_mod (n - r) (r - 1)
    have hlt := Nat.mod_lt (n - r) (by omega : 0 < r - 1)
    dsimp only [D₀]
    have hmul : r * (n - r) = (r - 1) * (r * ((n - r) / (r - 1))) + r * ((n - r) % (r - 1)) := by
      calc r * (n - r) = r * ((r - 1) * ((n - r) / (r - 1)) + (n - r) % (r - 1)) := by rw [hmod]
        _ = (r - 1) * (r * ((n - r) / (r - 1))) + r * ((n - r) % (r - 1)) := by ring
    have hle : r * ((n - r) % (r - 1)) ≤ r * (r - 1) := Nat.mul_le_mul_left r (le_of_lt hlt)
    omega
  have hKmul : r * (r - 1) * K.card ≤ n * (n - 1) := by
    have hKcard := MaximalPeelUPlus.card_le_of_uniform_linear (by omega : 2 ≤ r) hunif hlin
    have h1 : r * K.card ≤ n * ((n - 1) / (r - 1)) := (Nat.mul_le_mul_left r hKcard).trans (Nat.mul_div_le _ _)
    have h2 : (r - 1) * (r * K.card) ≤ n * (((n - 1) / (r - 1)) * (r - 1)) := by
      calc (r - 1) * (r * K.card) ≤ (r - 1) * (n * ((n - 1) / (r - 1))) := Nat.mul_le_mul_left _ h1
        _ = n * (((n - 1) / (r - 1)) * (r - 1)) := by ring
    have h3 : n * (((n - 1) / (r - 1)) * (r - 1)) ≤ n * (n - 1) :=
      Nat.mul_le_mul_left n (Nat.div_mul_le_self _ _)
    calc r * (r - 1) * K.card = (r - 1) * (r * K.card) := by ring
      _ ≤ n * (n - 1) := h2.trans h3
  -- Core polynomial consequences `Q1` and `Q2`!
  have hQ1 : K.card + 4 * D₀ + 3 * L + 6 ≤ 8 * n := by
    have hmul : r * (r - 1) * (K.card + 4 * D₀ + 3 * L + 6) ≤ r * (r - 1) * (8 * n) := by
      dsimp only [L]
      have hD4 : r * (r - 1) * (4 * D₀) ≤ 4 * r * r * (n - r) := by
        calc r * (r - 1) * (4 * D₀) = 4 * r * ((r - 1) * D₀) := by ring
          _ ≤ 4 * r * (r * (n - r)) := Nat.mul_le_mul_left _ hD0_ub
          _ = 4 * r * r * (n - r) := by ring
      zify [show 1 ≤ r by omega, show 1 ≤ n by omega, hr_rr, h8r_4rr, hr_le_n] at hKmul hD4 hn_hi hr ⊢
      nlinarith only [hKmul, hD4, hn_hi, hr]
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) (by omega))
  have hQ2 : K.card + 2 * D₀ + L + 2 * (r * r) + 4 ≤ 6 * n := by
    have hmul : r * (r - 1) * (K.card + 2 * D₀ + L + 2 * (r * r) + 4) ≤ r * (r - 1) * (6 * n) := by
      dsimp only [L]
      have hD2 : r * (r - 1) * (2 * D₀) ≤ 2 * r * r * (n - r) := by
        calc r * (r - 1) * (2 * D₀) = 2 * r * ((r - 1) * D₀) := by ring
          _ ≤ 2 * r * (r * (n - r)) := Nat.mul_le_mul_left _ hD0_ub
          _ = 2 * r * r * (n - r) := by ring
      zify [show 1 ≤ r by omega, show 1 ≤ n by omega, hr_rr, h8r_4rr, hr_le_n] at hKmul hD2 hn_hi hn_gt2 hr ⊢
      nlinarith only [hKmul, hD2, hn_hi, hn_gt2, hr]
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) (by omega))
  have hloss_le : (r * r + 2 * ((r - 1) * (r - 1))) / 3 ≤ L := by
    dsimp only [L]
    have h1 : r * r + 2 * ((r - 1) * (r - 1)) ≤ 3 * (r * r - r + 1) := by
      zify [show 1 ≤ r by omega, hr_rr]; nlinarith only [hr]
    exact Nat.div_le_of_le_mul (by omega)
  have hhalf_le : (r * r) / 2 + 2 ≤ L := by
    dsimp only [L]
    have h1 : r * r + 4 ≤ 2 * (r * r - r + 1) := by zify [hr_rr]; nlinarith only [hr]
    omega
  have h2n_le_D0L : 2 * n ≤ 2 * D₀ + L + 1 := by
    have hmul : (r - 1) * (2 * n) ≤ (r - 1) * (2 * D₀ + L + 1) := by
      dsimp only [L]
      zify [show 1 ≤ r by omega, hr_rr, hr_le_n] at hD0_lb hn_gt2 hr ⊢
      nlinarith only [hD0_lb, hn_gt2, hr]
    exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < r - 1)
  by_cases hle2n : K.card ≤ 2 * n
  · have hD0L_lt : D₀ + L < 2 * n := by
      have hmul : (r - 1) * (D₀ + L) < (r - 1) * (2 * n) := by
        dsimp only [L]
        zify [show 1 ≤ r by omega, hr_rr, hr_le_n] at hD0_ub hn_gt2 hr ⊢
        nlinarith only [hD0_ub, hn_gt2, hr]
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact MaximalPeelUPlus.maximal_peel_uplus_closed_form (T := 0) (by omega) hunif hlin
      (by rw [zero_add, hmax0]; dsimp only [L]; omega)
      (by dsimp only [D₀] at hD0L_lt; omega)
      (Or.inl (by omega))
      (by dsimp only [D₀] at hD0L_lt; omega)
      (by rw [zero_add, hmax1]; dsimp only [D₀] at hD0L_lt; omega)
      (by omega)
  let T := K.card - 2 * n
  have hT_def : K.card = 2 * n + T := by omega
  let t₃_min := 2 * D₀ + L + 1 - 2 * n
  have ht3m_def : 2 * n + t₃_min = 2 * D₀ + L + 1 := by omega
  by_cases hT_small : T ≤ t₃_min
  · -- Pure `3`-matching peeling (`T` steps) + `U+`!
    have hT_D0L : T + D₀ + L + 2 ≤ 2 * n := by omega
    have hT_rr : T + r * r < n := by omega
    exact MaximalPeelUPlus.maximal_peel_uplus_closed_form (T := T) (by omega) hunif hlin
      (by rw [hmax0]; dsimp only [L]; omega)
      (by dsimp only [D₀] at hT_D0L; omega)
      (Or.inl hT_rr)
      (by dsimp only [D₀] at hT_D0L; omega)
      (by rw [hmax1]; dsimp only [D₀] at hT_D0L; omega)
      (le_of_eq hT_def)
  · -- Two-stage maximal peeling: `t₄` `4`-matchings via `B_bound(4)` + `t₃` `3`-matchings via `B_bound(3)` + `U+`!
    let t₄ := (T - t₃_min) / 2
    let t₃ := T - 2 * t₄
    let S := t₄ + t₃
    have ht_eq : 2 * t₄ + t₃ = T := by omega
    have ht3_ge : t₃_min ≤ t₃ := by omega
    have ht3_le : t₃ ≤ t₃_min + 1 := by omega
    have h2S_le : 2 * S ≤ T + t₃_min + 1 := by omega
    have hCf_gt_rr : r * r < n - S := by omega
    have h2Cf_Df : (D₀ - S) + L + 2 ≤ 2 * (n - S) := by omega
    have hS_lt_n : S < n := by omega
    let cap_at : ℕ → ℕ := fun j => if j < t₄ then K.card - 4 * j else (K.card - 4 * t₄) - 3 * (j - t₄)
    have hres := peel_maximal_steps (n := n) (r := r) cap_at S 0 D₀ K hunif hlin hhit0
      (by dsimp only [cap_at]; split_ifs <;> omega)
      (fun j _ hj K' hu hl hh hgt hle' => by
        dsimp only [cap_at] at hgt hle'
        by_cases hj4 : j < t₄ ∧ cap_at (j + 1) + 4 ≤ K'.card
        · -- `B_bound(4)`: `K'.card > 2 + 2*(D₀ - j) + L` => pick `A₁ ⊥ A₂`, then `K₂.card > L` => `4`-matching!
          have hK'_gt : 2 + 2 * (D₀ - j) + L < K'.card := by
            have hc1 : cap_at (j + 1) + 4 = K.card - 4 * j := by dsimp only [cap_at]; split_ifs <;> omega
            omega
          have hex2 : ∃ A₁ ∈ K', ∃ A₂ ∈ K', Disjoint A₁ A₂ := by
            by_contra hno2
            have hint : ∀ A ∈ K', ∀ B ∈ K', (A ∩ B).Nonempty := fun A hA B hB => by
              rw [← not_disjoint_iff_nonempty_inter]; intro hd; exact hno2 ⟨A, hA, B, hB, hd⟩
            have hle := MaximalPeelUPlus.pairwise_intersecting_card_le (n := n) (r := r) (by omega)
              hu (fun _ _ => subset_univ _) hl hint
            rw [card_univ, Fintype.card_fin, hmax0] at hle; omega
          obtain ⟨A₁, hA1, A₂, hA2, hA12⟩ := hex2
          have hK2_gt : L < ((K'.filter (fun B => Disjoint A₁ B)).filter (fun B => Disjoint A₂ B)).card := by
            have hcov : K' ⊆ ((K'.filter (fun B => Disjoint A₁ B)).filter (fun B => Disjoint A₂ B)) ∪
                ({A₁, A₂} ∪ ((K'.erase A₁).filter (fun B => (A₁ ∩ B).Nonempty)) ∪
                  ((K'.erase A₂).filter (fun B => (A₂ ∩ B).Nonempty))) := by
              intro B hBK'
              by_cases hB1 : B = A₁
              · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (by rw [hB1]; exact mem_insert_self _ _)))
              · by_cases hB2 : B = A₂
                · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (by rw [hB2]; exact mem_insert_of_mem (mem_singleton_self _))))
                · by_cases h1 : (A₁ ∩ B).Nonempty
                  · exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hB1, hBK'⟩, h1⟩)))
                  · by_cases h2 : (A₂ ∩ B).Nonempty
                    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hB2, hBK'⟩, h2⟩))
                    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hBK',
                        disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h1)⟩,
                        disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h2)⟩)
            have h1 := (card_le_card hcov).trans (card_union_le _ _)
            have h2 := card_union_le ({A₁, A₂} ∪ (K'.erase A₁).filter (fun B => (A₁ ∩ B).Nonempty))
              ((K'.erase A₂).filter (fun B => (A₂ ∩ B).Nonempty))
            have h3 := card_union_le ({A₁, A₂} : Finset (Finset (Fin n))) ((K'.erase A₁).filter (fun B => (A₁ ∩ B).Nonempty))
            have h4 : ({A₁, A₂} : Finset (Finset (Fin n))).card ≤ 2 := card_le_two
            have hd1 := hh A₁ hA1; have hd2 := hh A₂ hA2
            omega
          obtain ⟨M, hMmax, hM4⟩ := exists_maximal_m4_of_two_steps (by omega) hu hl hA1 hA2 hA12 (by rw [hmax2]; exact hK2_gt)
          exact ⟨M, hMmax, by dsimp only [cap_at]; split_ifs at hgt hle' ⊢ <;> omega⟩
        · -- `B_bound(3)`: `K'.card ≤ cap_at (j + 1) + 3` and `K'.card > 1 + (D₀ - j) + L` => `3`-matching!
          have hK'_gt : 1 + (D₀ - j) + L < K'.card := by
            split_ifs at hgt <;> omega
          obtain ⟨A, hAK'⟩ := card_pos.mp (by omega : 0 < K'.card)
          have hdisj := card_disjoint_add_hitCount hAK' (card_pos.mp (by rw [hu A hAK']; omega))
          have hhitA := hh A hAK'
          obtain ⟨M, hMmax, hM3⟩ := exists_maximal_m3_of_disj (by omega) hu hl hAK' (by rw [hmax1]; omega)
          exact ⟨M, hMmax, by dsimp only [cap_at] at hj4 ⊢; split_ifs at hj4 hgt hle' ⊢ <;> omega⟩)
      (fun K' hu hl hh hc => by
        have hK'_le : K'.card ≤ 2 * (n - S) := by
          rw [Nat.zero_add] at hc
          dsimp only [cap_at] at hc
          rw [if_neg (by omega : ¬ S < t₄)] at hc
          omega
        refine MaximalPeelUPlus.pair_color_of_hit_drop (by omega) hu hl
          (by rw [Nat.zero_add]; exact hK'_le) hh
          (by rw [Nat.zero_add, hmax0]; dsimp only [L]; omega)
          (by rw [Nat.zero_add]; omega) (Or.inl (by rw [Nat.zero_add]; exact hCf_gt_rr)) ?_
        intro qb dm hq hd hprod
        have hsum_le : qb + dm - 1 ≤ r * r / 2 + 2 := by
          have h2 : 2 * (qb + dm) ≤ qb * dm + 4 := by nlinarith only [hq, hd]
          omega
        rw [Nat.zero_add]; omega)
      (by omega)
    simpa using hres

/-- Clean linear-in-`n` corollary of `uniform_all_r_3r2_closure`:
ALL `r ≥ 8` and ALL `r² + 1 ≤ n ≤ 3 r² - 7 r - 2` (`→ 3.000 r²`!) are 100% closed! -/
theorem uniform_all_r_le_3r2_sub_7r {n r : ℕ} (hr : 8 ≤ r)
    (hn_lo : r * r + 1 ≤ n) (hn_hi : n ≤ 3 * r * r - 7 * r - 2)
    {K : Finset (Finset (Fin n))}
    (hunif : ∀ B ∈ K, B.card = r)
    (hlin : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) :
    ∃ col : {A // A ∈ K} → Fin n,
      ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B := by
  refine uniform_all_r_3r2_closure hr hn_lo ?_ hunif hlin
  have h8r_4rr : 8 * r ≤ 4 * r * r := by nlinarith only [hr]
  have h7r_3rr : 7 * r ≤ 3 * r * r := by nlinarith only [hr]
  have h2_sub : 2 ≤ 3 * r * r - 7 * r := by
    have : 7 * r + 2 ≤ 3 * r * r := by nlinarith only [hr]
    omega
  zify [h8r_4rr, h7r_3rr, h2_sub] at hn_lo hn_hi hr ⊢
  have h1 : (n : ℤ) - (3 * (r : ℤ) ^ 2 - 7 * (r : ℤ) - 2) ≤ 0 := by linarith
  have h2 : (0 : ℤ) ≤ (n : ℤ) - ((r : ℤ) ^ 2 - (r : ℤ) + 3) := by nlinarith only [hn_lo, hr]
  have hprod : ((n : ℤ) - (3 * (r : ℤ) ^ 2 - 7 * (r : ℤ) - 2)) * ((n : ℤ) - ((r : ℤ) ^ 2 - (r : ℤ) + 3)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h1 h2
  nlinarith only [hprod, hr]

end E19Wave7Finite

namespace E19Wave9OneMove

open Finset
open scoped Classical

/-- Purely def-free 25-line sorting equivalence: for any finite set `S` of cardinality `m`
and any `f : α → ℕ`, there is a bijection `e : Fin m ≃ S` with `i ≤ j → f (e i) ≤ f (e j)`. -/
private lemma exists_monotone_equiv_fin {α : Type*} :
    ∀ (m : ℕ) (S : Finset α) (f : α → ℕ), S.card = m →
      ∃ e : Fin m ≃ {x // x ∈ S}, ∀ i j : Fin m, i ≤ j → f (e i).1 ≤ f (e j).1 := by
  intro m
  induction m with
  | zero =>
    intro S _ hcard
    have hSe : S = ∅ := card_eq_zero.mp hcard
    have : IsEmpty {x // x ∈ S} := ⟨fun x => notMem_empty x.1 (hSe ▸ x.2)⟩
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) {x // x ∈ S}, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro S f hcard
    have hne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨xmax, hxmaxS, hxmax⟩ := exists_max_image S f hne
    have hcard' : (S.erase xmax).card = m := by
      rw [card_erase_of_mem hxmaxS, hcard]; omega
    obtain ⟨e', he'⟩ := ih (S.erase xmax) f hcard'
    let toFun : Fin (m + 1) → {x // x ∈ S} := fun i =>
      if h : i.1 < m then ⟨(e' ⟨i.1, h⟩).1, erase_subset xmax S (e' ⟨i.1, h⟩).2⟩
      else ⟨xmax, hxmaxS⟩
    let invFun : {x // x ∈ S} → Fin (m + 1) := fun y =>
      if h : y.1 = xmax then ⟨m, Nat.lt_succ_self m⟩
      else ⟨(e'.symm ⟨y.1, mem_erase.mpr ⟨h, y.2⟩⟩).1,
        Nat.lt_trans (e'.symm ⟨y.1, mem_erase.mpr ⟨h, y.2⟩⟩).isLt (Nat.lt_succ_self m)⟩
    have hleft : Function.LeftInverse invFun toFun := by
      intro i
      dsimp only [toFun, invFun]
      by_cases hi : i.1 < m
      · rw [dif_pos hi]
        have hne_max : (e' ⟨i.1, hi⟩).1 ≠ xmax := (mem_erase.mp (e' ⟨i.1, hi⟩).2).1
        rw [dif_neg hne_max]
        apply Fin.ext
        have hsub : (⟨(e' ⟨i.1, hi⟩).1, mem_erase.mpr ⟨hne_max, erase_subset xmax S (e' ⟨i.1, hi⟩).2⟩⟩ :
            {x // x ∈ S.erase xmax}) = e' ⟨i.1, hi⟩ := Subtype.ext rfl
        rw [hsub, Equiv.symm_apply_apply]
      · rw [dif_neg hi, dif_pos rfl]
        apply Fin.ext; dsimp only; omega
    have hright : Function.RightInverse invFun toFun := by
      intro y
      dsimp only [toFun, invFun]
      by_cases hy : y.1 = xmax
      · rw [dif_pos hy, dif_neg (Nat.lt_irrefl m)]
        exact Subtype.ext hy.symm
      · rw [dif_neg hy]
        have hlt : (e'.symm ⟨y.1, mem_erase.mpr ⟨hy, y.2⟩⟩).1 < m :=
          (e'.symm ⟨y.1, mem_erase.mpr ⟨hy, y.2⟩⟩).isLt
        rw [dif_pos hlt]
        apply Subtype.ext
        have hfin : (⟨(e'.symm ⟨y.1, mem_erase.mpr ⟨hy, y.2⟩⟩).1, hlt⟩ : Fin m) =
            e'.symm ⟨y.1, mem_erase.mpr ⟨hy, y.2⟩⟩ := Fin.ext rfl
        rw [hfin, Equiv.apply_symm_apply]
    refine ⟨⟨toFun, invFun, hleft, hright⟩, ?_⟩
    intro i j hij
    change f (toFun i).1 ≤ f (toFun j).1
    dsimp only [toFun]
    by_cases hj : j.1 < m
    · have hi : i.1 < m := lt_of_le_of_lt hij hj
      rw [dif_pos hi, dif_pos hj]
      exact he' ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
    · rw [dif_neg hj]
      by_cases hi : i.1 < m
      · rw [dif_pos hi]
        exact hxmax _ (erase_subset xmax S (e' ⟨i.1, hi⟩).2)
      · rw [dif_neg hi]

/-- Double counting `∑ v, deg_K(v) = ∑ A ∈ K, A.card`. -/
private lemma sum_deg_eq_sum_card_w9 {n : ℕ} (K : Finset (Finset (Fin n))) :
    ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card = ∑ A ∈ K, A.card := by
  calc ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card
      = ∑ v : Fin n, ∑ A ∈ K, if v ∈ A then 1 else 0 := by
          refine sum_congr rfl fun v _ => by rw [card_filter]
    _ = ∑ A ∈ K, ∑ v : Fin n, if v ∈ A then 1 else 0 := sum_comm
    _ = ∑ A ∈ K, A.card := by
          refine sum_congr rfl fun A _ => by rw [← card_filter]; congr 1; ext v; simp

/-- Linearity degree bound in `K`: `deg_K(v) ≤ (n - 1) / (r - 1)`. -/
private lemma vertex_deg_le_div_w9 {n r : ℕ} (hr : 2 ≤ r) (K : Finset (Finset (Fin n)))
    (unif : ∀ A ∈ K, A.card = r)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) (v : Fin n) :
    (K.filter (fun A => v ∈ A)).card ≤ (n - 1) / (r - 1) := by
  let S := K.filter (fun A => v ∈ A)
  have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase v) := by
    intro A hA B hB hne
    refine disjoint_left.mpr fun w hwA hwB => ?_
    have hvw : w ≠ v := (mem_erase.mp hwA).1
    have hsub : ({v, w} : Finset (Fin n)) ⊆ A ∩ B :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hwA).2, (mem_erase.mp hwB).2⟩))
    have hle := (card_le_card hsub).trans (linear A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hne)
    rw [card_pair hvw.symm] at hle; omega
  have hsub_u : S.biUnion (fun A => A.erase v) ⊆ univ.erase v := by
    intro w hw; obtain ⟨A, _, hwA⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨(mem_erase.mp hwA).1, mem_univ w⟩
  have hbi := card_biUnion hpw
  have hle_u := card_le_card hsub_u
  rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hle_u
  have hsum : ∑ A ∈ S, (A.erase v).card = S.card * (r - 1) := by
    calc ∑ A ∈ S, (A.erase v).card = ∑ _A ∈ S, (r - 1) :=
          sum_congr rfl fun A hA => by rw [card_erase_of_mem (mem_filter.mp hA).2, unif A (mem_filter.mp hA).1]
      _ = S.card * (r - 1) := by simp
  exact (Nat.le_div_iff_mul_le (by omega : 0 < r - 1)).mpr (by rw [← hsum, ← hbi]; exact hle_u)

/-- **Core 1-MOVE Extension Lemma (ALL `r ≥ 3`, ALL `n`, ZERO casework):**
Given `T ∈ K` and a proper `n`-coloring of `K' = K.erase T`, EITHER `K` is properly `n`-colorable
(via a 0-move or 1-move recoloring at `T`) OR the degree-sum `D := ∑ v ∈ T, deg_{K'}(v)` satisfies
`2 * n * n ≤ r * r * (K.card - 1) + (n - r) * D`! -/
theorem one_move_extend_or_bound {n r : ℕ} (hr : 3 ≤ r)
    (K : Finset (Finset (Fin n))) (T : Finset (Fin n)) (hTK : T ∈ K)
    (unif : ∀ A ∈ K, A.card = r)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcol' : ∃ c : {A // A ∈ K.erase T} → Fin n,
      ∀ A B : {A // A ∈ K.erase T}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    (∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∨
    2 * n * n ≤ r * r * (K.card - 1) + (n - r) * (∑ v ∈ T, ((K.erase T).filter (fun B => v ∈ B)).card) := by
  let K' := K.erase T
  obtain ⟨c, hc⟩ := hcol'
  have hTr : T.card = r := unif T hTK
  have hrn : r ≤ n := by
    have h1 := card_le_card (subset_univ T)
    rw [hTr, card_univ, Fintype.card_fin] at h1; exact h1
  -- Case 1: `T` has a free color `γ` (0-move!)
  by_cases h0 : ∃ γ : Fin n, ∀ B : {A // A ∈ K'}, c B = γ → Disjoint T B.1
  · left
    obtain ⟨γ, hγ⟩ := h0
    refine ⟨fun X => if h : X.1 = T then γ else c ⟨X.1, mem_erase.mpr ⟨h, X.2⟩⟩, ?_⟩
    intro X Y hXY hinter heq
    have hXYv : X.1 ≠ Y.1 := fun e => hXY (Subtype.ext e)
    by_cases hX : X.1 = T <;> by_cases hY : Y.1 = T
    · exact hXYv (hX.trans hY.symm)
    · simp only [dif_pos hX, dif_neg hY] at heq
      exact not_disjoint_iff_nonempty_inter.mpr (hX ▸ hinter) (hγ ⟨Y.1, mem_erase.mpr ⟨hY, Y.2⟩⟩ heq.symm)
    · simp only [dif_neg hX, dif_pos hY] at heq
      have hinter' : (T ∩ X.1).Nonempty := by rw [inter_comm, ← hY]; exact hinter
      exact not_disjoint_iff_nonempty_inter.mpr hinter' (hγ ⟨X.1, mem_erase.mpr ⟨hX, X.2⟩⟩ heq)
    · simp only [dif_neg hX, dif_neg hY] at heq
      exact hc ⟨X.1, mem_erase.mpr ⟨hX, X.2⟩⟩ ⟨Y.1, mem_erase.mpr ⟨hY, Y.2⟩⟩
        (fun e => hXYv (congrArg (fun z : {A // A ∈ K'} => z.1) e)) hinter heq
  -- Case 2: Some unique blocker `B ∈ K'` of `T` (color `α`) has a free color `γ` (1-move!)
  by_cases h1 : ∃ (α : Fin n) (B : {A // A ∈ K'}),
      c B = α ∧ (T ∩ B.1).Nonempty ∧
      (∀ E : {A // A ∈ K'}, c E = α → (T ∩ E.1).Nonempty → E = B) ∧
      ∃ γ : Fin n, ∀ E : {A // A ∈ K'}, c E = γ → Disjoint B.1 E.1
  · left
    obtain ⟨α, B, hBα, _, hBuniq, γ, hγ⟩ := h1
    have hαγ : α ≠ γ := by
      intro heq
      have hdisj := hγ B (hBα.trans heq)
      have hBne : B.1.Nonempty := card_pos.mp (by rw [unif B.1 (erase_subset _ _ B.2)]; omega)
      obtain ⟨w, hw⟩ := hBne
      exact disjoint_left.mp hdisj hw hw
    refine ⟨fun X => if hT : X.1 = T then α
      else if hB : X.1 = B.1 then γ
      else c ⟨X.1, mem_erase.mpr ⟨hT, X.2⟩⟩, ?_⟩
    intro X Y hXY hinter heq
    have hXYv : X.1 ≠ Y.1 := fun e => hXY (Subtype.ext e)
    by_cases hXT : X.1 = T <;> by_cases hYT : Y.1 = T
    · exact hXYv (hXT.trans hYT.symm)
    · by_cases hYB : Y.1 = B.1
      · simp only [dif_pos hXT, dif_neg hYT, dif_pos hYB] at heq
        exact hαγ heq
      · simp only [dif_pos hXT, dif_neg hYT, dif_neg hYB] at heq
        have hEq := hBuniq ⟨Y.1, mem_erase.mpr ⟨hYT, Y.2⟩⟩ heq.symm (hXT ▸ hinter)
        exact hYB (congrArg Subtype.val hEq)
    · by_cases hXB : X.1 = B.1
      · simp only [dif_neg hXT, dif_pos hXB, dif_pos hYT] at heq
        exact hαγ heq.symm
      · simp only [dif_neg hXT, dif_neg hXB, dif_pos hYT] at heq
        have hinter' : (T ∩ X.1).Nonempty := by rw [inter_comm, ← hYT]; exact hinter
        have hEq := hBuniq ⟨X.1, mem_erase.mpr ⟨hXT, X.2⟩⟩ heq hinter'
        exact hXB (congrArg Subtype.val hEq)
    · by_cases hXB : X.1 = B.1 <;> by_cases hYB : Y.1 = B.1
      · exact hXYv (hXB.trans hYB.symm)
      · simp only [dif_neg hXT, dif_pos hXB, dif_neg hYT, dif_neg hYB] at heq
        exact not_disjoint_iff_nonempty_inter.mpr (hXB ▸ hinter) (hγ ⟨Y.1, mem_erase.mpr ⟨hYT, Y.2⟩⟩ heq.symm)
      · simp only [dif_neg hXT, dif_neg hXB, dif_neg hYT, dif_pos hYB] at heq
        have hinter' : (B.1 ∩ X.1).Nonempty := by rw [inter_comm, ← hYB]; exact hinter
        exact not_disjoint_iff_nonempty_inter.mpr hinter' (hγ ⟨X.1, mem_erase.mpr ⟨hXT, X.2⟩⟩ heq)
      · simp only [dif_neg hXT, dif_neg hXB, dif_neg hYT, dif_neg hYB] at heq
        exact hc ⟨X.1, mem_erase.mpr ⟨hXT, X.2⟩⟩ ⟨Y.1, mem_erase.mpr ⟨hYT, Y.2⟩⟩
          (fun e => hXYv (congrArg (fun z : {A // A ∈ K'} => z.1) e)) hinter heq
  -- Case 3: Both 0-move AND 1-move STALLED! Derive `2 * n^2 ≤ r^2 * (|K| - 1) + (n - r) * D`!
  right
  -- Define `U v`, `H γ`, `M γ`, `A v`, and their cardinalities `d v`, `k γ`, `m γ`, `a v`
  let U : Fin n → Finset (Fin n) := fun v =>
    univ.filter (fun γ => ∃ B : {A // A ∈ K'}, v ∈ B.1 ∧ c B = γ)
  let H : Fin n → Finset (Fin n) := fun γ => T.filter (fun v => γ ∈ U v)
  let M : Fin n → Finset (Finset (Fin n)) := fun γ =>
    K'.filter (fun B => ∃ hB : B ∈ K', c ⟨B, hB⟩ = γ)
  let Aset : Fin n → Finset (Fin n) := fun v => univ.filter (fun γ => H γ = {v})
  -- Fact 1: `|(U v)| = |(K'.filter (v ∈ ·))|` and `|(U v)| * (r - 1) ≤ n - r` for every `v ∈ T`!
  have hU_card : ∀ v ∈ T, (U v).card = (K'.filter (fun B => v ∈ B)).card := by
    intro v _
    let f : {B // B ∈ K'.filter (fun B => v ∈ B)} → {γ // γ ∈ U v} := fun B =>
      ⟨c ⟨B.1, (mem_filter.mp B.2).1⟩, mem_filter.mpr ⟨mem_univ _, ⟨B.1, (mem_filter.mp B.2).1⟩,
        (mem_filter.mp B.2).2, rfl⟩⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro B₁ B₂ heq
        have hceq : c ⟨B₁.1, (mem_filter.mp B₁.2).1⟩ = c ⟨B₂.1, (mem_filter.mp B₂.2).1⟩ :=
          congrArg Subtype.val heq
        by_contra hne
        have hne' : (⟨B₁.1, (mem_filter.mp B₁.2).1⟩ : {A // A ∈ K'}) ≠ ⟨B₂.1, (mem_filter.mp B₂.2).1⟩ :=
          fun e => hne (Subtype.ext (congrArg (fun z : {A // A ∈ K'} => z.1) e))
        exact hc _ _ hne' ⟨v, mem_inter.mpr ⟨(mem_filter.mp B₁.2).2, (mem_filter.mp B₂.2).2⟩⟩ hceq
      · intro γ
        obtain ⟨B, hvB, hcB⟩ := (mem_filter.mp γ.2).2
        refine ⟨⟨B.1, mem_filter.mpr ⟨B.2, hvB⟩⟩, Subtype.ext hcB⟩
    have hcard := Fintype.card_of_bijective hf_bij
    simpa only [Fintype.card_coe] using hcard.symm
  have hd_le_nr : ∀ v ∈ T, (r - 1) * (U v).card ≤ n - r := by
    intro v hvT
    rw [hU_card v hvT]
    let S := K'.filter (fun B => v ∈ B)
    have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v) := by
      intro B₁ hB₁ B₂ hB₂ hne
      refine disjoint_left.mpr fun w hw1 hw2 => ?_
      have hvw : w ≠ v := (mem_erase.mp hw1).1
      have hsub : ({v, w} : Finset (Fin n)) ⊆ B₁ ∩ B₂ :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp hB₁).2, (mem_filter.mp hB₂).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
      have hle := (card_le_card hsub).trans
        (linear B₁ (erase_subset _ _ (mem_filter.mp hB₁).1) B₂ (erase_subset _ _ (mem_filter.mp hB₂).1) hne)
      rw [card_pair hvw.symm] at hle; omega
    have hsub_compl : S.biUnion (fun B => B.erase v) ⊆ univ \ T := by
      intro w hw
      obtain ⟨B, hBS, hwB⟩ := mem_biUnion.mp hw
      have hBK' : B ∈ K' := (mem_filter.mp hBS).1
      have hBT : B ≠ T := (mem_erase.mp hBK').1
      have hvw : w ≠ v := (mem_erase.mp hwB).1
      refine mem_sdiff.mpr ⟨mem_univ w, fun hwT => ?_⟩
      have hsub : ({v, w} : Finset (Fin n)) ⊆ B ∩ T :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp hBS).2, hvT⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hwB).2, hwT⟩))
      have hle := (card_le_card hsub).trans (linear B (erase_subset _ _ hBK') T hTK hBT)
      rw [card_pair hvw.symm] at hle; omega
    have hbi := card_biUnion hpw
    have hle := card_le_card hsub_compl
    rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, hTr] at hle
    have hsum : ∑ B ∈ S, (B.erase v).card = (r - 1) * S.card := by
      calc ∑ B ∈ S, (B.erase v).card = ∑ _B ∈ S, (r - 1) :=
            sum_congr rfl fun B hB => by
              rw [card_erase_of_mem (mem_filter.mp hB).2, unif B (erase_subset _ _ (mem_filter.mp hB).1)]
        _ = (r - 1) * S.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    rw [← hsum, ← hbi]; exact hle
  -- Fact 2: For every `γ : Fin n`, `1 ≤ (H γ).card` and `(H γ).card ≤ (M γ).card`!
  have hk_pos : ∀ γ : Fin n, 1 ≤ (H γ).card := by
    intro γ
    by_contra hlt
    have hemp : H γ = ∅ := card_eq_zero.mp (by omega)
    apply h0; refine ⟨γ, fun B hB => disjoint_left.mpr fun v hvT hvB => ?_⟩
    have hvH : v ∈ H γ := mem_filter.mpr ⟨hvT, mem_filter.mpr ⟨mem_univ _, B, hvB, hB⟩⟩
    exact notMem_empty v (hemp ▸ hvH)
  have hk_le_m : ∀ γ : Fin n, (H γ).card ≤ (M γ).card := by
    intro γ
    have hex : ∀ v : {x // x ∈ H γ}, ∃ B ∈ M γ, v.1 ∈ B := fun v => by
      obtain ⟨B, hvB, hcB⟩ := (mem_filter.mp (mem_filter.mp v.2).2).2
      exact ⟨B.1, mem_filter.mpr ⟨B.2, B.2, hcB⟩, hvB⟩
    choose f hfM hvf using hex
    have hfinj : Function.Injective (fun v : {x // x ∈ H γ} => (⟨f v, hfM v⟩ : {B // B ∈ M γ})) := by
      intro u v heq
      by_contra hne
      have hfeq : f u = f v := congrArg Subtype.val heq
      have hfK' : f u ∈ K' := (mem_filter.mp (hfM u)).1
      have hsub : ({u.1, v.1} : Finset (Fin n)) ⊆ f u ∩ T :=
        insert_subset (mem_inter.mpr ⟨hvf u, (mem_filter.mp u.2).1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hfeq ▸ hvf v, (mem_filter.mp v.2).1⟩))
      have hle := (card_le_card hsub).trans
        (linear (f u) (erase_subset _ _ hfK') T hTK (mem_erase.mp hfK').1)
      rw [card_pair (fun e => hne (Subtype.ext e))] at hle; omega
    have hcard := Fintype.card_le_of_injective _ hfinj
    simpa only [Fintype.card_coe] using hcard
  -- Fact 3: Unique-blocker identity `∑ v ∈ T, (Aset v).card + ∑ v ∈ T, (U v).card = 2 * n + E3`!
  let E3 : ℕ := ∑ γ : Fin n, ((H γ).card - 2)
  have hsum_k_eq_sum_d : ∑ γ : Fin n, (H γ).card = ∑ v ∈ T, (U v).card := by
    calc ∑ γ : Fin n, (H γ).card
        = ∑ γ : Fin n, ∑ v ∈ T, if γ ∈ U v then 1 else 0 :=
          sum_congr rfl fun γ _ => by rw [card_filter]
      _ = ∑ v ∈ T, ∑ γ : Fin n, if γ ∈ U v then 1 else 0 := sum_comm
      _ = ∑ v ∈ T, (U v).card := sum_congr rfl fun v _ => by
          rw [← card_filter]; congr 1; ext γ; simp
  have hA_disj : (T : Set (Fin n)).PairwiseDisjoint Aset := by
    intro u _ v _ huv
    refine disjoint_left.mpr fun γ hu hv => ?_
    have h1 : H γ = {u} := (mem_filter.mp hu).2
    have h2 : H γ = {v} := (mem_filter.mp hv).2
    exact huv (singleton_injective (h1.symm.trans h2))
  have hA_biU : T.biUnion Aset = univ.filter (fun γ : Fin n => (H γ).card = 1) := by
    ext γ
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, Aset]
    constructor
    · rintro ⟨v, _, hEq⟩; rw [hEq, card_singleton]
    · intro h1
      obtain ⟨v, hEq⟩ := card_eq_one.mp h1
      have hvT : v ∈ T := (mem_filter.mp (hEq ▸ mem_singleton_self v)).1
      exact ⟨v, hvT, hEq⟩
  have hsum_a_eq_k1 : ∑ v ∈ T, (Aset v).card = (univ.filter (fun γ : Fin n => (H γ).card = 1)).card := by
    rw [← hA_biU, card_biUnion hA_disj]
  have hsum_a_le_n : ∑ v ∈ T, (Aset v).card ≤ n := by
    rw [hsum_a_eq_k1]
    exact (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
  have hub_id : (∑ v ∈ T, (Aset v).card) + (∑ v ∈ T, (U v).card) = 2 * n + E3 := by
    rw [hsum_a_eq_k1, ← hsum_k_eq_sum_d]
    have hpt : ∀ γ : Fin n, (if (H γ).card = 1 then 1 else 0) + (H γ).card = 2 + ((H γ).card - 2) := by
      intro γ; have := hk_pos γ; split_ifs <;> omega
    have hsum := sum_congr rfl fun γ (_ : γ ∈ (univ : Finset (Fin n))) => hpt γ
    simp only [sum_add_distrib, ← card_filter, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    dsimp only [E3]
    rw [Nat.mul_comm 2 n]; exact hsum
  -- Fact 4: Key 1-MOVE covering bound `(Aset v).card + (H γ).card ≤ r * (M γ).card` for `v ∈ T, γ ∉ U v`!
  have h1move_bound : ∀ γ : Fin n, ∀ v ∈ T, γ ∉ U v → (Aset v).card + (H γ).card ≤ r * (M γ).card := by
    intro γ v hvT hγv
    -- `M γ` is pairwise disjoint (proper coloring!)
    have hMpw : (M γ : Set (Finset (Fin n))).PairwiseDisjoint id := by
      intro E₁ hE₁ E₂ hE₂ hne
      obtain ⟨hE₁K', _, hc1⟩ := mem_filter.mp hE₁
      obtain ⟨hE₂K', _, hc2⟩ := mem_filter.mp hE₂
      by_contra hnd
      exact hc ⟨E₁, hE₁K'⟩ ⟨E₂, hE₂K'⟩ (fun e => hne (congrArg Subtype.val e))
        (not_disjoint_iff_nonempty_inter.mp hnd) (hc1.trans hc2.symm)
    have hbiU_card : ((M γ).biUnion id).card = r * (M γ).card := by
      rw [card_biUnion hMpw]
      calc ∑ E ∈ M γ, E.card = ∑ _E ∈ M γ, r :=
            sum_congr rfl fun E hE => unif E (erase_subset _ _ (mem_filter.mp hE).1)
        _ = r * (M γ).card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    let W := ((M γ).biUnion id) \ T
    have hH_sub_biU : H γ ⊆ (M γ).biUnion id := by
      intro u hu
      obtain ⟨E, huE, hcE⟩ := (mem_filter.mp (mem_filter.mp hu).2).2
      exact mem_biUnion.mpr ⟨E.1, mem_filter.mpr ⟨E.2, E.2, hcE⟩, huE⟩
    have hbiU_inter_T : ((M γ).biUnion id) ∩ T = H γ := by
      ext u
      simp only [mem_inter, mem_biUnion, id_eq, H, U, M, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨E, ⟨hEK', _, hcE⟩, huE⟩, huT⟩
        exact ⟨huT, ⟨E, hEK'⟩, huE, hcE⟩
      · rintro ⟨huT, E, huE, hcE⟩
        exact ⟨⟨E.1, ⟨E.2, E.2, hcE⟩, huE⟩, huT⟩
    have hW_card : W.card + (H γ).card = r * (M γ).card := by
      have h1 : W.card = ((M γ).biUnion id).card - (((M γ).biUnion id) ∩ T).card := by
        dsimp only [W]
        rw [← sdiff_inter_self_left, card_sdiff_of_subset inter_subset_left]
      rw [h1, hbiU_inter_T, hbiU_card]
      have hle : (H γ).card ≤ r * (M γ).card := (hk_le_m γ).trans (Nat.le_mul_of_pos_left _ (by omega))
      omega
    -- Every `α ∈ Aset v` has a unique blocker `B_α ∈ K'` at `v`, which must meet `W` in a vertex of `B_α \ {v}`!
    have hex_hit : ∀ α : {x // x ∈ Aset v}, ∃ B : {A // A ∈ K'},
        c B = α.1 ∧ v ∈ B.1 ∧ ∃ w ∈ W, w ∈ B.1 ∧ w ≠ v := by
      intro α
      have hHα : H α.1 = {v} := (mem_filter.mp α.2).2
      have hvH : v ∈ H α.1 := by rw [hHα]; exact mem_singleton_self v
      have hαU : α.1 ∈ U v := (mem_filter.mp hvH).2
      obtain ⟨B, hvB, hcB⟩ := (mem_filter.mp hαU).2
      -- Prove `B` is the UNIQUE blocker of `T` of color `α.1`!
      have hBuniq : ∀ E : {A // A ∈ K'}, c E = α.1 → (T ∩ E.1).Nonempty → E = B := by
        intro E hcE ⟨u, hu⟩
        have huH : u ∈ H α.1 := mem_filter.mpr
          ⟨(mem_inter.mp hu).1, mem_filter.mpr ⟨mem_univ _, E, (mem_inter.mp hu).2, hcE⟩⟩
        have huv : u = v := mem_singleton.mp (by rwa [← hHα])
        by_contra hne
        exact hc E B hne ⟨v, mem_inter.mpr ⟨huv ▸ (mem_inter.mp hu).2, hvB⟩⟩ (hcE.trans hcB.symm)
      -- By `¬ h1`, `γ` cannot be free for `B`!
      have hnotfree : ¬ ∀ E : {A // A ∈ K'}, c E = γ → Disjoint B.1 E.1 := fun hfree =>
        h1 ⟨α.1, B, hcB, ⟨v, mem_inter.mpr ⟨hvT, hvB⟩⟩, hBuniq, γ, hfree⟩
      push Not at hnotfree
      obtain ⟨E, hcE, hnd⟩ := hnotfree
      obtain ⟨w, hwB, hwE⟩ := not_disjoint_iff.mp hnd
      have hwv : w ≠ v := fun heq =>
        hγv (mem_filter.mpr ⟨mem_univ _, E, heq ▸ hwE, hcE⟩)
      have hwT : w ∉ T := fun hmem => by
        have hsub : ({v, w} : Finset (Fin n)) ⊆ B.1 ∩ T :=
          insert_subset (mem_inter.mpr ⟨hvB, hvT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB, hmem⟩))
        have hle := (card_le_card hsub).trans (linear B.1 (erase_subset _ _ B.2) T hTK (mem_erase.mp B.2).1)
        rw [card_pair hwv.symm] at hle; omega
      have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨E.1, mem_filter.mpr ⟨E.2, E.2, hcE⟩, hwE⟩, hwT⟩
      exact ⟨B, hcB, hvB, w, hwW, hwB, hwv⟩
    choose B_of hBc hBv w_of hwW hwB hwv using hex_hit
    have hwinj : Function.Injective (fun α : {x // x ∈ Aset v} => (⟨w_of α, hwW α⟩ : {x // x ∈ W})) := by
      intro α₁ α₂ heq
      by_contra hne
      have hweq : w_of α₁ = w_of α₂ := congrArg (fun x : {x // x ∈ W} => x.1) heq
      have hBne : (B_of α₁).1 ≠ (B_of α₂).1 := fun e => by
        have hsub : B_of α₁ = B_of α₂ := Subtype.ext e
        have hc12 : α₁.1 = α₂.1 := (hBc α₁).symm.trans (by rw [hsub]; exact hBc α₂)
        exact hne (Subtype.ext hc12)
      have hsub : ({v, w_of α₁} : Finset (Fin n)) ⊆ (B_of α₁).1 ∩ (B_of α₂).1 :=
        insert_subset (mem_inter.mpr ⟨hBv α₁, hBv α₂⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB α₁, hweq ▸ hwB α₂⟩))
      have hle := (card_le_card hsub).trans
        (linear (B_of α₁).1 (erase_subset _ _ (B_of α₁).2) (B_of α₂).1 (erase_subset _ _ (B_of α₂).2) hBne)
      rw [card_pair (hwv α₁).symm] at hle; omega
    have hcard_le := Fintype.card_le_of_injective _ hwinj
    simp only [Fintype.card_coe] at hcard_le
    omega
  -- Fact 5: Sort `T` by `(Aset v).card` (`a_0 ≤ ... ≤ a_{r-1}`) and telescope!
  obtain ⟨e, he_mono⟩ := exists_monotone_equiv_fin r T (fun v => (Aset v).card) hTr
  let a : Fin r → ℕ := fun i => (Aset (e i).1).card
  let d : Fin r → ℕ := fun i => (U (e i).1).card
  let δ : Fin r → ℕ := fun t => if h : t.1 = 0 then a ⟨0, by omega⟩ else a t - a ⟨t.1 - 1, by omega⟩
  let C : Fin r → Finset (Fin n) := fun t => univ.filter (fun γ => ∀ j : Fin r, t ≤ j → γ ∈ U (e j).1)
  have hsum_a_fin : ∑ i : Fin r, a i = ∑ v ∈ T, (Aset v).card := by
    rw [← Finset.sum_coe_sort T (fun v => (Aset v).card)]
    exact Fintype.sum_equiv e a (fun v => (Aset v.1).card) (fun _ => rfl)
  have hsum_d_fin : ∑ i : Fin r, d i = ∑ v ∈ T, (U v).card := by
    rw [← Finset.sum_coe_sort T (fun v => (U v).card)]
    exact Fintype.sum_equiv e d (fun v => (U v.1).card) (fun _ => rfl)
  have ha_tele : ∀ j : Fin r, ∑ t : Fin r, (if t ≤ j then δ t else 0) = a j := by
    intro j
    have haux : ∀ k (hk : k < r), ∑ t : Fin r, (if t.1 ≤ k then δ t else 0) = a ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [Finset.sum_eq_single ⟨0, hk⟩]
        · simp [δ]
        · intro t _ hne; split_ifs with hle
          · exfalso; exact hne (Fin.ext (Nat.le_zero.mp hle))
          · rfl
        · intro h; exact absurd (mem_univ _) h
      | succ k ih =>
        intro hk
        have hsplit : ∀ t : Fin r, (if t.1 ≤ k + 1 then δ t else 0) =
            (if t.1 ≤ k then δ t else 0) + (if t.1 = k + 1 then δ t else 0) := by
          intro t; split_ifs <;> omega
        simp_rw [hsplit]
        rw [sum_add_distrib, ih (by omega)]
        rw [Finset.sum_eq_single ⟨k + 1, hk⟩]
        · simp only [↓reduceIte, δ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          have hle : a ⟨k, by omega⟩ ≤ a ⟨k + 1, hk⟩ := he_mono ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by show k ≤ k + 1; omega)
          omega
        · intro t _ hne; split_ifs with heq
          · exfalso; exact hne (Fin.ext heq)
          · rfl
        · intro h; exact absurd (mem_univ _) h
    exact haux j.1 j.isLt
  have hsum_δ_weight : ∑ t : Fin r, (r - t.1) * δ t = ∑ i : Fin r, a i := by
    symm
    calc ∑ i : Fin r, a i
        = ∑ i : Fin r, ∑ t : Fin r, (if t ≤ i then δ t else 0) := sum_congr rfl fun i _ => (ha_tele i).symm
      _ = ∑ t : Fin r, ∑ i : Fin r, (if t ≤ i then δ t else 0) := sum_comm
      _ = ∑ t : Fin r, (r - t.1) * δ t := by
          refine sum_congr rfl fun t _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul]
          congr 1
          have hcard : (univ.filter (fun i : Fin r => t ≤ i)).card = (Ico t.1 r).card := by
            refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
            · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
              exact mem_Ico.mpr ⟨hi, i.isLt⟩
            · intro i _ j _ h; exact Fin.ext h
            · intro k hk; obtain ⟨htk, hkr⟩ := mem_Ico.mp hk
              exact ⟨⟨k, hkr⟩, mem_filter.mpr ⟨mem_univ _, htk⟩, rfl⟩
          rw [hcard, Nat.card_Ico]
  -- Pointwise bound for every `γ : Fin n`: `(∑ t, if γ ∉ C t then δ t else 0) + (H γ).card ≤ r * (M γ).card`!
  have hγ_pt : ∀ γ : Fin n, (∑ t : Fin r, if γ ∉ C t then δ t else 0) + (H γ).card ≤ r * (M γ).card := by
    intro γ
    by_cases hC0 : γ ∈ C ⟨0, by omega⟩
    · have hall : ∀ t : Fin r, γ ∈ C t := fun t => by
        have h0' := (mem_filter.mp hC0).2
        exact mem_filter.mpr ⟨mem_univ _, fun j _ => h0' j (by show 0 ≤ j.1; omega)⟩
      have hzero : (∑ t : Fin r, if γ ∉ C t then δ t else 0) = 0 :=
        sum_eq_zero fun t _ => if_neg (not_not.mpr (hall t))
      rw [hzero, zero_add]
      exact (hk_le_m γ).trans (Nat.le_mul_of_pos_left _ (by omega))
    · let Smiss : Finset (Fin r) := univ.filter (fun j => γ ∉ U (e j).1)
      have hSne : Smiss.Nonempty := by
        by_contra hemp
        apply hC0
        refine mem_filter.mpr ⟨mem_univ _, fun j _ => ?_⟩
        by_contra hnotU
        exact hemp ⟨j, mem_filter.mpr ⟨mem_univ _, hnotU⟩⟩
      let jstar := Smiss.max' hSne
      have hjstar_mem : jstar ∈ Smiss := max'_mem Smiss hSne
      have hjstar_notU : γ ∉ U (e jstar).1 := (mem_filter.mp hjstar_mem).2
      have hiff : ∀ t : Fin r, γ ∉ C t ↔ t ≤ jstar := by
        intro t
        constructor
        · intro hnotC
          by_contra hgt
          apply hnotC
          refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
          by_contra hnotU
          have hle : j ≤ jstar := le_max' Smiss j (mem_filter.mpr ⟨mem_univ _, hnotU⟩)
          exact hgt (le_trans hj hle)
        · intro hle hC
          exact hjstar_notU ((mem_filter.mp hC).2 jstar hle)
      have hsum_eq : (∑ t : Fin r, if γ ∉ C t then δ t else 0) = a jstar := by
        calc ∑ t : Fin r, (if γ ∉ C t then δ t else 0)
            = ∑ t : Fin r, (if t ≤ jstar then δ t else 0) :=
              sum_congr rfl fun t _ => by simp only [hiff t]
          _ = a jstar := ha_tele jstar
      rw [hsum_eq]
      exact h1move_bound γ (e jstar).1 (e jstar).2 hjstar_notU
  -- Sum `hγ_pt` over all `γ : Fin n`!
  have hsum_M_eq : ∑ γ : Fin n, (M γ).card = K.card - 1 := by
    have hK'_eq : K' = univ.biUnion M := by
      ext B
      simp only [mem_biUnion, mem_univ, true_and, M, mem_filter]
      constructor
      · intro hBK'; exact ⟨c ⟨B, hBK'⟩, hBK', hBK', rfl⟩
      · rintro ⟨_, hBK', _, _⟩; exact hBK'
    have hMdisj : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint M := by
      intro γ₁ _ γ₂ _ hne
      refine disjoint_left.mpr fun B h1 h2 => ?_
      obtain ⟨_, _, hc1⟩ := mem_filter.mp h1
      obtain ⟨_, _, hc2⟩ := mem_filter.mp h2
      exact hne (hc1.symm.trans hc2)
    have hcard_K' : K'.card = ∑ γ : Fin n, (M γ).card := by
      conv_lhs => rw [hK'_eq]
      exact card_biUnion hMdisj
    rw [← hcard_K', card_erase_of_mem hTK]
  have hsum_total : (∑ t : Fin r, (n - (C t).card) * δ t) + (∑ i : Fin r, d i) ≤ r * (K.card - 1) := by
    have h1 := sum_le_sum fun γ (_ : γ ∈ (univ : Finset (Fin n))) => hγ_pt γ
    rw [sum_add_distrib, ← mul_sum, hsum_M_eq, hsum_k_eq_sum_d, ← hsum_d_fin] at h1
    have hswap : (∑ γ : Fin n, ∑ t : Fin r, if γ ∉ C t then δ t else 0) =
        ∑ t : Fin r, (n - (C t).card) * δ t := by
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      congr 1
      have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := fun γ => γ ∈ C t)
      have hfeq : univ.filter (fun γ => γ ∈ C t) = C t := by ext γ; simp
      rw [hfeq, card_univ, Fintype.card_fin] at hsplit
      omega
    rwa [hswap] at h1
  -- Three 1-line coefficient bounds for `t = r - 1`, `1 ≤ t < r - 1`, and `t = 0`!
  let iLast : Fin r := ⟨r - 1, by omega⟩
  have hC_last : (C iLast).card = d iLast := by
    have heq : C iLast = U (e iLast).1 := by
      ext γ; simp only [C, mem_filter, mem_univ, true_and]
      constructor
      · intro h; exact h iLast le_rfl
      · intro h j hj
        have hlt := j.isLt
        have hge : r - 1 ≤ j.1 := hj
        have hjeq : j = iLast := Fin.ext (by dsimp only [iLast]; omega)
        rwa [hjeq]
    rw [heq]
  have ha_le_d_last : a iLast ≤ d iLast := by
    refine card_le_card fun γ hγ => ?_
    have hHγ : H γ = {(e iLast).1} := (mem_filter.mp hγ).2
    have hmem : (e iLast).1 ∈ H γ := by rw [hHγ]; exact mem_singleton_self _
    exact (mem_filter.mp hmem).2
  have hd_last_le_n : d iLast ≤ n := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
  have hC_mid : ∀ t : Fin r, t.1 ≠ 0 → t.1 ≠ r - 1 → (C t).card ≤ d iLast - a iLast := by
    intro t _ htlast
    have hsub : C t ⊆ U (e iLast).1 \ Aset (e iLast).1 := by
      intro γ hγ
      have hall := (mem_filter.mp hγ).2
      have hUlast : γ ∈ U (e iLast).1 := hall iLast (by show t.1 ≤ r - 1; omega)
      have hUt : γ ∈ U (e t).1 := hall t le_rfl
      refine mem_sdiff.mpr ⟨hUlast, fun hA => ?_⟩
      have hHγ : H γ = {(e iLast).1} := (mem_filter.mp hA).2
      have hvH : (e t).1 ∈ H γ := mem_filter.mpr ⟨(e t).2, hUt⟩
      have heq_v : (e t).1 = (e iLast).1 := mem_singleton.mp (by rwa [← hHγ])
      have heq_i : t = iLast := e.injective (Subtype.ext heq_v)
      exact htlast (congrArg Fin.val heq_i)
    have hAs : Aset (e iLast).1 ⊆ U (e iLast).1 := fun γ hγ => by
      have hHγ : H γ = {(e iLast).1} := (mem_filter.mp hγ).2
      have hmem : (e iLast).1 ∈ H γ := by rw [hHγ]; exact mem_singleton_self _
      exact (mem_filter.mp hmem).2
    have hcard := card_le_card hsub
    rwa [card_sdiff_of_subset hAs] at hcard
  have hC0_le_E3 : (C ⟨0, by omega⟩).card ≤ E3 := by
    calc (C ⟨0, by omega⟩).card
        = ∑ _γ ∈ C ⟨0, by omega⟩, 1 := by simp
      _ ≤ ∑ γ ∈ C ⟨0, by omega⟩, ((H γ).card - 2) := sum_le_sum fun γ hγ => by
          have hall := (mem_filter.mp hγ).2
          have hHeq : H γ = T := by
            ext v; simp only [H, mem_filter, and_iff_left_iff_imp]
            intro hvT
            have := hall (e.symm ⟨v, hvT⟩) (by show 0 ≤ (e.symm ⟨v, hvT⟩).1; omega)
            simpa only [Equiv.apply_symm_apply] using this
          rw [hHeq, hTr]; omega
      _ ≤ ∑ γ : Fin n, ((H γ).card - 2) := sum_le_sum_of_subset (subset_univ _)
  have hcoeff_last : n ≤ r * (n - (C iLast).card) := by
    rw [hC_last]
    have h1 : (r - 1) * d iLast ≤ n - r := hd_le_nr (e iLast).1 (e iLast).2
    have h2 : (r - 1) * (r * d iLast) ≤ (r - 1) * ((r - 1) * n) := by
      have hrr : r ≤ (r - 1) * (r - 1) := by zify [show 1 ≤ r by omega]; nlinarith
      calc (r - 1) * (r * d iLast) = r * ((r - 1) * d iLast) := by ring
        _ ≤ r * n := Nat.mul_le_mul_left r (by omega)
        _ ≤ ((r - 1) * (r - 1)) * n := Nat.mul_le_mul_right n hrr
        _ = (r - 1) * ((r - 1) * n) := by ring
    have h3 : r * d iLast ≤ (r - 1) * n := Nat.le_of_mul_le_mul_left h2 (by omega)
    rw [Nat.mul_sub_left_distrib]
    have : (r - 1) * n + n = r * n := by zify [show 1 ≤ r by omega]; ring
    omega
  have hcoeff_mid : ∀ t : Fin r, t.1 ≠ 0 → t.1 ≠ r - 1 → (r - t.1) * n ≤ r * (n - (C t).card) := by
    intro t ht0 htlast
    have hCt := hC_mid t ht0 htlast
    have hra : ∑ i : Fin r, a i ≤ r * a iLast := by
      calc ∑ i : Fin r, a i ≤ ∑ _i : Fin r, a iLast :=
            sum_le_sum fun i _ => he_mono i iLast (by show i.1 ≤ r - 1; omega)
        _ = r * a iLast := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hsum_d_ub : (r - 1) * (∑ i : Fin r, d i) ≤ r * (n - r) := by
      rw [mul_sum]
      calc ∑ i : Fin r, (r - 1) * d i ≤ ∑ _i : Fin r, (n - r) :=
            sum_le_sum fun i _ => hd_le_nr (e i).1 (e i).2
        _ = r * (n - r) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hdlast_ub : (r - 1) * (r * d iLast) ≤ r * (n - r) := by
      calc (r - 1) * (r * d iLast) = r * ((r - 1) * d iLast) := by ring
        _ ≤ r * (n - r) := Nat.mul_le_mul_left r (hd_le_nr (e iLast).1 (e iLast).2)
    have h2r_le_3r1 : 2 * (r * (n - r)) ≤ (r - 1) * (3 * n) := by
      zify [show 1 ≤ r by omega, hrn]; nlinarith
    have h3n : r * d iLast + ∑ i : Fin r, d i ≤ 3 * n := by
      have hmul : (r - 1) * (r * d iLast + ∑ i : Fin r, d i) ≤ (r - 1) * (3 * n) := by
        rw [Nat.mul_add]; omega
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have h2n : 2 * n ≤ r * a iLast + ∑ i : Fin r, d i := by
      rw [← hsum_a_fin, ← hsum_d_fin] at hub_id; omega
    have hrda : r * (d iLast - a iLast) ≤ n := by
      rw [Nat.mul_sub_left_distrib]; omega
    have hCt_le : r * (C t).card ≤ n := (Nat.mul_le_mul_left r hCt).trans hrda
    have h1 : (r - 1) * n ≤ r * (n - (C t).card) := by
      rw [Nat.mul_sub_left_distrib]
      have : (r - 1) * n + n = r * n := by zify [show 1 ≤ r by omega]; ring
      omega
    have h2 : (r - t.1) * n ≤ (r - 1) * n := Nat.mul_le_mul_right n (by omega)
    exact h2.trans h1
  -- Combine all `t : Fin r`: `n * (∑ i, a i) ≤ r * (∑ t, (n - (C t).card) * δ t) + n * E3`!
  have hmain_comb : n * (∑ i : Fin r, a i) ≤ r * (∑ t : Fin r, (n - (C t).card) * δ t) + n * E3 := by
    rw [← hsum_δ_weight, mul_sum, mul_sum]
    have hsplit_lhs : ∑ t : Fin r, n * ((r - t.1) * δ t) =
        n * ((r - 0) * δ ⟨0, by omega⟩) +
        ∑ t ∈ univ.erase ⟨0, by omega⟩, n * ((r - t.1) * δ t) := by
      rw [← add_sum_erase _ _ (mem_univ ⟨0, by omega⟩)]
    have hsplit_rhs : ∑ t : Fin r, r * ((n - (C t).card) * δ t) =
        r * ((n - (C ⟨0, by omega⟩).card) * δ ⟨0, by omega⟩) +
        ∑ t ∈ univ.erase ⟨0, by omega⟩, r * ((n - (C t).card) * δ t) := by
      rw [← add_sum_erase _ _ (mem_univ ⟨0, by omega⟩)]
    rw [hsplit_lhs, hsplit_rhs]
    have hrest : ∑ t ∈ univ.erase ⟨0, by omega⟩, n * ((r - t.1) * δ t) ≤
        ∑ t ∈ univ.erase ⟨0, by omega⟩, r * ((n - (C t).card) * δ t) := by
      refine sum_le_sum fun t ht => ?_
      have ht0 : t.1 ≠ 0 := fun e => (mem_erase.mp ht).1 (Fin.ext e)
      have hcoef : (r - t.1) * n ≤ r * (n - (C t).card) := by
        by_cases htlast : t.1 = r - 1
        · have hteq : t = iLast := Fin.ext htlast
          rw [hteq]; simp only [iLast, show r - (r - 1) = 1 by omega, one_mul]; exact hcoeff_last
        · exact hcoeff_mid t ht0 htlast
      calc n * ((r - t.1) * δ t) = ((r - t.1) * n) * δ t := by ring
        _ ≤ (r * (n - (C t).card)) * δ t := Nat.mul_le_mul_right (δ t) hcoef
        _ = r * ((n - (C t).card) * δ t) := by ring
    have hzero_term : n * ((r - 0) * δ ⟨0, by omega⟩) ≤
        r * ((n - (C ⟨0, by omega⟩).card) * δ ⟨0, by omega⟩) + n * E3 := by
      have hδ0 : δ ⟨0, by omega⟩ = a ⟨0, by omega⟩ := by simp [δ]
      have hra0_le_n : r * a ⟨0, by omega⟩ ≤ n := by
        have h1 : r * a ⟨0, by omega⟩ ≤ ∑ i : Fin r, a i := by
          calc r * a ⟨0, by omega⟩ = ∑ _i : Fin r, a ⟨0, by omega⟩ := by
                rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
            _ ≤ ∑ i : Fin r, a i := sum_le_sum fun i _ => he_mono ⟨0, by omega⟩ i (by show 0 ≤ i.1; omega)
        rw [hsum_a_fin] at h1; exact h1.trans hsum_a_le_n
      have hC0_le_n : (C ⟨0, by omega⟩).card ≤ n :=
        (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      have hle_rn : (C ⟨0, by omega⟩).card * (r * δ ⟨0, by omega⟩) ≤ r * n * δ ⟨0, by omega⟩ := by
        have := Nat.mul_le_mul_right (r * δ ⟨0, by omega⟩) hC0_le_n
        linarith only [this]
      have hmul_sub : r * ((n - (C ⟨0, by omega⟩).card) * δ ⟨0, by omega⟩) =
          r * n * δ ⟨0, by omega⟩ - (C ⟨0, by omega⟩).card * (r * δ ⟨0, by omega⟩) := by
        zify [hC0_le_n, hle_rn]; ring
      have hsub_le : (C ⟨0, by omega⟩).card * (r * δ ⟨0, by omega⟩) ≤ n * E3 := by
        rw [hδ0]
        calc (C ⟨0, by omega⟩).card * (r * a ⟨0, by omega⟩)
            ≤ E3 * n := Nat.mul_le_mul hC0_le_E3 hra0_le_n
          _ = n * E3 := Nat.mul_comm E3 n
      rw [Nat.sub_zero, hmul_sub]
      have hlhs : n * (r * δ ⟨0, by omega⟩) = r * n * δ ⟨0, by omega⟩ := by ring
      omega
    omega
  -- Final assembly (zero underflow!): `2 * n^2 ≤ r^2 * (|K| - 1) + (n - r) * D`!
  have hD_eq : ∑ i : Fin r, d i = ∑ v ∈ T, ((K.erase T).filter (fun B => v ∈ B)).card := by
    rw [hsum_d_fin]
    exact sum_congr rfl fun v hv => hU_card v hv
  let D := ∑ i : Fin r, d i
  have hhub : (∑ i : Fin r, a i) + D = 2 * n + E3 := by
    dsimp only [D]; rw [hsum_a_fin, hsum_d_fin]; exact hub_id
  have hmul_tot : r * (∑ t : Fin r, (n - (C t).card) * δ t) + r * D ≤ r * r * (K.card - 1) := by
    have := Nat.mul_le_mul_left r hsum_total
    rw [Nat.mul_add] at this
    dsimp only [D]
    rw [Nat.mul_assoc]; exact this
  have hnrD : (n - r) * D + r * D = n * D := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hrn]
  have hstep1 : 2 * n * n + n * E3 + r * D = n * (∑ i : Fin r, a i) + n * D + r * D := by
    have : n * ((∑ i : Fin r, a i) + D) = n * (2 * n + E3) := congrArg (n * ·) hhub
    linarith only [this]
  have hstep2 : 2 * n * n + n * E3 + r * D ≤ r * r * (K.card - 1) + n * E3 + n * D := by
    linarith only [hstep1, hmain_comb, hmul_tot]
  rw [← hD_eq]
  change 2 * n * n ≤ r * r * (K.card - 1) + (n - r) * D
  omega

/-- **Theorem W9-1MOVE-STAR (Master Pure-Combinatorial `1-MOVE` + Min-Degree-Sum Star Theorem):**
For EVERY `r ≥ 3`, EVERY `n`, and EVERY `r`-uniform linear hypergraph `K` on `Fin n`:
if there is NO `(D, m)` satisfying:
1. `1 ≤ m ≤ (n - 1) / (r - 1)`,
2. `D ≤ r * ((n - r) / (r - 1))`,
3. `D + r ≤ r * m`,
4. `m * (D + r + 1) ≤ m * m + r * K.card`, AND
5. `2 * n * n ≤ r * r * (K.card - 1) + (n - r) * D`,
then `K` is properly `n`-edge-colorable!
Closes **`57.5%` of `STS(n)` (`r=3`)**, **`67.7%` of `S(2,4,n)` (`r=4`)**, **`74.0%` of `S(2,5,n)` (`r=5`)**,
**`78.2%` of `S(2,6,n)` (`r=6`)**, **`86.8%` of `S(2,10,n)` (`r=10`)** (`→ 100%` as `r → ∞`)! -/
theorem one_move_star_uniform {n r : ℕ} (hr : 3 ≤ r) :
    ∀ (M : ℕ) (K : Finset (Finset (Fin n))),
      K.card ≤ M →
      (∀ A ∈ K, A.card = r) →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ D m : ℕ, 1 ≤ m → m ≤ (n - 1) / (r - 1) →
        D ≤ r * ((n - r) / (r - 1)) →
        D + r ≤ r * m →
        m * (D + r + 1) ≤ m * m + r * M →
        r * r * (M - 1) + (n - r) * D < 2 * n * n) →
      ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  intro M
  induction M with
  | zero =>
    intro K hK0 _ _ _
    have hKe : K = ∅ := card_eq_zero.mp (by omega)
    exact ⟨fun A => (notMem_empty A.1 (hKe ▸ A.2)).elim, fun A => (notMem_empty A.1 (hKe ▸ A.2)).elim⟩
  | succ M ih =>
    intro K hKM unif linear hno
    by_cases hKle : K.card ≤ M
    · refine ih K hKle unif linear fun D m hm1 hm2 hD1 hD2 hstar => ?_
      have h1 := hno D m hm1 hm2 hD1 hD2 (by linarith only [hstar] : m * (D + r + 1) ≤ m * m + r * (M + 1))
      have hle : M - 1 ≤ M := Nat.sub_le M 1
      have h2 : r * r * (M - 1) ≤ r * r * M := Nat.mul_le_mul_left (r * r) hle
      simp only [Nat.add_sub_cancel] at h1
      omega
    have hKeq : K.card = M + 1 := by omega
    have hKne : K.Nonempty := card_pos.mp (by omega)
    -- Pick `T ∈ K` minimizing `∑ v ∈ T, deg_K(v)`!
    obtain ⟨T, hTK, hTmin⟩ := exists_min_image K (fun B => ∑ v ∈ B, (K.filter (fun A => v ∈ A)).card) hKne
    -- Color `K.erase T` by induction hypothesis!
    have hcol' : ∃ c : {A // A ∈ K.erase T} → Fin n,
        ∀ A B : {A // A ∈ K.erase T}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
      refine ih (K.erase T) (by rw [card_erase_of_mem hTK, hKeq]; omega)
        (fun A hA => unif A (erase_subset _ _ hA))
        (fun A hA B hB => linear A (erase_subset _ _ hA) B (erase_subset _ _ hB))
        (fun D m hm1 hm2 hD1 hD2 hstar => ?_)
      have h1 := hno D m hm1 hm2 hD1 hD2 (by linarith only [hstar] : m * (D + r + 1) ≤ m * m + r * (M + 1))
      have hle : r * r * (M - 1) ≤ r * r * M := Nat.mul_le_mul_left (r * r) (Nat.sub_le M 1)
      simp only [Nat.add_sub_cancel] at h1
      omega
    -- Apply `one_move_extend_or_bound` at `T`!
    rcases one_move_extend_or_bound hr K T hTK unif linear hcol' with hcol | hstall
    · exact hcol
    · exfalso
      -- Derive the star upper bounds on `D := ∑ v ∈ T, deg_{K'}(v)` using a max-degree vertex `v*`!
      let D := ∑ v ∈ T, ((K.erase T).filter (fun B => v ∈ B)).card
      have hTr : T.card = r := unif T hTK
      have hD_plus_r : D + r = ∑ v ∈ T, (K.filter (fun B => v ∈ B)).card := by
        have hpt : ∀ v ∈ T, ((K.erase T).filter (fun B => v ∈ B)).card + 1 =
            (K.filter (fun B => v ∈ B)).card := by
          intro v hvT
          have heq : (K.erase T).filter (fun B => v ∈ B) = (K.filter (fun B => v ∈ B)).erase T := by
            ext B; simp only [mem_filter, mem_erase]; tauto
          rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hvT⟩)]
          have hpos : 0 < (K.filter (fun B => v ∈ B)).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hvT⟩⟩
          omega
        calc D + r = (∑ v ∈ T, ((K.erase T).filter (fun B => v ∈ B)).card) + ∑ _v ∈ T, 1 := by
              rw [sum_const, smul_eq_mul, mul_one, hTr]
          _ = ∑ v ∈ T, (((K.erase T).filter (fun B => v ∈ B)).card + 1) := (sum_add_distrib).symm
          _ = ∑ v ∈ T, (K.filter (fun B => v ∈ B)).card := sum_congr rfl hpt
      have hD_le_nr : D ≤ r * ((n - r) / (r - 1)) := by
        have hpt : ∀ v ∈ T, ((K.erase T).filter (fun B => v ∈ B)).card ≤ (n - r) / (r - 1) := by
          intro v hvT
          let S := (K.erase T).filter (fun B => v ∈ B)
          have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v) := by
            intro B₁ hB₁ B₂ hB₂ hne
            refine disjoint_left.mpr fun w hw1 hw2 => ?_
            have hvw : w ≠ v := (mem_erase.mp hw1).1
            have hsub : ({v, w} : Finset (Fin n)) ⊆ B₁ ∩ B₂ :=
              insert_subset (mem_inter.mpr ⟨(mem_filter.mp hB₁).2, (mem_filter.mp hB₂).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
            have hle := (card_le_card hsub).trans
              (linear B₁ (erase_subset _ _ (mem_filter.mp hB₁).1) B₂ (erase_subset _ _ (mem_filter.mp hB₂).1) hne)
            rw [card_pair hvw.symm] at hle; omega
          have hsub_c : S.biUnion (fun B => B.erase v) ⊆ univ \ T := by
            intro w hw; obtain ⟨B, hBS, hwB⟩ := mem_biUnion.mp hw
            have hBK' := (mem_filter.mp hBS).1
            refine mem_sdiff.mpr ⟨mem_univ w, fun hwT => ?_⟩
            have hsub : ({v, w} : Finset (Fin n)) ⊆ B ∩ T :=
              insert_subset (mem_inter.mpr ⟨(mem_filter.mp hBS).2, hvT⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hwB).2, hwT⟩))
            have hle := (card_le_card hsub).trans (linear B (erase_subset _ _ hBK') T hTK (mem_erase.mp hBK').1)
            rw [card_pair (mem_erase.mp hwB).1.symm] at hle; omega
          have hsum : ∑ B ∈ S, (B.erase v).card = S.card * (r - 1) := by
            calc ∑ B ∈ S, (B.erase v).card = ∑ _B ∈ S, (r - 1) :=
                  sum_congr rfl fun B hB => by
                    rw [card_erase_of_mem (mem_filter.mp hB).2, unif B (erase_subset _ _ (mem_filter.mp hB).1)]
              _ = S.card * (r - 1) := by simp
          have hle := card_le_card hsub_c
          rw [card_biUnion hpw, hsum] at hle
          rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, hTr] at hle
          exact (Nat.le_div_iff_mul_le (by omega : 0 < r - 1)).mpr hle
        calc D ≤ ∑ _v ∈ T, ((n - r) / (r - 1)) := sum_le_sum hpt
          _ = r * ((n - r) / (r - 1)) := by rw [sum_const, smul_eq_mul, hTr]
      have huniv_ne : (univ : Finset (Fin n)).Nonempty := by
        obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < T.card)
        exact ⟨v, mem_univ v⟩
      obtain ⟨vstar, _, hvmax⟩ := exists_max_image (univ : Finset (Fin n))
        (fun v => (K.filter (fun B => v ∈ B)).card) huniv_ne
      let Sstar := K.filter (fun B => vstar ∈ B)
      let m := Sstar.card
      have hm1 : 1 ≤ m := by
        obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < T.card)
        have h1 : 1 ≤ (K.filter (fun B => v0 ∈ B)).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hv0⟩⟩
        exact h1.trans (hvmax v0 (mem_univ v0))
      have hm2 : m ≤ (n - 1) / (r - 1) := vertex_deg_le_div_w9 (by omega) K unif linear vstar
      have hD_rm : D + r ≤ r * m := by
        rw [hD_plus_r]
        calc ∑ v ∈ T, (K.filter (fun B => v ∈ B)).card
            ≤ ∑ _v ∈ T, m := sum_le_sum fun v _ => hvmax v (mem_univ v)
          _ = r * m := by rw [sum_const, smul_eq_mul, hTr]
      have hstar_pw : (Sstar : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase vstar) := by
        intro B₁ hB₁ B₂ hB₂ hne
        refine disjoint_left.mpr fun w hw1 hw2 => ?_
        have hsub : ({vstar, w} : Finset (Fin n)) ⊆ B₁ ∩ B₂ :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp hB₁).2, (mem_filter.mp hB₂).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
        have hle := (card_le_card hsub).trans (linear B₁ (mem_filter.mp hB₁).1 B₂ (mem_filter.mp hB₂).1 hne)
        rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
      have hstar_sub : Sstar.biUnion (fun B => B.erase vstar) ⊆ univ.erase vstar := by
        intro w hw; obtain ⟨B, _, hwB⟩ := mem_biUnion.mp hw
        exact mem_erase.mpr ⟨(mem_erase.mp hwB).1, mem_univ w⟩
      have hsum_all_deg : ∑ w : Fin n, (K.filter (fun B => w ∈ B)).card = r * K.card := by
        rw [sum_deg_eq_sum_card_w9]
        calc ∑ B ∈ K, B.card = ∑ _B ∈ K, r := sum_congr rfl unif
          _ = r * K.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      have hstar_bd : m * (D + r + 1) ≤ m * m + r * (M + 1) := by
        have h1 : m * (D + r) ≤ ∑ B ∈ Sstar, ∑ w ∈ B, (K.filter (fun A => w ∈ A)).card := by
          calc m * (D + r) = ∑ _B ∈ Sstar, (D + r) := by rw [sum_const, smul_eq_mul]
            _ ≤ ∑ B ∈ Sstar, ∑ w ∈ B, (K.filter (fun A => w ∈ A)).card :=
                sum_le_sum fun B hB => by rw [hD_plus_r]; exact hTmin B (mem_filter.mp hB).1
        have h2 : ∑ B ∈ Sstar, ∑ w ∈ B, (K.filter (fun A => w ∈ A)).card =
            m * m + ∑ B ∈ Sstar, ∑ w ∈ B.erase vstar, (K.filter (fun A => w ∈ A)).card := by
          have hpt : ∀ B ∈ Sstar, ∑ w ∈ B, (K.filter (fun A => w ∈ A)).card =
              m + ∑ w ∈ B.erase vstar, (K.filter (fun A => w ∈ A)).card := fun B hB =>
            (add_sum_erase B (fun w => (K.filter (fun A => w ∈ A)).card) (mem_filter.mp hB).2).symm
          rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul]
        have h3 : (∑ B ∈ Sstar, ∑ w ∈ B.erase vstar, (K.filter (fun A => w ∈ A)).card) + m ≤ r * K.card := by
          calc (∑ B ∈ Sstar, ∑ w ∈ B.erase vstar, (K.filter (fun A => w ∈ A)).card) + m
              = (∑ w ∈ Sstar.biUnion (fun B => B.erase vstar), (K.filter (fun A => w ∈ A)).card) + m := by
                rw [sum_biUnion hstar_pw]
            _ ≤ (∑ w ∈ univ.erase vstar, (K.filter (fun A => w ∈ A)).card) + m :=
                Nat.add_le_add_right (sum_le_sum_of_subset hstar_sub) m
            _ = ∑ w : Fin n, (K.filter (fun A => w ∈ A)).card := by
                rw [Nat.add_comm]
                exact add_sum_erase univ (fun w => (K.filter (fun A => w ∈ A)).card) (mem_univ vstar)
            _ = r * K.card := hsum_all_deg
        rw [hKeq] at h3
        linarith only [h1, h2, h3]
      have hbad := hno D m hm1 hm2 hD_le_nr hD_rm hstar_bd
      rw [hKeq] at hstall
      exact absurd hstall (not_le_of_gt hbad)

/-- **Corollary W9-1MOVE-UNIV (Single Closed-Form Quadratic Inequality, ZERO Quantifiers!):**
For EVERY `r ≥ 3`, EVERY `n`, and EVERY `r`-uniform linear hypergraph `K` on `Fin n`:
if `r * r * (K.card - 1) + r * (n - r) * ((n - r) / (r - 1)) < 2 * n * n`,
then `K` is properly `n`-edge-colorable!
Closes `n^2/18` (`33.3%` of `STS(n)`, `r=3`), `n^2/24` (`50.0%` of `S(2,4,n)`, `r=4`),
`60.0%` (`r=5`), `66.7%` (`r=6`), `80.0%` (`r=10`)! -/
theorem one_move_univ_closed_form {n r : ℕ} (hr : 3 ≤ r)
    (K : Finset (Finset (Fin n)))
    (unif : ∀ A ∈ K, A.card = r)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : r * r * (K.card - 1) + r * (n - r) * ((n - r) / (r - 1)) < 2 * n * n) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  refine one_move_star_uniform hr K.card K le_rfl unif linear ?_
  intro D m _ _ hD _ _
  have h1 : (n - r) * D ≤ r * (n - r) * ((n - r) / (r - 1)) := by
    calc (n - r) * D ≤ (n - r) * (r * ((n - r) / (r - 1))) := Nat.mul_le_mul_left (n - r) hD
      _ = r * (n - r) * ((n - r) / (r - 1)) := by ring
  omega

end E19Wave9OneMove

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

open Finset
open scoped Classical

/-- Direct bridge: ANY proper `n`-edge-coloring of `K` immediately produces a disjoint-group packing
`G'` beating `sum i, (R i).card` whenever `K.card = U.card + k + sum i, (R i).card` and `n < U.card + k`. -/
private lemma group_pack_of_coloring {n k : ℕ}
    (K : Finset (Finset (Fin n)))
    (R : Fin k → Finset (Finset (Fin n)))
    (U : Finset (Finset (Fin n)))
    (hcard : K.card = U.card + k + (∑ i : Fin k, (R i).card))
    (hn : n < U.card + k)
    (hcol : ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ G' : Finset (Finset (Finset (Fin n))),
      (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
      (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
      (∑ i : Fin k, (R i).card) < (G'.biUnion id).card - G'.card := by
  obtain ⟨c, hc⟩ := hcol
  let cls : Fin n → Finset (Finset (Fin n)) :=
    fun j => K.filter (fun A => ∃ h : A ∈ K, c ⟨A, h⟩ = j)
  let J : Finset (Fin n) := univ.filter (fun j => 2 ≤ (cls j).card)
  let J_small : Finset (Fin n) := univ.filter (fun j => ¬ 2 ≤ (cls j).card)
  let G' : Finset (Finset (Finset (Fin n))) := J.image cls
  have hcls_pw : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → Disjoint (cls j₁) (cls j₂) := by
    intro j₁ j₂ hne
    refine disjoint_left.mpr fun A h1 h2 => ?_
    obtain ⟨_, hA1, hc1⟩ := mem_filter.mp h1
    obtain ⟨_, hA2, hc2⟩ := mem_filter.mp h2
    exact hne (hc1.symm.trans hc2)
  have hcls_inj : Set.InjOn cls (J : Set (Fin n)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hpos : 0 < (cls j₁).card := by have := (mem_filter.mp hj₁).2; omega
    obtain ⟨A, hA1⟩ := card_pos.mp hpos
    have hA2 : A ∈ cls j₂ := heq ▸ hA1
    obtain ⟨_, _, hc1⟩ := mem_filter.mp hA1
    obtain ⟨_, _, hc2⟩ := mem_filter.mp hA2
    exact hc1.symm.trans hc2
  have hG'_prop : ∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hg
    refine ⟨filter_subset _ _, (mem_filter.mp hj).2, ?_⟩
    intro A hA B hB hne
    obtain ⟨hAK, _, hcA⟩ := mem_filter.mp hA
    obtain ⟨hBK, _, hcB⟩ := mem_filter.mp hB
    by_contra hnd
    have hinter : (A ∩ B).Nonempty := not_disjoint_iff_nonempty_inter.mp hnd
    exact hc ⟨A, hAK⟩ ⟨B, hBK⟩ (fun e => hne (congrArg Subtype.val e)) hinter (hcA.trans hcB.symm)
  have hG'_pw : ∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂ := by
    intro g₁ hg₁ g₂ hg₂ hne
    obtain ⟨j₁, _, rfl⟩ := mem_image.mp hg₁
    obtain ⟨j₂, _, rfl⟩ := mem_image.mp hg₂
    have hjne : j₁ ≠ j₂ := fun e => hne (by rw [e])
    exact hcls_pw j₁ j₂ hjne
  have hG'_card : G'.card = J.card := card_image_of_injOn hcls_inj
  have hbiU_card : (G'.biUnion id).card = ∑ j ∈ J, (cls j).card := by
    have h1 : (G'.biUnion id).card = ∑ g ∈ G', g.card :=
      card_biUnion (fun g₁ hg₁ g₂ hg₂ hne => hG'_pw g₁ hg₁ g₂ hg₂ hne)
    rw [h1, sum_image (fun j₁ hj₁ j₂ hj₂ heq => hcls_inj hj₁ hj₂ heq)]
  have hK_eq_biU : K = univ.biUnion cls := by
    ext A
    simp only [mem_biUnion, mem_univ, true_and, cls, mem_filter]
    constructor
    · intro hAK; exact ⟨c ⟨A, hAK⟩, hAK, hAK, rfl⟩
    · rintro ⟨_, hAK, _, _⟩; exact hAK
  have hK_sum : K.card = ∑ j : Fin n, (cls j).card := by
    conv_lhs => rw [hK_eq_biU]
    exact card_biUnion (fun j₁ _ j₂ _ hne => hcls_pw j₁ j₂ hne)
  have hsplit : ∑ j : Fin n, (cls j).card = (∑ j ∈ J, (cls j).card) + (∑ j ∈ J_small, (cls j).card) := by
    rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun j : Fin n => 2 ≤ (cls j).card)]
  have hsmall_le : ∑ j ∈ J_small, (cls j).card ≤ J_small.card := by
    calc ∑ j ∈ J_small, (cls j).card ≤ ∑ _j ∈ J_small, 1 :=
          sum_le_sum fun j hj => by have := (mem_filter.mp hj).2; omega
      _ = J_small.card := by simp
  have hJ_sum : J.card + J_small.card = n := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := fun j => 2 ≤ (cls j).card)
    simpa only [card_univ, Fintype.card_fin] using h1
  have hG'_le_biU : G'.card ≤ (G'.biUnion id).card := by
    rw [hG'_card, hbiU_card]
    calc J.card = ∑ _j ∈ J, 1 := by simp
      _ ≤ ∑ j ∈ J, (cls j).card := sum_le_sum fun j hj => by have := (mem_filter.mp hj).2; omega
  refine ⟨G', hG'_prop, hG'_pw, ?_⟩
  omega

/-- Branch 1 (`r = 3` Uniform Frontier, `19 <= n`, the `STS(19)` frontier!):
Closes ALL `n = 15, 16, 17, 18` unconditionally, `57.5%` of full `STS(n)` via `Theorem W9-1MOVE-STAR`
(including closed-form `n^2/18 + n` barrier `2*n^2 <= 9*(|K| - 1) + 3*(n - 3)*((n - 3)/2)`),
and sharp `U+_max_sharp` maximal-matching peeling. -/
def H1 : Prop := ∀ (n : ℕ) (K : Finset (Finset (Fin n))), 19 ≤ n →
  (∀ A ∈ K, A.card = 3) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
  2 * n + 2 ≤ K.card →
  (∀ M ⊆ K, M.Nonempty → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) → 2 * n + M.card ≤ K.card + 1) →
  2 * n * n ≤ 9 * (K.card - 1) + 3 * (n - 3) * ((n - 3) / 2) →
  (∃ D m : ℕ, 1 ≤ m ∧ m ≤ (n - 1) / 2 ∧ D ≤ 3 * ((n - 3) / 2) ∧ D + 3 ≤ 3 * m ∧
    m * (D + 4) ≤ m * m + 3 * K.card ∧ 2 * n * n ≤ 9 * (K.card - 1) + (n - 3) * D) →
  (∀ T : ℕ, T + max ((n - 1) / 2) 7 < n →
    T + 3 * ((n - 3) / 2) + 5 < 2 * n →
    (T + 9 < n ∨ T + 3 * ((n - 3) / 2) + 9 < 2 * n) →
    T + 3 * ((n - 3) / 2) + 6 < 2 * n →
    T + 3 * ((n - 3) / 2) + max ((n - 4) / 2) 7 ≤ 2 * n →
    2 * n + T < K.card) →
  ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- Branch 2 (`4 <= r` Uniform Frontier):
Closes `r = 4` (`n <= 33`), `r = 5` (`n <= 52`), `r = 6` (`n <= 75`),
ALL `r >= 5` up to `phi^2 r^2`, ALL `r >= 8` up to `3.000 r^2` (`n <= 3*r^2 - 7*r - 2`),
ALL `r >= 4, n >= 2*r^2` up to `((3r - 5)/(r - 1))n - O(r^2)`,
`67.7%..86.8%..->100%` of full `S(2, r, n)` via `Theorem W9-1MOVE-STAR`, and sharp `U+_max_sharp`. -/
def H2 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), 4 ≤ r → 2 * r * r - r ≤ n →
  (r = 4 → 34 ≤ n) → (r = 5 → 53 ≤ n) → (r = 6 → 76 ≤ n) →
  (5 ≤ r → (3 * r * r - 4 * r + 1) * n < n * n + r * r * (r - 1) * (r - 2)) →
  (8 ≤ r → 3 * r * r - 7 * r - 1 ≤ n) →
  (8 ≤ r → (4 * r * r - 8 * r + 1) * n + 10 * r * r * r + 9 * r < n * n + 3 * r * r * r * r + 12 * r * r) →
  (∀ A ∈ K, A.card = r) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
  2 * n + 2 ≤ K.card →
  (∀ M ⊆ K, M.Nonempty → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) → 2 * n + M.card ≤ K.card + 1) →
  (2 * r * r ≤ n → (3 * r - 5) * n < (r - 1) * K.card + (r - 1) * (r * r - r + 1)) →
  2 * n * n ≤ r * r * (K.card - 1) + r * (n - r) * ((n - r) / (r - 1)) →
  (∃ D m : ℕ, 1 ≤ m ∧ m ≤ (n - 1) / (r - 1) ∧ D ≤ r * ((n - r) / (r - 1)) ∧ D + r ≤ r * m ∧
    m * (D + r + 1) ≤ m * m + r * K.card ∧ 2 * n * n ≤ r * r * (K.card - 1) + (n - r) * D) →
  (∀ T : ℕ, T + max ((n - 1) / (r - 1)) (r * r - r + 1) < n →
    T + r * ((n - r) / (r - 1)) + (r * r + 2 * ((r - 1) * (r - 1))) / 3 < 2 * n →
    (T + r * r < n ∨ T + r * ((n - r) / (r - 1)) + r * r < 2 * n) →
    T + r * ((n - r) / (r - 1)) + (r * r) / 2 + 2 < 2 * n →
    T + r * ((n - r) / (r - 1)) + max ((n - r - 1) / (r - 1)) (r * r - r + 1) ≤ 2 * n →
    2 * n + T < K.card) →
  ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

section

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro branch1 branch2 n r K hr hn_ge _hdeg_gap unif linear hdeg_hits hthree hK_ge hU1M _hUplus_old
    k L R U _hLK _hRK _hR1 _hLR _hdisj_in _hdisj_out _hLinj _hUK _hdisjU _hUint _hLU
    hK_eq hn_lt _h2rk _hno2 _hno1 _hdep
  -- Gate 1: `Theorem W9-1MOVE-STAR` (`one_move_star_uniform`, 57.5%..86.8%..->100% of S(2,r,n)!)
  by_cases h_star : ∃ D m : ℕ, 1 ≤ m ∧ m ≤ (n - 1) / (r - 1) ∧
      D ≤ r * ((n - r) / (r - 1)) ∧ D + r ≤ r * m ∧
      m * (D + r + 1) ≤ m * m + r * K.card ∧
      2 * n * n ≤ r * r * (K.card - 1) + (n - r) * D
  swap
  · exact group_pack_of_coloring K R U hK_eq hn_lt
      (E19Wave9OneMove.one_move_star_uniform hr K.card K le_rfl unif linear
        (fun D m hm1 hm2 hD1 hD2 hst => by
          by_contra hle; exact h_star ⟨D, m, hm1, hm2, hD1, hD2, hst, by omega⟩))
  -- Quantifier-free closed-form consequence (`W9-1MOVE-UNIV`)
  have h_univ : 2 * n * n ≤ r * r * (K.card - 1) + r * (n - r) * ((n - r) / (r - 1)) := by
    obtain ⟨D, _, _, _, hD1, _, _, hbd⟩ := h_star
    have hmul : (n - r) * D ≤ r * (n - r) * ((n - r) / (r - 1)) := by
      calc (n - r) * D ≤ (n - r) * (r * ((n - r) / (r - 1))) := Nat.mul_le_mul_left _ hD1
        _ = r * (n - r) * ((n - r) / (r - 1)) := by ring
    omega
  -- Gate 2: Sharp maximal-matching peeling (`MaximalPeelUPlus.maximal_peel_uplus_closed_form`)
  by_cases h_uplus : ∃ T : ℕ,
      T + max ((n - 1) / (r - 1)) (r * r - r + 1) < n ∧
      T + r * ((n - r) / (r - 1)) + (r * r + 2 * ((r - 1) * (r - 1))) / 3 < 2 * n ∧
      (T + r * r < n ∨ T + r * ((n - r) / (r - 1)) + r * r < 2 * n) ∧
      T + r * ((n - r) / (r - 1)) + (r * r) / 2 + 2 < 2 * n ∧
      T + r * ((n - r) / (r - 1)) + max ((n - r - 1) / (r - 1)) (r * r - r + 1) ≤ 2 * n ∧
      K.card ≤ 2 * n + T
  · obtain ⟨T, h1, h2, h3, h4, h5, h6⟩ := h_uplus
    exact group_pack_of_coloring K R U hK_eq hn_lt
      (MaximalPeelUPlus.maximal_peel_uplus_closed_form hr unif linear h1 h2 h3 h4 h5 h6)
  have h_no_uplus : ∀ T : ℕ,
      T + max ((n - 1) / (r - 1)) (r * r - r + 1) < n →
      T + r * ((n - r) / (r - 1)) + (r * r + 2 * ((r - 1) * (r - 1))) / 3 < 2 * n →
      (T + r * r < n ∨ T + r * ((n - r) / (r - 1)) + r * r < 2 * n) →
      T + r * ((n - r) / (r - 1)) + (r * r) / 2 + 2 < 2 * n →
      T + r * ((n - r) / (r - 1)) + max ((n - r - 1) / (r - 1)) (r * r - r + 1) ≤ 2 * n →
      2 * n + T < K.card := by
    intro T h1 h2 h3 h4 h5
    by_contra hle; exact h_uplus ⟨T, h1, h2, h3, h4, h5, by omega⟩
  -- Split `r = 3` (Branch 1) vs `4 <= r` (Branch 2)
  by_cases hr3 : r = 3
  · subst hr3
    by_cases hn15 : n = 15
    · subst hn15
      exact group_pack_of_coloring K R U hK_eq hn_lt (MaximalPeelUPlus.sts15_colorable unif linear)
    by_cases hn16 : n = 16
    · subst hn16
      exact group_pack_of_coloring K R U hK_eq hn_lt (MaximalPeelUPlus.uniform_r3_n16_colorable unif linear)
    by_cases hn17 : n = 17
    · subst hn17
      exact group_pack_of_coloring K R U hK_eq hn_lt (E19Wave7Finite.uniform_r3_n17_colorable unif linear)
    by_cases hn18 : n = 18
    · subst hn18
      exact group_pack_of_coloring K R U hK_eq hn_lt (E19Wave7Finite.uniform_r3_n18_colorable unif linear)
    have hn19 : 19 ≤ n := by omega
    refine group_pack_of_coloring K R U hK_eq hn_lt
      (branch1 n K hn19 unif linear hdeg_hits hthree hK_ge hU1M h_univ h_star ?_)
    intro T h1 h2 h3 h4 h5
    exact h_no_uplus T h1 h2 h3 h4 h5
  · have hr4 : 4 ≤ r := by omega
    have hrr1_le_n : r * r + 1 ≤ n := by
      have : r * r + 1 + r ≤ 2 * r * r := by nlinarith only [hr4]
      omega
    by_cases h_r4a : r = 4 ∧ n ≤ 30
    · obtain ⟨rfl, hn30⟩ := h_r4a
      exact group_pack_of_coloring K R U hK_eq hn_lt
        (MaximalPeelUPlus.uniform_r4_25_to_30_colorable (by omega) hn30 unif linear)
    by_cases h_r4b : r = 4 ∧ n ≤ 33
    · obtain ⟨rfl, hn33⟩ := h_r4b
      exact group_pack_of_coloring K R U hK_eq hn_lt
        (E19Wave7Finite.uniform_r4_31_to_33_colorable (by omega) hn33 unif linear)
    by_cases h_r5 : r = 5 ∧ n ≤ 52
    · obtain ⟨rfl, hn52⟩ := h_r5
      exact group_pack_of_coloring K R U hK_eq hn_lt
        (MaximalPeelUPlus.uniform_r5_45_to_52_colorable (by omega) hn52 unif linear)
    by_cases h_r6 : r = 6 ∧ n ≤ 75
    · obtain ⟨rfl, hn75⟩ := h_r6
      exact group_pack_of_coloring K R U hK_eq hn_lt
        (MaximalPeelUPlus.uniform_r6_66_to_75_colorable (by omega) hn75 unif linear)
    by_cases h_phi : 5 ≤ r ∧ n * n + r * r * (r - 1) * (r - 2) ≤ (3 * r * r - 4 * r + 1) * n
    · exact group_pack_of_coloring K R U hK_eq hn_lt
        (MaximalPeelUPlus.uniform_all_r_golden_ratio_closure h_phi.1 hrr1_le_n h_phi.2 unif linear)
    by_cases h_3r2_lin : 8 ≤ r ∧ n ≤ 3 * r * r - 7 * r - 2
    · exact group_pack_of_coloring K R U hK_eq hn_lt
        (E19Wave7Finite.uniform_all_r_le_3r2_sub_7r h_3r2_lin.1 hrr1_le_n h_3r2_lin.2 unif linear)
    by_cases h_3r2 : 8 ≤ r ∧ n * n + 3 * r * r * r * r + 12 * r * r ≤ (4 * r * r - 8 * r + 1) * n + 10 * r * r * r + 9 * r
    · exact group_pack_of_coloring K R U hK_eq hn_lt
        (E19Wave7Finite.uniform_all_r_3r2_closure h_3r2.1 hrr1_le_n h_3r2.2 unif linear)
    by_cases h_dens3 : 2 * r * r ≤ n ∧ (r - 1) * K.card + (r - 1) * (r * r - r + 1) ≤ (3 * r - 5) * n
    · exact group_pack_of_coloring K R U hK_eq hn_lt
        (MaximalPeelUPlus.uniform_all_n_density_3r_minus_5 hr4 h_dens3.1 unif linear h_dens3.2)
    refine group_pack_of_coloring K R U hK_eq hn_lt
      (branch2 n r K hr4 hn_ge (fun h => by omega) (fun h => by omega) (fun h => by omega)
        (fun h => by omega) (fun h => by omega) (fun h => by omega)
        unif linear hdeg_hits hthree hK_ge hU1M (fun h => by omega) h_univ h_star h_no_uplus)

end

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
