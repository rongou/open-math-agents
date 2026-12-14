import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Wave 7 + Wave 8 Non-Uniform Spectral + Sorted-Telescoping 1-MOVE + Giant-Free |K|<=2n (n>=50)
+ ALL-n Bounded-Rank t=1 + Mission 8B r=4 n=28 Reduction of
`OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1.H1` (Strictly Non-Uniform Branch).

Unconditionally eliminates via proper `n`-coloring (bridged to strict packing saving):
1. Complete ZERO-`b_max`-cap `|K| <= 2n` cutoff closure at `(r=3, n=15)`, sharp `(r=3, n=16)`,
   `(r=4, n=28)`, and `(r=5, n=45)` (where `n = 17` is the exact sharp failure threshold for `r=3` pair-coloring).
2. Bounded-rank non-uniform Theorem U (`|K| <= 2n` for `b <= (5/3)r` / unified polynomial gap / `b <= 2r - 3` large `n`).
3. ZERO-`b_max`-cap Hybrid Quadratic `Omega(n^2 / b^3)` EFL (`theorem_w7_quad_hybrid_big_blocks`).
4. ZERO-`b_max`-cap Deterministic Caro-Wei `S_2` peeling (`S_2 <= n^2 / 4`) and Hybrid Caro-Wei + `(C3)` Stop-A.
5. ZERO-`b_max`-cap Hybrid `W7-MATCH` (exponential & fixed-`s`) peeling + `(C3)` Stop-A on `Ksmall = {|A| = r}`,
   plus bounded-rank `W7-MATCH` exponential peeling (`5.02n`..`331n`).

Splits the strictly non-uniform remainder into 3 clean EFL leaves:
- `H1`: Razor-thin sliver `2n - O(n^(4/5)) < |K| <= 2n` (forced huge block, excludes sharp cutoffs).
- `H2`: Dense moderate-rank `2n + 1 <= |K|`, `forall A in K, |A| < 2r`.
- `H3`: Dense unbounded-rank `2n + 1 <= |K|`, `exists A in K, 2r <= |A|`.
-/


namespace E19Wave7Spec

open Finset Matrix
open scoped Classical
open E19Wave5

section SpectralCore

variable (disjGraph : ∀ {n : ℕ} (H : Finset (Finset (Fin n))), SimpleGraph {A : Finset (Fin n) // A ∈ H})
variable (hDG : ∀ {n : ℕ} (H : Finset (Finset (Fin n))) (A B : {A : Finset (Fin n) // A ∈ H}),
  (disjGraph H).Adj A B ↔ A ≠ B ∧ Disjoint A.1 B.1)

private lemma adj_of_reachable_ne {α : Type*} {G : SimpleGraph α} {u v : α}
    (hr : G.Reachable u v) (hne : u ≠ v) : ∃ w, G.Adj u w := by
  obtain ⟨p⟩ := hr
  cases p with
  | nil => exact (hne rfl).elim
  | cons hadj _ => exact ⟨_, hadj⟩

private lemma C3_implies_C2 (n r T : ℕ) (hr : 3 ≤ r)
    (hC3 : 2 * (r - 1) * T + (r - 1) * (2 * r * r - 1) < (r - 2) * n) :
    max ((n - 1) / (r - 1)) (r * r - r + 1) + T ≤ n := by
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  have h1 : 1 ≤ 2 * r * r := by nlinarith
  have hrr : r ≤ r * r := by nlinarith
  have hpart1 : (n - 1) / (r - 1) + T ≤ n := by
    have hdiv : (n - 1) / (r - 1) * (r - 1) ≤ n - 1 := Nat.div_mul_le_self (n - 1) (r - 1)
    have hmul : ((n - 1) / (r - 1) + T) * (2 * (r - 1)) ≤ n * (2 * (r - 1)) := by
      have hpos_n : 1 ≤ n := by
        by_contra hn0
        have : n = 0 := by omega
        subst this; simp at hC3
      zify [hr1, hr2, h1, hpos_n] at hr hC3 hdiv ⊢
      nlinarith
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hpart2 : (r * r - r + 1) + T ≤ n := by
    have hmul : ((r * r - r + 1) + T) * (2 * (r - 1)) ≤ n * (2 * (r - 1)) := by
      zify [hr1, hr2, h1, hrr] at hr hC3 ⊢
      nlinarith
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  rcases le_total ((n - 1) / (r - 1)) (r * r - r + 1) with h | h
  · rw [max_eq_right h]; exact hpart2
  · rw [max_eq_left h]; exact hpart1

include disjGraph hDG in
/-- Universal `(C3)`-Only Stop-A Lemma: under `(C3)` alone, every `r`-uniform linear `K'`
on `Fin n` with `K'.card ≤ 2 * (n - t)` (`t ≤ T`) is properly `(n - t)`-colorable. -/
theorem stopA_unif_of_C3_aux {n r T t : ℕ} (K' : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hunif : ∀ A ∈ K', A.card = r)
    (hlin : ∀ A ∈ K', ∀ B ∈ K', A ≠ B → (A ∩ B).card ≤ 1)
    (hC3 : 2 * (r - 1) * T + (r - 1) * (2 * r * r - 1) < (r - 2) * n)
    (htT : t ≤ T)
    (hK'_le : K'.card ≤ 2 * (n - t)) :
    ∃ c : K' → Fin (n - t), ∀ A B : K', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have hC2 : max ((n - 1) / (r - 1)) (r * r - r + 1) + T ≤ n := C3_implies_C2 n r T hr hC3
  have htn : t ≤ n := by omega
  have hno_viol : ∀ H ⊆ K', H.card + (disjGraph H).oddComponents.ncard ≤ 2 * (n - t) := by
    intro H hHK'
    by_contra hgt
    have hviol : 2 * (n - t) + 1 ≤ H.card + (disjGraph H).oddComponents.ncard := by omega
    have hH_unif : ∀ A ∈ H, A.card = r := fun A hA => hunif A (hHK' hA)
    have hH_size : ∀ A ∈ H, r ≤ A.card := fun A hA => (hH_unif A hA).ge
    have hH_lin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1 :=
      fun A hA B hB hne => hlin A (hHK' hA) B (hHK' hB) hne
    by_cases hneg : ∃ C : (disjGraph H).ConnectedComponent,
        ∃ v : C.supp → ℝ, dotProduct v ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) < 0
    · obtain ⟨Cstar, hv⟩ := hneg
      have hcondA : 2 * (r - 1) * t + r * r * (r - 2) < (r - 2) * n := by
        have h1 : 2 * (r - 1) * t ≤ 2 * (r - 1) * T := Nat.mul_le_mul_left _ htT
        have h2 : r * r * (r - 2) ≤ (r - 1) * (2 * r * r - 1) := by
          have hr1 : 1 ≤ r := by omega
          have hr2 : 2 ≤ r := by omega
          have hrr : 1 ≤ 2 * r * r := by nlinarith
          zify [hr1, hr2, hrr] at hr ⊢; nlinarith
        omega
      exact unif_caseA_budget_contra disjGraph hDG H hr htn hH_unif hH_lin
        ((Finset.card_le_card hHK').trans hK'_le) hviol hcondA Cstar hv
    · push Not at hneg
      let V := {A : Finset (Fin n) // A ∈ H}
      let Comp := (disjGraph H).ConnectedComponent
      by_cases hbig : ∃ C : Comp, 2 ≤ Fintype.card C.supp
      · obtain ⟨C1, hC1_ge2⟩ := hbig
        have hex_edge : ∃ A B : C1.supp, (disjGraph H).Adj A.1 B.1 := by
          have hcard_gt1 : 1 < (Finset.univ : Finset C1.supp).card := by
            rw [Finset.card_univ]; omega
          obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.mp hcard_gt1
          have hreach : (disjGraph H).Reachable x.1 y.1 := by
            rw [← SimpleGraph.ConnectedComponent.eq]
            have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C1 x.1).mp x.2
            have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C1 y.1).mp y.2
            exact h1.trans h2.symm
          obtain ⟨v, hadj⟩ := adj_of_reachable_ne hreach (fun h => hxy (Subtype.ext h))
          have hv_in : v ∈ C1.supp :=
            (SimpleGraph.ConnectedComponent.mem_supp_iff C1 v).mpr
              ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans
                ((SimpleGraph.ConnectedComponent.mem_supp_iff C1 x.1).mp x.2))
          exact ⟨x, ⟨v, hv_in⟩, hadj⟩
        obtain ⟨A1, B1, hadj1⟩ := hex_edge
        have hR1_le : H.card - Fintype.card C1.supp ≤ r * r := by
          have h := adj_card_mul_ge_outside disjGraph hDG H hH_lin C1 hadj1
          rw [hH_unif A1.1.1 A1.1.2, hH_unif B1.1.1 B1.1.2] at h
          exact h
        have hsMat_psd : ∀ x : V → ℝ, 0 ≤ dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) := by
          intro x; rw [sMat_quad_split disjGraph H x]; exact Finset.sum_nonneg fun C _ => hneg C _
        have hker_sub : LinearMap.ker (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ))) ≤
            LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0))) := by
          intro x hx
          change (Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x = 0
          have hgx : ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x = 0 := hx
          have hq0 : dotProduct x (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x) = 0 := by rw [hgx, dotProduct_zero]
          rw [dotProduct_gramMat_eq disjGraph hDG H hH_lin x] at hq0
          have hs0 : dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) = 0 := by
            have h1 : 0 ≤ (∑ A : V, x A) ^ 2 := sq_nonneg _
            have h2 : 0 ≤ dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) := hsMat_psd x
            linarith
          exact psd_mulVec_eq_zero_of_quad_eq_zero (sMat_isHermitian disjGraph H) hsMat_psd hs0
        have hsMat_rank_le : (Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0).rank ≤ n := by
          have hker_le := Submodule.finrank_mono hker_sub
          have hfn_S := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))
          have hfn_G := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)))
          have hG_le : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)))) ≤ n :=
            gramMat_rank_le H
          change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))) ≤ n
          omega
        have hC1_rank_le : (Matrix.of fun (A B : C1.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0).rank ≤ n := by
          have h1 : (Matrix.of fun (A B : C1.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0).rank ≤ ∑ C : Comp, (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0).rank :=
            Finset.single_le_sum (f := fun C : Comp => (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0).rank) (fun _ _ => Nat.zero_le _) (Finset.mem_univ C1)
          exact (h1.trans (sum_comp_rank_le_sMat_rank disjGraph H)).trans hsMat_rank_le
        have hC1_mul : Fintype.card C1.supp * (r - 1) ≤ n * r :=
          (caseB_comp_rank_nat_ineq disjGraph H (by omega) hH_size C1 (hneg C1)).trans
            (Nat.mul_le_mul_right r hC1_rank_le)
        have hodd_le : (disjGraph H).oddComponents.ncard ≤ 1 + (H.card - Fintype.card C1.supp) := by
          let Rfin : Finset V := Finset.univ.filter (fun A : V => A ∉ C1.supp)
          have hRfin_card : Rfin.card = H.card - Fintype.card C1.supp := by
            have hCfin : (Finset.univ.filter (fun A : V => A ∈ C1.supp)).card = Fintype.card C1.supp := by
              refine Finset.card_bij (fun A hA => (⟨A, (Finset.mem_filter.mp hA).2⟩ : C1.supp))
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩, rfl⟩)
            have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
              (p := fun A : V => A ∈ C1.supp)
            have hV : (Finset.univ : Finset V).card = H.card := by simp [V]
            rw [hCfin, hV] at hpart
            have hReq : (Finset.univ.filter (fun A : V => ¬ A ∈ C1.supp)).card = Rfin.card := rfl
            rw [hReq] at hpart; omega
          have hother_le : ((disjGraph H).oddComponents \ {C1}).ncard ≤ Rfin.card := by
            let pick : Comp → V := fun C => C.nonempty_supp.choose
            have hpick_mem : ∀ C : Comp, pick C ∈ C.supp := fun C => C.nonempty_supp.choose_spec
            have hpick_inj : Function.Injective pick := by
              intro D₁ D₂ hEq
              have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff D₁ (pick D₁)).mp (hpick_mem D₁)
              have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff D₂ (pick D₂)).mp (hpick_mem D₂)
              rw [← h1, ← h2, hEq]
            have himg : pick '' ((disjGraph H).oddComponents \ {C1}) ⊆ (Rfin : Set V) := by
              rintro _ ⟨C, hC, rfl⟩
              rw [Finset.mem_coe]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
              have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C (pick C)).mp (hpick_mem C)
              have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C1 (pick C)).mp hmem
              exact hC.2 (h1.symm.trans h2)
            calc ((disjGraph H).oddComponents \ {C1}).ncard
                = (pick '' ((disjGraph H).oddComponents \ {C1})).ncard :=
                  (Set.ncard_image_of_injective _ hpick_inj).symm
              _ ≤ (Rfin : Set V).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
              _ = Rfin.card := Set.ncard_coe_finset Rfin
          have hsub : (disjGraph H).oddComponents ⊆ insert C1 ((disjGraph H).oddComponents \ {C1}) := by
            intro C hC; exact if hEq : C = C1 then Or.inl hEq else Or.inr ⟨hC, hEq⟩
          have h1 : (disjGraph H).oddComponents.ncard ≤ ((disjGraph H).oddComponents \ {C1}).ncard + 1 :=
            (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
          omega
        have hev := card_add_oddComponents_even disjGraph H
        have hviol2 : 2 * (n - t) + 2 ≤ H.card + (disjGraph H).oddComponents.ncard := by
          rcases hev with ⟨q, hq⟩; omega
        have hC1_le_H : Fintype.card C1.supp ≤ H.card := by
          have h1 : Fintype.card C1.supp = (Finset.univ.filter (fun A : V => A ∈ C1.supp)).card := by
            refine Finset.card_bij (fun (e : C1.supp) _ => e.1)
              (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
          rw [h1]
          calc (Finset.univ.filter (fun A : V => A ∈ C1.supp)).card
              ≤ (Finset.univ : Finset V).card := Finset.card_filter_le _ _
            _ = H.card := by simp [V]
        have hC1_lo : 2 * (n - t) + 1 ≤ Fintype.card C1.supp + 2 * (r * r) := by omega
        have h1' : 1 ≤ r := by omega
        have h2' : 2 ≤ r := by omega
        have h3' : 1 ≤ 2 * r * r := by nlinarith
        have htT' : 2 * (r - 1) * t ≤ 2 * (r - 1) * T := Nat.mul_le_mul_left _ htT
        zify [h1', h2', h3', htn] at hr hC3 htT' hC1_lo hC1_mul
        nlinarith
      · push Not at hbig
        have hinter : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty := by
          intro A hA B hB hAB
          by_contra hnot
          have hdisj : Disjoint A B :=
            Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
          let vA : V := ⟨A, hA⟩
          let vB : V := ⟨B, hB⟩
          have hneV : vA ≠ vB := fun h => hAB (congrArg Subtype.val h)
          have hadj : (disjGraph H).Adj vA vB := (hDG H vA vB).mpr ⟨hneV, hdisj⟩
          let C := (disjGraph H).connectedComponentMk vA
          have hvA_mem : vA ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C vA).mpr rfl
          have hvB_mem : vB ∈ C.supp :=
            (SimpleGraph.ConnectedComponent.mem_supp_iff C vB).mpr
              (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm
          have hpair : ({⟨vA, hvA_mem⟩, ⟨vB, hvB_mem⟩} : Finset C.supp).card = 2 :=
            Finset.card_pair (fun h => hneV (congrArg Subtype.val h))
          have hle2 : 2 ≤ Fintype.card C.supp := by rw [← hpair]; exact Finset.card_le_univ _
          have := hbig C; omega
        have hH_le_max := unif_pairwise_inter_card_le H (by omega) hH_unif hH_lin hinter
        have hodd_le_H : (disjGraph H).oddComponents.ncard ≤ H.card := by
          let pick : Comp → V := fun C => C.nonempty_supp.choose
          have hpick_inj : Function.Injective pick := by
            intro D₁ D₂ hEq
            have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff D₁ (pick D₁)).mp D₁.nonempty_supp.choose_spec
            have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff D₂ (pick D₂)).mp D₂.nonempty_supp.choose_spec
            rw [← h1, ← h2, hEq]
          calc (disjGraph H).oddComponents.ncard
              = (pick '' (disjGraph H).oddComponents).ncard := (Set.ncard_image_of_injective _ hpick_inj).symm
            _ ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
            _ = H.card := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
        omega
  obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ := tutte_matching_or_violator_colors disjGraph hDG K' hK'_le hno_viol
  exact coloring_of_disjoint_matching_colors K' hK'_le L R hL hR hLi hRi hLR hd

lemma complement_pair_count_le {n : ℕ} (H : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    {A₀ : Finset (Fin n)} (hA₀ : A₀ ∈ H) :
    ∑ B ∈ H.erase A₀, (B.card - 1) * (B.card - 2) ≤ (n - A₀.card) * (n - A₀.card - 1) := by
  let W : Finset (Fin n) := Finset.univ \ A₀
  have hW_card : W.card = n - A₀.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A₀), Finset.card_univ, Fintype.card_fin]
  have hpw : ((H.erase A₀) : Set (Finset (Fin n))).PairwiseDisjoint (fun B => (B \ A₀).offDiag) := by
    intro B₁ hB₁ B₂ hB₂ hne
    change Disjoint (B₁ \ A₀).offDiag (B₂ \ A₀).offDiag
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    obtain ⟨hu1, hv1, huv⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hu2, hv2, _⟩ := Finset.mem_offDiag.mp h2
    have hsub : ({u, v} : Finset (Fin n)) ⊆ B₁ ∩ B₂ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hu1).1, (Finset.mem_sdiff.mp hu2).1⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hv1).1, (Finset.mem_sdiff.mp hv2).1⟩
    have h2' : 2 ≤ (B₁ ∩ B₂).card := (Finset.card_pair huv) ▸ Finset.card_le_card hsub
    have := hlin B₁ (Finset.mem_of_mem_erase hB₁) B₂ (Finset.mem_of_mem_erase hB₂) hne
    omega
  have hsub : (H.erase A₀).biUnion (fun B => (B \ A₀).offDiag) ⊆ W.offDiag := by
    rintro ⟨u, v⟩ h
    obtain ⟨B, _, hB⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.mp hB
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, (Finset.mem_sdiff.mp hu).2⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hv).2⟩, huv⟩
  have hterm : ∀ B ∈ H.erase A₀, (B.card - 1) * (B.card - 2) ≤ ((B \ A₀).offDiag).card := by
    intro B hB
    rw [Finset.offDiag_card]
    have hinter : (B ∩ A₀).card ≤ 1 := by
      rw [Finset.inter_comm]
      exact hlin A₀ hA₀ B (Finset.mem_of_mem_erase hB) (Finset.mem_erase.mp hB).1.symm
    have hsdiff : B.card - 1 ≤ (B \ A₀).card := by
      have h1 : (B \ A₀).card + (B ∩ A₀).card = B.card := Finset.card_sdiff_add_card_inter B A₀
      omega
    have h1 : (B.card - 1) * (B.card - 2) ≤ (B \ A₀).card * ((B \ A₀).card - 1) :=
      Nat.mul_le_mul hsdiff (by omega)
    have h2 : (B \ A₀).card * ((B \ A₀).card - 1) = (B \ A₀).card * (B \ A₀).card - (B \ A₀).card := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  calc ∑ B ∈ H.erase A₀, (B.card - 1) * (B.card - 2)
      ≤ ∑ B ∈ H.erase A₀, ((B \ A₀).offDiag).card := Finset.sum_le_sum hterm
    _ = ((H.erase A₀).biUnion (fun B => (B \ A₀).offDiag)).card := (Finset.card_biUnion hpw).symm
    _ ≤ W.offDiag.card := Finset.card_le_card hsub
    _ = (n - A₀.card) * (n - A₀.card - 1) := by
          rw [Finset.offDiag_card, hW_card]
          exact (by rw [Nat.mul_sub_left_distrib, mul_one] :
            (n - A₀.card) * (n - A₀.card - 1) = (n - A₀.card) * (n - A₀.card) - (n - A₀.card)).symm

lemma weighted_hit_sum_le {n : ℕ} (H HitSet : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    {A₀ : Finset (Fin n)} (hA₀ : A₀ ∈ H)
    (hsub : HitSet ⊆ H.erase A₀)
    (hmeet : ∀ B ∈ HitSet, (A₀ ∩ B).Nonempty) :
    ∑ B ∈ HitSet, (B.card - 1) ≤ A₀.card * (n - A₀.card) := by
  have hloc : ∀ v ∈ A₀, ∑ B ∈ HitSet.filter (fun B => v ∈ B), (B.card - 1) ≤ n - A₀.card := by
    intro v hvA₀
    let F := HitSet.filter (fun B => v ∈ B)
    have hpw : (F : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v) := by
      intro B₁ hB₁ B₂ hB₂ hne
      change Disjoint (B₁.erase v) (B₂.erase v)
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨huv, hu1'⟩ := Finset.mem_erase.mp hu1
      obtain ⟨_, hu2'⟩ := Finset.mem_erase.mp hu2
      have hsub2 : ({v, u} : Finset (Fin n)) ⊆ B₁ ∩ B₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hB₁).2, (Finset.mem_filter.mp hB₂).2⟩
        · exact Finset.mem_inter.mpr ⟨hu1', hu2'⟩
      have h2 : 2 ≤ (B₁ ∩ B₂).card := (Finset.card_pair (Ne.symm huv)) ▸ Finset.card_le_card hsub2
      have := hlin B₁ (Finset.mem_of_mem_erase (hsub (Finset.mem_filter.mp hB₁).1))
        B₂ (Finset.mem_of_mem_erase (hsub (Finset.mem_filter.mp hB₂).1)) hne
      omega
    have hsubW : F.biUnion (fun B => B.erase v) ⊆ Finset.univ \ A₀ := by
      intro u hu
      obtain ⟨B, hBF, huB⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨huv, huB'⟩ := Finset.mem_erase.mp huB
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huA₀ => ?_⟩
      have hsub2 : ({v, u} : Finset (Fin n)) ⊆ A₀ ∩ B := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hvA₀, (Finset.mem_filter.mp hBF).2⟩
        · exact Finset.mem_inter.mpr ⟨huA₀, huB'⟩
      have h2 : 2 ≤ (A₀ ∩ B).card := (Finset.card_pair (Ne.symm huv)) ▸ Finset.card_le_card hsub2
      have hBne : B ≠ A₀ := (Finset.mem_erase.mp (hsub (Finset.mem_filter.mp hBF).1)).1
      have := hlin A₀ hA₀ B (Finset.mem_of_mem_erase (hsub (Finset.mem_filter.mp hBF).1)) hBne.symm
      omega
    calc ∑ B ∈ F, (B.card - 1)
        = ∑ B ∈ F, (B.erase v).card := Finset.sum_congr rfl fun B hB =>
            (Finset.card_erase_of_mem (Finset.mem_filter.mp hB).2).symm
      _ = (F.biUnion (fun B => B.erase v)).card := (Finset.card_biUnion hpw).symm
      _ ≤ (Finset.univ \ A₀).card := Finset.card_le_card hsubW
      _ = n - A₀.card := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ A₀), Finset.card_univ, Fintype.card_fin]
  calc ∑ B ∈ HitSet, (B.card - 1)
      ≤ ∑ B ∈ HitSet, ∑ v ∈ A₀, if v ∈ B then (B.card - 1) else 0 := by
          refine Finset.sum_le_sum fun B hB => ?_
          obtain ⟨v, hv⟩ := hmeet B hB
          have h1 := Finset.single_le_sum (f := fun w : Fin n => if w ∈ B then B.card - 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_inter.mp hv).1
          simpa [(Finset.mem_inter.mp hv).2] using h1
    _ = ∑ v ∈ A₀, ∑ B ∈ HitSet, if v ∈ B then (B.card - 1) else 0 := Finset.sum_comm
    _ = ∑ v ∈ A₀, ∑ B ∈ HitSet.filter (fun B => v ∈ B), (B.card - 1) :=
          Finset.sum_congr rfl fun v _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ _v ∈ A₀, (n - A₀.card) := Finset.sum_le_sum hloc
    _ = A₀.card * (n - A₀.card) := by simp

private lemma u_nonunif_arith_contra (n r b R : ℕ) (hr : 3 ≤ r) (hrb : r ≤ b)
    (h2bn : 2 * b ≤ n) (_hR_pos : 1 ≤ R) (hRlt : R < n)
    (hR_b2 : R ≤ b * b)
    (hR_lin : 4 * (r - 1) * R ≤ r * (2 * (n - R) + 1))
    (hhit : (2 * n - R) * (r - 1) ≤ b * (n - b))
    (hcond : (3 * r - 2) * b ≤ (5 * r - 4) * (r - 1) ∨
      (b + 3 ≤ 2 * r ∧ (r - 2) * (b * b) < (2 * r - 2 - b) * n) ∨
      (b + 3 ≤ 2 * r ∧ (5 * r - 4) * (r - 1) ≤ (3 * r - 2) * b ∧
        2 * ((3 * r - 2) * b - (5 * r - 4) * (r - 1)) * ((r - 2) * (b * b)) <
          (2 * r - 2 - b) * (2 * (3 * r - 2) * (b * b) - r * (r - 1)))) : False := by
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  have hbn : b ≤ n := by omega
  have hR2n : R ≤ 2 * n := by omega
  have h3r2 : 2 ≤ 3 * r := by omega
  have h5r4 : 4 ≤ 5 * r := by omega
  have h2r2 : 2 ≤ 2 * r := by omega
  rcases hcond with h1 | ⟨hb_hi, h2⟩ | ⟨hb_hi, hge, h3⟩
  · zify [hr1, hbn, hR2n, h3r2, h5r4, le_of_lt hRlt] at hr hrb hR_lin hhit h1
    have hmul : 2 * (3 * (r : ℤ) - 2) * ((2 * (n : ℤ) - (R : ℤ)) * ((r : ℤ) - 1)) ≤
        2 * (3 * (r : ℤ) - 2) * ((b : ℤ) * ((n : ℤ) - (b : ℤ))) := by
      nlinarith only [hr, hhit]
    have hsub : 2 * (3 * (r : ℤ) - 2) * (R : ℤ) ≤ 2 * (r : ℤ) * (n : ℤ) + (r : ℤ) := by
      nlinarith only [hr, hR_lin]
    have hpos_b2 : (r : ℤ) * ((r : ℤ) - 1) < 2 * (3 * (r : ℤ) - 2) * ((b : ℤ) * (b : ℤ)) := by
      nlinarith only [hr, hrb]
    nlinarith only [hr, hrb, h1, hmul, hsub, hpos_b2]
  · zify [hr1, hr2, hbn, hR2n, h2r2, show b ≤ 2 * r - 2 by omega] at hr hrb hR_b2 hhit h2
    nlinarith only [hr, hrb, hR_b2, hhit, h2]
  · have hpos_r2 : r * (r - 1) ≤ 2 * (3 * r - 2) * (b * b) := by
      have h1' : r * (r - 1) ≤ r * r := Nat.mul_le_mul_left r (by omega)
      have h2' : r * r ≤ b * b := Nat.mul_le_mul hrb hrb
      have h3' : 1 ≤ 2 * (3 * r - 2) := by omega
      nlinarith
    have hge_z : (5 * (r : ℤ) - 4) * ((r : ℤ) - 1) ≤ (3 * (r : ℤ) - 2) * (b : ℤ) := by
      zify [hr1, h3r2, h5r4] at hge; exact hge
    zify [hr1, hr2, hbn, hR2n, h3r2, h5r4, h2r2, le_of_lt hRlt, show b ≤ 2 * r - 2 by omega, hge, hpos_r2]
      at hr hrb hb_hi hR_b2 hR_lin hhit h3
    have hn_hi : (2 * (r : ℤ) - 2 - (b : ℤ)) * (n : ℤ) ≤ ((r : ℤ) - 2) * ((b : ℤ) * (b : ℤ)) := by
      nlinarith only [hr, hR_b2, hhit]
    have hn_lo : 2 * (3 * (r : ℤ) - 2) * ((b : ℤ) * (b : ℤ)) - (r : ℤ) * ((r : ℤ) - 1) ≤
        2 * ((3 * (r : ℤ) - 2) * (b : ℤ) - (5 * (r : ℤ) - 4) * ((r : ℤ) - 1)) * (n : ℤ) := by
      have hmul : 2 * (3 * (r : ℤ) - 2) * ((2 * (n : ℤ) - (R : ℤ)) * ((r : ℤ) - 1)) ≤
          2 * (3 * (r : ℤ) - 2) * ((b : ℤ) * ((n : ℤ) - (b : ℤ))) := by
        nlinarith only [hr, hhit]
      have hsub : 2 * (3 * (r : ℤ) - 2) * (R : ℤ) ≤ 2 * (r : ℤ) * (n : ℤ) + (r : ℤ) := by
        nlinarith only [hr, hR_lin]
      nlinarith only [hr, hmul, hsub]
    have hcoeff1 : 0 < 2 * (r : ℤ) - 2 - (b : ℤ) := by linarith only [hb_hi]
    have hcoeff2 : 0 ≤ 2 * ((3 * (r : ℤ) - 2) * (b : ℤ) - (5 * (r : ℤ) - 4) * ((r : ℤ) - 1)) := by
      linarith only [hge_z]
    have hprod1 : (2 * (r : ℤ) - 2 - (b : ℤ)) * (2 * (3 * (r : ℤ) - 2) * ((b : ℤ) * (b : ℤ)) - (r : ℤ) * ((r : ℤ) - 1)) ≤
        (2 * (r : ℤ) - 2 - (b : ℤ)) * (2 * ((3 * (r : ℤ) - 2) * (b : ℤ) - (5 * (r : ℤ) - 4) * ((r : ℤ) - 1)) * (n : ℤ)) :=
      mul_le_mul_of_nonneg_left hn_lo (le_of_lt hcoeff1)
    have hprod2 : (2 * ((3 * (r : ℤ) - 2) * (b : ℤ) - (5 * (r : ℤ) - 4) * ((r : ℤ) - 1))) *
          ((2 * (r : ℤ) - 2 - (b : ℤ)) * (n : ℤ)) ≤
        (2 * ((3 * (r : ℤ) - 2) * (b : ℤ) - (5 * (r : ℤ) - 4) * ((r : ℤ) - 1))) *
          (((r : ℤ) - 2) * ((b : ℤ) * (b : ℤ))) :=
      mul_le_mul_of_nonneg_left hn_hi hcoeff2
    nlinarith only [hprod1, hprod2, h3]

private lemma prod_sub_le_of_le_half (n a b : ℕ) (hab : a ≤ b) (h2bn : 2 * b ≤ n) :
    a * (n - a) ≤ b * (n - b) := by
  zify [show a ≤ n by omega, show b ≤ n by omega] at hab h2bn ⊢
  nlinarith

private lemma disc_forces_p_ge (r k p : ℕ) (hr : 3 ≤ r) (hp_pos : 1 ≤ p) (hk : 2 * p + 1 ≤ k)
    (hdisc : 4 * r * (r - 1) * (k - p - 1) ≤ k * p) : 2 * r * (r - 1) ≤ p := by
  by_contra hplt
  have hr1 : 1 ≤ r := by omega
  have hkp : p + 1 ≤ k := by omega
  have hksub : k - p - 1 = k - (p + 1) := by omega
  rw [hksub] at hdisc
  zify [hr1, hkp] at hr hp_pos hk hdisc hplt
  have hid : 4 * (r : ℤ) * ((r : ℤ) - 1) * ((k : ℤ) - ((p : ℤ) + 1)) - (k : ℤ) * (p : ℤ) =
      (4 * (r : ℤ) * ((r : ℤ) - 1) - (p : ℤ)) * ((k : ℤ) - 2 * (p : ℤ) - 1) +
      (p : ℤ) * (4 * (r : ℤ) * ((r : ℤ) - 1) - 2 * (p : ℤ) - 1) := by ring
  have hpos1 : 0 ≤ 4 * (r : ℤ) * ((r : ℤ) - 1) - (p : ℤ) := by nlinarith
  have hpos2 : 0 ≤ (k : ℤ) - 2 * (p : ℤ) - 1 := by linarith
  have hpos3 : 0 < 4 * (r : ℤ) * ((r : ℤ) - 1) - 2 * (p : ℤ) - 1 := by nlinarith
  have hprod1 : 0 ≤ (4 * (r : ℤ) * ((r : ℤ) - 1) - (p : ℤ)) * ((k : ℤ) - 2 * (p : ℤ) - 1) :=
    mul_nonneg hpos1 hpos2
  have hprod2 : 0 < (p : ℤ) * (4 * (r : ℤ) * ((r : ℤ) - 1) - 2 * (p : ℤ) - 1) :=
    mul_pos (by linarith) hpos3
  linarith

include disjGraph hDG in
theorem theorem_u_nonunif_pair_color_aux {n r b : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hrb : r ≤ b)
    (hsize : ∀ A ∈ K, r ≤ A.card) (hb : ∀ A ∈ K, A.card ≤ b)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : K.card ≤ 2 * n)
    (hcond : (3 * r - 2) * b ≤ (5 * r - 4) * (r - 1) ∨
      (b + 3 ≤ 2 * r ∧ (r - 2) * (b * b) < (2 * r - 2 - b) * n) ∨
      (b + 3 ≤ 2 * r ∧ (5 * r - 4) * (r - 1) ≤ (3 * r - 2) * b ∧
        2 * ((3 * r - 2) * b - (5 * r - 4) * (r - 1)) * ((r - 2) * (b * b)) <
          (2 * r - 2 - b) * (2 * (3 * r - 2) * (b * b) - r * (r - 1)))) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  by_cases hn_cut : n ≤ 2 * r * r - r - 1
  · exact pair_color_of_n_le_cutoff_aux disjGraph hDG K hr hn_cut hsize hlin
  · have hn_ge : 2 * r * r - r ≤ n := by omega
    have h2bn : 2 * b ≤ n := by
      have hb_lt2r : b ≤ 2 * r := by
        rcases hcond with h1 | ⟨h2, _⟩ | ⟨h2, _, _⟩
        · have : (5 * r - 4) * (r - 1) < (3 * r - 2) * (2 * r) := by
            zify [show 1 ≤ r by omega, show 2 ≤ 3 * r by omega, show 4 ≤ 5 * r by omega] at hr ⊢
            nlinarith
          have : (3 * r - 2) * b < (3 * r - 2) * (2 * r) := lt_of_le_of_lt h1 this
          have := Nat.lt_of_mul_lt_mul_left this; omega
        · omega
        · omega
      have : 4 * r ≤ 2 * r * r - r := by
        have h1 : 5 * r ≤ 2 * r * r := by nlinarith
        omega
      omega
    have hno_viol : ∀ H ⊆ K, H.card + (disjGraph H).oddComponents.ncard ≤ 2 * n := by
      intro H hHK
      by_contra hgt
      have hviol : 2 * n + 1 ≤ H.card + (disjGraph H).oddComponents.ncard := by omega
      have hH_size : ∀ A ∈ H, r ≤ A.card := fun A hA => hsize A (hHK hA)
      have hH_b : ∀ A ∈ H, A.card ≤ b := fun A hA => hb A (hHK hA)
      have hH_lin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1 :=
        fun A hA B hB hne => hlin A (hHK hA) B (hHK hB) hne
      obtain ⟨Cstar, hadd, hRlt, _hp_ge, hk_ge, _, _, ⟨A1, B1, hadj1⟩, hR_lin, _⟩ :=
        violator_lower_bounds disjGraph hDG H (by omega) hH_size hH_lin hviol
      let V := {A : Finset (Fin n) // A ∈ H}
      let Comp := (disjGraph H).ConnectedComponent
      let k : ℕ := Fintype.card Cstar.supp
      let R : ℕ := H.card - k
      change k + R = H.card at hadd
      change R < n at hRlt
      change 2 * (n - R) + 1 ≤ k at hk_ge
      change 4 * (r - 1) * R ≤ r * (2 * (n - R) + 1) at hR_lin
      have hR_b2 : R ≤ b * b :=
        (adj_card_mul_ge_outside disjGraph hDG H hH_lin Cstar hadj1).trans
          (Nat.mul_le_mul (hH_b A1.1.1 A1.1.2) (hH_b B1.1.1 B1.1.2))
      let oddOther : Set Comp := (disjGraph H).oddComponents \ {Cstar}
      have heven := card_add_oddComponents_even disjGraph H
      have hviol2 : 2 * n + 2 ≤ H.card + (disjGraph H).oddComponents.ncard := by
        rcases heven with ⟨t, ht⟩; omega
      have hodd_le : (disjGraph H).oddComponents.ncard ≤ 1 + oddOther.ncard := by
        have hsub : (disjGraph H).oddComponents ⊆ insert Cstar oddOther := by
          intro C hC; exact if hEq : C = Cstar then Or.inl hEq else Or.inr ⟨hC, hEq⟩
        calc (disjGraph H).oddComponents.ncard
            ≤ (insert Cstar oddOther).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ oddOther.ncard + 1 := Set.ncard_insert_le _ _
          _ = 1 + oddOther.ncard := by omega
      have hTB_odd : 2 * n + 1 ≤ k + R + oddOther.ncard := by omega
      have hH_le_2n : H.card ≤ 2 * n := (Finset.card_le_card hHK).trans hcard
      have hR_pos : 1 ≤ R := by omega
      let Cfin : Finset (Finset (Fin n)) := H.filter (fun A => ∃ hA : A ∈ H, (⟨A, hA⟩ : V) ∈ Cstar.supp)
      have hCfin_sub : Cfin ⊆ H := Finset.filter_subset _ _
      have hCfin_card : Cfin.card = k := by
        refine Finset.card_bij (fun A hA =>
          (⟨⟨A, (Finset.mem_filter.mp hA).1⟩, (Finset.mem_filter.mp hA).2.choose_spec⟩ : Cstar.supp))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg (fun e : Cstar.supp => e.1.1) h)
          (fun e _ => ⟨e.1.1, Finset.mem_filter.mpr ⟨e.1.2, ⟨e.1.2, e.2⟩⟩, Subtype.ext (Subtype.ext rfl)⟩)
      have hRset_ne : (H \ Cfin).Nonempty := by
        refine Finset.card_pos.mp ?_
        rw [Finset.card_sdiff_of_subset hCfin_sub, hCfin_card]; omega
      obtain ⟨A0, hA0_sdiff⟩ := hRset_ne
      have hA0H : A0 ∈ H := (Finset.mem_sdiff.mp hA0_sdiff).1
      have hA0_notCfin : A0 ∉ Cfin := (Finset.mem_sdiff.mp hA0_sdiff).2
      let vA0 : V := ⟨A0, hA0H⟩
      let C0 : Comp := (disjGraph H).connectedComponentMk vA0
      have hC0_ne : C0 ≠ Cstar := fun hEq =>
        hA0_notCfin (Finset.mem_filter.mpr ⟨hA0H, ⟨hA0H, (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar vA0).mpr hEq⟩⟩)
      let OtherOddFin : Finset Comp := Finset.univ.filter (fun C : Comp => C ∈ oddOther ∧ C ≠ C0)
      have hOtherOdd_card : oddOther.ncard - 1 ≤ OtherOddFin.card := by
        have hset : (OtherOddFin : Set Comp) = oddOther \ {C0} := by
          ext C; simp only [OtherOddFin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_sdiff, Set.mem_singleton_iff]
        have hsub : oddOther ⊆ insert C0 (oddOther \ {C0}) := by
          intro C hC; exact if hEq : C = C0 then Or.inl hEq else Or.inr ⟨hC, hEq⟩
        have h1 : oddOther.ncard ≤ (oddOther \ {C0}).ncard + 1 :=
          (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
        rw [← hset, Set.ncard_coe_finset] at h1; omega
      let rep : Comp → Finset (Fin n) := fun C => (C.nonempty_supp.choose : V).1
      let RepSet : Finset (Finset (Fin n)) := OtherOddFin.image rep
      have hrep_inj : Set.InjOn rep (OtherOddFin : Set Comp) := by
        intro C₁ _ C₂ _ hEq
        have hm1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ C₁.nonempty_supp.choose).mp C₁.nonempty_supp.choose_spec
        have hm2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₂ C₂.nonempty_supp.choose).mp C₂.nonempty_supp.choose_spec
        have hv : C₁.nonempty_supp.choose = C₂.nonempty_supp.choose := Subtype.ext hEq
        rw [← hm1, ← hm2, hv]
      have hRep_card : RepSet.card = OtherOddFin.card := Finset.card_image_of_injOn hrep_inj
      have hDisj_CR : Disjoint Cfin RepSet := by
        rw [Finset.disjoint_left]
        intro B hBC hBR
        obtain ⟨C, hCmem, hBeq⟩ := Finset.mem_image.mp hBR
        have hCne : C ≠ Cstar := (Finset.mem_filter.mp hCmem).2.1.2
        have hBH : B ∈ H := hCfin_sub hBC
        have hB_in_Cstar : (⟨B, hBH⟩ : V) ∈ Cstar.supp := (Finset.mem_filter.mp hBC).2.choose_spec
        have hrep_eq : C.nonempty_supp.choose = (⟨B, hBH⟩ : V) := Subtype.ext hBeq
        have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨B, hBH⟩).mp hB_in_Cstar
        have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp C.nonempty_supp.choose_spec
        rw [hrep_eq] at h2; exact hCne (h2.symm.trans h1)
      let HitSet : Finset (Finset (Fin n)) := Cfin ∪ RepSet
      have hHit_sub : HitSet ⊆ H.erase A0 := by
        intro B hB
        rcases Finset.mem_union.mp hB with hBC | hBR
        · exact Finset.mem_erase.mpr ⟨fun hEq => hA0_notCfin (hEq ▸ hBC), hCfin_sub hBC⟩
        · obtain ⟨C, hCmem, rfl⟩ := Finset.mem_image.mp hBR
          have hCne0 : C ≠ C0 := (Finset.mem_filter.mp hCmem).2.2
          have hmemH : (C.nonempty_supp.choose : V).1 ∈ H := C.nonempty_supp.choose.2
          refine Finset.mem_erase.mpr ⟨fun hEq => ?_, hmemH⟩
          have hv : C.nonempty_supp.choose = vA0 := Subtype.ext hEq
          have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp C.nonempty_supp.choose_spec
          rw [hv] at h2; exact hCne0 h2.symm
      have hHit_meet : ∀ B ∈ HitSet, (A0 ∩ B).Nonempty := by
        intro B hB
        have hBH : B ∈ H := Finset.mem_of_mem_erase (hHit_sub hB)
        have hBne : B ≠ A0 := (Finset.mem_erase.mp (hHit_sub hB)).1
        have hdiff : C0 ≠ (disjGraph H).connectedComponentMk (⟨B, hBH⟩ : V) := by
          rcases Finset.mem_union.mp hB with hBC | hBR
          · have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨B, hBH⟩).mp (Finset.mem_filter.mp hBC).2.choose_spec
            rw [h1]; exact hC0_ne
          · obtain ⟨C, hCmem, hBeq⟩ := Finset.mem_image.mp hBR
            have hCne0 : C ≠ C0 := (Finset.mem_filter.mp hCmem).2.2
            have hv : C.nonempty_supp.choose = (⟨B, hBH⟩ : V) := Subtype.ext hBeq
            have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp C.nonempty_supp.choose_spec
            rw [hv] at h2; rw [h2]; exact hCne0.symm
        have hnadj : ¬ (disjGraph H).Adj vA0 ⟨B, hBH⟩ := fun hadj =>
          hdiff (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)
        by_contra hnot
        have hdisj : Disjoint A0 B :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
        exact hnadj ((hDG H _ _).mpr ⟨fun h => hBne (congrArg Subtype.val h).symm, hdisj⟩)
      have hHit_card : 2 * n - R ≤ HitSet.card := by
        rw [Finset.card_union_of_disjoint hDisj_CR, hCfin_card, hRep_card]; omega
      have hwh := weighted_hit_sum_le H HitSet hH_lin hA0H hHit_sub hHit_meet
      have hHit_mul : HitSet.card * (r - 1) ≤ A0.card * (n - A0.card) := by
        calc HitSet.card * (r - 1) = ∑ _B ∈ HitSet, (r - 1) := by simp
          _ ≤ ∑ B ∈ HitSet, (B.card - 1) := Finset.sum_le_sum fun B hB => by
                have := hH_size B (Finset.mem_of_mem_erase (hHit_sub hB)); omega
          _ ≤ A0.card * (n - A0.card) := hwh
      have hA0_sns : A0.card * (n - A0.card) ≤ b * (n - b) :=
        prod_sub_le_of_le_half n A0.card b (hH_b A0 hA0H) h2bn
      have hhit : (2 * n - R) * (r - 1) ≤ b * (n - b) :=
        ((Nat.mul_le_mul_right _ hHit_card).trans hHit_mul).trans hA0_sns
      exact u_nonunif_arith_contra n r b R hr hrb h2bn hR_pos hRlt hR_b2 hR_lin hhit hcond
    obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ := tutte_matching_or_violator disjGraph hDG K hcard hno_viol
    exact coloring_of_disjoint_matching K hcard L R hL hR hLi hRi hLR hd

private lemma cutoff_2n_r3_contra :
    ∀ (R : Fin 4) (dk : Fin 4) (s : Fin 16),
      1 ≤ R.1 →
      let k := 31 - 2 * R.1 + dk.1
      let oddMin := 31 - k - R.1
      k + R.1 ≤ 30 →
      24 * (k - (15 - R.1) - 1) ≤ k * (15 - R.1) →
      3 ≤ s.1 →
      k * 2 + (oddMin - 1) * (s.1 - 1) ≤ s.1 * (15 - s.1) →
      k ≤ s.1 * ((15 - s.1) / 2) →
      k * 6 + R.1 * s.1 * (s.1 - 1) ≤ 210 →
      k * 2 + (R.1 - 1) * (s.1 - 1) * (s.1 - 2) ≤ (15 - s.1) * (15 - s.1 - 1) →
      False := by decide

private lemma cutoff_2n_r3_n16_unique :
    ∀ (R : Fin 5) (dk : Fin 5) (s : Fin 17),
      1 ≤ R.1 →
      let k := 33 - 2 * R.1 + dk.1
      let oddMin := 33 - k - R.1
      k + R.1 ≤ 32 →
      24 * (k - (16 - R.1) - 1) ≤ k * (16 - R.1) →
      3 ≤ s.1 →
      k * 2 + (oddMin - 1) * (s.1 - 1) ≤ s.1 * (16 - s.1) →
      k ≤ s.1 * ((16 - s.1) / 2) →
      k * 6 + R.1 * s.1 * (s.1 - 1) ≤ 240 →
      k * 2 + (R.1 - 1) * (s.1 - 1) * (s.1 - 2) ≤ (16 - s.1) * (16 - s.1 - 1) →
      R.1 = 2 ∧ k = 30 ∧ s.1 = 6 := by decide

private lemma cutoff_2n_r4_contra :
    ∀ (R : Fin 5) (dk : Fin 5) (s : Fin 29),
      1 ≤ R.1 →
      let k := 57 - 2 * R.1 + dk.1
      let oddMin := 57 - k - R.1
      k + R.1 ≤ 56 →
      48 * (k - (28 - R.1) - 1) ≤ k * (28 - R.1) →
      4 ≤ s.1 →
      k * 3 + (oddMin - 1) * (s.1 - 1) ≤ s.1 * (28 - s.1) →
      k ≤ s.1 * ((28 - s.1) / 3) →
      k * 12 + R.1 * s.1 * (s.1 - 1) ≤ 756 →
      k * 6 + (R.1 - 1) * (s.1 - 1) * (s.1 - 2) ≤ (28 - s.1) * (28 - s.1 - 1) →
      False := by decide

private lemma cutoff_2n_r5_contra :
    ∀ (R : Fin 6) (dk : Fin 6) (s : Fin 46),
      1 ≤ R.1 →
      let k := 91 - 2 * R.1 + dk.1
      let oddMin := 91 - k - R.1
      k + R.1 ≤ 90 →
      80 * (k - (45 - R.1) - 1) ≤ k * (45 - R.1) →
      5 ≤ s.1 →
      k * 4 + (oddMin - 1) * (s.1 - 1) ≤ s.1 * (45 - s.1) →
      k ≤ s.1 * ((45 - s.1) / 4) →
      k * 20 + R.1 * s.1 * (s.1 - 1) ≤ 1980 →
      k * 12 + (R.1 - 1) * (s.1 - 1) * (s.1 - 2) ≤ (45 - s.1) * (45 - s.1 - 1) →
      False := by decide

/-- Two-block intersection obstruction killing the unique `(R=2, k=30, s=6)` survivor at `r = 3, n = 16`. -/
private lemma two_six_block_cfin_lt_30 {n : ℕ} (hn16 : n = 16)
    (H Cfin : Finset (Finset (Fin n))) (A0 A1 : Finset (Fin n))
    (hH_size : ∀ A ∈ H, 3 ≤ A.card)
    (hH_lin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hCfin_sub : Cfin ⊆ H) (hCfin_card : Cfin.card = 30)
    (hA0H : A0 ∈ H) (hA1H : A1 ∈ H) (hA01 : A0 ≠ A1)
    (hA0_card : A0.card = 6) (hA1_card : A1.card = 6)
    (hA0_not : A0 ∉ Cfin) (hA1_not : A1 ∉ Cfin)
    (hmeet0 : ∀ B ∈ Cfin, (A0 ∩ B).Nonempty)
    (hmeet1 : ∀ B ∈ Cfin, (A1 ∩ B).Nonempty) : False := by
  have h01_le : (A0 ∩ A1).card ≤ 1 := hH_lin A0 hA0H A1 hA1H hA01
  let W : Finset (Fin n) := Finset.univ \ (A0 ∪ A1)
  have hBne0 : ∀ B ∈ Cfin, B ≠ A0 := fun B hB hEq => hA0_not (hEq ▸ hB)
  have hBne1 : ∀ B ∈ Cfin, B ≠ A1 := fun B hB hEq => hA1_not (hEq ▸ hB)
  by_cases h01_zero : (A0 ∩ A1).card = 0
  · have hdisj01 : Disjoint A0 A1 :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h01_zero)
    have hU_card : (A0 ∪ A1).card = 12 := by
      rw [Finset.card_union_of_disjoint hdisj01, hA0_card, hA1_card]
    have hW_card : W.card = 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hU_card, hn16]
    have hhitW : ∀ B ∈ Cfin, (W ∩ B).Nonempty := by
      intro B hB
      by_contra hnot
      have hdisjWB : Disjoint W B :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
      have hsub : B ⊆ (B ∩ A0) ∪ (B ∩ A1) := by
        intro x hxB
        by_contra hnotU
        have hxW : x ∈ W := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxU => hnotU ?_⟩
          rcases Finset.mem_union.mp hxU with hx0 | hx1
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxB, hx0⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxB, hx1⟩)
        exact Finset.disjoint_left.mp hdisjWB hxW hxB
      have h1 : B.card ≤ (B ∩ A0).card + (B ∩ A1).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := hH_lin B (hCfin_sub hB) A0 hA0H (hBne0 B hB)
      have h3 := hH_lin B (hCfin_sub hB) A1 hA1H (hBne1 B hB)
      have h4 := hH_size B (hCfin_sub hB)
      omega
    have hdegW : ∀ w ∈ W, (Cfin.filter (fun B => w ∈ B)).card ≤ 6 := by
      intro w hwW
      let Fw := Cfin.filter (fun B => w ∈ B)
      have hw_not0 : w ∉ A0 := fun hw0 => (Finset.mem_sdiff.mp hwW).2 (Finset.mem_union_left _ hw0)
      let f : Finset (Fin n) → Fin n := fun B =>
        if hB : B ∈ Fw then (hmeet0 B (Finset.mem_filter.mp hB).1).choose else w
      have hf_mem : ∀ B ∈ Fw, f B ∈ A0 := fun B hB => by
        simp only [f, dif_pos hB]
        exact (Finset.mem_inter.mp (hmeet0 B (Finset.mem_filter.mp hB).1).choose_spec).1
      have hf_inj : Set.InjOn f (Fw : Set (Finset (Fin n))) := by
        intro B₁ hB₁ B₂ hB₂ hEq
        by_contra hne
        have hB₁' : B₁ ∈ Fw := hB₁
        have hB₂' : B₂ ∈ Fw := hB₂
        have hf1 : f B₁ ∈ A0 ∩ B₁ := by
          simp only [f, dif_pos hB₁']; exact (hmeet0 B₁ (Finset.mem_filter.mp hB₁').1).choose_spec
        have hf2 : f B₂ ∈ A0 ∩ B₂ := by
          simp only [f, dif_pos hB₂']; exact (hmeet0 B₂ (Finset.mem_filter.mp hB₂').1).choose_spec
        have hv_ne : w ≠ f B₁ := fun h => hw_not0 (h ▸ (Finset.mem_inter.mp hf1).1)
        have hsub2 : ({w, f B₁} : Finset (Fin n)) ⊆ B₁ ∩ B₂ := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hB₁').2, (Finset.mem_filter.mp hB₂').2⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hf1).2, hEq ▸ (Finset.mem_inter.mp hf2).2⟩
        have h2 : 2 ≤ (B₁ ∩ B₂).card := (Finset.card_pair hv_ne) ▸ Finset.card_le_card hsub2
        have := hH_lin B₁ (hCfin_sub (Finset.mem_filter.mp hB₁').1) B₂ (hCfin_sub (Finset.mem_filter.mp hB₂').1) hne
        omega
      have hcard_le : Fw.card ≤ A0.card :=
        (Finset.card_image_of_injOn hf_inj).symm.trans_le (Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem))
      exact hcard_le.trans (le_of_eq hA0_card)
    have hsum_le : Cfin.card ≤ ∑ w ∈ W, (Cfin.filter (fun B => w ∈ B)).card := by
      calc Cfin.card = ∑ _B ∈ Cfin, 1 := by simp
        _ ≤ ∑ B ∈ Cfin, ∑ w ∈ W, if w ∈ B then 1 else 0 := by
              refine Finset.sum_le_sum fun B hB => ?_
              obtain ⟨w, hw⟩ := hhitW B hB
              have h1 := Finset.single_le_sum (f := fun z : Fin n => if z ∈ B then 1 else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_inter.mp hw).1
              simpa [(Finset.mem_inter.mp hw).2] using h1
        _ = ∑ w ∈ W, ∑ B ∈ Cfin, if w ∈ B then 1 else 0 := Finset.sum_comm
        _ = ∑ w ∈ W, (Cfin.filter (fun B => w ∈ B)).card :=
              Finset.sum_congr rfl fun w _ => by rw [Finset.sum_boole, Nat.cast_id]
    have h24 : ∑ w ∈ W, (Cfin.filter (fun B => w ∈ B)).card ≤ 24 := by
      calc ∑ w ∈ W, (Cfin.filter (fun B => w ∈ B)).card
          ≤ ∑ _w ∈ W, 6 := Finset.sum_le_sum hdegW
        _ = W.card * 6 := by simp
        _ = 24 := by rw [hW_card]
    omega
  · have h01_eq1 : (A0 ∩ A1).card = 1 := by omega
    obtain ⟨u, hu01⟩ := Finset.card_eq_one.mp h01_eq1
    have hu_in0 : u ∈ A0 := (Finset.mem_inter.mp (hu01 ▸ Finset.mem_singleton_self u)).1
    have hu_in1 : u ∈ A1 := (Finset.mem_inter.mp (hu01 ▸ Finset.mem_singleton_self u)).2
    have hU_card : (A0 ∪ A1).card = 11 := by
      have := Finset.card_union_add_card_inter A0 A1; omega
    have hW_card : W.card = 5 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hU_card, hn16]
    let Cu := Cfin.filter (fun B => u ∈ B)
    let Cno := Cfin.filter (fun B => u ∉ B)
    have hsplit : Cu.card + Cno.card = 30 := by
      rw [Finset.card_filter_add_card_filter_not, hCfin_card]
    have hCu_le : Cu.card ≤ 2 := by
      have hpw : (Cu : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase u) := by
        intro B₁ hB₁ B₂ hB₂ hne
        change Disjoint (B₁.erase u) (B₂.erase u)
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨hzu, hz1'⟩ := Finset.mem_erase.mp hz1
        obtain ⟨_, hz2'⟩ := Finset.mem_erase.mp hz2
        have hsub2 : ({u, z} : Finset (Fin n)) ⊆ B₁ ∩ B₂ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hB₁).2, (Finset.mem_filter.mp hB₂).2⟩
          · exact Finset.mem_inter.mpr ⟨hz1', hz2'⟩
        have h2 : 2 ≤ (B₁ ∩ B₂).card := (Finset.card_pair (Ne.symm hzu)) ▸ Finset.card_le_card hsub2
        have := hH_lin B₁ (hCfin_sub (Finset.mem_filter.mp hB₁).1) B₂ (hCfin_sub (Finset.mem_filter.mp hB₂).1) hne
        omega
      have hsubW : Cu.biUnion (fun B => B.erase u) ⊆ W := by
        intro z hz
        obtain ⟨B, hBCu, hzB⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨hzu, hzB'⟩ := Finset.mem_erase.mp hzB
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzU => ?_⟩
        rcases Finset.mem_union.mp hzU with hz0 | hz1
        · have hsub2 : ({u, z} : Finset (Fin n)) ⊆ A0 ∩ B := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hu_in0, (Finset.mem_filter.mp hBCu).2⟩
            · exact Finset.mem_inter.mpr ⟨hz0, hzB'⟩
          have h2 : 2 ≤ (A0 ∩ B).card := (Finset.card_pair (Ne.symm hzu)) ▸ Finset.card_le_card hsub2
          have := hH_lin A0 hA0H B (hCfin_sub (Finset.mem_filter.mp hBCu).1) (hBne0 B (Finset.mem_filter.mp hBCu).1).symm
          omega
        · have hsub2 : ({u, z} : Finset (Fin n)) ⊆ A1 ∩ B := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hu_in1, (Finset.mem_filter.mp hBCu).2⟩
            · exact Finset.mem_inter.mpr ⟨hz1, hzB'⟩
          have h2 : 2 ≤ (A1 ∩ B).card := (Finset.card_pair (Ne.symm hzu)) ▸ Finset.card_le_card hsub2
          have := hH_lin A1 hA1H B (hCfin_sub (Finset.mem_filter.mp hBCu).1) (hBne1 B (Finset.mem_filter.mp hBCu).1).symm
          omega
      have hmul : Cu.card * 2 ≤ W.card := by
        calc Cu.card * 2 = ∑ _B ∈ Cu, 2 := by simp
          _ ≤ ∑ B ∈ Cu, (B.erase u).card := Finset.sum_le_sum fun B hB => by
                rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hB).2]
                have := hH_size B (hCfin_sub (Finset.mem_filter.mp hB).1); omega
          _ = (Cu.biUnion (fun B => B.erase u)).card := (Finset.card_biUnion hpw).symm
          _ ≤ W.card := Finset.card_le_card hsubW
      omega
    have hCno_le : Cno.card ≤ 25 := by
      let g : Finset (Fin n) → Fin n × Fin n := fun B =>
        if hB : B ∈ Cno then
          ((hmeet0 B (Finset.mem_filter.mp hB).1).choose,
           (hmeet1 B (Finset.mem_filter.mp hB).1).choose)
        else (u, u)
      have hg_mem : ∀ B ∈ Cno, g B ∈ (A0.erase u) ×ˢ (A1.erase u) := by
        intro B hB
        simp only [g, dif_pos hB, Finset.mem_product, Finset.mem_erase]
        have h0 := (hmeet0 B (Finset.mem_filter.mp hB).1).choose_spec
        have h1 := (hmeet1 B (Finset.mem_filter.mp hB).1).choose_spec
        have hnu : u ∉ B := (Finset.mem_filter.mp hB).2
        refine ⟨⟨fun hEq => hnu (hEq ▸ (Finset.mem_inter.mp h0).2), (Finset.mem_inter.mp h0).1⟩,
                ⟨fun hEq => hnu (hEq ▸ (Finset.mem_inter.mp h1).2), (Finset.mem_inter.mp h1).1⟩⟩
      have hg_inj : Set.InjOn g (Cno : Set (Finset (Fin n))) := by
        intro B₁ hB₁ B₂ hB₂ hEq
        by_contra hne
        have hB₁' : B₁ ∈ Cno := hB₁
        have hB₂' : B₂ ∈ Cno := hB₂
        have h01 := (hmeet0 B₁ (Finset.mem_filter.mp hB₁').1).choose_spec
        have h11 := (hmeet1 B₁ (Finset.mem_filter.mp hB₁').1).choose_spec
        have h02 := (hmeet0 B₂ (Finset.mem_filter.mp hB₂').1).choose_spec
        have h12 := (hmeet1 B₂ (Finset.mem_filter.mp hB₂').1).choose_spec
        simp only [g, dif_pos hB₁', dif_pos hB₂', Prod.mk.injEq] at hEq
        rw [← hEq.1] at h02
        rw [← hEq.2] at h12
        let a := (hmeet0 B₁ (Finset.mem_filter.mp hB₁').1).choose
        let b := (hmeet1 B₁ (Finset.mem_filter.mp hB₁').1).choose
        have hab : a ≠ b := by
          intro hEqab
          have ha_in01 : a ∈ A0 ∩ A1 :=
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h01).1, hEqab ▸ (Finset.mem_inter.mp h11).1⟩
          rw [hu01, Finset.mem_singleton] at ha_in01
          exact (Finset.mem_filter.mp hB₁').2 (ha_in01 ▸ (Finset.mem_inter.mp h01).2)
        have hsub2 : ({a, b} : Finset (Fin n)) ⊆ B₁ ∩ B₂ := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h01).2, (Finset.mem_inter.mp h02).2⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h11).2, (Finset.mem_inter.mp h12).2⟩
        have h2 : 2 ≤ (B₁ ∩ B₂).card := (Finset.card_pair hab) ▸ Finset.card_le_card hsub2
        have := hH_lin B₁ (hCfin_sub (Finset.mem_filter.mp hB₁').1) B₂ (hCfin_sub (Finset.mem_filter.mp hB₂').1) hne
        omega
      have hcard_le : Cno.card ≤ ((A0.erase u) ×ˢ (A1.erase u)).card :=
        (Finset.card_image_of_injOn hg_inj).symm.trans_le
          (Finset.card_le_card (Finset.image_subset_iff.mpr hg_mem))
      rw [Finset.card_product, Finset.card_erase_of_mem hu_in0, Finset.card_erase_of_mem hu_in1, hA0_card, hA1_card] at hcard_le
      omega
    omega

include disjGraph hDG in
/-- Complete ZERO-`b_max`-Cap Non-Uniform `|K| ≤ 2n` Cutoff Closure for
`(r=3, n=15)`, `(r=3, n=16)`, `(r=4, n=28)`, and `(r=5, n=45)`! -/
theorem theorem_w7_nonunif_cutoff_2n_sharp_aux {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hcase : (r = 3 ∧ n = 15) ∨ (r = 3 ∧ n = 16) ∨ (r = 4 ∧ n = 28) ∨ (r = 5 ∧ n = 45))
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : K.card ≤ 2 * n) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have hr : 3 ≤ r := by rcases hcase with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hno_viol : ∀ H ⊆ K, H.card + (disjGraph H).oddComponents.ncard ≤ 2 * n := by
    intro H hHK
    by_contra hgt
    have hviol : 2 * n + 1 ≤ H.card + (disjGraph H).oddComponents.ncard := by omega
    have hH_size : ∀ A ∈ H, r ≤ A.card := fun A hA => hsize A (hHK hA)
    have hH_lin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1 :=
      fun A hA B hB hne => hlin A (hHK hA) B (hHK hB) hne
    have hneg_ex : ∃ C : (disjGraph H).ConnectedComponent,
        ∃ v : C.supp → ℝ, dotProduct v ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) < 0 := by
      by_contra hall; push Not at hall
      have hle := caseB_bound disjGraph hDG H (by omega) hH_size hH_lin hall
      omega
    obtain ⟨Cstar, hneg⟩ := hneg_ex
    let V := {A : Finset (Fin n) // A ∈ H}
    let Comp := (disjGraph H).ConnectedComponent
    let k : ℕ := Fintype.card Cstar.supp
    let R : ℕ := H.card - k
    have hk_le_H : k ≤ H.card := by
      have h1 : k = (Finset.univ.filter (fun A : V => A ∈ Cstar.supp)).card := by
        refine Finset.card_bij (fun (e : Cstar.supp) _ => e.1)
          (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
      rw [h1]
      calc (Finset.univ.filter (fun A : V => A ∈ Cstar.supp)).card
          ≤ (Finset.univ : Finset V).card := Finset.card_filter_le _ _
        _ = H.card := by simp [V]
    have hadd : k + R = H.card := by omega
    have hH_le_2n : H.card ≤ 2 * n := (Finset.card_le_card hHK).trans hcard
    have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hedge : ∀ A B : Cstar.supp, (disjGraph H).Adj A.1 B.1 →
        ((r : ℝ) - 1) ^ 2 ≤ ((A.1.1.card : ℝ) - 1) * ((B.1.1.card : ℝ) - 1) := by
      intro A B _
      have ha : (r : ℝ) ≤ (A.1.1.card : ℝ) := by exact_mod_cast hH_size A.1.1 A.1.2
      have hb : (r : ℝ) ≤ (B.1.1.card : ℝ) := by exact_mod_cast hH_size B.1.1 B.1.2
      nlinarith
    obtain ⟨hRlt, hdisc, _⟩ := caseA_spectral_ineq_rho disjGraph hDG H (by omega) hH_size hH_lin Cstar hneg
      ((r : ℝ) - 1) hrm1_pos hedge
    change R < n at hRlt
    let p : ℕ := n - R
    have hdisc_nat : 4 * r * (r - 1) * (k - p - 1) ≤ k * p := by
      change 4 * ((r : ℝ) - 1) * (((r : ℝ) - 1) + 1) * ((k : ℝ) - ((n : ℝ) - (R : ℝ)) - 1) ≤
        (k : ℝ) * ((n : ℝ) - (R : ℝ)) at hdisc
      have hp_cast : (p : ℝ) = (n : ℝ) - (R : ℝ) := by dsimp only [p]; rw [Nat.cast_sub (le_of_lt hRlt)]
      rw [← hp_cast] at hdisc
      by_cases hkp : k ≤ p + 1
      · have : k - p - 1 = 0 := by omega
        rw [this, mul_zero]; exact Nat.zero_le _
      · have hkp1 : p + 1 ≤ k := by omega
        have hreal : ((4 * r * (r - 1) * (k - p - 1) : ℕ) : ℝ) ≤ ((k * p : ℕ) : ℝ) := by
          have hsub : ((k - p - 1 : ℕ) : ℝ) = (k : ℝ) - (p : ℝ) - 1 := by
            rw [show k - p - 1 = k - (p + 1) by omega, Nat.cast_sub hkp1, Nat.cast_add, Nat.cast_one]; ring
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ r by omega),
            Nat.cast_one, hsub, Nat.cast_mul]
          have heq : ((4 : ℕ) : ℝ) * (r : ℝ) * ((r : ℝ) - 1) * ((k : ℝ) - (p : ℝ) - 1) =
              4 * ((r : ℝ) - 1) * (((r : ℝ) - 1) + 1) * ((k : ℝ) - (p : ℝ) - 1) := by
            push_cast; ring
          linarith
        exact_mod_cast hreal
    let oddOther : Set Comp := (disjGraph H).oddComponents \ {Cstar}
    have heven := card_add_oddComponents_even disjGraph H
    have hviol2 : 2 * n + 2 ≤ H.card + (disjGraph H).oddComponents.ncard := by
      rcases heven with ⟨t, ht⟩; omega
    have hodd_le : (disjGraph H).oddComponents.ncard ≤ 1 + oddOther.ncard := by
      have hsub : (disjGraph H).oddComponents ⊆ insert Cstar oddOther := by
        intro C hC; exact if hEq : C = Cstar then Or.inl hEq else Or.inr ⟨hC, hEq⟩
      calc (disjGraph H).oddComponents.ncard
          ≤ (insert Cstar oddOther).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ oddOther.ncard + 1 := Set.ncard_insert_le _ _
        _ = 1 + oddOther.ncard := by omega
    have hTB_odd : 2 * n + 1 ≤ k + R + oddOther.ncard := by omega
    have hodd_le_R : oddOther.ncard ≤ R := by
      let Rfin : Finset V := Finset.univ.filter (fun A : V => A ∉ Cstar.supp)
      have hRfin_card : Rfin.card = R := by
        have hCfin : (Finset.univ.filter (fun A : V => A ∈ Cstar.supp)).card = k := by
          refine Finset.card_bij (fun A hA => (⟨A, (Finset.mem_filter.mp hA).2⟩ : Cstar.supp))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩, rfl⟩)
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
          (p := fun A : V => A ∈ Cstar.supp)
        have hV : (Finset.univ : Finset V).card = H.card := by simp [V]
        rw [hCfin, hV] at hpart
        have hReq : (Finset.univ.filter (fun A : V => ¬ A ∈ Cstar.supp)).card = Rfin.card := rfl
        rw [hReq] at hpart; omega
      let pick : Comp → V := fun C => C.nonempty_supp.choose
      have hpick_inj : Function.Injective pick := by
        intro D₁ D₂ hEq
        have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff D₁ (pick D₁)).mp D₁.nonempty_supp.choose_spec
        have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff D₂ (pick D₂)).mp D₂.nonempty_supp.choose_spec
        rw [← h1, ← h2, hEq]
      have himg : pick '' oddOther ⊆ (Rfin : Set V) := by
        rintro _ ⟨C, hC, rfl⟩
        rw [Finset.mem_coe]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
        have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C (pick C)).mp C.nonempty_supp.choose_spec
        have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar (pick C)).mp hmem
        exact hC.2 (h1.symm.trans h2)
      calc oddOther.ncard = (pick '' oddOther).ncard := (Set.ncard_image_of_injective _ hpick_inj).symm
        _ ≤ (Rfin : Set V).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
        _ = Rfin.card := Set.ncard_coe_finset Rfin
        _ = R := hRfin_card
    have hk_ge_2p1 : 2 * p + 1 ≤ k := by omega
    have hR_pos : 1 ≤ R := by omega
    have hp_ge : 2 * r * (r - 1) ≤ p := disc_forces_p_ge r k p hr (by omega) hk_ge_2p1 hdisc_nat
    let Cfin : Finset (Finset (Fin n)) := H.filter (fun A => ∃ hA : A ∈ H, (⟨A, hA⟩ : V) ∈ Cstar.supp)
    have hCfin_sub : Cfin ⊆ H := Finset.filter_subset _ _
    have hCfin_card : Cfin.card = k := by
      refine Finset.card_bij (fun A hA =>
        (⟨⟨A, (Finset.mem_filter.mp hA).1⟩, (Finset.mem_filter.mp hA).2.choose_spec⟩ : Cstar.supp))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg (fun e : Cstar.supp => e.1.1) h)
        (fun e _ => ⟨e.1.1, Finset.mem_filter.mpr ⟨e.1.2, ⟨e.1.2, e.2⟩⟩, Subtype.ext (Subtype.ext rfl)⟩)
    have hRset_card : (H \ Cfin).card = R := by
      rw [Finset.card_sdiff_of_subset hCfin_sub, hCfin_card]
    have hRset_ne : (H \ Cfin).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨A0, hA0_sdiff, hA0_min⟩ := Finset.exists_min_image (H \ Cfin) Finset.card hRset_ne
    let s : ℕ := A0.card
    have hA0H : A0 ∈ H := (Finset.mem_sdiff.mp hA0_sdiff).1
    have hA0_notCfin : A0 ∉ Cfin := (Finset.mem_sdiff.mp hA0_sdiff).2
    have hs_ge_r : r ≤ s := hH_size A0 hA0H
    have hs_le_n : s ≤ n := by simpa [s] using Finset.card_le_univ A0
    let vA0 : V := ⟨A0, hA0H⟩
    let C0 : Comp := (disjGraph H).connectedComponentMk vA0
    have hC0_ne : C0 ≠ Cstar := fun hEq =>
      hA0_notCfin (Finset.mem_filter.mpr ⟨hA0H, ⟨hA0H, (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar vA0).mpr hEq⟩⟩)
    let OtherOddFin : Finset Comp := Finset.univ.filter (fun C : Comp => C ∈ oddOther ∧ C ≠ C0)
    have hOtherOdd_card : oddOther.ncard - 1 ≤ OtherOddFin.card := by
      have hset : (OtherOddFin : Set Comp) = oddOther \ {C0} := by
        ext C; simp only [OtherOddFin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_sdiff, Set.mem_singleton_iff]
      have hsub : oddOther ⊆ insert C0 (oddOther \ {C0}) := by
        intro C hC; exact if hEq : C = C0 then Or.inl hEq else Or.inr ⟨hC, hEq⟩
      have h1 : oddOther.ncard ≤ (oddOther \ {C0}).ncard + 1 :=
        (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
      rw [← hset, Set.ncard_coe_finset] at h1; omega
    let rep : Comp → Finset (Fin n) := fun C => (C.nonempty_supp.choose : V).1
    let RepSet : Finset (Finset (Fin n)) := OtherOddFin.image rep
    have hrep_inj : Set.InjOn rep (OtherOddFin : Set Comp) := by
      intro C₁ _ C₂ _ hEq
      have hm1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ C₁.nonempty_supp.choose).mp C₁.nonempty_supp.choose_spec
      have hm2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₂ C₂.nonempty_supp.choose).mp C₂.nonempty_supp.choose_spec
      have hv : C₁.nonempty_supp.choose = C₂.nonempty_supp.choose := Subtype.ext hEq
      rw [← hm1, ← hm2, hv]
    have hRep_card : RepSet.card = OtherOddFin.card := Finset.card_image_of_injOn hrep_inj
    have hRep_sub_Rset : RepSet ⊆ H \ Cfin := by
      intro B hBR
      obtain ⟨C, hCmem, rfl⟩ := Finset.mem_image.mp hBR
      have hCne : C ≠ Cstar := (Finset.mem_filter.mp hCmem).2.1.2
      refine Finset.mem_sdiff.mpr ⟨C.nonempty_supp.choose.2, fun hBC => ?_⟩
      have hB_in_Cstar := (Finset.mem_filter.mp hBC).2.choose_spec
      have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar C.nonempty_supp.choose).mp hB_in_Cstar
      have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp C.nonempty_supp.choose_spec
      exact hCne (h2.symm.trans h1)
    have hDisj_CR : Disjoint Cfin RepSet :=
      Finset.disjoint_of_subset_right hRep_sub_Rset disjoint_sdiff_self_right
    let HitSet : Finset (Finset (Fin n)) := Cfin ∪ RepSet
    have hHit_sub : HitSet ⊆ H.erase A0 := by
      intro B hB
      rcases Finset.mem_union.mp hB with hBC | hBR
      · exact Finset.mem_erase.mpr ⟨fun hEq => hA0_notCfin (hEq ▸ hBC), hCfin_sub hBC⟩
      · obtain ⟨C, hCmem, rfl⟩ := Finset.mem_image.mp hBR
        have hCne0 : C ≠ C0 := (Finset.mem_filter.mp hCmem).2.2
        refine Finset.mem_erase.mpr ⟨fun hEq => ?_, C.nonempty_supp.choose.2⟩
        have hv : C.nonempty_supp.choose = vA0 := Subtype.ext hEq
        have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp C.nonempty_supp.choose_spec
        rw [hv] at h2; exact hCne0 h2.symm
    have hHit_meet : ∀ B ∈ HitSet, (A0 ∩ B).Nonempty := by
      intro B hB
      have hBH : B ∈ H := Finset.mem_of_mem_erase (hHit_sub hB)
      have hBne : B ≠ A0 := (Finset.mem_erase.mp (hHit_sub hB)).1
      have hdiff : C0 ≠ (disjGraph H).connectedComponentMk (⟨B, hBH⟩ : V) := by
        rcases Finset.mem_union.mp hB with hBC | hBR
        · have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨B, hBH⟩).mp (Finset.mem_filter.mp hBC).2.choose_spec
          rw [h1]; exact hC0_ne
        · obtain ⟨C, hCmem, hBeq⟩ := Finset.mem_image.mp hBR
          have hCne0 : C ≠ C0 := (Finset.mem_filter.mp hCmem).2.2
          have hv : C.nonempty_supp.choose = (⟨B, hBH⟩ : V) := Subtype.ext hBeq
          have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp C.nonempty_supp.choose_spec
          rw [hv] at h2; rw [h2]; exact hCne0.symm
      have hnadj : ¬ (disjGraph H).Adj vA0 ⟨B, hBH⟩ := fun hadj =>
        hdiff (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)
      by_contra hnot
      have hdisj : Disjoint A0 B :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
      exact hnadj ((hDG H _ _).mpr ⟨fun h => hBne (congrArg Subtype.val h).symm, hdisj⟩)
    have hIneq1 : k * (r - 1) + (2 * n + 1 - k - R - 1) * (s - 1) ≤ s * (n - s) := by
      have hwh := weighted_hit_sum_le H HitSet hH_lin hA0H hHit_sub hHit_meet
      rw [Finset.sum_union hDisj_CR] at hwh
      change ∑ B ∈ Cfin, (B.card - 1) + ∑ B ∈ RepSet, (B.card - 1) ≤ s * (n - s) at hwh
      have h1 : k * (r - 1) ≤ ∑ B ∈ Cfin, (B.card - 1) := by
        calc k * (r - 1) = ∑ _B ∈ Cfin, (r - 1) := by simp [hCfin_card]
          _ ≤ ∑ B ∈ Cfin, (B.card - 1) := Finset.sum_le_sum fun B hB => by
                have := hH_size B (hCfin_sub hB); omega
      have h2 : (2 * n + 1 - k - R - 1) * (s - 1) ≤ ∑ B ∈ RepSet, (B.card - 1) := by
        calc (2 * n + 1 - k - R - 1) * (s - 1)
            ≤ RepSet.card * (s - 1) := Nat.mul_le_mul_right _ (by omega)
          _ = ∑ _B ∈ RepSet, (s - 1) := by simp
          _ ≤ ∑ B ∈ RepSet, (B.card - 1) := Finset.sum_le_sum fun B hB => by
                have := hA0_min B (hRep_sub_Rset hB); omega
      omega
    have hIneq2 : k ≤ s * ((n - s) / (r - 1)) := by
      have hCsub : Cfin ⊆ H.erase A0 := Finset.subset_union_left.trans hHit_sub
      have hhit := hit_card_le_sum_deg_outside H Cfin A0 hCsub (fun B hB => hHit_meet B (Finset.mem_union_left _ hB))
      have hdeg_each : ∀ v ∈ A0, ((H.erase A0).filter (fun B => v ∈ B)).card ≤ (n - s) / (r - 1) := by
        intro v hv
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (vertex_deg_outside_block_le H hH_size hH_lin hA0H hv)
      calc k = Cfin.card := hCfin_card.symm
        _ ≤ ∑ v ∈ A0, ((H.erase A0).filter (fun B => v ∈ B)).card := hhit
        _ ≤ ∑ _v ∈ A0, ((n - s) / (r - 1)) := Finset.sum_le_sum hdeg_each
        _ = s * ((n - s) / (r - 1)) := by simp [s]
    have hIneq3 : k * (r * (r - 1)) + R * s * (s - 1) ≤ n * (n - 1) := by
      have hpc := pair_count_le H hH_lin
      have hsplit : ∑ B ∈ H, B.card * (B.card - 1) =
          (∑ B ∈ H \ Cfin, B.card * (B.card - 1)) + ∑ B ∈ Cfin, B.card * (B.card - 1) :=
        (Finset.sum_sdiff hCfin_sub).symm
      rw [hsplit] at hpc
      have h1 : k * (r * (r - 1)) ≤ ∑ B ∈ Cfin, B.card * (B.card - 1) := by
        calc k * (r * (r - 1)) = ∑ _B ∈ Cfin, (r * (r - 1)) := by simp [hCfin_card]
          _ ≤ ∑ B ∈ Cfin, B.card * (B.card - 1) := Finset.sum_le_sum fun B hB => by
                have := hH_size B (hCfin_sub hB); exact Nat.mul_le_mul this (by omega)
      have h2 : R * s * (s - 1) ≤ ∑ B ∈ H \ Cfin, B.card * (B.card - 1) := by
        calc R * s * (s - 1) = ∑ _B ∈ H \ Cfin, (s * (s - 1)) := by simp [hRset_card, mul_assoc]
          _ ≤ ∑ B ∈ H \ Cfin, B.card * (B.card - 1) := Finset.sum_le_sum fun B hB => by
                have := hA0_min B hB; exact Nat.mul_le_mul this (by omega)
      omega
    have hIneq4 : k * ((r - 1) * (r - 2)) + (R - 1) * (s - 1) * (s - 2) ≤ (n - s) * (n - s - 1) := by
      have hcp := complement_pair_count_le H hH_lin hA0H
      have hdisj_er : Disjoint Cfin ((H \ Cfin).erase A0) :=
        Finset.disjoint_of_subset_right (Finset.erase_subset _ _) disjoint_sdiff_self_right
      have hsub_er : Cfin ∪ (H \ Cfin).erase A0 ⊆ H.erase A0 := by
        intro B hB
        rcases Finset.mem_union.mp hB with hBC | hBR
        · exact Finset.mem_erase.mpr ⟨fun hEq => hA0_notCfin (hEq ▸ hBC), hCfin_sub hBC⟩
        · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hBR).1, (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hBR)).1⟩
      have hsum_le : ∑ B ∈ Cfin ∪ (H \ Cfin).erase A0, (B.card - 1) * (B.card - 2) ≤ (n - s) * (n - s - 1) :=
        (Finset.sum_le_sum_of_subset hsub_er).trans hcp
      rw [Finset.sum_union hdisj_er] at hsum_le
      have h1 : k * ((r - 1) * (r - 2)) ≤ ∑ B ∈ Cfin, (B.card - 1) * (B.card - 2) := by
        calc k * ((r - 1) * (r - 2)) = ∑ _B ∈ Cfin, ((r - 1) * (r - 2)) := by simp [hCfin_card]
          _ ≤ ∑ B ∈ Cfin, (B.card - 1) * (B.card - 2) := Finset.sum_le_sum fun B hB => by
                have := hH_size B (hCfin_sub hB); exact Nat.mul_le_mul (by omega) (by omega)
      have h2 : (R - 1) * (s - 1) * (s - 2) ≤ ∑ B ∈ (H \ Cfin).erase A0, (B.card - 1) * (B.card - 2) := by
        have hcard_er : ((H \ Cfin).erase A0).card = R - 1 := by
          rw [Finset.card_erase_of_mem hA0_sdiff, hRset_card]
        calc (R - 1) * (s - 1) * (s - 2) = ∑ _B ∈ (H \ Cfin).erase A0, ((s - 1) * (s - 2)) := by
              simp [hcard_er, mul_assoc]
          _ ≤ ∑ B ∈ (H \ Cfin).erase A0, (B.card - 1) * (B.card - 2) := Finset.sum_le_sum fun B hB => by
                have := hA0_min B (Finset.mem_of_mem_erase hB); exact Nat.mul_le_mul (by omega) (by omega)
      omega
    rcases hcase with ⟨hr3, hn15⟩ | ⟨hr3, hn16⟩ | ⟨hr4, hn28⟩ | ⟨hr5, hn45⟩
    · simp only [hr3, hn15, p] at hp_ge hH_le_2n hTB_odd hk_ge_2p1 hs_ge_r hs_le_n hdisc_nat hIneq1 hIneq2 hIneq3 hIneq4
      have hR_lt4 : R < 4 := by omega
      have hdk_lt4 : k - (31 - 2 * R) < 4 := by omega
      have hs_lt16 : s < 16 := by omega
      have hk_eq : 31 - 2 * R + (k - (31 - 2 * R)) = k := by omega
      exact cutoff_2n_r3_contra ⟨R, hR_lt4⟩ ⟨k - (31 - 2 * R), hdk_lt4⟩ ⟨s, hs_lt16⟩
        hR_pos (by dsimp only; omega) (by dsimp only; rw [hk_eq]; exact hdisc_nat)
        hs_ge_r (by dsimp only; rw [hk_eq]; exact hIneq1) (by dsimp only; rw [hk_eq]; exact hIneq2)
        (by dsimp only; rw [hk_eq]; exact hIneq3) (by dsimp only; rw [hk_eq]; exact hIneq4)
    · simp only [hr3, hn16, p] at hp_ge hH_le_2n hTB_odd hk_ge_2p1 hs_ge_r hs_le_n hdisc_nat hIneq1 hIneq2 hIneq3 hIneq4
      have hR_lt5 : R < 5 := by omega
      have hdk_lt5 : k - (33 - 2 * R) < 5 := by omega
      have hs_lt17 : s < 17 := by omega
      have hk_eq : 33 - 2 * R + (k - (33 - 2 * R)) = k := by omega
      obtain ⟨hR2, hk30, hs6⟩ := cutoff_2n_r3_n16_unique ⟨R, hR_lt5⟩ ⟨k - (33 - 2 * R), hdk_lt5⟩ ⟨s, hs_lt17⟩
        hR_pos (by dsimp only; omega) (by dsimp only; rw [hk_eq]; exact hdisc_nat)
        hs_ge_r (by dsimp only; rw [hk_eq]; exact hIneq1) (by dsimp only; rw [hk_eq]; exact hIneq2)
        (by dsimp only; rw [hk_eq]; exact hIneq3) (by dsimp only; rw [hk_eq]; exact hIneq4)
      dsimp only at hR2 hk30 hs6
      rw [hk_eq] at hk30
      have her_card : ((H \ Cfin).erase A0).card = 1 := by
        rw [Finset.card_erase_of_mem hA0_sdiff, hRset_card, hR2]
      obtain ⟨A1, hA1_eq⟩ := Finset.card_eq_one.mp her_card
      have hA1_mem : A1 ∈ (H \ Cfin).erase A0 := hA1_eq ▸ Finset.mem_singleton_self A1
      have hA1_ne0 : A1 ≠ A0 := (Finset.mem_erase.mp hA1_mem).1
      have hA1_sdiff : A1 ∈ H \ Cfin := Finset.mem_of_mem_erase hA1_mem
      have hA1H : A1 ∈ H := (Finset.mem_sdiff.mp hA1_sdiff).1
      have hA1_notCfin : A1 ∉ Cfin := (Finset.mem_sdiff.mp hA1_sdiff).2
      have hA1_ge6 : 6 ≤ A1.card := by have := hA0_min A1 hA1_sdiff; omega
      have hA1_card : A1.card = 6 := by
        have hpc := pair_count_le H hH_lin
        have hsplit : ∑ B ∈ H, B.card * (B.card - 1) =
            (∑ B ∈ H \ Cfin, B.card * (B.card - 1)) + ∑ B ∈ Cfin, B.card * (B.card - 1) :=
          (Finset.sum_sdiff hCfin_sub).symm
        rw [hsplit] at hpc
        have hC_sum : 30 * 6 ≤ ∑ B ∈ Cfin, B.card * (B.card - 1) := by
          calc 30 * 6 = ∑ _B ∈ Cfin, 6 := by simp [hCfin_card, hk30]
            _ ≤ ∑ B ∈ Cfin, B.card * (B.card - 1) := Finset.sum_le_sum fun B hB => by
                  have := hH_size B (hCfin_sub hB); rw [hr3] at this
                  have h1 : 3 * 2 ≤ B.card * (B.card - 1) := Nat.mul_le_mul this (by omega)
                  exact h1
        have hR_sum : ∑ B ∈ H \ Cfin, B.card * (B.card - 1) =
            A0.card * (A0.card - 1) + A1.card * (A1.card - 1) := by
          rw [← Finset.add_sum_erase _ _ hA0_sdiff, hA1_eq, Finset.sum_singleton]
        have hn_prod : n * (n - 1) = 240 := by rw [hn16]
        rw [hR_sum, hn_prod] at hpc
        have hA0_eq6 : A0.card = 6 := hs6
        rw [hA0_eq6] at hpc
        have hle30 : A1.card * (A1.card - 1) ≤ 30 := by omega
        by_contra hne6
        have hge7 : 7 ≤ A1.card := by omega
        have : 7 * 6 ≤ A1.card * (A1.card - 1) := Nat.mul_le_mul hge7 (by omega)
        omega
      have hmeet1 : ∀ B ∈ Cfin, (A1 ∩ B).Nonempty := by
        intro B hB
        have hBH : B ∈ H := hCfin_sub hB
        have hBne1 : B ≠ A1 := fun hEq => hA1_notCfin (hEq ▸ hB)
        have hC1_ne : (disjGraph H).connectedComponentMk (⟨A1, hA1H⟩ : V) ≠ Cstar := fun hEq =>
          hA1_notCfin (Finset.mem_filter.mpr ⟨hA1H, ⟨hA1H, (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨A1, hA1H⟩).mpr hEq⟩⟩)
        have hB_in := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨B, hBH⟩).mp (Finset.mem_filter.mp hB).2.choose_spec
        have hnadj : ¬ (disjGraph H).Adj ⟨A1, hA1H⟩ ⟨B, hBH⟩ := fun hadj =>
          hC1_ne ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hB_in)
        by_contra hnot
        exact hnadj ((hDG H _ _).mpr ⟨fun h => hBne1 (congrArg Subtype.val h).symm,
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)⟩)
      exact two_six_block_cfin_lt_30 hn16 H Cfin A0 A1
        (fun A hA => by have := hH_size A hA; omega) hH_lin hCfin_sub (by omega)
        hA0H hA1H hA1_ne0.symm hs6 hA1_card hA0_notCfin hA1_notCfin
        (fun B hB => hHit_meet B (Finset.mem_union_left _ hB)) hmeet1
    · simp only [hr4, hn28, p] at hp_ge hH_le_2n hTB_odd hk_ge_2p1 hs_ge_r hs_le_n hdisc_nat hIneq1 hIneq2 hIneq3 hIneq4
      have hR_lt5 : R < 5 := by omega
      have hdk_lt5 : k - (57 - 2 * R) < 5 := by omega
      have hs_lt29 : s < 29 := by omega
      have hk_eq : 57 - 2 * R + (k - (57 - 2 * R)) = k := by omega
      exact cutoff_2n_r4_contra ⟨R, hR_lt5⟩ ⟨k - (57 - 2 * R), hdk_lt5⟩ ⟨s, hs_lt29⟩
        hR_pos (by dsimp only; omega) (by dsimp only; rw [hk_eq]; exact hdisc_nat)
        hs_ge_r (by dsimp only; rw [hk_eq]; exact hIneq1) (by dsimp only; rw [hk_eq]; exact hIneq2)
        (by dsimp only; rw [hk_eq]; exact hIneq3) (by dsimp only; rw [hk_eq]; exact hIneq4)
    · simp only [hr5, hn45, p] at hp_ge hH_le_2n hTB_odd hk_ge_2p1 hs_ge_r hs_le_n hdisc_nat hIneq1 hIneq2 hIneq3 hIneq4
      have hR_lt6 : R < 6 := by omega
      have hdk_lt6 : k - (91 - 2 * R) < 6 := by omega
      have hs_lt46 : s < 46 := by omega
      have hk_eq : 91 - 2 * R + (k - (91 - 2 * R)) = k := by omega
      exact cutoff_2n_r5_contra ⟨R, hR_lt6⟩ ⟨k - (91 - 2 * R), hdk_lt6⟩ ⟨s, hs_lt46⟩
        hR_pos (by dsimp only; omega) (by dsimp only; rw [hk_eq]; exact hdisc_nat)
        hs_ge_r (by dsimp only; rw [hk_eq]; exact hIneq1) (by dsimp only; rw [hk_eq]; exact hIneq2)
        (by dsimp only; rw [hk_eq]; exact hIneq3) (by dsimp only; rw [hk_eq]; exact hIneq4)
  obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ := tutte_matching_or_violator disjGraph hDG K hcard hno_viol
  exact coloring_of_disjoint_matching K hcard L R hL hR hLi hRi hLR hd

end SpectralCore

theorem stopA_unif_of_C3 {n r T t : ℕ} (K' : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hunif : ∀ A ∈ K', A.card = r)
    (hlin : ∀ A ∈ K', ∀ B ∈ K', A ≠ B → (A ∩ B).card ≤ 1)
    (hC3 : 2 * (r - 1) * T + (r - 1) * (2 * r * r - 1) < (r - 2) * n)
    (htT : t ≤ T)
    (hK'_le : K'.card ≤ 2 * (n - t)) :
    ∃ c : K' → Fin (n - t), ∀ A B : K', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  stopA_unif_of_C3_aux
    (fun _H => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) K' hr hunif hlin hC3 htT hK'_le

theorem theorem_u_nonunif_pair_color {n r b : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hrb : r ≤ b)
    (hsize : ∀ A ∈ K, r ≤ A.card) (hb : ∀ A ∈ K, A.card ≤ b)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : K.card ≤ 2 * n)
    (hcond : (3 * r - 2) * b ≤ (5 * r - 4) * (r - 1) ∨
      (b + 3 ≤ 2 * r ∧ (r - 2) * (b * b) < (2 * r - 2 - b) * n) ∨
      (b + 3 ≤ 2 * r ∧ (5 * r - 4) * (r - 1) ≤ (3 * r - 2) * b ∧
        2 * ((3 * r - 2) * b - (5 * r - 4) * (r - 1)) * ((r - 2) * (b * b)) <
          (2 * r - 2 - b) * (2 * (3 * r - 2) * (b * b) - r * (r - 1)))) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  theorem_u_nonunif_pair_color_aux
    (fun _H => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) K hr hrb hsize hb hlin hcard hcond

theorem theorem_w7_nonunif_cutoff_2n_sharp {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hcase : (r = 3 ∧ n = 15) ∨ (r = 3 ∧ n = 16) ∨ (r = 4 ∧ n = 28) ∨ (r = 5 ∧ n = 45))
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : K.card ≤ 2 * n) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  theorem_w7_nonunif_cutoff_2n_sharp_aux
    (fun _H => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) K hcase hsize hlin hcard

end E19Wave7Spec

namespace E19Wave7

open Finset
open scoped Classical

/- ## Section 1: Elementary Degree, Greedy Coloring, and Matching Extension -/

lemma vertex_deg_le_w7 {n r : ℕ} (H : Finset (Finset (Fin n)))
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (v : Fin n) :
    (H.filter (fun A => v ∈ A)).card * (r - 1) ≤ n - 1 := by
  let S := H.filter (fun A => v ∈ A)
  have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase v) := by
    intro A hA B hB hAB
    have hAH : A ∈ H := (Finset.mem_filter.mp hA).1
    have hBH : B ∈ H := (Finset.mem_filter.mp hB).1
    have hvA : v ∈ A := (Finset.mem_filter.mp hA).2
    have hvB : v ∈ B := (Finset.mem_filter.mp hB).2
    change Disjoint (A.erase v) (B.erase v)
    rw [Finset.disjoint_left]
    intro u huA huB
    obtain ⟨huv, huA'⟩ := Finset.mem_erase.mp huA
    obtain ⟨_, huB'⟩ := Finset.mem_erase.mp huB
    have hsub : ({v, u} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hvA, hvB⟩
      · exact Finset.mem_inter.mpr ⟨huA', huB'⟩
    have h2 : 2 ≤ (A ∩ B).card := by
      have hp : ({v, u} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm huv)
      exact hp ▸ Finset.card_le_card hsub
    have := hlin A hAH B hBH hAB
    omega
  have hsub : S.biUnion (fun A => A.erase v) ⊆ (Finset.univ : Finset (Fin n)).erase v := by
    intro u hu
    obtain ⟨A, _, huA⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp huA).1, Finset.mem_univ u⟩
  have hcard_bi : (S.biUnion (fun A => A.erase v)).card = ∑ A ∈ S, (A.erase v).card :=
    Finset.card_biUnion hpw
  have hcard_le : (S.biUnion (fun A => A.erase v)).card ≤ n - 1 := by
    calc (S.biUnion (fun A => A.erase v)).card
        ≤ ((Finset.univ : Finset (Fin n)).erase v).card := Finset.card_le_card hsub
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hsum_ge : S.card * (r - 1) ≤ ∑ A ∈ S, (A.erase v).card := by
    calc S.card * (r - 1) = ∑ _A ∈ S, (r - 1) := by simp
      _ ≤ ∑ A ∈ S, (A.erase v).card := Finset.sum_le_sum fun A hA => by
            have hAH : A ∈ H := (Finset.mem_filter.mp hA).1
            have hvA : v ∈ A := (Finset.mem_filter.mp hA).2
            rw [Finset.card_erase_of_mem hvA]
            have := hsize A hAH
            omega
  change S.card * (r - 1) ≤ n - 1
  omega

lemma sum_deg_eq_sum_card_w7 {n : ℕ} (H : Finset (Finset (Fin n))) :
    ∑ v : Fin n, (H.filter (fun A => v ∈ A)).card = ∑ A ∈ H, A.card := by
  have h1 : ∀ v : Fin n, (H.filter (fun A => v ∈ A)).card = ∑ A ∈ H, if v ∈ A then 1 else 0 :=
    fun v => by rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.card_filter]
  congr 1
  ext v
  simp

lemma extend_coloring_by_matching_w7 {n numCol : ℕ} (hpos : 1 ≤ numCol)
    (K M : Finset (Finset (Fin n))) (_hMK : M ⊆ K)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcol : ∃ c : {A // A ∈ K \ M} → Fin (numCol - 1),
      ∀ A B : {A // A ∈ K \ M}, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ c : K → Fin numCol, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨c', hc'⟩ := hcol
  let c : {A // A ∈ K} → Fin numCol := fun A =>
    if hM : A.1 ∈ M then ⟨numCol - 1, by omega⟩
    else ⟨(c' ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hM⟩⟩).1,
      by have := (c' ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hM⟩⟩).isLt; omega⟩
  refine ⟨c, fun A B hAB hne_inter hcEq => ?_⟩
  have hAB_val : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
  have hnot_disj : ¬ Disjoint A.1 B.1 := Finset.not_disjoint_iff_nonempty_inter.mpr hne_inter
  by_cases hAM : A.1 ∈ M
  · by_cases hBM : B.1 ∈ M
    · exact hnot_disj (hMdisj A.1 hAM B.1 hBM hAB_val)
    · have hA : (c A).1 = numCol - 1 := by simp only [c, dif_pos hAM]
      have hB : (c B).1 = (c' ⟨B.1, Finset.mem_sdiff.mpr ⟨B.2, hBM⟩⟩).1 := by simp only [c, dif_neg hBM]
      have hlt := (c' ⟨B.1, Finset.mem_sdiff.mpr ⟨B.2, hBM⟩⟩).isLt
      have := congrArg Fin.val hcEq
      omega
  · by_cases hBM : B.1 ∈ M
    · have hA : (c A).1 = (c' ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hAM⟩⟩).1 := by simp only [c, dif_neg hAM]
      have hB : (c B).1 = numCol - 1 := by simp only [c, dif_pos hBM]
      have hlt := (c' ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hAM⟩⟩).isLt
      have := congrArg Fin.val hcEq
      omega
    · have hA : (c A).1 = (c' ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hAM⟩⟩).1 := by simp only [c, dif_neg hAM]
      have hB : (c B).1 = (c' ⟨B.1, Finset.mem_sdiff.mpr ⟨B.2, hBM⟩⟩).1 := by simp only [c, dif_neg hBM]
      have hval : (c' ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hAM⟩⟩).1 =
          (c' ⟨B.1, Finset.mem_sdiff.mpr ⟨B.2, hBM⟩⟩).1 := by
        have := congrArg Fin.val hcEq; omega
      have hne' : (⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hAM⟩⟩ : {X // X ∈ K \ M}) ≠
          ⟨B.1, Finset.mem_sdiff.mpr ⟨B.2, hBM⟩⟩ :=
        fun h => hAB_val (congrArg (fun x : {X // X ∈ K \ M} => x.1) h)
      exact hc' _ _ hne' hne_inter (Fin.ext hval)

/-- Trivial proper coloring whenever `K.card ≤ numCol`. -/
lemma trivial_coloring_of_card_le {n numCol : ℕ} (K : Finset (Finset (Fin n)))
    (hle : K.card ≤ numCol) :
    ∃ c : K → Fin numCol, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let e : K ≃ Fin K.card := Fintype.equivFinOfCardEq (Fintype.card_coe K)
  refine ⟨fun A => ⟨(e A).1, lt_of_lt_of_le (e A).isLt hle⟩, fun A B hAB _ hEq => ?_⟩
  have hval : (e A).1 = (e B).1 := Fin.mk.inj hEq
  exact hAB (e.injective (Fin.ext hval))

/-- Standard greedy line-graph coloring: if every block in `K` intersects strictly fewer than `numCol`
other blocks of `K`, then `K` is properly `numCol`-colorable. -/
lemma greedy_color_of_inter_deg_lt {n numCol : ℕ} (K : Finset (Finset (Fin n)))
    (hdeg : ∀ A ∈ K, ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card < numCol) :
    ∃ c : K → Fin numCol, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  induction K using Finset.induction_on with
  | empty =>
    exact ⟨fun A => (Finset.notMem_empty A.1 A.2).elim, fun A => (Finset.notMem_empty A.1 A.2).elim⟩
  | @insert A K' hAK' ih =>
    have hdeg' : ∀ B ∈ K', ((K'.erase B).filter (fun C => (B ∩ C).Nonempty)).card < numCol := by
      intro B hBK'
      have hsub : (K'.erase B).filter (fun C => (B ∩ C).Nonempty) ⊆
          ((insert A K').erase B).filter (fun C => (B ∩ C).Nonempty) := by
        intro C hC
        obtain ⟨hCe, hne⟩ := Finset.mem_filter.mp hC
        obtain ⟨hCB, hCK'⟩ := Finset.mem_erase.mp hCe
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hCB, Finset.mem_insert_of_mem hCK'⟩, hne⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (hdeg B (Finset.mem_insert_of_mem hBK'))
    obtain ⟨c', hc'⟩ := ih hdeg'
    let nbrs : Finset (Finset (Fin n)) := K'.filter (fun B => (A ∩ B).Nonempty)
    have hnbrs_eq : nbrs = ((insert A K').erase A).filter (fun B => (A ∩ B).Nonempty) := by
      rw [Finset.erase_insert hAK']
    have hnbrs_lt : nbrs.card < numCol := by
      rw [hnbrs_eq]; exact hdeg A (Finset.mem_insert_self A K')
    let used : Finset (Fin numCol) :=
      nbrs.attach.image (fun B => c' ⟨B.1, (Finset.mem_filter.mp B.2).1⟩)
    have hused_lt : used.card < (Finset.univ : Finset (Fin numCol)).card := by
      calc used.card ≤ nbrs.attach.card := Finset.card_image_le
        _ = nbrs.card := Finset.card_attach
        _ < numCol := hnbrs_lt
        _ = (Finset.univ : Finset (Fin numCol)).card := by simp
    have hne_avail : ((Finset.univ : Finset (Fin numCol)) \ used).Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ used)]
      omega
    obtain ⟨colA, hcolA⟩ := hne_avail
    have hcolA_not_used : colA ∉ used := (Finset.mem_sdiff.mp hcolA).2
    let c : {X // X ∈ insert A K'} → Fin numCol := fun X =>
      if h : X.1 = A then colA else c' ⟨X.1, (Finset.mem_insert.mp X.2).resolve_left h⟩
    refine ⟨c, fun X Y hXY hmeet hEq => ?_⟩
    have hXY_val : X.1 ≠ Y.1 := fun h => hXY (Subtype.ext h)
    by_cases hXA : X.1 = A
    · have hYA : Y.1 ≠ A := fun h => hXY_val (hXA.trans h.symm)
      have hYK' : Y.1 ∈ K' := (Finset.mem_insert.mp Y.2).resolve_left hYA
      have hYn : Y.1 ∈ nbrs := Finset.mem_filter.mpr ⟨hYK', by
        obtain ⟨z, hz⟩ := hmeet
        exact ⟨z, Finset.mem_inter.mpr ⟨hXA ▸ (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩⟩⟩
      have hcX : c X = colA := by simp only [c, dif_pos hXA]
      have hcY : c Y = c' ⟨Y.1, hYK'⟩ := by simp only [c, dif_neg hYA]
      rw [hcX, hcY] at hEq
      apply hcolA_not_used
      rw [hEq]
      exact Finset.mem_image.mpr ⟨⟨Y.1, hYn⟩, Finset.mem_attach _ _, rfl⟩
    · by_cases hYA : Y.1 = A
      · have hXK' : X.1 ∈ K' := (Finset.mem_insert.mp X.2).resolve_left hXA
        have hXn : X.1 ∈ nbrs := Finset.mem_filter.mpr ⟨hXK', by
          obtain ⟨z, hz⟩ := hmeet
          exact ⟨z, Finset.mem_inter.mpr ⟨hYA ▸ (Finset.mem_inter.mp hz).2, (Finset.mem_inter.mp hz).1⟩⟩⟩
        have hcX : c X = c' ⟨X.1, hXK'⟩ := by simp only [c, dif_neg hXA]
        have hcY : c Y = colA := by simp only [c, dif_pos hYA]
        rw [hcX, hcY] at hEq
        apply hcolA_not_used
        rw [← hEq]
        exact Finset.mem_image.mpr ⟨⟨X.1, hXn⟩, Finset.mem_attach _ _, rfl⟩
      · have hXK' : X.1 ∈ K' := (Finset.mem_insert.mp X.2).resolve_left hXA
        have hYK' : Y.1 ∈ K' := (Finset.mem_insert.mp Y.2).resolve_left hYA
        have hcX : c X = c' ⟨X.1, hXK'⟩ := by simp only [c, dif_neg hXA]
        have hcY : c Y = c' ⟨Y.1, hYK'⟩ := by simp only [c, dif_neg hYA]
        rw [hcX, hcY] at hEq
        exact hc' ⟨X.1, hXK'⟩ ⟨Y.1, hYK'⟩ (fun h => hXY_val (congrArg (fun z : {Z // Z ∈ K'} => z.1) h))
          hmeet hEq

/-- Linearity hit count around a vertex `v ∉ U`: at most `U.card` blocks of `K` through `v`
can intersect `U`. -/
lemma linear_hits_through_vertex_le {n : ℕ} (K : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (v : Fin n) (U : Finset (Fin n)) (hvU : v ∉ U) :
    ((K.filter (fun A => v ∈ A)).filter (fun A => (A ∩ U).Nonempty)).card ≤ U.card := by
  let F := (K.filter (fun A => v ∈ A)).filter (fun A => (A ∩ U).Nonempty)
  have hpick : ∀ A ∈ F, ∃ u ∈ U, u ∈ A := fun A hA => by
    obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hA).2
    exact ⟨u, (Finset.mem_inter.mp hu).2, (Finset.mem_inter.mp hu).1⟩
  refine Finset.card_le_card_of_injOn
    (fun A => if h : A ∈ F then (hpick A h).choose else v) ?_ ?_
  · intro A hA
    have hAF : A ∈ F := Finset.mem_coe.mp hA
    simp only [Finset.mem_coe, dif_pos hAF]
    exact (hpick A hAF).choose_spec.1
  · intro A₁ hA₁ A₂ hA₂ hEq
    have hA₁F : A₁ ∈ F := Finset.mem_coe.mp hA₁
    have hA₂F : A₂ ∈ F := Finset.mem_coe.mp hA₂
    simp only [dif_pos hA₁F, dif_pos hA₂F] at hEq
    set u := (hpick A₁ hA₁F).choose
    have huU : u ∈ U := (hpick A₁ hA₁F).choose_spec.1
    have huA₁ : u ∈ A₁ := (hpick A₁ hA₁F).choose_spec.2
    have huA₂ : u ∈ A₂ := hEq ▸ (hpick A₂ hA₂F).choose_spec.2
    have hvA₁ : v ∈ A₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hA₁F).1).2
    have hvA₂ : v ∈ A₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hA₂F).1).2
    have hA₁K : A₁ ∈ K := (Finset.mem_filter.mp (Finset.mem_filter.mp hA₁F).1).1
    have hA₂K : A₂ ∈ K := (Finset.mem_filter.mp (Finset.mem_filter.mp hA₂F).1).1
    have huv : u ≠ v := fun h => hvU (h ▸ huU)
    by_contra hAne
    have hsub : ({v, u} : Finset (Fin n)) ⊆ A₁ ∩ A₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hvA₁, hvA₂⟩
      · exact Finset.mem_inter.mpr ⟨huA₁, huA₂⟩
    have h2 : 2 ≤ (A₁ ∩ A₂).card := by
      have hp : ({v, u} : Finset (Fin n)).card = 2 := Finset.card_pair huv.symm
      exact hp ▸ Finset.card_le_card hsub
    have := hlin A₁ hA₁K A₂ hA₂K hAne
    omega

/-- **Core Matching Extension Lemma**:
In ANY linear hypergraph `K` on `Fin n` with `∀ A ∈ K, A.card ≤ b`, given an existing
pairwise-disjoint matching `M₀ ⊆ K` and a vertex set `S` such that every `v ∈ S` has
`d < deg_K(v)` and `(M₀.card + S.card - 1) * b ≤ d`, there exists a pairwise-disjoint
matching `M ⊆ K` extending `M₀` (`M₀ ⊆ M`) with `M.card ≤ M₀.card + S.card` covering every `v ∈ S`. -/
lemma exists_matching_extending_covering {n b : ℕ} (K : Finset (Finset (Fin n)))
    (hb : ∀ A ∈ K, A.card ≤ b)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (M₀ : Finset (Finset (Fin n))) (hM₀K : M₀ ⊆ K)
    (hM₀disj : ∀ A ∈ M₀, ∀ B ∈ M₀, A ≠ B → Disjoint A B)
    (S : Finset (Fin n)) (d : ℕ)
    (hdeg : ∀ v ∈ S, d < (K.filter (fun A => v ∈ A)).card)
    (hS : (M₀.card + S.card - 1) * b ≤ d) :
    ∃ M ⊆ K, M₀ ⊆ M ∧ M.card ≤ M₀.card + S.card ∧
      (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
      (∀ v ∈ S, ∃ A ∈ M, v ∈ A) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨M₀, hM₀K, Finset.Subset.refl _, by simp, hM₀disj, fun v hv => (Finset.notMem_empty v hv).elim⟩
  | @insert v T hvT ih =>
    have hdegT : ∀ w ∈ T, d < (K.filter (fun A => w ∈ A)).card :=
      fun w hw => hdeg w (Finset.mem_insert_of_mem hw)
    have hT_le : (M₀.card + T.card - 1) * b ≤ d := by
      have hcard : (insert v T).card = T.card + 1 := Finset.card_insert_of_notMem hvT
      have hle : M₀.card + T.card - 1 ≤ M₀.card + (insert v T).card - 1 := by omega
      exact (Nat.mul_le_mul_right b hle).trans hS
    obtain ⟨M, hMK, hM₀M, hMcard, hMdisj, hMcov⟩ := ih hdegT hT_le
    let U : Finset (Fin n) := M.biUnion id
    by_cases hvU : v ∈ U
    · obtain ⟨A, hAM, hvA⟩ := Finset.mem_biUnion.mp hvU
      refine ⟨M, hMK, hM₀M, ?_, hMdisj, ?_⟩
      · rw [Finset.card_insert_of_notMem hvT]; omega
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwT
        · exact ⟨A, hAM, hvA⟩
        · exact hMcov w hwT
    · have hU_card : U.card ≤ d := by
        have h1 : U.card ≤ M.card * b := by
          calc U.card ≤ ∑ A ∈ M, A.card := Finset.card_biUnion_le
            _ ≤ ∑ _A ∈ M, b := Finset.sum_le_sum fun A hA => hb A (hMK hA)
            _ = M.card * b := by simp
        have hcard : (insert v T).card = T.card + 1 := Finset.card_insert_of_notMem hvT
        have h2 : M.card ≤ M₀.card + (insert v T).card - 1 := by omega
        exact h1.trans ((Nat.mul_le_mul_right b h2).trans hS)
      let Fv := K.filter (fun A => v ∈ A)
      have hhits_le : (Fv.filter (fun A => (A ∩ U).Nonempty)).card ≤ U.card :=
        linear_hits_through_vertex_le K hlin v U hvU
      have hFv_gt : (Fv.filter (fun A => (A ∩ U).Nonempty)).card < Fv.card := by
        have hvdeg : d < Fv.card := hdeg v (Finset.mem_insert_self v T)
        omega
      have hrem_ne : (Fv \ Fv.filter (fun A => (A ∩ U).Nonempty)).Nonempty := by
        refine Finset.card_pos.mp ?_
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        omega
      obtain ⟨A, hAsdiff⟩ := hrem_ne
      have hAFv : A ∈ Fv := (Finset.mem_sdiff.mp hAsdiff).1
      have hAK : A ∈ K := (Finset.mem_filter.mp hAFv).1
      have hvA : v ∈ A := (Finset.mem_filter.mp hAFv).2
      have hAnotHit : ¬ (A ∩ U).Nonempty := fun h =>
        (Finset.mem_sdiff.mp hAsdiff).2 (Finset.mem_filter.mpr ⟨hAFv, h⟩)
      have hAdisjU : Disjoint A U :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hAnotHit)
      have hAdisjM : ∀ B ∈ M, Disjoint A B := fun B hBM =>
        Finset.disjoint_of_subset_right (fun x hx => Finset.mem_biUnion.mpr ⟨B, hBM, hx⟩) hAdisjU
      refine ⟨insert A M, Finset.insert_subset hAK hMK, hM₀M.trans (Finset.subset_insert A M), ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hvT]
        have := Finset.card_insert_le A M
        omega
      · intro X hX Y hY hXY
        rcases Finset.mem_insert.mp hX with rfl | hXM <;> rcases Finset.mem_insert.mp hY with rfl | hYM
        · exact absurd rfl hXY
        · exact hAdisjM Y hYM
        · exact (hAdisjM X hXM).symm
        · exact hMdisj X hXM Y hYM hXY
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwT
        · exact ⟨A, Finset.mem_insert_self A M, hvA⟩
        · obtain ⟨B, hBM, hwB⟩ := hMcov w hwT
          exact ⟨B, Finset.mem_insert_of_mem hBM, hwB⟩

/-- Variant of `exists_matching_extending_covering` with exact cardinality `M₀.card + S.card`
when `S` is disjoint from `M₀.biUnion id`: every `v ∈ S` adds a fresh disjoint block when
we forbid remaining vertices of `S` (used for `M₀.card + H_heavy.card ≤ m` in `W7-MATCH`). -/
lemma exists_matching_extending_disjoint_exact {n b : ℕ} (K : Finset (Finset (Fin n)))
    (hb : ∀ A ∈ K, A.card ≤ b) (hb_pos : 1 ≤ b)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (M₀ : Finset (Finset (Fin n))) (hM₀K : M₀ ⊆ K)
    (hM₀disj : ∀ A ∈ M₀, ∀ B ∈ M₀, A ≠ B → Disjoint A B)
    (S : Finset (Fin n)) (hSdisj : Disjoint S (M₀.biUnion id)) (d : ℕ)
    (hdeg : ∀ v ∈ S, d < (K.filter (fun A => v ∈ A)).card)
    (hS : (M₀.card + S.card - 1) * b ≤ d) :
    ∃ M ⊆ K, M.card = M₀.card + S.card ∧
      (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) := by
  -- Induct on S, maintaining `Disjoint R (M.biUnion id)` for remaining vertices R
  have hgen : ∀ (S : Finset (Fin n)) (M₀ : Finset (Finset (Fin n))),
      M₀ ⊆ K → (∀ A ∈ M₀, ∀ B ∈ M₀, A ≠ B → Disjoint A B) →
      Disjoint S (M₀.biUnion id) →
      (∀ v ∈ S, d < (K.filter (fun A => v ∈ A)).card) →
      (M₀.card + S.card - 1) * b ≤ d →
      ∃ M ⊆ K, M.card = M₀.card + S.card ∧ (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro M₀ hM₀K hM₀disj _ _ _
      exact ⟨M₀, hM₀K, by simp, hM₀disj⟩
    | @insert v T hvT ih =>
      intro M₀ hM₀K hM₀disj hSTdisj hdegST hST
      let U : Finset (Fin n) := M₀.biUnion id ∪ T
      have hvU : v ∉ U := by
        rw [Finset.mem_union]; push Not
        exact ⟨Finset.disjoint_left.mp hSTdisj (Finset.mem_insert_self v T), hvT⟩
      have hU_card : U.card ≤ d := by
        have h1 : U.card ≤ (M₀.biUnion id).card + T.card := Finset.card_union_le _ _
        have h2 : (M₀.biUnion id).card ≤ M₀.card * b := by
          calc (M₀.biUnion id).card ≤ ∑ A ∈ M₀, A.card := Finset.card_biUnion_le
            _ ≤ ∑ _A ∈ M₀, b := Finset.sum_le_sum fun A hA => hb A (hM₀K hA)
            _ = M₀.card * b := by simp
        have h3 : T.card ≤ T.card * b := Nat.le_mul_of_pos_right T.card hb_pos
        have hcard : (insert v T).card = T.card + 1 := Finset.card_insert_of_notMem hvT
        have h4 : M₀.card * b + T.card * b = (M₀.card + (insert v T).card - 1) * b := by
          rw [hcard, ← Nat.add_assoc, Nat.add_sub_cancel, Nat.add_mul]
        omega
      let Fv := K.filter (fun A => v ∈ A)
      have hhits_le : (Fv.filter (fun A => (A ∩ U).Nonempty)).card ≤ U.card :=
        linear_hits_through_vertex_le K hlin v U hvU
      have hFv_gt : (Fv.filter (fun A => (A ∩ U).Nonempty)).card < Fv.card := by
        have hvdeg : d < Fv.card := hdegST v (Finset.mem_insert_self v T); omega
      have hrem_ne : (Fv \ Fv.filter (fun A => (A ∩ U).Nonempty)).Nonempty := by
        refine Finset.card_pos.mp ?_
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        omega
      obtain ⟨A, hAsdiff⟩ := hrem_ne
      have hAFv : A ∈ Fv := (Finset.mem_sdiff.mp hAsdiff).1
      have hAK : A ∈ K := (Finset.mem_filter.mp hAFv).1
      have hvA : v ∈ A := (Finset.mem_filter.mp hAFv).2
      have hAnotHit : ¬ (A ∩ U).Nonempty := fun h =>
        (Finset.mem_sdiff.mp hAsdiff).2 (Finset.mem_filter.mpr ⟨hAFv, h⟩)
      have hAdisjU : Disjoint A U :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hAnotHit)
      have hAdisjM₀ : ∀ B ∈ M₀, Disjoint A B := fun B hBM =>
        Finset.disjoint_of_subset_right
          (fun x hx => Finset.mem_union_left T (Finset.mem_biUnion.mpr ⟨B, hBM, hx⟩)) hAdisjU
      have hAnotM₀ : A ∉ M₀ := fun hAM =>
        hvU (Finset.mem_union_left T (Finset.mem_biUnion.mpr ⟨A, hAM, hvA⟩))
      have hAdisjT : Disjoint T A :=
        (Finset.disjoint_of_subset_right Finset.subset_union_right hAdisjU).symm
      have hTdisj : Disjoint T ((insert A M₀).biUnion id) := by
        rw [Finset.biUnion_insert, Finset.disjoint_union_right]
        exact ⟨hAdisjT, Finset.disjoint_of_subset_left (Finset.subset_insert v T) hSTdisj⟩
      have hcard_eq : (insert A M₀).card + T.card = M₀.card + (insert v T).card := by
        rw [Finset.card_insert_of_notMem hAnotM₀, Finset.card_insert_of_notMem hvT]; omega
      have hM1disj : ∀ X ∈ insert A M₀, ∀ Y ∈ insert A M₀, X ≠ Y → Disjoint X Y := by
        intro X hX Y hY hXY
        rcases Finset.mem_insert.mp hX with rfl | hXM <;> rcases Finset.mem_insert.mp hY with rfl | hYM
        · exact absurd rfl hXY
        · exact hAdisjM₀ Y hYM
        · exact (hAdisjM₀ X hXM).symm
        · exact hM₀disj X hXM Y hYM hXY
      obtain ⟨M, hMK, hMcard, hMdisj⟩ := ih (insert A M₀) (Finset.insert_subset hAK hM₀K) hM1disj hTdisj
        (fun w hw => hdegST w (Finset.mem_insert_of_mem hw)) (by rw [hcard_eq]; exact hST)
      exact ⟨M, hMK, by omega, hMdisj⟩
  exact hgen S M₀ hM₀K hM₀disj hSdisj hdeg hS

/- ## Section 2: THEOREM W7-QUAD — Universal Quadratic `Omega(n^2)` EFL (Zero `Delta` Assumption!) -/

/-- **THEOREM W7-QUAD (Structural High-Degree-Set Version, Uniform & Non-Uniform)**:
Let `K` be ANY linear hypergraph on `Fin n` with `∀ A ∈ K, A.card ≤ b` and `∀ v, deg_K(v) ≤ Δ`.
For ANY target degree `d₀` with `1 ≤ d₀ ≤ Δ` and `b * (d₀ - 1) + (Δ - d₀) < n`,
if the high-degree vertex set `S = {v : Fin n | d₀ < deg_K(v)}` satisfies `(S.card - 1) * b ≤ d₀`,
then `K` is properly `n`-colorable! -/
theorem theorem_w7_quad_high_deg_set {n b Δ d₀ : ℕ} (K : Finset (Finset (Fin n)))
    (hb : ∀ A ∈ K, A.card ≤ b)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hΔ : ∀ v : Fin n, (K.filter (fun A => v ∈ A)).card ≤ Δ)
    (hd₀_ge1 : 1 ≤ d₀) (hd₀_le : d₀ ≤ Δ)
    (hbudget : b * (d₀ - 1) + (Δ - d₀) < n)
    (hS : (((Finset.univ : Finset (Fin n)).filter (fun v => d₀ < (K.filter (fun A => v ∈ A)).card)).card - 1) * b ≤ d₀) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let S0 := (Finset.univ : Finset (Fin n)).filter (fun v => d₀ < (K.filter (fun A => v ∈ A)).card)
  have hrec : ∀ (t numCol : ℕ) (K' : Finset (Finset (Fin n))),
      K' ⊆ K → b * (d₀ - 1) + t < numCol →
      (∀ v : Fin n, (K'.filter (fun A => v ∈ A)).card ≤ d₀ + t) →
      ∃ c : K' → Fin numCol, ∀ A B : K', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
    intro t
    induction t with
    | zero =>
      intro numCol K' hK'K hlt hdeg'
      have hdeg0 : ∀ v : Fin n, (K'.filter (fun A => v ∈ A)).card ≤ d₀ := fun v => by simpa using hdeg' v
      have hinter_lt : ∀ A ∈ K', ((K'.erase A).filter (fun B => (A ∩ B).Nonempty)).card < numCol := by
        intro A hAK'
        have hcov : (K'.erase A).filter (fun B => (A ∩ B).Nonempty) ⊆
            A.biUnion (fun v => (K'.erase A).filter (fun B => v ∈ B)) := by
          intro B hB
          obtain ⟨hBe, v, hv⟩ := Finset.mem_filter.mp hB
          exact Finset.mem_biUnion.mpr ⟨v, (Finset.mem_inter.mp hv).1,
            Finset.mem_filter.mpr ⟨hBe, (Finset.mem_inter.mp hv).2⟩⟩
        have hdeg_out : ∀ v ∈ A, ((K'.erase A).filter (fun B => v ∈ B)).card ≤ d₀ - 1 := by
          intro v hvA
          have hmem : A ∈ K'.filter (fun B => v ∈ B) := Finset.mem_filter.mpr ⟨hAK', hvA⟩
          have heq : (K'.erase A).filter (fun B => v ∈ B) = (K'.filter (fun B => v ∈ B)).erase A := by
            ext B; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem hmem]
          have := hdeg0 v; omega
        have hle : ((K'.erase A).filter (fun B => (A ∩ B).Nonempty)).card ≤ b * (d₀ - 1) := by
          calc ((K'.erase A).filter (fun B => (A ∩ B).Nonempty)).card
              ≤ (A.biUnion (fun v => (K'.erase A).filter (fun B => v ∈ B))).card := Finset.card_le_card hcov
            _ ≤ ∑ v ∈ A, ((K'.erase A).filter (fun B => v ∈ B)).card := Finset.card_biUnion_le
            _ ≤ ∑ _v ∈ A, (d₀ - 1) := Finset.sum_le_sum hdeg_out
            _ = A.card * (d₀ - 1) := by simp
            _ ≤ b * (d₀ - 1) := Nat.mul_le_mul_right _ (hb A (hK'K hAK'))
        omega
      exact greedy_color_of_inter_deg_lt K' hinter_lt
    | succ t ih =>
      intro numCol K' hK'K hblt hdeg'
      let St := (Finset.univ : Finset (Fin n)).filter (fun v => d₀ < (K'.filter (fun A => v ∈ A)).card)
      have hSt_sub : St ⊆ S0 := by
        intro v hv
        have hgt := (Finset.mem_filter.mp hv).2
        have hle : (K'.filter (fun A => v ∈ A)).card ≤ (K.filter (fun A => v ∈ A)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hK'K)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, lt_of_lt_of_le hgt hle⟩
      have hSt_bd : ((∅ : Finset (Finset (Fin n))).card + St.card - 1) * b ≤ d₀ := by
        simp only [Finset.card_empty, zero_add]
        have hle : St.card - 1 ≤ S0.card - 1 := Nat.sub_le_sub_right (Finset.card_le_card hSt_sub) 1
        exact (Nat.mul_le_mul_right b hle).trans hS
      obtain ⟨M, hMK', _, _, hMdisj, hMcov⟩ := exists_matching_extending_covering K'
        (fun A hA => hb A (hK'K hA)) (fun A hA B hB hne => hlin A (hK'K hA) B (hK'K hB) hne)
        ∅ (Finset.empty_subset _) (fun A hA => (Finset.notMem_empty A hA).elim)
        St d₀ (fun v hv => (Finset.mem_filter.mp hv).2) hSt_bd
      have hdeg'' : ∀ v : Fin n, ((K' \ M).filter (fun A => v ∈ A)).card ≤ d₀ + t := by
        intro v
        by_cases hvSt : v ∈ St
        · obtain ⟨A, hAM, hvA⟩ := hMcov v hvSt
          have hsub : (K' \ M).filter (fun B => v ∈ B) ⊆ (K'.filter (fun B => v ∈ B)).erase A := by
            intro B hB
            obtain ⟨hBsdiff, hvB⟩ := Finset.mem_filter.mp hB
            obtain ⟨hBK', hBnotM⟩ := Finset.mem_sdiff.mp hBsdiff
            exact Finset.mem_erase.mpr ⟨fun hEq => hBnotM (hEq ▸ hAM), Finset.mem_filter.mpr ⟨hBK', hvB⟩⟩
          have hmem : A ∈ K'.filter (fun B => v ∈ B) := Finset.mem_filter.mpr ⟨hMK' hAM, hvA⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hmem] at hle
          have := hdeg' v; omega
        · have hnot : ¬ d₀ < (K'.filter (fun A => v ∈ A)).card := fun h =>
            hvSt (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          have hle : ((K' \ M).filter (fun A => v ∈ A)).card ≤ (K'.filter (fun A => v ∈ A)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
          omega
      have hcol'' := ih (numCol - 1) (K' \ M) (Finset.sdiff_subset.trans hK'K) (by omega) hdeg''
      exact extend_coloring_by_matching_w7 (by omega) K' M hMK' hMdisj hcol''
  exact hrec (Δ - d₀) n K (Finset.Subset.refl K) hbudget (fun v => by have := hΔ v; omega)

/-- **THEOREM W7-QUAD (Non-Uniform Universal Quadratic `Omega(n^2 / b^3)` EFL, ZERO `Delta` Cap!)**:
For EVERY linear hypergraph `K` on `Fin n` with `∀ A ∈ K, r ≤ A.card ∧ A.card ≤ b` (`2 ≤ r`),
and ANY `1 ≤ d₀ ≤ (n - 1) / (r - 1)` satisfying `b * (d₀ - 1) + ((n - 1) / (r - 1) - d₀) < n`,
if `∑ A ∈ K, A.card < (d₀ / b + 2) * (d₀ + 1)`, then `K` is properly `n`-colorable! -/
theorem theorem_w7_quad_nonunif {n r b d₀ : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 2 ≤ r) (_hb_pos : 1 ≤ b)
    (hsize : ∀ A ∈ K, r ≤ A.card) (hb : ∀ A ∈ K, A.card ≤ b)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hd₀_ge1 : 1 ≤ d₀) (hd₀_le : d₀ ≤ (n - 1) / (r - 1))
    (hbudget : b * (d₀ - 1) + ((n - 1) / (r - 1) - d₀) < n)
    (hsum : ∑ A ∈ K, A.card < (d₀ / b + 2) * (d₀ + 1)) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have hΔ : ∀ v : Fin n, (K.filter (fun A => v ∈ A)).card ≤ (n - 1) / (r - 1) := fun v =>
    (Nat.le_div_iff_mul_le (by omega)).mpr (vertex_deg_le_w7 K hsize hlin v)
  let S := (Finset.univ : Finset (Fin n)).filter (fun v => d₀ < (K.filter (fun A => v ∈ A)).card)
  have hS_mul : S.card * (d₀ + 1) ≤ ∑ A ∈ K, A.card := by
    rw [← sum_deg_eq_sum_card_w7 K]
    calc S.card * (d₀ + 1) = ∑ _v ∈ S, (d₀ + 1) := by simp
      _ ≤ ∑ v ∈ S, (K.filter (fun A => v ∈ A)).card := Finset.sum_le_sum fun v hv => by
            have := (Finset.mem_filter.mp hv).2; omega
      _ ≤ ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hS_lt : S.card < d₀ / b + 2 := by
    by_contra hge; push Not at hge
    have h1 : (d₀ / b + 2) * (d₀ + 1) ≤ S.card * (d₀ + 1) := Nat.mul_le_mul_right (d₀ + 1) hge
    exact absurd (h1.trans hS_mul) (not_le_of_gt hsum)
  have hS_bd : (S.card - 1) * b ≤ d₀ := by
    have h1 : S.card - 1 ≤ d₀ / b := Nat.sub_le_of_le_add (by linarith only [hS_lt])
    calc (S.card - 1) * b ≤ (d₀ / b) * b := Nat.mul_le_mul_right b h1
      _ ≤ d₀ := Nat.div_mul_le_self d₀ b
  exact theorem_w7_quad_high_deg_set K hb hlin hΔ hd₀_ge1 hd₀_le hbudget hS_bd

/-- **THEOREM W7-QUAD (Universal `r`-Uniform Quadratic `Omega(n^2 / r^4)` EFL, ZERO `Delta` Cap!)**:
For EVERY `r ≥ 3`, EVERY `n`, EVERY `r`-uniform linear hypergraph `K` on `Fin n`,
and ANY `1 ≤ d₀ ≤ (n - 1) / (r - 1)` satisfying `(r - 1) * d₀ + (n - 1) / (r - 1) ≤ n + r - 1`,
if `r * K.card < (d₀ / r + 2) * (d₀ + 1)` (asymptotically `|K| ≤ ((r - 2)^2 / (r^2*(r - 1)^4)) * n^2`,
e.g. `|K| ≤ n^2 / 144` = `4.17%` of `STS(n)` for `r = 3`!), then `K` is properly `n`-colorable! -/
theorem theorem_w7_quad_uniform {n r d₀ : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hunif : ∀ A ∈ K, A.card = r)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hd₀_ge1 : 1 ≤ d₀) (hd₀_le : d₀ ≤ (n - 1) / (r - 1))
    (hbudget : r * (d₀ - 1) + ((n - 1) / (r - 1) - d₀) < n)
    (hcard : r * K.card < (d₀ / r + 2) * (d₀ + 1)) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have hsum : ∑ A ∈ K, A.card = r * K.card := by
    calc ∑ A ∈ K, A.card = ∑ _A ∈ K, r := Finset.sum_congr rfl hunif
      _ = K.card * r := by simp
      _ = r * K.card := by ring
  exact theorem_w7_quad_nonunif K (by omega) (by omega) (fun A hA => (hunif A hA).ge)
    (fun A hA => (hunif A hA).le) hlin hd₀_ge1 hd₀_le hbudget (by omega)

/- ## Section 3: Exact Linear Hypergraph Erdős Matching Bound (`W7-MATCH`) & Exponential Peeling -/

/-- Every finite family `K` contains a maximal pairwise-disjoint matching `M ⊆ K`
(every block in `K \ M` intersects some block in `M`). -/
lemma exists_maximal_matching {n : ℕ} (K : Finset (Finset (Fin n))) :
    ∃ M ⊆ K, (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ K, B ∉ M → ∃ A ∈ M, (A ∩ B).Nonempty) := by
  have hrec : ∀ (k : ℕ) (K : Finset (Finset (Fin n))), K.card = k →
      ∃ M ⊆ K, (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ K, B ∉ M → ∃ A ∈ M, (A ∩ B).Nonempty) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro K hKcard
      by_cases hKemp : K = ∅
      · subst hKemp; exact ⟨∅, Finset.Subset.refl _, fun _ h => (Finset.notMem_empty _ h).elim,
          fun _ h => (Finset.notMem_empty _ h).elim⟩
      · obtain ⟨A0, hA0⟩ := Finset.nonempty_iff_ne_empty.mpr hKemp
        let K'' := (K.erase A0).filter (fun B => Disjoint A0 B)
        have hK''_lt : K''.card < k := by
          have h1 : K''.card ≤ (K.erase A0).card := Finset.card_filter_le _ _
          rw [Finset.card_erase_of_mem hA0] at h1
          have hpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨A0, hA0⟩
          omega
        obtain ⟨M', hM'sub, hM'disj, hM'max⟩ := ih K''.card hK''_lt K'' rfl
        have hA0_disj_M' : ∀ B ∈ M', Disjoint A0 B := fun B hB => (Finset.mem_filter.mp (hM'sub hB)).2
        have hM'K : M' ⊆ K := hM'sub.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
        refine ⟨insert A0 M', Finset.insert_subset hA0 hM'K, ?_, ?_⟩
        · intro X hX Y hY hXY
          rcases Finset.mem_insert.mp hX with rfl | hXM <;> rcases Finset.mem_insert.mp hY with rfl | hYM
          · exact absurd rfl hXY
          · exact hA0_disj_M' Y hYM
          · exact (hA0_disj_M' X hXM).symm
          · exact hM'disj X hXM Y hYM hXY
        · intro B hBK hBnot
          have hBne : B ≠ A0 := fun h => hBnot (h ▸ Finset.mem_insert_self A0 M')
          have hBnotM' : B ∉ M' := fun h => hBnot (Finset.mem_insert_of_mem h)
          by_cases hdisj : Disjoint A0 B
          · have hBK'' : B ∈ K'' := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hBne, hBK⟩, hdisj⟩
            obtain ⟨A, hAM', hmeet⟩ := hM'max B hBK'' hBnotM'
            exact ⟨A, Finset.mem_insert_of_mem hAM', hmeet⟩
          · exact ⟨A0, Finset.mem_insert_self A0 M', Finset.not_disjoint_iff_nonempty_inter.mp hdisj⟩
  exact hrec K.card K rfl

/-- **THEOREM W7-MATCH (Exact Linear Hypergraph Erdős Matching Bound)**:
For EVERY linear hypergraph `K` on `Fin n` with `∀ A ∈ K, A.card ≤ b` (`1 ≤ b`),
`∀ v, deg_K(v) ≤ Δ`, and `1 ≤ m`:
if `K` contains NO pairwise-disjoint matching of size `m + 1`, then
`K.card ≤ m * max Δ (m * b * b - b + 1)`! -/
theorem theorem_w7_linear_matching_bound {n b Δ m : ℕ} (K : Finset (Finset (Fin n)))
    (hb : ∀ A ∈ K, A.card ≤ b) (hb_pos : 1 ≤ b)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hΔ : ∀ v : Fin n, (K.filter (fun A => v ∈ A)).card ≤ Δ)
    (hm : 1 ≤ m)
    (hnomatch : ¬ ∃ M ⊆ K, M.card = m + 1 ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) :
    K.card ≤ m * max Δ (m * b * b - b + 1) := by
  let Hheavy : Finset (Fin n) :=
    (Finset.univ : Finset (Fin n)).filter (fun v => m * b < (K.filter (fun A => v ∈ A)).card)
  let Klight : Finset (Finset (Fin n)) := K.filter (fun A => Disjoint A Hheavy)
  let Kheavy : Finset (Finset (Fin n)) := K.filter (fun A => ¬ Disjoint A Hheavy)
  have hK_split : K.card = Klight.card + Kheavy.card :=
    (Finset.card_filter_add_card_filter_not (s := K) (p := fun A => Disjoint A Hheavy)).symm
  -- Claim: For any pairwise-disjoint matching M₀ ⊆ Klight, M₀.card + Hheavy.card ≤ m
  have hsum_le_m : ∀ M₀ ⊆ Klight, (∀ A ∈ M₀, ∀ B ∈ M₀, A ≠ B → Disjoint A B) →
      M₀.card + Hheavy.card ≤ m := by
    intro M₀ hM₀L hM₀disj
    have hM₀K : M₀ ⊆ K := hM₀L.trans (Finset.filter_subset _ _)
    have hM₀_le_m : M₀.card ≤ m := by
      by_contra hgt; push Not at hgt
      obtain ⟨M₁, hM₁sub, hM₁card⟩ := Finset.exists_subset_card_eq (show m + 1 ≤ M₀.card by omega)
      exact hnomatch ⟨M₁, hM₁sub.trans hM₀K, hM₁card, fun A hA B hB hne => hM₀disj A (hM₁sub hA) B (hM₁sub hB) hne⟩
    by_contra hgt; push Not at hgt
    have hneed : m + 1 - M₀.card ≤ Hheavy.card := by omega
    obtain ⟨S, hSH, hScard⟩ := Finset.exists_subset_card_eq hneed
    have hSdisj : Disjoint S (M₀.biUnion id) := by
      rw [Finset.disjoint_right]
      intro v hvU hvS
      obtain ⟨A, hAM₀, hvA⟩ := Finset.mem_biUnion.mp hvU
      have hAdisj : Disjoint A Hheavy := (Finset.mem_filter.mp (hM₀L hAM₀)).2
      exact Finset.disjoint_left.mp hAdisj hvA (hSH hvS)
    have hSbd : (M₀.card + S.card - 1) * b ≤ m * b := by
      have : M₀.card + S.card - 1 = m := by omega
      rw [this]
    obtain ⟨M, hMK, hMcard, hMdisj⟩ := exists_matching_extending_disjoint_exact K hb hb_pos hlin
      M₀ hM₀K hM₀disj S hSdisj (m * b) (fun v hv => (Finset.mem_filter.mp (hSH hv)).2) hSbd
    exact hnomatch ⟨M, hMK, by omega, hMdisj⟩
  have hh_le_m : Hheavy.card ≤ m := by
    have := hsum_le_m ∅ (Finset.empty_subset _) (fun _ h => (Finset.notMem_empty _ h).elim)
    simpa using this
  -- Bound Kheavy.card ≤ Hheavy.card * Δ
  have hKheavy_le : Kheavy.card ≤ Hheavy.card * Δ := by
    have hcov : Kheavy ⊆ Hheavy.biUnion (fun v => K.filter (fun A => v ∈ A)) := by
      intro A hA
      obtain ⟨hAK, hnd⟩ := Finset.mem_filter.mp hA
      obtain ⟨v, hv⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hnd
      exact Finset.mem_biUnion.mpr ⟨v, (Finset.mem_inter.mp hv).2,
        Finset.mem_filter.mpr ⟨hAK, (Finset.mem_inter.mp hv).1⟩⟩
    calc Kheavy.card ≤ (Hheavy.biUnion (fun v => K.filter (fun A => v ∈ A))).card := Finset.card_le_card hcov
      _ ≤ ∑ v ∈ Hheavy, (K.filter (fun A => v ∈ A)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ Hheavy, Δ := Finset.sum_le_sum fun v _ => hΔ v
      _ = Hheavy.card * Δ := by simp
  -- Bound Klight.card ≤ (m - Hheavy.card) * (m * b * b - b + 1) using a maximal matching Mlight ⊆ Klight
  obtain ⟨Mlight, hMLsub, hMLdisj, hMLmax⟩ := exists_maximal_matching Klight
  have hML_le : Mlight.card ≤ m - Hheavy.card := by
    have := hsum_le_m Mlight hMLsub hMLdisj; omega
  have hML_K : Mlight ⊆ K := hMLsub.trans (Finset.filter_subset _ _)
  have hKlight_le : Klight.card ≤ Mlight.card * (m * b * b - b + 1) := by
    have hcov : Klight \ Mlight ⊆
        (Mlight.biUnion id).biUnion (fun u => (Klight \ Mlight).filter (fun B => u ∈ B)) := by
      intro B hB
      obtain ⟨hBL, hBnotM⟩ := Finset.mem_sdiff.mp hB
      obtain ⟨A, hAM, u, hu⟩ := hMLmax B hBL hBnotM
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_biUnion.mpr ⟨A, hAM, (Finset.mem_inter.mp hu).1⟩,
        Finset.mem_filter.mpr ⟨hB, (Finset.mem_inter.mp hu).2⟩⟩
    have hdeg_u : ∀ u ∈ Mlight.biUnion id, ((Klight \ Mlight).filter (fun B => u ∈ B)).card ≤ m * b - 1 := by
      intro u huU
      obtain ⟨A, hAM, huA⟩ := Finset.mem_biUnion.mp huU
      have hu_not_heavy : u ∉ Hheavy :=
        Finset.disjoint_left.mp (Finset.mem_filter.mp (hMLsub hAM)).2 huA
      have hdu_le : (K.filter (fun B => u ∈ B)).card ≤ m * b := by
        by_contra hgt; push Not at hgt
        exact hu_not_heavy (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hgt⟩)
      have hsub : (Klight \ Mlight).filter (fun B => u ∈ B) ⊆ (K.filter (fun B => u ∈ B)).erase A := by
        intro B hB
        obtain ⟨hBs, huB⟩ := Finset.mem_filter.mp hB
        obtain ⟨hBL, hBnotM⟩ := Finset.mem_sdiff.mp hBs
        exact Finset.mem_erase.mpr ⟨fun hEq => hBnotM (hEq ▸ hAM),
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hBL).1, huB⟩⟩
      have hmemA : A ∈ K.filter (fun B => u ∈ B) := Finset.mem_filter.mpr ⟨hML_K hAM, huA⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmemA] at hle
      omega
    have hsdiff_le : (Klight \ Mlight).card ≤ Mlight.card * b * (m * b - 1) := by
      have hU_le : (Mlight.biUnion id).card ≤ Mlight.card * b := by
        calc (Mlight.biUnion id).card ≤ ∑ A ∈ Mlight, A.card := Finset.card_biUnion_le
          _ ≤ ∑ _A ∈ Mlight, b := Finset.sum_le_sum fun A hA => hb A (hML_K hA)
          _ = Mlight.card * b := by simp
      calc (Klight \ Mlight).card
          ≤ ((Mlight.biUnion id).biUnion (fun u => (Klight \ Mlight).filter (fun B => u ∈ B))).card :=
            Finset.card_le_card hcov
        _ ≤ ∑ u ∈ Mlight.biUnion id, ((Klight \ Mlight).filter (fun B => u ∈ B)).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ Mlight.biUnion id, (m * b - 1) := Finset.sum_le_sum hdeg_u
        _ = (Mlight.biUnion id).card * (m * b - 1) := by simp
        _ ≤ (Mlight.card * b) * (m * b - 1) := Nat.mul_le_mul_right _ hU_le
    have hML_eq : Klight.card = Mlight.card + (Klight \ Mlight).card := by
      rw [Finset.card_sdiff_of_subset hMLsub]
      have := Finset.card_le_card hMLsub; omega
    have h1mb : 1 ≤ m * b := by nlinarith
    have hbm : b ≤ m * b * b := by nlinarith
    have halg : Mlight.card + Mlight.card * b * (m * b - 1) = Mlight.card * (m * b * b - b + 1) := by
      zify [h1mb, hbm]; ring
    omega
  have hKlight_le2 : Klight.card ≤ (m - Hheavy.card) * (m * b * b - b + 1) :=
    hKlight_le.trans (Nat.mul_le_mul_right _ hML_le)
  let M_max := max Δ (m * b * b - b + 1)
  have h1 : Kheavy.card ≤ Hheavy.card * M_max :=
    hKheavy_le.trans (Nat.mul_le_mul_left _ (le_max_left _ _))
  have h2 : Klight.card ≤ (m - Hheavy.card) * M_max :=
    hKlight_le2.trans (Nat.mul_le_mul_left _ (le_max_right _ _))
  have hsum_M : Hheavy.card * M_max + (m - Hheavy.card) * M_max = m * M_max := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hh_le_m]
  dsimp only [M_max] at h1 h2 hsum_M
  omega

/-- Generic exponential matching-peeling induction:
if every nonempty `K' ⊆ K` has a pairwise-disjoint matching `M ⊆ K'` satisfying
`D_num * (K' \ M).card ≤ D_den * K'.card`, then peeling `T` matchings reaches `K_T ⊆ K`
with `D_num ^ T * K_T.card ≤ D_den ^ T * K.card` and extends any `(n - T)`-coloring of `K_T`
to an `n`-coloring of `K`. -/
lemma peel_matchings_exp {n T D_num D_den : ℕ} (K : Finset (Finset (Fin n)))
    (hT_le : T ≤ n)
    (hstep : ∀ K' ⊆ K, K'.Nonempty →
      ∃ M ⊆ K', (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
        D_num * (K' \ M).card ≤ D_den * K'.card)
    (hbase : ∀ K' ⊆ K, D_num ^ T * K'.card ≤ D_den ^ T * K.card →
      ∃ c : K' → Fin (n - T), ∀ A B : K', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have hrec : ∀ (rem t : ℕ) (K' : Finset (Finset (Fin n))),
      t + rem = T → K' ⊆ K → D_num ^ t * K'.card ≤ D_den ^ t * K.card →
      ∃ c : K' → Fin (n - t), ∀ A B : K', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
    intro rem
    induction rem with
    | zero =>
      intro t K' ht hK'K hinv
      have htT : t = T := by omega
      subst htT
      exact hbase K' hK'K hinv
    | succ rem ih =>
      intro t K' ht hK'K hinv
      by_cases hK'emp : K' = ∅
      · subst hK'emp
        exact ⟨fun A => (Finset.notMem_empty A.1 A.2).elim, fun A => (Finset.notMem_empty A.1 A.2).elim⟩
      · obtain ⟨M, hMK', hMdisj, hshrink⟩ := hstep K' hK'K (Finset.nonempty_iff_ne_empty.mpr hK'emp)
        have hinv' : D_num ^ (t + 1) * (K' \ M).card ≤ D_den ^ (t + 1) * K.card := by
          calc D_num ^ (t + 1) * (K' \ M).card
              = D_num ^ t * (D_num * (K' \ M).card) := by rw [pow_succ]; ring
            _ ≤ D_num ^ t * (D_den * K'.card) := Nat.mul_le_mul_left _ hshrink
            _ = D_den * (D_num ^ t * K'.card) := by ring
            _ ≤ D_den * (D_den ^ t * K.card) := Nat.mul_le_mul_left _ hinv
            _ = D_den ^ (t + 1) * K.card := by rw [pow_succ]; ring
        have hcol' := ih (t + 1) (K' \ M) (by omega) (Finset.sdiff_subset.trans hK'K) hinv'
        have hpos : 1 ≤ n - t := by omega
        have hsub : n - t - 1 = n - (t + 1) := by omega
        rw [← hsub] at hcol'
        exact extend_coloring_by_matching_w7 hpos K' M hMK' hMdisj hcol'
  simpa using hrec T 0 K (by omega) (Finset.Subset.refl K) (by simp)

/-- Helper: from `theorem_w7_linear_matching_bound`, any nonempty `K' ⊆ K` with `K'.card ≤ m_cap * D`
(where `D ≥ max Δ (m_cap * b^2 - b + 1)`, `1 ≤ D`) has a matching `M ⊆ K'` with
`D * (K' \ M).card ≤ (D - 1) * K'.card`. -/
lemma w7_match_shrink_step {n b Δ m_cap D : ℕ} (K' : Finset (Finset (Fin n)))
    (hb : ∀ A ∈ K', A.card ≤ b) (hb_pos : 1 ≤ b)
    (hlin : ∀ A ∈ K', ∀ B ∈ K', A ≠ B → (A ∩ B).card ≤ 1)
    (hΔ : ∀ v : Fin n, (K'.filter (fun A => v ∈ A)).card ≤ Δ)
    (hD_pos : 1 ≤ D) (hΔ_le : Δ ≤ D) (hm_le : m_cap * b * b - b + 1 ≤ D)
    (hcard_le : K'.card ≤ m_cap * D) (hK'ne : K'.Nonempty) :
    ∃ M ⊆ K', (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
      D * (K' \ M).card ≤ (D - 1) * K'.card := by
  have hpos : 1 ≤ K'.card := Finset.card_pos.mpr hK'ne
  let q : ℕ := (K'.card - 1) / D
  by_cases hq0 : q = 0
  · obtain ⟨A0, hA0⟩ := hK'ne
    have hK'leD : K'.card ≤ D := by
      have hlt : K'.card - 1 < D := (Nat.div_eq_zero_iff_lt (by omega)).mp hq0
      omega
    refine ⟨{A0}, Finset.singleton_subset_iff.mpr hA0,
      fun A hA B hB hne => by
        simp only [Finset.mem_singleton] at hA hB; exact absurd (hA.trans hB.symm) hne, ?_⟩
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hA0), Finset.card_singleton]
    zify [hpos, hD_pos]; nlinarith
  · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have hq_lt_mcap : q < m_cap := by
      have h1 : K'.card - 1 < m_cap * D := by omega
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr h1
    have hq_mul_lt : q * D < K'.card := by
      have h1 : q * D ≤ K'.card - 1 := Nat.div_mul_le_self (K'.card - 1) D
      omega
    have hq_max_le : max Δ (q * b * b - b + 1) ≤ D := by
      refine max_le hΔ_le ?_
      have h1 : q * b * b ≤ m_cap * b * b :=
        Nat.mul_le_mul_right b (Nat.mul_le_mul_right b (le_of_lt hq_lt_mcap))
      omega
    have hex : ∃ M ⊆ K', M.card = q + 1 ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := by
      by_contra hno
      have hbd := theorem_w7_linear_matching_bound K' hb hb_pos hlin hΔ hq_pos hno
      have hbd2 : K'.card ≤ q * D := hbd.trans (Nat.mul_le_mul_left q hq_max_le)
      omega
    obtain ⟨M, hMK', hMcard, hMdisj⟩ := hex
    refine ⟨M, hMK', hMdisj, ?_⟩
    have hK'le : K'.card ≤ (q + 1) * D := by
      have h1 : K'.card - 1 < (q + 1) * D := by
        have := Nat.lt_div_mul_add (a := K'.card - 1) (show 0 < D by omega)
        change K'.card - 1 < q * D + D at this
        linarith
      omega
    have hMle : M.card ≤ K'.card := Finset.card_le_card hMK'
    rw [Finset.card_sdiff_of_subset hMK']
    zify [hMle, hD_pos] at hMcard hK'le ⊢
    nlinarith

/-- **THEOREM W7-MATCH-TRIVIAL (Exponential `W7-MATCH` Peeling + Trivial Finish, Uniform & Non-Uniform!)**:
For EVERY `r ≥ 2`, EVERY `b ≥ 1`, EVERY `T ≤ n`, and EVERY linear hypergraph `K` on `Fin n` with
`∀ A ∈ K, A.card ≤ b`, `∀ v, deg_K(v) ≤ Δ`, `1 ≤ D`, `Δ ≤ D`, `m_cap * b * b - b + 1 ≤ D`:
if `K.card ≤ m_cap * D` and `K.card * (D - 1) ^ T ≤ (n - T) * D ^ T`, then `K` is `n`-colorable!
(With ZERO `Δ` assumption (`Δ = (n - 1)/(r - 1)`), closes `5.02n` at `r = 5`, `10.9n` at `r = 6`, `331n` at `r = 10`!) -/
theorem theorem_w7_match_peel_trivial {n b Δ m_cap D T : ℕ} (K : Finset (Finset (Fin n)))
    (hb : ∀ A ∈ K, A.card ≤ b) (hb_pos : 1 ≤ b)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hΔ : ∀ v : Fin n, (K.filter (fun A => v ∈ A)).card ≤ Δ)
    (hD_pos : 1 ≤ D) (hΔ_le : Δ ≤ D) (hm_le : m_cap * b * b - b + 1 ≤ D)
    (hT_le : T ≤ n) (hcard_cap : K.card ≤ m_cap * D)
    (hexp : K.card * (D - 1) ^ T ≤ (n - T) * D ^ T) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  refine peel_matchings_exp (D_num := D) (D_den := D - 1) K hT_le ?_ ?_
  · intro K' hK'K hK'ne
    exact w7_match_shrink_step K' (fun A hA => hb A (hK'K hA)) hb_pos
      (fun A hA B hB hne => hlin A (hK'K hA) B (hK'K hB) hne)
      (fun v => (Finset.card_le_card (Finset.filter_subset_filter _ hK'K)).trans (hΔ v))
      hD_pos hΔ_le hm_le ((Finset.card_le_card hK'K).trans hcard_cap) hK'ne
  · intro K' _ hinv
    have hDpow : 0 < D ^ T := Nat.pow_pos (by omega)
    have hle : K'.card ≤ n - T := by
      have h1 : K'.card * D ^ T ≤ (n - T) * D ^ T := by
        calc K'.card * D ^ T = D ^ T * K'.card := by ring
          _ ≤ (D - 1) ^ T * K.card := hinv
          _ = K.card * (D - 1) ^ T := by ring
          _ ≤ (n - T) * D ^ T := hexp
      exact Nat.le_of_mul_le_mul_right h1 hDpow
    exact trivial_coloring_of_card_le K' hle

/- ## Section 4: Deterministic Caro-Wei Theorem & `S_2` Second-Moment Peeling (Zero `Delta` Cap!) -/

/-- Zero-`sqrt` Cauchy-Schwarz for positive reals: `(s.card)^2 ≤ (∑ a_i) * (∑ 1/a_i)`. -/
lemma sq_card_le_sum_mul_sum_inv {α : Type*} (s : Finset α) (a : α → ℝ)
    (hpos : ∀ i ∈ s, 0 < a i) :
    (s.card : ℝ) ^ 2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, (a i)⁻¹) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 / (a i * a j) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt (hpos i hi)) (le_of_lt (hpos j hj)))
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 / (a i * a j) =
      2 * ((∑ i ∈ s, a i) * (∑ j ∈ s, (a j)⁻¹) - (s.card : ℝ) ^ 2) := by
    have hterm : ∀ i ∈ s, ∀ j ∈ s,
        (a i - a j) ^ 2 / (a i * a j) = a i * (a j)⁻¹ + a j * (a i)⁻¹ - 2 := by
      intro i hi j hj
      have hai : a i ≠ 0 := ne_of_gt (hpos i hi)
      have haj : a j ≠ 0 := ne_of_gt (hpos j hj)
      field_simp [hai, haj]; ring
    have h1 : ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 / (a i * a j) =
        ∑ i ∈ s, ∑ j ∈ s, (a i * (a j)⁻¹ + a j * (a i)⁻¹ - 2) :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
    rw [h1]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

/-- Deterministic Caro-Wei theorem for block intersection graphs (by greedy min-degree deletion):
every family `K` contains a pairwise-disjoint matching `M ⊆ K` with
`∑ A ∈ K, (1 + interDeg(K, A))⁻¹ ≤ M.card`. -/
lemma caro_wei_sum {n : ℕ} (K : Finset (Finset (Fin n))) :
    ∃ M ⊆ K, (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
      ∑ A ∈ K, ((1 + ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card : ℕ) : ℝ)⁻¹ ≤ (M.card : ℝ) := by
  have hrec : ∀ (k : ℕ) (K : Finset (Finset (Fin n))), K.card = k →
      ∃ M ⊆ K, (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
        ∑ A ∈ K, ((1 + ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card : ℕ) : ℝ)⁻¹ ≤ (M.card : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro K hKcard
      by_cases hKemp : K = ∅
      · subst hKemp
        exact ⟨∅, Finset.Subset.refl _, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
      · have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr hKemp
        let dK : Finset (Fin n) → ℕ := fun A => ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card
        obtain ⟨A0, hA0K, hA0min⟩ := Finset.exists_min_image K dK hKne
        let N0 : Finset (Finset (Fin n)) :=
          insert A0 ((K.erase A0).filter (fun B => (A0 ∩ B).Nonempty))
        have hN0sub : N0 ⊆ K :=
          Finset.insert_subset hA0K ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
        have hA0_not_nbr : A0 ∉ (K.erase A0).filter (fun B => (A0 ∩ B).Nonempty) :=
          fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
        have hN0_card : N0.card = 1 + dK A0 := by
          rw [Finset.card_insert_of_notMem hA0_not_nbr]; change dK A0 + 1 = 1 + dK A0; omega
        let K' := K \ N0
        have hK'_lt : K'.card < k := by
          rw [Finset.card_sdiff_of_subset hN0sub]
          have hpos : 1 ≤ N0.card := Finset.card_pos.mpr ⟨A0, Finset.mem_insert_self _ _⟩
          have hle : N0.card ≤ K.card := Finset.card_le_card hN0sub
          omega
        obtain ⟨M', hM'sub, hM'disj, hM'sum⟩ := ih K'.card hK'_lt K' rfl
        have hM'K : M' ⊆ K := hM'sub.trans Finset.sdiff_subset
        have hA0_not_M' : A0 ∉ M' := fun h =>
          (Finset.mem_sdiff.mp (hM'sub h)).2 (Finset.mem_insert_self _ _)
        have hA0_disj_M' : ∀ B ∈ M', Disjoint A0 B := by
          intro B hBM'
          have hBK' := hM'sub hBM'
          have hBK : B ∈ K := (Finset.mem_sdiff.mp hBK').1
          have hBnotN0 : B ∉ N0 := (Finset.mem_sdiff.mp hBK').2
          have hBne : B ≠ A0 := fun h => hBnotN0 (h ▸ Finset.mem_insert_self _ _)
          by_contra hnd
          have hmeet : (A0 ∩ B).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hnd
          exact hBnotN0 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hBne, hBK⟩, hmeet⟩))
        refine ⟨insert A0 M', Finset.insert_subset hA0K hM'K, ?_, ?_⟩
        · intro X hX Y hY hXY
          rcases Finset.mem_insert.mp hX with rfl | hXM <;> rcases Finset.mem_insert.mp hY with rfl | hYM
          · exact absurd rfl hXY
          · exact hA0_disj_M' Y hYM
          · exact (hA0_disj_M' X hXM).symm
          · exact hM'disj X hXM Y hYM hXY
        · rw [Finset.card_insert_of_notMem hA0_not_M', Nat.cast_add, Nat.cast_one]
          have hsplit : ∑ A ∈ K, ((1 + dK A : ℕ) : ℝ)⁻¹ =
              ∑ A ∈ K', ((1 + dK A : ℕ) : ℝ)⁻¹ + ∑ A ∈ N0, ((1 + dK A : ℕ) : ℝ)⁻¹ :=
            (Finset.sum_sdiff hN0sub).symm
          change ∑ A ∈ K, ((1 + dK A : ℕ) : ℝ)⁻¹ ≤ (M'.card : ℝ) + 1
          rw [hsplit]
          have hN0_le1 : ∑ A ∈ N0, ((1 + dK A : ℕ) : ℝ)⁻¹ ≤ 1 := by
            have hpt : ∀ A ∈ N0, ((1 + dK A : ℕ) : ℝ)⁻¹ ≤ ((1 + dK A0 : ℕ) : ℝ)⁻¹ := by
              intro A hA
              have hle : 1 + dK A0 ≤ 1 + dK A := Nat.add_le_add_left (hA0min A (hN0sub hA)) 1
              have hpos : (0 : ℝ) < ((1 + dK A0 : ℕ) : ℝ) := by positivity
              exact (inv_le_inv₀ (by positivity) hpos).mpr (by exact_mod_cast hle)
            calc ∑ A ∈ N0, ((1 + dK A : ℕ) : ℝ)⁻¹
                ≤ ∑ _A ∈ N0, ((1 + dK A0 : ℕ) : ℝ)⁻¹ := Finset.sum_le_sum hpt
              _ = (N0.card : ℝ) * ((1 + dK A0 : ℕ) : ℝ)⁻¹ := by simp
              _ = ((1 + dK A0 : ℕ) : ℝ) * ((1 + dK A0 : ℕ) : ℝ)⁻¹ := by rw [hN0_card]
              _ = 1 := mul_inv_cancel₀ (by positivity)
          have hK'_le : ∑ A ∈ K', ((1 + dK A : ℕ) : ℝ)⁻¹ ≤ (M'.card : ℝ) := by
            have hpt : ∀ A ∈ K', ((1 + dK A : ℕ) : ℝ)⁻¹ ≤
                ((1 + ((K'.erase A).filter (fun B => (A ∩ B).Nonempty)).card : ℕ) : ℝ)⁻¹ := by
              intro A _
              have hsub : (K'.erase A).filter (fun B => (A ∩ B).Nonempty) ⊆
                  (K.erase A).filter (fun B => (A ∩ B).Nonempty) :=
                Finset.filter_subset_filter _ (Finset.erase_subset_erase A Finset.sdiff_subset)
              have hle : 1 + ((K'.erase A).filter (fun B => (A ∩ B).Nonempty)).card ≤ 1 + dK A :=
                Nat.add_le_add_left (Finset.card_le_card hsub) 1
              exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by exact_mod_cast hle)
            exact (Finset.sum_le_sum hpt).trans hM'sum
          linarith
  exact hrec K.card K rfl

/-- Sum of block intersection degrees is at most `∑ v, deg_K(v) * (deg_K(v) - 1)`. -/
lemma sum_interDeg_le_sum_deg_pairs {n : ℕ} (K : Finset (Finset (Fin n))) :
    ∑ A ∈ K, ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card ≤
      ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card * ((K.filter (fun A => v ∈ A)).card - 1) := by
  have hpt : ∀ A ∈ K, ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card ≤
      ∑ v ∈ A, ((K.filter (fun B => v ∈ B)).card - 1) := by
    intro A hAK
    have hcov : (K.erase A).filter (fun B => (A ∩ B).Nonempty) ⊆
        A.biUnion (fun v => (K.erase A).filter (fun B => v ∈ B)) := by
      intro B hB
      obtain ⟨hBe, v, hv⟩ := Finset.mem_filter.mp hB
      exact Finset.mem_biUnion.mpr ⟨v, (Finset.mem_inter.mp hv).1,
        Finset.mem_filter.mpr ⟨hBe, (Finset.mem_inter.mp hv).2⟩⟩
    calc ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card
        ≤ (A.biUnion (fun v => (K.erase A).filter (fun B => v ∈ B))).card := Finset.card_le_card hcov
      _ ≤ ∑ v ∈ A, ((K.erase A).filter (fun B => v ∈ B)).card := Finset.card_biUnion_le
      _ = ∑ v ∈ A, ((K.filter (fun B => v ∈ B)).card - 1) := Finset.sum_congr rfl fun v hv => by
            have hmem : A ∈ K.filter (fun B => v ∈ B) := Finset.mem_filter.mpr ⟨hAK, hv⟩
            have heq : (K.erase A).filter (fun B => v ∈ B) = (K.filter (fun B => v ∈ B)).erase A := by
              ext B; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
            rw [heq, Finset.card_erase_of_mem hmem]
  calc ∑ A ∈ K, ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card
      ≤ ∑ A ∈ K, ∑ v ∈ A, ((K.filter (fun B => v ∈ B)).card - 1) := Finset.sum_le_sum hpt
    _ = ∑ A ∈ K, ∑ v : Fin n, if v ∈ A then ((K.filter (fun B => v ∈ B)).card - 1) else 0 :=
          Finset.sum_congr rfl fun A _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ v : Fin n, ∑ A ∈ K, if v ∈ A then ((K.filter (fun B => v ∈ B)).card - 1) else 0 :=
          Finset.sum_comm
    _ = ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card * ((K.filter (fun A => v ∈ A)).card - 1) :=
          Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

/-- **Caro-Wei Second-Moment Matching Bound**:
Every family `K` contains a pairwise-disjoint matching `M ⊆ K` satisfying
`K.card ^ 2 ≤ M.card * (K.card + ∑ v, deg_K(v) * (deg_K(v) - 1))`. -/
theorem caro_wei_matching {n : ℕ} (K : Finset (Finset (Fin n))) :
    ∃ M ⊆ K, (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
      K.card ^ 2 ≤ M.card *
        (K.card + ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card * ((K.filter (fun A => v ∈ A)).card - 1)) := by
  obtain ⟨M, hMK, hMdisj, hMsum⟩ := caro_wei_sum K
  refine ⟨M, hMK, hMdisj, ?_⟩
  let a : Finset (Fin n) → ℝ := fun A => ((1 + ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card : ℕ) : ℝ)
  have hcs := sq_card_le_sum_mul_sum_inv K a (fun A _ => by dsimp only [a]; positivity)
  have hsum_a_nat : ∑ A ∈ K, (1 + ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card) ≤
      K.card + ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card * ((K.filter (fun A => v ∈ A)).card - 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    exact Nat.add_le_add_left (sum_interDeg_le_sum_deg_pairs K) K.card
  have hsum_a_real : ∑ A ∈ K, a A ≤
      ((K.card + ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card * ((K.filter (fun A => v ∈ A)).card - 1) : ℕ) : ℝ) := by
    have heq : ∑ A ∈ K, a A = ((∑ A ∈ K, (1 + ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card) : ℕ) : ℝ) := by
      simp [a]
    rw [heq]; exact_mod_cast hsum_a_nat
  have hsum_inv_nn : 0 ≤ ∑ A ∈ K, (a A)⁻¹ := Finset.sum_nonneg fun A _ => inv_nonneg.mpr (by dsimp only [a]; positivity)
  have hreal : ((K.card ^ 2 : ℕ) : ℝ) ≤
      ((M.card * (K.card + ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card * ((K.filter (fun A => v ∈ A)).card - 1)) : ℕ) : ℝ) := by
    push_cast
    calc (K.card : ℝ) ^ 2 ≤ (∑ A ∈ K, a A) * (∑ A ∈ K, (a A)⁻¹) := hcs
      _ ≤ ((K.card + ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card * ((K.filter (fun A => v ∈ A)).card - 1) : ℕ) : ℝ) * (M.card : ℝ) :=
            mul_le_mul hsum_a_real hMsum hsum_inv_nn (by positivity)
      _ = (M.card : ℝ) * _ := mul_comm _ _
      _ = _ := by push_cast; rfl
  exact_mod_cast hreal

/-- Generic `S_2` hyperbolic peeling induction (zero division, pure `ℕ`!):
peeling `T` Caro-Wei matchings reaches `K_T ⊆ K` with `K_T.card * (S₂ + T * K.card) ≤ K.card * S₂`. -/
lemma peel_caro_wei_S2 {n T : ℕ} (K : Finset (Finset (Fin n))) (hT_le : T ≤ n)
    (hbase : ∀ K' ⊆ K,
      K'.card * ((∑ v : Fin n, (K.filter (fun A => v ∈ A)).card * ((K.filter (fun A => v ∈ A)).card - 1)) + T * K.card) ≤
        K.card * (∑ v : Fin n, (K.filter (fun A => v ∈ A)).card * ((K.filter (fun A => v ∈ A)).card - 1)) →
      ∃ c : K' → Fin (n - T), ∀ A B : K', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let S₂ := ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card * ((K.filter (fun A => v ∈ A)).card - 1)
  have hrec : ∀ (rem t : ℕ) (K' : Finset (Finset (Fin n))),
      t + rem = T → K' ⊆ K → K'.card * (S₂ + t * K.card) ≤ K.card * S₂ →
      ∃ c : K' → Fin (n - t), ∀ A B : K', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
    intro rem
    induction rem with
    | zero =>
      intro t K' ht hK'K hinv
      have htT : t = T := by omega
      subst htT
      exact hbase K' hK'K hinv
    | succ rem ih =>
      intro t K' ht hK'K hinv
      by_cases hK'emp : K' = ∅
      · subst hK'emp
        exact ⟨fun A => (Finset.notMem_empty A.1 A.2).elim, fun A => (Finset.notMem_empty A.1 A.2).elim⟩
      · obtain ⟨M, hMK', hMdisj, hcw⟩ := caro_wei_matching K'
        have hS2_le : ∑ v : Fin n, (K'.filter (fun A => v ∈ A)).card * ((K'.filter (fun A => v ∈ A)).card - 1) ≤ S₂ := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hdv : (K'.filter (fun A => v ∈ A)).card ≤ (K.filter (fun A => v ∈ A)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ hK'K)
          exact Nat.mul_le_mul hdv (Nat.sub_le_sub_right hdv 1)
        have hcw' : K'.card ^ 2 ≤ M.card * (K'.card + S₂) :=
          hcw.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hS2_le _))
        have hMle : M.card ≤ K'.card := Finset.card_le_card hMK'
        have hstep : (K' \ M).card * (K'.card + S₂) ≤ K'.card * S₂ := by
          rw [Finset.card_sdiff_of_subset hMK']
          zify [hMle] at hcw' ⊢; nlinarith
        have hinv' : (K' \ M).card * (S₂ + (t + 1) * K.card) ≤ K.card * S₂ := by
          have hpos : 0 < K'.card + S₂ := by
            have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hK'emp); omega
          have hmul : (K' \ M).card * (S₂ + (t + 1) * K.card) * (K'.card + S₂) ≤
              K.card * S₂ * (K'.card + S₂) := by
            calc (K' \ M).card * (S₂ + (t + 1) * K.card) * (K'.card + S₂)
                = ((K' \ M).card * (K'.card + S₂)) * (S₂ + (t + 1) * K.card) := by ring
              _ ≤ (K'.card * S₂) * (S₂ + (t + 1) * K.card) := Nat.mul_le_mul_right _ hstep
              _ = S₂ * (K'.card * (S₂ + t * K.card)) + K'.card * K.card * S₂ := by ring
              _ ≤ S₂ * (K.card * S₂) + K'.card * K.card * S₂ :=
                    Nat.add_le_add_right (Nat.mul_le_mul_left S₂ hinv) _
              _ = K.card * S₂ * (K'.card + S₂) := by ring
          exact Nat.le_of_mul_le_mul_right hmul hpos
        have hcol' := ih (t + 1) (K' \ M) (by omega) (Finset.sdiff_subset.trans hK'K) hinv'
        have hpos : 1 ≤ n - t := by omega
        have hsub : n - t - 1 = n - (t + 1) := by omega
        rw [← hsub] at hcol'
        exact extend_coloring_by_matching_w7 hpos K' M hMK' hMdisj hcol'
  simpa using hrec T 0 K (by omega) (Finset.Subset.refl K) (by simp)

/-- **THEOREM W7-CARO-WEI-TRIVIAL (Unbounded-`Delta`, Uniform & Non-Uniform `S_2` Peeling)**:
For EVERY family `K` on `Fin n` (even non-uniform, even `r = 2`, ZERO `Δ` cap!) and ANY `T ≤ n`,
if `K.card * S₂ ≤ (n - T) * (S₂ + T * K.card)` (in particular whenever `S₂ ≤ T * (n - T)`,
e.g. `S₂ ≤ n^2 / 4` at `T = n / 2`!), where `S₂ = ∑ v, deg_K(v) * (deg_K(v) - 1)`,
then `K` is properly `n`-colorable! -/
theorem theorem_w7_caro_wei_S2_trivial {n T : ℕ} (K : Finset (Finset (Fin n)))
    (hn : 1 ≤ n) (hT_le : T ≤ n)
    (hS2 : K.card * (∑ v : Fin n, (K.filter (fun A => v ∈ A)).card * ((K.filter (fun A => v ∈ A)).card - 1)) ≤
      (n - T) * ((∑ v : Fin n, (K.filter (fun A => v ∈ A)).card * ((K.filter (fun A => v ∈ A)).card - 1)) + T * K.card)) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let S₂ := ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card * ((K.filter (fun A => v ∈ A)).card - 1)
  refine peel_caro_wei_S2 K hT_le ?_
  intro K' hK'K hinv
  by_cases hden : S₂ + T * K.card = 0
  · have hK0 : K'.card = 0 ∨ T = 0 ∨ K.card = 0 := by
      by_cases hT0 : T = 0
      · exact Or.inr (Or.inl hT0)
      · have hKc0 : K.card = 0 := by
          have : T * K.card = 0 := by omega
          exact (Nat.mul_eq_zero.mp this).resolve_left hT0
        exact Or.inr (Or.inr hKc0)
    rcases hK0 with h0 | hT0 | hKc0
    · exact trivial_coloring_of_card_le K' (by omega)
    · have hS2_0 : S₂ = 0 := by omega
      have hdisj : ∀ A ∈ K', ∀ B ∈ K', A ≠ B → Disjoint A B := by
        intro A hA B hB hne
        rw [Finset.disjoint_left]
        intro v hvA hvB
        have hge2 : 2 ≤ (K.filter (fun X => v ∈ X)).card := by
          have hsub : ({A, B} : Finset (Finset (Fin n))) ⊆ K.filter (fun X => v ∈ X) := by
            intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
            rcases hX with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hK'K hA, hvA⟩
            · exact Finset.mem_filter.mpr ⟨hK'K hB, hvB⟩
          have hp : ({A, B} : Finset (Finset (Fin n))).card = 2 := Finset.card_pair hne
          exact hp ▸ Finset.card_le_card hsub
        have hle_sum : (K.filter (fun X => v ∈ X)).card * ((K.filter (fun X => v ∈ X)).card - 1) ≤ S₂ :=
          Finset.single_le_sum (f := fun w : Fin n => (K.filter (fun X => w ∈ X)).card *
            ((K.filter (fun X => w ∈ X)).card - 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        have hpos : 2 ≤ (K.filter (fun X => v ∈ X)).card * ((K.filter (fun X => v ∈ X)).card - 1) := by
          have : 1 ≤ (K.filter (fun X => v ∈ X)).card - 1 := by omega
          nlinarith
        omega
      exact ⟨fun _ => ⟨0, by omega⟩, fun A B hAB hmeet _ =>
        Finset.not_disjoint_iff_nonempty_inter.mpr hmeet (hdisj A.1 A.2 B.1 B.2 (fun h => hAB (Subtype.ext h)))⟩
    · have : K'.card ≤ K.card := Finset.card_le_card hK'K
      exact trivial_coloring_of_card_le K' (by omega)
  · have hpos : 0 < S₂ + T * K.card := by omega
    have hle : K'.card ≤ n - T := Nat.le_of_mul_le_mul_right (hinv.trans hS2) hpos
    exact trivial_coloring_of_card_le K' hle


/- ## Section 5: Color-to-Saving Bridge & ZERO-`b_max`-Cap Non-Uniform Hybrid Theorems -/

lemma extend_coloring_by_subfamily_distinct {n : ℕ} (K B : Finset (Finset (Fin n)))
    (_hBK : B ⊆ K) (hBn : B.card ≤ n)
    (hcol : ∃ c : {A // A ∈ K \ B} → Fin (n - B.card),
      ∀ A X : {A // A ∈ K \ B}, A ≠ X → (A.val ∩ X.val).Nonempty → c A ≠ c X) :
    ∃ c : K → Fin n, ∀ A X : K, A ≠ X → (A.val ∩ X.val).Nonempty → c A ≠ c X := by
  obtain ⟨c', hc'⟩ := hcol
  let eB : {A // A ∈ B} ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let c : K → Fin n := fun A =>
    if hB : A.1 ∈ B then
      ⟨(n - B.card) + (eB ⟨A.1, hB⟩).1, by have := (eB ⟨A.1, hB⟩).isLt; omega⟩
    else
      ⟨(c' ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hB⟩⟩).1,
        by have := (c' ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hB⟩⟩).isLt; omega⟩
  refine ⟨c, fun A X hAX hmeet hcEq => ?_⟩
  have hAX_val : A.1 ≠ X.1 := fun h => hAX (Subtype.ext h)
  by_cases hAB : A.1 ∈ B
  · by_cases hXB : X.1 ∈ B
    · have hA : (c A).1 = (n - B.card) + (eB ⟨A.1, hAB⟩).1 := by simp only [c, dif_pos hAB]
      have hX : (c X).1 = (n - B.card) + (eB ⟨X.1, hXB⟩).1 := by simp only [c, dif_pos hXB]
      have hv := congrArg Fin.val hcEq
      have heq : eB ⟨A.1, hAB⟩ = eB ⟨X.1, hXB⟩ := Fin.ext (by omega)
      exact hAX_val (congrArg (fun z : {Z // Z ∈ B} => z.1) (eB.injective heq))
    · have hA : (c A).1 = (n - B.card) + (eB ⟨A.1, hAB⟩).1 := by simp only [c, dif_pos hAB]
      have hX : (c X).1 = (c' ⟨X.1, Finset.mem_sdiff.mpr ⟨X.2, hXB⟩⟩).1 := by simp only [c, dif_neg hXB]
      have hlt := (c' ⟨X.1, Finset.mem_sdiff.mpr ⟨X.2, hXB⟩⟩).isLt
      have hv := congrArg Fin.val hcEq; omega
  · by_cases hXB : X.1 ∈ B
    · have hA : (c A).1 = (c' ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hAB⟩⟩).1 := by simp only [c, dif_neg hAB]
      have hX : (c X).1 = (n - B.card) + (eB ⟨X.1, hXB⟩).1 := by simp only [c, dif_pos hXB]
      have hlt := (c' ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hAB⟩⟩).isLt
      have hv := congrArg Fin.val hcEq; omega
    · have hA : (c A).1 = (c' ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hAB⟩⟩).1 := by simp only [c, dif_neg hAB]
      have hX : (c X).1 = (c' ⟨X.1, Finset.mem_sdiff.mpr ⟨X.2, hXB⟩⟩).1 := by simp only [c, dif_neg hXB]
      have hv := congrArg Fin.val hcEq
      have hne' : (⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hAB⟩⟩ : {Z // Z ∈ K \ B}) ≠
          ⟨X.1, Finset.mem_sdiff.mpr ⟨X.2, hXB⟩⟩ :=
        fun h => hAX_val (congrArg (fun z : {Z // Z ∈ K \ B} => z.1) h)
      exact hc' _ _ hne' hmeet (Fin.ext (by omega))

/-- Universal Color-to-Saving Bridge: any proper `n`-coloring of `K` yields a disjoint
group packing `G'` whose saving strictly beats `∑ i, (R i).card` whenever `n < U.card + k`. -/
lemma saving_gt_of_n_coloring {n k : ℕ} (K U : Finset (Finset (Fin n)))
    (R : Fin k → Finset (Finset (Fin n)))
    (hKeq : K.card = U.card + k + ∑ i : Fin k, (R i).card)
    (hUk : n < U.card + k)
    (hcol : ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ G' : Finset (Finset (Finset (Fin n))),
      (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
      (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
      (∑ i : Fin k, (R i).card) < (G'.biUnion id).card - G'.card := by
  obtain ⟨c, hc⟩ := hcol
  let cls : Fin n → Finset (Finset (Fin n)) := fun col =>
    K.filter (fun A => ∃ hA : A ∈ K, c ⟨A, hA⟩ = col)
  have hcls_disj : ∀ col₁ col₂ : Fin n, col₁ ≠ col₂ → Disjoint (cls col₁) (cls col₂) := by
    intro col₁ col₂ hne
    rw [Finset.disjoint_left]
    intro A h1 h2
    obtain ⟨_, _, hc1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp h2
    exact hne (hc1.symm.trans hc2)
  let C₂ : Finset (Fin n) := Finset.univ.filter (fun col => 2 ≤ (cls col).card)
  let C₁ : Finset (Fin n) := Finset.univ.filter (fun col => (cls col).card = 1)
  let G' : Finset (Finset (Finset (Fin n))) := C₂.image cls
  have hcls_inj_C₂ : Set.InjOn cls (C₂ : Set (Fin n)) := by
    intro col₁ h1 col₂ h2 hEq
    have hpos : 0 < (cls col₁).card := by
      have := (Finset.mem_filter.mp h1).2; omega
    obtain ⟨A, hA1⟩ := Finset.card_pos.mp hpos
    have hA2 : A ∈ cls col₂ := hEq ▸ hA1
    obtain ⟨_, _, hc1⟩ := Finset.mem_filter.mp hA1
    obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp hA2
    exact hc1.symm.trans hc2
  have hG'_card : G'.card = C₂.card := Finset.card_image_of_injOn hcls_inj_C₂
  have hbiU_eq : G'.biUnion id = C₂.biUnion cls := by
    ext A; simp only [G', Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨g, ⟨col, hcol, rfl⟩, hAg⟩; exact ⟨col, hcol, hAg⟩
    · rintro ⟨col, hcol, hAg⟩; exact ⟨cls col, ⟨col, hcol, rfl⟩, hAg⟩
  have hbiU_card : (G'.biUnion id).card = ∑ col ∈ C₂, (cls col).card := by
    rw [hbiU_eq]
    exact Finset.card_biUnion (fun col₁ _ col₂ _ hne => hcls_disj col₁ col₂ hne)
  have hK_eq_uni : K = Finset.univ.biUnion cls := by
    ext A; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cls, Finset.mem_filter]
    constructor
    · intro hA; exact ⟨c ⟨A, hA⟩, hA, hA, rfl⟩
    · rintro ⟨_, hA, _, _⟩; exact hA
  have hK_sum : K.card = ∑ col : Fin n, (cls col).card := by
    rw [hK_eq_uni]
    exact Finset.card_biUnion (fun col₁ _ col₂ _ hne => hcls_disj col₁ col₂ hne)
  have hC12_disj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro col h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hC12_le : C₁.card + C₂.card ≤ n := by
    calc C₁.card + C₂.card = (C₁ ∪ C₂).card := (Finset.card_union_of_disjoint hC12_disj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hsum_split : ∑ col : Fin n, (cls col).card = C₁.card + ∑ col ∈ C₂, (cls col).card := by
    have hzero : ∀ col ∈ (Finset.univ : Finset (Fin n)), col ∉ C₁ ∪ C₂ → (cls col).card = 0 := by
      intro col _ hnot
      have hnot1 : (cls col).card ≠ 1 := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have hnot2 : ¬ 2 ≤ (cls col).card := fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      omega
    rw [← Finset.sum_subset (Finset.subset_univ (C₁ ∪ C₂)) hzero,
      Finset.sum_union hC12_disj]
    have hC1_sum : ∑ col ∈ C₁, (cls col).card = C₁.card := by
      calc ∑ col ∈ C₁, (cls col).card = ∑ _col ∈ C₁, 1 := Finset.sum_congr rfl fun col h => (Finset.mem_filter.mp h).2
        _ = C₁.card := by simp
    rw [hC1_sum]
  refine ⟨G', ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨col, hcol, rfl⟩ := Finset.mem_image.mp hg
    refine ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp hcol).2, fun A hA B hB hne => ?_⟩
    obtain ⟨hAK, _, hcA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBK, _, hcB⟩ := Finset.mem_filter.mp hB
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne_int
    have hmeet : (A ∩ B).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_int
    exact hc ⟨A, hAK⟩ ⟨B, hBK⟩ (fun h => hne (congrArg Subtype.val h)) hmeet (hcA.trans hcB.symm)
  · intro g₁ hg₁ g₂ hg₂ hne
    obtain ⟨col₁, _, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨col₂, _, rfl⟩ := Finset.mem_image.mp hg₂
    exact hcls_disj col₁ col₂ (fun h => hne (h ▸ rfl))
  · omega

/-- Color-parameterized exponential matching-peeling recursion (arbitrary color budget `numCol`). -/
lemma peel_matchings_exp_colors {n numCol D_num D_den T : ℕ} (K : Finset (Finset (Fin n)))
    (hT : T ≤ numCol)
    (hstep : ∀ K' ⊆ K, K'.Nonempty →
      ∃ M ⊆ K', (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧ D_num * (K' \ M).card ≤ D_den * K'.card)
    (hbase : ∀ K' ⊆ K, D_num ^ T * K'.card ≤ D_den ^ T * K.card →
      ∃ c : K' → Fin (numCol - T), ∀ A B : K', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ c : K → Fin numCol, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have hrec : ∀ (rem t : ℕ) (K' : Finset (Finset (Fin n))),
      t + rem = T → K' ⊆ K → D_num ^ t * K'.card ≤ D_den ^ t * K.card →
      ∃ c : K' → Fin (numCol - t), ∀ A B : K', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
    intro rem
    induction rem with
    | zero =>
      intro t K' ht hK'K hinv
      have htT : t = T := by omega
      subst htT
      exact hbase K' hK'K hinv
    | succ rem ih =>
      intro t K' ht hK'K hinv
      by_cases hK'ne : K'.Nonempty
      · obtain ⟨M, hMK', hMdisj, hshrink⟩ := hstep K' hK'K hK'ne
        have hinv' : D_num ^ (t + 1) * (K' \ M).card ≤ D_den ^ (t + 1) * K.card := by
          calc D_num ^ (t + 1) * (K' \ M).card
              = D_num ^ t * (D_num * (K' \ M).card) := by ring
            _ ≤ D_num ^ t * (D_den * K'.card) := Nat.mul_le_mul_left _ hshrink
            _ = D_den * (D_num ^ t * K'.card) := by ring
            _ ≤ D_den * (D_den ^ t * K.card) := Nat.mul_le_mul_left _ hinv
            _ = D_den ^ (t + 1) * K.card := by ring
        have hcol' := ih (t + 1) (K' \ M) (by omega) (Finset.sdiff_subset.trans hK'K) hinv'
        have hpos : 1 ≤ numCol - t := by omega
        have hsub : numCol - t - 1 = numCol - (t + 1) := by omega
        rw [← hsub] at hcol'
        exact extend_coloring_by_matching_w7 hpos K' M hMK' hMdisj hcol'
      · have hK'0 : K'.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hK'ne)
        exact trivial_coloring_of_card_le K' (by omega)
  simpa using hrec T 0 K (by omega) (Finset.Subset.refl K) (by simp)

/-- Color-parameterized deterministic Caro-Wei `S_2` peeling recursion. -/
lemma peel_caro_wei_S2_colors {n numCol T : ℕ} (K : Finset (Finset (Fin n)))
    (hT : T ≤ numCol)
    (hbase : ∀ K' ⊆ K,
      K'.card * ((∑ v : Fin n, (K.filter (fun A => v ∈ A)).card * ((K.filter (fun A => v ∈ A)).card - 1)) + T * K.card) ≤
        K.card * (∑ v : Fin n, (K.filter (fun A => v ∈ A)).card * ((K.filter (fun A => v ∈ A)).card - 1)) →
      ∃ c : K' → Fin (numCol - T), ∀ A B : K', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ c : K → Fin numCol, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let S₂ := ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card * ((K.filter (fun A => v ∈ A)).card - 1)
  have hrec : ∀ (rem t : ℕ) (K' : Finset (Finset (Fin n))),
      t + rem = T → K' ⊆ K → K'.card * (S₂ + t * K.card) ≤ K.card * S₂ →
      ∃ c : K' → Fin (numCol - t), ∀ A B : K', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
    intro rem
    induction rem with
    | zero =>
      intro t K' ht hK'K hinv
      have htT : t = T := by omega
      subst htT
      exact hbase K' hK'K hinv
    | succ rem ih =>
      intro t K' ht hK'K hinv
      by_cases hK'0 : K'.card = 0
      · exact trivial_coloring_of_card_le K' (by omega)
      · obtain ⟨M, hMK', hMdisj, hcw⟩ := caro_wei_matching K'
        have hS2_mono : (∑ v : Fin n, (K'.filter (fun A => v ∈ A)).card * ((K'.filter (fun A => v ∈ A)).card - 1)) ≤ S₂ := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hle : (K'.filter (fun A => v ∈ A)).card ≤ (K.filter (fun A => v ∈ A)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ hK'K)
          exact Nat.mul_le_mul hle (Nat.sub_le_sub_right hle 1)
        have hcw' : K'.card * K'.card ≤ M.card * (K'.card + S₂) := by
          simpa [sq] using hcw.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hS2_mono _))
        have hMle : M.card ≤ K'.card := Finset.card_le_card hMK'
        have hinv' : (K' \ M).card * (S₂ + (t + 1) * K.card) ≤ K.card * S₂ := by
          rw [Finset.card_sdiff_of_subset hMK']
          have h1 : (K'.card - M.card) * (K'.card + S₂) ≤ K'.card * S₂ := by
            zify [hMle] at hcw' ⊢; nlinarith
          have h2 : K'.card * (K'.card + S₂) ≤ (K'.card + S₂) * K.card := by
            rw [mul_comm (K'.card + S₂)]
            exact Nat.mul_le_mul_right _ (Finset.card_le_card hK'K)
          have h3 : (K'.card - M.card) * (S₂ + (t + 1) * K.card) * (K'.card + S₂) ≤
              K.card * S₂ * (K'.card + S₂) := by
            have hK'le : K'.card ≤ K.card := Finset.card_le_card hK'K
            zify [hMle] at hinv h1 h2 hK'le ⊢
            have hmul1 : ((K'.card : ℤ) - (M.card : ℤ)) * ((S₂ : ℤ) + ((t : ℤ) + 1) * (K.card : ℤ)) * ((K'.card : ℤ) + (S₂ : ℤ))
                = (((K'.card : ℤ) - (M.card : ℤ)) * ((K'.card : ℤ) + (S₂ : ℤ))) * ((S₂ : ℤ) + (t : ℤ) * (K.card : ℤ) + (K.card : ℤ)) := by ring
            have hnn_S2 : (0 : ℤ) ≤ (S₂ : ℤ) := Nat.cast_nonneg _
            have hnn_term : (0 : ℤ) ≤ (S₂ : ℤ) + (t : ℤ) * (K.card : ℤ) + (K.card : ℤ) := by
              have h1 : (0 : ℤ) ≤ (t : ℤ) * (K.card : ℤ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              have h2 : (0 : ℤ) ≤ (K.card : ℤ) := Nat.cast_nonneg _
              linarith
            have hstep1 : (((K'.card : ℤ) - (M.card : ℤ)) * ((K'.card : ℤ) + (S₂ : ℤ))) * ((S₂ : ℤ) + (t : ℤ) * (K.card : ℤ) + (K.card : ℤ))
                ≤ ((K'.card : ℤ) * (S₂ : ℤ)) * ((S₂ : ℤ) + (t : ℤ) * (K.card : ℤ) + (K.card : ℤ)) :=
              mul_le_mul_of_nonneg_right h1 hnn_term
            have hstep2 : ((K'.card : ℤ) * (S₂ : ℤ)) * ((S₂ : ℤ) + (t : ℤ) * (K.card : ℤ) + (K.card : ℤ))
                = (S₂ : ℤ) * ((K'.card : ℤ) * ((S₂ : ℤ) + (t : ℤ) * (K.card : ℤ))) + (K'.card : ℤ) * (S₂ : ℤ) * (K.card : ℤ) := by ring
            have hstep3 : (S₂ : ℤ) * ((K'.card : ℤ) * ((S₂ : ℤ) + (t : ℤ) * (K.card : ℤ)))
                ≤ (S₂ : ℤ) * ((K.card : ℤ) * (S₂ : ℤ)) :=
              mul_le_mul_of_nonneg_left hinv hnn_S2
            linarith
          exact Nat.le_of_mul_le_mul_right h3 (by omega)
        have hcol' := ih (t + 1) (K' \ M) (by omega) (Finset.sdiff_subset.trans hK'K) hinv'
        have hpos : 1 ≤ numCol - t := by omega
        have hsub : numCol - t - 1 = numCol - (t + 1) := by omega
        rw [← hsub] at hcol'
        exact extend_coloring_by_matching_w7 hpos K' M hMK' hMdisj hcol'
  simpa using hrec T 0 K (by omega) (Finset.Subset.refl K) (by simp [mul_comm])

/-- **THEOREM W7-QUAD-HYBRID (ZERO `b_max`-Cap Non-Uniform Quadratic EFL)**:
For any cutoff `b`, `Ksmall := K.filter (fun A => A.card ≤ b)` and `Kbig := K.filter (fun A => b < A.card)`. -/
theorem theorem_w7_quad_hybrid_big_blocks {n r b d₀ : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 2 ≤ r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hd₀_ge1 : 1 ≤ d₀) (hd₀_le : d₀ ≤ (n - 1) / (r - 1))
    (hbudget : b * (d₀ - 1) + ((n - 1) / (r - 1) - d₀) + (K.filter (fun A => b < A.card)).card < n)
    (hsum_small : ∑ A ∈ K.filter (fun A => A.card ≤ b), A.card < (d₀ / b + 2) * (d₀ + 1)) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let Kbig := K.filter (fun A => b < A.card)
  let Ksmall := K \ Kbig
  have hKsmall_eq : Ksmall = K.filter (fun A => A.card ≤ b) := by
    ext A; simp only [Ksmall, Kbig, Finset.mem_sdiff, Finset.mem_filter]; constructor
    · rintro ⟨hA, hnot⟩; exact ⟨hA, by by_contra hlt; exact hnot ⟨hA, by omega⟩⟩
    · rintro ⟨hA, hle⟩; exact ⟨hA, fun h => by have := h.2; omega⟩
  change b * (d₀ - 1) + ((n - 1) / (r - 1) - d₀) + Kbig.card < n at hbudget
  rw [← hKsmall_eq] at hsum_small
  have hbig_sub : Kbig ⊆ K := Finset.filter_subset _ _
  have hsmall_sub : Ksmall ⊆ K := Finset.sdiff_subset
  have hbig_le_n : Kbig.card ≤ n := by omega
  refine extend_coloring_by_subfamily_distinct K Kbig hbig_sub hbig_le_n ?_
  have hb_small : ∀ A ∈ Ksmall, A.card ≤ b := fun A hA => by
    have hA' : A ∈ K.filter (fun X => X.card ≤ b) := by rwa [← hKsmall_eq]
    exact (Finset.mem_filter.mp hA').2
  have hΔ_small : ∀ v : Fin n, (Ksmall.filter (fun A => v ∈ A)).card ≤ (n - 1) / (r - 1) := fun v =>
    (Nat.le_div_iff_mul_le (by omega)).mpr
      (vertex_deg_le_w7 Ksmall (fun A hA => hsize A (hsmall_sub hA))
        (fun A hA B hB hne => hlin A (hsmall_sub hA) B (hsmall_sub hB) hne) v)
  let S := (Finset.univ : Finset (Fin n)).filter (fun v => d₀ < (Ksmall.filter (fun A => v ∈ A)).card)
  have hS_mul : S.card * (d₀ + 1) ≤ ∑ A ∈ Ksmall, A.card := by
    rw [← sum_deg_eq_sum_card_w7 Ksmall]
    calc S.card * (d₀ + 1) = ∑ _v ∈ S, (d₀ + 1) := by simp
      _ ≤ ∑ v ∈ S, (Ksmall.filter (fun A => v ∈ A)).card := Finset.sum_le_sum fun v hv => by
            have := (Finset.mem_filter.mp hv).2; omega
      _ ≤ ∑ v : Fin n, (Ksmall.filter (fun A => v ∈ A)).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hS_lt : S.card < d₀ / b + 2 := by
    by_contra hge; push Not at hge
    have h1 : (d₀ / b + 2) * (d₀ + 1) ≤ S.card * (d₀ + 1) := Nat.mul_le_mul_right (d₀ + 1) hge
    exact absurd (h1.trans hS_mul) (not_le_of_gt hsum_small)
  have hS_bd : (S.card - 1) * b ≤ d₀ := by
    have h1 : S.card - 1 ≤ d₀ / b := Nat.sub_le_of_le_add (by linarith only [hS_lt])
    calc (S.card - 1) * b ≤ (d₀ / b) * b := Nat.mul_le_mul_right b h1
      _ ≤ d₀ := Nat.div_mul_le_self d₀ b
  have hrec : ∀ (t numCol : ℕ) (K' : Finset (Finset (Fin n))),
      K' ⊆ Ksmall → b * (d₀ - 1) + t < numCol →
      (∀ v : Fin n, (K'.filter (fun A => v ∈ A)).card ≤ d₀ + t) →
      ∃ c : K' → Fin numCol, ∀ A B : K', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
    intro t
    induction t with
    | zero =>
      intro numCol K' hK'S hlt hdeg'
      have hdeg0 : ∀ v : Fin n, (K'.filter (fun A => v ∈ A)).card ≤ d₀ := fun v => by simpa using hdeg' v
      have hinter_lt : ∀ A ∈ K', ((K'.erase A).filter (fun B => (A ∩ B).Nonempty)).card < numCol := by
        intro A hAK'
        have hcov : (K'.erase A).filter (fun B => (A ∩ B).Nonempty) ⊆
            A.biUnion (fun v => (K'.erase A).filter (fun B => v ∈ B)) := by
          intro B hB
          obtain ⟨hBe, v, hv⟩ := Finset.mem_filter.mp hB
          exact Finset.mem_biUnion.mpr ⟨v, (Finset.mem_inter.mp hv).1,
            Finset.mem_filter.mpr ⟨hBe, (Finset.mem_inter.mp hv).2⟩⟩
        have hdeg_out : ∀ v ∈ A, ((K'.erase A).filter (fun B => v ∈ B)).card ≤ d₀ - 1 := by
          intro v hvA
          have hmem : A ∈ K'.filter (fun B => v ∈ B) := Finset.mem_filter.mpr ⟨hAK', hvA⟩
          have heq : (K'.erase A).filter (fun B => v ∈ B) = (K'.filter (fun B => v ∈ B)).erase A := by
            ext B; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem hmem]
          have := hdeg0 v; omega
        have hle : ((K'.erase A).filter (fun B => (A ∩ B).Nonempty)).card ≤ b * (d₀ - 1) := by
          calc ((K'.erase A).filter (fun B => (A ∩ B).Nonempty)).card
              ≤ (A.biUnion (fun v => (K'.erase A).filter (fun B => v ∈ B))).card := Finset.card_le_card hcov
            _ ≤ ∑ v ∈ A, ((K'.erase A).filter (fun B => v ∈ B)).card := Finset.card_biUnion_le
            _ ≤ ∑ _v ∈ A, (d₀ - 1) := Finset.sum_le_sum hdeg_out
            _ = A.card * (d₀ - 1) := by simp
            _ ≤ b * (d₀ - 1) := Nat.mul_le_mul_right _ (hb_small A (hK'S hAK'))
        omega
      exact greedy_color_of_inter_deg_lt K' hinter_lt
    | succ t ih =>
      intro numCol K' hK'S hblt hdeg'
      let St := (Finset.univ : Finset (Fin n)).filter (fun v => d₀ < (K'.filter (fun A => v ∈ A)).card)
      have hSt_sub : St ⊆ S := by
        intro v hv
        have hgt := (Finset.mem_filter.mp hv).2
        have hle : (K'.filter (fun A => v ∈ A)).card ≤ (Ksmall.filter (fun A => v ∈ A)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hK'S)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, lt_of_lt_of_le hgt hle⟩
      have hSt_bd : ((∅ : Finset (Finset (Fin n))).card + St.card - 1) * b ≤ d₀ := by
        simp only [Finset.card_empty, zero_add]
        have hle : St.card - 1 ≤ S.card - 1 := Nat.sub_le_sub_right (Finset.card_le_card hSt_sub) 1
        exact (Nat.mul_le_mul_right b hle).trans hS_bd
      obtain ⟨M, hMK', _, _, hMdisj, hMcov⟩ := exists_matching_extending_covering K'
        (fun A hA => hb_small A (hK'S hA))
        (fun A hA B hB hne => hlin A (hsmall_sub (hK'S hA)) B (hsmall_sub (hK'S hB)) hne)
        ∅ (Finset.empty_subset _) (fun A hA => (Finset.notMem_empty A hA).elim)
        St d₀ (fun v hv => (Finset.mem_filter.mp hv).2) hSt_bd
      have hdeg'' : ∀ v : Fin n, ((K' \ M).filter (fun A => v ∈ A)).card ≤ d₀ + t := by
        intro v
        by_cases hvSt : v ∈ St
        · obtain ⟨A, hAM, hvA⟩ := hMcov v hvSt
          have hsub : (K' \ M).filter (fun B => v ∈ B) ⊆ (K'.filter (fun B => v ∈ B)).erase A := by
            intro B hB
            obtain ⟨hBsdiff, hvB⟩ := Finset.mem_filter.mp hB
            obtain ⟨hBK', hBnotM⟩ := Finset.mem_sdiff.mp hBsdiff
            exact Finset.mem_erase.mpr ⟨fun hEq => hBnotM (hEq ▸ hAM), Finset.mem_filter.mpr ⟨hBK', hvB⟩⟩
          have hmem : A ∈ K'.filter (fun B => v ∈ B) := Finset.mem_filter.mpr ⟨hMK' hAM, hvA⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hmem] at hle
          have := hdeg' v; omega
        · have hnot : ¬ d₀ < (K'.filter (fun A => v ∈ A)).card := fun h =>
            hvSt (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          have hle : ((K' \ M).filter (fun A => v ∈ A)).card ≤ (K'.filter (fun A => v ∈ A)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
          omega
      have hcol'' := ih (numCol - 1) (K' \ M) (Finset.sdiff_subset.trans hK'S) (by omega) hdeg''
      exact extend_coloring_by_matching_w7 (by omega) K' M hMK' hMdisj hcol''
  exact hrec ((n - 1) / (r - 1) - d₀) (n - Kbig.card) Ksmall (Finset.Subset.refl _)
    (by omega) (fun v => by have := hΔ_small v; omega)

/-- **NEW ZERO-`b_max`-Cap Hybrid `W7-MATCH` + `(C3)` Stop-A**:
Splits any non-uniform `K` into `Kbig := {A ∈ K | r < |A|}` and pure `r`-uniform `Ksmall := {A ∈ K | |A| = r}`,
spends `|Kbig|` colors on `Kbig`, peels `T` exponential `W7-MATCH` matchings from `Ksmall`, and finishes via `stopA_unif_of_C3`! -/
theorem theorem_w7_nonunif_hybrid_match_stopA {n r m_cap D T : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hD_pos : 1 ≤ D) (hΔ_le : (n - 1) / (r - 1) ≤ D) (hm_le : m_cap * r * r - r + 1 ≤ D)
    (hC3 : 2 * (r - 1) * ((K.filter (fun A => r < A.card)).card + T) + (r - 1) * (2 * r * r - 1) < (r - 2) * n)
    (hcard_cap : (K.filter (fun A => A.card = r)).card ≤ m_cap * D)
    (hexp : (K.filter (fun A => A.card = r)).card * (D - 1) ^ T ≤
      2 * (n - (K.filter (fun A => r < A.card)).card - T) * D ^ T) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let Kbig := K.filter (fun A => r < A.card)
  let Ksmall := K \ Kbig
  have hKsmall_eq : Ksmall = K.filter (fun A => A.card = r) := by
    ext A; simp only [Ksmall, Kbig, Finset.mem_sdiff, Finset.mem_filter]; constructor
    · rintro ⟨hA, hnot⟩; have := hsize A hA; exact ⟨hA, by by_contra hne; exact hnot ⟨hA, by omega⟩⟩
    · rintro ⟨hA, heq⟩; exact ⟨hA, fun h => by have := h.2; omega⟩
  change 2 * (r - 1) * (Kbig.card + T) + (r - 1) * (2 * r * r - 1) < (r - 2) * n at hC3
  rw [← hKsmall_eq] at hcard_cap hexp
  change Ksmall.card * (D - 1) ^ T ≤ 2 * (n - Kbig.card - T) * D ^ T at hexp
  have htot_le : Kbig.card + T ≤ n := by
    have h1 : 2 * (r - 1) * (Kbig.card + T) < (r - 2) * n := by
      have : 1 ≤ 2 * r * r := by nlinarith
      omega
    have h2 : (r - 2) * n ≤ 2 * (r - 1) * n := Nat.mul_le_mul_right n (by omega)
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 h2))
  refine extend_coloring_by_subfamily_distinct K Kbig (Finset.filter_subset _ _) (by omega) ?_
  have hunif : ∀ A ∈ Ksmall, A.card = r := fun A hA => by
    have hA' : A ∈ K.filter (fun X => X.card = r) := by rwa [← hKsmall_eq]
    exact (Finset.mem_filter.mp hA').2
  have hsmall_sub : Ksmall ⊆ K := Finset.sdiff_subset
  have hΔ : ∀ v : Fin n, (Ksmall.filter (fun A => v ∈ A)).card ≤ (n - 1) / (r - 1) := fun v =>
    (Nat.le_div_iff_mul_le (by omega)).mpr
      (vertex_deg_le_w7 Ksmall (fun A hA => hsize A (hsmall_sub hA))
        (fun A hA B hB hne => hlin A (hsmall_sub hA) B (hsmall_sub hB) hne) v)
  refine peel_matchings_exp_colors (numCol := n - Kbig.card) (D_num := D) (D_den := D - 1) (T := T) Ksmall (by omega) ?_ ?_
  · intro K' hK'S hK'ne
    exact w7_match_shrink_step K' (fun A hA => (hunif A (hK'S hA)).le) (by omega)
      (fun A hA B hB hne => hlin A (hsmall_sub (hK'S hA)) B (hsmall_sub (hK'S hB)) hne)
      (fun v => (Finset.card_le_card (Finset.filter_subset_filter _ hK'S)).trans (hΔ v))
      hD_pos hΔ_le hm_le ((Finset.card_le_card hK'S).trans hcard_cap) hK'ne
  · intro K' hK'S hinv
    have hpow_pos : 0 < D ^ T := Nat.pow_pos (by omega)
    have hK'_le : K'.card ≤ 2 * (n - Kbig.card - T) := by
      have h1 : K'.card * D ^ T ≤ 2 * (n - Kbig.card - T) * D ^ T := by
        calc K'.card * D ^ T = D ^ T * K'.card := by ring
          _ ≤ (D - 1) ^ T * Ksmall.card := hinv
          _ = Ksmall.card * (D - 1) ^ T := by ring
          _ ≤ 2 * (n - Kbig.card - T) * D ^ T := hexp
      exact Nat.le_of_mul_le_mul_right h1 hpow_pos
    have hsub : n - Kbig.card - T = n - (Kbig.card + T) := Nat.sub_sub n Kbig.card T
    rw [hsub] at hK'_le ⊢
    exact E19Wave7Spec.stopA_unif_of_C3 K' hr (fun A hA => hunif A (hK'S hA))
      (fun A hA B hB hne => hlin A (hsmall_sub (hK'S hA)) B (hsmall_sub (hK'S hB)) hne)
      hC3 (le_refl (Kbig.card + T)) hK'_le

/-- **NEW ZERO-`b_max`-Cap Hybrid Fixed-`s` Matching + `(C3)` Stop-A**. -/
theorem theorem_w7_nonunif_hybrid_match_stopA_s {n r s T : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hs : 3 ≤ s)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hC3 : 2 * (r - 1) * ((K.filter (fun A => r < A.card)).card + T) + (r - 1) * (2 * r * r - 1) < (r - 2) * n)
    (hcap : (s - 1) * max ((n - 1) / (r - 1)) ((s - 1) * r * r - r + 1) ≤
      2 * (n - (K.filter (fun A => r < A.card)).card - T))
    (hcard : (K.filter (fun A => A.card = r)).card ≤
      2 * (n - (K.filter (fun A => r < A.card)).card - T) + s * T) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let Kbig := K.filter (fun A => r < A.card)
  let Ksmall := K \ Kbig
  have hKsmall_eq : Ksmall = K.filter (fun A => A.card = r) := by
    ext A; simp only [Ksmall, Kbig, Finset.mem_sdiff, Finset.mem_filter]; constructor
    · rintro ⟨hA, hnot⟩; have := hsize A hA; exact ⟨hA, by by_contra hne; exact hnot ⟨hA, by omega⟩⟩
    · rintro ⟨hA, heq⟩; exact ⟨hA, fun h => by have := h.2; omega⟩
  change 2 * (r - 1) * (Kbig.card + T) + (r - 1) * (2 * r * r - 1) < (r - 2) * n at hC3
  change (s - 1) * max ((n - 1) / (r - 1)) ((s - 1) * r * r - r + 1) ≤ 2 * (n - Kbig.card - T) at hcap
  rw [← hKsmall_eq] at hcard
  change Ksmall.card ≤ 2 * (n - Kbig.card - T) + s * T at hcard
  have htot_le : Kbig.card + T ≤ n := by
    have h1 : 2 * (r - 1) * (Kbig.card + T) < (r - 2) * n := by
      have : 1 ≤ 2 * r * r := by nlinarith
      omega
    have h2 : (r - 2) * n ≤ 2 * (r - 1) * n := Nat.mul_le_mul_right n (by omega)
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 h2))
  refine extend_coloring_by_subfamily_distinct K Kbig (Finset.filter_subset _ _) (by omega) ?_
  have hunif : ∀ A ∈ Ksmall, A.card = r := fun A hA => by
    have hA' : A ∈ K.filter (fun X => X.card = r) := by rwa [← hKsmall_eq]
    exact (Finset.mem_filter.mp hA').2
  have hsmall_sub : Ksmall ⊆ K := Finset.sdiff_subset
  have hrec : ∀ (rem t : ℕ) (K' : Finset (Finset (Fin n))),
      t + rem = T → K' ⊆ Ksmall → K'.card ≤ 2 * (n - Kbig.card - T) + s * rem →
      ∃ c : K' → Fin (n - Kbig.card - t), ∀ A B : K', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
    intro rem
    induction rem with
    | zero =>
      intro t K' ht hK'S hle
      have htT : t = T := by omega
      rw [htT]
      have hsub : n - Kbig.card - T = n - (Kbig.card + T) := Nat.sub_sub n Kbig.card T
      rw [hsub]
      exact E19Wave7Spec.stopA_unif_of_C3 K' hr (fun A hA => hunif A (hK'S hA))
        (fun A hA B hB hne => hlin A (hsmall_sub (hK'S hA)) B (hsmall_sub (hK'S hB)) hne)
        hC3 (le_refl (Kbig.card + T)) (by rw [← hsub]; simpa using hle)
    | succ rem ih =>
      intro t K' ht hK'S hle
      by_cases hbase : K'.card ≤ 2 * (n - Kbig.card - t)
      · have hsub : n - Kbig.card - t = n - (Kbig.card + t) := Nat.sub_sub n Kbig.card t
        rw [hsub] at hbase ⊢
        exact E19Wave7Spec.stopA_unif_of_C3 K' hr (fun A hA => hunif A (hK'S hA))
          (fun A hA B hB hne => hlin A (hsmall_sub (hK'S hA)) B (hsmall_sub (hK'S hB)) hne)
          hC3 (by omega) hbase
      · have hgt : 2 * (n - Kbig.card - T) < K'.card := by omega
        have hΔ' : ∀ v : Fin n, (K'.filter (fun A => v ∈ A)).card ≤ (n - 1) / (r - 1) := fun v =>
          (Nat.le_div_iff_mul_le (by omega)).mpr
            (vertex_deg_le_w7 K' (fun A hA => (hunif A (hK'S hA)).ge)
              (fun A hA B hB hne => hlin A (hsmall_sub (hK'S hA)) B (hsmall_sub (hK'S hB)) hne) v)
        have hex : ∃ M ⊆ K', M.card = s ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := by
          by_contra hno
          have hno' : ¬ ∃ M ⊆ K', M.card = (s - 1) + 1 ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := by
            simpa [Nat.sub_add_cancel (show 1 ≤ s by omega)] using hno
          have hbd := theorem_w7_linear_matching_bound K'
            (fun A hA => (hunif A (hK'S hA)).le) (by omega)
            (fun A hA B hB hne => hlin A (hsmall_sub (hK'S hA)) B (hsmall_sub (hK'S hB)) hne)
            hΔ' (by omega) hno'
          omega
        obtain ⟨M, hMK', hMs, hMdisj⟩ := hex
        have hK''_le : (K' \ M).card ≤ 2 * (n - Kbig.card - T) + s * rem := by
          rw [Finset.card_sdiff_of_subset hMK', hMs]
          have : s * (rem + 1) = s * rem + s := by ring
          omega
        have hcol'' := ih (t + 1) (K' \ M) (by omega) (Finset.sdiff_subset.trans hK'S) hK''_le
        have hpos : 1 ≤ n - Kbig.card - t := by omega
        have hsub : n - Kbig.card - t - 1 = n - Kbig.card - (t + 1) := by omega
        rw [← hsub] at hcol''
        exact extend_coloring_by_matching_w7 hpos K' M hMK' hMdisj hcol''
  have h0 := hrec T 0 Ksmall (by omega) (Finset.Subset.refl Ksmall) hcard
  rwa [Nat.sub_zero] at h0

/-- **NEW ZERO-`b_max`-Cap Hybrid Caro-Wei `S_2` + `(C3)` Stop-A**. -/
theorem theorem_w7_nonunif_hybrid_caro_wei_stopA {n r T : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hC3 : 2 * (r - 1) * ((K.filter (fun A => r < A.card)).card + T) + (r - 1) * (2 * r * r - 1) < (r - 2) * n)
    (hS2 : (K.filter (fun A => A.card = r)).card *
        (∑ v : Fin n, ((K.filter (fun A => A.card = r)).filter (fun A => v ∈ A)).card *
          (((K.filter (fun A => A.card = r)).filter (fun A => v ∈ A)).card - 1)) ≤
      2 * (n - (K.filter (fun A => r < A.card)).card - T) *
        ((∑ v : Fin n, ((K.filter (fun A => A.card = r)).filter (fun A => v ∈ A)).card *
          (((K.filter (fun A => A.card = r)).filter (fun A => v ∈ A)).card - 1)) +
          T * (K.filter (fun A => A.card = r)).card)) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let Kbig := K.filter (fun A => r < A.card)
  let Ksmall := K \ Kbig
  have hKsmall_eq : Ksmall = K.filter (fun A => A.card = r) := by
    ext A; simp only [Ksmall, Kbig, Finset.mem_sdiff, Finset.mem_filter]; constructor
    · rintro ⟨hA, hnot⟩; have := hsize A hA; exact ⟨hA, by by_contra hne; exact hnot ⟨hA, by omega⟩⟩
    · rintro ⟨hA, heq⟩; exact ⟨hA, fun h => by have := h.2; omega⟩
  change 2 * (r - 1) * (Kbig.card + T) + (r - 1) * (2 * r * r - 1) < (r - 2) * n at hC3
  rw [← hKsmall_eq] at hS2
  let S₂ := ∑ v : Fin n, (Ksmall.filter (fun A => v ∈ A)).card * ((Ksmall.filter (fun A => v ∈ A)).card - 1)
  change Ksmall.card * S₂ ≤ 2 * (n - Kbig.card - T) * (S₂ + T * Ksmall.card) at hS2
  have htot_le : Kbig.card + T ≤ n := by
    have h1 : 2 * (r - 1) * (Kbig.card + T) < (r - 2) * n := by
      have : 1 ≤ 2 * r * r := by nlinarith
      omega
    have h2 : (r - 2) * n ≤ 2 * (r - 1) * n := Nat.mul_le_mul_right n (by omega)
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 h2))
  refine extend_coloring_by_subfamily_distinct K Kbig (Finset.filter_subset _ _) (by omega) ?_
  have hunif : ∀ A ∈ Ksmall, A.card = r := fun A hA => by
    have hA' : A ∈ K.filter (fun X => X.card = r) := by rwa [← hKsmall_eq]
    exact (Finset.mem_filter.mp hA').2
  have hsmall_sub : Ksmall ⊆ K := Finset.sdiff_subset
  refine peel_caro_wei_S2_colors (numCol := n - Kbig.card) (T := T) Ksmall (by omega) ?_
  intro K' hK'S hinv
  by_cases hden : S₂ + T * Ksmall.card = 0
  · by_cases hK0 : Ksmall.card = 0
    · have : K'.card ≤ Ksmall.card := Finset.card_le_card hK'S
      exact trivial_coloring_of_card_le K' (by omega)
    · have hS2_0 : S₂ = 0 := by omega
      have hdisj : ∀ A ∈ K', ∀ B ∈ K', A ≠ B → Disjoint A B := by
        intro A hA B hB hne
        rw [Finset.disjoint_left]
        intro v hvA hvB
        have hge2 : 2 ≤ (Ksmall.filter (fun X => v ∈ X)).card := by
          have hsub : ({A, B} : Finset (Finset (Fin n))) ⊆ Ksmall.filter (fun X => v ∈ X) := by
            intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
            rcases hX with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hK'S hA, hvA⟩
            · exact Finset.mem_filter.mpr ⟨hK'S hB, hvB⟩
          have hp : ({A, B} : Finset (Finset (Fin n))).card = 2 := Finset.card_pair hne
          exact hp ▸ Finset.card_le_card hsub
        have hle_sum : (Ksmall.filter (fun X => v ∈ X)).card * ((Ksmall.filter (fun X => v ∈ X)).card - 1) ≤ S₂ :=
          Finset.single_le_sum (f := fun w : Fin n => (Ksmall.filter (fun X => w ∈ X)).card *
            ((Ksmall.filter (fun X => w ∈ X)).card - 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        have hpos : 2 ≤ (Ksmall.filter (fun X => v ∈ X)).card * ((Ksmall.filter (fun X => v ∈ X)).card - 1) := by
          have : 1 ≤ (Ksmall.filter (fun X => v ∈ X)).card - 1 := by omega
          nlinarith
        omega
      have hrem_pos : 1 ≤ n - Kbig.card - T := by
        have h1 : 2 * (r - 1) * (Kbig.card + T) < (r - 2) * n := by
          have : 1 ≤ 2 * r * r := by nlinarith
          omega
        have h2 : (r - 2) * n ≤ 2 * (r - 1) * n := Nat.mul_le_mul_right n (by omega)
        have hlt : Kbig.card + T < n := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 h2)
        omega
      exact ⟨fun _ => ⟨0, by omega⟩, fun A B hAB hmeet _ =>
        Finset.not_disjoint_iff_nonempty_inter.mpr hmeet (hdisj A.1 A.2 B.1 B.2 (fun h => hAB (Subtype.ext h)))⟩
  · have hpos : 0 < S₂ + T * Ksmall.card := by omega
    have hK'_le : K'.card ≤ 2 * (n - Kbig.card - T) := Nat.le_of_mul_le_mul_right (hinv.trans hS2) hpos
    have hsub : n - Kbig.card - T = n - (Kbig.card + T) := Nat.sub_sub n Kbig.card T
    rw [hsub] at hK'_le ⊢
    exact E19Wave7Spec.stopA_unif_of_C3 K' hr (fun A hA => hunif A (hK'S hA))
      (fun A hA B hB hne => hlin A (hsmall_sub (hK'S hA)) B (hsmall_sub (hK'S hB)) hne)
      hC3 (le_refl (Kbig.card + T)) hK'_le

end E19Wave7

namespace E19Wave8Sorted

open Finset E19Wave5
open scoped Classical

private lemma exists_monotone_equiv_fin_s {α : Type*} :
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

lemma one_move_decreasing_color_or_stall_s {n : ℕ} (K H0 : Finset (Finset (Fin n)))
    (hH0K : H0 ⊆ K)
    (hcol0 : ∃ c : H0 → Fin n, ∀ A B : H0, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    (∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) ∨
    (∃ (H' : Finset (Finset (Fin n))) (c : H' → Fin n) (T : Finset (Fin n)),
      H0 ⊆ H' ∧ H' ⊆ K ∧ T ∈ K \ H' ∧
      (∀ E ∈ H' \ H0, T.card ≤ E.card) ∧
      (∀ A B : H', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) ∧
      (∀ α : Fin n, ∃ B : H', c B = α ∧ (T ∩ B.1).Nonempty) ∧
      (∀ (α : Fin n) (B : H'), c B = α → (T ∩ B.1).Nonempty →
        (∀ E : H', c E = α → (T ∩ E.1).Nonempty → E = B) →
        ∀ γ : Fin n, ∃ E : H', c E = γ ∧ (B.1 ∩ E.1).Nonempty)) := by
  have hrec : ∀ rem : ℕ, ∀ (H' : Finset (Finset (Fin n))),
      H0 ⊆ H' → H' ⊆ K → (K \ H').card = rem →
      (∀ E ∈ H' \ H0, ∀ F ∈ K \ H', F.card ≤ E.card) →
      (∃ c : H' → Fin n, ∀ A B : H', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) →
      (∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) ∨
      (∃ (H'' : Finset (Finset (Fin n))) (c : H'' → Fin n) (T : Finset (Fin n)),
        H0 ⊆ H'' ∧ H'' ⊆ K ∧ T ∈ K \ H'' ∧
        (∀ E ∈ H'' \ H0, T.card ≤ E.card) ∧
        (∀ A B : H'', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) ∧
        (∀ α : Fin n, ∃ B : H'', c B = α ∧ (T ∩ B.1).Nonempty) ∧
        (∀ (α : Fin n) (B : H''), c B = α → (T ∩ B.1).Nonempty →
          (∀ E : H'', c E = α → (T ∩ E.1).Nonempty → E = B) →
          ∀ γ : Fin n, ∃ E : H'', c E = γ ∧ (B.1 ∩ E.1).Nonempty)) := by
    intro rem
    induction rem with
    | zero =>
      intro H' _ hH'K hrem _ hcol
      have heq : H' = K := by
        have hsd : K \ H' = ∅ := card_eq_zero.mp hrem
        exact Subset.antisymm hH'K (sdiff_eq_empty_iff_subset.mp hsd)
      subst heq; left; exact hcol
    | succ rem ih =>
      intro H' hH0H' hH'K hrem hord hcol
      obtain ⟨c, hc⟩ := hcol
      have hne : (K \ H').Nonempty := card_pos.mp (by omega)
      obtain ⟨T, hTsdiff, hTmax⟩ := exists_max_image (K \ H') Finset.card hne
      have hTK : T ∈ K := (mem_sdiff.mp hTsdiff).1
      have hTnot : T ∉ H' := (mem_sdiff.mp hTsdiff).2
      have hH1_sub : insert T H' ⊆ K := insert_subset hTK hH'K
      have hH0_H1 : H0 ⊆ insert T H' := hH0H'.trans (subset_insert T H')
      have hrem1 : (K \ insert T H').card = rem := by
        have h1 : K \ insert T H' = (K \ H').erase T := by
          ext X; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
        rw [h1, card_erase_of_mem hTsdiff, hrem]; omega
      have hord1 : ∀ E ∈ insert T H' \ H0, ∀ F ∈ K \ insert T H', F.card ≤ E.card := by
        intro E hE F hF
        have hFsdiff : F ∈ K \ H' := mem_sdiff.mpr ⟨(mem_sdiff.mp hF).1, fun h => (mem_sdiff.mp hF).2 (mem_insert_of_mem h)⟩
        rcases mem_insert.mp (mem_sdiff.mp hE).1 with rfl | hEH'
        · exact hTmax F hFsdiff
        · exact hord E (mem_sdiff.mpr ⟨hEH', (mem_sdiff.mp hE).2⟩) F hFsdiff
      by_cases h0 : ∃ α : Fin n, ∀ B : H', c B = α → ¬ (T ∩ B.1).Nonempty
      · obtain ⟨α, hα⟩ := h0
        refine ih (insert T H') hH0_H1 hH1_sub hrem1 hord1 ?_
        refine ⟨fun A => if h : A.1 = T then α else c ⟨A.1, (mem_insert.mp A.2).resolve_left h⟩, ?_⟩
        intro A B hAB hmeet heq
        by_cases hAT : A.1 = T <;> by_cases hBT : B.1 = T
        · exact hAB (Subtype.ext (hAT.trans hBT.symm))
        · simp only [dif_pos hAT, dif_neg hBT] at heq
          have hmeet' : (T ∩ B.1).Nonempty := by simpa only [hAT] using hmeet
          exact hα ⟨B.1, (mem_insert.mp B.2).resolve_left hBT⟩ heq.symm hmeet'
        · simp only [dif_neg hAT, dif_pos hBT] at heq
          have hmeet' : (T ∩ A.1).Nonempty := by rw [inter_comm]; simpa only [hBT] using hmeet
          exact hα ⟨A.1, (mem_insert.mp A.2).resolve_left hAT⟩ heq hmeet'
        · simp only [dif_neg hAT, dif_neg hBT] at heq
          exact hc ⟨A.1, (mem_insert.mp A.2).resolve_left hAT⟩ ⟨B.1, (mem_insert.mp B.2).resolve_left hBT⟩
            (fun h => hAB (Subtype.ext (congrArg (fun x : {X // X ∈ H'} => x.1) h))) hmeet heq
      · by_cases h1 : ∃ (α : Fin n) (B : H'), c B = α ∧ (T ∩ B.1).Nonempty ∧
            (∀ E : H', c E = α → (T ∩ E.1).Nonempty → E = B) ∧
            ∃ γ : Fin n, ∀ E : H', c E = γ → ¬ (B.1 ∩ E.1).Nonempty
        · obtain ⟨α, B, hBα, hBT, hBuniq, γ, hγ⟩ := h1
          have hαγ : α ≠ γ := by
            intro h; subst h
            obtain ⟨x, hx⟩ := hBT
            exact hγ B hBα ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).2⟩⟩
          refine ih (insert T H') hH0_H1 hH1_sub hrem1 hord1 ?_
          refine ⟨fun A => if hA : A.1 = T then α
            else if hB : A.1 = B.1 then γ
            else c ⟨A.1, (mem_insert.mp A.2).resolve_left hA⟩, ?_⟩
          intro A X hAX hmeet heq
          by_cases hAT : A.1 = T <;> by_cases hXT : X.1 = T
          · exact hAX (Subtype.ext (hAT.trans hXT.symm))
          · by_cases hXB : X.1 = B.1
            · simp only [dif_pos hAT, dif_neg hXT, dif_pos hXB] at heq; exact hαγ heq
            · simp only [dif_pos hAT, dif_neg hXT, dif_neg hXB] at heq
              have hmeet' : (T ∩ X.1).Nonempty := by simpa only [hAT] using hmeet
              have hEq := hBuniq ⟨X.1, (mem_insert.mp X.2).resolve_left hXT⟩ heq.symm hmeet'
              exact hXB (congrArg Subtype.val hEq)
          · by_cases hAB : A.1 = B.1
            · simp only [dif_neg hAT, dif_pos hAB, dif_pos hXT] at heq; exact hαγ heq.symm
            · simp only [dif_neg hAT, dif_neg hAB, dif_pos hXT] at heq
              have hmeet' : (T ∩ A.1).Nonempty := by rw [inter_comm]; simpa only [hXT] using hmeet
              have hEq := hBuniq ⟨A.1, (mem_insert.mp A.2).resolve_left hAT⟩ heq hmeet'
              exact hAB (congrArg Subtype.val hEq)
          · by_cases hAB : A.1 = B.1 <;> by_cases hXB : X.1 = B.1
            · exact hAX (Subtype.ext (hAB.trans hXB.symm))
            · simp only [dif_neg hAT, dif_pos hAB, dif_neg hXT, dif_neg hXB] at heq
              have hmeet' : (B.1 ∩ X.1).Nonempty := by simpa only [hAB] using hmeet
              exact hγ ⟨X.1, (mem_insert.mp X.2).resolve_left hXT⟩ heq.symm hmeet'
            · simp only [dif_neg hAT, dif_neg hAB, dif_neg hXT, dif_pos hXB] at heq
              have hmeet' : (B.1 ∩ A.1).Nonempty := by rw [inter_comm]; simpa only [hXB] using hmeet
              exact hγ ⟨A.1, (mem_insert.mp A.2).resolve_left hAT⟩ heq hmeet'
            · simp only [dif_neg hAT, dif_neg hAB, dif_neg hXT, dif_neg hXB] at heq
              exact hc ⟨A.1, (mem_insert.mp A.2).resolve_left hAT⟩ ⟨X.1, (mem_insert.mp X.2).resolve_left hXT⟩
                (fun h => hAX (Subtype.ext (congrArg (fun x : {X // X ∈ H'} => x.1) h))) hmeet heq
        · right
          refine ⟨H', c, T, hH0H', hH'K, hTsdiff, fun E hE => hord E hE T hTsdiff, hc, ?_, ?_⟩
          · intro α; by_contra hno; push Not at hno
            exact h0 ⟨α, fun B hB hne_inter => Finset.Nonempty.ne_empty hne_inter (hno B hB)⟩
          · intro α B hBα hBT hBuniq γ; by_contra hno; push Not at hno
            exact h1 ⟨α, B, hBα, hBT, hBuniq, γ, fun E hE hne_inter => Finset.Nonempty.ne_empty hne_inter (hno E hE)⟩
  exact hrec (K \ H0).card H0 (Subset.refl _) hH0K rfl (fun E hE => absurd hE (by simp)) hcol0

/- **Core Sorted-Telescoping Non-Uniform 1-MOVE Stall Bound (ZERO `b_max` cap!):**
At a stalled block `T ∈ K \ H'` of size `t := T.card ≥ 3` where every already-colored block `B ∈ H'`
has `t ≤ B.card`:
1. `∀ v ∈ T, (t - 1) * deg_{H'}(v) ≤ n - t`, AND
2. `2 * n^2 ≤ t * (∑ E ∈ H', E.card) + (n - t) * (∑ v ∈ T, deg_{H'}(v))`! -/
set_option maxHeartbeats 500000 in
theorem one_move_sorted_stall_bound {n : ℕ} (K H' : Finset (Finset (Fin n))) (T : Finset (Fin n))
    (hH'K : H' ⊆ K) (hTsdiff : T ∈ K \ H')
    (ht3 : 3 ≤ T.card)
    (hsize_ge : ∀ B ∈ H', T.card ≤ B.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (c : H' → Fin n)
    (hc : ∀ A B : H', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B)
    (hno0 : ∀ α : Fin n, ∃ B : H', c B = α ∧ (T ∩ B.1).Nonempty)
    (hno1 : ∀ (α : Fin n) (B : H'), c B = α → (T ∩ B.1).Nonempty →
      (∀ E : H', c E = α → (T ∩ E.1).Nonempty → E = B) →
      ∀ γ : Fin n, ∃ E : H', c E = γ ∧ (B.1 ∩ E.1).Nonempty) :
    (∀ v ∈ T, (T.card - 1) * (H'.filter (fun B => v ∈ B)).card ≤ n - T.card) ∧
    2 * n * n ≤ T.card * (∑ E ∈ H', E.card) +
      (n - T.card) * (∑ v ∈ T, (H'.filter (fun B => v ∈ B)).card) := by
  let t := T.card
  have hTK : T ∈ K := (mem_sdiff.mp hTsdiff).1
  have hTnot : T ∉ H' := (mem_sdiff.mp hTsdiff).2
  have htn : t ≤ n := by
    have h1 := card_le_card (subset_univ T)
    rw [card_univ, Fintype.card_fin] at h1; exact h1
  let U : Fin n → Finset (Fin n) := fun v =>
    univ.filter (fun γ => ∃ B : H', v ∈ B.1 ∧ c B = γ)
  let H : Fin n → Finset (Fin n) := fun γ => T.filter (fun v => γ ∈ U v)
  let M : Fin n → Finset (Finset (Fin n)) := fun γ =>
    H'.filter (fun B => ∃ hB : B ∈ H', c ⟨B, hB⟩ = γ)
  let Aset : Fin n → Finset (Fin n) := fun v => univ.filter (fun γ => H γ = {v})
  have hU_card : ∀ v ∈ T, (U v).card = (H'.filter (fun B => v ∈ B)).card := by
    intro v _
    let f : {B // B ∈ H'.filter (fun B => v ∈ B)} → {γ // γ ∈ U v} := fun B =>
      ⟨c ⟨B.1, (mem_filter.mp B.2).1⟩, mem_filter.mpr ⟨mem_univ _, ⟨B.1, (mem_filter.mp B.2).1⟩,
        (mem_filter.mp B.2).2, rfl⟩⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro B₁ B₂ heq
        have hceq : c ⟨B₁.1, (mem_filter.mp B₁.2).1⟩ = c ⟨B₂.1, (mem_filter.mp B₂.2).1⟩ :=
          congrArg Subtype.val heq
        by_contra hne
        have hne' : (⟨B₁.1, (mem_filter.mp B₁.2).1⟩ : H') ≠ ⟨B₂.1, (mem_filter.mp B₂.2).1⟩ :=
          fun e => hne (Subtype.ext (congrArg (fun z : H' => z.1) e))
        exact hc _ _ hne' ⟨v, mem_inter.mpr ⟨(mem_filter.mp B₁.2).2, (mem_filter.mp B₂.2).2⟩⟩ hceq
      · intro γ
        obtain ⟨B, hvB, hcB⟩ := (mem_filter.mp γ.2).2
        exact ⟨⟨B.1, mem_filter.mpr ⟨B.2, hvB⟩⟩, Subtype.ext hcB⟩
    have hcard := Fintype.card_of_bijective hf_bij
    simpa only [Fintype.card_coe] using hcard.symm
  have hd_le_nt : ∀ v ∈ T, (t - 1) * (U v).card ≤ n - t := by
    intro v hvT
    rw [hU_card v hvT]
    let S := H'.filter (fun B => v ∈ B)
    have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v) := by
      intro B₁ hB₁ B₂ hB₂ hne
      refine disjoint_left.mpr fun w hw1 hw2 => ?_
      have hvw : w ≠ v := (mem_erase.mp hw1).1
      have hsub : ({v, w} : Finset (Fin n)) ⊆ B₁ ∩ B₂ :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp hB₁).2, (mem_filter.mp hB₂).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
      have hle := (card_le_card hsub).trans
        (hlin B₁ (hH'K (mem_filter.mp hB₁).1) B₂ (hH'K (mem_filter.mp hB₂).1) hne)
      rw [card_pair hvw.symm] at hle; omega
    have hsub_compl : S.biUnion (fun B => B.erase v) ⊆ univ \ T := by
      intro w hw
      obtain ⟨B, hBS, hwB⟩ := mem_biUnion.mp hw
      have hBH' : B ∈ H' := (mem_filter.mp hBS).1
      have hBT : B ≠ T := fun h => hTnot (h ▸ hBH')
      have hvw : w ≠ v := (mem_erase.mp hwB).1
      refine mem_sdiff.mpr ⟨mem_univ w, fun hwT => ?_⟩
      have hsub : ({v, w} : Finset (Fin n)) ⊆ B ∩ T :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp hBS).2, hvT⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hwB).2, hwT⟩))
      have hle := (card_le_card hsub).trans (hlin B (hH'K hBH') T hTK hBT)
      rw [card_pair hvw.symm] at hle; omega
    have hbi := card_biUnion hpw
    have hle := card_le_card hsub_compl
    rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin] at hle
    have hsum : (t - 1) * S.card ≤ ∑ B ∈ S, (B.erase v).card := by
      calc (t - 1) * S.card = ∑ _B ∈ S, (t - 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ B ∈ S, (B.erase v).card := sum_le_sum fun B hB => by
              rw [card_erase_of_mem (mem_filter.mp hB).2]
              have := hsize_ge B (mem_filter.mp hB).1; omega
    exact hsum.trans (hbi ▸ hle)
  refine ⟨fun v hv => by rw [← hU_card v hv]; exact hd_le_nt v hv, ?_⟩
  -- For every `γ`, blocks in `M γ` are pairwise disjoint, so `|(M γ).biUnion id| = ∑ E ∈ M γ, E.card`!
  have hM_pw : ∀ γ : Fin n, ((M γ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro γ E₁ hE₁ E₂ hE₂ hne
    obtain ⟨h1, _, hc1⟩ := mem_filter.mp hE₁
    obtain ⟨h2, _, hc2⟩ := mem_filter.mp hE₂
    change Disjoint E₁ E₂
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hmeet
    exact hc ⟨E₁, h1⟩ ⟨E₂, h2⟩ (fun h => hne (congrArg (fun x : H' => x.1) h)) hmeet (hc1.trans hc2.symm)
  have hM_biU_card : ∀ γ : Fin n, ((M γ).biUnion id).card = ∑ E ∈ M γ, E.card := fun γ =>
    card_biUnion (hM_pw γ)
  have hH_sub_biU : ∀ γ : Fin n, H γ ⊆ (M γ).biUnion id := by
    intro γ v hv
    obtain ⟨B, hvB, hcB⟩ := (mem_filter.mp (mem_filter.mp hv).2).2
    exact mem_biUnion.mpr ⟨B.1, mem_filter.mpr ⟨B.2, B.2, hcB⟩, hvB⟩
  have hbiU_sdiff_eq : ∀ γ : Fin n, (M γ).biUnion id \ T = (M γ).biUnion id \ H γ := by
    intro γ; ext x
    simp only [mem_sdiff, H, mem_filter, mem_biUnion, id_eq]
    constructor
    · rintro ⟨hx, hnotT⟩; exact ⟨hx, fun h => hnotT h.1⟩
    · rintro ⟨⟨E, hEM, hxE⟩, hnotH⟩
      refine ⟨⟨E, hEM, hxE⟩, fun hxT => hnotH ⟨hxT, ?_⟩⟩
      obtain ⟨hEH', _, hcE⟩ := mem_filter.mp hEM
      exact mem_filter.mpr ⟨mem_univ _, ⟨E, hEH'⟩, hxE, hcE⟩
  have hk_pos : ∀ γ : Fin n, 1 ≤ (H γ).card := by
    intro γ
    obtain ⟨B, hBγ, ⟨v, hv⟩⟩ := hno0 γ
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨(mem_inter.mp hv).1,
      mem_filter.mpr ⟨mem_univ _, B, (mem_inter.mp hv).2, hBγ⟩⟩⟩
  have hk_le_Sclass : ∀ γ : Fin n, (H γ).card ≤ ∑ E ∈ M γ, E.card := fun γ =>
    (card_le_card (hH_sub_biU γ)).trans_eq (hM_biU_card γ)
  -- Unique-blocker identity: `∑ v ∈ T, (Aset v).card + ∑ v ∈ T, (U v).card = 2 * n + E3`!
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
    rw [← card_biUnion hA_disj, hA_biU]
  have hub_id : (∑ v ∈ T, (Aset v).card) + (∑ v ∈ T, (U v).card) = 2 * n + E3 := by
    rw [hsum_a_eq_k1, ← hsum_k_eq_sum_d, card_filter]
    have hpt : ∀ γ : Fin n, (if (H γ).card = 1 then 1 else 0) + (H γ).card = 2 + ((H γ).card - 2) := by
      intro γ; have := hk_pos γ; split_ifs <;> omega
    calc (∑ γ : Fin n, if (H γ).card = 1 then 1 else 0) + ∑ γ : Fin n, (H γ).card
        = ∑ γ : Fin n, ((if (H γ).card = 1 then 1 else 0) + (H γ).card) := by rw [← sum_add_distrib]
      _ = ∑ γ : Fin n, (2 + ((H γ).card - 2)) := sum_congr rfl fun γ _ => hpt γ
      _ = (∑ _γ : Fin n, 2) + E3 := sum_add_distrib
      _ = 2 * n + E3 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
  have hsum_a_le_n : ∑ v ∈ T, (Aset v).card ≤ n := by
    rw [hsum_a_eq_k1]
    exact (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
  -- 1-MOVE non-uniform injection: for every `γ` and `v ∈ T` with `γ ∉ U v`,
  -- `(Aset v).card + (H γ).card ≤ ∑ E ∈ M γ, E.card`!
  have h1move_bound : ∀ γ : Fin n, ∀ v ∈ T, γ ∉ U v →
      (Aset v).card + (H γ).card ≤ ∑ E ∈ M γ, E.card := by
    intro γ v hvT hγv
    let W : Finset (Fin n) := (M γ).biUnion id \ T
    have hW_add : W.card + (H γ).card = ∑ E ∈ M γ, E.card := by
      change ((M γ).biUnion id \ T).card + (H γ).card = ∑ E ∈ M γ, E.card
      rw [hbiU_sdiff_eq γ, card_sdiff_add_card_eq_card (hH_sub_biU γ), hM_biU_card γ]
    have hex_hit : ∀ α : {x // x ∈ Aset v}, ∃ (B : H'), c B = α.1 ∧ v ∈ B.1 ∧
        ∃ w ∈ W, w ∈ B.1 ∧ w ≠ v := by
      intro α
      have hHα : H α.1 = {v} := (mem_filter.mp α.2).2
      have hvH : v ∈ H α.1 := by rw [hHα]; exact mem_singleton_self v
      have hvU : α.1 ∈ U v := (mem_filter.mp hvH).2
      obtain ⟨B, hvB, hcB⟩ := (mem_filter.mp hvU).2
      have hBuniq : ∀ E : H', c E = α.1 → (T ∩ E.1).Nonempty → E = B := by
        intro E hcE ⟨u, hu⟩
        have huH : u ∈ H α.1 := mem_filter.mpr ⟨(mem_inter.mp hu).1,
          mem_filter.mpr ⟨mem_univ _, E, (mem_inter.mp hu).2, hcE⟩⟩
        have huv : u = v := mem_singleton.mp (by rwa [← hHα])
        by_contra hEB
        exact hc E B hEB ⟨v, mem_inter.mpr ⟨huv ▸ (mem_inter.mp hu).2, hvB⟩⟩ (hcE.trans hcB.symm)
      obtain ⟨E, hcE, ⟨w, hw⟩⟩ := hno1 α.1 B hcB ⟨v, mem_inter.mpr ⟨hvT, hvB⟩⟩ hBuniq γ
      have hwB : w ∈ B.1 := (mem_inter.mp hw).1
      have hwE : w ∈ E.1 := (mem_inter.mp hw).2
      have hwv : w ≠ v := fun heq =>
        hγv (mem_filter.mpr ⟨mem_univ _, E, heq ▸ hwE, hcE⟩)
      have hwT : w ∉ T := fun hmem => by
        have hsub : ({v, w} : Finset (Fin n)) ⊆ B.1 ∩ T :=
          insert_subset (mem_inter.mpr ⟨hvB, hvT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB, hmem⟩))
        have hBT : B.1 ≠ T := fun h => hTnot (h ▸ B.2)
        have hle := (card_le_card hsub).trans (hlin B.1 (hH'K B.2) T hTK hBT)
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
        (hlin (B_of α₁).1 (hH'K (B_of α₁).2) (B_of α₂).1 (hH'K (B_of α₂).2) hBne)
      rw [card_pair (hwv α₁).symm] at hle; omega
    have hcard_le := Fintype.card_le_of_injective _ hwinj
    simp only [Fintype.card_coe] at hcard_le
    omega
  -- Sort `T` by `(Aset v).card` (`a_0 ≤ ... ≤ a_{t-1}`) and telescope!
  obtain ⟨e, he_mono⟩ := exists_monotone_equiv_fin_s t T (fun v => (Aset v).card) rfl
  let a : Fin t → ℕ := fun i => (Aset (e i).1).card
  let d : Fin t → ℕ := fun i => (U (e i).1).card
  let δ : Fin t → ℕ := fun s => if h : s.1 = 0 then a ⟨0, by omega⟩ else a s - a ⟨s.1 - 1, by omega⟩
  let C : Fin t → Finset (Fin n) := fun s => univ.filter (fun γ => ∀ j : Fin t, s ≤ j → γ ∈ U (e j).1)
  have hsum_a_fin : ∑ i : Fin t, a i = ∑ v ∈ T, (Aset v).card := by
    rw [← Finset.sum_coe_sort T (fun v => (Aset v).card)]
    exact Fintype.sum_equiv e a (fun v => (Aset v.1).card) (fun _ => rfl)
  have hsum_d_fin : ∑ i : Fin t, d i = ∑ v ∈ T, (U v).card := by
    rw [← Finset.sum_coe_sort T (fun v => (U v).card)]
    exact Fintype.sum_equiv e d (fun v => (U v.1).card) (fun _ => rfl)
  have ha_tele : ∀ j : Fin t, ∑ s : Fin t, (if s ≤ j then δ s else 0) = a j := by
    intro j
    have haux : ∀ k (hk : k < t), ∑ s : Fin t, (if s.1 ≤ k then δ s else 0) = a ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [Finset.sum_eq_single ⟨0, hk⟩]
        · simp [δ]
        · intro s _ hne; split_ifs with hle
          · exfalso; exact hne (Fin.ext (Nat.le_zero.mp hle))
          · rfl
        · intro h; exact absurd (mem_univ _) h
      | succ k ih =>
        intro hk
        have hsplit : ∀ s : Fin t, (if s.1 ≤ k + 1 then δ s else 0) =
            (if s.1 ≤ k then δ s else 0) + (if s.1 = k + 1 then δ s else 0) := by
          intro s; split_ifs <;> omega
        simp_rw [hsplit]
        rw [sum_add_distrib, ih (by omega)]
        rw [Finset.sum_eq_single ⟨k + 1, hk⟩]
        · simp only [↓reduceIte, δ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          have hle : a ⟨k, by omega⟩ ≤ a ⟨k + 1, hk⟩ := he_mono ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by show k ≤ k + 1; omega)
          omega
        · intro s _ hne; split_ifs with heq
          · exfalso; exact hne (Fin.ext heq)
          · rfl
        · intro h; exact absurd (mem_univ _) h
    exact haux j.1 j.isLt
  have hsum_δ_weight : ∑ s : Fin t, (t - s.1) * δ s = ∑ i : Fin t, a i := by
    symm
    calc ∑ i : Fin t, a i
        = ∑ i : Fin t, ∑ s : Fin t, (if s ≤ i then δ s else 0) := sum_congr rfl fun i _ => (ha_tele i).symm
      _ = ∑ s : Fin t, ∑ i : Fin t, (if s ≤ i then δ s else 0) := sum_comm
      _ = ∑ s : Fin t, (t - s.1) * δ s := by
          refine sum_congr rfl fun s _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul]
          congr 1
          have hcard : (univ.filter (fun i : Fin t => s ≤ i)).card = (univ : Finset (Fin (t - s.1))).card := by
            refine Finset.card_bij (fun i hi => ⟨i.1 - s.1, by
              have hsi : s.1 ≤ i.1 := (mem_filter.mp hi).2
              have hilt := i.isLt; omega⟩) ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro i hi j hj h
              have hsi : s.1 ≤ i.1 := (mem_filter.mp hi).2
              have hsj : s.1 ≤ j.1 := (mem_filter.mp hj).2
              have hv : i.1 - s.1 = j.1 - s.1 := congrArg Fin.val h
              exact Fin.ext (by omega)
            · intro k _
              have hlt : s.1 + k.1 < t := by have := k.isLt; omega
              refine ⟨⟨s.1 + k.1, hlt⟩, mem_filter.mpr ⟨mem_univ _, by show s.1 ≤ s.1 + k.1; omega⟩, ?_⟩
              exact Fin.ext (by dsimp only; omega)
          rw [hcard, card_univ, Fintype.card_fin]
  have hγ_pt : ∀ γ : Fin n, (∑ s : Fin t, if γ ∉ C s then δ s else 0) + (H γ).card ≤ ∑ E ∈ M γ, E.card := by
    intro γ
    by_cases hC0 : γ ∈ C ⟨0, by omega⟩
    · have hall : ∀ s : Fin t, γ ∈ C s := fun s => by
        have h0' := (mem_filter.mp hC0).2
        exact mem_filter.mpr ⟨mem_univ _, fun j _ => h0' j (by show 0 ≤ j.1; omega)⟩
      have hzero : (∑ s : Fin t, if γ ∉ C s then δ s else 0) = 0 :=
        sum_eq_zero fun s _ => if_neg (not_not.mpr (hall s))
      rw [hzero, zero_add]
      exact hk_le_Sclass γ
    · let Smiss : Finset (Fin t) := univ.filter (fun j => γ ∉ U (e j).1)
      have hSne : Smiss.Nonempty := by
        by_contra hemp
        apply hC0
        refine mem_filter.mpr ⟨mem_univ _, fun j _ => ?_⟩
        by_contra hnotU
        exact hemp ⟨j, mem_filter.mpr ⟨mem_univ _, hnotU⟩⟩
      let jstar := Smiss.max' hSne
      have hjstar_notU : γ ∉ U (e jstar).1 := (mem_filter.mp (max'_mem Smiss hSne)).2
      have hiff : ∀ s : Fin t, γ ∉ C s ↔ s ≤ jstar := by
        intro s
        constructor
        · intro hnotC
          by_contra hgt
          apply hnotC
          refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
          by_contra hnotU
          exact hgt (le_trans hj (le_max' Smiss j (mem_filter.mpr ⟨mem_univ _, hnotU⟩)))
        · intro hle hC
          exact hjstar_notU ((mem_filter.mp hC).2 jstar hle)
      have hsum_eq : (∑ s : Fin t, if γ ∉ C s then δ s else 0) = a jstar := by
        calc ∑ s : Fin t, (if γ ∉ C s then δ s else 0)
            = ∑ s : Fin t, (if s ≤ jstar then δ s else 0) :=
              sum_congr rfl fun s _ => by simp only [hiff s]
          _ = a jstar := ha_tele jstar
      rw [hsum_eq]
      exact h1move_bound γ (e jstar).1 (e jstar).2 hjstar_notU
  have hsum_Sclass_eq : ∑ γ : Fin n, ∑ E ∈ M γ, E.card = ∑ E ∈ H', E.card := by
    have hH'_eq : H' = univ.biUnion M := by
      ext B; simp only [mem_biUnion, mem_univ, true_and, M, mem_filter]
      constructor
      · intro hBH'; exact ⟨c ⟨B, hBH'⟩, hBH', hBH', rfl⟩
      · rintro ⟨_, hBH', _, _⟩; exact hBH'
    have hMdisj : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint M := by
      intro γ₁ _ γ₂ _ hne
      refine disjoint_left.mpr fun B h1 h2 => ?_
      obtain ⟨_, _, hc1⟩ := mem_filter.mp h1
      obtain ⟨_, _, hc2⟩ := mem_filter.mp h2
      exact hne (hc1.symm.trans hc2)
    conv_rhs => rw [hH'_eq]
    rw [sum_biUnion hMdisj]
  have hsum_total : (∑ s : Fin t, (n - (C s).card) * δ s) + (∑ i : Fin t, d i) ≤ ∑ E ∈ H', E.card := by
    have h1 := sum_le_sum fun γ (_ : γ ∈ (univ : Finset (Fin n))) => hγ_pt γ
    rw [sum_add_distrib, hsum_Sclass_eq, hsum_k_eq_sum_d, ← hsum_d_fin] at h1
    have hswap : (∑ γ : Fin n, ∑ s : Fin t, if γ ∉ C s then δ s else 0) =
        ∑ s : Fin t, (n - (C s).card) * δ s := by
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      congr 1
      have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := fun γ => γ ∈ C s)
      have hfeq : univ.filter (fun γ => γ ∈ C s) = C s := by ext γ; simp
      rw [hfeq, card_univ, Fintype.card_fin] at hsplit
      omega
    rwa [hswap] at h1
  let iLast : Fin t := ⟨t - 1, by omega⟩
  have hC_last : (C iLast).card = d iLast := by
    have heq : C iLast = U (e iLast).1 := by
      ext γ; simp only [C, mem_filter, mem_univ, true_and]
      constructor
      · intro h; exact h iLast le_rfl
      · intro h j hj
        have hlt := j.isLt
        have hge : t - 1 ≤ j.1 := hj
        have hjeq : j = iLast := Fin.ext (by dsimp only [iLast]; omega)
        rwa [hjeq]
    rw [heq]
  have ha_le_d_last : a iLast ≤ d iLast := by
    refine card_le_card fun γ hγ => ?_
    have hHγ : H γ = {(e iLast).1} := (mem_filter.mp hγ).2
    have hmem : (e iLast).1 ∈ H γ := by rw [hHγ]; exact mem_singleton_self _
    exact (mem_filter.mp hmem).2
  have hd_last_le_n : d iLast ≤ n :=
    (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
  have hC_mid : ∀ s : Fin t, s.1 ≠ 0 → s.1 ≠ t - 1 → (C s).card ≤ d iLast - a iLast := by
    intro s _ hslast
    have hsub : C s ⊆ U (e iLast).1 \ Aset (e iLast).1 := by
      intro γ hγ
      have hall := (mem_filter.mp hγ).2
      have hUlast : γ ∈ U (e iLast).1 := hall iLast (by show s.1 ≤ t - 1; omega)
      have hUs : γ ∈ U (e s).1 := hall s le_rfl
      refine mem_sdiff.mpr ⟨hUlast, fun hA => ?_⟩
      have hHγ : H γ = {(e iLast).1} := (mem_filter.mp hA).2
      have hvH : (e s).1 ∈ H γ := mem_filter.mpr ⟨(e s).2, hUs⟩
      have heq_v : (e s).1 = (e iLast).1 := mem_singleton.mp (by rwa [← hHγ])
      exact hslast (congrArg Fin.val (e.injective (Subtype.ext heq_v)))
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
          rw [hHeq]; omega
      _ ≤ ∑ γ : Fin n, ((H γ).card - 2) := sum_le_sum_of_subset (subset_univ _)
  have hcoeff_last : n ≤ t * (n - (C iLast).card) := by
    rw [hC_last]
    have h1 : (t - 1) * d iLast ≤ n - t := hd_le_nt (e iLast).1 (e iLast).2
    have h2 : (t - 1) * (t * d iLast) ≤ (t - 1) * ((t - 1) * n) := by
      have htt : t ≤ (t - 1) * (t - 1) := by zify [show 1 ≤ t by omega]; nlinarith
      calc (t - 1) * (t * d iLast) = t * ((t - 1) * d iLast) := by ring
        _ ≤ t * n := Nat.mul_le_mul_left t (by omega)
        _ ≤ ((t - 1) * (t - 1)) * n := Nat.mul_le_mul_right n htt
        _ = (t - 1) * ((t - 1) * n) := by ring
    have h3 : t * d iLast ≤ (t - 1) * n := Nat.le_of_mul_le_mul_left h2 (by omega)
    rw [Nat.mul_sub_left_distrib]
    have : (t - 1) * n + n = t * n := by zify [show 1 ≤ t by omega]; ring
    omega
  have hcoeff_mid : ∀ s : Fin t, s.1 ≠ 0 → s.1 ≠ t - 1 → (t - s.1) * n ≤ t * (n - (C s).card) := by
    intro s hs0 hslast
    have hCs := hC_mid s hs0 hslast
    have hta : ∑ i : Fin t, a i ≤ t * a iLast := by
      calc ∑ i : Fin t, a i ≤ ∑ _i : Fin t, a iLast :=
            sum_le_sum fun i _ => he_mono i iLast (by show i.1 ≤ t - 1; omega)
        _ = t * a iLast := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hsum_d_ub : (t - 1) * (∑ i : Fin t, d i) ≤ t * (n - t) := by
      rw [mul_sum]
      calc ∑ i : Fin t, (t - 1) * d i ≤ ∑ _i : Fin t, (n - t) :=
            sum_le_sum fun i _ => hd_le_nt (e i).1 (e i).2
        _ = t * (n - t) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hdlast_ub : (t - 1) * (t * d iLast) ≤ t * (n - t) := by
      calc (t - 1) * (t * d iLast) = t * ((t - 1) * d iLast) := by ring
        _ ≤ t * (n - t) := Nat.mul_le_mul_left t (hd_le_nt (e iLast).1 (e iLast).2)
    have h2t_le_3t1 : 2 * (t * (n - t)) ≤ (t - 1) * (3 * n) := by
      zify [show 1 ≤ t by omega, htn]; nlinarith
    have h3n : t * d iLast + ∑ i : Fin t, d i ≤ 3 * n := by
      have hmul : (t - 1) * (t * d iLast + ∑ i : Fin t, d i) ≤ (t - 1) * (3 * n) := by
        rw [Nat.mul_add]; omega
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have h2n : 2 * n ≤ t * a iLast + ∑ i : Fin t, d i := by
      rw [← hsum_a_fin, ← hsum_d_fin] at hub_id; omega
    have htda : t * (d iLast - a iLast) ≤ n := by
      rw [Nat.mul_sub_left_distrib]; omega
    have hCs_le : t * (C s).card ≤ n := (Nat.mul_le_mul_left t hCs).trans htda
    have h1 : (t - 1) * n ≤ t * (n - (C s).card) := by
      rw [Nat.mul_sub_left_distrib]
      have : (t - 1) * n + n = t * n := by zify [show 1 ≤ t by omega]; ring
      omega
    exact (Nat.mul_le_mul_right n (by omega)).trans h1
  have hmain_comb : n * (∑ i : Fin t, a i) ≤ t * (∑ s : Fin t, (n - (C s).card) * δ s) + n * E3 := by
    rw [← hsum_δ_weight, mul_sum, mul_sum]
    have hsplit_lhs : ∑ s : Fin t, n * ((t - s.1) * δ s) =
        n * ((t - 0) * δ ⟨0, by omega⟩) +
        ∑ s ∈ univ.erase ⟨0, by omega⟩, n * ((t - s.1) * δ s) := by
      rw [← add_sum_erase _ _ (mem_univ (⟨0, by omega⟩ : Fin t))]
    have hsplit_rhs : ∑ s : Fin t, t * ((n - (C s).card) * δ s) =
        t * ((n - (C ⟨0, by omega⟩).card) * δ ⟨0, by omega⟩) +
        ∑ s ∈ univ.erase ⟨0, by omega⟩, t * ((n - (C s).card) * δ s) := by
      rw [← add_sum_erase _ _ (mem_univ (⟨0, by omega⟩ : Fin t))]
    rw [hsplit_lhs, hsplit_rhs]
    have hrest : ∑ s ∈ univ.erase ⟨0, by omega⟩, n * ((t - s.1) * δ s) ≤
        ∑ s ∈ univ.erase ⟨0, by omega⟩, t * ((n - (C s).card) * δ s) := by
      refine sum_le_sum fun s hs => ?_
      have hs0 : s.1 ≠ 0 := fun e => (mem_erase.mp hs).1 (Fin.ext e)
      have hcoef : (t - s.1) * n ≤ t * (n - (C s).card) := by
        by_cases hslast : s.1 = t - 1
        · have hseq : s = iLast := Fin.ext hslast
          rw [hseq]; simp only [iLast, show t - (t - 1) = 1 by omega, one_mul]; exact hcoeff_last
        · exact hcoeff_mid s hs0 hslast
      calc n * ((t - s.1) * δ s) = ((t - s.1) * n) * δ s := by ring
        _ ≤ (t * (n - (C s).card)) * δ s := Nat.mul_le_mul_right (δ s) hcoef
        _ = t * ((n - (C s).card) * δ s) := by ring
    have hzero_term : n * ((t - 0) * δ ⟨0, by omega⟩) ≤
        t * ((n - (C ⟨0, by omega⟩).card) * δ ⟨0, by omega⟩) + n * E3 := by
      have hδ0 : δ ⟨0, by omega⟩ = a ⟨0, by omega⟩ := by simp [δ]
      have hta0_le_n : t * a ⟨0, by omega⟩ ≤ n := by
        have h1 : t * a ⟨0, by omega⟩ ≤ ∑ i : Fin t, a i := by
          calc t * a ⟨0, by omega⟩ = ∑ _i : Fin t, a ⟨0, by omega⟩ := by
                rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
            _ ≤ ∑ i : Fin t, a i := sum_le_sum fun i _ => he_mono ⟨0, by omega⟩ i (by show 0 ≤ i.1; omega)
        rw [hsum_a_fin] at h1; exact h1.trans hsum_a_le_n
      have hC0_le_n : (C ⟨0, by omega⟩).card ≤ n :=
        (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      have hle_tn : (C ⟨0, by omega⟩).card * (t * δ ⟨0, by omega⟩) ≤ t * n * δ ⟨0, by omega⟩ := by
        have := Nat.mul_le_mul_right (t * δ ⟨0, by omega⟩) hC0_le_n
        linarith only [this]
      have hmul_sub : t * ((n - (C ⟨0, by omega⟩).card) * δ ⟨0, by omega⟩) =
          t * n * δ ⟨0, by omega⟩ - (C ⟨0, by omega⟩).card * (t * δ ⟨0, by omega⟩) := by
        zify [hC0_le_n, hle_tn]; ring
      have hsub_le : (C ⟨0, by omega⟩).card * (t * δ ⟨0, by omega⟩) ≤ n * E3 := by
        rw [hδ0]
        calc (C ⟨0, by omega⟩).card * (t * a ⟨0, by omega⟩)
            ≤ E3 * n := Nat.mul_le_mul hC0_le_E3 hta0_le_n
          _ = n * E3 := Nat.mul_comm E3 n
      rw [Nat.sub_zero, hmul_sub]
      have hlhs : n * (t * δ ⟨0, by omega⟩) = t * n * δ ⟨0, by omega⟩ := by ring
      omega
    omega
  have hD_eq : ∑ i : Fin t, d i = ∑ v ∈ T, (H'.filter (fun B => v ∈ B)).card := by
    rw [hsum_d_fin]
    exact sum_congr rfl fun v hv => hU_card v hv
  let D := ∑ i : Fin t, d i
  have hhub : (∑ i : Fin t, a i) + D = 2 * n + E3 := by
    dsimp only [D]; rw [hsum_a_fin, hsum_d_fin]; exact hub_id
  have hmul_tot : t * (∑ s : Fin t, (n - (C s).card) * δ s) + t * D ≤ t * (∑ E ∈ H', E.card) := by
    have := Nat.mul_le_mul_left t hsum_total
    rw [Nat.mul_add] at this
    exact this
  have hntD : (n - t) * D + t * D = n * D := by
    rw [← Nat.add_mul, Nat.sub_add_cancel htn]
  have hstep1 : 2 * n * n + n * E3 + t * D = n * (∑ i : Fin t, a i) + n * D + t * D := by
    have : n * ((∑ i : Fin t, a i) + D) = n * (2 * n + E3) := congrArg (n * ·) hhub
    linarith only [this]
  have hstep2 : 2 * n * n + n * E3 + t * D ≤ t * (∑ E ∈ H', E.card) + n * E3 + n * D := by
    linarith only [hstep1, hmain_comb, hmul_tot]
  rw [← hD_eq]
  change 2 * n * n ≤ t * (∑ E ∈ H', E.card) + (n - t) * D
  omega

/-- **THEOREM W8S-1 (SORTED-TELESCOPING HYBRID QUADRATIC `1-MOVE`, ZERO `b_max` CAP!):**
For EVERY `b ≥ 3` and EVERY linear hypergraph `K` on `Fin n` with `∀ A ∈ K, 3 ≤ A.card`:
if `Kbig := K.filter (fun A => b < A.card)` is properly `n`-colorable AND
`b * (b - 1) * (∑ E ∈ K, E.card) ≤ (b - 2) * n ^ 2`,
then **ALL OF `K` IS PROPERLY `n`-COLORABLE**!
(Gives `6 * ∑ |E| ≤ n^2` for `b ∈ {3, 4}` — `33.3%` of `STS(n)` and `50.0%` of `S(2,4,n)` —
`20 * ∑ |E| ≤ 3 * n^2` for `b = 5`, `15 * ∑ |E| ≤ 2 * n^2` for `b = 6`, ALL with ZERO `b_max` cap on `Kbig`!) -/
theorem theorem_w8s_1move_hybrid_quad {n b : ℕ} (K : Finset (Finset (Fin n)))
    (hb3 : 3 ≤ b)
    (hsize : ∀ A ∈ K, 3 ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hbig_col : ∃ c : {A // A ∈ K ∧ b < A.card} → Fin n,
      ∀ A B : {A // A ∈ K ∧ b < A.card}, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B)
    (hsum : b * (b - 1) * (∑ E ∈ K, E.card) ≤ (b - 2) * n ^ 2) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let Kbig := K.filter (fun A => b < A.card)
  obtain ⟨c0, hc0⟩ := hbig_col
  have hcol0 : ∃ c : Kbig → Fin n, ∀ A B : Kbig, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
    ⟨fun A => c0 ⟨A.1, mem_filter.mp A.2⟩, fun A B hAB hne =>
      hc0 ⟨A.1, mem_filter.mp A.2⟩ ⟨B.1, mem_filter.mp B.2⟩
        (fun h => hAB (Subtype.ext (congrArg (fun x : {X // X ∈ K ∧ b < X.card} => x.1) h))) hne⟩
  rcases one_move_decreasing_color_or_stall_s K Kbig (filter_subset _ _) hcol0 with hcol |
    ⟨H', c, T, hbig_sub, hH'K, hTsdiff, hord, hc, hno0, hno1⟩
  · exact hcol
  · exfalso
    have hTK : T ∈ K := (mem_sdiff.mp hTsdiff).1
    have hTnot : T ∉ H' := (mem_sdiff.mp hTsdiff).2
    have ht3 : 3 ≤ T.card := hsize T hTK
    have htb : T.card ≤ b := by
      by_contra hgt; push Not at hgt
      exact hTnot (hbig_sub (mem_filter.mpr ⟨hTK, hgt⟩))
    have hsize_ge : ∀ B ∈ H', T.card ≤ B.card := by
      intro B hB
      by_cases hBK : B ∈ Kbig
      · have := (mem_filter.mp hBK).2; omega
      · exact hord B (mem_sdiff.mpr ⟨hB, hBK⟩)
    obtain ⟨hd_le, hmain⟩ := one_move_sorted_stall_bound K H' T hH'K hTsdiff ht3 hsize_ge hlin c hc hno0 hno1
    let t := T.card
    let S' := ∑ E ∈ H', E.card
    let S := ∑ E ∈ K, E.card
    let D := ∑ v ∈ T, (H'.filter (fun B => v ∈ B)).card
    have hS'_le_S : S' ≤ S := sum_le_sum_of_subset hH'K
    have htn : t ≤ n := by
      have h1 := card_le_card (subset_univ T)
      rw [card_univ, Fintype.card_fin] at h1; exact h1
    have hD_mul : (t - 1) * D ≤ t * (n - t) := by
      dsimp only [D]; rw [mul_sum]
      calc ∑ v ∈ T, (t - 1) * (H'.filter (fun B => v ∈ B)).card
          ≤ ∑ _v ∈ T, (n - t) := sum_le_sum fun v hv => hd_le v hv
        _ = t * (n - t) := by rw [sum_const, smul_eq_mul]
    have hstrict : (t - 2) * n ^ 2 < t * (t - 1) * S := by
      have h1 : (t - 1) * (2 * n * n) ≤ (t - 1) * (t * S' + (n - t) * D) :=
        Nat.mul_le_mul_left (t - 1) hmain
      have h2 : (t - 1) * ((n - t) * D) ≤ (n - t) * (t * (n - t)) := by
        calc (t - 1) * ((n - t) * D) = (n - t) * ((t - 1) * D) := by ring
          _ ≤ (n - t) * (t * (n - t)) := Nat.mul_le_mul_left (n - t) hD_mul
      have h3 : (t - 1) * (t * S') ≤ t * (t - 1) * S := by
        calc (t - 1) * (t * S') = t * (t - 1) * S' := by ring
          _ ≤ t * (t - 1) * S := Nat.mul_le_mul_left _ hS'_le_S
      have h4 : (t - 1) * (2 * n * n) ≤ t * (t - 1) * S + (n - t) * (t * (n - t)) := by
        rw [Nat.mul_add] at h1; omega
      have h1t : 1 ≤ t := by omega
      have h2t : 2 ≤ t := by omega
      have htn_z : (t : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr htn
      have ht3_z : (3 : ℤ) ≤ (t : ℤ) := Int.ofNat_le.mpr ht3
      zify [h1t, h2t, htn] at h4 ⊢
      have hpos : (0 : ℤ) < (t : ℤ) ^ 2 * (2 * (n : ℤ) - (t : ℤ)) :=
        mul_pos (by nlinarith only [ht3_z]) (by linarith only [ht3_z, htn_z])
      nlinarith only [h4, hpos]
    -- Compare `(t - 2)/(t*(t-1))` vs `(b - 2)/(b*(b-1))`: for ALL `3 ≤ t ≤ b`, `t*(t-1)*(b-2) ≤ b*(b-1)*(t-2)`!
    have hmon : t * (t - 1) * (b - 2) ≤ b * (b - 1) * (t - 2) := by
      have h1t : 1 ≤ t := by omega
      have h2t : 2 ≤ t := by omega
      have h1b : 1 ≤ b := by omega
      have h2b : 2 ≤ b := by omega
      by_cases ht_eq3 : t = 3
      · rw [ht_eq3]
        by_cases hb_eq3 : b = 3
        · subst hb_eq3; norm_num
        · have hb4 : 4 ≤ b := by omega
          zify [h1b, h2b] at hb4 ⊢; nlinarith only [hb4]
      · have ht4 : 4 ≤ t := by omega
        zify [h1t, h2t, h1b, h2b] at ht4 htb ⊢
        have hdiff : ((b : ℤ) - (t : ℤ)) * (((b : ℤ) - 2) * ((t : ℤ) - 2) - 2) ≥ 0 := by
          have ha : (0 : ℤ) ≤ (b : ℤ) - (t : ℤ) := by linarith only [htb]
          have hb_fac : (0 : ℤ) ≤ ((b : ℤ) - 2) * ((t : ℤ) - 2) - 2 := by nlinarith only [ht4, htb]
          nlinarith only [ha, hb_fac]
        nlinarith only [hdiff]
    have hL : b * (b - 1) * ((t - 2) * n ^ 2) < b * (b - 1) * (t * (t - 1) * S) :=
      Nat.mul_lt_mul_of_pos_left hstrict (Nat.mul_pos (by omega) (by omega))
    have hR : t * (t - 1) * (b * (b - 1) * S) ≤ t * (t - 1) * ((b - 2) * n ^ 2) :=
      Nat.mul_le_mul_left _ hsum
    have hM : t * (t - 1) * ((b - 2) * n ^ 2) ≤ b * (b - 1) * ((t - 2) * n ^ 2) := by
      calc t * (t - 1) * ((b - 2) * n ^ 2) = (t * (t - 1) * (b - 2)) * n ^ 2 := by ring
        _ ≤ (b * (b - 1) * (t - 2)) * n ^ 2 := Nat.mul_le_mul_right _ hmon
        _ = b * (b - 1) * ((t - 2) * n ^ 2) := by ring
    have heqS : b * (b - 1) * (t * (t - 1) * S) = t * (t - 1) * (b * (b - 1) * S) := by ring
    omega

/-- **THEOREM W8S-2 (AUTOMATIC `Kbig` HYBRID QUADRATIC `1-MOVE`, ZERO `b_max` CAP!):**
For EVERY `b ≥ 3` and EVERY linear hypergraph `K` on `Fin n` with `∀ A ∈ K, 3 ≤ A.card`:
if `b * (b - 1) * (∑ E ∈ K, E.card) ≤ (b - 2) * n ^ 2` AND `Kbig := K.filter (fun A => b < A.card)` satisfies
EITHER `Kbig.card ≤ n + 2 * (b + 1) * b` OR (`Kbig.card ≤ 2 * n ∧ 6 * (b + 1) ^ 2 * n ^ 4 ≤ b ^ 2 * (2 * n - Kbig.card) ^ 5`),
then **ALL OF `K` IS PROPERLY `n`-COLORABLE**! -/
theorem theorem_w8s_1move_hybrid_quad_with_big {n b : ℕ} (K : Finset (Finset (Fin n)))
    (hb3 : 3 ≤ b)
    (hsize : ∀ A ∈ K, 3 ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hsum : b * (b - 1) * (∑ E ∈ K, E.card) ≤ (b - 2) * n ^ 2)
    (hbig : (K.filter (fun A => b < A.card)).card ≤ n + 2 * (b + 1) * b ∨
      ((K.filter (fun A => b < A.card)).card ≤ 2 * n ∧
        6 * (b + 1) ^ 2 * n ^ 4 ≤ b ^ 2 * (2 * n - (K.filter (fun A => b < A.card)).card) ^ 5)) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let Kbig := K.filter (fun A => b < A.card)
  have hbig_sz : ∀ A ∈ Kbig, b + 1 ≤ A.card := fun A hA => by have := (mem_filter.mp hA).2; omega
  have hbig_lin : ∀ A ∈ Kbig, ∀ B ∈ Kbig, A ≠ B → (A ∩ B).card ≤ 1 :=
    fun A hA B hB hne => hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hne
  have hbig_col_f : ∃ c : Kbig → Fin n, ∀ A B : Kbig, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
    rcases hbig with hquad | ⟨h2n, hncs⟩
    · have hquad' : Kbig.card ≤ n + 2 * (b + 1) * b := hquad
      exact pair_color_of_card_le_quad Kbig (r := b + 1) (by omega) hbig_sz hbig_lin (by simpa using hquad')
    · exact theorem_ncs_pair_color Kbig (r := b + 1) (by omega) hbig_sz hbig_lin h2n (by simpa using hncs)
  obtain ⟨c0, hc0⟩ := hbig_col_f
  refine theorem_w8s_1move_hybrid_quad K hb3 hsize hlin
    ⟨fun A => c0 ⟨A.1, mem_filter.mpr A.2⟩, fun A B hAB hne =>
      hc0 ⟨A.1, mem_filter.mpr A.2⟩ ⟨B.1, mem_filter.mpr B.2⟩
        (fun h => hAB (Subtype.ext (congrArg (fun x : {X // X ∈ Kbig} => x.1) h))) hne⟩ hsum

/- **THEOREM W8S-3 (ZERO-`b_max`-CAP STAGE-2 `1-MOVE` FOR ALL `n ≥ 50`, `|K| ≤ 2n`):**
Drops the Stage-2 `|K| ≤ 2n` threshold from `n ≥ 92` ALL THE WAY DOWN TO **`n ≥ 50`**!
For EVERY `n ≥ 50`, EVERY `t0 ≥ 4` with `2 * t0^2 - t0 ≤ n`, and EVERY linear hypergraph `K` on `Fin n`
with `∀ A ∈ K, 3 ≤ A.card` and `K.card ≤ 2 * n`:
if `K.filter (fun A => t0 ≤ A.card)` is properly `n`-colorable, then **ALL OF `K` IS PROPERLY `n`-COLORABLE**! -/
set_option maxHeartbeats 800000 in
theorem theorem_w8s_1move_below_t0_2n_ge_50 {n t0 : ℕ} (K : Finset (Finset (Fin n)))
    (hn50 : 50 ≤ n) (ht0 : 4 ≤ t0) (hn_ge : 2 * t0 * t0 - t0 ≤ n)
    (hsize : ∀ A ∈ K, 3 ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (h2n : K.card ≤ 2 * n)
    (hhi_col : ∃ c : {A // A ∈ K ∧ t0 ≤ A.card} → Fin n,
      ∀ A B : {A // A ∈ K ∧ t0 ≤ A.card}, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let Kbig := K.filter (fun A => t0 ≤ A.card)
  obtain ⟨c0, hc0⟩ := hhi_col
  have hcol0 : ∃ c : Kbig → Fin n, ∀ A B : Kbig, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
    ⟨fun A => c0 ⟨A.1, mem_filter.mp A.2⟩, fun A B hAB hne =>
      hc0 ⟨A.1, mem_filter.mp A.2⟩ ⟨B.1, mem_filter.mp B.2⟩
        (fun h => hAB (Subtype.ext (congrArg (fun x : {X // X ∈ K ∧ t0 ≤ X.card} => x.1) h))) hne⟩
  rcases one_move_decreasing_color_or_stall_s K Kbig (filter_subset _ _) hcol0 with hcol |
    ⟨H', c, T, hbig_sub, hH'K, hTsdiff, hord, hc, hno0, hno1⟩
  · exact hcol
  · exfalso
    have hTK : T ∈ K := (mem_sdiff.mp hTsdiff).1
    have hTnot : T ∉ H' := (mem_sdiff.mp hTsdiff).2
    have ht3 : 3 ≤ T.card := hsize T hTK
    have ht_lt : T.card < t0 := by
      by_contra hge; push Not at hge
      exact hTnot (hbig_sub (mem_filter.mpr ⟨hTK, hge⟩))
    have hsize_ge : ∀ B ∈ H', T.card ≤ B.card := by
      intro B hB
      by_cases hBK : B ∈ Kbig
      · have := (mem_filter.mp hBK).2; omega
      · exact hord B (mem_sdiff.mpr ⟨hB, hBK⟩)
    obtain ⟨hd_le, hmain⟩ := one_move_sorted_stall_bound K H' T hH'K hTsdiff ht3 hsize_ge hlin c hc hno0 hno1
    let t := T.card
    let S := ∑ E ∈ H', E.card
    let D := ∑ v ∈ T, (H'.filter (fun B => v ∈ B)).card
    have htn : t ≤ n := by
      have h1 := card_le_card (subset_univ T)
      rw [card_univ, Fintype.card_fin] at h1; exact h1
    have hH'_lt : H'.card ≤ 2 * n - 1 := by
      have hsub : insert T H' ⊆ K := insert_subset hTK hH'K
      have hci := card_le_card hsub
      rw [card_insert_of_notMem hTnot] at hci; omega
    -- Cauchy-Schwarz + pair_count_le: `S^2 ≤ (2n - 1) * (n*(n - 1) + S)`!
    have hCS : S ^ 2 ≤ (2 * n - 1) * (n * (n - 1) + S) := by
      have hlin' : ∀ A ∈ H', ∀ B ∈ H', A ≠ B → (A ∩ B).card ≤ 1 :=
        fun A hA B hB hne => hlin A (hH'K hA) B (hH'K hB) hne
      have hpc := pair_count_le H' hlin'
      have hsq_eq : ∑ E ∈ H', E.card ^ 2 = (∑ E ∈ H', E.card * (E.card - 1)) + S := by
        dsimp only [S]; rw [← sum_add_distrib]
        refine sum_congr rfl fun E hE => ?_
        have hE1 : 1 ≤ E.card := by have := hsize E (hH'K hE); omega
        zify [hE1]; ring
      have hcs0 : S ^ 2 ≤ H'.card * ∑ E ∈ H', E.card ^ 2 := by
        have hR : ((∑ E ∈ H', (E.card : ℝ)) ^ 2) ≤ (H'.card : ℝ) * ∑ E ∈ H', (E.card : ℝ) ^ 2 := by
          have := sq_sum_le_card_mul_sum_sq (s := H') (f := fun E => (E.card : ℝ))
          simpa only [sq] using this
        exact_mod_cast hR
      calc S ^ 2 ≤ H'.card * ∑ E ∈ H', E.card ^ 2 := hcs0
        _ ≤ (2 * n - 1) * (n * (n - 1) + S) := Nat.mul_le_mul hH'_lt (by omega)
    have hD_mul : (t - 1) * D ≤ t * (n - t) := by
      dsimp only [D]; rw [mul_sum]
      calc ∑ v ∈ T, (t - 1) * (H'.filter (fun B => v ∈ B)).card
          ≤ ∑ _v ∈ T, (n - t) := sum_le_sum fun v hv => hd_le v hv
        _ = t * (n - t) := by rw [sum_const, smul_eq_mul]
    have hD_fl : D ≤ t * ((n - t) / (t - 1)) := by
      dsimp only [D]
      calc ∑ v ∈ T, (H'.filter (fun B => v ∈ B)).card
          ≤ ∑ _v ∈ T, ((n - t) / (t - 1)) := sum_le_sum fun v hv =>
              (Nat.le_div_iff_mul_le (by omega : 0 < t - 1)).mpr (by rw [Nat.mul_comm]; exact hd_le v hv)
        _ = t * ((n - t) / (t - 1)) := by rw [sum_const, smul_eq_mul]
    -- Helper: given `M_pos : 0 < M`, `L ≤ M * S`, `2 * L ≥ (2n-1) * M`, and
    -- `(2n-1) * (M^2 * n*(n-1) + M * L) < L^2`, we get `False`!
    have hquad_contra : ∀ (M L : ℤ), 0 < M → L ≤ M * (S : ℤ) →
        (2 * (n : ℤ) - 1) * M ≤ 2 * L →
        (2 * (n : ℤ) - 1) * (M ^ 2 * ((n : ℤ) * ((n : ℤ) - 1)) + M * L) < L ^ 2 → False := by
      intro M L hMp hLMS hlinL hstrictL
      have hCSz : (S : ℤ) ^ 2 ≤ (2 * (n : ℤ) - 1) * ((n : ℤ) * ((n : ℤ) - 1) + (S : ℤ)) := by
        have h1n : 1 ≤ n := by omega
        have h12n : 1 ≤ 2 * n := by omega
        zify [h1n, h12n] at hCS; exact hCS
      have hM2 : (M * (S : ℤ)) ^ 2 ≤ (2 * (n : ℤ) - 1) * (M ^ 2 * ((n : ℤ) * ((n : ℤ) - 1)) + M * (M * (S : ℤ))) := by
        have hM2p : 0 ≤ M ^ 2 := sq_nonneg M
        have := mul_le_mul_of_nonneg_left hCSz hM2p
        linarith only [this]
      have hdiff_nn : 0 ≤ (M * (S : ℤ) - L) * ((M * (S : ℤ) + L) - (2 * (n : ℤ) - 1) * M) := by
        have h1 : 0 ≤ M * (S : ℤ) - L := by linarith only [hLMS]
        have h2 : 0 ≤ (M * (S : ℤ) + L) - (2 * (n : ℤ) - 1) * M := by linarith only [hLMS, hlinL]
        nlinarith only [h1, h2]
      nlinarith only [hM2, hstrictL, hdiff_nn]
    -- No-floor lower bound on `t * (t - 1) * S` in `ℤ`!
    have hnofl : ((t : ℤ) - 2) * (n : ℤ) ^ 2 + 2 * (t : ℤ) ^ 2 * (n : ℤ) - (t : ℤ) ^ 3 ≤
        (t : ℤ) * ((t : ℤ) - 1) * (S : ℤ) := by
      have h1 : (t - 1) * (2 * n * n) ≤ (t - 1) * (t * S + (n - t) * D) :=
        Nat.mul_le_mul_left (t - 1) hmain
      have h2 : (t - 1) * ((n - t) * D) ≤ (n - t) * (t * (n - t)) := by
        calc (t - 1) * ((n - t) * D) = (n - t) * ((t - 1) * D) := by ring
          _ ≤ (n - t) * (t * (n - t)) := Nat.mul_le_mul_left (n - t) hD_mul
      have h3 : (t - 1) * (2 * n * n) ≤ (t - 1) * (t * S) + (n - t) * (t * (n - t)) := by
        rw [Nat.mul_add] at h1; omega
      have h1t : 1 ≤ t := by omega
      zify [h1t, htn] at h3
      linarith only [h3]
    have hnt_ge : 2 * (t + 1) * (t + 1) - (t + 1) ≤ n := by
      have h1 : t + 1 ≤ t0 := by omega
      have h2 : (t + 1) * (2 * (t + 1) - 1) ≤ t0 * (2 * t0 - 1) :=
        Nat.mul_le_mul h1 (by omega)
      have he1 : 2 * (t + 1) * (t + 1) - (t + 1) = (t + 1) * (2 * (t + 1) - 1) := by
        zify [show 1 ≤ 2 * (t + 1) by omega, show t + 1 ≤ 2 * (t + 1) * (t + 1) by nlinarith]; ring
      have he2 : 2 * t0 * t0 - t0 = t0 * (2 * t0 - 1) := by
        zify [show 1 ≤ 2 * t0 by omega, show t0 ≤ 2 * t0 * t0 by nlinarith]; ring
      omega
    -- Case split on `t = 3`, `t = 4`, `t = 5`, `t ≥ 6`!
    by_cases ht3' : t = 3
    · have hL : (n : ℤ) ^ 2 + 18 * (n : ℤ) - 27 ≤ 6 * (S : ℤ) := by
        rw [ht3'] at hnofl; push_cast at hnofl; linarith only [hnofl]
      set d : ℤ := (n : ℤ) - 45 with hd_def
      have hd : 0 ≤ d := by omega
      have hn_eq : (n : ℤ) = 45 + d := by linarith only [hd_def]
      refine hquad_contra 6 ((n : ℤ) ^ 2 + 18 * (n : ℤ) - 27) (by norm_num) hL ?_ ?_
      · rw [hn_eq]
        have heq : 2 * ((45 + d) ^ 2 + 18 * (45 + d) - 27) - (2 * (45 + d) - 1) * 6 =
            5082 + 204 * d + 2 * d ^ 2 := by ring
        have hpos : 0 ≤ 5082 + 204 * d + 2 * d ^ 2 := by positivity
        linarith only [heq, hpos]
      · rw [hn_eq]
        have heq : ((45 + d) ^ 2 + 18 * (45 + d) - 27) ^ 2 -
            (2 * (45 + d) - 1) * (6 ^ 2 * ((45 + d) * ((45 + d) - 1)) +
              6 * ((45 + d) ^ 2 + 18 * (45 + d) - 27)) =
            41472 + 87444 * d + 5838 * d ^ 2 + 132 * d ^ 3 + d ^ 4 := by ring
        have hpos : 0 < 41472 + 87444 * d + 5838 * d ^ 2 + 132 * d ^ 3 + d ^ 4 := by positivity
        linarith only [heq, hpos]
    · by_cases ht4' : t = 4
      · have hL : 2 * (n : ℤ) ^ 2 + 32 * (n : ℤ) - 64 ≤ 12 * (S : ℤ) := by
          rw [ht4'] at hnofl; push_cast at hnofl; linarith only [hnofl]
        set d : ℤ := (n : ℤ) - 50 with hd_def
        have hd : 0 ≤ d := by omega
        have hn_eq : (n : ℤ) = 50 + d := by linarith only [hd_def]
        refine hquad_contra 12 (2 * (n : ℤ) ^ 2 + 32 * (n : ℤ) - 64) (by norm_num) hL ?_ ?_
        · rw [hn_eq]
          have heq : 2 * (2 * (50 + d) ^ 2 + 32 * (50 + d) - 64) - (2 * (50 + d) - 1) * 12 =
              11884 + 440 * d + 4 * d ^ 2 := by ring
          have hpos : 0 ≤ 11884 + 440 * d + 4 * d ^ 2 := by positivity
          linarith only [heq, hpos]
        · rw [hn_eq]
          have heq : (2 * (50 + d) ^ 2 + 32 * (50 + d) - 64) ^ 2 -
              (2 * (50 + d) - 1) * (12 ^ 2 * ((50 + d) * ((50 + d) - 1)) +
                12 * (2 * (50 + d) ^ 2 + 32 * (50 + d) - 64)) =
              27328 + 483280 * d + 29256 * d ^ 2 + 592 * d ^ 3 + 4 * d ^ 4 := by ring
          have hpos : 0 < 27328 + 483280 * d + 29256 * d ^ 2 + 592 * d ^ 3 + 4 * d ^ 4 := by positivity
          linarith only [heq, hpos]
      · by_cases ht5' : t = 5
        · have hn66 : 66 ≤ n := by rw [ht5'] at hnt_ge; omega
          by_cases hn66' : n = 66
          · have hD75 : D ≤ 75 := by
              have h1 := hD_fl; rw [ht5', hn66'] at h1; norm_num at h1; exact h1
            have h5S : 4137 ≤ 5 * S := by
              have h1 : 2 * n * n ≤ t * S + (n - t) * D := hmain
              rw [ht5', hn66'] at h1; omega
            refine hquad_contra 5 4137 (by norm_num) (by exact_mod_cast h5S) ?_ ?_
            · rw [hn66']; norm_num
            · rw [hn66']; norm_num
          · by_cases hn67' : n = 67
            · have hD75 : D ≤ 75 := by
                have h1 := hD_fl; rw [ht5', hn67'] at h1; norm_num at h1; exact h1
              have h5S : 4328 ≤ 5 * S := by
                have h1 : 2 * n * n ≤ t * S + (n - t) * D := hmain
                rw [ht5', hn67'] at h1; omega
              refine hquad_contra 5 4328 (by norm_num) (by exact_mod_cast h5S) ?_ ?_
              · rw [hn67']; norm_num
              · rw [hn67']; norm_num
            · have hn68 : 68 ≤ n := by omega
              have hL : 3 * (n : ℤ) ^ 2 + 50 * (n : ℤ) - 125 ≤ 20 * (S : ℤ) := by
                rw [ht5'] at hnofl; push_cast at hnofl; linarith only [hnofl]
              set d : ℤ := (n : ℤ) - 68 with hd_def
              have hd : 0 ≤ d := by omega
              have hn_eq : (n : ℤ) = 68 + d := by linarith only [hd_def]
              refine hquad_contra 20 (3 * (n : ℤ) ^ 2 + 50 * (n : ℤ) - 125) (by norm_num) hL ?_ ?_
              · rw [hn_eq]
                have heq : 2 * (3 * (68 + d) ^ 2 + 50 * (68 + d) - 125) - (2 * (68 + d) - 1) * 20 =
                    31594 + 876 * d + 6 * d ^ 2 := by ring
                have hpos : 0 ≤ 31594 + 876 * d + 6 * d ^ 2 := by positivity
                linarith only [heq, hpos]
              · rw [hn_eq]
                have heq : (3 * (68 + d) ^ 2 + 50 * (68 + d) - 125) ^ 2 -
                    (2 * (68 + d) - 1) * (20 ^ 2 * ((68 + d) * ((68 + d) - 1)) +
                      20 * (3 * (68 + d) ^ 2 + 50 * (68 + d) - 125)) =
                    1698709 + 2849372 * d + 124226 * d ^ 2 + 1828 * d ^ 3 + 9 * d ^ 4 := by ring
                have hpos : 0 < 1698709 + 2849372 * d + 124226 * d ^ 2 + 1828 * d ^ 3 + 9 * d ^ 4 := by positivity
                linarith only [heq, hpos]
        · -- `t ≥ 6`: ALL 31 polynomial coefficients strictly positive in `(u, d) ≥ 0`!
          have ht6 : 6 ≤ t := by omega
          set u : ℤ := (t : ℤ) - 6 with hu_def
          have hu : 0 ≤ u := by omega
          have ht_eq : (t : ℤ) = 6 + u := by linarith only [hu_def]
          set d : ℤ := (n : ℤ) - (2 * ((t : ℤ) + 1) ^ 2 - ((t : ℤ) + 1)) with hd_def
          have hd : 0 ≤ d := by
            have hsub_le : t + 1 ≤ 2 * (t + 1) * (t + 1) := by nlinarith
            zify [hsub_le] at hnt_ge
            have : (2 * ((t : ℤ) + 1) * ((t : ℤ) + 1) - ((t : ℤ) + 1)) =
                2 * ((t : ℤ) + 1) ^ 2 - ((t : ℤ) + 1) := by ring
            linarith only [hnt_ge, this, hd_def]
          have hn_eq : (n : ℤ) = 2 * ((6 + u) + 1) ^ 2 - ((6 + u) + 1) + d := by
            rw [← ht_eq]; linarith only [hd_def]
          have hMp : (0 : ℤ) < (t : ℤ) * ((t : ℤ) - 1) := by nlinarith only [ht_eq, hu]
          refine hquad_contra ((t : ℤ) * ((t : ℤ) - 1))
            (((t : ℤ) - 2) * (n : ℤ) ^ 2 + 2 * (t : ℤ) ^ 2 * (n : ℤ) - (t : ℤ) ^ 3) hMp hnofl ?_ ?_
          · rw [ht_eq, hn_eq]
            have heq : 2 * (((6 + u) - 2) * (2 * ((6 + u) + 1) ^ 2 - ((6 + u) + 1) + d) ^ 2 +
                2 * (6 + u) ^ 2 * (2 * ((6 + u) + 1) ^ 2 - ((6 + u) + 1) + d) - (6 + u) ^ 3) -
                (2 * (2 * ((6 + u) + 1) ^ 2 - ((6 + u) + 1) + d) - 1) * ((6 + u) * ((6 + u) - 1)) =
                73490 + 60303 * u + 19589 * u ^ 2 + 3154 * u ^ 3 + 252 * u ^ 4 + 8 * u ^ 5 +
                1540 * d + 822 * u * d + 142 * u ^ 2 * d + 8 * u ^ 3 * d + 8 * d ^ 2 + 2 * u * d ^ 2 := by ring
            have hpos : 0 ≤ 73490 + 60303 * u + 19589 * u ^ 2 + 3154 * u ^ 3 + 252 * u ^ 4 + 8 * u ^ 5 +
                1540 * d + 822 * u * d + 142 * u ^ 2 * d + 8 * u ^ 3 * d + 8 * d ^ 2 + 2 * u * d ^ 2 := by positivity
            linarith only [heq, hpos]
          · rw [ht_eq, hn_eq]
            have heq : (((6 + u) - 2) * (2 * ((6 + u) + 1) ^ 2 - ((6 + u) + 1) + d) ^ 2 +
                2 * (6 + u) ^ 2 * (2 * ((6 + u) + 1) ^ 2 - ((6 + u) + 1) + d) - (6 + u) ^ 3) ^ 2 -
                (2 * (2 * ((6 + u) + 1) ^ 2 - ((6 + u) + 1) + d) - 1) *
                  (((6 + u) * ((6 + u) - 1)) ^ 2 *
                    ((2 * ((6 + u) + 1) ^ 2 - ((6 + u) + 1) + d) *
                      ((2 * ((6 + u) + 1) ^ 2 - ((6 + u) + 1) + d) - 1)) +
                    ((6 + u) * ((6 + u) - 1)) *
                      (((6 + u) - 2) * (2 * ((6 + u) + 1) ^ 2 - ((6 + u) + 1) + d) ^ 2 +
                        2 * (6 + u) ^ 2 * (2 * ((6 + u) + 1) ^ 2 - ((6 + u) + 1) + d) - (6 + u) ^ 3)) =
                8672800 + 33526170 * u + 34499692 * u ^ 2 + 17550684 * u ^ 3 + 5277653 * u ^ 4 +
                1005059 * u ^ 5 + 123215 * u ^ 6 + 9466 * u ^ 7 + 416 * u ^ 8 + 8 * u ^ 9 +
                12197500 * d + 17646780 * u * d + 10875411 * u ^ 2 * d + 3746792 * u ^ 3 * d +
                791941 * u ^ 4 * d + 105418 * u ^ 5 * d + 8646 * u ^ 6 * d + 400 * u ^ 7 * d + 8 * u ^ 8 * d +
                397260 * d ^ 2 + 442802 * u * d ^ 2 + 200736 * u ^ 2 * d ^ 2 + 47517 * u ^ 3 * d ^ 2 +
                6211 * u ^ 4 * d ^ 2 + 426 * u ^ 5 * d ^ 2 + 12 * u ^ 6 * d ^ 2 +
                4360 * d ^ 3 + 3508 * u * d ^ 3 + 1028 * u ^ 2 * d ^ 3 + 130 * u ^ 3 * d ^ 3 + 6 * u ^ 4 * d ^ 3 +
                16 * d ^ 4 + 8 * u * d ^ 4 + u ^ 2 * d ^ 4 := by ring
            have hpos : 0 < 8672800 + 33526170 * u + 34499692 * u ^ 2 + 17550684 * u ^ 3 + 5277653 * u ^ 4 +
                1005059 * u ^ 5 + 123215 * u ^ 6 + 9466 * u ^ 7 + 416 * u ^ 8 + 8 * u ^ 9 +
                12197500 * d + 17646780 * u * d + 10875411 * u ^ 2 * d + 3746792 * u ^ 3 * d +
                791941 * u ^ 4 * d + 105418 * u ^ 5 * d + 8646 * u ^ 6 * d + 400 * u ^ 7 * d + 8 * u ^ 8 * d +
                397260 * d ^ 2 + 442802 * u * d ^ 2 + 200736 * u ^ 2 * d ^ 2 + 47517 * u ^ 3 * d ^ 2 +
                6211 * u ^ 4 * d ^ 2 + 426 * u ^ 5 * d ^ 2 + 12 * u ^ 6 * d ^ 2 +
                4360 * d ^ 3 + 3508 * u * d ^ 3 + 1028 * u ^ 2 * d ^ 3 + 130 * u ^ 3 * d ^ 3 + 6 * u ^ 4 * d ^ 3 +
                16 * d ^ 4 + 8 * u * d ^ 4 + u ^ 2 * d ^ 4 := by positivity
            linarith only [heq, hpos]

/-- **THEOREM W8S-4 (ZERO-`b_max`-CAP SMALL-`Kbig` `|K| ≤ 2n` CLOSURE FOR ALL `n ≥ 50`!):**
For EVERY `n ≥ 50`, EVERY `t0 ≥ 4` with `2 * t0^2 - t0 ≤ n`, EVERY linear hypergraph `K` on `Fin n`
with `∀ A ∈ K, 3 ≤ A.card` and `K.card ≤ 2 * n`:
if `(K.filter (fun A => t0 ≤ A.card)).card ≤ n + 2 * t0 * (t0 - 1)`, then **ALL OF `K` IS PROPERLY `n`-COLORABLE**! -/
theorem theorem_w8s_2n_small_hi_all_n_ge_50 {n t0 : ℕ} (K : Finset (Finset (Fin n)))
    (hn50 : 50 ≤ n) (ht0 : 4 ≤ t0) (hn_ge : 2 * t0 * t0 - t0 ≤ n)
    (hsize : ∀ A ∈ K, 3 ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (h2n : K.card ≤ 2 * n)
    (hhi : (K.filter (fun A => t0 ≤ A.card)).card ≤ n + 2 * t0 * (t0 - 1)) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let Kbig := K.filter (fun A => t0 ≤ A.card)
  have hcol_big : ∃ c : Kbig → Fin n, ∀ A B : Kbig, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
    pair_color_of_card_le_quad Kbig (by omega)
      (fun A hA => (mem_filter.mp hA).2)
      (fun A hA B hB hne => hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hne)
      (by
        have heq : 2 * t0 * t0 - 2 * t0 = 2 * t0 * (t0 - 1) := by
          zify [show 1 ≤ t0 by omega, show 2 * t0 ≤ 2 * t0 * t0 by nlinarith]; ring
        omega)
  obtain ⟨c0, hc0⟩ := hcol_big
  refine theorem_w8s_1move_below_t0_2n_ge_50 K hn50 ht0 hn_ge hsize hlin h2n
    ⟨fun A => c0 ⟨A.1, mem_filter.mpr A.2⟩, fun A B hAB hne =>
      hc0 ⟨A.1, mem_filter.mpr A.2⟩ ⟨B.1, mem_filter.mpr B.2⟩
        (fun h => hAB (Subtype.ext (congrArg (fun x : {X // X ∈ Kbig} => x.1) h))) hne⟩

end E19Wave8Sorted

namespace E19Wave8

open Finset Matrix E19Wave5
open scoped Classical

/- ## Section 2: Giant-Free Stage-1 Pair-Coloring & Universal `|K| ≤ 2n` Closures (`n ≥ 92`) -/

section SpectralW8

variable (disjGraph : ∀ {n : ℕ} (H : Finset (Finset (Fin n))),
  SimpleGraph {A : Finset (Fin n) // A ∈ H})
variable (hDG : ∀ {n : ℕ} (H : Finset (Finset (Fin n))) (A B : {A : Finset (Fin n) // A ∈ H}),
  (disjGraph H).Adj A B ↔ A ≠ B ∧ Disjoint A.1 B.1)

/-- Ordered-pair counting inside `V \ A0` (reused for Section 3 & Mission 8B). -/
lemma complement_pair_count_le_w8 {n : ℕ} (H : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    {A0 : Finset (Fin n)} (hA0 : A0 ∈ H) :
    ∑ B ∈ H.erase A0, (B.card - 1) * (B.card - 2) ≤ (n - A0.card) * (n - A0.card - 1) := by
  let W : Finset (Fin n) := Finset.univ \ A0
  have hW_card : W.card = n - A0.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A0), Finset.card_univ, Fintype.card_fin]
  have hpw : ((H.erase A0) : Set (Finset (Fin n))).PairwiseDisjoint (fun B => (B \ A0).offDiag) := by
    intro B1 hB1 B2 hB2 hne
    change Disjoint (B1 \ A0).offDiag (B2 \ A0).offDiag
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    obtain ⟨hu1, hv1, huv⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hu2, hv2, _⟩ := Finset.mem_offDiag.mp h2
    have hsub : ({u, v} : Finset (Fin n)) ⊆ B1 ∩ B2 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hu1).1, (Finset.mem_sdiff.mp hu2).1⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hv1).1, (Finset.mem_sdiff.mp hv2).1⟩
    have h2' : 2 ≤ (B1 ∩ B2).card := (Finset.card_pair huv) ▸ Finset.card_le_card hsub
    have := hlin B1 (Finset.mem_of_mem_erase hB1) B2 (Finset.mem_of_mem_erase hB2) hne
    omega
  have hsub : (H.erase A0).biUnion (fun B => (B \ A0).offDiag) ⊆ W.offDiag := by
    rintro ⟨u, v⟩ h
    obtain ⟨B, _, hB⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.mp hB
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, (Finset.mem_sdiff.mp hu).2⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hv).2⟩, huv⟩
  have hterm : ∀ B ∈ H.erase A0, (B.card - 1) * (B.card - 2) ≤ ((B \ A0).offDiag).card := by
    intro B hB
    rw [Finset.offDiag_card]
    have hinter : (B ∩ A0).card ≤ 1 := by
      rw [Finset.inter_comm]
      exact hlin A0 hA0 B (Finset.mem_of_mem_erase hB) (Finset.mem_erase.mp hB).1.symm
    have hsdiff : B.card - 1 ≤ (B \ A0).card := by
      have h1 : (B \ A0).card + (B ∩ A0).card = B.card := Finset.card_sdiff_add_card_inter B A0
      omega
    have h1 : (B.card - 1) * (B.card - 2) ≤ (B \ A0).card * ((B \ A0).card - 1) :=
      Nat.mul_le_mul hsdiff (by omega)
    have h2 : (B \ A0).card * ((B \ A0).card - 1) = (B \ A0).card * (B \ A0).card - (B \ A0).card := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  calc ∑ B ∈ H.erase A0, (B.card - 1) * (B.card - 2)
      ≤ ∑ B ∈ H.erase A0, ((B \ A0).offDiag).card := Finset.sum_le_sum hterm
    _ = ((H.erase A0).biUnion (fun B => (B \ A0).offDiag)).card := (Finset.card_biUnion hpw).symm
    _ ≤ W.offDiag.card := Finset.card_le_card hsub
    _ = (n - A0.card) * (n - A0.card - 1) := by
          rw [Finset.offDiag_card, hW_card]
          exact (by rw [Nat.mul_sub_left_distrib, mul_one] :
            (n - A0.card) * (n - A0.card - 1) = (n - A0.card) * (n - A0.card) - (n - A0.card)).symm

/-- Weighted hit-sum bound on any `HitSet ⊆ H.erase A0` whose blocks all meet `A0`. -/
lemma weighted_hit_sum_le_w8 {n : ℕ} (H HitSet : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    {A0 : Finset (Fin n)} (hA0 : A0 ∈ H)
    (hsub : HitSet ⊆ H.erase A0)
    (hmeet : ∀ B ∈ HitSet, (A0 ∩ B).Nonempty) :
    ∑ B ∈ HitSet, (B.card - 1) ≤ A0.card * (n - A0.card) := by
  have hloc : ∀ v ∈ A0, ∑ B ∈ HitSet.filter (fun B => v ∈ B), (B.card - 1) ≤ n - A0.card := by
    intro v hvA0
    let F := HitSet.filter (fun B => v ∈ B)
    have hpw : (F : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v) := by
      intro B1 hB1 B2 hB2 hne
      change Disjoint (B1.erase v) (B2.erase v)
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨huv, hu1'⟩ := Finset.mem_erase.mp hu1
      obtain ⟨_, hu2'⟩ := Finset.mem_erase.mp hu2
      have hsub2 : ({v, u} : Finset (Fin n)) ⊆ B1 ∩ B2 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hB1).2, (Finset.mem_filter.mp hB2).2⟩
        · exact Finset.mem_inter.mpr ⟨hu1', hu2'⟩
      have h2 : 2 ≤ (B1 ∩ B2).card := (Finset.card_pair (Ne.symm huv)) ▸ Finset.card_le_card hsub2
      have := hlin B1 (Finset.mem_of_mem_erase (hsub (Finset.mem_filter.mp hB1).1))
        B2 (Finset.mem_of_mem_erase (hsub (Finset.mem_filter.mp hB2).1)) hne
      omega
    have hsubW : F.biUnion (fun B => B.erase v) ⊆ Finset.univ \ A0 := by
      intro u hu
      obtain ⟨B, hBF, huB⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨huv, huB'⟩ := Finset.mem_erase.mp huB
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huA0 => ?_⟩
      have hsub2 : ({v, u} : Finset (Fin n)) ⊆ A0 ∩ B := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hvA0, (Finset.mem_filter.mp hBF).2⟩
        · exact Finset.mem_inter.mpr ⟨huA0, huB'⟩
      have h2 : 2 ≤ (A0 ∩ B).card := (Finset.card_pair (Ne.symm huv)) ▸ Finset.card_le_card hsub2
      have hBne : B ≠ A0 := (Finset.mem_erase.mp (hsub (Finset.mem_filter.mp hBF).1)).1
      have := hlin A0 hA0 B (Finset.mem_of_mem_erase (hsub (Finset.mem_filter.mp hBF).1)) hBne.symm
      omega
    calc ∑ B ∈ F, (B.card - 1)
        = ∑ B ∈ F, (B.erase v).card := Finset.sum_congr rfl fun B hB =>
            (Finset.card_erase_of_mem (Finset.mem_filter.mp hB).2).symm
      _ = (F.biUnion (fun B => B.erase v)).card := (Finset.card_biUnion hpw).symm
      _ ≤ (Finset.univ \ A0).card := Finset.card_le_card hsubW
      _ = n - A0.card := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ A0), Finset.card_univ, Fintype.card_fin]
  calc ∑ B ∈ HitSet, (B.card - 1)
      ≤ ∑ B ∈ HitSet, ∑ v ∈ A0, if v ∈ B then (B.card - 1) else 0 := by
          refine Finset.sum_le_sum fun B hB => ?_
          obtain ⟨v, hv⟩ := hmeet B hB
          have h1 := Finset.single_le_sum (f := fun w : Fin n => if w ∈ B then B.card - 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_inter.mp hv).1
          simpa [(Finset.mem_inter.mp hv).2] using h1
    _ = ∑ v ∈ A0, ∑ B ∈ HitSet, if v ∈ B then (B.card - 1) else 0 := Finset.sum_comm
    _ = ∑ v ∈ A0, ∑ B ∈ HitSet.filter (fun B => v ∈ B), (B.card - 1) :=
          Finset.sum_congr rfl fun v _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ _v ∈ A0, (n - A0.card) := Finset.sum_le_sum hloc
    _ = A0.card * (n - A0.card) := by simp

private lemma prod_sub_le_of_le_half_w8 (n a b : ℕ) (hab : a ≤ b) (h2bn : 2 * b ≤ n) :
    a * (n - a) ≤ b * (n - b) := by
  zify [show a ≤ n by omega, show b ≤ n by omega] at hab h2bn ⊢
  nlinarith

/- **THEOREM W8-3 (10-LINE GIANT-FREE STAGE-1 PAIR-COLORING FOR ALL `t0 ≥ 3`, `n ≤ 2*t0^2 + 3*t0`)**:
Every linear hypergraph `H` on `Fin n` with `3 ≤ t0`, `n ≤ 2 * t0^2 + 3 * t0`, `H.card ≤ 2 * n`,
and `∀ A ∈ H, t0 ≤ A.card ∧ A.card ≤ 2 * t0 - 3` is properly `n`-colorable by pairs alone!
(Pure `(t0 - 2)^2 + 5 > 0` identity — ZERO case splits, ALL `t0 ≥ 3`!) -/
include disjGraph hDG in
theorem theorem_w8_pair_color_t0_band_aux {n t0 : ℕ} (H : Finset (Finset (Fin n)))
    (ht0 : 3 ≤ t0) (hn_hi : n ≤ 2 * t0 * t0 + 3 * t0)
    (hlo : ∀ A ∈ H, t0 ≤ A.card) (hhi : ∀ A ∈ H, A.card ≤ 2 * t0 - 3)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : H.card ≤ 2 * n) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  by_cases hn_cut : n ≤ 2 * t0 * t0 - t0 - 1
  · exact pair_color_of_n_le_cutoff_aux disjGraph hDG H ht0 hn_cut hlo hlin
  · have hn_lo : 2 * t0 * t0 - t0 ≤ n := by omega
    have h2bn : 2 * (2 * t0 - 3) ≤ n := by
      have h1 : 5 * t0 ≤ 2 * t0 * t0 := by nlinarith
      omega
    have hno_viol : ∀ F ⊆ H, F.card + (disjGraph F).oddComponents.ncard ≤ 2 * n := by
      intro F hFH
      by_contra hgt
      have hviol : 2 * n + 1 ≤ F.card + (disjGraph F).oddComponents.ncard := by omega
      have hF_lo : ∀ A ∈ F, t0 ≤ A.card := fun A hA => hlo A (hFH hA)
      have hF_hi : ∀ A ∈ F, A.card ≤ 2 * t0 - 3 := fun A hA => hhi A (hFH hA)
      have hF_lin : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1 :=
        fun A hA B hB hne => hlin A (hFH hA) B (hFH hB) hne
      obtain ⟨Cstar, hadd, hRlt, hp_ge, hk_ge, _, _, _, _, _⟩ :=
        violator_lower_bounds disjGraph hDG F (by omega) hF_lo hF_lin hviol
      let V := {A : Finset (Fin n) // A ∈ F}
      let Comp := (disjGraph F).ConnectedComponent
      let k : ℕ := Fintype.card Cstar.supp
      let R : ℕ := F.card - k
      change k + R = F.card at hadd
      change R < n at hRlt
      change 2 * t0 * (t0 - 1) ≤ n - R at hp_ge
      change 2 * (n - R) + 1 ≤ k at hk_ge
      let oddOther : Set Comp := (disjGraph F).oddComponents \ {Cstar}
      have heven := card_add_oddComponents_even disjGraph F
      have hviol2 : 2 * n + 2 ≤ F.card + (disjGraph F).oddComponents.ncard := by
        rcases heven with ⟨q, hq⟩; omega
      have hodd_le : (disjGraph F).oddComponents.ncard ≤ 1 + oddOther.ncard := by
        have hsub : (disjGraph F).oddComponents ⊆ insert Cstar oddOther := by
          intro C hC; exact if hEq : C = Cstar then Or.inl hEq else Or.inr ⟨hC, hEq⟩
        exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)).trans (by omega)
      have hTB_odd : 2 * n + 1 ≤ k + R + oddOther.ncard := by omega
      have hF_le_2n : F.card ≤ 2 * n := (Finset.card_le_card hFH).trans hcard
      have hR_pos : 1 ≤ R := by omega
      let Cfin : Finset (Finset (Fin n)) := F.filter (fun A => ∃ hA : A ∈ F, (⟨A, hA⟩ : V) ∈ Cstar.supp)
      have hCfin_sub : Cfin ⊆ F := Finset.filter_subset _ _
      have hCfin_card : Cfin.card = k := by
        refine Finset.card_bij (fun A hA =>
          (⟨⟨A, (Finset.mem_filter.mp hA).1⟩, (Finset.mem_filter.mp hA).2.choose_spec⟩ : Cstar.supp))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg (fun e : Cstar.supp => e.1.1) h)
          (fun e _ => ⟨e.1.1, Finset.mem_filter.mpr ⟨e.1.2, ⟨e.1.2, e.2⟩⟩, Subtype.ext (Subtype.ext rfl)⟩)
      have hRset_ne : (F \ Cfin).Nonempty := by
        refine Finset.card_pos.mp ?_
        rw [Finset.card_sdiff_of_subset hCfin_sub, hCfin_card]; omega
      obtain ⟨A0, hA0_sdiff⟩ := hRset_ne
      have hA0F : A0 ∈ F := (Finset.mem_sdiff.mp hA0_sdiff).1
      have hA0_notCfin : A0 ∉ Cfin := (Finset.mem_sdiff.mp hA0_sdiff).2
      let vA0 : V := ⟨A0, hA0F⟩
      let C0 : Comp := (disjGraph F).connectedComponentMk vA0
      have hC0_ne : C0 ≠ Cstar := fun hEq =>
        hA0_notCfin (Finset.mem_filter.mpr ⟨hA0F, ⟨hA0F, (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar vA0).mpr hEq⟩⟩)
      let OtherOddFin : Finset Comp := Finset.univ.filter (fun C : Comp => C ∈ oddOther ∧ C ≠ C0)
      have hOtherOdd_card : oddOther.ncard - 1 ≤ OtherOddFin.card := by
        have hset : (OtherOddFin : Set Comp) = oddOther \ {C0} := by
          ext C; simp only [OtherOddFin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_sdiff, Set.mem_singleton_iff]
        have hsub : oddOther ⊆ insert C0 (oddOther \ {C0}) := by
          intro C hC; exact if hEq : C = C0 then Or.inl hEq else Or.inr ⟨hC, hEq⟩
        have h1 : oddOther.ncard ≤ (oddOther \ {C0}).ncard + 1 :=
          (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
        rw [← hset, Set.ncard_coe_finset] at h1; omega
      let rep : Comp → Finset (Fin n) := fun C => (C.nonempty_supp.choose : V).1
      let RepSet : Finset (Finset (Fin n)) := OtherOddFin.image rep
      have hrep_inj : Set.InjOn rep (OtherOddFin : Set Comp) := by
        intro C1 _ C2 _ hEq
        have hm1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C1 C1.nonempty_supp.choose).mp C1.nonempty_supp.choose_spec
        have hm2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C2 C2.nonempty_supp.choose).mp C2.nonempty_supp.choose_spec
        have hv : C1.nonempty_supp.choose = C2.nonempty_supp.choose := Subtype.ext hEq
        rw [← hm1, ← hm2, hv]
      have hRep_card : RepSet.card = OtherOddFin.card := Finset.card_image_of_injOn hrep_inj
      have hDisj_CR : Disjoint Cfin RepSet := by
        rw [Finset.disjoint_left]
        intro B hBC hBR
        obtain ⟨C, hCmem, hBeq⟩ := Finset.mem_image.mp hBR
        have hCne : C ≠ Cstar := (Finset.mem_filter.mp hCmem).2.1.2
        have hBF : B ∈ F := hCfin_sub hBC
        have hB_in_Cstar : (⟨B, hBF⟩ : V) ∈ Cstar.supp := (Finset.mem_filter.mp hBC).2.choose_spec
        have hrep_eq : C.nonempty_supp.choose = (⟨B, hBF⟩ : V) := Subtype.ext hBeq
        have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨B, hBF⟩).mp hB_in_Cstar
        have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp C.nonempty_supp.choose_spec
        rw [hrep_eq] at h2; exact hCne (h2.symm.trans h1)
      let HitSet : Finset (Finset (Fin n)) := Cfin ∪ RepSet
      have hHit_sub : HitSet ⊆ F.erase A0 := by
        intro B hB
        rcases Finset.mem_union.mp hB with hBC | hBR
        · exact Finset.mem_erase.mpr ⟨fun hEq => hA0_notCfin (hEq ▸ hBC), hCfin_sub hBC⟩
        · obtain ⟨C, hCmem, rfl⟩ := Finset.mem_image.mp hBR
          have hCne0 : C ≠ C0 := (Finset.mem_filter.mp hCmem).2.2
          refine Finset.mem_erase.mpr ⟨fun hEq => ?_, C.nonempty_supp.choose.2⟩
          have hv : C.nonempty_supp.choose = vA0 := Subtype.ext hEq
          have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp C.nonempty_supp.choose_spec
          rw [hv] at h2; exact hCne0 h2.symm
      have hHit_meet : ∀ B ∈ HitSet, (A0 ∩ B).Nonempty := by
        intro B hB
        have hBF : B ∈ F := Finset.mem_of_mem_erase (hHit_sub hB)
        have hBne : B ≠ A0 := (Finset.mem_erase.mp (hHit_sub hB)).1
        have hdiff : C0 ≠ (disjGraph F).connectedComponentMk (⟨B, hBF⟩ : V) := by
          rcases Finset.mem_union.mp hB with hBC | hBR
          · have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨B, hBF⟩).mp (Finset.mem_filter.mp hBC).2.choose_spec
            rw [h1]; exact hC0_ne
          · obtain ⟨C, hCmem, hBeq⟩ := Finset.mem_image.mp hBR
            have hCne0 : C ≠ C0 := (Finset.mem_filter.mp hCmem).2.2
            have hv : C.nonempty_supp.choose = (⟨B, hBF⟩ : V) := Subtype.ext hBeq
            have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp C.nonempty_supp.choose_spec
            rw [hv] at h2; rw [h2]; exact hCne0.symm
        have hnadj : ¬ (disjGraph F).Adj vA0 ⟨B, hBF⟩ := fun hadj =>
          hdiff (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)
        by_contra hnot
        have hdisj : Disjoint A0 B :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
        exact hnadj ((hDG F _ _).mpr ⟨fun h => hBne (congrArg Subtype.val h).symm, hdisj⟩)
      have hHit_card : 2 * n - R ≤ HitSet.card := by
        rw [Finset.card_union_of_disjoint hDisj_CR, hCfin_card, hRep_card]; omega
      have hwh := weighted_hit_sum_le_w8 F HitSet hF_lin hA0F hHit_sub hHit_meet
      have hHit_mul : (2 * n - R) * (t0 - 1) ≤ (2 * t0 - 3) * (n - (2 * t0 - 3)) := by
        calc (2 * n - R) * (t0 - 1)
            ≤ HitSet.card * (t0 - 1) := Nat.mul_le_mul_right _ hHit_card
          _ = ∑ _B ∈ HitSet, (t0 - 1) := by simp
          _ ≤ ∑ B ∈ HitSet, (B.card - 1) := Finset.sum_le_sum fun B hB => by
                have := hF_lo B (Finset.mem_of_mem_erase (hHit_sub hB)); omega
          _ ≤ A0.card * (n - A0.card) := hwh
          _ ≤ (2 * t0 - 3) * (n - (2 * t0 - 3)) :=
                prod_sub_le_of_le_half_w8 n A0.card (2 * t0 - 3) (hF_hi A0 hA0F) h2bn
      -- Pure `(t0 - 2)^2 + 5 > 0` contradiction!
      have h1 : 1 ≤ t0 := by omega
      have h3 : 3 ≤ 2 * t0 := by omega
      have h2t3n : 2 * t0 - 3 ≤ n := by omega
      have hR2n : R ≤ 2 * n := by omega
      zify [h1, h3, h2t3n, hR2n, le_of_lt hRlt] at ht0 hn_hi hp_ge hHit_mul
      have h2nR_ge : (n : ℤ) + 2 * (t0 : ℤ) * ((t0 : ℤ) - 1) ≤ 2 * (n : ℤ) - (R : ℤ) := by linarith
      have hmul : ((n : ℤ) + 2 * (t0 : ℤ) * ((t0 : ℤ) - 1)) * ((t0 : ℤ) - 1) ≤
          (2 * (t0 : ℤ) - 3) * ((n : ℤ) - (2 * (t0 : ℤ) - 3)) :=
        (mul_le_mul_of_nonneg_right h2nR_ge (by linarith)).trans hHit_mul
      have hdiff_id : ((n : ℤ) + 2 * (t0 : ℤ) * ((t0 : ℤ) - 1)) * ((t0 : ℤ) - 1) -
          (2 * (t0 : ℤ) - 3) * ((n : ℤ) - (2 * (t0 : ℤ) - 3)) =
          ((t0 : ℤ) - 2) * (2 * (t0 : ℤ) ^ 2 + 3 * (t0 : ℤ) - (n : ℤ)) +
          ((t0 : ℤ) - 2) ^ 2 + 5 := by ring
      have hnonneg : 0 ≤ ((t0 : ℤ) - 2) * (2 * (t0 : ℤ) ^ 2 + 3 * (t0 : ℤ) - (n : ℤ)) :=
        mul_nonneg (by linarith only [ht0]) (by linarith only [hn_hi])
      nlinarith only [hmul, hdiff_id, hnonneg]
    obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ := tutte_matching_or_violator disjGraph hDG H hcard hno_viol
    exact coloring_of_disjoint_matching H hcard L R hL hR hLi hRi hLR hd

/- ## Section 3: Unified `t = 1` Case A Full Bounds, ALL-`n` Bounded-Rank `t = 1` Peeling, & Mission 8B `r = 4, n = 28` -/

/- Exact `t = 1` Case A structural extraction for ANY proper subset `H ⊂ K` (`H ⊆ K \ M`) with
`H.card ≤ 2 * (n - 1)`, `2 * (n - 1) + 1 ≤ H.card + odd(D(H))`, and a negative component `Cstar`.
Gives ALL 6 simultaneous invariants:
`k`, `R`, `oddOther`, `A0 ∈ H \ Cfin`, `A1 ~ B1` in `Cstar`, discriminant `4*r*(r-1)*(k - (n - R) - 1) ≤ k*(n - R)`,
weighted hit bound, integer floor hit bound, total pair count INCLUDING `M`, complement pair count in `V \ A0`,
and exact zero-slack / slack=1 edge bounds! -/
include disjGraph hDG in
lemma caseA_t1_extract {n r : ℕ} (K M H : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (_hn_pos : 1 ≤ n)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMK : M ⊆ K) (hHsub : H ⊆ K \ M)
    (hH_le : H.card ≤ 2 * (n - 1))
    (hviol : 2 * (n - 1) + 1 ≤ H.card + (disjGraph H).oddComponents.ncard)
    (Cstar : (disjGraph H).ConnectedComponent)
    (hneg : ∃ v : Cstar.supp → ℝ, dotProduct v ((Matrix.of fun (A B : Cstar.supp) =>
      if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) < 0) :
    let k : ℕ := Fintype.card Cstar.supp
    let R : ℕ := H.card - k
    ∃ (A0 : Finset (Fin n)) (A1 B1 : Finset (Fin n)) (oddMin : ℕ),
      A0 ∈ H ∧ A0 ∉ H.filter (fun A => ∃ hA : A ∈ H, (⟨A, hA⟩ : {X // X ∈ H}) ∈ Cstar.supp) ∧
      A1 ∈ H ∧ B1 ∈ H ∧
      k + R = H.card ∧ 1 ≤ R ∧ R < n ∧ r + 1 ≤ k ∧
      2 * (n - 1) + 1 ≤ k + R + oddMin ∧
      oddMin ≤ R ∧ 1 ≤ oddMin ∧
      2 * (n - 1) - 2 * R + 1 ≤ k ∧
      (∀ E ∈ H, E ∉ H.filter (fun A => ∃ hA : A ∈ H, (⟨A, hA⟩ : {X // X ∈ H}) ∈ Cstar.supp) →
        A0.card ≤ E.card) ∧
      R ≤ A1.card * B1.card ∧
      (k > (n - R) + 1 → 4 * r * (r - 1) * (k - (n - R) - 1) ≤ k * (n - R)) ∧
      k * (r - 1) + (oddMin - 1) * (A0.card - 1) ≤ A0.card * (n - A0.card) ∧
      k ≤ A0.card * ((n - A0.card) / (r - 1)) ∧
      (k + M.card) * (r * (r - 1)) + R * (A0.card * (A0.card - 1)) ≤ n * (n - 1) ∧
      k * ((r - 1) * (r - 2)) + (R - 1) * ((A0.card - 1) * (A0.card - 2)) ≤
        (n - A0.card) * (n - A0.card - 1) ∧
      (k * (r - 1) + (oddMin - 1) * (A0.card - 1) = A0.card * (n - A0.card) → R ≤ r * r) ∧
      (k * (r - 1) + (oddMin - 1) * (A0.card - 1) + 1 = A0.card * (n - A0.card) → R ≤ r * (r + 1)) := by
  have hHK : H ⊆ K := hHsub.trans Finset.sdiff_subset
  have hH_size : ∀ A ∈ H, r ≤ A.card := fun A hA => hsize A (hHK hA)
  have hH_lin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1 :=
    fun A hA B hB hne => hlin A (hHK hA) B (hHK hB) hne
  let V := {A : Finset (Fin n) // A ∈ H}
  let Comp := (disjGraph H).ConnectedComponent
  let k : ℕ := Fintype.card Cstar.supp
  let R : ℕ := H.card - k
  let Cfin : Finset (Finset (Fin n)) := H.filter (fun A => ∃ hA : A ∈ H, (⟨A, hA⟩ : V) ∈ Cstar.supp)
  have hCfin_sub : Cfin ⊆ H := Finset.filter_subset _ _
  have hCfin_card : Cfin.card = k := by
    refine Finset.card_bij (fun A hA =>
      (⟨⟨A, (Finset.mem_filter.mp hA).1⟩, (Finset.mem_filter.mp hA).2.choose_spec⟩ : Cstar.supp))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg (fun e : Cstar.supp => e.1.1) h)
      (fun e _ => ⟨e.1.1, Finset.mem_filter.mpr ⟨e.1.2, ⟨e.1.2, e.2⟩⟩, Subtype.ext (Subtype.ext rfl)⟩)
  have hk_le_H : k ≤ H.card := hCfin_card ▸ Finset.card_le_card hCfin_sub
  have hadd : k + R = H.card := by omega
  have hk_ge_r1 : r + 1 ≤ k := neg_comp_card_ge_r_add_one disjGraph hDG H (by omega) hH_size Cstar hneg
  -- Spectral discriminant bound with rho = r - 1
  have hspec := caseA_spectral_ineq_rho disjGraph hDG H (by omega) hH_size hH_lin Cstar hneg
    ((r : ℝ) - 1) (by have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
                      linarith only [hrR])
    (fun A B _ => by
      have hA : (r : ℝ) ≤ (A.1.1.card : ℝ) := by exact_mod_cast hH_size A.1.1 A.1.2
      have hB : (r : ℝ) ≤ (B.1.1.card : ℝ) := by exact_mod_cast hH_size B.1.1 B.1.2
      have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith only [hA, hB, hrR])
  have hRlt : R < n := hspec.1
  have hdisc_nat : k > (n - R) + 1 → 4 * r * (r - 1) * (k - (n - R) - 1) ≤ k * (n - R) := by
    intro hgt
    have hreal := hspec.2.1
    have hcast : (((4 * r * (r - 1) * (k - (n - R) - 1)) : ℕ) : ℝ) ≤ (((k * (n - R)) : ℕ) : ℝ) := by
      have h1 : 1 ≤ r := by omega
      have h2 : R ≤ n := le_of_lt hRlt
      have h3 : (n - R) + 1 ≤ k := le_of_lt hgt
      have hsub : k - (n - R) - 1 = k - ((n - R) + 1) := by omega
      rw [hsub]
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3]
      linarith
    exact_mod_cast hcast
  -- Parity and oddOther
  let oddOther : Set Comp := (disjGraph H).oddComponents \ {Cstar}
  have heven := card_add_oddComponents_even disjGraph H
  have hviol2 : 2 * (n - 1) + 2 ≤ H.card + (disjGraph H).oddComponents.ncard := by
    rcases heven with ⟨q, hq⟩; omega
  have hodd_le : (disjGraph H).oddComponents.ncard ≤ 1 + oddOther.ncard := by
    have hsub : (disjGraph H).oddComponents ⊆ insert Cstar oddOther := by
      intro C hC; exact if hEq : C = Cstar then Or.inl hEq else Or.inr ⟨hC, hEq⟩
    exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)).trans (by omega)
  have hTB_odd : 2 * (n - 1) + 1 ≤ k + R + oddOther.ncard := by omega
  have hoddOther_le_R : oddOther.ncard ≤ R := by
    let Rfin : Finset V := Finset.univ.filter (fun A : V => A ∉ Cstar.supp)
    have hRfin_card : Rfin.card = R := by
      have hC' : (Finset.univ.filter (fun A : V => A ∈ Cstar.supp)).card = k := by
        refine Finset.card_bij (fun A hA => (⟨A, (Finset.mem_filter.mp hA).2⟩ : Cstar.supp))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩, rfl⟩)
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (p := fun A : V => A ∈ Cstar.supp)
      have hV : (Finset.univ : Finset V).card = H.card := by simp [V]
      rw [hC', hV] at hpart
      have hReq : (Finset.univ.filter (fun A : V => ¬ A ∈ Cstar.supp)).card = Rfin.card := rfl
      rw [hReq] at hpart; omega
    let pick : Comp → V := fun C => C.nonempty_supp.choose
    have hpick_inj : Function.Injective pick := by
      intro D1 D2 hEq
      have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff D1 (pick D1)).mp D1.nonempty_supp.choose_spec
      have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff D2 (pick D2)).mp D2.nonempty_supp.choose_spec
      rw [← h1, ← h2, hEq]
    have himg : pick '' oddOther ⊆ (Rfin : Set V) := by
      rintro _ ⟨C, hC, rfl⟩
      rw [Finset.mem_coe]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
      have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C (pick C)).mp C.nonempty_supp.choose_spec
      have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar (pick C)).mp hmem
      exact hC.2 (h1.symm.trans h2)
    calc oddOther.ncard = (pick '' oddOther).ncard := (Set.ncard_image_of_injective _ hpick_inj).symm
      _ ≤ (Rfin : Set V).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
      _ = R := by rw [Set.ncard_coe_finset, hRfin_card]
  have hR_pos : 1 ≤ R := by omega
  have hodd_pos : 1 ≤ oddOther.ncard := by omega
  -- Pick minimum-size block A0 in Rset = H \ Cfin
  let Rset : Finset (Finset (Fin n)) := H \ Cfin
  have hRset_card : Rset.card = R := by
    rw [Finset.card_sdiff_of_subset hCfin_sub, hCfin_card]
  have hRset_ne : Rset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A0, hA0_Rset, hA0_min⟩ := Finset.exists_min_image Rset Finset.card hRset_ne
  have hA0H : A0 ∈ H := (Finset.mem_sdiff.mp hA0_Rset).1
  have hA0_notCfin : A0 ∉ Cfin := (Finset.mem_sdiff.mp hA0_Rset).2
  -- Pick an edge A1 ~ B1 in Cstar (exists since k ≥ r + 1 ≥ 4 ≥ 2)
  have hex_edge : ∃ A1 B1 : Cstar.supp, (disjGraph H).Adj A1.1 B1.1 := by
    have hgt1 : 1 < (Finset.univ : Finset Cstar.supp).card := by rw [Finset.card_univ]; omega
    obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.mp hgt1
    have hreach : (disjGraph H).Reachable x.1 y.1 := by
      rw [← SimpleGraph.ConnectedComponent.eq]
      exact ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar x.1).mp x.2).trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar y.1).mp y.2).symm
    have hadj_ex : ∀ {u v : V}, (disjGraph H).Reachable u v → u ≠ v → ∃ w, (disjGraph H).Adj u w := by
      intro u v hr' huv
      obtain ⟨p⟩ := hr'
      cases p with
      | nil => exact absurd rfl huv
      | cons h _ => exact ⟨_, h⟩
    obtain ⟨w, hadj⟩ := hadj_ex hreach (fun h => hxy (Subtype.ext h))
    have hw_in : w ∈ Cstar.supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar w).mpr
        ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar x.1).mp x.2))
    exact ⟨x, ⟨w, hw_in⟩, hadj⟩
  obtain ⟨e1, e2, hadj12⟩ := hex_edge
  have hR_le_edge : R ≤ e1.1.1.card * e2.1.1.card :=
    adj_card_mul_ge_outside disjGraph hDG H hH_lin Cstar hadj12
  -- Build HitSet = Cfin ∪ RepSet (size ≥ k + oddOther.ncard - 1)
  let vA0 : V := ⟨A0, hA0H⟩
  let C0 : Comp := (disjGraph H).connectedComponentMk vA0
  have hC0_ne : C0 ≠ Cstar := fun hEq =>
    hA0_notCfin (Finset.mem_filter.mpr ⟨hA0H, ⟨hA0H, (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar vA0).mpr hEq⟩⟩)
  let OtherOddFin : Finset Comp := Finset.univ.filter (fun C : Comp => C ∈ oddOther ∧ C ≠ C0)
  have hOtherOdd_card : oddOther.ncard - 1 ≤ OtherOddFin.card := by
    have hset : (OtherOddFin : Set Comp) = oddOther \ {C0} := by
      ext C; simp only [OtherOddFin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_sdiff, Set.mem_singleton_iff]
    have hsub : oddOther ⊆ insert C0 (oddOther \ {C0}) := by
      intro C hC; exact if hEq : C = C0 then Or.inl hEq else Or.inr ⟨hC, hEq⟩
    have h1 : oddOther.ncard ≤ (oddOther \ {C0}).ncard + 1 :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
    rw [← hset, Set.ncard_coe_finset] at h1; omega
  let rep : Comp → Finset (Fin n) := fun C => (C.nonempty_supp.choose : V).1
  let RepSet : Finset (Finset (Fin n)) := OtherOddFin.image rep
  have hrep_inj : Set.InjOn rep (OtherOddFin : Set Comp) := by
    intro C1 _ C2 _ hEq
    have hm1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C1 C1.nonempty_supp.choose).mp C1.nonempty_supp.choose_spec
    have hm2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C2 C2.nonempty_supp.choose).mp C2.nonempty_supp.choose_spec
    have hv : C1.nonempty_supp.choose = C2.nonempty_supp.choose := Subtype.ext hEq
    rw [← hm1, ← hm2, hv]
  have hRep_card : RepSet.card = OtherOddFin.card := Finset.card_image_of_injOn hrep_inj
  have hRep_sub_Rset : RepSet ⊆ Rset := by
    intro B hBR
    obtain ⟨C, hCmem, rfl⟩ := Finset.mem_image.mp hBR
    have hCne : C ≠ Cstar := (Finset.mem_filter.mp hCmem).2.1.2
    refine Finset.mem_sdiff.mpr ⟨C.nonempty_supp.choose.2, fun hBC => ?_⟩
    have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar C.nonempty_supp.choose).mp
      (Finset.mem_filter.mp hBC).2.choose_spec
    have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp C.nonempty_supp.choose_spec
    exact hCne (h2.symm.trans h1)
  have hDisj_CR : Disjoint Cfin RepSet :=
    Finset.disjoint_left.mpr fun B hBC hBR => (Finset.mem_sdiff.mp (hRep_sub_Rset hBR)).2 hBC
  let HitSet : Finset (Finset (Fin n)) := Cfin ∪ RepSet
  have hHit_sub : HitSet ⊆ H.erase A0 := by
    intro B hB
    rcases Finset.mem_union.mp hB with hBC | hBR
    · exact Finset.mem_erase.mpr ⟨fun hEq => hA0_notCfin (hEq ▸ hBC), hCfin_sub hBC⟩
    · obtain ⟨C, hCmem, rfl⟩ := Finset.mem_image.mp hBR
      have hCne0 : C ≠ C0 := (Finset.mem_filter.mp hCmem).2.2
      refine Finset.mem_erase.mpr ⟨fun hEq => ?_, C.nonempty_supp.choose.2⟩
      have hv : C.nonempty_supp.choose = vA0 := Subtype.ext hEq
      have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp C.nonempty_supp.choose_spec
      rw [hv] at h2; exact hCne0 h2.symm
  have hHit_meet : ∀ B ∈ HitSet, (A0 ∩ B).Nonempty := by
    intro B hB
    have hBF : B ∈ H := Finset.mem_of_mem_erase (hHit_sub hB)
    have hBne : B ≠ A0 := (Finset.mem_erase.mp (hHit_sub hB)).1
    have hdiff : C0 ≠ (disjGraph H).connectedComponentMk (⟨B, hBF⟩ : V) := by
      rcases Finset.mem_union.mp hB with hBC | hBR
      · have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨B, hBF⟩).mp (Finset.mem_filter.mp hBC).2.choose_spec
        rw [h1]; exact hC0_ne
      · obtain ⟨C, hCmem, hBeq⟩ := Finset.mem_image.mp hBR
        have hCne0 : C ≠ C0 := (Finset.mem_filter.mp hCmem).2.2
        have hv : C.nonempty_supp.choose = (⟨B, hBF⟩ : V) := Subtype.ext hBeq
        have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp C.nonempty_supp.choose_spec
        rw [hv] at h2; rw [h2]; exact hCne0.symm
    have hnadj : ¬ (disjGraph H).Adj vA0 ⟨B, hBF⟩ := fun hadj =>
      hdiff (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)
    by_contra hnot
    have hdisj : Disjoint A0 B :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
    exact hnadj ((hDG H _ _).mpr ⟨fun h => hBne (congrArg Subtype.val h).symm, hdisj⟩)
  -- Weighted hit sum bound (also tracking exact sum on Cfin for zero-slack & slack=1!)
  have hwh := weighted_hit_sum_le_w8 H HitSet hH_lin hA0H hHit_sub hHit_meet
  rw [Finset.sum_union hDisj_CR] at hwh
  have hRep_sum : (oddOther.ncard - 1) * (A0.card - 1) ≤ ∑ B ∈ RepSet, (B.card - 1) := by
    calc (oddOther.ncard - 1) * (A0.card - 1)
        ≤ RepSet.card * (A0.card - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = ∑ _B ∈ RepSet, (A0.card - 1) := by simp
      _ ≤ ∑ B ∈ RepSet, (B.card - 1) := Finset.sum_le_sum fun B hB => by
            have := hA0_min B (hRep_sub_Rset hB); omega
  have hCfin_sum : k * (r - 1) ≤ ∑ B ∈ Cfin, (B.card - 1) := by
    calc k * (r - 1) = ∑ _B ∈ Cfin, (r - 1) := by simp [hCfin_card]
      _ ≤ ∑ B ∈ Cfin, (B.card - 1) := Finset.sum_le_sum fun B hB => by
            have := hH_size B (hCfin_sub hB); omega
  have hwh_final : k * (r - 1) + (oddOther.ncard - 1) * (A0.card - 1) ≤ A0.card * (n - A0.card) := by
    omega
  -- Integer floor hit bound on Cfin
  have hfloor_hit : k ≤ A0.card * ((n - A0.card) / (r - 1)) := by
    have hCfin_sub_er : Cfin ⊆ H.erase A0 := fun B hB => hHit_sub (Finset.mem_union_left RepSet hB)
    have hCfin_meet : ∀ B ∈ Cfin, (A0 ∩ B).Nonempty := fun B hB => hHit_meet B (Finset.mem_union_left RepSet hB)
    have hhit := hit_card_le_sum_deg_outside H Cfin A0 hCfin_sub_er hCfin_meet
    rw [hCfin_card] at hhit
    calc k ≤ ∑ v ∈ A0, ((H.erase A0).filter (fun B => v ∈ B)).card := hhit
      _ ≤ ∑ _v ∈ A0, ((n - A0.card) / (r - 1)) := Finset.sum_le_sum fun v hv => by
            have hdeg := vertex_deg_outside_block_le H hH_size hH_lin hA0H hv
            exact (Nat.le_div_iff_mul_le (by omega : 0 < r - 1)).mpr hdeg
      _ = A0.card * ((n - A0.card) / (r - 1)) := by simp
  -- Total pair count INCLUDING M!
  have hpair_KM : (k + M.card) * (r * (r - 1)) + R * (A0.card * (A0.card - 1)) ≤ n * (n - 1) := by
    have hdisj_HM : Disjoint H M := Finset.disjoint_left.mpr fun A hAH hAM => (Finset.mem_sdiff.mp (hHsub hAH)).2 hAM
    have hdisj_CRs : Disjoint Cfin Rset := Finset.disjoint_sdiff
    have hH_eq : Cfin ∪ Rset = H := Finset.union_sdiff_of_subset hCfin_sub
    have hpc := pair_count_le (H ∪ M) (fun A hA B hB hne => by
      have hAK : A ∈ K := by rcases Finset.mem_union.mp hA with h | h; exacts [hHK h, hMK h]
      have hBK : B ∈ K := by rcases Finset.mem_union.mp hB with h | h; exacts [hHK h, hMK h]
      exact hlin A hAK B hBK hne)
    rw [Finset.sum_union hdisj_HM, ← hH_eq, Finset.sum_union hdisj_CRs] at hpc
    have h1 : k * (r * (r - 1)) ≤ ∑ A ∈ Cfin, A.card * (A.card - 1) := by
      calc k * (r * (r - 1)) = ∑ _A ∈ Cfin, r * (r - 1) := by simp [hCfin_card]
        _ ≤ ∑ A ∈ Cfin, A.card * (A.card - 1) := Finset.sum_le_sum fun A hA => by
              have := hH_size A (hCfin_sub hA); exact Nat.mul_le_mul this (by omega)
    have h2 : M.card * (r * (r - 1)) ≤ ∑ A ∈ M, A.card * (A.card - 1) := by
      calc M.card * (r * (r - 1)) = ∑ _A ∈ M, r * (r - 1) := by simp
        _ ≤ ∑ A ∈ M, A.card * (A.card - 1) := Finset.sum_le_sum fun A hA => by
              have := hsize A (hMK hA); exact Nat.mul_le_mul this (by omega)
    have h3 : R * (A0.card * (A0.card - 1)) ≤ ∑ A ∈ Rset, A.card * (A.card - 1) := by
      calc R * (A0.card * (A0.card - 1)) = ∑ _A ∈ Rset, A0.card * (A0.card - 1) := by simp [hRset_card]
        _ ≤ ∑ A ∈ Rset, A.card * (A.card - 1) := Finset.sum_le_sum fun A hA => by
              have := hA0_min A hA; exact Nat.mul_le_mul this (by omega)
    nlinarith
  -- Complement pair count in V \ A0
  have hcomp_pair : k * ((r - 1) * (r - 2)) + (R - 1) * ((A0.card - 1) * (A0.card - 2)) ≤
      (n - A0.card) * (n - A0.card - 1) := by
    have hcp := complement_pair_count_le_w8 H hH_lin hA0H
    have hdisj' : Disjoint Cfin (Rset.erase A0) :=
      Finset.disjoint_left.mpr fun B hBC hBR => (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hBR)).2 hBC
    have hunion' : Cfin ∪ Rset.erase A0 = H.erase A0 := by
      ext B; simp only [Finset.mem_union, Finset.mem_erase, Rset, Finset.mem_sdiff]
      constructor
      · rintro (hBC | ⟨hBne, hBH, _⟩)
        · exact ⟨fun hEq => hA0_notCfin (hEq ▸ hBC), hCfin_sub hBC⟩
        · exact ⟨hBne, hBH⟩
      · rintro ⟨hBne, hBH⟩
        by_cases hBC : B ∈ Cfin
        · exact Or.inl hBC
        · exact Or.inr ⟨hBne, hBH, hBC⟩
    rw [← hunion', Finset.sum_union hdisj'] at hcp
    have h1 : k * ((r - 1) * (r - 2)) ≤ ∑ B ∈ Cfin, (B.card - 1) * (B.card - 2) := by
      calc k * ((r - 1) * (r - 2)) = ∑ _B ∈ Cfin, (r - 1) * (r - 2) := by simp [hCfin_card]
        _ ≤ ∑ B ∈ Cfin, (B.card - 1) * (B.card - 2) := Finset.sum_le_sum fun B hB => by
              have := hH_size B (hCfin_sub hB); exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (R - 1) * ((A0.card - 1) * (A0.card - 2)) ≤
        ∑ B ∈ Rset.erase A0, (B.card - 1) * (B.card - 2) := by
      have hcard_er : (Rset.erase A0).card = R - 1 := by
        rw [Finset.card_erase_of_mem hA0_Rset, hRset_card]
      calc (R - 1) * ((A0.card - 1) * (A0.card - 2))
          = ∑ _B ∈ Rset.erase A0, (A0.card - 1) * (A0.card - 2) := by simp [hcard_er]
        _ ≤ ∑ B ∈ Rset.erase A0, (B.card - 1) * (B.card - 2) := Finset.sum_le_sum fun B hB => by
              have := hA0_min B (Finset.mem_of_mem_erase hB)
              exact Nat.mul_le_mul (by omega) (by omega)
    omega
  -- Zero-slack and slack=1 edge bounds on Cfin!
  have hslack_bound : ∀ d : ℕ,
      k * (r - 1) + (oddOther.ncard - 1) * (A0.card - 1) + d = A0.card * (n - A0.card) →
      ∑ B ∈ Cfin, (B.card - r) ≤ d := by
    intro d hd
    have hsum_eq : ∑ B ∈ Cfin, (B.card - 1) = k * (r - 1) + ∑ B ∈ Cfin, (B.card - r) := by
      calc ∑ B ∈ Cfin, (B.card - 1)
          = ∑ B ∈ Cfin, ((r - 1) + (B.card - r)) := Finset.sum_congr rfl fun B hB => by
              have := hH_size B (hCfin_sub hB); omega
        _ = (∑ _B ∈ Cfin, (r - 1)) + ∑ B ∈ Cfin, (B.card - r) := Finset.sum_add_distrib
        _ = k * (r - 1) + ∑ B ∈ Cfin, (B.card - r) := by simp [hCfin_card]
    omega
  have he1_Cfin : e1.1.1 ∈ Cfin := Finset.mem_filter.mpr ⟨e1.1.2, ⟨e1.1.2, e1.2⟩⟩
  have he2_Cfin : e2.1.1 ∈ Cfin := Finset.mem_filter.mpr ⟨e2.1.2, ⟨e2.1.2, e2.2⟩⟩
  have he12_ne : e1.1.1 ≠ e2.1.1 := fun h => ((hDG H e1.1 e2.1).mp hadj12).1 (Subtype.ext h)
  have hpair_exc : (e1.1.1.card - r) + (e2.1.1.card - r) ≤ ∑ B ∈ Cfin, (B.card - r) := by
    have hsub : ({e1.1.1, e2.1.1} : Finset (Finset (Fin n))) ⊆ Cfin :=
      Finset.insert_subset he1_Cfin (Finset.singleton_subset_iff.mpr he2_Cfin)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun B : Finset (Fin n) => B.card - r)
      hsub (fun _ _ _ => Nat.zero_le _)
    rwa [Finset.sum_pair he12_ne] at hle
  have hslack0 : k * (r - 1) + (oddOther.ncard - 1) * (A0.card - 1) = A0.card * (n - A0.card) →
      R ≤ r * r := by
    intro h0
    have hsum0 := hslack_bound 0 (by omega)
    have h1 : e1.1.1.card = r := by have := hH_size e1.1.1 e1.1.2; omega
    have h2 : e2.1.1.card = r := by have := hH_size e2.1.1 e2.1.2; omega
    rw [h1, h2] at hR_le_edge; exact hR_le_edge
  have hslack1 : k * (r - 1) + (oddOther.ncard - 1) * (A0.card - 1) + 1 = A0.card * (n - A0.card) →
      R ≤ r * (r + 1) := by
    intro h1eq
    have hsum1 := hslack_bound 1 h1eq
    have he1ge := hH_size e1.1.1 e1.1.2
    have he2ge := hH_size e2.1.1 e2.1.2
    have hprod : e1.1.1.card * e2.1.1.card ≤ r * (r + 1) := by
      have : (e1.1.1.card = r ∧ e2.1.1.card ≤ r + 1) ∨ (e1.1.1.card ≤ r + 1 ∧ e2.1.1.card = r) := by omega
      rcases this with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha]; exact Nat.mul_le_mul_left r hb
      · rw [hb, mul_comm]; exact Nat.mul_le_mul_left r ha
    exact hR_le_edge.trans hprod
  refine ⟨A0, e1.1.1, e2.1.1, oddOther.ncard, hA0H, hA0_notCfin, e1.1.2, e2.1.2, hadd, hR_pos, hRlt, hk_ge_r1,
    hTB_odd, hoddOther_le_R, hodd_pos, by omega, ?_, hR_le_edge, hdisc_nat, hwh_final, hfloor_hit,
    hpair_KM, hcomp_pair, hslack0, hslack1⟩
  intro E hEH hEnotCfin
  exact hA0_min E (Finset.mem_sdiff.mpr ⟨hEH, hEnotCfin⟩)

/- Master ALL-`n` Bounded-Rank `t = 1` Peeling Engine:
if `3 ≤ r ≤ b`, `b + 3 ≤ 2 * r`, and `hsmall` rules out the finite Case A window `n ≤ n_hi`,
then for ALL `n ≥ 1`, EVERY linear hypergraph `K` on `Fin n` with `r ≤ |A| ≤ b`, a matching `M ⊆ K`
(`M.Nonempty`), and `K.card ≤ 2 * (n - 1) + M.card` is properly `n`-colorable! -/
include disjGraph hDG in
theorem theorem_w8_bounded_t1_all_n_aux {n r b : ℕ} (K M : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hrb : r ≤ b) (hb_lt : b + 3 ≤ 2 * r)
    (hlo : ∀ A ∈ K, r ≤ A.card) (hhi : ∀ A ∈ K, A.card ≤ b)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMK : M ⊆ K) (hMne : M.Nonempty)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcard : K.card ≤ 2 * (n - 1) + M.card)
    (hsmall : ∀ (k R oddMin s0 : ℕ),
      2 * r * r - r ≤ n →
      (2 * r - 2 - b) * n ≤ (r - 2) * (b * b) + 2 * (r - 1) →
      1 ≤ R → R ≤ b * b → R < n → r + 1 ≤ k →
      k + R ≤ 2 * (n - 1) → 2 * (n - 1) + 1 ≤ k + R + oddMin →
      oddMin ≤ R → 1 ≤ oddMin → r ≤ s0 → s0 ≤ b →
      (k > (n - R) + 1 → 4 * r * (r - 1) * (k - (n - R) - 1) ≤ k * (n - R)) →
      k * (r - 1) + (oddMin - 1) * (s0 - 1) ≤ s0 * (n - s0) →
      k ≤ s0 * ((n - s0) / (r - 1)) →
      k * (r * (r - 1)) + R * (s0 * (s0 - 1)) ≤ n * (n - 1) →
      k * ((r - 1) * (r - 2)) + (R - 1) * ((s0 - 1) * (s0 - 2)) ≤ (n - s0) * (n - s0 - 1) →
      (k * (r - 1) + (oddMin - 1) * (s0 - 1) = s0 * (n - s0) → R ≤ r * r) →
      (k * (r - 1) + (oddMin - 1) * (s0 - 1) + 1 = s0 * (n - s0) → R ≤ r * (r + 1)) →
      False) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  by_cases hn_cut : n ≤ 2 * r * r - r - 1
  · exact pair_color_of_n_le_cutoff_aux disjGraph hDG K hr hn_cut hlo hlin
  · have hn_lo : 2 * r * r - r ≤ n := by omega
    have hn_pos : 1 ≤ n := by
      have : r ≤ 2 * r * r := by nlinarith only [hr]
      omega
    let K' := K \ M
    have hK'_le : K'.card ≤ 2 * (n - 1) := by
      rw [Finset.card_sdiff_of_subset hMK]; omega
    have hno_viol : ∀ H ⊆ K', H.card + (disjGraph H).oddComponents.ncard ≤ 2 * (n - 1) := by
      intro H hHK'
      by_contra hgt
      have hviol : 2 * (n - 1) + 1 ≤ H.card + (disjGraph H).oddComponents.ncard := by omega
      by_cases hneg : ∃ C : (disjGraph H).ConnectedComponent,
          ∃ v : C.supp → ℝ, dotProduct v ((Matrix.of fun (A B : C.supp) =>
            if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) < 0
      · obtain ⟨Cstar, hnv⟩ := hneg
        obtain ⟨A0, A1, B1, oddMin, hA0H, _hA0_notC, hA1H, hB1H, hadd, hRpos, hRlt, hkr1, hTB, hoddR, hodd1,
          _, _, hR_edge, hdisc, hwh, hfl, hpair, hcomp, hsl0, hsl1⟩ :=
          caseA_t1_extract disjGraph hDG K M H hr hn_pos hlo hlin hMK hHK'
            ((Finset.card_le_card hHK').trans hK'_le) hviol Cstar hnv
        have hHK : H ⊆ K := hHK'.trans Finset.sdiff_subset
        have hR_b2 : H.card - Fintype.card Cstar.supp ≤ b * b :=
          hR_edge.trans (Nat.mul_le_mul (hhi A1 (hHK hA1H)) (hhi B1 (hHK hB1H)))
        have hs0_lo : r ≤ A0.card := hlo A0 (hHK hA0H)
        have hs0_hi : A0.card ≤ b := hhi A0 (hHK hA0H)
        have h2bn : 2 * b ≤ n := by
          have : 5 * r ≤ 2 * r * r := by nlinarith
          omega
        by_cases hlarge : (r - 2) * (b * b) + 2 * (r - 1) < (2 * r - 2 - b) * n
        · -- Immediate 2-line contradiction from weighted hit bound!
          have hHit_ge : 2 * (n - 1) - (H.card - Fintype.card Cstar.supp) ≤
              Fintype.card Cstar.supp + (oddMin - 1) := by omega
          have hwh_weak : (2 * (n - 1) - (H.card - Fintype.card Cstar.supp)) * (r - 1) ≤
              b * (n - b) := by
            have h1 : (2 * (n - 1) - (H.card - Fintype.card Cstar.supp)) * (r - 1) ≤
                Fintype.card Cstar.supp * (r - 1) + (oddMin - 1) * (A0.card - 1) := by
              calc (2 * (n - 1) - (H.card - Fintype.card Cstar.supp)) * (r - 1)
                  ≤ (Fintype.card Cstar.supp + (oddMin - 1)) * (r - 1) := Nat.mul_le_mul_right _ hHit_ge
                _ = Fintype.card Cstar.supp * (r - 1) + (oddMin - 1) * (r - 1) := by ring
                _ ≤ Fintype.card Cstar.supp * (r - 1) + (oddMin - 1) * (A0.card - 1) :=
                      Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
            exact (h1.trans hwh).trans (prod_sub_le_of_le_half_w8 n A0.card b hs0_hi h2bn)
          have h1 : 1 ≤ r := by omega
          have h2 : 2 ≤ r := by omega
          have h2r2 : 2 ≤ 2 * r := by omega
          have hbn : b ≤ n := by omega
          have hR2 : H.card - Fintype.card Cstar.supp ≤ 2 * (n - 1) := by omega
          have hbr2 : b ≤ 2 * r - 2 := by omega
          have hC_le_H : Fintype.card Cstar.supp ≤ H.card := by omega
          zify [h1, h2, h2r2, hn_pos, hbn, hR2, hbr2, hC_le_H] at hr hrb hb_lt hR_b2 hlarge hwh_weak
          nlinarith only [hr, hrb, hb_lt, hR_b2, hlarge, hwh_weak]
        · push Not at hlarge
          have hpair_drop : Fintype.card Cstar.supp * (r * (r - 1)) +
              (H.card - Fintype.card Cstar.supp) * (A0.card * (A0.card - 1)) ≤ n * (n - 1) := by
            have : Fintype.card Cstar.supp * (r * (r - 1)) ≤
                (Fintype.card Cstar.supp + M.card) * (r * (r - 1)) :=
              Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
            omega
          exact hsmall (Fintype.card Cstar.supp) (H.card - Fintype.card Cstar.supp) oddMin A0.card
            hn_lo hlarge hRpos hR_b2 hRlt hkr1 (by have := (Finset.card_le_card hHK').trans hK'_le; omega)
            hTB hoddR hodd1 hs0_lo hs0_hi hdisc hwh hfl hpair_drop hcomp hsl0 hsl1
      · push Not at hneg
        obtain ⟨T, hTM⟩ := hMne
        have hstrict : ∃ T ∈ K, T ∉ H :=
          ⟨T, hMK hTM, fun hTH => (Finset.mem_sdiff.mp (hHK' hTH)).2 hTM⟩
        have hcb := caseB_t1_bound_aux disjGraph hDG K H hr hlo hlin (hHK'.trans Finset.sdiff_subset) hstrict hneg
        omega
    obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ :=
      tutte_matching_or_violator_colors disjGraph hDG K' hK'_le hno_viol
    have hcol' := coloring_of_disjoint_matching_colors K' hK'_le L R hL hR hLi hRi hLR hd
    exact extend_coloring_by_matching hn_pos K M hMK hMdisj hcol'

/- **THEOREM W8-4 (`(r=4, b=5)` ALL-`n` `t = 1` Peeling — ZERO EXCEPTIONS FOR ALL `n ≥ 1`!)**: -/
include disjGraph hDG in
theorem theorem_w8_r4_b5_t1_all_n_aux {n : ℕ} (K M : Finset (Finset (Fin n)))
    (hlo : ∀ A ∈ K, 4 ≤ A.card) (hhi : ∀ A ∈ K, A.card ≤ 5)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMK : M ⊆ K) (hMne : M.Nonempty)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcard : K.card ≤ 2 * (n - 1) + M.card) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  refine theorem_w8_bounded_t1_all_n_aux disjGraph hDG K M (r := 4) (b := 5)
    (by omega) (by omega) (by omega) hlo hhi hlin hMK hMne hMdisj hcard ?_
  intro k R oddMin s0 hn_lo hn_hi hR1 hR25 hRlt hk5 hkR hTB hoddR hodd1 hs4 hs5
    hdisc hwh hfl _hpair _hcomp hsl0 _hsl1
  -- Case s0 = 4 vs s0 = 5 (ZERO large interval_cases — pure Z nlinarith + 2-point p ∈ {30, 31}!)
  by_cases hs4_eq : s0 = 4
  · subst hs4_eq
    -- 3*k + 3*(oddMin - 1) ≤ 4*(n - 4) and k + oddMin ≥ 2*n - 1 - R => 2*n + 10 ≤ 3*R!
    -- Since R ≤ 25, n ≤ 32, so p = n - R ∈ [3..15]!
    have h2nR : 2 * n + 10 ≤ 3 * R := by omega
    have hp_lo : 3 ≤ n - R := by omega
    have hp_hi : n - R ≤ 15 := by omega
    have hk_gt : k > (n - R) + 1 := by omega
    have hd := hdisc hk_gt
    have hk_ge : 2 * (n - R) - 1 ≤ k := by omega
    have hsub : k - (n - R) - 1 = k - ((n - R) + 1) := by omega
    rw [hsub] at hd
    zify [show (n - R) + 1 ≤ k by omega, show R ≤ n by omega, show 1 ≤ 2 * (n - R) by omega] at hp_lo hp_hi hk_ge hd
    nlinarith only [hp_lo, hp_hi, hk_ge, hd]
  · have hs5_eq : s0 = 5 := by omega
    subst hs5_eq
    have hp_le31 : n - R ≤ 31 := by omega
    have hk_lb : 3 * (n - R) + 17 ≤ k + R := by omega
    by_cases hp_le2 : n - R ≤ 2
    · omega
    · have hp_ge3 : 3 ≤ n - R := by omega
      have hk_gt : k > (n - R) + 1 := by omega
      have hd := hdisc hk_gt
      have hsub : k - (n - R) - 1 = k - ((n - R) + 1) := by omega
      rw [hsub] at hd
      by_cases hp29 : n - R ≤ 29
      · by_cases hp22 : n - R ≤ 22
        · have hk_ge : 2 * (n - R) - 1 ≤ k := by omega
          zify [show (n - R) + 1 ≤ k by omega, show R ≤ n by omega, show 1 ≤ 2 * (n - R) by omega] at hp_ge3 hp22 hk_ge hd
          nlinarith only [hp_ge3, hp22, hk_ge, hd]
        · have hp23 : 23 ≤ n - R := by omega
          have hk_ge3 : 3 * (n - R) - 8 ≤ k := by omega
          zify [show (n - R) + 1 ≤ k by omega, show R ≤ n by omega, show 8 ≤ 3 * (n - R) by omega] at hp23 hp29 hk_ge3 hd
          nlinarith only [hp23, hp29, hk_ge3, hd]
      · -- ONLY p = 30 or p = 31!
        by_cases hp30 : n - R = 30
        · -- 18*k ≤ 48*31 = 1488 => k ≤ 82 => R = 25, n = 55, k = 82, contradicts hfl (5*(50/3) = 80)!
          have hk82 : k ≤ 82 := by
            rw [hp30] at hd; omega
          have hR25' : R = 25 := by omega
          have hn55 : n = 55 := by omega
          rw [hn55] at hfl
          omega
        · -- p = 31 => R = 25, n = 56, k = 85, oddMin = 1 => slack = 0 => R ≤ 16!
          have hp31 : n - R = 31 := by omega
          have hR25' : R = 25 := by omega
          have hn56 : n = 56 := by omega
          have hslack0 : k * 3 + (oddMin - 1) * 4 = 5 * (n - 5) := by omega
          have hR16 := hsl0 hslack0
          omega

/- **THEOREM W8-5 (`(r=5, b=6)` ALL-`n` `t = 1` Peeling — ZERO EXCEPTIONS FOR ALL `n ≥ 1`!)**: -/
include disjGraph hDG in
theorem theorem_w8_r5_b6_t1_all_n_aux {n : ℕ} (K M : Finset (Finset (Fin n)))
    (hlo : ∀ A ∈ K, 5 ≤ A.card) (hhi : ∀ A ∈ K, A.card ≤ 6)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMK : M ⊆ K) (hMne : M.Nonempty)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcard : K.card ≤ 2 * (n - 1) + M.card) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  refine theorem_w8_bounded_t1_all_n_aux disjGraph hDG K M (r := 5) (b := 6)
    (by omega) (by omega) (by omega) hlo hhi hlin hMK hMne hMdisj hcard ?_
  intro k R oddMin s0 hn_lo hn_hi hR1 hR36 hRlt hk6 hkR hTB hoddR hodd1 hs5 hs6
    hdisc hwh _hfl _hpair _hcomp _hsl0 _hsl1
  -- Pure 5-line nlinarith: (2*n - 2 - R)*4 ≤ 6*(n - 6) => 2*(n - R) ≤ 2*R - 28 ≤ 44 => n - R ∈ [9..22]!
  have hHit : 2 * n - 2 - R ≤ k + (oddMin - 1) := by omega
  have hwh6 : (2 * n - 2 - R) * 4 ≤ 6 * (n - 6) := by
    have h1 : (2 * n - 2 - R) * 4 ≤ k * 4 + (oddMin - 1) * (s0 - 1) := by
      have : (2 * n - 2 - R) * 4 ≤ (k + (oddMin - 1)) * 4 := Nat.mul_le_mul_right 4 hHit
      have : (oddMin - 1) * 4 ≤ (oddMin - 1) * (s0 - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    exact (h1.trans hwh).trans (prod_sub_le_of_le_half_w8 n s0 6 hs6 (by omega))
  have hp_lo : 9 ≤ n - R := by omega
  have hp_hi : n - R ≤ 22 := by omega
  have hk_gt : k > (n - R) + 1 := by omega
  have hd := hdisc hk_gt
  have hk_ge : 2 * (n - R) - 1 ≤ k := by omega
  have hsub : k - (n - R) - 1 = k - ((n - R) + 1) := by omega
  rw [hsub] at hd
  zify [show (n - R) + 1 ≤ k by omega, show R ≤ n by omega, show 1 ≤ 2 * (n - R) by omega] at hp_lo hp_hi hk_ge hd
  nlinarith only [hp_lo, hp_hi, hk_ge, hd]

/- **THEOREM W8-6 (`(r=6, b=7)` ALL-`n` `t = 1` Peeling — ZERO EXCEPTIONS FOR ALL `n ≥ 1`!)**: -/
include disjGraph hDG in
theorem theorem_w8_r6_b7_t1_all_n_aux {n : ℕ} (K M : Finset (Finset (Fin n)))
    (hlo : ∀ A ∈ K, 6 ≤ A.card) (hhi : ∀ A ∈ K, A.card ≤ 7)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMK : M ⊆ K) (hMne : M.Nonempty)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcard : K.card ≤ 2 * (n - 1) + M.card) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  refine theorem_w8_bounded_t1_all_n_aux disjGraph hDG K M (r := 6) (b := 7)
    (by omega) (by omega) (by omega) hlo hhi hlin hMK hMne hMdisj hcard ?_
  intro k R oddMin s0 hn_lo hn_hi hR1 hR49 hRlt hk7 hkR hTB hoddR hodd1 hs6 hs7
    hdisc hwh _hfl _hpair _hcomp _hsl0 _hsl1
  -- Pure 5-line nlinarith: (2*n - 2 - R)*5 ≤ 7*(n - 7) => 3*(n - R) ≤ 2*R - 39 ≤ 59 => n - R ∈ [17..19]!
  have hHit : 2 * n - 2 - R ≤ k + (oddMin - 1) := by omega
  have hwh7 : (2 * n - 2 - R) * 5 ≤ 7 * (n - 7) := by
    have h1 : (2 * n - 2 - R) * 5 ≤ k * 5 + (oddMin - 1) * (s0 - 1) := by
      have : (2 * n - 2 - R) * 5 ≤ (k + (oddMin - 1)) * 5 := Nat.mul_le_mul_right 5 hHit
      have : (oddMin - 1) * 5 ≤ (oddMin - 1) * (s0 - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    exact (h1.trans hwh).trans (prod_sub_le_of_le_half_w8 n s0 7 hs7 (by omega))
  have hp_lo : 17 ≤ n - R := by omega
  have hp_hi : n - R ≤ 19 := by omega
  have hk_gt : k > (n - R) + 1 := by omega
  have hd := hdisc hk_gt
  have hk_ge : 2 * (n - R) - 1 ≤ k := by omega
  have hsub : k - (n - R) - 1 = k - ((n - R) + 1) := by omega
  rw [hsub] at hd
  zify [show (n - R) + 1 ≤ k by omega, show R ≤ n by omega, show 1 ≤ 2 * (n - R) by omega] at hp_lo hp_hi hk_ge hd
  nlinarith only [hp_lo, hp_hi, hk_ge, hd]

/- **THEOREM W8-7 (`(r=7, b=9)` ALL-`n` `t = 1` Peeling — ZERO EXCEPTIONS FOR ALL `n ≥ 1`!)**: -/
include disjGraph hDG in
theorem theorem_w8_r7_b9_t1_all_n_aux {n : ℕ} (K M : Finset (Finset (Fin n)))
    (hlo : ∀ A ∈ K, 7 ≤ A.card) (hhi : ∀ A ∈ K, A.card ≤ 9)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMK : M ⊆ K) (hMne : M.Nonempty)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcard : K.card ≤ 2 * (n - 1) + M.card) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  refine theorem_w8_bounded_t1_all_n_aux disjGraph hDG K M (r := 7) (b := 9)
    (by omega) (by omega) (by omega) hlo hhi hlin hMK hMne hMdisj hcard ?_
  intro k R oddMin s0 hn_lo hn_hi hR1 hR81 hRlt hk8 hkR hTB hoddR hodd1 hs7 hs9
    hdisc hwh hfl hpair hcomp hsl0 hsl1
  have h1 : 91 ≤ n := by omega
  have h2 : n ≤ 139 := by omega
  -- Pure Z arithmetic for ALL (n, R, k, oddMin, s0) without large interval_cases!
  -- From hwh + hTB: (2*n - 2 - R)*6 ≤ s0*(n - s0) ≤ 9*(n - 9) => 3*n + 69 ≤ 6*R => n + 23 ≤ 2*R!
  -- And hdisc: if k > n - R + 1, 168*(k - (n - R) - 1) ≤ k*(n - R).
  -- Since k ≥ 2*n - 1 - 2*R and R ≤ 81:
  have hHit : 2 * n - 2 - R ≤ k + (oddMin - 1) := by omega
  have hwh_9 : (2 * n - 2 - R) * 6 ≤ 9 * (n - 9) := by
    have h29n : 2 * 9 ≤ n := by omega
    have h1' : (2 * n - 2 - R) * 6 ≤ k * 6 + (oddMin - 1) * (s0 - 1) := by
      have : (2 * n - 2 - R) * 6 ≤ (k + (oddMin - 1)) * 6 := Nat.mul_le_mul_right 6 hHit
      have : (oddMin - 1) * 6 ≤ (oddMin - 1) * (s0 - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    exact (h1'.trans hwh).trans (prod_sub_le_of_le_half_w8 n s0 9 hs9 h29n)
  -- So 3*n + 69 ≤ 6*R => n + 23 ≤ 2*R!
  have hnR : n + 23 ≤ 2 * R := by omega
  -- Hence p = n - R ≤ R - 23 ≤ 81 - 23 = 58!
  -- Wait: if k ≥ 2*p - 1, then k - p - 1 ≥ p - 2!
  -- Check hdisc at p ≤ 58: 168*(k - p - 1) ≤ k * p!
  -- Since 168 > p, LHS ≥ 168*(p - 2) while k ≥ 2*p - 1 => (168 - p)*k ≤ 168*(p + 1)
  -- => (168 - p)*(2*p - 1) ≤ 168*(p + 1) => 168*p - 2*p^2 - 336 + p ≤ 0? Wait:
  -- 168*(2*p - 1 - p - 1) = 168*(p - 2) vs (2*p - 1)*p!
  -- Check: (2*p - 1)*p < 168*(p - 2) iff 2*p^2 - 169*p + 336 < 0 iff 3 ≤ p ≤ 82!!
  -- WHOA!! FOR 3 ≤ p ≤ 82, 2*p^2 - 169*p + 336 < 0 ALWAYS!!
  -- Let's check p ≤ 2: if p = n - R ≤ 2, then n ≤ R + 2 ≤ 83 < 91, CONTRADICTION!!
  -- SO p = n - R ∈ [10, 58], SO k ≥ 2*p - 1 > p + 1, AND 168*(k - p - 1) > k*p ALWAYS!!
  have hp_lo : 10 ≤ n - R := by omega
  have hp_hi : n - R ≤ 58 := by omega
  have hk_gt : k > (n - R) + 1 := by omega
  have hd := hdisc hk_gt
  have hk_ge : 2 * (n - R) - 1 ≤ k := by omega
  have hsub : k - (n - R) - 1 = k - ((n - R) + 1) := by omega
  rw [hsub] at hd
  have h1 : (n - R) + 1 ≤ k := by omega
  zify [h1, show R ≤ n by omega, show 1 ≤ 2 * (n - R) by omega] at hp_lo hp_hi hk_ge hd
  nlinarith only [hp_lo, hp_hi, hk_ge, hd]

/- **THEOREM W8-8 (MISSION 8B — `r = 4, n = 28, |K| ≤ 54 + |M|` WITH ZERO `b_max` CAP!!)**:
For EVERY linear hypergraph `K` on `Fin 28` with `∀ A ∈ K, 4 ≤ A.card` (COMPLETELY NON-UNIFORM,
ZERO `b_max` cap!), if `K` has a matching `M ⊆ K` with `3 ≤ M.card` and `K.card ≤ 54 + M.card`,
then `K` is properly `28`-colorable!
Uses our 5-line `A0`-swap lemma: if `|A0| = 9` hits `≤ 1` block of `M`, swap `A0` into `M`! -/
include disjGraph hDG in
theorem theorem_w8_r4_n28_t1_any_matching_aux (K M : Finset (Finset (Fin 28)))
    (hlo : ∀ A ∈ K, 4 ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMK : M ⊆ K) (hM3 : 3 ≤ M.card)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcard : K.card ≤ 54 + M.card) :
    ∃ c : K → Fin 28, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  -- Helper: any matching M' of size ≥ 3 with K.card ≤ 54 + M'.card either colors K OR gives a block
  -- A0 ∈ K \ M' of card 9 hitting ≥ 53 blocks of K \ M'!
  have htry : ∀ M' : Finset (Finset (Fin 28)),
      M' ⊆ K → 3 ≤ M'.card → (∀ A ∈ M', ∀ B ∈ M', A ≠ B → Disjoint A B) →
      K.card ≤ 54 + M'.card →
      (∃ c : K → Fin 28, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) ∨
      (∃ A0 ∈ K \ M', A0.card = 9 ∧ 53 ≤ ((K \ M').filter (fun B => B ≠ A0 ∧ (A0 ∩ B).Nonempty)).card) := by
    intro M' hM'K hM'3 hM'disj hcard'
    let K' := K \ M'
    have hK'_le : K'.card ≤ 2 * 27 := by rw [Finset.card_sdiff_of_subset hM'K]; omega
    by_cases hno_viol : ∀ H ⊆ K', H.card + (disjGraph H).oddComponents.ncard ≤ 2 * 27
    · left
      obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ :=
        tutte_matching_or_violator_colors disjGraph hDG K' hK'_le hno_viol
      have hcol' := coloring_of_disjoint_matching_colors K' hK'_le L R hL hR hLi hRi hLR hd
      exact extend_coloring_by_matching (numCol := 28) (by omega) K M' hM'K hM'disj hcol'
    · push Not at hno_viol
      obtain ⟨H, hHK', hviol_gt⟩ := hno_viol
      have hviol : 55 ≤ H.card + (disjGraph H).oddComponents.ncard := by omega
      by_cases hneg : ∃ C : (disjGraph H).ConnectedComponent,
          ∃ v : C.supp → ℝ, dotProduct v ((Matrix.of fun (A B : C.supp) =>
            if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) < 0
      · obtain ⟨Cstar, hnv⟩ := hneg
        obtain ⟨A0, _, _, oddMin, hA0H, hA0_notCfin, _, _, hadd, hRpos, hRlt, hk5, hTB, hoddR, hodd1,
          _, _, _, hdisc, hwh, hfl, hpair, hcomp, _, _⟩ :=
          caseA_t1_extract disjGraph hDG K M' H (r := 4) (by omega) (by omega) hlo hlin hM'K hHK'
            ((Finset.card_le_card hHK').trans hK'_le) hviol Cstar hnv
        let k := Fintype.card Cstar.supp
        let R := H.card - k
        have hHK : H ⊆ K := hHK'.trans Finset.sdiff_subset
        have hA0_lo : 4 ≤ A0.card := hlo A0 (hHK hA0H)
        have hA0_le : A0.card ≤ 28 := by have := Finset.card_le_univ A0; simpa using this
        have hH_le54 : H.card ≤ 54 := (Finset.card_le_card hHK').trans hK'_le
        have hpair' : (k + M'.card) * 12 + R * (A0.card * (A0.card - 1)) ≤ 756 := by
          simpa only [k, R] using hpair
        have hunique : R = 1 ∧ k = 53 ∧ A0.card = 9 := by
          have hk_ge : 55 - 2 * R ≤ k := by omega
          have hpair3 : (k + 3) * 12 + R * (A0.card * (A0.card - 1)) ≤ 756 := by
            have : (k + 3) * 12 ≤ (k + M'.card) * 12 := Nat.mul_le_mul_right 12 (by omega)
            omega
          have hR_le27 : R ≤ 27 := by omega
          have hR_le5 : R ≤ 5 := by
            by_contra hR6; push Not at hR6
            have hk_gt : k > (28 - R) + 1 := by omega
            have hd : 48 * (k - (28 - R) - 1) ≤ k * (28 - R) := hdisc hk_gt
            have hk5' : 5 ≤ k := hk5
            have hsub : k - (28 - R) - 1 = k - ((28 - R) + 1) := by omega
            rw [hsub] at hd
            have hp_le : 28 - R ≤ 22 := by omega
            have hp_ge : 1 ≤ 28 - R := by omega
            have hk_lo : (28 - R) + 1 ≤ k := by omega
            have h2R55 : 2 * R ≤ 55 := by omega
            zify [hk_lo, show R ≤ 28 by omega, h2R55] at hk5' hk_ge hp_le hp_ge hd
            by_cases hp2 : 28 - (R : ℤ) ≤ 2
            · nlinarith only [hk5', hp_ge, hp2, hd]
            · nlinarith only [hk_ge, hp_le, hp2, hd]
          have hRpos' : 1 ≤ R := hRpos
          have hfl_k : k ≤ A0.card * ((28 - A0.card) / 3) := hfl
          interval_cases R
          · -- R = 1: k = 53, hpair3: 56*12 + s*(s-1) ≤ 756 => s*(s-1) ≤ 84 => s ≤ 9!
            have hk53 : k = 53 := by omega
            have hs_le9 : A0.card ≤ 9 := by
              by_contra h10; push Not at h10
              have : 10 * 9 ≤ A0.card * (A0.card - 1) := Nat.mul_le_mul h10 (by omega)
              omega
            have hfl' : 53 ≤ A0.card * ((28 - A0.card) / 3) := by omega
            interval_cases hsc : A0.card <;> norm_num at hfl'
            exact ⟨rfl, hk53, rfl⟩
          · -- R = 2: k ≥ 51, hpair3: 54*12 + 2*s*(s-1) ≤ 756 => s*(s-1) ≤ 54 => s ≤ 7!
            have hs_le7 : A0.card ≤ 7 := by
              by_contra h8; push Not at h8
              have : 8 * 7 ≤ A0.card * (A0.card - 1) := Nat.mul_le_mul h8 (by omega)
              omega
            have hfl' : 51 ≤ A0.card * ((28 - A0.card) / 3) := by omega
            interval_cases hsc : A0.card <;> norm_num at hfl'
          · -- R = 3: k ≥ 49, hpair3: 52*12 + 3*s*(s-1) ≤ 756 => s*(s-1) ≤ 44 => s ≤ 7!
            have hs_le7 : A0.card ≤ 7 := by
              by_contra h8; push Not at h8
              have : 8 * 7 ≤ A0.card * (A0.card - 1) := Nat.mul_le_mul h8 (by omega)
              omega
            have hfl' : 49 ≤ A0.card * ((28 - A0.card) / 3) := by omega
            interval_cases hsc : A0.card <;> norm_num at hfl'
            omega
          · -- R = 4: k ≥ 47, hpair3: 50*12 + 4*s*(s-1) ≤ 756 => s*(s-1) ≤ 39 => s ≤ 6!
            have hs_le6 : A0.card ≤ 6 := by
              by_contra h7; push Not at h7
              have : 7 * 6 ≤ A0.card * (A0.card - 1) := Nat.mul_le_mul h7 (by omega)
              omega
            have hfl' : 47 ≤ A0.card * ((28 - A0.card) / 3) := by omega
            interval_cases hsc : A0.card <;> norm_num at hfl'
          · -- R = 5: k ≥ 45, hpair3: 48*12 + 5*s*(s-1) ≤ 756 => s*(s-1) ≤ 36 => s ≤ 6!
            have hs_le6 : A0.card ≤ 6 := by
              by_contra h7; push Not at h7
              have : 7 * 6 ≤ A0.card * (A0.card - 1) := Nat.mul_le_mul h7 (by omega)
              omega
            have hfl' : 45 ≤ A0.card * ((28 - A0.card) / 3) := by omega
            interval_cases hsc : A0.card <;> norm_num at hfl'
        obtain ⟨hR1, hk53, hA09⟩ := hunique
        right
        -- Cfin ⊆ K' has card 53, every B ∈ Cfin is ≠ A0 and meets A0!
        refine ⟨A0, hHK' hA0H, hA09, ?_⟩
        let V := {A : Finset (Fin 28) // A ∈ H}
        let Cfin : Finset (Finset (Fin 28)) := H.filter (fun A => ∃ hA : A ∈ H, (⟨A, hA⟩ : V) ∈ Cstar.supp)
        have hCfin_card : Cfin.card = 53 := by
          have hc' : Cfin.card = k := by
            refine Finset.card_bij (fun A hA =>
              (⟨⟨A, (Finset.mem_filter.mp hA).1⟩, (Finset.mem_filter.mp hA).2.choose_spec⟩ : Cstar.supp))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg (fun e : Cstar.supp => e.1.1) h)
              (fun e _ => ⟨e.1.1, Finset.mem_filter.mpr ⟨e.1.2, ⟨e.1.2, e.2⟩⟩, Subtype.ext (Subtype.ext rfl)⟩)
          omega
        -- Prove Cfin ⊆ K'.filter (fun B => B ≠ A0 ∧ (A0 ∩ B).Nonempty)
        have hsub : Cfin ⊆ K'.filter (fun B => B ≠ A0 ∧ (A0 ∩ B).Nonempty) := by
          intro B hBC
          have hBH : B ∈ H := (Finset.mem_filter.mp hBC).1
          have hBne : B ≠ A0 := fun hEq => hA0_notCfin (hEq ▸ hBC)
          refine Finset.mem_filter.mpr ⟨hHK' hBH, hBne, ?_⟩
          by_contra hnot
          have hdisj : Disjoint A0 B :=
            Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
          have hadj : (disjGraph H).Adj ⟨A0, hA0H⟩ ⟨B, hBH⟩ :=
            (hDG H _ _).mpr ⟨fun h => hBne (congrArg Subtype.val h).symm, hdisj⟩
          have hBsupp : (⟨B, hBH⟩ : V) ∈ Cstar.supp := (Finset.mem_filter.mp hBC).2.choose_spec
          have hA0supp : (⟨A0, hA0H⟩ : V) ∈ Cstar.supp :=
            (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨A0, hA0H⟩).mpr
              ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans
                ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨B, hBH⟩).mp hBsupp))
          exact hA0_notCfin (Finset.mem_filter.mpr ⟨hA0H, ⟨hA0H, hA0supp⟩⟩)
        rw [← hCfin_card]
        exact Finset.card_le_card hsub
      · push Not at hneg
        have hM'ne : M'.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨T, hTM'⟩ := hM'ne
        have hstrict : ∃ T ∈ K, T ∉ H :=
          ⟨T, hM'K hTM', fun hTH => (Finset.mem_sdiff.mp (hHK' hTH)).2 hTM'⟩
        have hcb := caseB_t1_bound_aux disjGraph hDG K H (r := 4) (by omega) hlo hlin
          (hHK'.trans Finset.sdiff_subset) hstrict hneg
        omega
  -- Now apply htry to M!
  rcases htry M hMK hM3 hMdisj hcard with hcol | ⟨A0, hA0sdiff, hA09, hhit53⟩
  · exact hcol
  · have hA0K : A0 ∈ K := (Finset.mem_sdiff.mp hA0sdiff).1
    have hA0notM : A0 ∉ M := (Finset.mem_sdiff.mp hA0sdiff).2
    -- Total blocks in K \ {A0} hitting A0 is ≤ 9 * ((28 - 9) / 3) = 9 * 6 = 54!
    let HitAll := (K.erase A0).filter (fun B => (A0 ∩ B).Nonempty)
    have hHitAll_le54 : HitAll.card ≤ 54 := by
      have hhit := hit_card_le_sum_deg_outside K HitAll A0 (Finset.filter_subset _ _)
        (fun B hB => (Finset.mem_filter.mp hB).2)
      calc HitAll.card
          ≤ ∑ v ∈ A0, ((K.erase A0).filter (fun B => v ∈ B)).card := hhit
        _ ≤ ∑ _v ∈ A0, 6 := Finset.sum_le_sum fun v hv => by
              have hdeg := vertex_deg_outside_block_le K hlo hlin hA0K hv
              rw [hA09] at hdeg; omega
        _ = 54 := by simp [hA09]
    -- Count how many blocks of M hit A0!
    let Mhit := M.filter (fun B => (A0 ∩ B).Nonempty)
    have hdisj_hit : Disjoint ((K \ M).filter (fun B => B ≠ A0 ∧ (A0 ∩ B).Nonempty)) Mhit :=
      Finset.disjoint_left.mpr fun B h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    have hunion_sub : ((K \ M).filter (fun B => B ≠ A0 ∧ (A0 ∩ B).Nonempty)) ∪ Mhit ⊆ HitAll := by
      intro B hB
      rcases Finset.mem_union.mp hB with h1 | h2
      · obtain ⟨hBsdiff, hBne, hBmeet⟩ := Finset.mem_filter.mp h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hBne, (Finset.mem_sdiff.mp hBsdiff).1⟩, hBmeet⟩
      · obtain ⟨hBM, hBmeet⟩ := Finset.mem_filter.mp h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun hEq => hA0notM (hEq ▸ hBM), hMK hBM⟩, hBmeet⟩
    have hMhit_le1 : Mhit.card ≤ 1 := by
      have hle := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisj_hit] at hle
      omega
    -- Therefore at most 1 block of M hits A0! Swap A0 into M to get M' of size M.card containing A0!
    have hex_swap : ∃ M' : Finset (Finset (Fin 28)),
        M' ⊆ K ∧ A0 ∈ M' ∧ M'.card = M.card ∧
        (∀ A ∈ M', ∀ B ∈ M', A ≠ B → Disjoint A B) := by
      by_cases h0 : Mhit.card = 0
      · -- A0 is disjoint from ALL of M! Drop any one block B0 ∈ M and insert A0!
        obtain ⟨B0, hB0M⟩ := Finset.card_pos.mp (show 0 < M.card by omega)
        refine ⟨insert A0 (M.erase B0), ?_, Finset.mem_insert_self _ _, ?_, ?_⟩
        · exact Finset.insert_subset hA0K ((Finset.erase_subset B0 M).trans hMK)
        · rw [Finset.card_insert_of_notMem (fun h => hA0notM (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hB0M]; omega
        · intro A hA B hB hne
          have hA0_disj_M : ∀ X ∈ M, Disjoint A0 X := by
            intro X hXM
            rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
            intro hneX
            have : X ∈ Mhit := Finset.mem_filter.mpr ⟨hXM, hneX⟩
            have := Finset.card_pos.mpr ⟨X, this⟩; omega
          rcases Finset.mem_insert.mp hA with rfl | hAE <;> rcases Finset.mem_insert.mp hB with rfl | hBE
          · exact absurd rfl hne
          · exact hA0_disj_M B (Finset.mem_of_mem_erase hBE)
          · exact (hA0_disj_M A (Finset.mem_of_mem_erase hAE)).symm
          · exact hMdisj A (Finset.mem_of_mem_erase hAE) B (Finset.mem_of_mem_erase hBE) hne
      · -- Mhit.card = 1: let B0 be the unique block of M hitting A0, swap B0 -> A0!
        obtain ⟨B0, hB0hit⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        have hB0M : B0 ∈ M := (Finset.mem_filter.mp hB0hit).1
        refine ⟨insert A0 (M.erase B0), ?_, Finset.mem_insert_self _ _, ?_, ?_⟩
        · exact Finset.insert_subset hA0K ((Finset.erase_subset B0 M).trans hMK)
        · rw [Finset.card_insert_of_notMem (fun h => hA0notM (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hB0M]; omega
        · intro A hA B hB hne
          have hA0_disj_er : ∀ X ∈ M.erase B0, Disjoint A0 X := by
            intro X hX
            rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
            intro hneX
            have hXhit : X ∈ Mhit := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hX, hneX⟩
            have hEq : X = B0 := Finset.card_le_one.mp hMhit_le1 X hXhit B0 hB0hit
            exact (Finset.mem_erase.mp hX).1 hEq
          rcases Finset.mem_insert.mp hA with rfl | hAE <;> rcases Finset.mem_insert.mp hB with rfl | hBE
          · exact absurd rfl hne
          · exact hA0_disj_er B hBE
          · exact (hA0_disj_er A hAE).symm
          · exact hMdisj A (Finset.mem_of_mem_erase hAE) B (Finset.mem_of_mem_erase hBE) hne
    obtain ⟨M', hM'K, hA0M', hM'card, hM'disj⟩ := hex_swap
    rcases htry M' hM'K (by omega) hM'disj (by omega) with hcol | ⟨A1, hA1sdiff, hA19, hhit1⟩
    · exact hcol
    · -- IMPOSSIBLE! Both A0 ∈ M' and A1 ∈ K \ M' have card 9, plus ≥ 53 blocks in K \ M' of card ≥ 4,
      -- plus ≥ 2 other blocks of M' of card ≥ 4: total pairs ≥ 2*72 + 55*12 = 144 + 660 = 804 > 756!
      exfalso
      have hA1K : A1 ∈ K := (Finset.mem_sdiff.mp hA1sdiff).1
      have hA1notM' : A1 ∉ M' := (Finset.mem_sdiff.mp hA1sdiff).2
      have hA1neA0 : A1 ≠ A0 := fun h => hA1notM' (h ▸ hA0M')
      have hK_ge57 : 57 ≤ K.card := by
        have hsub : ((K \ M').filter (fun B => B ≠ A1 ∧ (A1 ∩ B).Nonempty)) ⊆ (K \ M').erase A1 :=
          fun B hB => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hB).2.1, (Finset.mem_filter.mp hB).1⟩
        have h1 : 53 ≤ ((K \ M').erase A1).card := hhit1.trans (Finset.card_le_card hsub)
        rw [Finset.card_erase_of_mem hA1sdiff, Finset.card_sdiff_of_subset hM'K] at h1
        omega
      have hpc := pair_count_le K hlin
      let Two : Finset (Finset (Fin 28)) := {A0, A1}
      have hTwo_sub : Two ⊆ K := Finset.insert_subset hA0K (Finset.singleton_subset_iff.mpr hA1K)
      have hsplit : ∑ A ∈ K, A.card * (A.card - 1) =
          (∑ A ∈ Two, A.card * (A.card - 1)) + ∑ A ∈ K \ Two, A.card * (A.card - 1) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTwo_sub]
      have hTwo_sum : ∑ A ∈ Two, A.card * (A.card - 1) = 144 := by
        rw [Finset.sum_pair hA1neA0.symm, hA09, hA19]
      have hRest_sum : (K.card - 2) * 12 ≤ ∑ A ∈ K \ Two, A.card * (A.card - 1) := by
        have hRest_card : (K \ Two).card = K.card - 2 := by
          rw [Finset.card_sdiff_of_subset hTwo_sub, Finset.card_pair hA1neA0.symm]
        calc (K.card - 2) * 12 = ∑ _A ∈ K \ Two, 12 := by simp [hRest_card]
          _ ≤ ∑ A ∈ K \ Two, A.card * (A.card - 1) := Finset.sum_le_sum fun A hA => by
                have := hlo A (Finset.mem_sdiff.mp hA).1
                have h12 : 4 * 3 ≤ A.card * (A.card - 1) := Nat.mul_le_mul this (by omega)
                exact h12
      omega

/- ## Section 4: Upgraded Bounded-Rank `stopA_bounded_rank` + Zero-Deficit Pair-Packing of `Kbig` -/

/- Bounded-rank pairwise-intersecting upper bound:
for ANY pairwise-intersecting linear hypergraph `H` on `Fin n` with `∀ A ∈ H, r ≤ A.card ∧ A.card ≤ b` (`3 ≤ r`),
`H.card ≤ max ((n - 1) / (r - 1)) (b * b - b + 1)`. -/
lemma bounded_pairwise_inter_card_le {n r b : ℕ} (H : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hrb : r ≤ b)
    (hlo : ∀ A ∈ H, r ≤ A.card) (hhi : ∀ A ∈ H, A.card ≤ b)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty) :
    H.card ≤ max ((n - 1) / (r - 1)) (b * b - b + 1) := by
  by_cases hemp : H = ∅
  · simp [hemp]
  · by_cases hstar : ∃ v : Fin n, ∀ A ∈ H, v ∈ A
    · obtain ⟨v, hv⟩ := hstar
      have hdeg := vertex_deg_le H hlo hlin v
      have hfilt : H.filter (fun A => v ∈ A) = H := Finset.filter_true_of_mem hv
      rw [hfilt] at hdeg
      have hle : H.card ≤ (n - 1) / (r - 1) := (Nat.le_div_iff_mul_le (by omega : 0 < r - 1)).mpr hdeg
      exact hle.trans (le_max_left _ _)
    · push Not at hstar
      obtain ⟨A0, hA0H⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      -- Every v ∈ A0 misses some block B_v ∈ H, so every other block through v hits B_v at a distinct point!
      -- Hence deg_H(v) ≤ B_v.card ≤ b, so outside A0 at most b - 1 blocks per v ∈ A0!
      have hdeg_out : ∀ v ∈ A0, ((H.erase A0).filter (fun A => v ∈ A)).card ≤ b - 1 := by
        intro v hvA0
        obtain ⟨Bv, hBvH, hvnotBv⟩ := hstar v
        let S := H.filter (fun A => v ∈ A)
        have hA0S : A0 ∈ S := Finset.mem_filter.mpr ⟨hA0H, hvA0⟩
        have hmeet_Bv : ∀ A ∈ S, ∃ u : Fin n, u ∈ A ∧ u ∈ Bv := by
          intro A hAS
          have hAH : A ∈ H := (Finset.mem_filter.mp hAS).1
          have hvA : v ∈ A := (Finset.mem_filter.mp hAS).2
          have hne : A ≠ Bv := fun h => hvnotBv (h ▸ hvA)
          obtain ⟨u, hu⟩ := hinter A hAH Bv hBvH hne
          exact ⟨u, (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hu).2⟩
        have hSle : S.card ≤ Bv.card := by
          refine Finset.card_le_card_of_injOn (fun A => if h : A ∈ S then (hmeet_Bv A h).choose else v) ?_ ?_
          · intro A hA; simp only [Finset.mem_coe] at hA ⊢; rw [dif_pos hA]; exact (hmeet_Bv A hA).choose_spec.2
          · intro A1 hA1 A2 hA2 hEq
            simp only [Finset.mem_coe] at hA1 hA2
            simp only [dif_pos hA1, dif_pos hA2] at hEq
            set u := (hmeet_Bv A1 hA1).choose
            have hu1 : u ∈ A1 := (hmeet_Bv A1 hA1).choose_spec.1
            have huBv : u ∈ Bv := (hmeet_Bv A1 hA1).choose_spec.2
            have hu2 : u ∈ A2 := hEq ▸ (hmeet_Bv A2 hA2).choose_spec.1
            have huv : u ≠ v := fun h => hvnotBv (h ▸ huBv)
            by_contra hne
            have hsub : ({v, u} : Finset (Fin n)) ⊆ A1 ∩ A2 := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hA1).2, (Finset.mem_filter.mp hA2).2⟩
              · exact Finset.mem_inter.mpr ⟨hu1, hu2⟩
            have h2 : 2 ≤ (A1 ∩ A2).card := (Finset.card_pair huv.symm) ▸ Finset.card_le_card hsub
            have := hlin A1 (Finset.mem_filter.mp hA1).1 A2 (Finset.mem_filter.mp hA2).1 hne
            omega
        have hfeq : (H.erase A0).filter (fun A => v ∈ A) = S.erase A0 := by
          ext A; simp only [S, Finset.mem_filter, Finset.mem_erase]; tauto
        rw [hfeq, Finset.card_erase_of_mem hA0S]
        have := hhi Bv hBvH
        omega
      have hhit := hit_card_le_sum_deg_outside H (H.erase A0) A0 (Finset.Subset.refl _)
        (fun B hB => hinter A0 hA0H B (Finset.mem_of_mem_erase hB) (Finset.mem_erase.mp hB).1.symm)
      rw [Finset.card_erase_of_mem hA0H] at hhit
      have hle : H.card - 1 ≤ A0.card * (b - 1) := by
        calc H.card - 1 ≤ ∑ v ∈ A0, ((H.erase A0).filter (fun A => v ∈ A)).card := hhit
          _ ≤ ∑ _v ∈ A0, (b - 1) := Finset.sum_le_sum hdeg_out
          _ = A0.card * (b - 1) := by simp
      have hA0b : A0.card * (b - 1) ≤ b * (b - 1) := Nat.mul_le_mul_right _ (hhi A0 hA0H)
      have hbb : b * (b - 1) = b * b - b := by rw [Nat.mul_sub_left_distrib, mul_one]
      have hcard_le : H.card ≤ b * b - b + 1 := by
        have hpos : 1 ≤ H.card := Finset.card_pos.mpr ⟨A0, hA0H⟩
        omega
      exact hcard_le.trans (le_max_right _ _)

/- **THEOREM W8-9 (UPGRADED BOUNDED-RANK `stopA_bounded_rank`, `r ≤ |A| ≤ b ≤ 2r - 3`)**:
For EVERY `3 ≤ r ≤ b` with `b + 3 ≤ 2 * r`, if `(B1)`, `(B2)`, `(A)` hold for budget `T`, then
EVERY linear hypergraph `K'` on `Fin n` with `r ≤ |A| ≤ b` and `K'.card ≤ 2 * (n - t)` (`t ≤ T`)
is properly `(n - t)`-pair-colorable! -/
include disjGraph hDG in
theorem stopA_bounded_rank_aux {n r b T t : ℕ} (K' : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hrb : r ≤ b) (hb_lt : b + 3 ≤ 2 * r)
    (hlo : ∀ A ∈ K', r ≤ A.card) (hhi : ∀ A ∈ K', A.card ≤ b)
    (hlin : ∀ A ∈ K', ∀ B ∈ K', A ≠ B → (A ∩ B).card ≤ 1)
    (hB1 : max ((n - 1) / (r - 1)) (b * b - b + 1) + T ≤ n)
    (hB2 : 2 * (r - 1) * T + (r - 1) * (2 * b * b - 1) < (r - 2) * n)
    (hA_cond : 2 * b ≤ n ∧ 2 * (r - 1) * T + (r - 2) * (b * b) < (2 * r - 2 - b) * n)
    (htT : t ≤ T) (hK'_le : K'.card ≤ 2 * (n - t)) :
    ∃ c : K' → Fin (n - t), ∀ A B : K', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have htn : t ≤ n := by omega
  have hno_viol : ∀ H ⊆ K', H.card + (disjGraph H).oddComponents.ncard ≤ 2 * (n - t) := by
    intro H hHK'
    by_contra hgt
    have hviol : 2 * (n - t) + 1 ≤ H.card + (disjGraph H).oddComponents.ncard := by omega
    have hH_lo : ∀ A ∈ H, r ≤ A.card := fun A hA => hlo A (hHK' hA)
    have hH_hi : ∀ A ∈ H, A.card ≤ b := fun A hA => hhi A (hHK' hA)
    have hH_lin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1 :=
      fun A hA B hB hne => hlin A (hHK' hA) B (hHK' hB) hne
    let V := {A : Finset (Fin n) // A ∈ H}
    let Comp := (disjGraph H).ConnectedComponent
    by_cases hneg : ∃ C : Comp,
        ∃ v : C.supp → ℝ, dotProduct v ((Matrix.of fun (A B : C.supp) =>
          if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) < 0
    · -- Case A: negative component Cstar, R ≤ b^2, HitSet ≥ 2*(n - t) - R!
      obtain ⟨Cstar, hnv⟩ := hneg
      let k : ℕ := Fintype.card Cstar.supp
      let R : ℕ := H.card - k
      let Cfin : Finset (Finset (Fin n)) := H.filter (fun A => ∃ hA : A ∈ H, (⟨A, hA⟩ : V) ∈ Cstar.supp)
      have hCfin_sub : Cfin ⊆ H := Finset.filter_subset _ _
      have hCfin_card : Cfin.card = k := by
        refine Finset.card_bij (fun A hA =>
          (⟨⟨A, (Finset.mem_filter.mp hA).1⟩, (Finset.mem_filter.mp hA).2.choose_spec⟩ : Cstar.supp))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg (fun e : Cstar.supp => e.1.1) h)
          (fun e _ => ⟨e.1.1, Finset.mem_filter.mpr ⟨e.1.2, ⟨e.1.2, e.2⟩⟩, Subtype.ext (Subtype.ext rfl)⟩)
      have hk_le_H : k ≤ H.card := hCfin_card ▸ Finset.card_le_card hCfin_sub
      have hk_ge_r1 : r + 1 ≤ k := neg_comp_card_ge_r_add_one disjGraph hDG H (by omega) hH_lo Cstar hnv
      -- Edge in Cstar gives R ≤ b^2
      have hex_edge : ∃ A1 B1 : Cstar.supp, (disjGraph H).Adj A1.1 B1.1 := by
        have hgt1 : 1 < (Finset.univ : Finset Cstar.supp).card := by rw [Finset.card_univ]; omega
        obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.mp hgt1
        have hreach : (disjGraph H).Reachable x.1 y.1 := by
          rw [← SimpleGraph.ConnectedComponent.eq]
          exact ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar x.1).mp x.2).trans
            ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar y.1).mp y.2).symm
        have hadj_ex : ∀ {u v : V}, (disjGraph H).Reachable u v → u ≠ v → ∃ w, (disjGraph H).Adj u w := by
          intro u v hr' huv; obtain ⟨p⟩ := hr'
          cases p with
          | nil => exact absurd rfl huv
          | cons h _ => exact ⟨_, h⟩
        obtain ⟨w, hadj⟩ := hadj_ex hreach (fun h => hxy (Subtype.ext h))
        have hw_in : w ∈ Cstar.supp :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar w).mpr
            ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans
              ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar x.1).mp x.2))
        exact ⟨x, ⟨w, hw_in⟩, hadj⟩
      obtain ⟨e1, e2, hadj12⟩ := hex_edge
      have hR_b2 : R ≤ b * b :=
        (adj_card_mul_ge_outside disjGraph hDG H hH_lin Cstar hadj12).trans
          (Nat.mul_le_mul (hH_hi e1.1.1 e1.1.2) (hH_hi e2.1.1 e2.1.2))
      let oddOther : Set Comp := (disjGraph H).oddComponents \ {Cstar}
      have heven := card_add_oddComponents_even disjGraph H
      have hviol2 : 2 * (n - t) + 2 ≤ H.card + (disjGraph H).oddComponents.ncard := by
        rcases heven with ⟨q, hq⟩; omega
      have hodd_le : (disjGraph H).oddComponents.ncard ≤ 1 + oddOther.ncard := by
        have hsub : (disjGraph H).oddComponents ⊆ insert Cstar oddOther := by
          intro C hC; exact if hEq : C = Cstar then Or.inl hEq else Or.inr ⟨hC, hEq⟩
        exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)).trans (by omega)
      have hH_le : H.card ≤ 2 * (n - t) := (Finset.card_le_card hHK').trans hK'_le
      have hoddOther_le_R : oddOther.ncard ≤ R := by
        let Rfin : Finset V := Finset.univ.filter (fun A : V => A ∉ Cstar.supp)
        have hRfin_card : Rfin.card = R := by
          have hC' : (Finset.univ.filter (fun A : V => A ∈ Cstar.supp)).card = k := by
            refine Finset.card_bij (fun A hA => (⟨A, (Finset.mem_filter.mp hA).2⟩ : Cstar.supp))
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩, rfl⟩)
          have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
            (p := fun A : V => A ∈ Cstar.supp)
          have hV : (Finset.univ : Finset V).card = H.card := by simp [V]
          rw [hC', hV] at hpart
          have hReq : (Finset.univ.filter (fun A : V => ¬ A ∈ Cstar.supp)).card = Rfin.card := rfl
          rw [hReq] at hpart; omega
        let pick : Comp → V := fun C => C.nonempty_supp.choose
        have hpick_inj : Function.Injective pick := by
          intro D1 D2 hEq
          have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff D1 (pick D1)).mp D1.nonempty_supp.choose_spec
          have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff D2 (pick D2)).mp D2.nonempty_supp.choose_spec
          rw [← h1, ← h2, hEq]
        have himg : pick '' oddOther ⊆ (Rfin : Set V) := by
          rintro _ ⟨C, hC, rfl⟩
          rw [Finset.mem_coe]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
          have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C (pick C)).mp C.nonempty_supp.choose_spec
          have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar (pick C)).mp hmem
          exact hC.2 (h1.symm.trans h2)
        calc oddOther.ncard = (pick '' oddOther).ncard := (Set.ncard_image_of_injective _ hpick_inj).symm
          _ ≤ (Rfin : Set V).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
          _ = R := by rw [Set.ncard_coe_finset, hRfin_card]
      have hR_pos : 1 ≤ R := by omega
      have hRset_ne : (H \ Cfin).Nonempty := by
        refine Finset.card_pos.mp ?_
        rw [Finset.card_sdiff_of_subset hCfin_sub, hCfin_card]; omega
      obtain ⟨A0, hA0_sdiff⟩ := hRset_ne
      have hA0H : A0 ∈ H := (Finset.mem_sdiff.mp hA0_sdiff).1
      have hA0_notCfin : A0 ∉ Cfin := (Finset.mem_sdiff.mp hA0_sdiff).2
      let vA0 : V := ⟨A0, hA0H⟩
      let C0 : Comp := (disjGraph H).connectedComponentMk vA0
      have hC0_ne : C0 ≠ Cstar := fun hEq =>
        hA0_notCfin (Finset.mem_filter.mpr ⟨hA0H, ⟨hA0H, (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar vA0).mpr hEq⟩⟩)
      let OtherOddFin : Finset Comp := Finset.univ.filter (fun C : Comp => C ∈ oddOther ∧ C ≠ C0)
      have hOtherOdd_card : oddOther.ncard - 1 ≤ OtherOddFin.card := by
        have hset : (OtherOddFin : Set Comp) = oddOther \ {C0} := by
          ext C; simp only [OtherOddFin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_sdiff, Set.mem_singleton_iff]
        have hsub : oddOther ⊆ insert C0 (oddOther \ {C0}) := by
          intro C hC; exact if hEq : C = C0 then Or.inl hEq else Or.inr ⟨hC, hEq⟩
        have h1 : oddOther.ncard ≤ (oddOther \ {C0}).ncard + 1 :=
          (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
        rw [← hset, Set.ncard_coe_finset] at h1; omega
      let rep : Comp → Finset (Fin n) := fun C => (C.nonempty_supp.choose : V).1
      let RepSet : Finset (Finset (Fin n)) := OtherOddFin.image rep
      have hrep_inj : Set.InjOn rep (OtherOddFin : Set Comp) := by
        intro C1 _ C2 _ hEq
        have hm1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C1 C1.nonempty_supp.choose).mp C1.nonempty_supp.choose_spec
        have hm2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C2 C2.nonempty_supp.choose).mp C2.nonempty_supp.choose_spec
        have hv : C1.nonempty_supp.choose = C2.nonempty_supp.choose := Subtype.ext hEq
        rw [← hm1, ← hm2, hv]
      have hRep_card : RepSet.card = OtherOddFin.card := Finset.card_image_of_injOn hrep_inj
      have hDisj_CR : Disjoint Cfin RepSet := by
        rw [Finset.disjoint_left]
        intro B hBC hBR
        obtain ⟨C, hCmem, hBeq⟩ := Finset.mem_image.mp hBR
        have hCne : C ≠ Cstar := (Finset.mem_filter.mp hCmem).2.1.2
        have hBH : B ∈ H := hCfin_sub hBC
        have hB_in_Cstar : (⟨B, hBH⟩ : V) ∈ Cstar.supp := (Finset.mem_filter.mp hBC).2.choose_spec
        have hrep_eq : C.nonempty_supp.choose = (⟨B, hBH⟩ : V) := Subtype.ext hBeq
        have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨B, hBH⟩).mp hB_in_Cstar
        have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp C.nonempty_supp.choose_spec
        rw [hrep_eq] at h2; exact hCne (h2.symm.trans h1)
      let HitSet : Finset (Finset (Fin n)) := Cfin ∪ RepSet
      have hHit_sub : HitSet ⊆ H.erase A0 := by
        intro B hB
        rcases Finset.mem_union.mp hB with hBC | hBR
        · exact Finset.mem_erase.mpr ⟨fun hEq => hA0_notCfin (hEq ▸ hBC), hCfin_sub hBC⟩
        · obtain ⟨C, hCmem, rfl⟩ := Finset.mem_image.mp hBR
          have hCne0 : C ≠ C0 := (Finset.mem_filter.mp hCmem).2.2
          refine Finset.mem_erase.mpr ⟨fun hEq => ?_, C.nonempty_supp.choose.2⟩
          have hv : C.nonempty_supp.choose = vA0 := Subtype.ext hEq
          have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp C.nonempty_supp.choose_spec
          rw [hv] at h2; exact hCne0 h2.symm
      have hHit_meet : ∀ B ∈ HitSet, (A0 ∩ B).Nonempty := by
        intro B hB
        have hBH : B ∈ H := Finset.mem_of_mem_erase (hHit_sub hB)
        have hBne : B ≠ A0 := (Finset.mem_erase.mp (hHit_sub hB)).1
        have hdiff : C0 ≠ (disjGraph H).connectedComponentMk (⟨B, hBH⟩ : V) := by
          rcases Finset.mem_union.mp hB with hBC | hBR
          · have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨B, hBH⟩).mp (Finset.mem_filter.mp hBC).2.choose_spec
            rw [h1]; exact hC0_ne
          · obtain ⟨C, hCmem, hBeq⟩ := Finset.mem_image.mp hBR
            have hCne0 : C ≠ C0 := (Finset.mem_filter.mp hCmem).2.2
            have hv : C.nonempty_supp.choose = (⟨B, hBH⟩ : V) := Subtype.ext hBeq
            have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp C.nonempty_supp.choose_spec
            rw [hv] at h2; rw [h2]; exact hCne0.symm
        have hnadj : ¬ (disjGraph H).Adj vA0 ⟨B, hBH⟩ := fun hadj =>
          hdiff (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)
        by_contra hnot
        have hdisj : Disjoint A0 B :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
        exact hnadj ((hDG H _ _).mpr ⟨fun h => hBne (congrArg Subtype.val h).symm, hdisj⟩)
      have hHit_card : 2 * (n - t) - R ≤ HitSet.card := by
        rw [Finset.card_union_of_disjoint hDisj_CR, hCfin_card, hRep_card]; omega
      have hwh := weighted_hit_sum_le_w8 H HitSet hH_lin hA0H hHit_sub hHit_meet
      have hHit_mul : (2 * (n - t) - R) * (r - 1) ≤ b * (n - b) := by
        calc (2 * (n - t) - R) * (r - 1)
            ≤ HitSet.card * (r - 1) := Nat.mul_le_mul_right _ hHit_card
          _ = ∑ _B ∈ HitSet, (r - 1) := by simp
          _ ≤ ∑ B ∈ HitSet, (B.card - 1) := Finset.sum_le_sum fun B hB => by
                have := hH_lo B (Finset.mem_of_mem_erase (hHit_sub hB)); omega
          _ ≤ A0.card * (n - A0.card) := hwh
          _ ≤ b * (n - b) := prod_sub_le_of_le_half_w8 n A0.card b (hH_hi A0 hA0H) hA_cond.1
      have h1 : 1 ≤ r := by omega
      have h2 : 2 ≤ r := by omega
      have hbn : b ≤ n := by omega
      have hR2 : R ≤ 2 * (n - t) := by omega
      have hbr2 : b ≤ 2 * r - 2 := by omega
      have h2r2 : 2 ≤ 2 * r := by omega
      have htT' : 2 * (r - 1) * t ≤ 2 * (r - 1) * T := Nat.mul_le_mul_left _ htT
      have hA2 := hA_cond.2
      zify [h1, h2, htn, hbn, hR2, hbr2, h2r2] at hr hrb hb_lt hR_b2 htT' hA2 hHit_mul
      nlinarith only [hr, hrb, hb_lt, hR_b2, htT', hA2, hHit_mul]
    · -- Case B: all sMatComp PSD! Split on whether any component has size ≥ 2!
      push Not at hneg
      by_cases hbig : ∃ C : Comp, 2 ≤ Fintype.card C.supp
      · obtain ⟨C1, hC1_ge2⟩ := hbig
        have hex_edge : ∃ A B : C1.supp, (disjGraph H).Adj A.1 B.1 := by
          have hgt1 : 1 < (Finset.univ : Finset C1.supp).card := by rw [Finset.card_univ]; omega
          obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.mp hgt1
          have hreach : (disjGraph H).Reachable x.1 y.1 := by
            rw [← SimpleGraph.ConnectedComponent.eq]
            exact ((SimpleGraph.ConnectedComponent.mem_supp_iff C1 x.1).mp x.2).trans
              ((SimpleGraph.ConnectedComponent.mem_supp_iff C1 y.1).mp y.2).symm
          have hadj_ex : ∀ {u v : V}, (disjGraph H).Reachable u v → u ≠ v → ∃ w, (disjGraph H).Adj u w := by
            intro u v hr' huv; obtain ⟨p⟩ := hr'
            cases p with
            | nil => exact absurd rfl huv
            | cons h _ => exact ⟨_, h⟩
          obtain ⟨w, hadj⟩ := hadj_ex hreach (fun h => hxy (Subtype.ext h))
          have hw_in : w ∈ C1.supp :=
            (SimpleGraph.ConnectedComponent.mem_supp_iff C1 w).mpr
              ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans
                ((SimpleGraph.ConnectedComponent.mem_supp_iff C1 x.1).mp x.2))
          exact ⟨x, ⟨w, hw_in⟩, hadj⟩
        obtain ⟨A1, B1, hadj1⟩ := hex_edge
        have hR1_le : H.card - Fintype.card C1.supp ≤ b * b :=
          (adj_card_mul_ge_outside disjGraph hDG H hH_lin C1 hadj1).trans
            (Nat.mul_le_mul (hH_hi A1.1.1 A1.1.2) (hH_hi B1.1.1 B1.1.2))
        have hsMat_psd : ∀ x : V → ℝ, 0 ≤ dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) =>
            if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) := by
          intro x; rw [sMat_quad_split disjGraph H x]; exact Finset.sum_nonneg fun C _ => hneg C _
        have hker_sub : LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) =>
              if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) =>
              if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)) ≤
            LinearMap.ker (Matrix.mulVecLin (Matrix.of fun (A B : {A // A ∈ H}) =>
              if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)) := by
          intro x hx
          change (Matrix.of fun (A B : {A // A ∈ H}) =>
            if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x = 0
          have hgx : ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) *
              (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x = 0 := hx
          have hq0 : dotProduct x (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) *
              (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x) = 0 := by
            rw [hgx, dotProduct_zero]
          rw [dotProduct_gramMat_eq disjGraph hDG H hH_lin x] at hq0
          have hs0 : dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) =>
              if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) = 0 := by
            have h1 : 0 ≤ (∑ A : V, x A) ^ 2 := sq_nonneg _
            have h2 := hsMat_psd x
            linarith
          exact psd_mulVec_eq_zero_of_quad_eq_zero (sMat_isHermitian disjGraph H) hsMat_psd hs0
        have hsMat_rank_le : (Matrix.of fun (A B : {A // A ∈ H}) =>
            if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0).rank ≤ n := by
          have hker_le := Submodule.finrank_mono hker_sub
          have hfn_S := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (Matrix.of fun (A B : {A // A ∈ H}) =>
            if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0))
          have hfn_G := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) =>
            if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) =>
            if v ∈ A.1 then (1 : ℝ) else 0)ᵀ))
          have hG_le : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) =>
            if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) =>
            if v ∈ A.1 then (1 : ℝ) else 0)ᵀ))) ≤ n := gramMat_rank_le H
          change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (Matrix.of fun (A B : {A // A ∈ H}) =>
            if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0))) ≤ n
          omega
        have hC1_rank_le : (Matrix.of fun (A B : C1.supp) =>
            if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0).rank ≤ n := by
          have h1 : (Matrix.of fun (A B : C1.supp) =>
              if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0).rank ≤
              ∑ C : Comp, (Matrix.of fun (A B : C.supp) =>
                if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0).rank :=
            Finset.single_le_sum (f := fun C : Comp => (Matrix.of fun (A B : C.supp) =>
              if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0).rank)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ C1)
          exact (h1.trans (sum_comp_rank_le_sMat_rank disjGraph H)).trans hsMat_rank_le
        have hC1_mul : Fintype.card C1.supp * (r - 1) ≤ n * r :=
          (caseB_comp_rank_nat_ineq disjGraph H (by omega) hH_lo C1 (hneg C1)).trans
            (Nat.mul_le_mul_right r hC1_rank_le)
        have hodd_le : (disjGraph H).oddComponents.ncard ≤ 1 + (H.card - Fintype.card C1.supp) := by
          let Rfin : Finset V := Finset.univ.filter (fun A : V => A ∉ C1.supp)
          have hRfin_card : Rfin.card = H.card - Fintype.card C1.supp := by
            have hC' : (Finset.univ.filter (fun A : V => A ∈ C1.supp)).card = Fintype.card C1.supp := by
              refine Finset.card_bij (fun A hA => (⟨A, (Finset.mem_filter.mp hA).2⟩ : C1.supp))
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩, rfl⟩)
            have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
              (p := fun A : V => A ∈ C1.supp)
            have hV : (Finset.univ : Finset V).card = H.card := by simp [V]
            rw [hC', hV] at hpart
            have hReq : (Finset.univ.filter (fun A : V => ¬ A ∈ C1.supp)).card = Rfin.card := rfl
            rw [hReq] at hpart; omega
          let pick : Comp → V := fun C => C.nonempty_supp.choose
          have hpick_inj : Function.Injective pick := by
            intro D1 D2 hEq
            have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff D1 (pick D1)).mp D1.nonempty_supp.choose_spec
            have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff D2 (pick D2)).mp D2.nonempty_supp.choose_spec
            rw [← h1, ← h2, hEq]
          have himg : pick '' ((disjGraph H).oddComponents \ {C1}) ⊆ (Rfin : Set V) := by
            rintro _ ⟨C, hC, rfl⟩
            rw [Finset.mem_coe]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
            have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C (pick C)).mp C.nonempty_supp.choose_spec
            have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C1 (pick C)).mp hmem
            exact hC.2 (h1.symm.trans h2)
          have hother_le : ((disjGraph H).oddComponents \ {C1}).ncard ≤ Rfin.card := by
            calc ((disjGraph H).oddComponents \ {C1}).ncard
                = (pick '' ((disjGraph H).oddComponents \ {C1})).ncard := (Set.ncard_image_of_injective _ hpick_inj).symm
              _ ≤ (Rfin : Set V).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
              _ = Rfin.card := Set.ncard_coe_finset Rfin
          have hsub : (disjGraph H).oddComponents ⊆ insert C1 ((disjGraph H).oddComponents \ {C1}) := by
            intro C hC; exact if hEq : C = C1 then Or.inl hEq else Or.inr ⟨hC, hEq⟩
          have h1 : (disjGraph H).oddComponents.ncard ≤ ((disjGraph H).oddComponents \ {C1}).ncard + 1 :=
            (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
          omega
        have hev := card_add_oddComponents_even disjGraph H
        have hviol2 : 2 * (n - t) + 2 ≤ H.card + (disjGraph H).oddComponents.ncard := by
          rcases hev with ⟨q, hq⟩; omega
        have hC1_le_H : Fintype.card C1.supp ≤ H.card := by
          have h1 : Fintype.card C1.supp = (Finset.univ.filter (fun A : V => A ∈ C1.supp)).card := by
            refine Finset.card_bij (fun (e : C1.supp) _ => e.1)
              (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
          rw [h1]
          calc (Finset.univ.filter (fun A : V => A ∈ C1.supp)).card
              ≤ (Finset.univ : Finset V).card := Finset.card_filter_le _ _
            _ = H.card := by simp [V]
        have hC1_lo : 2 * (n - t) + 1 ≤ Fintype.card C1.supp + 2 * (b * b) := by omega
        have h1' : 1 ≤ r := by omega
        have h2' : 2 ≤ r := by omega
        have h3' : 1 ≤ 2 * b * b := by nlinarith
        have htT' : 2 * (r - 1) * t ≤ 2 * (r - 1) * T := Nat.mul_le_mul_left _ htT
        zify [h1', h2', h3', htn] at hr hB2 htT' hC1_lo hC1_mul
        nlinarith only [hr, hB2, htT', hC1_lo, hC1_mul]
      · push Not at hbig
        have hinter : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty := by
          intro A hA B hB hAB
          by_contra hnot
          have hdisj : Disjoint A B :=
            Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
          let vA : V := ⟨A, hA⟩
          let vB : V := ⟨B, hB⟩
          have hneV : vA ≠ vB := fun h => hAB (congrArg Subtype.val h)
          have hadj : (disjGraph H).Adj vA vB := (hDG H vA vB).mpr ⟨hneV, hdisj⟩
          let C := (disjGraph H).connectedComponentMk vA
          have hvA_mem : vA ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C vA).mpr rfl
          have hvB_mem : vB ∈ C.supp :=
            (SimpleGraph.ConnectedComponent.mem_supp_iff C vB).mpr
              (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm
          have hpair : ({⟨vA, hvA_mem⟩, ⟨vB, hvB_mem⟩} : Finset C.supp).card = 2 :=
            Finset.card_pair (fun h => hneV (congrArg Subtype.val h))
          have hle2 : 2 ≤ Fintype.card C.supp := by rw [← hpair]; exact Finset.card_le_univ _
          have := hbig C; omega
        have hH_le_max := bounded_pairwise_inter_card_le H hr hrb hH_lo hH_hi hH_lin hinter
        have hodd_le_H : (disjGraph H).oddComponents.ncard ≤ H.card := by
          let pick : Comp → V := fun C => C.nonempty_supp.choose
          have hpick_inj : Function.Injective pick := by
            intro D1 D2 hEq
            have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff D1 (pick D1)).mp D1.nonempty_supp.choose_spec
            have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff D2 (pick D2)).mp D2.nonempty_supp.choose_spec
            rw [← h1, ← h2, hEq]
          calc (disjGraph H).oddComponents.ncard
              = (pick '' (disjGraph H).oddComponents).ncard := (Set.ncard_image_of_injective _ hpick_inj).symm
            _ ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
            _ = H.card := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
        omega
  obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ :=
    tutte_matching_or_violator_colors disjGraph hDG K' hK'_le hno_viol
  exact coloring_of_disjoint_matching_colors K' hK'_le L R hL hR hLi hRi hLR hd

end SpectralW8

/- ## Section 5: Public Def-Free Wrappers (All 10 Wave 8 Blockbuster Theorems!) -/

theorem theorem_w8_pair_color_t0_band {n t0 : ℕ} (H : Finset (Finset (Fin n)))
    (ht0 : 3 ≤ t0) (hn_hi : n ≤ 2 * t0 * t0 + 3 * t0)
    (hlo : ∀ A ∈ H, t0 ≤ A.card) (hhi : ∀ A ∈ H, A.card ≤ 2 * t0 - 3)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : H.card ≤ 2 * n) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  theorem_w8_pair_color_t0_band_aux
    (fun _F => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) H ht0 hn_hi hlo hhi hlin hcard

theorem theorem_w8_r4_b5_t1_all_n {n : ℕ} (K M : Finset (Finset (Fin n)))
    (hlo : ∀ A ∈ K, 4 ≤ A.card) (hhi : ∀ A ∈ K, A.card ≤ 5)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMK : M ⊆ K) (hMne : M.Nonempty)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcard : K.card ≤ 2 * (n - 1) + M.card) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  theorem_w8_r4_b5_t1_all_n_aux
    (fun _F => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) K M hlo hhi hlin hMK hMne hMdisj hcard

theorem theorem_w8_r5_b6_t1_all_n {n : ℕ} (K M : Finset (Finset (Fin n)))
    (hlo : ∀ A ∈ K, 5 ≤ A.card) (hhi : ∀ A ∈ K, A.card ≤ 6)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMK : M ⊆ K) (hMne : M.Nonempty)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcard : K.card ≤ 2 * (n - 1) + M.card) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  theorem_w8_r5_b6_t1_all_n_aux
    (fun _F => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) K M hlo hhi hlin hMK hMne hMdisj hcard

theorem theorem_w8_r6_b7_t1_all_n {n : ℕ} (K M : Finset (Finset (Fin n)))
    (hlo : ∀ A ∈ K, 6 ≤ A.card) (hhi : ∀ A ∈ K, A.card ≤ 7)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMK : M ⊆ K) (hMne : M.Nonempty)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcard : K.card ≤ 2 * (n - 1) + M.card) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  theorem_w8_r6_b7_t1_all_n_aux
    (fun _F => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) K M hlo hhi hlin hMK hMne hMdisj hcard

theorem theorem_w8_r7_b9_t1_all_n {n : ℕ} (K M : Finset (Finset (Fin n)))
    (hlo : ∀ A ∈ K, 7 ≤ A.card) (hhi : ∀ A ∈ K, A.card ≤ 9)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMK : M ⊆ K) (hMne : M.Nonempty)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcard : K.card ≤ 2 * (n - 1) + M.card) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  theorem_w8_r7_b9_t1_all_n_aux
    (fun _F => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) K M hlo hhi hlin hMK hMne hMdisj hcard

theorem theorem_w8_r4_n28_t1_any_matching (K M : Finset (Finset (Fin 28)))
    (hlo : ∀ A ∈ K, 4 ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMK : M ⊆ K) (hM3 : 3 ≤ M.card)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcard : K.card ≤ 54 + M.card) :
    ∃ c : K → Fin 28, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  theorem_w8_r4_n28_t1_any_matching_aux
    (fun _F => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) K M hlo hlin hMK hM3 hMdisj hcard

/-- **MISSION 8B COROLLARY**: Every non-uniform linear hypergraph `K` on `Fin 28` with `∀ A ∈ K, 4 ≤ A.card`
(ZERO `b_max` cap!), `K.card ≤ 57`, and a disjoint triple `{A, B, C} ⊆ K` is properly `28`-colorable! -/
theorem theorem_w8_r4_n28_card_le_57 (K : Finset (Finset (Fin 28)))
    (hlo : ∀ A ∈ K, 4 ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : K.card ≤ 57)
    (htri : ∃ A ∈ K, ∃ B ∈ K, ∃ C ∈ K, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) :
    ∃ c : K → Fin 28, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨A, hAK, B, hBK, C, hCK, hAB, hAC, hBC⟩ := htri
  have hAneB : A ≠ B := fun h => by
    subst h
    have hne : A.Nonempty := Finset.card_pos.mp (by have := hlo A hAK; omega)
    obtain ⟨x, hx⟩ := hne
    exact Finset.disjoint_left.mp hAB hx hx
  have hAneC : A ≠ C := fun h => by
    subst h
    have hne : A.Nonempty := Finset.card_pos.mp (by have := hlo A hAK; omega)
    obtain ⟨x, hx⟩ := hne
    exact Finset.disjoint_left.mp hAC hx hx
  have hBneC : B ≠ C := fun h => by
    subst h
    have hne : B.Nonempty := Finset.card_pos.mp (by have := hlo B hBK; omega)
    obtain ⟨x, hx⟩ := hne
    exact Finset.disjoint_left.mp hBC hx hx
  let M : Finset (Finset (Fin 28)) := {A, B, C}
  have hMK : M ⊆ K := Finset.insert_subset hAK (Finset.insert_subset hBK (Finset.singleton_subset_iff.mpr hCK))
  have hMcard : M.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hBneC]
    simp [hAneB, hAneC]
  have hMdisj : ∀ X ∈ M, ∀ Y ∈ M, X ≠ Y → Disjoint X Y := by
    intro X hX Y hY hne
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hAB
    · exact hAC
    · exact hAB.symm
    · exact absurd rfl hne
    · exact hBC
    · exact hAC.symm
    · exact hBC.symm
    · exact absurd rfl hne
  exact theorem_w8_r4_n28_t1_any_matching K M hlo hlin hMK (by omega) hMdisj (by omega)

theorem stopA_bounded_rank {n r b T t : ℕ} (K' : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hrb : r ≤ b) (hb_lt : b + 3 ≤ 2 * r)
    (hlo : ∀ A ∈ K', r ≤ A.card) (hhi : ∀ A ∈ K', A.card ≤ b)
    (hlin : ∀ A ∈ K', ∀ B ∈ K', A ≠ B → (A ∩ B).card ≤ 1)
    (hB1 : max ((n - 1) / (r - 1)) (b * b - b + 1) + T ≤ n)
    (hB2 : 2 * (r - 1) * T + (r - 1) * (2 * b * b - 1) < (r - 2) * n)
    (hA_cond : 2 * b ≤ n ∧ 2 * (r - 1) * T + (r - 2) * (b * b) < (2 * r - 2 - b) * n)
    (htT : t ≤ T) (hK'_le : K'.card ≤ 2 * (n - t)) :
    ∃ c : K' → Fin (n - t), ∀ A B : K', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  stopA_bounded_rank_aux
    (fun _F => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) K' hr hrb hb_lt hlo hhi hlin hB1 hB2 hA_cond htT hK'_le

end E19Wave8

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))),
  let B := K.filter (fun A => r < A.card)
  let S := K.filter (fun A => A.card = r)
  3 ≤ r → 2*r*r-r ≤ n → n ≤ r*((n-r)/(r-1)) → (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
  (∃ A ∈ K, r < A.card) →
  K.card ≤ 2*n → (r - 1)^2*(2*n - K.card)^5 < 6*r^2*n^4 →
  ¬ (r = 3 ∧ (n = 15 ∨ n = 16)) → ¬ (r = 4 ∧ n = 28) → ¬ (r = 5 ∧ n = 45) →
  (∀ b : ℕ, r ≤ b → ((3*r - 2)*b ≤ (5*r - 4)*(r - 1) ∨
    (b + 3 ≤ 2*r ∧ (r - 2)*(b*b) < (2*r - 2 - b)*n) ∨
    (b + 3 ≤ 2*r ∧ (5*r - 4)*(r - 1) ≤ (3*r - 2)*b ∧
      2*((3*r - 2)*b - (5*r - 4)*(r - 1))*((r - 2)*(b*b)) <
        (2*r - 2 - b)*(2*(3*r - 2)*(b*b) - r*(r - 1)))) → ∃ A ∈ K, b < A.card) →
  (∀ b d₀ : ℕ, 1 ≤ d₀ → d₀ ≤ (n - 1)/(r - 1) →
    b*(d₀ - 1) + ((n - 1)/(r - 1) - d₀) + (K.filter fun A => b < A.card).card < n →
    (d₀/b + 2)*(d₀ + 1) ≤ ∑ A ∈ K.filter (fun A => A.card ≤ b), A.card) →
  (∀ T : ℕ, T ≤ n →
    (n - T)*((∑ v : Fin n, (K.filter fun A => v ∈ A).card*((K.filter fun A => v ∈ A).card - 1)) + T*K.card) <
      K.card*(∑ v : Fin n, (K.filter fun A => v ∈ A).card*((K.filter fun A => v ∈ A).card - 1))) →
  (∀ T m_cap D : ℕ, 1 ≤ D → (n - 1)/(r - 1) ≤ D → m_cap*r*r - r + 1 ≤ D →
    2*(r - 1)*(B.card + T) + (r - 1)*(2*r*r - 1) < (r - 2)*n →
    S.card ≤ m_cap*D → 2*(n - B.card - T)*D^T < S.card*(D - 1)^T) →
  (∀ b : ℕ, 3 ≤ b → (K.filter fun A => b < A.card).card ≤ n + 2*(b + 1)*b →
    (b - 2)*n^2 < b*(b - 1)*∑ E ∈ K, E.card) →
  (∀ t₀ : ℕ, 50 ≤ n → 4 ≤ t₀ → 2*t₀*t₀ - t₀ ≤ n →
    n + 2*t₀*(t₀ - 1) < (K.filter fun A => t₀ ≤ A.card).card ∧
    (n ≤ 2*t₀*t₀ + 3*t₀ → ∃ E ∈ K, 2*t₀ - 2 ≤ E.card)) →
  ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H2 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))),
  let B := K.filter (fun A => r < A.card)
  let S := K.filter (fun A => A.card = r)
  3 ≤ r → 2*r*r-r ≤ n → n ≤ r*((n-r)/(r-1)) → (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
  (∃ A ∈ K, r < A.card) → 2*n + 1 ≤ K.card → (∀ A ∈ K, A.card < 2*r) →
  (∀ b d₀ : ℕ, 1 ≤ d₀ → d₀ ≤ (n - 1)/(r - 1) →
    b*(d₀ - 1) + ((n - 1)/(r - 1) - d₀) + (K.filter fun A => b < A.card).card < n →
    (d₀/b + 2)*(d₀ + 1) ≤ ∑ A ∈ K.filter (fun A => A.card ≤ b), A.card) →
  (∀ T : ℕ, T ≤ n →
    (n - T)*((∑ v : Fin n, (K.filter fun A => v ∈ A).card*((K.filter fun A => v ∈ A).card - 1)) + T*K.card) <
      K.card*(∑ v : Fin n, (K.filter fun A => v ∈ A).card*((K.filter fun A => v ∈ A).card - 1))) →
  (∀ T m_cap D : ℕ, 1 ≤ D → (n - 1)/(r - 1) ≤ D → m_cap*r*r - r + 1 ≤ D →
    2*(r - 1)*(B.card + T) + (r - 1)*(2*r*r - 1) < (r - 2)*n →
    S.card ≤ m_cap*D → 2*(n - B.card - T)*D^T < S.card*(D - 1)^T) →
  (∀ b m_cap D T : ℕ, (∀ A ∈ K, A.card ≤ b) → 1 ≤ b → 1 ≤ D → (n - 1)/(r - 1) ≤ D →
    m_cap*b*b - b + 1 ≤ D → T ≤ n → K.card ≤ m_cap*D → (n - T)*D^T < K.card*(D - 1)^T) →
  (∀ T : ℕ, 2*(r - 1)*(B.card + T) + (r - 1)*(2*r*r - 1) < (r - 2)*n →
    2*(n - B.card - T)*((∑ v : Fin n, (S.filter fun A => v ∈ A).card*((S.filter fun A => v ∈ A).card - 1)) + T*S.card) <
      S.card*(∑ v : Fin n, (S.filter fun A => v ∈ A).card*((S.filter fun A => v ∈ A).card - 1))) →
  (∀ b : ℕ, 3 ≤ b → (K.filter fun A => b < A.card).card ≤ n + 2*(b + 1)*b →
    (b - 2)*n^2 < b*(b - 1)*∑ E ∈ K, E.card) →
  (r = 4 ∧ n = 28 → 58 ≤ K.card) →
  (∀ b : ℕ, (∀ A ∈ K, A.card ≤ b) →
    ((r = 4 ∧ b = 5) ∨ (r = 5 ∧ b = 6) ∨ (r = 6 ∧ b = 7) ∨ (r = 7 ∧ b = 9)) → 2*n + 2 ≤ K.card) →
  ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H3 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))),
  let B := K.filter (fun A => r < A.card)
  let S := K.filter (fun A => A.card = r)
  3 ≤ r → 2*r*r-r ≤ n → n ≤ r*((n-r)/(r-1)) → (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
  2*n + 1 ≤ K.card → (∃ A ∈ K, 2*r ≤ A.card) →
  (∀ b d₀ : ℕ, 1 ≤ d₀ → d₀ ≤ (n - 1)/(r - 1) →
    b*(d₀ - 1) + ((n - 1)/(r - 1) - d₀) + (K.filter fun A => b < A.card).card < n →
    (d₀/b + 2)*(d₀ + 1) ≤ ∑ A ∈ K.filter (fun A => A.card ≤ b), A.card) →
  (∀ T : ℕ, T ≤ n →
    (n - T)*((∑ v : Fin n, (K.filter fun A => v ∈ A).card*((K.filter fun A => v ∈ A).card - 1)) + T*K.card) <
      K.card*(∑ v : Fin n, (K.filter fun A => v ∈ A).card*((K.filter fun A => v ∈ A).card - 1))) →
  (∀ T m_cap D : ℕ, 1 ≤ D → (n - 1)/(r - 1) ≤ D → m_cap*r*r - r + 1 ≤ D →
    2*(r - 1)*(B.card + T) + (r - 1)*(2*r*r - 1) < (r - 2)*n →
    S.card ≤ m_cap*D → 2*(n - B.card - T)*D^T < S.card*(D - 1)^T) →
  (∀ s T : ℕ, 3 ≤ s → 2*(r - 1)*(B.card + T) + (r - 1)*(2*r*r - 1) < (r - 2)*n →
    (s - 1)*max ((n - 1)/(r - 1)) ((s - 1)*r*r - r + 1) ≤ 2*(n - B.card - T) →
    2*(n - B.card - T) + s*T < S.card) →
  (∀ T : ℕ, 2*(r - 1)*(B.card + T) + (r - 1)*(2*r*r - 1) < (r - 2)*n →
    2*(n - B.card - T)*((∑ v : Fin n, (S.filter fun A => v ∈ A).card*((S.filter fun A => v ∈ A).card - 1)) + T*S.card) <
      S.card*(∑ v : Fin n, (S.filter fun A => v ∈ A).card*((S.filter fun A => v ∈ A).card - 1))) →
  (∀ b : ℕ, 3 ≤ b → ((K.filter fun A => b < A.card).card ≤ n + 2*(b + 1)*b ∨
    ((K.filter fun A => b < A.card).card ≤ 2*n ∧
      6*(b + 1)^2*n^4 ≤ b^2*(2*n - (K.filter fun A => b < A.card).card)^5)) →
    (b - 2)*n^2 < b*(b - 1)*∑ E ∈ K, E.card) →
  (r = 4 ∧ n = 28 → 58 ≤ K.card) →
  ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

section

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro branch1 branch2 branch3 n r K hr hn_ge pack witness size linear degree three _hK_big _hK_ratio hncs_gt _ht1m_gt hnonunif k L R U _hLK _hRK _hRcard _hLnotR _hdisj_in _hdisj_out _hinjL _hUK _hdisjU _hUmeet _hLmeet hKeq hdef1 _hkge _hnoW _hno5 _hnomerge _hstar
  have hcol : ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
    by_cases h1m : ∃ b : ℕ, 3 ≤ b ∧
        ((K.filter fun A => b < A.card).card ≤ n + 2 * (b + 1) * b ∨
         ((K.filter fun A => b < A.card).card ≤ 2 * n ∧
           6 * (b + 1) ^ 2 * n ^ 4 ≤ b ^ 2 * (2 * n - (K.filter fun A => b < A.card).card) ^ 5)) ∧
        b * (b - 1) * (∑ E ∈ K, E.card) ≤ (b - 2) * n ^ 2
    · obtain ⟨b, hb3, hbig_ok, hsum⟩ := h1m
      exact E19Wave8Sorted.theorem_w8s_1move_hybrid_quad_with_big K hb3
        (fun A hA => by have := size A hA; omega) linear hsum hbig_ok
    have h1m_gt : ∀ b : ℕ, 3 ≤ b →
        ((K.filter fun A => b < A.card).card ≤ n + 2 * (b + 1) * b ∨
         ((K.filter fun A => b < A.card).card ≤ 2 * n ∧
           6 * (b + 1) ^ 2 * n ^ 4 ≤ b ^ 2 * (2 * n - (K.filter fun A => b < A.card).card) ^ 5)) →
        (b - 2) * n ^ 2 < b * (b - 1) * ∑ E ∈ K, E.card := by
      intro b hb3 hbig_ok; by_contra hle; exact h1m ⟨b, hb3, hbig_ok, by omega⟩
    have h1m_quad_gt : ∀ b : ℕ, 3 ≤ b →
        (K.filter fun A => b < A.card).card ≤ n + 2 * (b + 1) * b →
        (b - 2) * n ^ 2 < b * (b - 1) * ∑ E ∈ K, E.card :=
      fun b hb3 hq => h1m_gt b hb3 (Or.inl hq)
    by_cases hquad : ∃ b d₀ : ℕ, 1 ≤ d₀ ∧ d₀ ≤ (n - 1) / (r - 1) ∧
        b * (d₀ - 1) + ((n - 1) / (r - 1) - d₀) + (K.filter fun A => b < A.card).card < n ∧
        ∑ A ∈ K.filter (fun A => A.card ≤ b), A.card < (d₀ / b + 2) * (d₀ + 1)
    · obtain ⟨b, d₀, hd1, hd2, hbud, hsum⟩ := hquad
      exact E19Wave7.theorem_w7_quad_hybrid_big_blocks K (by omega) size linear hd1 hd2 hbud hsum
    have hquad_gt : ∀ b d₀ : ℕ, 1 ≤ d₀ → d₀ ≤ (n - 1) / (r - 1) →
        b * (d₀ - 1) + ((n - 1) / (r - 1) - d₀) + (K.filter fun A => b < A.card).card < n →
        (d₀ / b + 2) * (d₀ + 1) ≤ ∑ A ∈ K.filter (fun A => A.card ≤ b), A.card := by
      intro b d₀ hd1 hd2 hbud; by_contra hlt; exact hquad ⟨b, d₀, hd1, hd2, hbud, by omega⟩
    by_cases hcw : ∃ T : ℕ, T ≤ n ∧
        K.card * (∑ v : Fin n, (K.filter fun A => v ∈ A).card * ((K.filter fun A => v ∈ A).card - 1)) ≤
          (n - T) * ((∑ v : Fin n, (K.filter fun A => v ∈ A).card * ((K.filter fun A => v ∈ A).card - 1)) + T * K.card)
    · obtain ⟨T, hTn, hS2⟩ := hcw
      have h2rr : r + 1 ≤ 2 * r * r := by nlinarith
      have hn1 : 1 ≤ n := by omega
      exact E19Wave7.theorem_w7_caro_wei_S2_trivial K hn1 hTn hS2
    have hcw_gt : ∀ T : ℕ, T ≤ n →
        (n - T) * ((∑ v : Fin n, (K.filter fun A => v ∈ A).card * ((K.filter fun A => v ∈ A).card - 1)) + T * K.card) <
          K.card * (∑ v : Fin n, (K.filter fun A => v ∈ A).card * ((K.filter fun A => v ∈ A).card - 1)) := by
      intro T hTn; by_contra hle; exact hcw ⟨T, hTn, by omega⟩
    by_cases hhm : ∃ T m_cap D : ℕ, 1 ≤ D ∧ (n - 1) / (r - 1) ≤ D ∧ m_cap * r * r - r + 1 ≤ D ∧
        2 * (r - 1) * ((K.filter fun A => r < A.card).card + T) + (r - 1) * (2 * r * r - 1) < (r - 2) * n ∧
        (K.filter fun A => A.card = r).card ≤ m_cap * D ∧
        (K.filter fun A => A.card = r).card * (D - 1) ^ T ≤
          2 * (n - (K.filter fun A => r < A.card).card - T) * D ^ T
    · obtain ⟨T, m_cap, D, hD1, hD2, hD3, hC3, hcap, hexp⟩ := hhm
      exact E19Wave7.theorem_w7_nonunif_hybrid_match_stopA K hr size linear hD1 hD2 hD3 hC3 hcap hexp
    have hhm_gt : ∀ T m_cap D : ℕ, 1 ≤ D → (n - 1) / (r - 1) ≤ D → m_cap * r * r - r + 1 ≤ D →
        2 * (r - 1) * ((K.filter fun A => r < A.card).card + T) + (r - 1) * (2 * r * r - 1) < (r - 2) * n →
        (K.filter fun A => A.card = r).card ≤ m_cap * D →
        2 * (n - (K.filter fun A => r < A.card).card - T) * D ^ T <
          (K.filter fun A => A.card = r).card * (D - 1) ^ T := by
      intro T m_cap D hD1 hD2 hD3 hC3 hcap; by_contra hle
      exact hhm ⟨T, m_cap, D, hD1, hD2, hD3, hC3, hcap, by omega⟩
    by_cases h2n : K.card ≤ 2 * n
    · by_cases hcut : (r = 3 ∧ n = 15) ∨ (r = 3 ∧ n = 16) ∨ (r = 4 ∧ n = 28) ∨ (r = 5 ∧ n = 45)
      · exact E19Wave7Spec.theorem_w7_nonunif_cutoff_2n_sharp K hcut size linear h2n
      have hnot3 : ¬ (r = 3 ∧ (n = 15 ∨ n = 16)) := by
        rintro ⟨hr3, hn15 | hn16⟩
        · exact hcut (Or.inl ⟨hr3, hn15⟩)
        · exact hcut (Or.inr (Or.inl ⟨hr3, hn16⟩))
      have hnot4 : ¬ (r = 4 ∧ n = 28) := fun h => hcut (Or.inr (Or.inr (Or.inl h)))
      have hnot5 : ¬ (r = 5 ∧ n = 45) := fun h => hcut (Or.inr (Or.inr (Or.inr h)))
      by_cases hunon : ∃ b : ℕ, r ≤ b ∧ (∀ A ∈ K, A.card ≤ b) ∧
          ((3 * r - 2) * b ≤ (5 * r - 4) * (r - 1) ∨
           (b + 3 ≤ 2 * r ∧ (r - 2) * (b * b) < (2 * r - 2 - b) * n) ∨
           (b + 3 ≤ 2 * r ∧ (5 * r - 4) * (r - 1) ≤ (3 * r - 2) * b ∧
             2 * ((3 * r - 2) * b - (5 * r - 4) * (r - 1)) * ((r - 2) * (b * b)) <
               (2 * r - 2 - b) * (2 * (3 * r - 2) * (b * b) - r * (r - 1))))
      · obtain ⟨b, hrb, hb, hcond⟩ := hunon
        exact E19Wave7Spec.theorem_u_nonunif_pair_color K hr hrb size hb linear h2n hcond
      have hunon_gt : ∀ b : ℕ, r ≤ b → ((3 * r - 2) * b ≤ (5 * r - 4) * (r - 1) ∨
          (b + 3 ≤ 2 * r ∧ (r - 2) * (b * b) < (2 * r - 2 - b) * n) ∨
          (b + 3 ≤ 2 * r ∧ (5 * r - 4) * (r - 1) ≤ (3 * r - 2) * b ∧
            2 * ((3 * r - 2) * b - (5 * r - 4) * (r - 1)) * ((r - 2) * (b * b)) <
              (2 * r - 2 - b) * (2 * (3 * r - 2) * (b * b) - r * (r - 1)))) →
          ∃ A ∈ K, b < A.card := by
        intro b hrb hcond
        by_contra hno; push Not at hno
        exact hunon ⟨b, hrb, hno, hcond⟩
      by_cases hge50 : ∃ t₀ : ℕ, 50 ≤ n ∧ 4 ≤ t₀ ∧ 2 * t₀ * t₀ - t₀ ≤ n ∧
          ((K.filter fun A => t₀ ≤ A.card).card ≤ n + 2 * t₀ * (t₀ - 1) ∨
           (n ≤ 2 * t₀ * t₀ + 3 * t₀ ∧ ∀ E ∈ K, E.card ≤ 2 * t₀ - 3))
      · obtain ⟨t₀, hn50, ht0, hn_lo, hsmall | ⟨hn_hi, hgiant_free⟩⟩ := hge50
        · exact E19Wave8Sorted.theorem_w8s_2n_small_hi_all_n_ge_50 K hn50 ht0 hn_lo
            (fun A hA => by have := size A hA; omega) linear h2n hsmall
        · refine E19Wave8Sorted.theorem_w8s_1move_below_t0_2n_ge_50 K hn50 ht0 hn_lo
            (fun A hA => by have := size A hA; omega) linear h2n ?_
          let H := K.filter (fun A => t₀ ≤ A.card)
          obtain ⟨c0, hc0⟩ := E19Wave8.theorem_w8_pair_color_t0_band H (by omega) hn_hi
            (fun A hA => (Finset.mem_filter.mp hA).2)
            (fun A hA => hgiant_free A (Finset.mem_filter.mp hA).1)
            (fun A hA B hB hne => linear A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hne)
            ((Finset.card_filter_le _ _).trans h2n)
          exact ⟨fun A => c0 ⟨A.1, Finset.mem_filter.mpr A.2⟩, fun A B hAB hne =>
            hc0 ⟨A.1, Finset.mem_filter.mpr A.2⟩ ⟨B.1, Finset.mem_filter.mpr B.2⟩
              (fun h => hAB (Subtype.ext (congrArg (fun x : {X // X ∈ H} => x.1) h))) hne⟩
      have hge50_gt : ∀ t₀ : ℕ, 50 ≤ n → 4 ≤ t₀ → 2 * t₀ * t₀ - t₀ ≤ n →
          n + 2 * t₀ * (t₀ - 1) < (K.filter fun A => t₀ ≤ A.card).card ∧
          (n ≤ 2 * t₀ * t₀ + 3 * t₀ → ∃ E ∈ K, 2 * t₀ - 2 ≤ E.card) := by
        intro t₀ hn50 ht0 hn_lo
        refine ⟨?_, ?_⟩
        · by_contra hle; exact hge50 ⟨t₀, hn50, ht0, hn_lo, Or.inl (by omega)⟩
        · intro hn_hi; by_contra hno; push Not at hno
          exact hge50 ⟨t₀, hn50, ht0, hn_lo, Or.inr ⟨hn_hi, fun E hE => by have := hno E hE; omega⟩⟩
      exact branch1 n r K hr hn_ge pack witness size linear degree three hnonunif
        h2n (hncs_gt h2n) hnot3 hnot4 hnot5 hunon_gt hquad_gt hcw_gt hhm_gt h1m_quad_gt hge50_gt
    · have h2n_gt : 2 * n + 1 ≤ K.card := by omega
      by_cases hr4n28 : r = 4 ∧ n = 28 ∧ K.card ≤ 57
      · obtain ⟨hr4, hn28, hK57⟩ := hr4n28
        subst hr4; subst hn28
        obtain ⟨M, hMK, hM3, hMdisj⟩ := three
        exact E19Wave8.theorem_w8_r4_n28_t1_any_matching K M size linear hMK (by omega) hMdisj (by omega)
      have hr4n28_gt : r = 4 ∧ n = 28 → 58 ≤ K.card := by
        rintro ⟨hr4, hn28⟩; by_contra hle; exact hr4n28 ⟨hr4, hn28, by omega⟩
      by_cases hhcw : ∃ T : ℕ,
          2 * (r - 1) * ((K.filter fun A => r < A.card).card + T) + (r - 1) * (2 * r * r - 1) < (r - 2) * n ∧
          (K.filter fun A => A.card = r).card *
              (∑ v : Fin n, ((K.filter fun A => A.card = r).filter fun A => v ∈ A).card *
                (((K.filter fun A => A.card = r).filter fun A => v ∈ A).card - 1)) ≤
            2 * (n - (K.filter fun A => r < A.card).card - T) *
              ((∑ v : Fin n, ((K.filter fun A => A.card = r).filter fun A => v ∈ A).card *
                (((K.filter fun A => A.card = r).filter fun A => v ∈ A).card - 1)) +
                T * (K.filter fun A => A.card = r).card)
      · obtain ⟨T, hC3, hS2⟩ := hhcw
        exact E19Wave7.theorem_w7_nonunif_hybrid_caro_wei_stopA K hr size linear hC3 hS2
      have hhcw_gt : ∀ T : ℕ,
          2 * (r - 1) * ((K.filter fun A => r < A.card).card + T) + (r - 1) * (2 * r * r - 1) < (r - 2) * n →
          2 * (n - (K.filter fun A => r < A.card).card - T) *
              ((∑ v : Fin n, ((K.filter fun A => A.card = r).filter fun A => v ∈ A).card *
                (((K.filter fun A => A.card = r).filter fun A => v ∈ A).card - 1)) +
                T * (K.filter fun A => A.card = r).card) <
            (K.filter fun A => A.card = r).card *
              (∑ v : Fin n, ((K.filter fun A => A.card = r).filter fun A => v ∈ A).card *
                (((K.filter fun A => A.card = r).filter fun A => v ∈ A).card - 1)) := by
        intro T hC3; by_contra hle; exact hhcw ⟨T, hC3, by omega⟩
      by_cases hmod : ∀ A ∈ K, A.card < 2 * r
      · by_cases hbt1 : ∃ b : ℕ, (∀ A ∈ K, A.card ≤ b) ∧
            ((r = 4 ∧ b = 5) ∨ (r = 5 ∧ b = 6) ∨ (r = 6 ∧ b = 7) ∨ (r = 7 ∧ b = 9)) ∧
            K.card ≤ 2 * n + 1
        · obtain ⟨b, hhi, hcase, hK2n1⟩ := hbt1
          obtain ⟨M, hMK, hM3, hMdisj⟩ := three
          have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
          have h2rr : r + 15 ≤ 2 * r * r := by nlinarith
          have hcard_t1 : K.card ≤ 2 * (n - 1) + M.card := by omega
          rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact E19Wave8.theorem_w8_r4_b5_t1_all_n K M size hhi linear hMK hMne hMdisj hcard_t1
          · exact E19Wave8.theorem_w8_r5_b6_t1_all_n K M size hhi linear hMK hMne hMdisj hcard_t1
          · exact E19Wave8.theorem_w8_r6_b7_t1_all_n K M size hhi linear hMK hMne hMdisj hcard_t1
          · exact E19Wave8.theorem_w8_r7_b9_t1_all_n K M size hhi linear hMK hMne hMdisj hcard_t1
        have hbt1_gt : ∀ b : ℕ, (∀ A ∈ K, A.card ≤ b) →
            ((r = 4 ∧ b = 5) ∨ (r = 5 ∧ b = 6) ∨ (r = 6 ∧ b = 7) ∨ (r = 7 ∧ b = 9)) →
            2 * n + 2 ≤ K.card := by
          intro b hhi hcase; by_contra hle; exact hbt1 ⟨b, hhi, hcase, by omega⟩
        by_cases hmt : ∃ b m_cap D T : ℕ, (∀ A ∈ K, A.card ≤ b) ∧ 1 ≤ b ∧ 1 ≤ D ∧ (n - 1) / (r - 1) ≤ D ∧
            m_cap * b * b - b + 1 ≤ D ∧ T ≤ n ∧ K.card ≤ m_cap * D ∧ K.card * (D - 1) ^ T ≤ (n - T) * D ^ T
        · obtain ⟨b, m_cap, D, T, hb, hb1, hD1, hD2, hD3, hTn, hcap, hexp⟩ := hmt
          have hΔ : ∀ v : Fin n, (K.filter (fun A => v ∈ A)).card ≤ (n - 1) / (r - 1) := fun v =>
            (Nat.le_div_iff_mul_le (by omega)).mpr (E19Wave7.vertex_deg_le_w7 K size linear v)
          exact E19Wave7.theorem_w7_match_peel_trivial K hb hb1 linear hΔ hD1 hD2 hD3 hTn hcap hexp
        have hmt_gt : ∀ b m_cap D T : ℕ, (∀ A ∈ K, A.card ≤ b) → 1 ≤ b → 1 ≤ D → (n - 1) / (r - 1) ≤ D →
            m_cap * b * b - b + 1 ≤ D → T ≤ n → K.card ≤ m_cap * D → (n - T) * D ^ T < K.card * (D - 1) ^ T := by
          intro b m_cap D T hb hb1 hD1 hD2 hD3 hTn hcap; by_contra hle
          exact hmt ⟨b, m_cap, D, T, hb, hb1, hD1, hD2, hD3, hTn, hcap, by omega⟩
        exact branch2 n r K hr hn_ge pack witness size linear degree three hnonunif h2n_gt hmod
          hquad_gt hcw_gt hhm_gt hmt_gt hhcw_gt h1m_quad_gt hr4n28_gt hbt1_gt
      · have hbigA : ∃ A ∈ K, 2 * r ≤ A.card := by
          push Not at hmod; exact hmod
        by_cases hhs : ∃ s T : ℕ, 3 ≤ s ∧
            2 * (r - 1) * ((K.filter fun A => r < A.card).card + T) + (r - 1) * (2 * r * r - 1) < (r - 2) * n ∧
            (s - 1) * max ((n - 1) / (r - 1)) ((s - 1) * r * r - r + 1) ≤
              2 * (n - (K.filter fun A => r < A.card).card - T) ∧
            (K.filter fun A => A.card = r).card ≤
              2 * (n - (K.filter fun A => r < A.card).card - T) + s * T
        · obtain ⟨s, T, hs3, hC3, hcap, hcard⟩ := hhs
          exact E19Wave7.theorem_w7_nonunif_hybrid_match_stopA_s K hr hs3 size linear hC3 hcap hcard
        have hhs_gt : ∀ s T : ℕ, 3 ≤ s →
            2 * (r - 1) * ((K.filter fun A => r < A.card).card + T) + (r - 1) * (2 * r * r - 1) < (r - 2) * n →
            (s - 1) * max ((n - 1) / (r - 1)) ((s - 1) * r * r - r + 1) ≤
              2 * (n - (K.filter fun A => r < A.card).card - T) →
            2 * (n - (K.filter fun A => r < A.card).card - T) + s * T <
              (K.filter fun A => A.card = r).card := by
          intro s T hs3 hC3 hcap; by_contra hle; exact hhs ⟨s, T, hs3, hC3, hcap, by omega⟩
        exact branch3 n r K hr hn_ge pack witness size linear degree three h2n_gt hbigA
          hquad_gt hcw_gt hhm_gt hhs_gt hhcw_gt h1m_gt hr4n28_gt

  exact E19Wave7.saving_gt_of_n_coloring K U R hKeq (by omega) hcol

end

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
