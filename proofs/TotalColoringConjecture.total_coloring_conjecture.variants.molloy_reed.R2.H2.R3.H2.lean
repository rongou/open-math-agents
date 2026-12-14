import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R3
import Mathlib

-- Step TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R2.H2.R3.H2: hypothesis H2 of reduction TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R2.H2.R3
-- Credit: @pankajarm

namespace MolloyReedClusterLLL

section AbstractLLL

variable {U ι : Type*} [Fintype U] [DecidableEq U] [Fintype ι] [DecidableEq ι]
variable {m : ℕ} (v1 v2 : ι → U) (c1 c2 : ι → Fin m)

private def ev (i : ι) (f : U → Fin m) : Prop :=
  f (v1 i) = c1 i ∧ f (v2 i) = c2 i

private instance (i : ι) (f : U → Fin m) : Decidable (ev v1 v2 c1 c2 i f) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def touches (u : U) (i : ι) : Prop :=
  v1 i = u ∨ v2 i = u

private instance (u : U) (i : ι) : Decidable (touches v1 v2 u i) :=
  inferInstanceAs (Decidable (_ ∨ _))

private def nbhd (u : U) : Finset ι :=
  Finset.univ.filter (touches v1 v2 u)

private def goodSet (S : Finset ι) : Finset (U → Fin m) :=
  Finset.univ.filter fun f => ∀ i ∈ S, ¬ ev v1 v2 c1 c2 i f

private def badAtSet (S : Finset ι) (i : ι) : Finset (U → Fin m) :=
  Finset.univ.filter fun f => ev v1 v2 c1 c2 i f ∧ ∀ j ∈ S, ¬ ev v1 v2 c1 c2 j f

private lemma card_ev_and_good (i : ι) (hne : v1 i ≠ v2 i) (S₀ : Finset ι)
    (hdisj : ∀ j ∈ S₀, ¬ touches v1 v2 (v1 i) j ∧ ¬ touches v1 v2 (v2 i) j) :
    m ^ 2 * (badAtSet v1 v2 c1 c2 S₀ i).card = (goodSet v1 v2 c1 c2 S₀).card := by
  have hcard_prod : (badAtSet v1 v2 c1 c2 S₀ i ×ˢ (Finset.univ : Finset (Fin m × Fin m))).card =
      (goodSet v1 v2 c1 c2 S₀).card := by
    refine Finset.card_bij
      (fun (p : (U → Fin m) × (Fin m × Fin m)) _ =>
        Function.update (Function.update p.1 (v1 i) p.2.1) (v2 i) p.2.2)
      ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, badAtSet, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hp
      simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj
      have hd := hdisj j hj
      simp only [touches, not_or] at hd
      have h1 : Function.update (Function.update p.1 (v1 i) p.2.1) (v2 i) p.2.2 (v1 j) = p.1 (v1 j) := by
        rw [Function.update_of_ne hd.2.1, Function.update_of_ne hd.1.1]
      have h2 : Function.update (Function.update p.1 (v1 i) p.2.1) (v2 i) p.2.2 (v2 j) = p.1 (v2 j) := by
        rw [Function.update_of_ne hd.2.2, Function.update_of_ne hd.1.2]
      rw [ev, h1, h2]
      exact hp.2 j hj
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, badAtSet, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hp₁ hp₂
      have ha : p₁.2.1 = p₂.2.1 := by
        have h := congr_fun heq (v1 i)
        simpa [Function.update_of_ne hne] using h
      have hb : p₁.2.2 = p₂.2.2 := by
        have h := congr_fun heq (v2 i)
        simpa using h
      have hf : p₁.1 = p₂.1 := by
        funext x
        by_cases hx2 : x = v2 i
        · subst hx2; exact hp₁.1.2.trans hp₂.1.2.symm
        · by_cases hx1 : x = v1 i
          · subst hx1; exact hp₁.1.1.trans hp₂.1.1.symm
          · have h := congr_fun heq x
            simpa [Function.update_of_ne hx2, Function.update_of_ne hx1] using h
      exact Prod.ext hf (Prod.ext ha hb)
    · intro g hg
      simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨(Function.update (Function.update g (v1 i) (c1 i)) (v2 i) (c2 i), (g (v1 i), g (v2 i))),
        ?_, ?_⟩
      · simp only [Finset.mem_product, badAtSet, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp [Function.update_of_ne hne]
        · simp
        · intro j hj
          have hd := hdisj j hj
          simp only [touches, not_or] at hd
          have h1 : Function.update (Function.update g (v1 i) (c1 i)) (v2 i) (c2 i) (v1 j) = g (v1 j) := by
            rw [Function.update_of_ne hd.2.1, Function.update_of_ne hd.1.1]
          have h2 : Function.update (Function.update g (v1 i) (c1 i)) (v2 i) (c2 i) (v2 j) = g (v2 j) := by
            rw [Function.update_of_ne hd.2.2, Function.update_of_ne hd.1.2]
          rw [ev, h1, h2]
          exact hg j hj
      · funext x
        by_cases hx2 : x = v2 i
        · subst hx2; simp
        · by_cases hx1 : x = v1 i
          · subst hx1; simp [Function.update_of_ne hne]
          · simp [Function.update_of_ne hx2, Function.update_of_ne hx1]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard_prod
  linarith [show m ^ 2 * (badAtSet v1 v2 c1 c2 S₀ i).card = (badAtSet v1 v2 c1 c2 S₀ i).card * (m * m) by ring]

private lemma goodSet_union_bound (S C : Finset ι) :
    (goodSet v1 v2 c1 c2 S).card ≤
      (goodSet v1 v2 c1 c2 (S ∪ C)).card + ∑ i ∈ C, (badAtSet v1 v2 c1 c2 S i).card := by
  have hsub : goodSet v1 v2 c1 c2 S ⊆
      goodSet v1 v2 c1 c2 (S ∪ C) ∪ C.biUnion (fun i => badAtSet v1 v2 c1 c2 S i) := by
    intro f hf
    simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    by_cases hC : ∀ i ∈ C, ¬ ev v1 v2 c1 c2 i f
    · refine Finset.mem_union_left _ ?_
      simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      intro j hj
      rcases hj with hj | hj
      · exact hf j hj
      · exact hC j hj
    · push_neg at hC
      rcases hC with ⟨i, hi, hev⟩
      refine Finset.mem_union_right _ ?_
      refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
      simp only [badAtSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hev, hf⟩
  calc (goodSet v1 v2 c1 c2 S).card
      ≤ (goodSet v1 v2 c1 c2 (S ∪ C) ∪ C.biUnion (fun i => badAtSet v1 v2 c1 c2 S i)).card :=
        Finset.card_le_card hsub
    _ ≤ (goodSet v1 v2 c1 c2 (S ∪ C)).card +
          (C.biUnion (fun i => badAtSet v1 v2 c1 c2 S i)).card := Finset.card_union_le _ _
    _ ≤ (goodSet v1 v2 c1 c2 (S ∪ C)).card + ∑ i ∈ C, (badAtSet v1 v2 c1 c2 S i).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _

private lemma badAtSet_mono {S₀ S : Finset ι} (hsub : S₀ ⊆ S) (i : ι) :
    (badAtSet v1 v2 c1 c2 S i).card ≤ (badAtSet v1 v2 c1 c2 S₀ i).card := by
  refine Finset.card_le_card fun f hf => ?_
  simp only [badAtSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
  exact ⟨hf.1, fun j hj => hf.2 j (hsub hj)⟩

set_option maxHeartbeats 800000 in
private lemma cluster_lll_step (hm : 0 < m) (hne : ∀ i : ι, v1 i ≠ v2 i)
    (hdeg : ∀ u : U, 4 * (nbhd v1 v2 u).card ≤ m ^ 2) :
    let β : ℝ := 2 / (m : ℝ) ^ 2
    ∀ n : ℕ, ∀ S : Finset ι, S.card = n → ∀ (u : U) (C : Finset ι),
      C ⊆ nbhd v1 v2 u → Disjoint S C →
      (1 - ((S ∩ nbhd v1 v2 u).card : ℝ) * β - (C.card : ℝ) * β) *
        ((goodSet v1 v2 c1 c2 S).card : ℝ) ≤
      (1 - ((S ∩ nbhd v1 v2 u).card : ℝ) * β) *
        ((goodSet v1 v2 c1 c2 (S ∪ C)).card : ℝ) := by
  intro β n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hScard u C hCsub hSdisj
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
    have hβ_pos : 0 < β := by dsimp [β]; positivity
    have hβ_nbhd : ∀ z : U, ((nbhd v1 v2 z).card : ℝ) * β ≤ 1 / 2 := by
      intro z
      have hz : (4 : ℝ) * ((nbhd v1 v2 z).card : ℝ) ≤ (m : ℝ) ^ 2 := by
        exact_mod_cast hdeg z
      dsimp [β]
      rw [mul_div_assoc', div_le_div_iff₀ hm2_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    set x : ℝ := ((S ∩ nbhd v1 v2 u).card : ℝ) * β
    set y : ℝ := (C.card : ℝ) * β
    have hx_le : x ≤ 1 / 2 := by
      have h1 : (S ∩ nbhd v1 v2 u).card ≤ (nbhd v1 v2 u).card :=
        Finset.card_le_card Finset.inter_subset_right
      calc x = ((S ∩ nbhd v1 v2 u).card : ℝ) * β := rfl
        _ ≤ ((nbhd v1 v2 u).card : ℝ) * β := by
            gcongr
        _ ≤ 1 / 2 := hβ_nbhd u
    have h1x_pos : 0 < 1 - x := by linarith
    have hub_nat := goodSet_union_bound v1 v2 c1 c2 S C
    have hub : ((goodSet v1 v2 c1 c2 S).card : ℝ) -
        ((goodSet v1 v2 c1 c2 (S ∪ C)).card : ℝ) ≤
        ∑ i ∈ C, ((badAtSet v1 v2 c1 c2 S i).card : ℝ) := by
      have hcast : ((goodSet v1 v2 c1 c2 S).card : ℝ) ≤
          ((goodSet v1 v2 c1 c2 (S ∪ C)).card : ℝ) +
          ∑ i ∈ C, ((badAtSet v1 v2 c1 c2 S i).card : ℝ) := by
        exact_mod_cast hub_nat
      linarith
    have hterm : ∀ i ∈ C,
        (1 - x) * ((badAtSet v1 v2 c1 c2 S i).card : ℝ) ≤
          β * ((goodSet v1 v2 c1 c2 S).card : ℝ) := by
      intro i hi
      have hiu : touches v1 v2 u i := (Finset.mem_filter.mp (hCsub hi)).2
      let w : U := if v1 i = u then v2 i else v1 i
      have htouch_eq : ∀ j : ι,
          (touches v1 v2 (v1 i) j ∨ touches v1 v2 (v2 i) j) ↔
          (touches v1 v2 u j ∨ touches v1 v2 w j) := by
        intro j
        dsimp [w]
        split_ifs with hv1
        · rw [hv1]
        · have hv2 : v2 i = u := hiu.resolve_left hv1
          rw [hv2, or_comm]
      let S₁ : Finset ι := S ∩ nbhd v1 v2 u
      let S₂ : Finset ι := (S ∩ nbhd v1 v2 w) \ S₁
      let S₀ : Finset ι := S \ (nbhd v1 v2 u ∪ nbhd v1 v2 w)
      have hS₀_sub : S₀ ⊆ S := Finset.sdiff_subset
      have hS₀_disj_i : ∀ j ∈ S₀, ¬ touches v1 v2 (v1 i) j ∧ ¬ touches v1 v2 (v2 i) j := by
        intro j hj
        have hj' := Finset.mem_sdiff.mp hj
        have hnot : ¬ (touches v1 v2 u j ∨ touches v1 v2 w j) := by
          intro h
          apply hj'.2
          simp only [nbhd, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact h
        have hnot' : ¬ (touches v1 v2 (v1 i) j ∨ touches v1 v2 (v2 i) j) :=
          fun h => hnot ((htouch_eq j).mp h)
        exact not_or.mp hnot'
      have hbad_le : (m : ℝ) ^ 2 * ((badAtSet v1 v2 c1 c2 S i).card : ℝ) ≤
          ((goodSet v1 v2 c1 c2 S₀).card : ℝ) := by
        have h1 := badAtSet_mono v1 v2 c1 c2 hS₀_sub i
        have h2 := card_ev_and_good v1 v2 c1 c2 i (hne i) S₀ hS₀_disj_i
        have h3 : m ^ 2 * (badAtSet v1 v2 c1 c2 S i).card ≤ (goodSet v1 v2 c1 c2 S₀).card := by
          rw [← h2]
          exact Nat.mul_le_mul_left _ h1
        exact_mod_cast h3
      have hstep1 : (1 - x) * ((goodSet v1 v2 c1 c2 S₀).card : ℝ) ≤
          ((goodSet v1 v2 c1 c2 (S₀ ∪ S₁)).card : ℝ) := by
        by_cases hS₁ : S₁ = ∅
        · have hx0 : x = 0 := by
            change ((S₁.card : ℝ) * β) = 0
            simp [hS₁]
          rw [hS₁, Finset.union_empty, hx0]
          linarith
        · have hS₁_ne : S₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS₁
          have hdisj01 : Disjoint S₀ S₁ := by
            rw [Finset.disjoint_left]
            intro j hj0 hj1
            exact (Finset.mem_sdiff.mp hj0).2 (Finset.mem_union_left _ (Finset.mem_inter.mp hj1).2)
          have hS₀_lt : S₀.card < n := by
            rw [← hScard]
            have hsub01 : S₀ ∪ S₁ ⊆ S := Finset.union_subset hS₀_sub Finset.inter_subset_left
            have hcard01 : S₀.card + S₁.card ≤ S.card := by
              rw [← Finset.card_union_of_disjoint hdisj01]
              exact Finset.card_le_card hsub01
            have hpos : 0 < S₁.card := Finset.card_pos.mpr hS₁_ne
            omega
          have h0inter : S₀ ∩ nbhd v1 v2 u = ∅ := by
            ext j
            simp only [S₀, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union,
              Finset.notMem_empty, iff_false, not_and, not_or]
            intro hj hnu
            exact hj.2.1 hnu
          have hih := ih S₀.card hS₀_lt S₀ rfl u S₁ Finset.inter_subset_right hdisj01
          rw [h0inter, Finset.card_empty, Nat.cast_zero, zero_mul] at hih
          simpa [x, S₁] using hih
      have hS012_eq : (S₀ ∪ S₁) ∪ S₂ = S := by
        ext j
        simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hstep2 : ((goodSet v1 v2 c1 c2 (S₀ ∪ S₁)).card : ℝ) ≤
          2 * ((goodSet v1 v2 c1 c2 S).card : ℝ) := by
        by_cases hS₂ : S₂ = ∅
        · rw [hS₂, Finset.union_empty] at hS012_eq
          rw [hS012_eq]
          have hnn : (0 : ℝ) ≤ ((goodSet v1 v2 c1 c2 S).card : ℝ) := Nat.cast_nonneg _
          linarith
        · have hS₂_ne : S₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS₂
          have hdisj012 : Disjoint (S₀ ∪ S₁) S₂ := by
            rw [Finset.disjoint_left]
            intro j hj01 hj2
            have hj2' := Finset.mem_sdiff.mp hj2
            rcases Finset.mem_union.mp hj01 with hj0 | hj1
            · exact (Finset.mem_sdiff.mp hj0).2 (Finset.mem_union_right _ (Finset.mem_inter.mp hj2'.1).2)
            · exact hj2'.2 hj1
          have hS01_lt : (S₀ ∪ S₁).card < n := by
            rw [← hScard, ← hS012_eq, Finset.card_union_of_disjoint hdisj012]
            have hpos : 0 < S₂.card := Finset.card_pos.mpr hS₂_ne
            omega
          have hS₂_sub : S₂ ⊆ nbhd v1 v2 w :=
            Finset.sdiff_subset.trans Finset.inter_subset_right
          have hih := ih (S₀ ∪ S₁).card hS01_lt (S₀ ∪ S₁) rfl w S₂ hS₂_sub hdisj012
          rw [hS012_eq] at hih
          set x' : ℝ := (((S₀ ∪ S₁) ∩ nbhd v1 v2 w).card : ℝ) * β
          set y' : ℝ := (S₂.card : ℝ) * β
          have hxy_le : x' + y' ≤ 1 / 2 := by
            have hdj : Disjoint ((S₀ ∪ S₁) ∩ nbhd v1 v2 w) S₂ :=
              hdisj012.mono_left Finset.inter_subset_left
            have hsubw : ((S₀ ∪ S₁) ∩ nbhd v1 v2 w) ∪ S₂ ⊆ nbhd v1 v2 w :=
              Finset.union_subset Finset.inter_subset_right hS₂_sub
            have hcardw : ((S₀ ∪ S₁) ∩ nbhd v1 v2 w).card + S₂.card ≤ (nbhd v1 v2 w).card := by
              rw [← Finset.card_union_of_disjoint hdj]
              exact Finset.card_le_card hsubw
            have hcastw : (((S₀ ∪ S₁) ∩ nbhd v1 v2 w).card : ℝ) + (S₂.card : ℝ) ≤
                ((nbhd v1 v2 w).card : ℝ) := by exact_mod_cast hcardw
            calc x' + y' = ((((S₀ ∪ S₁) ∩ nbhd v1 v2 w).card : ℝ) + (S₂.card : ℝ)) * β := by
                  dsimp [x', y']; ring
              _ ≤ ((nbhd v1 v2 w).card : ℝ) * β := mul_le_mul_of_nonneg_right hcastw hβ_pos.le
              _ ≤ 1 / 2 := hβ_nbhd w
          have hx'_nn : 0 ≤ x' := mul_nonneg (Nat.cast_nonneg _) hβ_pos.le
          set Q01 : ℝ := ((goodSet v1 v2 c1 c2 (S₀ ∪ S₁)).card : ℝ)
          set QS : ℝ := ((goodSet v1 v2 c1 c2 S).card : ℝ)
          have hQ01_nn : 0 ≤ Q01 := Nat.cast_nonneg _
          have hQS_nn : 0 ≤ QS := Nat.cast_nonneg _
          have h1 : (1 / 2 : ℝ) * Q01 ≤ (1 - x' - y') * Q01 :=
            mul_le_mul_of_nonneg_right (by linarith) hQ01_nn
          have h2 : (1 - x') * QS ≤ 1 * QS :=
            mul_le_mul_of_nonneg_right (by linarith) hQS_nn
          have h3 : (1 / 2 : ℝ) * Q01 ≤ 1 * QS := h1.trans (hih.trans h2)
          linarith
      have hcomb : (1 - x) * ((goodSet v1 v2 c1 c2 S₀).card : ℝ) ≤
          2 * ((goodSet v1 v2 c1 c2 S).card : ℝ) := hstep1.trans hstep2
      have hmul : (1 - x) * ((m : ℝ) ^ 2 * ((badAtSet v1 v2 c1 c2 S i).card : ℝ)) ≤
          2 * ((goodSet v1 v2 c1 c2 S).card : ℝ) := by
        calc (1 - x) * ((m : ℝ) ^ 2 * ((badAtSet v1 v2 c1 c2 S i).card : ℝ))
            ≤ (1 - x) * ((goodSet v1 v2 c1 c2 S₀).card : ℝ) :=
              mul_le_mul_of_nonneg_left hbad_le h1x_pos.le
          _ ≤ 2 * ((goodSet v1 v2 c1 c2 S).card : ℝ) := hcomb
      have hdiv : (1 - x) * ((badAtSet v1 v2 c1 c2 S i).card : ℝ) ≤
          (2 / (m : ℝ) ^ 2) * ((goodSet v1 v2 c1 c2 S).card : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm2_pos]
        have hmul' : (1 - x) * ((badAtSet v1 v2 c1 c2 S i).card : ℝ) * (m : ℝ) ^ 2 =
            (1 - x) * ((m : ℝ) ^ 2 * ((badAtSet v1 v2 c1 c2 S i).card : ℝ)) := by ring
        rw [hmul']
        exact hmul
      exact hdiv
    have hsum : (1 - x) * (∑ i ∈ C, ((badAtSet v1 v2 c1 c2 S i).card : ℝ)) ≤
        y * ((goodSet v1 v2 c1 c2 S).card : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ C, (1 - x) * ((badAtSet v1 v2 c1 c2 S i).card : ℝ)
          ≤ ∑ _i ∈ C, β * ((goodSet v1 v2 c1 c2 S).card : ℝ) := Finset.sum_le_sum hterm
        _ = (C.card : ℝ) * (β * ((goodSet v1 v2 c1 c2 S).card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = y * ((goodSet v1 v2 c1 c2 S).card : ℝ) := by dsimp [y]; ring
    have hdiff : (1 - x) * (((goodSet v1 v2 c1 c2 S).card : ℝ) -
        ((goodSet v1 v2 c1 c2 (S ∪ C)).card : ℝ)) ≤
        y * ((goodSet v1 v2 c1 c2 S).card : ℝ) :=
      (mul_le_mul_of_nonneg_left hub h1x_pos.le).trans hsum
    linarith

private lemma exists_good_of_deg (hm : 0 < m) (hne : ∀ i : ι, v1 i ≠ v2 i)
    (hdeg : ∀ u : U, 4 * (nbhd v1 v2 u).card ≤ m ^ 2) :
    ∃ f : U → Fin m, ∀ i : ι, ¬ (f (v1 i) = c1 i ∧ f (v2 i) = c2 i) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
  have hpos : ∀ S : Finset ι, 0 < (goodSet v1 v2 c1 c2 S).card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have hEq : goodSet v1 v2 c1 c2 ∅ = Finset.univ := by
        ext f; simp [goodSet]
      rw [hEq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      exact pow_pos hm _
    | @insert a S ha ih =>
      have hdisj : Disjoint S {a} := Finset.disjoint_singleton_right.mpr ha
      have hsub : ({a} : Finset ι) ⊆ nbhd v1 v2 (v1 a) := by
        intro j hj
        rw [Finset.mem_singleton.mp hj]
        simp [nbhd, touches]
      have hstep := cluster_lll_step v1 v2 c1 c2 hm hne hdeg S.card S rfl (v1 a) {a} hsub hdisj
      have hcard_le : (S ∩ nbhd v1 v2 (v1 a)).card + ({a} : Finset ι).card ≤
          (nbhd v1 v2 (v1 a)).card := by
        have hdj : Disjoint (S ∩ nbhd v1 v2 (v1 a)) {a} :=
          hdisj.mono_left Finset.inter_subset_left
        rw [← Finset.card_union_of_disjoint hdj]
        exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right hsub)
      have hdeg_real : (4 : ℝ) * ((nbhd v1 v2 (v1 a)).card : ℝ) ≤ (m : ℝ) ^ 2 := by
        exact_mod_cast hdeg (v1 a)
      have hsum_le : ((S ∩ nbhd v1 v2 (v1 a)).card : ℝ) * (2 / (m : ℝ) ^ 2) +
          (({a} : Finset ι).card : ℝ) * (2 / (m : ℝ) ^ 2) ≤ 1 / 2 := by
        have hc : ((S ∩ nbhd v1 v2 (v1 a)).card : ℝ) + (({a} : Finset ι).card : ℝ) ≤
            ((nbhd v1 v2 (v1 a)).card : ℝ) := by exact_mod_cast hcard_le
        have hβ_nn : 0 ≤ (2 : ℝ) / (m : ℝ) ^ 2 := by positivity
        calc ((S ∩ nbhd v1 v2 (v1 a)).card : ℝ) * (2 / (m : ℝ) ^ 2) +
              (({a} : Finset ι).card : ℝ) * (2 / (m : ℝ) ^ 2)
            = (((S ∩ nbhd v1 v2 (v1 a)).card : ℝ) + (({a} : Finset ι).card : ℝ)) *
                (2 / (m : ℝ) ^ 2) := by ring
          _ ≤ ((nbhd v1 v2 (v1 a)).card : ℝ) * (2 / (m : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hc hβ_nn
          _ ≤ 1 / 2 := by
              rw [mul_div_assoc', div_le_div_iff₀ hm2_pos (by norm_num : (0 : ℝ) < 2)]
              linarith
      have hQS_pos : (0 : ℝ) < ((goodSet v1 v2 c1 c2 S).card : ℝ) := by exact_mod_cast ih
      have hcoeff_pos : 0 < 1 - ((S ∩ nbhd v1 v2 (v1 a)).card : ℝ) * (2 / (m : ℝ) ^ 2) -
          (({a} : Finset ι).card : ℝ) * (2 / (m : ℝ) ^ 2) := by linarith
      have hlhs_pos : 0 < (1 - ((S ∩ nbhd v1 v2 (v1 a)).card : ℝ) * (2 / (m : ℝ) ^ 2) -
          (({a} : Finset ι).card : ℝ) * (2 / (m : ℝ) ^ 2)) *
          ((goodSet v1 v2 c1 c2 S).card : ℝ) := mul_pos hcoeff_pos hQS_pos
      have hrhs_pos : 0 < (1 - ((S ∩ nbhd v1 v2 (v1 a)).card : ℝ) * (2 / (m : ℝ) ^ 2)) *
          ((goodSet v1 v2 c1 c2 (S ∪ {a})).card : ℝ) := lt_of_lt_of_le hlhs_pos hstep
      have h1x_pos : 0 < 1 - ((S ∩ nbhd v1 v2 (v1 a)).card : ℝ) * (2 / (m : ℝ) ^ 2) := by
        have hnn : 0 ≤ (({a} : Finset ι).card : ℝ) * (2 / (m : ℝ) ^ 2) := by positivity
        linarith
      have hQins_pos : (0 : ℝ) < ((goodSet v1 v2 c1 c2 (S ∪ {a})).card : ℝ) :=
        pos_of_mul_pos_right hrhs_pos h1x_pos.le
      rw [Finset.union_singleton] at hQins_pos
      exact_mod_cast hQins_pos
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (hpos Finset.univ)
  simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  exact ⟨f, fun i => hf i trivial⟩

end AbstractLLL

private lemma label_inj_of_proper {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (e : G.edgeSet → Fin (d + 1))
    (hproper : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b)
    (z w₁ w₂ : V) (hw₁ : G.Adj z w₁) (hw₂ : G.Adj z w₂)
    (heq : e ⟨s(z, w₁), G.mem_edgeSet.mpr hw₁⟩ = e ⟨s(z, w₂), G.mem_edgeSet.mpr hw₂⟩) :
    w₁ = w₂ := by
  have hsym : (⟨s(z, w₁), G.mem_edgeSet.mpr hw₁⟩ : G.edgeSet) =
      ⟨s(z, w₂), G.mem_edgeSet.mpr hw₂⟩ := by
    by_contra hne
    exact hproper _ _ hne ⟨z, Sym2.mem_mk_left z w₁, Sym2.mem_mk_left z w₂⟩ heq
  have hs : s(z, w₁) = s(z, w₂) := congrArg Subtype.val hsym
  rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨_, h2⟩
  · exact h
  · exact absurd h2 (G.ne_of_adj hw₁).symm

end MolloyReedClusterLLL

theorem OMA.solution :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R3.H2 := by
  classical
  intro V _ _ G _ d e hproper label old r B lists hr hpainted hbounded hfresh hsparse
  let U := {v : V // old v = none}
  let eU : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let EvA := { p : (U × U) × (Fin (8 * r) × Fin (8 * r)) //
    (eU p.1.1).val < (eU p.1.2).val ∧ G.Adj p.1.1.1 p.1.2.1 ∧
    lists p.1.1 p.2.1 = lists p.1.2 p.2.2 }
  let EvB := { q : (V × (U × U)) × (Fin (8 * r) × Fin (8 * r)) //
    (eU q.1.2.1).val < (eU q.1.2.2).val ∧ G.Adj q.1.1 q.1.2.1.1 ∧ G.Adj q.1.1 q.1.2.2.1 ∧
    lists q.1.2.1 q.2.1 = label q.1.1 q.1.2.1.1 ∧
    lists q.1.2.2 q.2.2 = label q.1.1 q.1.2.2.1 }
  let v1 : EvA ⊕ EvB → U := fun s =>
    match s with
    | Sum.inl p => p.1.1.1
    | Sum.inr q => q.1.1.2.1
  let v2 : EvA ⊕ EvB → U := fun s =>
    match s with
    | Sum.inl p => p.1.1.2
    | Sum.inr q => q.1.1.2.2
  let c1 : EvA ⊕ EvB → Fin (8 * r) := fun s =>
    match s with
    | Sum.inl p => p.1.2.1
    | Sum.inr q => q.1.2.1
  let c2 : EvA ⊕ EvB → Fin (8 * r) := fun s =>
    match s with
    | Sum.inl p => p.1.2.2
    | Sum.inr q => q.1.2.2
  have hne : ∀ i : EvA ⊕ EvB, v1 i ≠ v2 i := by
    intro i heq
    cases i with
    | inl p =>
      have hlt := p.2.1
      dsimp [v1, v2] at heq
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt
    | inr q =>
      have hlt := q.2.1
      dsimp [v1, v2] at heq
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt
  have hdeg : ∀ u : U, 4 * (MolloyReedClusterLLL.nbhd v1 v2 u).card ≤ (8 * r) ^ 2 := by
    intro u
    let NA : Finset EvA := Finset.univ.filter fun p => p.1.1.1 = u ∨ p.1.1.2 = u
    let NB : Finset EvB := Finset.univ.filter fun q => q.1.1.2.1 = u ∨ q.1.1.2.2 = u
    have hsplit : (MolloyReedClusterLLL.nbhd v1 v2 u).card ≤ NA.card + NB.card := by
      have hsub : MolloyReedClusterLLL.nbhd v1 v2 u ⊆
          NA.image Sum.inl ∪ NB.image Sum.inr := by
        intro s hs
        simp only [MolloyReedClusterLLL.nbhd, MolloyReedClusterLLL.touches, Finset.mem_filter,
          Finset.mem_univ, true_and] at hs
        cases s with
        | inl p =>
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, ?_, rfl⟩)
          simpa [NA, v1, v2] using hs
        | inr q =>
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, ?_, rfl⟩)
          simpa [NB, v1, v2] using hs
      calc (MolloyReedClusterLLL.nbhd v1 v2 u).card
          ≤ (NA.image Sum.inl ∪ NB.image Sum.inr).card := Finset.card_le_card hsub
        _ ≤ (NA.image Sum.inl).card + (NB.image Sum.inr).card := Finset.card_union_le _ _
        _ ≤ NA.card + NB.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    have hNA : NA.card ≤ 8 * r ^ 2 := by
      let T : Finset (U × Fin (8 * r)) :=
        (Finset.univ.filter fun w : U => G.Adj u.1 w.1) ×ˢ (Finset.univ : Finset (Fin (8 * r)))
      let φ : EvA → U × Fin (8 * r) := fun p =>
        if p.1.1.1 = u then (p.1.1.2, p.1.2.1) else (p.1.1.1, p.1.2.2)
      have hcard_le : NA.card ≤ T.card := by
        refine Finset.card_le_card_of_injOn φ ?_ ?_
        · intro p hp
          simp only [Finset.mem_coe, NA, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_coe, T, φ, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            true_and, and_true]
          split_ifs with h1
          · rw [← h1]; exact p.2.2.1
          · have h2 : p.1.1.2 = u := hp.resolve_left h1
            rw [← h2]; exact p.2.2.1.symm
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_coe, NA, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          have hpair : ∀ p : EvA, p.1.1.1 = u ∨ p.1.1.2 = u →
              (φ p).1 ≠ u ∧
              (if (eU u).val < (eU (φ p).1).val then p.1.1.1 = u ∧ p.1.1.2 = (φ p).1 ∧ p.1.2.1 = (φ p).2
               else p.1.1.1 = (φ p).1 ∧ p.1.1.2 = u ∧ p.1.2.2 = (φ p).2) := by
            intro p hp
            by_cases h1 : p.1.1.1 = u
            · have hφ : φ p = (p.1.1.2, p.1.2.1) := by dsimp [φ]; rw [if_pos h1]
              rw [hφ]
              have hlt : (eU u).val < (eU p.1.1.2).val := h1 ▸ p.2.1
              rw [if_pos hlt]
              exact ⟨fun h => Nat.lt_irrefl _ (h ▸ hlt), h1, rfl, rfl⟩
            · have h2 : p.1.1.2 = u := hp.resolve_left h1
              have hφ : φ p = (p.1.1.1, p.1.2.2) := by dsimp [φ]; rw [if_neg h1]
              rw [hφ]
              have hgt : (eU p.1.1.1).val < (eU u).val := h2 ▸ p.2.1
              have hnlt : ¬ (eU u).val < (eU p.1.1.1).val := by omega
              rw [if_neg hnlt]
              exact ⟨fun h => Nat.lt_irrefl _ (h ▸ hgt), rfl, h2, rfl⟩
          have h1 := hpair p₁ hp₁
          have h2 := hpair p₂ hp₂
          rw [heq] at h1
          apply Subtype.ext
          by_cases hlt : (eU u).val < (eU (φ p₂).1).val
          · rw [if_pos hlt] at h1 h2
            have hu1 : p₁.1.1.1 = p₂.1.1.1 := h1.2.1.trans h2.2.1.symm
            have hu2 : p₁.1.1.2 = p₂.1.1.2 := h1.2.2.1.trans h2.2.2.1.symm
            have hc1 : p₁.1.2.1 = p₂.1.2.1 := h1.2.2.2.trans h2.2.2.2.symm
            have hc2 : p₁.1.2.2 = p₂.1.2.2 := by
              have hL1 := p₁.2.2.2
              have hL2 := p₂.2.2.2
              rw [hu1, hu2, hc1] at hL1
              exact (lists p₂.1.1.2).injective (hL1.symm.trans hL2)
            exact Prod.ext (Prod.ext hu1 hu2) (Prod.ext hc1 hc2)
          · rw [if_neg hlt] at h1 h2
            have hu1 : p₁.1.1.1 = p₂.1.1.1 := h1.2.1.trans h2.2.1.symm
            have hu2 : p₁.1.1.2 = p₂.1.1.2 := h1.2.2.1.trans h2.2.2.1.symm
            have hc2 : p₁.1.2.2 = p₂.1.2.2 := h1.2.2.2.trans h2.2.2.2.symm
            have hc1 : p₁.1.2.1 = p₂.1.2.1 := by
              have hL1 := p₁.2.2.2
              have hL2 := p₂.2.2.2
              rw [hu1, hu2, hc2] at hL1
              exact (lists p₂.1.1.1).injective (hL1.trans hL2.symm)
            exact Prod.ext (Prod.ext hu1 hu2) (Prod.ext hc1 hc2)
      have hT : T.card ≤ 8 * r ^ 2 := by
        dsimp [T]
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        have hs := hsparse u.1
        nlinarith
      exact hcard_le.trans hT
    have hNB : NB.card ≤ 8 * r ^ 2 := by
      let ψ : EvB → Fin (8 * r) := fun q => if q.1.1.2.1 = u then q.1.2.1 else q.1.2.2
      have hcard_sum : NB.card = ∑ i : Fin (8 * r), (NB.filter fun q => ψ q = i).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext q
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          exact ⟨fun hq => ⟨ψ q, hq, rfl⟩, fun ⟨_, hq, _⟩ => hq⟩
        · intro i _ j _ hij
          change Disjoint (NB.filter fun q => ψ q = i) (NB.filter fun q => ψ q = j)
          rw [Finset.disjoint_left]
          intro q hqi hqj
          exact hij ((Finset.mem_filter.mp hqi).2.symm.trans (Finset.mem_filter.mp hqj).2)
      rw [hcard_sum]
      have hfiber : ∀ i : Fin (8 * r), (NB.filter fun q => ψ q = i).card ≤ r := by
        intro i
        by_cases hex : ∃ q ∈ NB, ψ q = i
        · rcases hex with ⟨q₀, hq₀NB, hq₀i⟩
          let z₀ : V := q₀.1.1.1
          have hq₀u : q₀.1.1.2.1 = u ∨ q₀.1.1.2.2 = u := (Finset.mem_filter.mp hq₀NB).2
          have hz₀_adj : G.Adj z₀ u.1 := by
            rcases hq₀u with h1 | h2
            · rw [← h1]; exact q₀.2.2.1
            · rw [← h2]; exact q₀.2.2.2.1
          have hz₀_lbl : label z₀ u.1 = lists u i := by
            dsimp [ψ] at hq₀i
            split_ifs at hq₀i with h1
            · rw [← hq₀i, ← h1]; exact q₀.2.2.2.2.1.symm
            · have h2 : q₀.1.1.2.2 = u := hq₀u.resolve_left h1
              rw [← hq₀i, ← h2]; exact q₀.2.2.2.2.2.symm
          have hz_eq : ∀ q ∈ NB.filter (fun q => ψ q = i), q.1.1.1 = z₀ := by
            intro q hq
            have hqNB := (Finset.mem_filter.mp hq).1
            have hqi := (Finset.mem_filter.mp hq).2
            have hqu : q.1.1.2.1 = u ∨ q.1.1.2.2 = u := (Finset.mem_filter.mp hqNB).2
            have hq_adj : G.Adj q.1.1.1 u.1 := by
              rcases hqu with h1 | h2
              · rw [← h1]; exact q.2.2.1
              · rw [← h2]; exact q.2.2.2.1
            have hq_lbl : label q.1.1.1 u.1 = lists u i := by
              dsimp [ψ] at hqi
              split_ifs at hqi with h1
              · rw [← hqi, ← h1]; exact q.2.2.2.2.1.symm
              · have h2 : q.1.1.2.2 = u := hqu.resolve_left h1
                rw [← hqi, ← h2]; exact q.2.2.2.2.2.symm
            have hlbleq : label q.1.1.1 u.1 = label z₀ u.1 := hq_lbl.trans hz₀_lbl.symm
            dsimp [label] at hlbleq
            rw [dif_pos hq_adj, dif_pos hz₀_adj] at hlbleq
            have hq_adj' : G.Adj u.1 q.1.1.1 := hq_adj.symm
            have hz₀_adj' : G.Adj u.1 z₀ := hz₀_adj.symm
            have heeq : e ⟨s(u.1, q.1.1.1), G.mem_edgeSet.mpr hq_adj'⟩ =
                e ⟨s(u.1, z₀), G.mem_edgeSet.mpr hz₀_adj'⟩ := by
              have h1 : (⟨s(u.1, q.1.1.1), G.mem_edgeSet.mpr hq_adj'⟩ : G.edgeSet) =
                  ⟨s(q.1.1.1, u.1), G.mem_edgeSet.mpr hq_adj⟩ := Subtype.ext (Sym2.eq_swap)
              have h2 : (⟨s(u.1, z₀), G.mem_edgeSet.mpr hz₀_adj'⟩ : G.edgeSet) =
                  ⟨s(z₀, u.1), G.mem_edgeSet.mpr hz₀_adj⟩ := Subtype.ext (Sym2.eq_swap)
              rw [h1, h2]
              exact hlbleq
            exact MolloyReedClusterLLL.label_inj_of_proper G d e hproper u.1 q.1.1.1 z₀ hq_adj' hz₀_adj' heeq
          let other : EvB → U := fun q => if q.1.1.2.1 = u then q.1.1.2.2 else q.1.1.2.1
          have hcard_le : (NB.filter fun q => ψ q = i).card ≤
              (Finset.univ.filter fun w : U => G.Adj z₀ w.1).card := by
            refine Finset.card_le_card_of_injOn other ?_ ?_
            · intro q hq
              have hq' : q ∈ NB.filter fun q => ψ q = i := Finset.mem_coe.mp hq
              have hqz := hz_eq q hq'
              simp only [Finset.mem_coe, other, Finset.mem_filter, Finset.mem_univ, true_and]
              split_ifs with h1
              · rw [← hqz]; exact q.2.2.2.1
              · rw [← hqz]; exact q.2.2.1
            · intro q₁ hq₁ q₂ hq₂ heq
              have hq₁' : q₁ ∈ NB.filter fun q => ψ q = i := Finset.mem_coe.mp hq₁
              have hq₂' : q₂ ∈ NB.filter fun q => ψ q = i := Finset.mem_coe.mp hq₂
              have hqz1 := hz_eq q₁ hq₁'
              have hqz2 := hz_eq q₂ hq₂'
              have hqu1 : q₁.1.1.2.1 = u ∨ q₁.1.1.2.2 = u :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁').1).2
              have hqu2 : q₂.1.1.2.1 = u ∨ q₂.1.1.2.2 = u :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂').1).2
              have hord : ∀ q : EvB, q.1.1.2.1 = u ∨ q.1.1.2.2 = u →
                  if (eU u).val < (eU (other q)).val then q.1.1.2.1 = u ∧ q.1.1.2.2 = other q
                  else q.1.1.2.1 = other q ∧ q.1.1.2.2 = u := by
                intro q hqu
                by_cases h1 : q.1.1.2.1 = u
                · have ho : other q = q.1.1.2.2 := by dsimp [other]; rw [if_pos h1]
                  rw [ho]
                  have hlt : (eU u).val < (eU q.1.1.2.2).val := h1 ▸ q.2.1
                  rw [if_pos hlt]
                  exact ⟨h1, rfl⟩
                · have h2 : q.1.1.2.2 = u := hqu.resolve_left h1
                  have ho : other q = q.1.1.2.1 := by dsimp [other]; rw [if_neg h1]
                  rw [ho]
                  have hgt : (eU q.1.1.2.1).val < (eU u).val := h2 ▸ q.2.1
                  have hnlt : ¬ (eU u).val < (eU q.1.1.2.1).val := by omega
                  rw [if_neg hnlt]
                  exact ⟨rfl, h2⟩
              have ho1 := hord q₁ hqu1
              have ho2 := hord q₂ hqu2
              rw [heq] at ho1
              have hpair_eq : q₁.1.1.2 = q₂.1.1.2 := by
                by_cases hlt : (eU u).val < (eU (other q₂)).val
                · rw [if_pos hlt] at ho1 ho2
                  exact Prod.ext (ho1.1.trans ho2.1.symm) (ho1.2.trans ho2.2.symm)
                · rw [if_neg hlt] at ho1 ho2
                  exact Prod.ext (ho1.1.trans ho2.1.symm) (ho1.2.trans ho2.2.symm)
              have hz12 : q₁.1.1.1 = q₂.1.1.1 := hqz1.trans hqz2.symm
              have hc1_eq : q₁.1.2.1 = q₂.1.2.1 := by
                have hL1 := q₁.2.2.2.2.1
                have hL2 := q₂.2.2.2.2.1
                have hu1 : q₁.1.1.2.1 = q₂.1.1.2.1 := congrArg Prod.fst hpair_eq
                rw [hz12, hu1] at hL1
                exact (lists q₂.1.1.2.1).injective (hL1.trans hL2.symm)
              have hc2_eq : q₁.1.2.2 = q₂.1.2.2 := by
                have hL1 := q₁.2.2.2.2.2
                have hL2 := q₂.2.2.2.2.2
                have hu2 : q₁.1.1.2.2 = q₂.1.1.2.2 := congrArg Prod.snd hpair_eq
                rw [hz12, hu2] at hL1
                exact (lists q₂.1.1.2.2).injective (hL1.trans hL2.symm)
              exact Subtype.ext (Prod.ext (Prod.ext hz12 hpair_eq) (Prod.ext hc1_eq hc2_eq))
          exact hcard_le.trans (hsparse z₀)
        · have hemp : NB.filter (fun q => ψ q = i) = ∅ := by
            ext q
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hq hqi
            exact hex ⟨q, hq, hqi⟩
          rw [hemp, Finset.card_empty]
          omega
      calc ∑ i : Fin (8 * r), (NB.filter fun q => ψ q = i).card
          ≤ ∑ _i : Fin (8 * r), r := Finset.sum_le_sum fun i _ => hfiber i
        _ = 8 * r ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]; ring
    nlinarith
  obtain ⟨f, hf⟩ := MolloyReedClusterLLL.exists_good_of_deg v1 v2 c1 c2 (by omega) hne hdeg
  let full : V → Fin (d + 1) := fun v =>
    if h : old v = none then lists ⟨v, h⟩ (f ⟨v, h⟩) else (old v).getD 0
  have hfull_some : ∀ v a, old v = some a → full v = a := by
    intro v a hv
    dsimp [full]
    rw [dif_neg (by simp [hv]), hv]
    rfl
  have hfull_none : ∀ v (hv : old v = none), full v = lists ⟨v, hv⟩ (f ⟨v, hv⟩) := by
    intro v hv
    dsimp [full]
    rw [dif_pos hv]
  refine ⟨full, hfull_some, ?_, ?_⟩
  · intro x y hxy
    have hxy_ne : x ≠ y := G.ne_of_adj hxy
    cases hx : old x with
    | some a =>
      cases hy : old y with
      | some b =>
        rw [hfull_some x a hx, hfull_some y b hy]
        intro hab
        subst hab
        exact hpainted x y a hxy hx hy
      | none =>
        rw [hfull_some x a hx, hfull_none y hy]
        intro hab
        exact hfresh ⟨y, hy⟩ (f ⟨y, hy⟩) x hxy.symm (by rw [hx, hab])
    | none =>
      cases hy : old y with
      | some b =>
        rw [hfull_none x hx, hfull_some y b hy]
        intro hab
        exact hfresh ⟨x, hx⟩ (f ⟨x, hx⟩) y hxy (by rw [hy, hab])
      | none =>
        rw [hfull_none x hx, hfull_none y hy]
        intro hab
        let ux : U := ⟨x, hx⟩
        let uy : U := ⟨y, hy⟩
        have hune : ux ≠ uy := fun h => hxy_ne (congrArg Subtype.val h)
        have hlt_or : (eU ux).val < (eU uy).val ∨ (eU uy).val < (eU ux).val := by
          have hene : (eU ux).val ≠ (eU uy).val := fun h => hune (eU.injective (Fin.ext h))
          omega
        rcases hlt_or with hlt | hlt
        · exact hf (Sum.inl ⟨((ux, uy), (f ux, f uy)), hlt, hxy, hab⟩) ⟨rfl, rfl⟩
        · exact hf (Sum.inl ⟨((uy, ux), (f uy, f ux)), hlt, hxy.symm, hab.symm⟩) ⟨rfl, rfl⟩
  · intro z
    let S : Set (Sym2 V) := {a : Sym2 V | z ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, full v = e ⟨a, ha⟩}
    let W₁ : Finset V := (G.neighborFinset z).filter fun w => full z = label z w
    let W₂ : Finset V := (G.neighborFinset z).filter fun w => old w = some (label z w)
    let W₃ : Finset V := (G.neighborFinset z).filter fun w => old w = none ∧ full w = label z w
    have hW₁ : W₁.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
      simp only [W₁, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
      have hl : label z w₁ = label z w₂ := hw₁.2.symm.trans hw₂.2
      dsimp [label] at hl
      rw [dif_pos hw₁.1, dif_pos hw₂.1] at hl
      exact MolloyReedClusterLLL.label_inj_of_proper G d e hproper z w₁ w₂ hw₁.1 hw₂.1 hl
    have hW₂ : W₂.card ≤ B := hbounded z
    have hW₃ : W₃.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
      by_contra hne12
      simp only [W₃, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
      let u₁ : U := ⟨w₁, hw₁.2.1⟩
      let u₂ : U := ⟨w₂, hw₂.2.1⟩
      have hune : u₁ ≠ u₂ := fun h => hne12 (congrArg Subtype.val h)
      have hlt_or : (eU u₁).val < (eU u₂).val ∨ (eU u₂).val < (eU u₁).val := by
        have hene : (eU u₁).val ≠ (eU u₂).val := fun h => hune (eU.injective (Fin.ext h))
        omega
      have hl1 : lists u₁ (f u₁) = label z w₁ := by
        rw [← hfull_none w₁ hw₁.2.1]
        exact hw₁.2.2
      have hl2 : lists u₂ (f u₂) = label z w₂ := by
        rw [← hfull_none w₂ hw₂.2.1]
        exact hw₂.2.2
      rcases hlt_or with hlt | hlt
      · exact hf (Sum.inr ⟨((z, (u₁, u₂)), (f u₁, f u₂)), hlt, hw₁.1, hw₂.1, hl1, hl2⟩) ⟨rfl, rfl⟩
      · exact hf (Sum.inr ⟨((z, (u₂, u₁)), (f u₂, f u₁)), hlt, hw₂.1, hw₁.1, hl2, hl1⟩) ⟨rfl, rfl⟩
    have hsub : S.toFinset ⊆ (W₁ ∪ W₂ ∪ W₃).image (fun w => s(z, w)) := by
      intro a ha
      rw [Set.mem_toFinset] at ha
      rcases ha with ⟨hza, haE, v, hva, hvfull⟩
      rcases Sym2.mem_iff_exists.mp hza with ⟨w, rfl⟩
      have hzw : G.Adj z w := G.mem_edgeSet.mp haE
      have hlbl : label z w = e ⟨s(z, w), haE⟩ := by dsimp [label]; rw [dif_pos hzw]
      refine Finset.mem_image.mpr ⟨w, ?_, rfl⟩
      rcases Sym2.mem_iff.mp hva with hvz | hvw
      · rw [hvz] at hvfull
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        simp only [W₁, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨hzw, hvfull.trans hlbl.symm⟩
      · rw [hvw] at hvfull
        cases hwold : old w with
        | some c =>
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp only [W₂, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          have hfc : full w = c := hfull_some w c hwold
          exact ⟨hzw, by rw [hwold, ← hfc, hvfull, hlbl]⟩
        | none =>
          refine Finset.mem_union_right _ ?_
          simp only [W₃, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨hzw, hwold, hvfull.trans hlbl.symm⟩
    have hncard : S.ncard = S.toFinset.card := Set.ncard_eq_toFinset_card' S
    rw [hncard]
    calc S.toFinset.card
        ≤ ((W₁ ∪ W₂ ∪ W₃).image (fun w => s(z, w))).card := Finset.card_le_card hsub
      _ ≤ (W₁ ∪ W₂ ∪ W₃).card := Finset.card_image_le
      _ ≤ (W₁ ∪ W₂).card + W₃.card := Finset.card_union_le _ _
      _ ≤ W₁.card + W₂.card + W₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ B + 2 := by omega
