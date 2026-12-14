import OMAReductions.R_Erdos544_erdos_544_parts_i_R3
import Mathlib

/-!
# Proof of `Erdos544.erdos_544.parts.i.R3.H2`

Finite asymmetric Lovász local lemma for Property B (2-coloring of finite hypergraphs).
We prove by strong induction on the cardinality of a subfamily `S ⊆ F` that the set of proper
2-colorings of `S` is nonempty and that for every `W ∈ F \ S`, the fraction of `S`-proper colorings
making `W` monochromatic is at most `p W`.
-/

namespace Erdos544R3H2Proof

open Finset

private def good {o : ℕ} (S : Finset (Finset (Fin o))) : Finset (Fin o → Bool) :=
  Finset.univ.filter fun c => ∀ V ∈ S, ∀ b : Bool, ∃ x ∈ V, c x = b

private def bad {o : ℕ} (W : Finset (Fin o)) : Finset (Fin o → Bool) :=
  Finset.univ.filter fun c => ¬ ∀ b : Bool, ∃ x ∈ W, c x = b

private lemma good_insert_card {o : ℕ} (S : Finset (Finset (Fin o))) (W : Finset (Fin o)) :
    (good (insert W S)).card + (good S ∩ bad W).card = (good S).card := by
  have hdisj : Disjoint (good (insert W S)) (good S ∩ bad W) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [good, bad, mem_inter, mem_filter, mem_univ, true_and, mem_insert] at hc1 hc2
    exact hc2.2 (hc1 W (Or.inl rfl))
  have hunion : good (insert W S) ∪ (good S ∩ bad W) = good S := by
    ext c
    simp only [good, bad, mem_union, mem_inter, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro (h | ⟨h, _⟩)
      · intro V hV
        exact h V (Or.inr hV)
      · exact h
    · intro h
      by_cases hW : ∀ b : Bool, ∃ x ∈ W, c x = b
      · left
        rintro V (rfl | hV)
        · exact hW
        · exact h V hV
      · exact Or.inr ⟨h, hW⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma good_anti {o : ℕ} {S₁ S₂ : Finset (Finset (Fin o))} (h : S₁ ⊆ S₂) :
    good S₂ ⊆ good S₁ := by
  intro c hc
  simp only [good, mem_filter, mem_univ, true_and] at hc ⊢
  intro V hV
  exact hc V (h hV)

private lemma prod_le_one_of_mem_Icc {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ 1) :
    ∏ x ∈ s, f x ≤ 1 := by
  exact Finset.prod_le_one h0 h1

private lemma prod_subset_ge {α : Type*} [DecidableEq α] {s t : Finset α} (hst : s ⊆ t)
    (f : α → ℝ) (h0 : ∀ x ∈ t, 0 ≤ f x) (h1 : ∀ x ∈ t, f x ≤ 1) :
    ∏ x ∈ t, f x ≤ ∏ x ∈ s, f x := by
  have hmul : (∏ x ∈ t \ s, f x) * (∏ x ∈ s, f x) = ∏ x ∈ t, f x :=
    Finset.prod_sdiff hst
  have hs0 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => h0 x (hst hx)
  have hdiff1 : ∏ x ∈ t \ s, f x ≤ 1 :=
    Finset.prod_le_one (fun x hx => h0 x (mem_sdiff.mp hx).1)
      (fun x hx => h1 x (mem_sdiff.mp hx).1)
  calc
    ∏ x ∈ t, f x = (∏ x ∈ t \ s, f x) * (∏ x ∈ s, f x) := hmul.symm
    _ ≤ 1 * (∏ x ∈ s, f x) := mul_le_mul_of_nonneg_right hdiff1 hs0
    _ = ∏ x ∈ s, f x := one_mul _

private lemma card_bad_inter_disjoint {o : ℕ} (S₂ : Finset (Finset (Fin o)))
    (W : Finset (Fin o)) (hWne : W.Nonempty) (hdisj : ∀ V ∈ S₂, Disjoint W V) :
    2 ^ W.card * (good S₂ ∩ bad W).card = 2 * (good S₂).card := by
  let e : (Fin o → Bool) ≃ (({x : Fin o // x ∈ W} → Bool) × ({x : Fin o // x ∉ W} → Bool)) :=
    { toFun := fun c => (fun x => c x.1, fun x => c x.1)
      invFun := fun fg x => if h : x ∈ W then fg.1 ⟨x, h⟩ else fg.2 ⟨x, h⟩
      left_inv := fun c => by
        funext x
        by_cases h : x ∈ W <;> simp [h]
      right_inv := fun ⟨f, g⟩ => by
        ext x
        · simp [x.2]
        · simp [x.2] }
  let G₂ : Finset ({x : Fin o // x ∉ W} → Bool) :=
    Finset.univ.filter fun g =>
      ∀ V ∈ S₂, ∀ b : Bool, ∃ x ∈ V, ∃ hx : x ∉ W, g ⟨x, hx⟩ = b
  let B_W : Finset ({x : Fin o // x ∈ W} → Bool) :=
    {fun _ => true, fun _ => false}
  have hBne : (fun _ : {x : Fin o // x ∈ W} => true) ≠ (fun _ => false) := by
    intro heq
    rcases hWne with ⟨x, hx⟩
    have := congrFun heq ⟨x, hx⟩
    simp at this
  have hBcard : B_W.card = 2 := Finset.card_pair hBne
  have hgood_iff : ∀ c : Fin o → Bool, c ∈ good S₂ ↔ (e c).2 ∈ G₂ := by
    intro c
    simp only [good, G₂, mem_filter, mem_univ, true_and, e, Equiv.coe_fn_mk]
    constructor
    · intro hc V hV b
      obtain ⟨x, hxV, hcx⟩ := hc V hV b
      have hxW : x ∉ W := Finset.disjoint_right.mp (hdisj V hV) hxV
      exact ⟨x, hxV, hxW, hcx⟩
    · intro hg V hV b
      obtain ⟨x, hxV, _, hgx⟩ := hg V hV b
      exact ⟨x, hxV, hgx⟩
  have hbad_iff : ∀ c : Fin o → Bool, c ∈ bad W ↔ (e c).1 ∈ B_W := by
    intro c
    simp only [bad, B_W, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      e, Equiv.coe_fn_mk]
    constructor
    · intro hc
      push Not at hc
      rcases hc with ⟨b, hb⟩
      cases b
      · left
        funext ⟨x, hx⟩
        have hne : c x ≠ false := hb x hx
        cases hcx : c x
        · exact absurd hcx hne
        · rfl
      · right
        funext ⟨x, hx⟩
        have hne : c x ≠ true := hb x hx
        cases hcx : c x
        · rfl
        · exact absurd hcx hne
    · rintro (ht | hf) hall
      · obtain ⟨x, hx, hcx⟩ := hall false
        have h1 : c x = true := congrFun ht ⟨x, hx⟩
        rw [hcx] at h1
        simp at h1
      · obtain ⟨x, hx, hcx⟩ := hall true
        have h1 : c x = false := congrFun hf ⟨x, hx⟩
        rw [hcx] at h1
        simp at h1
  have hcard_good :
      (good S₂).card = ((Finset.univ : Finset ({x : Fin o // x ∈ W} → Bool)) ×ˢ G₂).card := by
    refine Finset.card_bij (fun c _ => e c) ?_ ?_ ?_
    · intro c hc
      exact mem_product.mpr ⟨mem_univ _, (hgood_iff c).mp hc⟩
    · intro c₁ _ c₂ _ h
      exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      rw [hgood_iff, e.apply_symm_apply]
      exact (mem_product.mp hp).2
  have hcard_inter : (good S₂ ∩ bad W).card = (B_W ×ˢ G₂).card := by
    refine Finset.card_bij (fun c _ => e c) ?_ ?_ ?_
    · intro c hc
      rw [mem_inter] at hc
      exact mem_product.mpr ⟨(hbad_iff c).mp hc.2, (hgood_iff c).mp hc.1⟩
    · intro c₁ _ c₂ _ h
      exact e.injective h
    · intro p hp
      rw [mem_product] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      rw [mem_inter, hgood_iff, hbad_iff, e.apply_symm_apply]
      exact ⟨hp.2, hp.1⟩
  have huniv_card : (Finset.univ : Finset ({x : Fin o // x ∈ W} → Bool)).card = 2 ^ W.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [hcard_good, hcard_inter, Finset.card_product, Finset.card_product, huniv_card, hBcard]
  ring

private lemma nonempty_of_lll {o : ℕ} (F : Finset (Finset (Fin o)))
    (p : Finset (Fin o) → ℝ)
    (hp : ∀ W ∈ F, 0 ≤ p W ∧ p W < 1 ∧
      2 ≤ (2 : ℝ) ^ W.card * p W *
        ∏ V ∈ (F.erase W).filter (fun V => ¬ Disjoint W V), (1 - p V))
    {W : Finset (Fin o)} (hW : W ∈ F) : W.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hWspec := hp W hW
  have hprod_le :
      ∏ V ∈ (F.erase W).filter (fun V => ¬ Disjoint W V), (1 - p V) ≤ 1 := by
    apply prod_le_one_of_mem_Icc
    · intro V hV
      have hVF : V ∈ F := Finset.mem_of_mem_erase (Finset.mem_filter.mp hV).1
      linarith [(hp V hVF).2.1]
    · intro V hV
      have hVF : V ∈ F := Finset.mem_of_mem_erase (Finset.mem_filter.mp hV).1
      linarith [(hp V hVF).1]
  have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ W.card * p W * 1 := by
    have hnn : 0 ≤ (2 : ℝ) ^ W.card * p W :=
      mul_nonneg (pow_nonneg (by norm_num) _) hWspec.1
    exact le_trans hWspec.2.2 (mul_le_mul_of_nonneg_left hprod_le hnn)
  rw [hne, Finset.card_empty, pow_zero, one_mul, mul_one] at h2le
  have hpW_lt : p ∅ < 1 := hne ▸ hWspec.2.1
  linarith

private lemma lll_induction {o : ℕ} (F : Finset (Finset (Fin o)))
    (p : Finset (Fin o) → ℝ)
    (hp : ∀ W ∈ F, 0 ≤ p W ∧ p W < 1 ∧
      2 ≤ (2 : ℝ) ^ W.card * p W *
        ∏ V ∈ (F.erase W).filter (fun V => ¬ Disjoint W V), (1 - p V)) :
    ∀ n : ℕ, ∀ S : Finset (Finset (Fin o)), S ⊆ F → S.card = n →
      0 < ((good S).card : ℝ) ∧
      ∀ W ∈ F, W ∉ S →
        ((good S ∩ bad W).card : ℝ) ≤ p W * ((good S).card : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hSF hScard
    have hstep_ge : ∀ T : Finset (Finset (Fin o)), T ⊆ F → T.card < n →
        ∀ U ∈ F, U ∉ T →
          (1 - p U) * ((good T).card : ℝ) ≤ ((good (insert U T)).card : ℝ) := by
      intro T hTF hTlt U hUF hUT
      have hbad := (ih T.card hTlt T hTF rfl).2 U hUF hUT
      have hsum : ((good (insert U T)).card : ℝ) + ((good T ∩ bad U).card : ℝ) =
          ((good T).card : ℝ) := by
        exact_mod_cast good_insert_card T U
      linarith
    have hpos : 0 < ((good S).card : ℝ) := by
      cases n with
      | zero =>
        have hSe : S = ∅ := Finset.card_eq_zero.mp hScard
        subst hSe
        have hgu : good (∅ : Finset (Finset (Fin o))) = Finset.univ := by
          ext c
          simp [good]
        rw [hgu, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        positivity
      | succ m =>
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        rcases hSne with ⟨U, hUS⟩
        let S' := S.erase U
        have hS'F : S' ⊆ F := (Finset.erase_subset U S).trans hSF
        have hS'card : S'.card = m := by
          rw [Finset.card_erase_of_mem hUS, hScard]
          omega
        have hUF : U ∈ F := hSF hUS
        have hUnot : U ∉ S' := Finset.notMem_erase U S
        have hins : insert U S' = S := Finset.insert_erase hUS
        have hpos' : 0 < ((good S').card : ℝ) := (ih m (by omega) S' hS'F hS'card).1
        have hge := hstep_ge S' hS'F (by omega) U hUF hUnot
        rw [hins] at hge
        have h1mp : 0 < 1 - p U := by linarith [(hp U hUF).2.1]
        exact lt_of_lt_of_le (mul_pos h1mp hpos') hge
    refine ⟨hpos, ?_⟩
    intro W hWF hWnotS
    let S₁ := S.filter fun V => ¬ Disjoint W V
    let S₂ := S.filter fun V => Disjoint W V
    have hdisj_S : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro V hV1 hV2
      exact (Finset.mem_filter.mp hV1).2 (Finset.mem_filter.mp hV2).2
    have hunion_S : S₂ ∪ S₁ = S := by
      ext V
      simp only [S₁, S₂, mem_union, mem_filter]
      by_cases h : Disjoint W V <;> tauto
    have hS₂_sub : S₂ ⊆ S := Finset.filter_subset _ S
    have hS₁_sub_S : S₁ ⊆ S := Finset.filter_subset _ S
    have hmulti :
        ∀ T : Finset (Finset (Fin o)), T ⊆ S₁ →
          (∏ V ∈ T, (1 - p V)) * ((good S₂).card : ℝ) ≤ ((good (S₂ ∪ T)).card : ℝ) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        simp
      | @insert U T' hUT' ihT =>
        intro hsub
        have hUS₁ : U ∈ S₁ := hsub (Finset.mem_insert_self U T')
        have hT'S₁ : T' ⊆ S₁ := fun V hV => hsub (Finset.mem_insert_of_mem hV)
        have hUnotS₂ : U ∉ S₂ := Finset.disjoint_left.mp hdisj_S hUS₁
        have hUnotU : U ∉ S₂ ∪ T' := by
          simp only [mem_union, not_or]
          exact ⟨hUnotS₂, hUT'⟩
        have hsubS : S₂ ∪ T' ⊆ S := Finset.union_subset hS₂_sub (hT'S₁.trans hS₁_sub_S)
        have hlt : (S₂ ∪ T').card < n := by
          have hstrict : S₂ ∪ T' ⊂ S := by
            refine Finset.ssubset_iff_of_subset hsubS |>.mpr ⟨U, hS₁_sub_S hUS₁, hUnotU⟩
          rw [← hScard]
          exact Finset.card_lt_card hstrict
        have hUF : U ∈ F := hSF (hS₁_sub_S hUS₁)
        have h1mp_nn : 0 ≤ 1 - p U := by linarith [(hp U hUF).2.1]
        have hstep := hstep_ge (S₂ ∪ T') (hsubS.trans hSF) hlt U hUF hUnotU
        have hins_eq : insert U (S₂ ∪ T') = S₂ ∪ insert U T' := by
          ext V
          simp only [mem_insert, mem_union]
          tauto
        rw [hins_eq] at hstep
        rw [Finset.prod_insert hUT', mul_assoc]
        exact le_trans (mul_le_mul_of_nonneg_left (ihT hT'S₁) h1mp_nn) hstep
    have hchain := hmulti S₁ (Finset.Subset.refl S₁)
    rw [hunion_S] at hchain
    let N_W := (F.erase W).filter fun V => ¬ Disjoint W V
    have hS₁_sub_NW : S₁ ⊆ N_W := by
      intro V hV
      rcases Finset.mem_filter.mp hV with ⟨hVS, hnd⟩
      have hVF : V ∈ F := hSF hVS
      have hVneW : V ≠ W := fun heq => hWnotS (heq ▸ hVS)
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hVneW, hVF⟩, hnd⟩
    have hprod_ge : ∏ V ∈ N_W, (1 - p V) ≤ ∏ V ∈ S₁, (1 - p V) := by
      apply prod_subset_ge hS₁_sub_NW
      · intro V hV
        have hVF : V ∈ F := Finset.mem_of_mem_erase (Finset.mem_filter.mp hV).1
        linarith [(hp V hVF).2.1]
      · intro V hV
        have hVF : V ∈ F := Finset.mem_of_mem_erase (Finset.mem_filter.mp hV).1
        linarith [(hp V hVF).1]
    have hWne : W.Nonempty := nonempty_of_lll F p hp hWF
    have hfact_nat : 2 ^ W.card * (good S₂ ∩ bad W).card = 2 * (good S₂).card :=
      card_bad_inter_disjoint S₂ W hWne (fun V hV => (Finset.mem_filter.mp hV).2)
    have hfact : (2 : ℝ) ^ W.card * ((good S₂ ∩ bad W).card : ℝ) = 2 * ((good S₂).card : ℝ) := by
      exact_mod_cast hfact_nat
    have hsub_inter : good S ∩ bad W ⊆ good S₂ ∩ bad W := by
      intro c hc
      rw [mem_inter] at hc ⊢
      exact ⟨good_anti hS₂_sub hc.1, hc.2⟩
    have hle_inter : ((good S ∩ bad W).card : ℝ) ≤ ((good S₂ ∩ bad W).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_inter
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ W.card := by positivity
    have hS₂nn : (0 : ℝ) ≤ ((good S₂).card : ℝ) := Nat.cast_nonneg _
    have hpWnn : 0 ≤ p W := (hp W hWF).1
    have hWlll : 2 ≤ (2 : ℝ) ^ W.card * p W * ∏ V ∈ N_W, (1 - p V) := (hp W hWF).2.2
    have hscaled :
        (2 : ℝ) ^ W.card * ((good S ∩ bad W).card : ℝ) ≤
          (2 : ℝ) ^ W.card * (p W * ((good S).card : ℝ)) := by
      calc
        (2 : ℝ) ^ W.card * ((good S ∩ bad W).card : ℝ)
            ≤ (2 : ℝ) ^ W.card * ((good S₂ ∩ bad W).card : ℝ) :=
              mul_le_mul_of_nonneg_left hle_inter h2pos.le
        _ = 2 * ((good S₂).card : ℝ) := hfact
        _ ≤ ((2 : ℝ) ^ W.card * p W * ∏ V ∈ N_W, (1 - p V)) * ((good S₂).card : ℝ) :=
              mul_le_mul_of_nonneg_right hWlll hS₂nn
        _ ≤ ((2 : ℝ) ^ W.card * p W * ∏ V ∈ S₁, (1 - p V)) * ((good S₂).card : ℝ) := by
              have hnn : 0 ≤ (2 : ℝ) ^ W.card * p W := mul_nonneg h2pos.le hpWnn
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_ge hnn) hS₂nn
        _ = (2 : ℝ) ^ W.card * p W * ((∏ V ∈ S₁, (1 - p V)) * ((good S₂).card : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ W.card * p W * ((good S).card : ℝ) := by
              have hnn : 0 ≤ (2 : ℝ) ^ W.card * p W := mul_nonneg h2pos.le hpWnn
              exact mul_le_mul_of_nonneg_left hchain hnn
        _ = (2 : ℝ) ^ W.card * (p W * ((good S).card : ℝ)) := by ring
    exact le_of_mul_le_mul_left hscaled h2pos

end Erdos544R3H2Proof

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_i_R3.H2 := by
  intro o F p hp
  have hpos : 0 < ((Erdos544R3H2Proof.good F).card : ℝ) :=
    (Erdos544R3H2Proof.lll_induction F p hp F.card F (Finset.Subset.refl F) rfl).1
  have hcard_pos : 0 < (Erdos544R3H2Proof.good F).card := by
    exact_mod_cast hpos
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard_pos
  simp only [Erdos544R3H2Proof.good, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  exact ⟨c, hc⟩
