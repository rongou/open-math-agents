import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R2
import Mathlib

/-! Uses the support separation and coloring proof of @zzzfu411 (#91165),
with the conflict bound sharpened from 16 to 8 for two-point carrier traces.
Local geometric arguments supply the improved degree and recover two distinct
anchor secants at each of the four role points. -/
namespace AnchorSeparation

open Finset
open scoped BigOperators Classical

lemma exists_ordered_four {α : Type*} [DecidableEq α] {s m : Finset α}
    (hs : s.card = 4) (hm : 2 ≤ (s ∩ m).card) :
    ∃ e : Fin 4 → α, Function.Injective e ∧ (∀ i : Fin 4, e i ∈ s) ∧
      (∀ i : Fin 4, i.val < 2 → e i ∈ m) := by
  obtain ⟨x0, hx0, x1, hx1, h01⟩ := one_lt_card.1 (by omega : 1 < (s ∩ m).card)
  obtain ⟨hx0s, hx0m⟩ := mem_inter.1 hx0
  obtain ⟨hx1s, hx1m⟩ := mem_inter.1 hx1
  set t := (s.erase x0).erase x1
  have hx1_er : x1 ∈ s.erase x0 := mem_erase.2 ⟨h01.symm, hx1s⟩
  have ht_card : t.card = 2 := by
    have h1 := card_erase_add_one hx0s
    have h2 := card_erase_add_one hx1_er
    change t.card + 1 = (s.erase x0).card at h2
    omega
  obtain ⟨x2, hx2, x3, hx3, h23⟩ := one_lt_card.1 (by omega : 1 < t.card)
  obtain ⟨h21, hx2'⟩ := mem_erase.1 hx2
  obtain ⟨h20, hx2s⟩ := mem_erase.1 hx2'
  obtain ⟨h31, hx3'⟩ := mem_erase.1 hx3
  obtain ⟨h30, hx3s⟩ := mem_erase.1 hx3'
  let e : Fin 4 → α := ![x0, x1, x2, x3]
  refine ⟨e, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [e] at hij ⊢
    all_goals first | exact absurd hij h01 | exact absurd hij h01.symm |
      exact absurd hij h20 | exact absurd hij h20.symm |
      exact absurd hij h30 | exact absurd hij h30.symm |
      exact absurd hij h21 | exact absurd hij h21.symm |
      exact absurd hij h31 | exact absurd hij h31.symm |
      exact absurd hij h23 | exact absurd hij h23.symm
  · intro i
    fin_cases i <;> simp [e, hx0s, hx1s, hx2s, hx3s]
  · intro i hi
    fin_cases i <;> simp [e, hx0m, hx1m] at hi ⊢

lemma card_colorings_agree {α : Type*} [DecidableEq α] (W T : Finset α) (hTW : T ⊆ W)
    (target : α → Fin 4) :
    4 ^ T.card *
      (univ.filter fun ω : ↥W → Fin 4 => ∀ a : ↥W, a.1 ∈ T → ω a = target a.1).card =
      Fintype.card (↥W → Fin 4) := by
  set R : Finset (↥W → Fin 4) :=
    univ.filter fun ω : ↥W → Fin 4 => ∀ a : ↥W, a.1 ∈ T → ω a = target a.1
  have hbij : R.card = (univ : Finset (↥(W \ T) → Fin 4)).card := by
    refine card_bij'
      (fun ω _ x => ω ⟨x.1, (mem_sdiff.1 x.2).1⟩)
      (fun η _ a => if ha : a.1 ∈ T then target a.1 else η ⟨a.1, mem_sdiff.2 ⟨a.2, ha⟩⟩)
      (fun _ _ => mem_univ _)
      (fun η _ => by
        simp only [R, mem_filter, mem_univ, true_and]
        intro a ha
        simp [ha])
      (fun ω hω => by
        have hspec := (mem_filter.1 hω).2
        funext a
        by_cases ha : a.1 ∈ T
        · simp [ha, hspec a ha]
        · simp [ha])
      (fun η _ => by
        funext x
        have hx : x.1 ∉ T := (mem_sdiff.1 x.2).2
        simp [hx])
  have hR_card : R.card = 4 ^ (W \ T).card := by
    rw [hbij, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hW_card : Fintype.card (↥W → Fin 4) = 4 ^ W.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [hR_card, hW_card, ← pow_add, add_comm, card_sdiff_add_card_eq_card hTW]

end AnchorSeparation

open Finset AnchorSeparation
open scoped BigOperators Classical

theorem AnchorSeparation.separate :
  ∀ (α β : Type) [DecidableEq α] (P W M : Finset α) (G : Finset β)
    (B : β → Finset α) (S : α → Finset α),
    (∀ f ∈ G, B f ⊆ P ∧ (B f).card = 4 ∧ 2 ≤ ((B f) ∩ M).card) →
    (∀ f ∈ G, ∀ g ∈ G, f ≠ g → ∀ p ∈ B f, ∀ q ∈ B f, p ∈ B g → q ∈ B g → p = q) →
    (∀ p ∈ G.biUnion B, (S p).Nonempty ∧ S p ⊆ W ∧ (S p).card ≤ 4) →
    (∀ a ∈ W, ((G.biUnion B).filter fun p => a ∈ S p).card ≤ 2 * W.card) →
    ∃ (c d : α → Fin 4) (F : Finset β), F ⊆ G ∧
      G.card ≤ 8 * P.card * W.card + 4 ^ 16 * F.card ∧
      ∀ f ∈ F, ∀ i : Fin 4, ∃ p ∈ B f, d p = i ∧
        (i.val < 2 → p ∈ M) ∧ ∀ a ∈ S p, c a = i := by
  intro α β _ P W M G B S hB hlin hS hdeg
  set U := G.biUnion B
  have hUP : U ⊆ P := biUnion_subset.2 fun f hf => (hB f hf).1
  set G_bad := G.filter fun f => ∃ p ∈ B f, ∃ q ∈ B f, p ≠ q ∧ ¬ Disjoint (S p) (S q)
  set G_good := G.filter fun f => ¬ (∃ p ∈ B f, ∃ q ∈ B f, p ≠ q ∧ ¬ Disjoint (S p) (S q))
  have hG_split : G.card = G_bad.card + G_good.card := by
    have := sum_filter_add_sum_filter_not G
      (fun f => ∃ p ∈ B f, ∃ q ∈ B f, p ≠ q ∧ ¬ Disjoint (S p) (S q)) (fun _ => (1 : ℕ))
    simpa [G_bad, G_good] using this.symm
  -- Part 1: Bound conflicting blocks `G_bad.card ≤ 8 * P.card * W.card`
  have hbad_le : G_bad.card ≤ 8 * P.card * W.card := by
    set Conf := (U ×ˢ U).filter fun pq => ∃ a ∈ S pq.1, a ∈ S pq.2
    have hspec_bad : ∀ f ∈ G_bad, ∃ pq : α × α,
        pq.1 ∈ B f ∧ pq.2 ∈ B f ∧ pq.1 ≠ pq.2 ∧ ∃ a ∈ S pq.1, a ∈ S pq.2 := by
      intro f hf
      obtain ⟨p, hp, q, hq, hpq, hnd⟩ := (mem_filter.1 hf).2
      obtain ⟨a, hap, haq⟩ := not_disjoint_iff.1 hnd
      exact ⟨(p, q), hp, hq, hpq, a, hap, haq⟩
    have hbad_le_conf : G_bad.card ≤ Conf.card := by
      by_cases hne : G_bad.Nonempty
      · obtain ⟨f0, hf0⟩ := hne
        let d0 : α × α := (hspec_bad f0 hf0).choose
        let φ : β → α × α := fun f => if hf : f ∈ G_bad then (hspec_bad f hf).choose else d0
        refine card_le_card_of_injOn φ ?_ ?_
        · intro f hf
          have hfG : f ∈ G := (mem_filter.1 hf).1
          have hch := (hspec_bad f hf).choose_spec
          have hφ : φ f = (hspec_bad f hf).choose := dif_pos hf
          rw [hφ]
          refine mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, hch.2.2.2⟩
          · exact mem_biUnion.2 ⟨f, hfG, hch.1⟩
          · exact mem_biUnion.2 ⟨f, hfG, hch.2.1⟩
        · intro f hf g hg hfg
          have hfG : f ∈ G := (mem_filter.1 hf).1
          have hgG : g ∈ G := (mem_filter.1 hg).1
          have hcf := (hspec_bad f (mem_coe.1 hf)).choose_spec
          have hcg := (hspec_bad g (mem_coe.1 hg)).choose_spec
          dsimp only [φ] at hfg
          rw [dif_pos (mem_coe.1 hf), dif_pos (mem_coe.1 hg)] at hfg
          by_contra hne_fg
          have h1 : (hspec_bad f hf).choose.1 ∈ B g := hfg ▸ hcg.1
          have h2 : (hspec_bad f hf).choose.2 ∈ B g := hfg ▸ hcg.2.1
          exact hcf.2.2.1 (hlin f hfG g hgG hne_fg _ hcf.1 _ hcf.2.1 h1 h2)
      · have h0 : G_bad.card = 0 := card_eq_zero.2 (not_nonempty_iff_eq_empty.1 hne)
        omega
    have hconf_le : Conf.card ≤ 8 * P.card * W.card := by
      have hsum_conf : Conf.card = ∑ p ∈ U, (U.filter fun q => ∃ a ∈ S p, a ∈ S q).card := by
        rw [card_filter, sum_product]
        refine sum_congr rfl fun p _ => (card_filter _ _).symm
      rw [hsum_conf]
      have hterm : ∀ p ∈ U, (U.filter fun q => ∃ a ∈ S p, a ∈ S q).card ≤ 8 * W.card := by
        intro p hp
        have hsub : (U.filter fun q => ∃ a ∈ S p, a ∈ S q) ⊆
            (S p).biUnion fun a => U.filter fun q => a ∈ S q := by
          intro q hq
          obtain ⟨hqU, a, hap, haq⟩ := mem_filter.1 hq
          exact mem_biUnion.2 ⟨a, hap, mem_filter.2 ⟨hqU, haq⟩⟩
        obtain ⟨_, hSpW, hSp4⟩ := hS p hp
        calc (U.filter fun q => ∃ a ∈ S p, a ∈ S q).card
            ≤ ((S p).biUnion fun a => U.filter fun q => a ∈ S q).card := card_le_card hsub
          _ ≤ ∑ a ∈ S p, (U.filter fun q => a ∈ S q).card := card_biUnion_le
          _ ≤ ∑ _a ∈ S p, (2 * W.card) :=
              sum_le_sum fun a ha => hdeg a (hSpW ha)
          _ = (S p).card * (2 * W.card) := by simp
          _ ≤ 4 * (2 * W.card) := Nat.mul_le_mul_right _ hSp4
          _ = 8 * W.card := by ring
      calc ∑ p ∈ U, (U.filter fun q => ∃ a ∈ S p, a ∈ S q).card
          ≤ ∑ _p ∈ U, (8 * W.card) := sum_le_sum hterm
        _ = U.card * (8 * W.card) := by simp
        _ ≤ P.card * (8 * W.card) := Nat.mul_le_mul_right _ (card_le_card hUP)
        _ = 8 * P.card * W.card := by ring
    exact hbad_le_conf.trans hconf_le
  -- Part 2: Uniform 4-coloring on `W` separates `G_good`
  have hgood_exists : ∃ (c d : α → Fin 4) (F : Finset β), F ⊆ G_good ∧
      G_good.card ≤ 4 ^ 16 * F.card ∧
      ∀ f ∈ F, ∀ i : Fin 4, ∃ p ∈ B f, d p = i ∧
        (i.val < 2 → p ∈ M) ∧ ∀ a ∈ S p, c a = i := by
    by_cases hne_good : G_good.Nonempty
    · obtain ⟨f0, hf0⟩ := hne_good
      have hord_all : ∀ f ∈ G_good, ∃ e : Fin 4 → α,
          Function.Injective e ∧ (∀ i : Fin 4, e i ∈ B f) ∧ (∀ i : Fin 4, i.val < 2 → e i ∈ M) :=
        fun f hf => exists_ordered_four (hB f (mem_filter.1 hf).1).2.1
          (hB f (mem_filter.1 hf).1).2.2
      let e0 : Fin 4 → α := (hord_all f0 hf0).choose
      let e : β → Fin 4 → α := fun f => if hf : f ∈ G_good then (hord_all f hf).choose else e0
      let c_of : (↥W → Fin 4) → α → Fin 4 := fun ω a => if ha : a ∈ W then ω ⟨a, ha⟩ else 0
      let F_of : (↥W → Fin 4) → Finset β := fun ω =>
        G_good.filter fun f => ∀ i : Fin 4, ∀ a ∈ S (e f i), c_of ω a = i
      have hper_f : ∀ f ∈ G_good,
          Fintype.card (↥W → Fin 4) ≤ 4 ^ 16 * (univ.filter fun ω => f ∈ F_of ω).card := by
        intro f hf
        have hfG : f ∈ G := (mem_filter.1 hf).1
        have hdisj : ∀ p ∈ B f, ∀ q ∈ B f, p ≠ q → Disjoint (S p) (S q) := by
          have hnot := (mem_filter.1 hf).2
          intro p hp q hq hpq
          by_contra hnd
          exact hnot ⟨p, hp, q, hq, hpq, hnd⟩
        have he_spec := (hord_all f hf).choose_spec
        have he_eq : e f = (hord_all f hf).choose := dif_pos hf
        have he_inj : Function.Injective (e f) := he_eq ▸ he_spec.1
        have he_mem : ∀ i : Fin 4, e f i ∈ B f := he_eq ▸ he_spec.2.1
        set T := (univ : Finset (Fin 4)).biUnion fun i => S (e f i)
        have hTW : T ⊆ W := by
          refine biUnion_subset.2 fun i _ => ?_
          exact (hS (e f i) (mem_biUnion.2 ⟨f, hfG, he_mem i⟩)).2.1
        have hT16 : T.card ≤ 16 := by
          calc T.card ≤ ∑ i : Fin 4, (S (e f i)).card := card_biUnion_le
            _ ≤ ∑ _i : Fin 4, 4 := sum_le_sum fun i _ =>
                (hS (e f i) (mem_biUnion.2 ⟨f, hfG, he_mem i⟩)).2.2
            _ = 16 := by decide
        let target : α → Fin 4 := fun a =>
          if h : ∃ i : Fin 4, a ∈ S (e f i) then h.choose else 0
        have htarget_eq : ∀ i : Fin 4, ∀ a ∈ S (e f i), target a = i := by
          intro i a ha
          have hex : ∃ j : Fin 4, a ∈ S (e f j) := ⟨i, ha⟩
          dsimp only [target]
          rw [dif_pos hex]
          have hch : a ∈ S (e f hex.choose) := hex.choose_spec
          by_contra hne_ij
          have hne_pt : e f hex.choose ≠ e f i := fun h => hne_ij (he_inj h)
          exact disjoint_left.1 (hdisj _ (he_mem hex.choose) _ (he_mem i) hne_pt) hch ha
        have hfilt_eq : (univ.filter fun ω : ↥W → Fin 4 => f ∈ F_of ω) =
            univ.filter fun ω : ↥W → Fin 4 => ∀ a : ↥W, a.1 ∈ T → ω a = target a.1 := by
          ext ω
          simp only [F_of, mem_filter, mem_univ, true_and, hf]
          constructor
          · intro h a haT
            obtain ⟨i, _, hai⟩ := mem_biUnion.1 haT
            rw [htarget_eq i a.1 hai]
            have := h i a.1 hai
            simpa [c_of, a.2] using this
          · intro h i a hai
            have haW : a ∈ W := (hS (e f i) (mem_biUnion.2 ⟨f, hfG, he_mem i⟩)).2.1 hai
            have haT : a ∈ T := mem_biUnion.2 ⟨i, mem_univ i, hai⟩
            have h1 := h ⟨a, haW⟩ haT
            rw [htarget_eq i a hai] at h1
            simpa [c_of, haW] using h1
        rw [hfilt_eq]
        have hagree := card_colorings_agree W T hTW target
        have hpow_le : 4 ^ T.card ≤ 4 ^ 16 := Nat.pow_le_pow_right (by norm_num) hT16
        calc Fintype.card (↥W → Fin 4)
            = 4 ^ T.card * (univ.filter fun ω : ↥W → Fin 4 =>
                ∀ a : ↥W, a.1 ∈ T → ω a = target a.1).card := hagree.symm
          _ ≤ 4 ^ 16 * (univ.filter fun ω : ↥W → Fin 4 =>
                ∀ a : ↥W, a.1 ∈ T → ω a = target a.1).card := Nat.mul_le_mul_right _ hpow_le
      have hdouble : G_good.card * Fintype.card (↥W → Fin 4) ≤
          4 ^ 16 * ∑ ω : ↥W → Fin 4, (F_of ω).card := by
        have hswap : ∑ f ∈ G_good, (univ.filter fun ω : ↥W → Fin 4 => f ∈ F_of ω).card =
            ∑ ω : ↥W → Fin 4, (F_of ω).card := by
          calc ∑ f ∈ G_good, (univ.filter fun ω : ↥W → Fin 4 => f ∈ F_of ω).card
              = ∑ f ∈ G_good, ∑ ω : ↥W → Fin 4, if f ∈ F_of ω then 1 else 0 :=
                sum_congr rfl fun _ _ => card_filter _ _
            _ = ∑ ω : ↥W → Fin 4, ∑ f ∈ G_good, if f ∈ F_of ω then 1 else 0 := sum_comm
            _ = ∑ ω : ↥W → Fin 4, (F_of ω).card := by
                refine sum_congr rfl fun ω _ => ?_
                have hsub : F_of ω ⊆ G_good := filter_subset _ _
                rw [← card_filter]
                congr 1
                ext f
                simp only [mem_filter]
                exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
        calc G_good.card * Fintype.card (↥W → Fin 4)
            = ∑ _f ∈ G_good, Fintype.card (↥W → Fin 4) := by simp
          _ ≤ ∑ f ∈ G_good, 4 ^ 16 * (univ.filter fun ω : ↥W → Fin 4 => f ∈ F_of ω).card :=
              sum_le_sum hper_f
          _ = 4 ^ 16 * ∑ f ∈ G_good, (univ.filter fun ω : ↥W → Fin 4 => f ∈ F_of ω).card :=
              (mul_sum _ _ _).symm
          _ = 4 ^ 16 * ∑ ω : ↥W → Fin 4, (F_of ω).card := by rw [hswap]
      have hΩ_ne : (univ : Finset (↥W → Fin 4)).Nonempty := ⟨fun _ => 0, mem_univ _⟩
      obtain ⟨ω0, _, hω0_max⟩ :=
        exists_max_image (univ : Finset (↥W → Fin 4)) (fun ω => (F_of ω).card) hΩ_ne
      have hsum_le : ∑ ω : ↥W → Fin 4, (F_of ω).card ≤
          Fintype.card (↥W → Fin 4) * (F_of ω0).card := by
        calc ∑ ω : ↥W → Fin 4, (F_of ω).card
            ≤ ∑ _ω : ↥W → Fin 4, (F_of ω0).card :=
              sum_le_sum fun ω _ => hω0_max ω (mem_univ ω)
          _ = Fintype.card (↥W → Fin 4) * (F_of ω0).card := by simp
      have hcard_pos : 0 < Fintype.card (↥W → Fin 4) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; positivity
      have hbound : G_good.card ≤ 4 ^ 16 * (F_of ω0).card := by
        have h1 : G_good.card * Fintype.card (↥W → Fin 4) ≤
            (4 ^ 16 * (F_of ω0).card) * Fintype.card (↥W → Fin 4) := by
          calc G_good.card * Fintype.card (↥W → Fin 4)
              ≤ 4 ^ 16 * ∑ ω : ↥W → Fin 4, (F_of ω).card := hdouble
            _ ≤ 4 ^ 16 * (Fintype.card (↥W → Fin 4) * (F_of ω0).card) :=
                Nat.mul_le_mul_left _ hsum_le
            _ = (4 ^ 16 * (F_of ω0).card) * Fintype.card (↥W → Fin 4) := by ring
        exact Nat.le_of_mul_le_mul_right h1 hcard_pos
      let c := c_of ω0
      let d : α → Fin 4 := fun p => if hp : (S p).Nonempty then c hp.choose else 0
      refine ⟨c, d, F_of ω0, filter_subset _ _, hbound, ?_⟩
      intro f hf i
      have hf_good : f ∈ G_good := (mem_filter.1 hf).1
      have hfG : f ∈ G := (mem_filter.1 hf_good).1
      have hcol := (mem_filter.1 hf).2
      have he_spec := (hord_all f hf_good).choose_spec
      have he_eq : e f = (hord_all f hf_good).choose := dif_pos hf_good
      have hpB : e f i ∈ B f := (he_eq ▸ he_spec.2.1) i
      have hpM : i.val < 2 → e f i ∈ M := (he_eq ▸ he_spec.2.2) i
      have hpU : e f i ∈ U := mem_biUnion.2 ⟨f, hfG, hpB⟩
      have hpS_ne : (S (e f i)).Nonempty := (hS (e f i) hpU).1
      have hdp : d (e f i) = i := by
        dsimp only [d]
        rw [dif_pos hpS_ne]
        exact hcol i hpS_ne.choose hpS_ne.choose_spec
      exact ⟨e f i, hpB, hdp, hpM, hcol i⟩
    · have h0 : G_good.card = 0 :=
        card_eq_zero.2 (not_nonempty_iff_eq_empty.1 hne_good)
      exact ⟨fun _ => 0, fun _ => 0, ∅, empty_subset _, by omega, fun f hf => by simp at hf⟩
  obtain ⟨c, d, F, hFG_good, hgood_le, hF_spec⟩ := hgood_exists
  exact ⟨c, d, F, hFG_good.trans (filter_subset _ _), by omega, hF_spec⟩

open Finset EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R4 (four_points line_through)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R2.H1 := by
  intro W B M₀ M₁ A dis carriers cover rich
  let E (L : AffineSubspace ℝ ℝ²) := W.filter (fun p => p ∈ L)
  let U := A.biUnion E
  have sub : U ⊆ W := biUnion_subset.2 fun _ _ => filter_subset _ _
  have witnesses (p : ℝ²) (hp : p ∈ W) :
      ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, a ≠ b ∧ c ≠ d ∧
      line[ℝ,a,b] ∈ M₀ ∧ line[ℝ,c,d] ∈ M₁ ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d] := by
    obtain ⟨⟨L,hL,hpL⟩,M,hM,hpM⟩ := cover p hp
    obtain ⟨a,ha,b,hb,hab,rfl⟩ := (carriers L (mem_union_left _ hL)).1
    obtain ⟨c,hc,d,hd,hcd,rfl⟩ := (carriers M (mem_union_right _ hM)).1
    exact ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,hL,hM,hpL,hpM⟩
  choose a ha b hb c hc d hd hab hcd hL hM h₀ h₁ using witnesses
  let S (p : ℝ²) : Finset ℝ² := if h : p ∈ W then {a p h,b p h,c p h,d p h} else ∅
  have endpoints (p : ℝ²) (hp : p ∈ W) :
      S p = {a p hp,b p hp,c p hp,d p hp} := dif_pos hp
  have Ssub (p : ℝ²) (hp : p ∈ W) : S p ⊆ B := by
    rw [endpoints p hp]
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ha p hp
    · exact hb p hp
    · exact hc p hp
    · exact hd p hp
  have scarce (x : ℝ²) : (U.filter (fun p => x ∈ S p)).card ≤ 2 * B.card := by
    let hits (y : ℝ²) := if line[ℝ,x,y] ∈ M₀ ∪ M₁ then E (line[ℝ,x,y]) else ∅
    have hcarr (y) : (hits y).card ≤ 2 := by
      dsimp only [hits]; split
      next h => exact (carriers _ h).2
      next => simp
    have supp : U.filter (fun p => x ∈ S p) ⊆ B.biUnion hits := by
      intro p hp
      obtain ⟨hpU,hx⟩ := mem_filter.1 hp
      have hpW := sub hpU
      have use {v w : ℝ²} (hw : w ∈ B) (hC : line[ℝ,v,w] ∈ M₀ ∪ M₁)
          (hpC : p ∈ line[ℝ,v,w]) (hv : x = v) : p ∈ B.biUnion hits := by
        subst v
        exact mem_biUnion.2 ⟨w,hw,by dsimp only [hits]; rw [if_pos hC]; exact mem_filter.2 ⟨hpW,hpC⟩⟩
      rw [endpoints p hpW] at hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with e|e|e|e
      · exact use (hb p hpW) (mem_union_left _ (hL p hpW)) (h₀ p hpW) e
      · apply use (ha p hpW) _ _ e
        · rw [AffineSubspace.affineSpan_pair_comm]; exact mem_union_left _ (hL p hpW)
        · rw [AffineSubspace.affineSpan_pair_comm]; exact h₀ p hpW
      · exact use (hd p hpW) (mem_union_right _ (hM p hpW)) (h₁ p hpW) e
      · apply use (hc p hpW) _ _ e
        · rw [AffineSubspace.affineSpan_pair_comm]; exact mem_union_right _ (hM p hpW)
        · rw [AffineSubspace.affineSpan_pair_comm]; exact h₁ p hpW
    calc _ ≤ (B.biUnion hits).card := card_le_card supp
      _ ≤ B.card * 2 := card_biUnion_le_card_mul B hits 2 (fun y _ => hcarr y)
      _ = _ := Nat.mul_comm _ _
  obtain ⟨color,role,T,hTA,hsize,spec⟩ := AnchorSeparation.separate ℝ² _ W B W A E S (by
    intro L h
    have eq : E L ∩ W = E L := inter_eq_left.2 (filter_subset _ _)
    exact ⟨filter_subset _ _,four_points (rich L h),by rw [eq,four_points (rich L h)]; decide⟩) (by
    intro L hL' M hM' ne p hp q hq hp' hq'
    by_contra pq
    exact ne ((line_through (rich L hL') (mem_filter.1 hp).2 (mem_filter.1 hq).2 pq).symm.trans
      (line_through (rich M hM') (mem_filter.1 hp').2 (mem_filter.1 hq').2 pq))) (by
    intro p hpU
    have hp := sub hpU
    refine ⟨?_,Ssub p hp,?_⟩
    · rw [endpoints p hp]; exact insert_nonempty _ _
    · rw [endpoints p hp]
      have hcard (v w y z : ℝ²) : ({v,w,y,z} : Finset ℝ²).card ≤ 4 := by
        calc _ ≤ ({w,y,z} : Finset ℝ²).card + 1 := card_insert_le _ _
          _ ≤ (({y,z} : Finset ℝ²).card + 1) + 1 := by gcongr; exact card_insert_le _ _
          _ ≤ _ := by have hh := card_le_two (a := y) (b := z); omega
      exact hcard _ _ _ _) (fun x _ => scarce x)
  let C (i : Fin 4) := B.filter (fun x => color x = i)
  refine ⟨C,fun _ => filter_subset _ _,?_,T,hTA,by simpa only [Nat.mul_right_comm 8 W.card B.card] using hsize,?_⟩
  · intro i j h
    exact disjoint_left.2 fun _ hi hj => h ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hj).2)
  · intro L hl
    choose p hp hroles _hMarked hs using spec L hl
    have inj : Function.Injective p := fun i j e => (hroles i).symm.trans ((congrArg role e).trans (hroles j))
    refine ⟨p,inj,?_⟩
    intro i
    obtain ⟨hw,hi⟩ := mem_filter.1 (hp i)
    have member (x) (hx : x ∈ S (p i)) : x ∈ C i := mem_filter.2 ⟨Ssub _ hw hx,hs i x hx⟩
    have ne : line[ℝ,a (p i) hw,b (p i) hw] ≠ line[ℝ,c (p i) hw,d (p i) hw] :=
      fun e => disjoint_left.1 dis (hL _ hw) (e ▸ hM _ hw)
    refine ⟨hw,hi,a _ hw,member _ ?_,b _ hw,member _ ?_,c _ hw,member _ ?_,d _ hw,member _ ?_,
      hab _ hw,hcd _ hw,ne,h₀ _ hw,h₁ _ hw⟩ <;> simp [endpoints _ hw]
