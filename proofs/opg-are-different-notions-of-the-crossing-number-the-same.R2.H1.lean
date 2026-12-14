import OMAReductions.R_opg_are_different_notions_of_the_crossing_number_the_same_R2

-- Proof of step H1 of opg-are-different-notions-of-the-crossing-number-the-same.R2
-- Credit: @bigdegenenergy

namespace OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R2_H1

open OMA.S_opg_are_different_notions_of_the_crossing_number_the_same
open Set

section CrossingComparison

variable {V : Type} {G : SimpleGraph V}

private def proj : Sym2 V × Sym2 V × P → Sym2 V × Sym2 V :=
  fun p => (p.1, p.2.1)

private lemma crossingPairs_eq_image (D : Drawing G) :
    proj '' D.crossings = D.crossingPairs := by
  ext ⟨e₁, e₂⟩
  simp only [proj, Set.mem_image, Drawing.crossings, Drawing.crossingPairs, Set.mem_ofPred_eq,
    Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, x, ⟨ha, hb, hab, hx⟩, rfl, rfl⟩
    exact ⟨ha, hb, hab, ⟨x, hx⟩⟩
  · rintro ⟨he₁, he₂, hne, ⟨x, hx⟩⟩
    exact ⟨e₁, e₂, x, ⟨he₁, he₂, hne, hx⟩, rfl, rfl⟩

private lemma crossingPairs_ncard_le (D : Drawing G) (hD : D.Good) :
    D.crossingPairs.ncard ≤ D.crossings.ncard := by
  rw [← crossingPairs_eq_image D]
  exact Set.ncard_image_le hD

private lemma pcr_le_cr (V : Type) (G : SimpleGraph V) : pcr G ≤ cr G := by
  let S_cr : Set ℕ := {n | ∃ D : Drawing G, D.Good ∧ n = D.crossings.ncard / 2}
  let S_pcr : Set ℕ := {n | ∃ D : Drawing G, D.Good ∧ n = D.crossingPairs.ncard / 2}
  change sInf S_pcr ≤ sInf S_cr
  by_cases hne : S_cr.Nonempty
  · have hmem : sInf S_cr ∈ S_cr := Nat.sInf_mem hne
    rcases hmem with ⟨D, hD, heq⟩
    have hp : D.crossingPairs.ncard / 2 ∈ S_pcr := ⟨D, hD, rfl⟩
    calc
      sInf S_pcr ≤ D.crossingPairs.ncard / 2 := Nat.sInf_le hp
      _ ≤ D.crossings.ncard / 2 := Nat.div_le_div_right (crossingPairs_ncard_le D hD)
      _ = sInf S_cr := heq.symm
  · have hS_cr : S_cr = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hS_pcr : S_pcr = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro n ⟨D, hD, _⟩
      have : D.crossings.ncard / 2 ∈ S_cr := ⟨D, hD, rfl⟩
      rw [hS_cr] at this
      exact this
    rw [hS_cr, hS_pcr]

private lemma cr_eq_zero_of_pcr_eq_zero (V : Type) (G : SimpleGraph V) (hp : pcr G = 0) :
    cr G = 0 := by
  let S_cr : Set ℕ := {n | ∃ D : Drawing G, D.Good ∧ n = D.crossings.ncard / 2}
  let S_pcr : Set ℕ := {n | ∃ D : Drawing G, D.Good ∧ n = D.crossingPairs.ncard / 2}
  change sInf S_pcr = 0 at hp
  change sInf S_cr = 0
  by_cases hne : S_pcr.Nonempty
  · have hmem : 0 ∈ S_pcr := by
      rw [← hp]
      exact Nat.sInf_mem hne
    rcases hmem with ⟨D, hD, hcard⟩
    have hle1 : D.crossingPairs.ncard ≤ 1 := by omega
    have hempty_pairs : D.crossingPairs = ∅ := by
      by_contra hnon
      obtain ⟨⟨e₁, e₂⟩, h12⟩ := Set.nonempty_iff_ne_empty.mpr hnon
      have h12' := h12
      simp only [Drawing.crossingPairs, Set.mem_ofPred_eq] at h12'
      rcases h12' with ⟨he₁, he₂, hne_e, x, hx1, hx2⟩
      have h21 : (e₂, e₁) ∈ D.crossingPairs :=
        ⟨he₂, he₁, hne_e.symm, ⟨x, hx2, hx1⟩⟩
      have hpair_ne : (e₁, e₂) ≠ (e₂, e₁) := fun h =>
        hne_e (Prod.mk.inj h).1
      have hsub : ({(e₁, e₂), (e₂, e₁)} : Set (Sym2 V × Sym2 V)) ⊆ D.crossingPairs := by
        intro p hp_mem
        rcases hp_mem with rfl | rfl <;> assumption
      have hfin : D.crossingPairs.Finite := by
        rw [← crossingPairs_eq_image D]
        exact hD.image _
      have hle_card : ({(e₁, e₂), (e₂, e₁)} : Set (Sym2 V × Sym2 V)).ncard ≤
          D.crossingPairs.ncard := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_pair hpair_ne] at hle_card
      omega
    have hempty_cr : D.crossings = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro q hq
      have hmem_im : proj q ∈ proj '' D.crossings := ⟨q, hq, rfl⟩
      rw [crossingPairs_eq_image D, hempty_pairs] at hmem_im
      exact hmem_im
    have h0 : 0 ∈ S_cr := ⟨D, hD, by rw [hempty_cr]; simp⟩
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
  · have hS_pcr : S_pcr = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hS_cr : S_cr = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro n ⟨D, hD, _⟩
      have : D.crossingPairs.ncard / 2 ∈ S_pcr := ⟨D, hD, rfl⟩
      rw [hS_pcr] at this
      exact this
    rw [hS_cr, Nat.sInf_empty]

private lemma cr_eq_pcr_of_cr_le_one (V : Type) (G : SimpleGraph V) (h : cr G ≤ 1) :
    cr G = pcr G := by
  have hp_le := pcr_le_cr V G
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · omega
  · have hp_ne : pcr G ≠ 0 := by
      intro hp0
      have := cr_eq_zero_of_pcr_eq_zero V G hp0
      omega
    omega

end CrossingComparison

section SmallGraphs

private def ptsZ : Fin 5 → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (5, 0)
  | 2 => (2, 5)
  | 3 => (2, 2)
  | 4 => (3, 1)

private noncomputable def pts (i : Fin 5) : P :=
  WithLp.toLp 2 ![((ptsZ i).1 : ℝ), ((ptsZ i).2 : ℝ)]

private lemma pts_coord0 (i : Fin 5) : (pts i) 0 = ((ptsZ i).1 : ℝ) := by
  simp [pts, PiLp.toLp_apply]

private lemma pts_coord1 (i : Fin 5) : (pts i) 1 = ((ptsZ i).2 : ℝ) := by
  simp [pts, PiLp.toLp_apply]

private def crossZ (a b c : Fin 5) : ℤ :=
  ((ptsZ b).1 - (ptsZ a).1) * ((ptsZ c).2 - (ptsZ a).2) -
  ((ptsZ b).2 - (ptsZ a).2) * ((ptsZ c).1 - (ptsZ a).1)

private def detZ (a b c d : Fin 5) : ℤ :=
  ((ptsZ b).1 - (ptsZ a).1) * ((ptsZ d).2 - (ptsZ c).2) -
  ((ptsZ b).2 - (ptsZ a).2) * ((ptsZ d).1 - (ptsZ c).1)

private def num1Z (a _b c d : Fin 5) : ℤ :=
  ((ptsZ c).1 - (ptsZ a).1) * ((ptsZ d).2 - (ptsZ c).2) -
  ((ptsZ c).2 - (ptsZ a).2) * ((ptsZ d).1 - (ptsZ c).1)

private def num2Z (a b c _d : Fin 5) : ℤ :=
  ((ptsZ c).1 - (ptsZ a).1) * ((ptsZ b).2 - (ptsZ a).2) -
  ((ptsZ c).2 - (ptsZ a).2) * ((ptsZ b).1 - (ptsZ a).1)

private lemma ptsZ_inj : ∀ a b : Fin 5, a ≠ b → ptsZ a ≠ ptsZ b := by
  decide

private lemma crossZ_ne_zero :
    ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → crossZ a b c ≠ 0 := by
  decide

private lemma seg_cross_decide :
    ∀ a b c d : Fin 5, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      detZ a b c d ≠ 0 ∧
      (((0 < detZ a b c d ∧ 0 < num1Z a b c d ∧ num1Z a b c d < detZ a b c d ∧
          0 < num2Z a b c d ∧ num2Z a b c d < detZ a b c d) ∨
        (detZ a b c d < 0 ∧ detZ a b c d < num1Z a b c d ∧ num1Z a b c d < 0 ∧
          detZ a b c d < num2Z a b c d ∧ num2Z a b c d < 0)) →
        ((((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧ ((c = 2 ∧ d = 4) ∨ (c = 4 ∧ d = 2))) ∨
         (((a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2)) ∧ ((c = 1 ∧ d = 3) ∨ (c = 3 ∧ d = 1)))) ∧
        (10 * ((ptsZ a).1 * detZ a b c d + num1Z a b c d * ((ptsZ b).1 - (ptsZ a).1)) =
          29 * detZ a b c d) ∧
        (10 * ((ptsZ a).2 * detZ a b c d + num1Z a b c d * ((ptsZ b).2 - (ptsZ a).2)) =
          14 * detZ a b c d)) := by
  decide

private lemma pts_inj : Function.Injective pts := by
  intro a b h
  by_contra hne
  have h0 : (pts a) 0 = (pts b) 0 := congrArg (fun p : P => p 0) h
  have h1 : (pts a) 1 = (pts b) 1 := congrArg (fun p : P => p 1) h
  rw [pts_coord0, pts_coord0] at h0
  rw [pts_coord1, pts_coord1] at h1
  have hz1 : (ptsZ a).1 = (ptsZ b).1 := Int.cast_injective h0
  have hz2 : (ptsZ a).2 = (ptsZ b).2 := Int.cast_injective h1
  exact ptsZ_inj a b hne (Prod.ext hz1 hz2)

private lemma no_three_collinear {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 0)
    (heq : (1 - s₁) • pts a + s₁ • pts b = (1 - s₂) • pts a + s₂ • pts c) : False := by
  have h0 : ((1 - s₁) • pts a + s₁ • pts b) 0 = ((1 - s₂) • pts a + s₂ • pts c) 0 :=
    congrArg (fun p : P => p 0) heq
  have h1 : ((1 - s₁) • pts a + s₁ • pts b) 1 = ((1 - s₂) • pts a + s₂ • pts c) 1 :=
    congrArg (fun p : P => p 1) heq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pts_coord0, pts_coord1] at h0 h1
  have hmul : s₁ * (crossZ a b c : ℝ) = 0 := by
    push_cast [crossZ]
    linear_combination ((ptsZ c).2 - (ptsZ a).2 : ℝ) * h0 -
      ((ptsZ c).1 - (ptsZ a).1 : ℝ) * h1
  rcases mul_eq_zero.mp hmul with hs | hc
  · exact hs₁ hs
  · exact (Int.cast_ne_zero.mpr (crossZ_ne_zero a b c hab hac hbc)) hc

private lemma seg_inj {a b : Fin 5} (hab : a ≠ b) :
    Function.Injective (Path.segment (pts a) (pts b)) := by
  intro t₁ t₂ h
  have hline : AffineMap.lineMap (pts a) (pts b) (t₁ : ℝ) =
      AffineMap.lineMap (pts a) (pts b) (t₂ : ℝ) := by
    simpa [Path.segment_apply] using h
  have hsub : ((t₁ : ℝ) - (t₂ : ℝ)) • (pts b - pts a) = 0 := by
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at hline
    have : (pts b - pts a) = pts b - pts a := rfl
    rw [sub_smul]
    calc
      (t₁ : ℝ) • (pts b - pts a) - (t₂ : ℝ) • (pts b - pts a)
          = ((1 - (t₁ : ℝ)) • pts a + (t₁ : ℝ) • pts b) -
            ((1 - (t₂ : ℝ)) • pts a + (t₂ : ℝ) • pts b) := by module
      _ = 0 := sub_eq_zero.mpr hline
  rcases smul_eq_zero.mp hsub with ht | hp
  · exact Subtype.ext (sub_eq_zero.mp ht)
  · exact absurd (pts_inj (sub_eq_zero.mp hp).symm) hab

private noncomputable def x0 : P := WithLp.toLp 2 ![(29 / 10 : ℝ), (7 / 5 : ℝ)]

private lemma cr_le_one_of_card_le_five (V : Type) [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 5) : cr G ≤ 1 := by
  have hle : Fintype.card V ≤ Fintype.card (Fin 5) := by simpa using hcard
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
  let D : Drawing G := {
    pos := fun v => pts (f v)
    pos_inj := pts_inj.comp f.injective
    arc := fun d => Path.segment (pts (f d.fst)) (pts (f d.snd))
    arc_inj := fun d => seg_inj (f.injective.ne d.adj.ne)
    arc_symm := fun d => by
      apply Path.ext
      funext t
      change (Path.segment (pts (f d.snd)) (pts (f d.fst))) t =
        (Path.segment (pts (f d.fst)) (pts (f d.snd))) (unitInterval.symm t)
      simp only [Path.segment_apply, AffineMap.lineMap_apply_module, unitInterval.coe_symm_eq]
      module
    arc_avoids := fun d t ht ⟨v, hv⟩ => by
      simp only [Path.segment_apply, AffineMap.lineMap_apply_module] at hv
      have ht0 : (0 : ℝ) < t := ht.1
      have ht1 : (t : ℝ) < 1 := ht.2
      by_cases hv1 : v = d.fst
      · rw [hv1] at hv
        have h' : (t : ℝ) • (pts (f d.snd) - pts (f d.fst)) = 0 := by
          calc
            (t : ℝ) • (pts (f d.snd) - pts (f d.fst))
                = ((1 - (t : ℝ)) • pts (f d.fst) + (t : ℝ) • pts (f d.snd)) - pts (f d.fst) := by
                    module
            _ = 0 := sub_eq_zero.mpr hv.symm
        rcases smul_eq_zero.mp h' with ht_zero | hp
        · linarith
        · exact (f.injective.ne d.adj.ne.symm) (pts_inj (sub_eq_zero.mp hp))
      · by_cases hv2 : v = d.snd
        · rw [hv2] at hv
          have h' : (1 - (t : ℝ)) • (pts (f d.fst) - pts (f d.snd)) = 0 := by
            calc
              (1 - (t : ℝ)) • (pts (f d.fst) - pts (f d.snd))
                  = ((1 - (t : ℝ)) • pts (f d.fst) + (t : ℝ) • pts (f d.snd)) - pts (f d.snd) := by
                      module
              _ = 0 := sub_eq_zero.mpr hv.symm
          rcases smul_eq_zero.mp h' with ht_zero | hp
          · linarith
          · exact (f.injective.ne d.adj.ne) (pts_inj (sub_eq_zero.mp hp))
        · have heq : (1 - (t : ℝ)) • pts (f d.fst) + (t : ℝ) • pts (f d.snd) =
              (1 - (1 : ℝ)) • pts (f d.fst) + (1 : ℝ) • pts (f v) := by
            simpa using hv.symm
          exact no_three_collinear (f.injective.ne d.adj.ne) (f.injective.ne (Ne.symm hv1))
            (f.injective.ne (Ne.symm hv2)) (ne_of_gt ht0) heq
  }
  have hcross_sub : ∀ q ∈ D.crossings,
      ((Sym2.map f q.1 = s(1, 3) ∧ Sym2.map f q.2.1 = s(2, 4)) ∨
       (Sym2.map f q.1 = s(2, 4) ∧ Sym2.map f q.2.1 = s(1, 3))) ∧ q.2.2 = x0 := by
    rintro ⟨e₁, e₂, x⟩ ⟨he₁, he₂, hne, hx1, hx2⟩
    simp only [Drawing.inner, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq] at hx1 hx2
    rcases hx1 with ⟨d₁, hd₁, t₁, ht₁, rfl⟩
    rcases hx2 with ⟨d₂, hd₂, t₂, ht₂, hxt⟩
    have hline : (1 - (t₁ : ℝ)) • pts (f d₁.fst) + (t₁ : ℝ) • pts (f d₁.snd) =
        (1 - (t₂ : ℝ)) • pts (f d₂.fst) + (t₂ : ℝ) • pts (f d₂.snd) := by
      simpa [D, Path.segment_apply, AffineMap.lineMap_apply_module] using hxt.symm
    let a := f d₁.fst
    let b := f d₁.snd
    let c := f d₂.fst
    let d := f d₂.snd
    change (1 - (t₁ : ℝ)) • pts a + (t₁ : ℝ) • pts b =
        (1 - (t₂ : ℝ)) • pts c + (t₂ : ℝ) • pts d at hline
    have hab : a ≠ b := f.injective.ne d₁.adj.ne
    have hcd : c ≠ d := f.injective.ne d₂.adj.ne
    have hed : s(a, b) ≠ s(c, d) := by
      intro h
      apply hne
      rw [← hd₁, ← hd₂]
      exact Sym2.map.injective f.injective h
    have hac : a ≠ c := by
      intro h
      rw [← h] at hline
      have hbd : b ≠ d := by
        intro hbd'
        apply hed
        rw [h, hbd']
      exact no_three_collinear hab (fun h' => hcd (h.symm.trans h')) hbd
        (ne_of_gt ht₁.1) hline
    have had : a ≠ d := by
      intro h
      have hline' : (1 - (t₁ : ℝ)) • pts a + (t₁ : ℝ) • pts b =
          (1 - (1 - (t₂ : ℝ))) • pts d + (1 - (t₂ : ℝ)) • pts c := by
        convert hline using 1
        module
      rw [← h] at hline'
      have hbc : b ≠ c := by
        intro hbc'
        apply hed
        rw [h, hbc', Sym2.eq_swap]
      exact no_three_collinear hab (fun h' => hcd (h.symm.trans h').symm) hbc
        (ne_of_gt ht₁.1) hline'
    have hbc : b ≠ c := by
      intro h
      have hline' : (1 - (1 - (t₁ : ℝ))) • pts b + (1 - (t₁ : ℝ)) • pts a =
          (1 - (t₂ : ℝ)) • pts c + (t₂ : ℝ) • pts d := by
        convert hline using 1
        module
      rw [← h] at hline'
      exact no_three_collinear hab.symm (fun h' => hcd (h.symm.trans h')) had
        (sub_ne_zero.mpr (ne_of_gt ht₁.2)) hline'
    have hbd : b ≠ d := by
      intro h
      have hline' : (1 - (1 - (t₁ : ℝ))) • pts b + (1 - (t₁ : ℝ)) • pts a =
          (1 - (1 - (t₂ : ℝ))) • pts d + (1 - (t₂ : ℝ)) • pts c := by
        convert hline using 1 <;> module
      rw [← h] at hline'
      exact no_three_collinear hab.symm (fun h' => hcd (h.symm.trans h').symm) hac
        (sub_ne_zero.mpr (ne_of_gt ht₁.2)) hline'
    obtain ⟨hdet_ne, hdec⟩ := seg_cross_decide a b c d hab hac had hbc hbd hcd
    have h0 : ((1 - (t₁ : ℝ)) • pts a + (t₁ : ℝ) • pts b) 0 =
        ((1 - (t₂ : ℝ)) • pts c + (t₂ : ℝ) • pts d) 0 :=
      congrArg (fun p : P => p 0) hline
    have h1 : ((1 - (t₁ : ℝ)) • pts a + (t₁ : ℝ) • pts b) 1 =
        ((1 - (t₂ : ℝ)) • pts c + (t₂ : ℝ) • pts d) 1 :=
      congrArg (fun p : P => p 1) hline
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pts_coord0, pts_coord1] at h0 h1
    have ht1_eq : (t₁ : ℝ) * (detZ a b c d : ℝ) = (num1Z a b c d : ℝ) := by
      push_cast [detZ, num1Z]
      linear_combination ((ptsZ d).2 - (ptsZ c).2 : ℝ) * h0 -
        ((ptsZ d).1 - (ptsZ c).1 : ℝ) * h1
    have ht2_eq : (t₂ : ℝ) * (detZ a b c d : ℝ) = (num2Z a b c d : ℝ) := by
      push_cast [detZ, num2Z]
      linear_combination ((ptsZ b).2 - (ptsZ a).2 : ℝ) * h0 -
        ((ptsZ b).1 - (ptsZ a).1 : ℝ) * h1
    have hbounds : (0 < detZ a b c d ∧ 0 < num1Z a b c d ∧ num1Z a b c d < detZ a b c d ∧
        0 < num2Z a b c d ∧ num2Z a b c d < detZ a b c d) ∨
        (detZ a b c d < 0 ∧ detZ a b c d < num1Z a b c d ∧ num1Z a b c d < 0 ∧
          detZ a b c d < num2Z a b c d ∧ num2Z a b c d < 0) := by
      rcases lt_or_gt_of_ne hdet_ne with hdet_neg | hdet_pos
      · right
        have hdetR : (detZ a b c d : ℝ) < 0 := Int.cast_lt_zero.mpr hdet_neg
        have hn1_lt : (num1Z a b c d : ℝ) < 0 := by
          rw [← ht1_eq]; exact mul_neg_of_pos_of_neg ht₁.1 hdetR
        have hn1_gt : (detZ a b c d : ℝ) < (num1Z a b c d : ℝ) := by
          rw [← ht1_eq]; nlinarith [ht₁.2]
        have hn2_lt : (num2Z a b c d : ℝ) < 0 := by
          rw [← ht2_eq]; exact mul_neg_of_pos_of_neg ht₂.1 hdetR
        have hn2_gt : (detZ a b c d : ℝ) < (num2Z a b c d : ℝ) := by
          rw [← ht2_eq]; nlinarith [ht₂.2]
        exact ⟨hdet_neg, by exact_mod_cast hn1_gt, by exact_mod_cast hn1_lt,
          by exact_mod_cast hn2_gt, by exact_mod_cast hn2_lt⟩
      · left
        have hdetR : (0 : ℝ) < (detZ a b c d : ℝ) := Int.cast_pos.mpr hdet_pos
        have hn1_gt : (0 : ℝ) < (num1Z a b c d : ℝ) := by
          rw [← ht1_eq]; exact mul_pos ht₁.1 hdetR
        have hn1_lt : (num1Z a b c d : ℝ) < (detZ a b c d : ℝ) := by
          rw [← ht1_eq]; nlinarith [ht₁.2]
        have hn2_gt : (0 : ℝ) < (num2Z a b c d : ℝ) := by
          rw [← ht2_eq]; exact mul_pos ht₂.1 hdetR
        have hn2_lt : (num2Z a b c d : ℝ) < (detZ a b c d : ℝ) := by
          rw [← ht2_eq]; nlinarith [ht₂.2]
        exact ⟨hdet_pos, by exact_mod_cast hn1_gt, by exact_mod_cast hn1_lt,
          by exact_mod_cast hn2_gt, by exact_mod_cast hn2_lt⟩
    obtain ⟨hcases, hx0_int, hx1_int⟩ := hdec hbounds
    refine ⟨?_, ?_⟩
    · have hm1 : Sym2.map f e₁ = s(a, b) := by
        rw [← hd₁]; rfl
      have hm2 : Sym2.map f e₂ = s(c, d) := by
        rw [← hd₂]; rfl
      rw [hm1, hm2]
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        constructor
        · rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
          exact Sym2.eq_swap
        · rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> rw [hc, hd]
          exact Sym2.eq_swap
      · right
        constructor
        · rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
          exact Sym2.eq_swap
        · rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> rw [hc, hd]
          exact Sym2.eq_swap
    · have hdetR : (detZ a b c d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdet_ne
      have hx0_real : (10 : ℝ) * ((ptsZ a).1 * (detZ a b c d : ℝ) +
          (num1Z a b c d : ℝ) * ((ptsZ b).1 - (ptsZ a).1)) = 29 * (detZ a b c d : ℝ) := by
        exact_mod_cast hx0_int
      have hx1_real : (10 : ℝ) * ((ptsZ a).2 * (detZ a b c d : ℝ) +
          (num1Z a b c d : ℝ) * ((ptsZ b).2 - (ptsZ a).2)) = 14 * (detZ a b c d : ℝ) := by
        exact_mod_cast hx1_int
      have hc0 : (D.arc d₁ t₁) 0 = x0 0 := by
        have hstep : (D.arc d₁ t₁) 0 * (detZ a b c d : ℝ) = x0 0 * (detZ a b c d : ℝ) := by
          have hd1_0 : (D.arc d₁ t₁) 0 = (ptsZ a).1 + (t₁ : ℝ) * ((ptsZ b).1 - (ptsZ a).1) := by
            simp only [D, Path.segment_apply, AffineMap.lineMap_apply_module, PiLp.add_apply,
              PiLp.smul_apply, smul_eq_mul, pts_coord0]
            ring
          have hx0_0 : x0 0 = 29 / 10 := by simp [x0, PiLp.toLp_apply]
          rw [hd1_0, hx0_0]
          linear_combination ((ptsZ b).1 - (ptsZ a).1 : ℝ) * ht1_eq + hx0_real / 10
        exact mul_right_cancel₀ hdetR hstep
      have hc1 : (D.arc d₁ t₁) 1 = x0 1 := by
        have hstep : (D.arc d₁ t₁) 1 * (detZ a b c d : ℝ) = x0 1 * (detZ a b c d : ℝ) := by
          have hd1_1 : (D.arc d₁ t₁) 1 = (ptsZ a).2 + (t₁ : ℝ) * ((ptsZ b).2 - (ptsZ a).2) := by
            simp only [D, Path.segment_apply, AffineMap.lineMap_apply_module, PiLp.add_apply,
              PiLp.smul_apply, smul_eq_mul, pts_coord1]
            ring
          have hx0_1 : x0 1 = 7 / 5 := by simp [x0, PiLp.toLp_apply]
          rw [hd1_1, hx0_1]
          linear_combination ((ptsZ b).2 - (ptsZ a).2 : ℝ) * ht1_eq + hx1_real / 10
        exact mul_right_cancel₀ hdetR hstep
      ext i
      fin_cases i <;> assumption
  let g : Sym2 V × Sym2 V × P → Sym2 (Fin 5) × Sym2 (Fin 5) :=
    fun q => (Sym2.map f q.1, Sym2.map f q.2.1)
  have hg_inj : Set.InjOn g D.crossings := by
    rintro ⟨a₁, b₁, x₁⟩ h1 ⟨a₂, b₂, x₂⟩ h2 hg
    simp only [g, Prod.mk.injEq] at hg
    have ha : a₁ = a₂ := Sym2.map.injective f.injective hg.1
    have hb : b₁ = b₂ := Sym2.map.injective f.injective hg.2
    have hx : x₁ = x₂ := (hcross_sub _ h1).2.trans (hcross_sub _ h2).2.symm
    exact Prod.ext ha (Prod.ext hb hx)
  have hg_img : g '' D.crossings ⊆
      ({(s(1, 3), s(2, 4)), (s(2, 4), s(1, 3))} : Set (Sym2 (Fin 5) × Sym2 (Fin 5))) := by
    rintro p ⟨q, hq, rfl⟩
    rcases (hcross_sub q hq).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact Prod.ext h1 h2
    · right; exact Prod.ext h1 h2
  have hfin_target :
      ({(s(1, 3), s(2, 4)), (s(2, 4), s(1, 3))} : Set (Sym2 (Fin 5) × Sym2 (Fin 5))).Finite := by
    exact (Set.finite_singleton _).insert _
  have hfin_img : (g '' D.crossings).Finite := hfin_target.subset hg_img
  have hGood : D.Good := Set.Finite.of_finite_image hfin_img hg_inj
  have hncard_le : D.crossings.ncard ≤ 2 := by
    rw [← hg_inj.ncard_image]
    calc
      (g '' D.crossings).ncard
          ≤ ({(s(1, 3), s(2, 4)), (s(2, 4), s(1, 3))} :
              Set (Sym2 (Fin 5) × Sym2 (Fin 5))).ncard :=
            Set.ncard_le_ncard hg_img hfin_target
      _ ≤ 2 := by
          calc
            ({(s(1, 3), s(2, 4)), (s(2, 4), s(1, 3))} :
                Set (Sym2 (Fin 5) × Sym2 (Fin 5))).ncard
                ≤ ({(s(2, 4), s(1, 3))} : Set (Sym2 (Fin 5) × Sym2 (Fin 5))).ncard + 1 :=
              Set.ncard_insert_le _ _
            _ = 2 := by simp
  have hcr_le : cr G ≤ D.crossings.ncard / 2 :=
    Nat.sInf_le ⟨D, hGood, rfl⟩
  omega

end SmallGraphs

end OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R2_H1

theorem OMA.solution : OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R2.H1 := by
  intro V _ G h
  rcases h with hcard | hcr
  · exact OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R2_H1.cr_eq_pcr_of_cr_le_one
      V G (OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R2_H1.cr_le_one_of_card_le_five V G hcard)
  · exact OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R2_H1.cr_eq_pcr_of_cr_le_one V G hcr
