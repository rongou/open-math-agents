import OMAReductions.R_arxiv_1812_06288_R1
import Mathlib

namespace Arxiv1812_06288_H3

open OMA.S_arxiv_1812_06288

/-! ### Part 1: General metric spaces with `2 ≤ |V| ≤ 5` -/

private lemma line_ne_of_mem_not_mem {V : Type*} {L₁ L₂ : Set V} {x : V}
    (h1 : x ∈ L₁) (h2 : x ∉ L₂) : L₁ ≠ L₂ :=
  fun h => h2 (h ▸ h1)

private lemma card_finset_five {α : Type*} [DecidableEq α] (a b c d e : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ({a, b, c, d, e} : Finset α).card = 5 := by
  simp [Finset.card_insert_of_notMem, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]

private lemma card_finset_four {α : Type*} [DecidableEq α] (a b c d : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]

private lemma card_finset_three {α : Type*} [DecidableEq α] (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  simp [Finset.card_insert_of_notMem, hab, hac, hbc]

section SmallCard

variable {V : Type*} [MetricSpace V]

private lemma mem_line_left (x y : V) : x ∈ line x y := by
  left; simp [dist_self]

private lemma mem_line_right (x y : V) : y ∈ line x y := by
  right; right; simp [dist_self]

private lemma mem_line_213 {x y z : V} (h : z ∈ line x y) : z ∈ line y x := by
  simp only [line, Set.mem_ofPred_eq] at h ⊢
  have h1 := dist_comm x y; have h2 := dist_comm x z; have h3 := dist_comm y z
  rcases h with h | h | h
  · right; right; linarith
  · right; left; linarith
  · left; linarith

private lemma line_comm (x y : V) : line x y = line y x := by
  ext z; exact ⟨mem_line_213, mem_line_213⟩

private lemma mem_line_132 {x y z : V} (h : z ∈ line x y) : y ∈ line x z := by
  simp only [line, Set.mem_ofPred_eq] at h ⊢
  have h1 := dist_comm x y; have h2 := dist_comm x z; have h3 := dist_comm y z
  rcases h with h | h | h
  · left; linarith
  · right; right; linarith
  · right; left; linarith

private lemma mem_line_231 {x y z : V} (h : z ∈ line x y) : x ∈ line y z :=
  mem_line_132 (mem_line_213 h)

private lemma mem_line_312 {x y z : V} (h : z ∈ line x y) : y ∈ line z x :=
  mem_line_213 (mem_line_132 h)

private lemma mem_line_321 {x y z : V} (h : z ∈ line x y) : x ∈ line z y :=
  mem_line_213 (mem_line_231 h)

private lemma line_mem_lines {x y : V} (hxy : x ≠ y) : line x y ∈ lines V :=
  ⟨x, y, hxy, rfl⟩

private lemma card_lines_ge_of_finset [Fintype V] (S : Finset (Set V))
    (hS : ∀ L ∈ S, L ∈ lines V) : S.card ≤ (lines V).ncard := by
  have hfin : (lines V).Finite := Set.toFinite _
  have hsub : (S : Set (Set V)) ⊆ lines V := fun L hL => hS L hL
  simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub hfin

private lemma dichotomy_card_2 [Fintype V] (hcard : Fintype.card V = 2) :
    Fintype.card V ≤ (lines V).ncard ∨ ∃ x y : V, x ≠ y ∧ line x y = Set.univ := by
  right
  have e := Fintype.equivFinOfCardEq hcard
  refine ⟨e.symm 0, e.symm 1, e.symm.injective.ne (by decide), ?_⟩
  ext z
  simp only [Set.mem_univ, iff_true]
  have hz := e.symm_apply_apply z
  generalize hk : e z = k at hz
  fin_cases k
  · rw [← hz]; exact mem_line_left _ _
  · rw [← hz]; exact mem_line_right _ _

private lemma dichotomy_card_3 [Fintype V] (hcard : Fintype.card V = 3) :
    Fintype.card V ≤ (lines V).ncard ∨ ∃ x y : V, x ≠ y ∧ line x y = Set.univ := by
  classical
  by_cases hu : ∃ x y : V, x ≠ y ∧ line x y = Set.univ
  · exact Or.inr hu
  left
  rw [hcard]
  obtain ⟨a, b, c, hab, hac, hbc, hcov⟩ :
      ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ z : V, z = a ∨ z = b ∨ z = c := by
    have e := Fintype.equivFinOfCardEq hcard
    refine ⟨e.symm 0, e.symm 1, e.symm 2,
      e.symm.injective.ne (by decide), e.symm.injective.ne (by decide),
      e.symm.injective.ne (by decide), ?_⟩
    intro z
    have hz := e.symm_apply_apply z
    generalize hk : e z = k at hz
    fin_cases k <;> simp [← hz]
  have hnot : c ∉ line a b := by
    intro hc
    apply hu
    refine ⟨a, b, hab, ?_⟩
    ext z
    simp only [Set.mem_univ, iff_true]
    rcases hcov z with hz | hz | hz <;> rw [hz]
    · exact mem_line_left a b
    · exact mem_line_right a b
    · exact hc
  have h1 : line a b ≠ line a c :=
    (line_ne_of_mem_not_mem (mem_line_right a c) hnot).symm
  have h2 : line a b ≠ line b c :=
    (line_ne_of_mem_not_mem (mem_line_right b c) hnot).symm
  have h3 : line a c ≠ line b c :=
    line_ne_of_mem_not_mem (mem_line_left a c) (fun ha => hnot (mem_line_312 ha))
  have hS : ({line a b, line a c, line b c} : Finset (Set V)).card = 3 :=
    card_finset_three _ _ _ h1 h2 h3
  rw [← hS]
  apply card_lines_ge_of_finset
  intro L hL
  simp only [Finset.mem_insert, Finset.mem_singleton] at hL
  rcases hL with rfl | rfl | rfl
  · exact line_mem_lines hab
  · exact line_mem_lines hac
  · exact line_mem_lines hbc

private lemma dichotomy_card_4 [Fintype V] (hcard : Fintype.card V = 4) :
    Fintype.card V ≤ (lines V).ncard ∨ ∃ x y : V, x ≠ y ∧ line x y = Set.univ := by
  classical
  by_cases hu : ∃ x y : V, x ≠ y ∧ line x y = Set.univ
  · exact Or.inr hu
  left
  rw [hcard]
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hcov⟩ :
      ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        ∀ z : V, z = a ∨ z = b ∨ z = c ∨ z = d := by
    have e := Fintype.equivFinOfCardEq hcard
    refine ⟨e.symm 0, e.symm 1, e.symm 2, e.symm 3,
      e.symm.injective.ne (by decide), e.symm.injective.ne (by decide),
      e.symm.injective.ne (by decide), e.symm.injective.ne (by decide),
      e.symm.injective.ne (by decide), e.symm.injective.ne (by decide), ?_⟩
    intro z
    have hz := e.symm_apply_apply z
    generalize hk : e z = k at hz
    fin_cases k <;> simp [← hz]
  have hcol_case : ∀ x y z w : V,
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      (∀ u : V, u = x ∨ u = y ∨ u = z ∨ u = w) →
      z ∈ line x y → 4 ≤ (lines V).ncard := by
    intro x y z w hxy hxz hxw hyz hyw hzw hcov' hxyz
    have hnot_xyw : w ∉ line x y := by
      intro hw; apply hu; refine ⟨x, y, hxy, ?_⟩; ext u; simp only [Set.mem_univ, iff_true]
      rcases hcov' u with h | h | h | h <;> rw [h]
      · exact mem_line_left x y
      · exact mem_line_right x y
      · exact hxyz
      · exact hw
    have hnot_xzw : w ∉ line x z := by
      intro hw; apply hu; refine ⟨x, z, hxz, ?_⟩; ext u; simp only [Set.mem_univ, iff_true]
      rcases hcov' u with h | h | h | h <;> rw [h]
      · exact mem_line_left x z
      · exact mem_line_132 hxyz
      · exact mem_line_right x z
      · exact hw
    have hnot_yzw : w ∉ line y z := by
      intro hw; apply hu; refine ⟨y, z, hyz, ?_⟩; ext u; simp only [Set.mem_univ, iff_true]
      rcases hcov' u with h | h | h | h <;> rw [h]
      · exact mem_line_231 hxyz
      · exact mem_line_left y z
      · exact mem_line_right y z
      · exact hw
    have hS : ({line x y, line x w, line y w, line z w} : Finset (Set V)).card = 4 := by
      apply card_finset_four
      · exact (line_ne_of_mem_not_mem (mem_line_right x w) hnot_xyw).symm
      · exact (line_ne_of_mem_not_mem (mem_line_right y w) hnot_xyw).symm
      · exact (line_ne_of_mem_not_mem (mem_line_right z w) hnot_xyw).symm
      · exact line_ne_of_mem_not_mem (mem_line_left x w) (fun hx => hnot_xyw (mem_line_312 hx))
      · exact line_ne_of_mem_not_mem (mem_line_left x w) (fun hx => hnot_xzw (mem_line_312 hx))
      · exact line_ne_of_mem_not_mem (mem_line_left y w) (fun hy => hnot_yzw (mem_line_312 hy))
    rw [← hS]
    apply card_lines_ge_of_finset
    intro L hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl | rfl
    · exact line_mem_lines hxy
    · exact line_mem_lines hxw
    · exact line_mem_lines hyw
    · exact line_mem_lines hzw
  by_cases h1 : c ∈ line a b
  · exact hcol_case a b c d hab hac had hbc hbd hcd hcov h1
  by_cases h2 : d ∈ line a b
  · exact hcol_case a b d c hab had hac hbd hbc hcd.symm
      (by intro u; rcases hcov u with h | h | h | h <;> simp [h]) h2
  by_cases h3 : d ∈ line a c
  · exact hcol_case a c d b hac had hab hcd hbc.symm hbd.symm
      (by intro u; rcases hcov u with h | h | h | h <;> simp [h]) h3
  by_cases h4 : d ∈ line b c
  · exact hcol_case b c d a hbc hbd hab.symm hcd hac.symm had.symm
      (by intro u; rcases hcov u with h | h | h | h <;> simp [h]) h4
  have hS : ({line a b, line a c, line a d, line b c} : Finset (Set V)).card = 4 := by
    apply card_finset_four
    · exact (line_ne_of_mem_not_mem (mem_line_right a c) h1).symm
    · exact (line_ne_of_mem_not_mem (mem_line_right a d) h2).symm
    · exact (line_ne_of_mem_not_mem (mem_line_right b c) h1).symm
    · exact (line_ne_of_mem_not_mem (mem_line_right a d) h3).symm
    · exact line_ne_of_mem_not_mem (mem_line_left a c) (fun ha => h1 (mem_line_312 ha))
    · exact line_ne_of_mem_not_mem (mem_line_right a d) h4
  rw [← hS]
  apply card_lines_ge_of_finset
  intro L hL
  simp only [Finset.mem_insert, Finset.mem_singleton] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · exact line_mem_lines hab
  · exact line_mem_lines hac
  · exact line_mem_lines had
  · exact line_mem_lines hbc

private lemma dichotomy_card_5 [Fintype V] (hcard : Fintype.card V = 5) :
    Fintype.card V ≤ (lines V).ncard ∨ ∃ x y : V, x ≠ y ∧ line x y = Set.univ := by
  classical
  by_cases hu : ∃ x y : V, x ≠ y ∧ line x y = Set.univ
  · exact Or.inr hu
  left
  rw [hcard]
  have hcase4 : ∀ a b c d e : V,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e →
      b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      (∀ z : V, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e) →
      c ∈ line a b → d ∈ line a b → 5 ≤ (lines V).ncard := by
    intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde hcov hcab hdab
    have hne_ab : e ∉ line a b := by
      intro he; apply hu; refine ⟨a, b, hab, ?_⟩; ext z; simp only [Set.mem_univ, iff_true]
      rcases hcov z with h | h | h | h | h <;> rw [h]
      · exact mem_line_left a b
      · exact mem_line_right a b
      · exact hcab
      · exact hdab
      · exact he
    have hsub1a : ∀ a' b' c' d' : V,
        a' ≠ b' → a' ≠ c' → a' ≠ d' → a' ≠ e →
        b' ≠ c' → b' ≠ d' → b' ≠ e → c' ≠ d' → c' ≠ e → d' ≠ e →
        (∀ z : V, z = a' ∨ z = b' ∨ z = c' ∨ z = d' ∨ z = e) →
        c' ∈ line a' b' → d' ∈ line a' b' → e ∉ line a' b' → e ∈ line a' c' →
        5 ≤ (lines V).ncard := by
      intro a' b' c' d' hab' hac' had' hae' hbc' hbd' hbe' hcd' hce' hde' hcov' hc' hd' hne' hace'
      have hnd_ac : d' ∉ line a' c' := by
        intro hdac; apply hu; refine ⟨a', c', hac', ?_⟩; ext z; simp only [Set.mem_univ, iff_true]
        rcases hcov' z with h | h | h | h | h <;> rw [h]
        · exact mem_line_left a' c'
        · exact mem_line_132 hc'
        · exact mem_line_right a' c'
        · exact hdac
        · exact hace'
      have hc_not_ad : c' ∉ line a' d' := fun h => hnd_ac (mem_line_132 h)
      have hb_not_ae : b' ∉ line a' e := fun h => hne' (mem_line_132 h)
      have ha_not_be : a' ∉ line b' e := fun h => hne' (mem_line_312 h)
      have hb_in_ac : b' ∈ line a' c' := mem_line_132 hc'
      have hb_in_ad : b' ∈ line a' d' := mem_line_132 hd'
      have hS : ({line a' b', line a' c', line a' d', line a' e, line b' e} : Finset (Set V)).card = 5 := by
        apply card_finset_five
        · exact (line_ne_of_mem_not_mem hace' hne').symm
        · exact line_ne_of_mem_not_mem hc' hc_not_ad
        · exact line_ne_of_mem_not_mem (mem_line_right a' b') hb_not_ae
        · exact line_ne_of_mem_not_mem (mem_line_left a' b') ha_not_be
        · exact line_ne_of_mem_not_mem (mem_line_right a' c') hc_not_ad
        · exact line_ne_of_mem_not_mem hb_in_ac hb_not_ae
        · exact line_ne_of_mem_not_mem (mem_line_left a' c') ha_not_be
        · exact line_ne_of_mem_not_mem hb_in_ad hb_not_ae
        · exact line_ne_of_mem_not_mem (mem_line_left a' d') ha_not_be
        · exact line_ne_of_mem_not_mem (mem_line_left a' e) ha_not_be
      rw [← hS]
      apply card_lines_ge_of_finset
      intro L hL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl | rfl | rfl | rfl
      · exact line_mem_lines hab'
      · exact line_mem_lines hac'
      · exact line_mem_lines had'
      · exact line_mem_lines hae'
      · exact line_mem_lines hbe'
    by_cases hace : e ∈ line a c
    · exact hsub1a a b c d hab hac had hae hbc hbd hbe hcd hce hde hcov hcab hdab hne_ab hace
    by_cases hade : e ∈ line a d
    · exact hsub1a a b d c hab had hac hae hbd hbc hbe hcd.symm hde hce
        (by intro z; rcases hcov z with h | h | h | h | h <;> simp [h])
        hdab hcab hne_ab hade
    by_cases hbce : e ∈ line b c
    · exact hsub1a b a c d hab.symm hbc hbd hbe hac had hae hcd hce hde
        (by intro z; rcases hcov z with h | h | h | h | h <;> simp [h])
        (mem_line_213 hcab) (mem_line_213 hdab) (fun h => hne_ab (mem_line_213 h)) hbce
    by_cases hbde : e ∈ line b d
    · exact hsub1a b a d c hab.symm hbd hbc hbe had hac hae hcd.symm hde hce
        (by intro z; rcases hcov z with h | h | h | h | h <;> simp [h])
        (mem_line_213 hdab) (mem_line_213 hcab) (fun h => hne_ab (mem_line_213 h)) hbde
    have hc_not_ae : c ∉ line a e := fun h => hace (mem_line_132 h)
    have ha_not_be : a ∉ line b e := fun h => hne_ab (mem_line_312 h)
    have hc_not_be : c ∉ line b e := fun h => hbce (mem_line_132 h)
    have ha_not_ce : a ∉ line c e := fun h => hace (mem_line_312 h)
    have hb_not_ce : b ∉ line c e := fun h => hbce (mem_line_312 h)
    have ha_not_de : a ∉ line d e := fun h => hade (mem_line_312 h)
    have hb_not_de : b ∉ line d e := fun h => hbde (mem_line_312 h)
    by_cases hcde : e ∈ line c d
    · by_cases hacd : d ∈ line a c
      · have hS : ({line a b, line a e, line b e, line c e, line c d} : Finset (Set V)).card = 5 := by
          apply card_finset_five
          · exact (line_ne_of_mem_not_mem (mem_line_right a e) hne_ab).symm
          · exact (line_ne_of_mem_not_mem (mem_line_right b e) hne_ab).symm
          · exact (line_ne_of_mem_not_mem (mem_line_right c e) hne_ab).symm
          · exact (line_ne_of_mem_not_mem hcde hne_ab).symm
          · exact line_ne_of_mem_not_mem (mem_line_left a e) ha_not_be
          · exact line_ne_of_mem_not_mem (mem_line_left a e) ha_not_ce
          · exact (line_ne_of_mem_not_mem (mem_line_left c d) hc_not_ae).symm
          · exact line_ne_of_mem_not_mem (mem_line_left b e) hb_not_ce
          · exact (line_ne_of_mem_not_mem (mem_line_left c d) hc_not_be).symm
          · exact (line_ne_of_mem_not_mem (mem_line_231 hacd) ha_not_ce).symm
        rw [← hS]
        apply card_lines_ge_of_finset
        intro L hL; simp only [Finset.mem_insert, Finset.mem_singleton] at hL
        rcases hL with rfl | rfl | rfl | rfl | rfl
        · exact line_mem_lines hab
        · exact line_mem_lines hae
        · exact line_mem_lines hbe
        · exact line_mem_lines hce
        · exact line_mem_lines hcd
      · by_cases hbcd : d ∈ line b c
        · have hS : ({line a b, line a e, line b e, line c e, line c d} : Finset (Set V)).card = 5 := by
            apply card_finset_five
            · exact (line_ne_of_mem_not_mem (mem_line_right a e) hne_ab).symm
            · exact (line_ne_of_mem_not_mem (mem_line_right b e) hne_ab).symm
            · exact (line_ne_of_mem_not_mem (mem_line_right c e) hne_ab).symm
            · exact (line_ne_of_mem_not_mem hcde hne_ab).symm
            · exact line_ne_of_mem_not_mem (mem_line_left a e) ha_not_be
            · exact line_ne_of_mem_not_mem (mem_line_left a e) ha_not_ce
            · exact (line_ne_of_mem_not_mem (mem_line_left c d) hc_not_ae).symm
            · exact line_ne_of_mem_not_mem (mem_line_left b e) hb_not_ce
            · exact (line_ne_of_mem_not_mem (mem_line_left c d) hc_not_be).symm
            · exact (line_ne_of_mem_not_mem (mem_line_231 hbcd) hb_not_ce).symm
          rw [← hS]
          apply card_lines_ge_of_finset
          intro L hL; simp only [Finset.mem_insert, Finset.mem_singleton] at hL
          rcases hL with rfl | rfl | rfl | rfl | rfl
          · exact line_mem_lines hab
          · exact line_mem_lines hae
          · exact line_mem_lines hbe
          · exact line_mem_lines hce
          · exact line_mem_lines hcd
        · have hS : ({line a b, line a c, line a e, line b e, line c e} : Finset (Set V)).card = 5 := by
            apply card_finset_five
            · exact line_ne_of_mem_not_mem hdab hacd
            · exact (line_ne_of_mem_not_mem (mem_line_right a e) hne_ab).symm
            · exact (line_ne_of_mem_not_mem (mem_line_right b e) hne_ab).symm
            · exact (line_ne_of_mem_not_mem (mem_line_right c e) hne_ab).symm
            · exact (line_ne_of_mem_not_mem (mem_line_right a e) hace).symm
            · exact (line_ne_of_mem_not_mem (mem_line_right b e) hace).symm
            · exact (line_ne_of_mem_not_mem (mem_line_right c e) hace).symm
            · exact line_ne_of_mem_not_mem (mem_line_left a e) ha_not_be
            · exact line_ne_of_mem_not_mem (mem_line_left a e) ha_not_ce
            · exact line_ne_of_mem_not_mem (mem_line_left b e) hb_not_ce
          rw [← hS]
          apply card_lines_ge_of_finset
          intro L hL; simp only [Finset.mem_insert, Finset.mem_singleton] at hL
          rcases hL with rfl | rfl | rfl | rfl | rfl
          · exact line_mem_lines hab
          · exact line_mem_lines hac
          · exact line_mem_lines hae
          · exact line_mem_lines hbe
          · exact line_mem_lines hce
    · have hd_not_ce : d ∉ line c e := fun h => hcde (mem_line_132 h)
      have hS : ({line a b, line a e, line b e, line c e, line d e} : Finset (Set V)).card = 5 := by
        apply card_finset_five
        · exact (line_ne_of_mem_not_mem (mem_line_right a e) hne_ab).symm
        · exact (line_ne_of_mem_not_mem (mem_line_right b e) hne_ab).symm
        · exact (line_ne_of_mem_not_mem (mem_line_right c e) hne_ab).symm
        · exact (line_ne_of_mem_not_mem (mem_line_right d e) hne_ab).symm
        · exact line_ne_of_mem_not_mem (mem_line_left a e) ha_not_be
        · exact line_ne_of_mem_not_mem (mem_line_left a e) ha_not_ce
        · exact line_ne_of_mem_not_mem (mem_line_left a e) ha_not_de
        · exact line_ne_of_mem_not_mem (mem_line_left b e) hb_not_ce
        · exact line_ne_of_mem_not_mem (mem_line_left b e) hb_not_de
        · exact (line_ne_of_mem_not_mem (mem_line_left d e) hd_not_ce).symm
      rw [← hS]
      apply card_lines_ge_of_finset
      intro L hL; simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl | rfl | rfl | rfl
      · exact line_mem_lines hab
      · exact line_mem_lines hae
      · exact line_mem_lines hbe
      · exact line_mem_lines hce
      · exact line_mem_lines hde
  by_cases h4 : ∃ x y z w : V,
      x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      z ∈ line x y ∧ w ∈ line x y
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hc, hd⟩ := h4
    have h4card : ({a, b, c, d} : Finset V).card = 4 :=
      card_finset_four a b c d hab hac had hbc hbd hcd
    have hex : ∃ e : V, e ∉ ({a, b, c, d} : Finset V) := by
      by_contra h
      push Not at h
      have huniv : ({a, b, c, d} : Finset V) = Finset.univ := Finset.eq_univ_iff_forall.mpr h
      have : Fintype.card V = 4 := by rw [← Finset.card_univ, ← huniv, h4card]
      omega
    obtain ⟨e, he⟩ := hex
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    obtain ⟨hea, heb, hec, hed⟩ := he
    have hcov : ∀ z : V, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e := by
      have h5card : ({a, b, c, d, e} : Finset V).card = 5 :=
        card_finset_five a b c d e hab hac had (Ne.symm hea) hbc hbd (Ne.symm heb)
          hcd (Ne.symm hec) (Ne.symm hed)
      have huniv : ({a, b, c, d, e} : Finset V) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [h5card, hcard])
      intro z
      have hz : z ∈ ({a, b, c, d, e} : Finset V) := by rw [huniv]; exact Finset.mem_univ z
      simpa [Finset.mem_insert, Finset.mem_singleton] using hz
    exact hcase4 a b c d e hab hac had (Ne.symm hea) hbc hbd (Ne.symm heb)
      hcd (Ne.symm hec) (Ne.symm hed) hcov hc hd
  push Not at h4
  by_cases h3 : ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ c ∈ line a b
  · obtain ⟨a, b, c, hab, hac, hbc, hcab⟩ := h3
    have h3card : ({a, b, c} : Finset V).card = 3 := card_finset_three a b c hab hac hbc
    have hcomp_card : (Finset.univ \ ({a, b, c} : Finset V)).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, h3card]
    obtain ⟨d, e, hde, hcomp_eq⟩ := Finset.card_eq_two.mp hcomp_card
    have hd_mem : d ∈ Finset.univ \ ({a, b, c} : Finset V) := by rw [hcomp_eq]; simp
    have he_mem : e ∈ Finset.univ \ ({a, b, c} : Finset V) := by rw [hcomp_eq]; simp
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hd_mem he_mem
    have hda : d ≠ a := hd_mem.1
    have hdb : d ≠ b := hd_mem.2.1
    have hdc : d ≠ c := hd_mem.2.2
    have hea : e ≠ a := he_mem.1
    have heb : e ≠ b := he_mem.2.1
    have hec : e ≠ c := he_mem.2.2
    have hpair_de : ∀ a' b' c' : V,
        a' ≠ b' → a' ≠ c' → b' ≠ c' →
        a' ≠ d → a' ≠ e → b' ≠ d → b' ≠ e → c' ≠ d → c' ≠ e →
        c' ∈ line a' b' → b' ∉ line d e → c' ∉ line d e → 5 ≤ (lines V).ncard := by
      intro a' b' c' hab' hac' hbc' had' hae' hbd' hbe' hcd' hce' hc' hbde hcde
      have hnd_ab : d ∉ line a' b' := fun h => h4 a' b' c' d hab' hac' had' hbc' hbd' hcd' hc' h
      have hne_ab : e ∉ line a' b' := fun h => h4 a' b' c' e hab' hac' hae' hbc' hbe' hce' hc' h
      have hnd_bc : d ∉ line b' c' :=
        fun h => h4 b' c' a' d hbc' hab'.symm hbd' hac'.symm hcd' had' (mem_line_231 hc') h
      have hne_bc : e ∉ line b' c' :=
        fun h => h4 b' c' a' e hbc' hab'.symm hbe' hac'.symm hce' hae' (mem_line_231 hc') h
      have he_not_bd : e ∉ line b' d := fun h => hbde (mem_line_231 h)
      have hc_not_bd : c' ∉ line b' d := fun h => hnd_bc (mem_line_132 h)
      have hc_not_be : c' ∉ line b' e := fun h => hne_bc (mem_line_132 h)
      have he_not_cd : e ∉ line c' d := fun h => hcde (mem_line_231 h)
      have hS : ({line a' b', line b' d, line b' e, line c' d, line c' e} : Finset (Set V)).card = 5 := by
        apply card_finset_five
        · exact (line_ne_of_mem_not_mem (mem_line_right b' d) hnd_ab).symm
        · exact (line_ne_of_mem_not_mem (mem_line_right b' e) hne_ab).symm
        · exact (line_ne_of_mem_not_mem (mem_line_right c' d) hnd_ab).symm
        · exact (line_ne_of_mem_not_mem (mem_line_right c' e) hne_ab).symm
        · exact (line_ne_of_mem_not_mem (mem_line_right b' e) he_not_bd).symm
        · exact (line_ne_of_mem_not_mem (mem_line_left c' d) hc_not_bd).symm
        · exact (line_ne_of_mem_not_mem (mem_line_left c' e) hc_not_bd).symm
        · exact (line_ne_of_mem_not_mem (mem_line_left c' d) hc_not_be).symm
        · exact (line_ne_of_mem_not_mem (mem_line_left c' e) hc_not_be).symm
        · exact (line_ne_of_mem_not_mem (mem_line_right c' e) he_not_cd).symm
      rw [← hS]
      apply card_lines_ge_of_finset
      intro L hL; simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl | rfl | rfl | rfl
      · exact line_mem_lines hab'
      · exact line_mem_lines hbd'
      · exact line_mem_lines hbe'
      · exact line_mem_lines hcd'
      · exact line_mem_lines hce'
    by_cases hbde : b ∈ line d e
    · have hade : a ∉ line d e := fun h => h4 d e b a hde hdb hda heb hea hab.symm hbde h
      have hcde : c ∉ line d e := fun h => h4 d e b c hde hdb hdc heb hec hbc hbde h
      exact hpair_de b a c hab.symm hbc hac hdb.symm heb.symm hda.symm hea.symm hdc.symm hec.symm
        (mem_line_213 hcab) hade hcde
    · by_cases hcde : c ∈ line d e
      · have hade : a ∉ line d e := fun h => h4 d e c a hde hdc hda hec hea hac.symm hcde h
        exact hpair_de c a b hac.symm hbc.symm hab hdc.symm hec.symm hda.symm hea.symm hdb.symm heb.symm
          (mem_line_312 hcab) hade hbde
      · exact hpair_de a b c hab hac hbc hda.symm hea.symm hdb.symm heb.symm hdc.symm hec.symm
          hcab hbde hcde
  push Not at h3
  have e := Fintype.equivFinOfCardEq hcard
  let a := e.symm 0; let b := e.symm 1; let c := e.symm 2; let d := e.symm 3; let f := e.symm 4
  have hab : a ≠ b := e.symm.injective.ne (by decide)
  have hac : a ≠ c := e.symm.injective.ne (by decide)
  have had : a ≠ d := e.symm.injective.ne (by decide)
  have haf : a ≠ f := e.symm.injective.ne (by decide)
  have hbc : b ≠ c := e.symm.injective.ne (by decide)
  have hbd : b ≠ d := e.symm.injective.ne (by decide)
  have hbf : b ≠ f := e.symm.injective.ne (by decide)
  have hcd : c ≠ d := e.symm.injective.ne (by decide)
  have hcf : c ≠ f := e.symm.injective.ne (by decide)
  have hdf : d ≠ f := e.symm.injective.ne (by decide)
  have hS : ({line a b, line a c, line a d, line a f, line b c} : Finset (Set V)).card = 5 := by
    apply card_finset_five
    · exact (line_ne_of_mem_not_mem (mem_line_right a c) (h3 a b c hab hac hbc)).symm
    · exact (line_ne_of_mem_not_mem (mem_line_right a d) (h3 a b d hab had hbd)).symm
    · exact (line_ne_of_mem_not_mem (mem_line_right a f) (h3 a b f hab haf hbf)).symm
    · exact (line_ne_of_mem_not_mem (mem_line_right b c) (h3 a b c hab hac hbc)).symm
    · exact (line_ne_of_mem_not_mem (mem_line_right a d) (h3 a c d hac had hcd)).symm
    · exact (line_ne_of_mem_not_mem (mem_line_right a f) (h3 a c f hac haf hcf)).symm
    · exact line_ne_of_mem_not_mem (mem_line_left a c) (h3 b c a hbc hab.symm hac.symm)
    · exact (line_ne_of_mem_not_mem (mem_line_right a f) (h3 a d f had haf hdf)).symm
    · exact line_ne_of_mem_not_mem (mem_line_left a d) (h3 b c a hbc hab.symm hac.symm)
    · exact line_ne_of_mem_not_mem (mem_line_left a f) (h3 b c a hbc hab.symm hac.symm)
  rw [← hS]
  apply card_lines_ge_of_finset
  intro L hL; simp only [Finset.mem_insert, Finset.mem_singleton] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl
  · exact line_mem_lines hab
  · exact line_mem_lines hac
  · exact line_mem_lines had
  · exact line_mem_lines haf
  · exact line_mem_lines hbc

private lemma dichotomy_le_5 [Fintype V] (h2 : 2 ≤ Fintype.card V) (h5 : Fintype.card V ≤ 5) :
    Fintype.card V ≤ (lines V).ncard ∨ ∃ x y : V, x ≠ y ∧ line x y = Set.univ := by
  have hcases : Fintype.card V = 2 ∨ Fintype.card V = 3 ∨ Fintype.card V = 4 ∨ Fintype.card V = 5 := by
    omega
  rcases hcases with h | h | h | h
  · exact dichotomy_card_2 h
  · exact dichotomy_card_3 h
  · exact dichotomy_card_4 h
  · exact dichotomy_card_5 h

end SmallCard

/-! ### Part 2: 1-2 metric spaces (all `n ≥ 2`) -/

section TwoDist

private def adj {V : Type*} [MetricSpace V] (x y : V) : Prop := dist x y = 1

private lemma adj_irrefl {V : Type*} [MetricSpace V] (x : V) : ¬ adj x x := by
  simp [adj, dist_self]

private lemma adj_comm {V : Type*} [MetricSpace V] {x y : V} : adj x y ↔ adj y x := by
  simp [adj, dist_comm]

private lemma not_adj_symm {V : Type*} [MetricSpace V] {x y : V} (h : ¬ adj x y) : ¬ adj y x :=
  fun h' => h (adj_comm.mp h')

private lemma dist_eq_two_of_not_adj {V : Type*} [MetricSpace V]
    (h12 : ∀ x y : V, x ≠ y → dist x y = 1 ∨ dist x y = 2)
    {x y : V} (hne : x ≠ y) (h : ¬ adj x y) : dist x y = 2 := by
  rcases h12 x y hne with h1 | h2
  · exact absurd h1 h
  · exact h2

private lemma mem_line_of_adj {V : Type*} [MetricSpace V]
    (h12 : ∀ x y : V, x ≠ y → dist x y = 1 ∨ dist x y = 2)
    {x y z : V} (hxy : adj x y) (hzx : z ≠ x) (hzy : z ≠ y) :
    z ∈ line x y ↔ (adj z x ↔ ¬ adj z y) := by
  have dxy : dist x y = 1 := hxy
  have hzx' := h12 z x hzx
  have hzy' := h12 z y hzy
  simp only [line, Set.mem_ofPred_eq, adj]
  rw [dist_comm x z, dist_comm y z]
  rcases hzx' with h1 | h1 <;> rcases hzy' with h2 | h2 <;>
    simp [dxy, h1, h2] <;> norm_num

private lemma mem_line_of_not_adj {V : Type*} [MetricSpace V]
    (h12 : ∀ x y : V, x ≠ y → dist x y = 1 ∨ dist x y = 2)
    {x y z : V} (hne : x ≠ y) (hxy : ¬ adj x y) (hzx : z ≠ x) (hzy : z ≠ y) :
    z ∈ line x y ↔ (adj z x ∧ adj z y) := by
  have dxy : dist x y = 2 := dist_eq_two_of_not_adj h12 hne hxy
  have hzx' := h12 z x hzx
  have hzy' := h12 z y hzy
  simp only [line, Set.mem_ofPred_eq, adj]
  rw [dist_comm x z, dist_comm y z]
  rcases hzx' with h1 | h1 <;> rcases hzy' with h2 | h2 <;>
    simp [dxy, h1, h2] <;> norm_num

private lemma even_card_of_matching {α : Type*} [DecidableEq α]
    (S : Finset α) (R : α → α → Prop)
    (hsym : ∀ x y, R x y → R y x)
    (hirr : ∀ x, ¬ R x x)
    (huniq : ∀ x y₁ y₂, R x y₁ → R x y₂ → y₁ = y₂)
    (htot : ∀ x ∈ S, ∃ y ∈ S, R x y) :
    Even S.card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨y, hy, hxy⟩ := htot x hx
      have hne_xy : x ≠ y := fun h => hirr x (h ▸ hxy)
      let S' := (S.erase y).erase x
      have hS'_card : S'.card + 2 = S.card := by
        have hx' : x ∈ S.erase y := Finset.mem_erase.mpr ⟨hne_xy, hx⟩
        have h1 : S'.card + 1 = (S.erase y).card := Finset.card_erase_add_one hx'
        have h2 : (S.erase y).card + 1 = S.card := Finset.card_erase_add_one hy
        omega
      have htot' : ∀ u ∈ S', ∃ v ∈ S', R u v := by
        intro u hu
        have huS : u ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
        have hux : u ≠ x := (Finset.mem_erase.mp hu).1
        have huy : u ≠ y := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
        obtain ⟨v, hvS, huv⟩ := htot u huS
        have hvx : v ≠ x := by
          intro h; rw [h] at huv
          exact huy (huniq x u y (hsym u x huv) hxy)
        have hvy : v ≠ y := by
          intro h; rw [h] at huv
          exact hux (huniq y u x (hsym u y huv) (hsym x y hxy))
        exact ⟨v, Finset.mem_erase.mpr ⟨hvx, Finset.mem_erase.mpr ⟨hvy, hvS⟩⟩, huv⟩
      have hev : Even S'.card := ih S'.card (by omega) S' htot' rfl
      obtain ⟨m, hm⟩ := hev
      exact ⟨m + 1, by omega⟩
    · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hS0, Finset.card_empty] at hcard
      exact ⟨0, by omega⟩

private lemma card_matching_even_and_le {α : Type*} [DecidableEq α]
    (L : Finset α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x)
    (hirr : ∀ x, ¬ R x x)
    (huniq : ∀ x y₁ y₂, R x y₁ → R x y₂ → y₁ = y₂) :
    Even ((L ×ˢ L).filter (fun p => R p.1 p.2)).card ∧
      ((L ×ˢ L).filter (fun p => R p.1 p.2)).card ≤ 2 * (L.card / 2) := by
  classical
  let P := (L ×ˢ L).filter (fun p => R p.1 p.2)
  let S := P.image Prod.fst
  have hPS : P.card = S.card := by
    symm
    apply Finset.card_image_of_injOn
    intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_coe, P, Finset.mem_filter] at hp1 hp2
    exact Prod.ext heq (huniq p1.1 p1.2 p2.2 hp1.2 (heq ▸ hp2.2))
  have hSsub : S ⊆ L := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have htot : ∀ x ∈ S, ∃ y ∈ S, R x y := by
    intro x hx
    obtain ⟨⟨x', y⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    have hyS : y ∈ S := Finset.mem_image.mpr ⟨(y, x'), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hsym x' y hp.2⟩, rfl⟩
    exact ⟨y, hyS, hp.2⟩
  have hev : Even S.card := even_card_of_matching S R hsym hirr huniq htot
  have hle : S.card ≤ L.card := Finset.card_le_card hSsub
  obtain ⟨m, hm⟩ := hev
  rw [hPS]
  exact ⟨⟨m, hm⟩, by omega⟩

private lemma twoDist_falseTwin_allUniv {V : Type} [MetricSpace V] [Fintype V]
    (h12 : ∀ x y : V, x ≠ y → dist x y = 1 ∨ dist x y = 2)
    (hnoU : ¬ ∃ x y : V, x ≠ y ∧ line x y = Set.univ)
    (hft_ex : ∃ x y : V, x ≠ y ∧ ∀ z : V, adj z x ↔ adj z y)
    (hft_univ : ∀ x y : V, x ≠ y → (∀ z : V, adj z x ↔ adj z y) →
      ∃ u v : V, u ≠ v ∧ u ≠ y ∧ v ≠ y ∧ ∀ z : V, z ≠ y → z ∈ line u v) :
    Fintype.card V ≤ (lines V).ncard := by
  classical
  have htriple : ∀ x y : V, x ≠ y → (∀ z : V, adj z x ↔ adj z y) →
      ∃ c : V, c ≠ x ∧ c ≠ y ∧
        (∀ z : V, adj z x ↔ (z ≠ x ∧ z ≠ y ∧ z ≠ c)) ∧
        (∀ z : V, adj z c ↔ adj z x) := by
    intro x y hxy htwin
    obtain ⟨u, v, huv, huy, hvy, hline⟩ := hft_univ x y hxy htwin
    have hy_not : y ∉ line u v := by
      intro hy
      apply hnoU
      refine ⟨u, v, huv, ?_⟩
      ext z; simp only [Set.mem_univ, iff_true]
      by_cases hzy : z = y
      · exact hzy ▸ hy
      · exact hline z hzy
    have hx_uv : u = x ∨ v = x := by
      by_contra h
      push Not at h
      have hx_in : x ∈ line u v := hline x hxy
      have hux : adj x u ↔ adj y u := by
        rw [adj_comm, htwin u, adj_comm]
      have hvx : adj x v ↔ adj y v := by
        rw [adj_comm, htwin v, adj_comm]
      by_cases hadj : adj u v
      · have hx_iff := (mem_line_of_adj h12 hadj h.1.symm h.2.symm).mp hx_in
        have hy_in : y ∈ line u v := (mem_line_of_adj h12 hadj huy.symm hvy.symm).mpr (by tauto)
        exact hy_not hy_in
      · have hx_and := (mem_line_of_not_adj h12 huv hadj h.1.symm h.2.symm).mp hx_in
        have hy_in : y ∈ line u v := (mem_line_of_not_adj h12 huv hadj huy.symm hvy.symm).mpr (by tauto)
        exact hy_not hy_in
    suffices haux : ∀ c : V, c ≠ x → c ≠ y → (∀ z : V, z ≠ y → z ∈ line x c) → y ∉ line x c →
        ∃ c' : V, c' ≠ x ∧ c' ≠ y ∧
          (∀ z : V, adj z x ↔ (z ≠ x ∧ z ≠ y ∧ z ≠ c')) ∧
          (∀ z : V, adj z c' ↔ adj z x) by
      rcases hx_uv with hux | hvx
      · rw [hux] at huv hline hy_not
        exact haux v huv.symm hvy hline hy_not
      · rw [hvx] at huv hline hy_not
        exact haux u huv huy (fun z hz => by rw [line_comm]; exact hline z hz)
          (by rw [line_comm]; exact hy_not)
    intro c hcx hcy hline_xc hy_not_xc
    have hnot_xy : ¬ adj x y := fun h => adj_irrefl x ((htwin x).mpr h)
    have hnot_xc : ¬ adj x c := by
      intro hadj_xc
      have hadj_yc : adj y c := by
        have := (htwin c).mp (adj_comm.mp hadj_xc)
        exact adj_comm.mp this
      have hy_in : y ∈ line x c := (mem_line_of_adj h12 hadj_xc hxy.symm hcy.symm).mpr (by
        constructor
        · intro h; exact absurd (adj_comm.mp h) hnot_xy
        · intro h; exact absurd hadj_yc h)
      exact hy_not_xc hy_in
    have hnot_yc : ¬ adj y c := fun h => hnot_xc (adj_comm.mp ((htwin c).mpr (adj_comm.mp h)))
    refine ⟨c, hcx, hcy, ?_, ?_⟩
    · intro z
      constructor
      · intro hzx
        refine ⟨fun h => adj_irrefl x (h ▸ hzx),
          fun h => hnot_xy (adj_comm.mp (h ▸ hzx)),
          fun h => hnot_xc (adj_comm.mp (h ▸ hzx))⟩
      · rintro ⟨hzx, hzy, hzc⟩
        have hz_in : z ∈ line x c := hline_xc z hzy
        exact ((mem_line_of_not_adj h12 hcx.symm hnot_xc hzx hzc).mp hz_in).1
    · intro z
      by_cases hzx : z = x
      · rw [hzx]; exact iff_of_false hnot_xc (adj_irrefl x)
      by_cases hzy : z = y
      · rw [hzy]; exact iff_of_false hnot_yc (not_adj_symm hnot_xy)
      by_cases hzc : z = c
      · rw [hzc]; exact iff_of_false (adj_irrefl c) (not_adj_symm hnot_xc)
      have hz_in : z ∈ line x c := hline_xc z hzy
      have ⟨hz1, hz2⟩ := (mem_line_of_not_adj h12 hcx.symm hnot_xc hzx hzc).mp hz_in
      exact iff_of_true hz2 hz1
  obtain ⟨c0, c1, hc01, htw0⟩ := hft_ex
  obtain ⟨c2, hc20, hc21, hN0, htw20⟩ := htriple c0 c1 hc01 htw0
  let HasTwin (v : V) : Prop := ∃ y : V, y ≠ v ∧ ∀ z : V, adj z v ↔ adj z y
  let f : V → Set V := fun v =>
    if HasTwin v then ({v}ᶜ : Set V) else line c0 v
  have hf_mem : ∀ v : V, f v ∈ lines V := by
    intro v
    simp only [f]
    split_ifs with hv
    · obtain ⟨y, hyv, htw⟩ := hv
      obtain ⟨c, hcv, hcy, hNv, htwc⟩ := htriple v y hyv.symm htw
      refine ⟨y, c, hcy.symm, ?_⟩
      have hnot_yc : ¬ adj y c := by
        rw [htwc y, hNv y]; tauto
      ext z
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      by_cases hzy : z = y
      · rw [hzy]; exact ⟨fun _ => mem_line_left y c, fun _ => hyv⟩
      by_cases hzc : z = c
      · rw [hzc]; exact ⟨fun _ => mem_line_right y c, fun _ => hcv⟩
      rw [mem_line_of_not_adj h12 hcy.symm hnot_yc hzy hzc]
      rw [← htw z, htwc z, hNv z]
      tauto
    · have hvc0 : c0 ≠ v := fun h => hv (h ▸ ⟨c1, hc01.symm, htw0⟩)
      exact line_mem_lines hvc0
  have hfw_eq : ∀ w : V, ¬ HasTwin w →
      ∀ z : V, z ∈ line c0 w ↔ (z = c0 ∨ z = c1 ∨ z = c2 ∨ ¬ adj z w) := by
    intro w hw z
    have hwc0 : w ≠ c0 := fun h => hw (h ▸ ⟨c1, hc01.symm, htw0⟩)
    have hwc1 : w ≠ c1 := fun h => hw (h ▸ ⟨c0, hc01, fun u => (htw0 u).symm⟩)
    have hwc2 : w ≠ c2 := fun h => hw (h ▸ ⟨c0, hc20.symm, htw20⟩)
    have hc0w : adj c0 w := adj_comm.mp ((hN0 w).mpr ⟨hwc0, hwc1, hwc2⟩)
    by_cases hzc0 : z = c0
    · rw [hzc0]; simp [mem_line_left]
    by_cases hzw : z = w
    · rw [hzw]; simp [mem_line_right, adj_irrefl]
    rw [mem_line_of_adj h12 hc0w hzc0 hzw, hN0 z]
    by_cases hzc1 : z = c1
    · rw [hzc1]
      have h1w : adj c1 w := adj_comm.mp ((htw0 w).mp (adj_comm.mp hc0w))
      simp [hc01.symm, h1w]
    by_cases hzc2 : z = c2
    · rw [hzc2]
      have h2w : adj c2 w := adj_comm.mp ((htw20 w).mpr (adj_comm.mp hc0w))
      simp [hc20, hc21, h2w]
    simp [hzc0, hzc1, hzc2]
  have htwin_vs_not : ∀ v1 v2 : V, HasTwin v1 → ¬ HasTwin v2 →
      ({v1}ᶜ : Set V) ≠ line c0 v2 := by
    intro v1 v2 h1 h2 heq
    obtain ⟨y, hyv1, htw1⟩ := h1
    obtain ⟨c, hcv1, hcy, hNv1, htwc1⟩ := htriple v1 y hyv1.symm htw1
    by_cases hv1_C0 : v1 = c0 ∨ v1 = c1 ∨ v1 = c2
    · have hv1_in : v1 ∈ line c0 v2 := (hfw_eq v2 h2 v1).mpr (by tauto)
      rw [← heq] at hv1_in
      exact hv1_in rfl
    · have hy_C0 : ¬ (y = c0 ∨ y = c1 ∨ y = c2) := by
        rintro (hy | hy | hy)
        · exact hv1_C0 (by
            by_contra h; push Not at h
            have : adj v1 y := hy ▸ (hN0 v1).mpr h
            exact adj_irrefl v1 ((htw1 v1).mpr this))
        · exact hv1_C0 (by
            by_contra h; push Not at h
            have : adj v1 y := hy ▸ (htw0 v1).mp ((hN0 v1).mpr h)
            exact adj_irrefl v1 ((htw1 v1).mpr this))
        · exact hv1_C0 (by
            by_contra h; push Not at h
            have : adj v1 y := hy ▸ (htw20 v1).mpr ((hN0 v1).mpr h)
            exact adj_irrefl v1 ((htw1 v1).mpr this))
      have hv2_ne_v1 : v2 ≠ v1 := fun h => h2 (h ▸ ⟨y, hyv1, htw1⟩)
      have hv2_ne_y : v2 ≠ y := fun h => h2 (h ▸ ⟨v1, hyv1.symm, fun u => (htw1 u).symm⟩)
      have hv2_ne_c : v2 ≠ c := fun h => h2 (h ▸ ⟨v1, hcv1.symm, htwc1⟩)
      have hyv2 : adj y v2 := adj_comm.mp ((htw1 v2).mp ((hNv1 v2).mpr ⟨hv2_ne_v1, hv2_ne_y, hv2_ne_c⟩))
      have hy_in : y ∈ ({v1}ᶜ : Set V) := hyv1
      rw [heq, hfw_eq v2 h2 y] at hy_in
      tauto
  have hf_inj : Function.Injective f := by
    intro v1 v2 heq
    simp only [f] at heq
    by_cases h1 : HasTwin v1 <;> by_cases h2 : HasTwin v2 <;>
      simp only [h1, h2, ↓reduceIte] at heq
    · by_contra hne
      have : v1 ∈ ({v2}ᶜ : Set V) := hne
      rw [← heq] at this
      exact this rfl
    · exact absurd heq (htwin_vs_not v1 v2 h1 h2)
    · exact absurd heq.symm (htwin_vs_not v2 v1 h2 h1)
    · by_contra hne
      have hne' : v2 ≠ v1 := Ne.symm hne
      apply h1
      refine ⟨v2, hne', fun z => ?_⟩
      by_cases hzC0 : z = c0 ∨ z = c1 ∨ z = c2
      · have h1' : adj z v1 := by
          have hv1_0 : v1 ≠ c0 := fun h => h1 (h ▸ ⟨c1, hc01.symm, htw0⟩)
          have hv1_1 : v1 ≠ c1 := fun h => h1 (h ▸ ⟨c0, hc01, fun u => (htw0 u).symm⟩)
          have hv1_2 : v1 ≠ c2 := fun h => h1 (h ▸ ⟨c0, hc20.symm, htw20⟩)
          have ha : adj v1 c0 := (hN0 v1).mpr ⟨hv1_0, hv1_1, hv1_2⟩
          rcases hzC0 with hz | hz | hz <;> rw [hz]
          · exact adj_comm.mp ha
          · exact adj_comm.mp ((htw0 v1).mp ha)
          · exact adj_comm.mp ((htw20 v1).mpr ha)
        have h2' : adj z v2 := by
          have hv2_0 : v2 ≠ c0 := fun h => h2 (h ▸ ⟨c1, hc01.symm, htw0⟩)
          have hv2_1 : v2 ≠ c1 := fun h => h2 (h ▸ ⟨c0, hc01, fun u => (htw0 u).symm⟩)
          have hv2_2 : v2 ≠ c2 := fun h => h2 (h ▸ ⟨c0, hc20.symm, htw20⟩)
          have ha : adj v2 c0 := (hN0 v2).mpr ⟨hv2_0, hv2_1, hv2_2⟩
          rcases hzC0 with hz | hz | hz <;> rw [hz]
          · exact adj_comm.mp ha
          · exact adj_comm.mp ((htw0 v2).mp ha)
          · exact adj_comm.mp ((htw20 v2).mpr ha)
        exact iff_of_true h1' h2'
      · have hmem : z ∈ line c0 v1 ↔ z ∈ line c0 v2 := by rw [heq]
        rw [hfw_eq v1 h1 z, hfw_eq v2 h2 z] at hmem
        tauto
  have hS : (Finset.univ.image f).card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
  rw [← hS]
  apply card_lines_ge_of_finset
  intro L hL
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hL
  exact hf_mem v

private lemma twoDist_C4_eight_lines_aux {V : Type} [MetricSpace V] [Fintype V]
    (h12 : ∀ x y : V, x ≠ y → dist x y = 1 ∨ dist x y = 2)
    (L : Set V) (a' b' c' d' z w : V)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (had' : a' ≠ d')
    (hbc' : b' ≠ c') (hbd' : b' ≠ d') (hcd' : c' ≠ d')
    (h13' : ¬ adj a' c') (h24' : ¬ adj b' d')
    (h12' : adj a' b') (h14' : adj a' d') (h23' : adj b' c')
    (hL' : L = {a', b', c', d'})
    (hza_ne : z ≠ a') (hzb_ne : z ≠ b') (hzc_ne : z ≠ c') (hzd_ne : z ≠ d')
    (hza' : ¬ adj z a') (hzb' : ¬ adj z b') (hzc' : ¬ adj z c') (hzd' : ¬ adj z d')
    (hwL : w ∉ L) (hwa' : adj w a') (hwb' : adj w b') (hwc' : ¬ adj w c') (hwd' : ¬ adj w d')
    (hLab' : line a' b' = L) :
    8 ≤ (lines V).ncard := by
  classical
  have hwa_ne : w ≠ a' := fun h => hwL (by rw [h, hL']; simp)
  have hwb_ne : w ≠ b' := fun h => hwL (by rw [h, hL']; simp)
  have hwc_ne : w ≠ c' := fun h => hwL (by rw [h, hL']; simp)
  have hwd_ne : w ≠ d' := fun h => hwL (by rw [h, hL']; simp)
  have hL1_a : a' ∈ line z a' := mem_line_right z a'
  have hL1_b : b' ∉ line z a' := fun h => hzb' (adj_comm.mp ((mem_line_of_not_adj h12 hza_ne hza' hzb_ne.symm hab'.symm).mp h).1)
  have hL1_d : d' ∉ line z a' := fun h => hzd' (adj_comm.mp ((mem_line_of_not_adj h12 hza_ne hza' hzd_ne.symm had'.symm).mp h).1)
  have hL2_b : b' ∈ line z b' := mem_line_right z b'
  have hL2_a : a' ∉ line z b' := fun h => hza' (adj_comm.mp ((mem_line_of_not_adj h12 hzb_ne hzb' hza_ne.symm hab').mp h).1)
  have hL2_c : c' ∉ line z b' := fun h => hzc' (adj_comm.mp ((mem_line_of_not_adj h12 hzb_ne hzb' hzc_ne.symm hbc'.symm).mp h).1)
  have hL3_c : c' ∈ line z c' := mem_line_right z c'
  have hL3_a : a' ∉ line z c' := fun h => hza' (adj_comm.mp ((mem_line_of_not_adj h12 hzc_ne hzc' hza_ne.symm hac').mp h).1)
  have hL3_b : b' ∉ line z c' := fun h => hzb' (adj_comm.mp ((mem_line_of_not_adj h12 hzc_ne hzc' hzb_ne.symm hbc').mp h).1)
  have hL4_a : a' ∉ line z d' := fun h => hza' (adj_comm.mp ((mem_line_of_not_adj h12 hzd_ne hzd' hza_ne.symm had').mp h).1)
  have hL4_b : b' ∉ line z d' := fun h => hzb' (adj_comm.mp ((mem_line_of_not_adj h12 hzd_ne hzd' hzb_ne.symm hbd').mp h).1)
  have hL4_c : c' ∉ line z d' := fun h => hzc' (adj_comm.mp ((mem_line_of_not_adj h12 hzd_ne hzd' hzc_ne.symm hcd').mp h).1)
  have hL5_b : b' ∈ line w c' := (mem_line_of_not_adj h12 hwc_ne hwc' hwb_ne.symm hbc').mpr ⟨adj_comm.mp hwb', h23'⟩
  have hL5_c : c' ∈ line w c' := mem_line_right w c'
  have hL5_a : a' ∉ line w c' := fun h => h13' ((mem_line_of_not_adj h12 hwc_ne hwc' hwa_ne.symm hac').mp h).2
  have hL6_a : a' ∈ line w d' := (mem_line_of_not_adj h12 hwd_ne hwd' hwa_ne.symm had').mpr ⟨adj_comm.mp hwa', h14'⟩
  have hL6_d : d' ∈ line w d' := mem_line_right w d'
  have hL6_b : b' ∉ line w d' := fun h => h24' ((mem_line_of_not_adj h12 hwd_ne hwd' hwb_ne.symm hbd').mp h).2
  have hL7_a : a' ∈ line a' b' := mem_line_left a' b'
  have hL7_b : b' ∈ line a' b' := mem_line_right a' b'
  have hL7_w : w ∉ line a' b' := by rw [hLab']; exact hwL
  have hL8_a : a' ∈ line a' d' := mem_line_left a' d'
  have hL8_b : b' ∈ line a' d' := (mem_line_of_adj h12 h14' hab'.symm hbd').mpr (iff_of_true (adj_comm.mp h12') h24')
  have hL8_w : w ∈ line a' d' := (mem_line_of_adj h12 h14' hwa_ne hwd_ne).mpr (iff_of_true hwa' hwd')
  let g : Fin 8 → Set V
    | 0 => line z a'
    | 1 => line z b'
    | 2 => line z c'
    | 3 => line z d'
    | 4 => line w c'
    | 5 => line w d'
    | 6 => line a' b'
    | 7 => line a' d'
  have hg_lt : ∀ i j : Fin 8, i < j → g i ≠ g j := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i < j at hij
    interval_cases i <;> interval_cases j
    · exact line_ne_of_mem_not_mem hL1_a hL2_a
    · exact line_ne_of_mem_not_mem hL1_a hL3_a
    · exact line_ne_of_mem_not_mem hL1_a hL4_a
    · exact line_ne_of_mem_not_mem hL1_a hL5_a
    · exact (line_ne_of_mem_not_mem hL6_d hL1_d).symm
    · exact (line_ne_of_mem_not_mem hL7_b hL1_b).symm
    · exact (line_ne_of_mem_not_mem hL8_b hL1_b).symm
    · exact line_ne_of_mem_not_mem hL2_b hL3_b
    · exact line_ne_of_mem_not_mem hL2_b hL4_b
    · exact (line_ne_of_mem_not_mem hL5_c hL2_c).symm
    · exact (line_ne_of_mem_not_mem hL6_a hL2_a).symm
    · exact (line_ne_of_mem_not_mem hL7_a hL2_a).symm
    · exact (line_ne_of_mem_not_mem hL8_a hL2_a).symm
    · exact line_ne_of_mem_not_mem hL3_c hL4_c
    · exact (line_ne_of_mem_not_mem hL5_b hL3_b).symm
    · exact (line_ne_of_mem_not_mem hL6_a hL3_a).symm
    · exact (line_ne_of_mem_not_mem hL7_a hL3_a).symm
    · exact (line_ne_of_mem_not_mem hL8_a hL3_a).symm
    · exact (line_ne_of_mem_not_mem hL5_b hL4_b).symm
    · exact (line_ne_of_mem_not_mem hL6_a hL4_a).symm
    · exact (line_ne_of_mem_not_mem hL7_a hL4_a).symm
    · exact (line_ne_of_mem_not_mem hL8_a hL4_a).symm
    · exact line_ne_of_mem_not_mem hL5_b hL6_b
    · exact (line_ne_of_mem_not_mem hL7_a hL5_a).symm
    · exact (line_ne_of_mem_not_mem hL8_a hL5_a).symm
    · exact (line_ne_of_mem_not_mem hL7_b hL6_b).symm
    · exact (line_ne_of_mem_not_mem hL8_b hL6_b).symm
    · exact (line_ne_of_mem_not_mem hL8_w hL7_w).symm
  have hg_inj : Function.Injective g := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij (hg_lt i j hlt)
    · exact heq
    · exact absurd hij.symm (hg_lt j i hgt)
  have hScard : (Finset.univ.image g).card = 8 := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  rw [← hScard]
  apply card_lines_ge_of_finset
  intro M hM
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hM
  fin_cases i
  · exact line_mem_lines hza_ne
  · exact line_mem_lines hzb_ne
  · exact line_mem_lines hzc_ne
  · exact line_mem_lines hzd_ne
  · exact line_mem_lines hwc_ne
  · exact line_mem_lines hwd_ne
  · exact line_mem_lines hab'
  · exact line_mem_lines had'

private lemma twoDist_C4_eight_lines {V : Type} [MetricSpace V] [Fintype V]
    (h12 : ∀ x y : V, x ≠ y → dist x y = 1 ∨ dist x y = 2)
    (hnoU : ¬ ∃ x y : V, x ≠ y ∧ line x y = Set.univ)
    (hftf : ∀ x y : V, x ≠ y → ¬ ∀ z : V, adj z x ↔ adj z y)
    (a b c d : V) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h13 : ¬ adj a c) (h24 : ¬ adj b d) (h12_e : adj a b) (h34_e : adj c d)
    (L : Set V) (hL_eq : L = {a, b, c, d})
    (hL13 : line a c = L) (hL24 : line b d = L)
    (hL12 : line a b = L) (hL34 : line c d = L) :
    8 ≤ (lines V).ncard := by
  classical
  have h14 : adj a d := by
    have hd_in : d ∈ line a c := by rw [hL13, hL_eq]; simp
    exact adj_comm.mp ((mem_line_of_not_adj h12 hac h13 had.symm hcd.symm).mp hd_in).1
  have h23 : adj b c := by
    have hc_in : c ∈ line b d := by rw [hL24, hL_eq]; simp
    exact adj_comm.mp ((mem_line_of_not_adj h12 hbd h24 hbc.symm hcd).mp hc_in).1
  have hout : ∀ w : V, w ∉ L →
      (¬ adj w a ∧ ¬ adj w b ∧ ¬ adj w c ∧ ¬ adj w d) ∨
      (adj w a ∧ adj w b ∧ ¬ adj w c ∧ ¬ adj w d) ∨
      (¬ adj w a ∧ ¬ adj w b ∧ adj w c ∧ adj w d) := by
    intro w hw
    have hwa : w ≠ a := fun h => hw (by rw [h, hL_eq]; simp)
    have hwb : w ≠ b := fun h => hw (by rw [h, hL_eq]; simp)
    have hwc : w ≠ c := fun h => hw (by rw [h, hL_eq]; simp)
    have hwd : w ≠ d := fun h => hw (by rw [h, hL_eq]; simp)
    have h1 : ¬ (adj w a ∧ adj w c) := fun h => hw (hL13 ▸ (mem_line_of_not_adj h12 hac h13 hwa hwc).mpr h)
    have h2 : ¬ (adj w b ∧ adj w d) := fun h => hw (hL24 ▸ (mem_line_of_not_adj h12 hbd h24 hwb hwd).mpr h)
    have h3 : adj w a ↔ adj w b := by
      have hn : ¬ (adj w a ↔ ¬ adj w b) := fun h => hw (hL12 ▸ (mem_line_of_adj h12 h12_e hwa hwb).mpr h)
      tauto
    have h4 : adj w c ↔ adj w d := by
      have hn : ¬ (adj w c ↔ ¬ adj w d) := fun h => hw (hL34 ▸ (mem_line_of_adj h12 h34_e hwc hwd).mpr h)
      tauto
    tauto
  have hex_w : ∃ w : V, w ∉ L ∧
      ((adj w a ∧ adj w b ∧ ¬ adj w c ∧ ¬ adj w d) ∨
       (¬ adj w a ∧ ¬ adj w b ∧ adj w c ∧ adj w d)) := by
    by_contra h
    push Not at h
    apply hftf a c hac
    intro u
    by_cases huL : u ∈ L
    · rw [hL_eq] at huL
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huL
      rcases huL with hu | hu | hu | hu <;> rw [hu]
      · exact iff_of_false (adj_irrefl a) h13
      · exact iff_of_true (adj_comm.mp h12_e) h23
      · exact iff_of_false (not_adj_symm h13) (adj_irrefl c)
      · exact iff_of_true (adj_comm.mp h14) (adj_comm.mp h34_e)
    · rcases hout u huL with ⟨ha, _, hc, _⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
      · exact iff_of_false ha hc
      · exact absurd ((h u huL).1 ha hb hc) hd
      · exact absurd hd ((h u huL).2 ha hb hc)
  have hex_z : ∃ z : V, z ∉ L ∧ ¬ adj z a ∧ ¬ adj z b ∧ ¬ adj z c ∧ ¬ adj z d := by
    by_contra h
    push Not at h
    apply hnoU
    refine ⟨a, d, had, ?_⟩
    ext u
    simp only [Set.mem_univ, iff_true]
    by_cases huL : u ∈ L
    · rw [hL_eq] at huL
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huL
      rcases huL with hu | hu | hu | hu <;> rw [hu]
      · exact mem_line_left a d
      · exact (mem_line_of_adj h12 h14 hab.symm hbd).mpr
          (iff_of_true (adj_comm.mp h12_e) (by simp [h24]))
      · exact (mem_line_of_adj h12 h14 hac.symm hcd).mpr
          (iff_of_false (not_adj_symm h13) (not_not.mpr h34_e))
      · exact mem_line_right a d
    · have hua : u ≠ a := fun hx => huL (by rw [hx, hL_eq]; simp)
      have hud : u ≠ d := fun hx => huL (by rw [hx, hL_eq]; simp)
      rcases hout u huL with ⟨ha, hb, hc, hd⟩ | ⟨ha, _, _, hd⟩ | ⟨ha, _, _, hd⟩
      · exact absurd (h u huL ha hb hc) hd
      · exact (mem_line_of_adj h12 h14 hua hud).mpr (iff_of_true ha hd)
      · exact (mem_line_of_adj h12 h14 hua hud).mpr (iff_of_false ha (not_not.mpr hd))
  obtain ⟨z, hzL, hza, hzb, hzc, hzd⟩ := hex_z
  have hzne_a : z ≠ a := fun h => hzL (by rw [h, hL_eq]; simp)
  have hzne_b : z ≠ b := fun h => hzL (by rw [h, hL_eq]; simp)
  have hzne_c : z ≠ c := fun h => hzL (by rw [h, hL_eq]; simp)
  have hzne_d : z ≠ d := fun h => hzL (by rw [h, hL_eq]; simp)
  obtain ⟨w, hwL, hw1 | hw2⟩ := hex_w
  · exact twoDist_C4_eight_lines_aux h12 L a b c d z w hab hac had hbc hbd hcd
      h13 h24 h12_e h14 h23 hL_eq hzne_a hzne_b hzne_c hzne_d hza hzb hzc hzd
      hwL hw1.1 hw1.2.1 hw1.2.2.1 hw1.2.2.2 hL12
  · have hL_perm : L = {c, d, a, b} := by
      rw [hL_eq]; ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | rfl | rfl) <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    exact twoDist_C4_eight_lines_aux h12 L c d a b z w hcd hac.symm hbc.symm had.symm hbd.symm hab
      (not_adj_symm h13) (not_adj_symm h24) h34_e (adj_comm.mp h23) (adj_comm.mp h14)
      hL_perm hzne_c hzne_d hzne_a hzne_b hzc hzd hza hzb
      hwL hw2.2.2.1 hw2.2.2.2 hw2.1 hw2.2.1 hL34

private lemma twoDist_n6_L4_sub1_aux {V : Type} [MetricSpace V] [Fintype V] [DecidableEq V]
    (h12 : ∀ x y : V, x ≠ y → dist x y = 1 ∨ dist x y = 2)
    (hn6_eq : Fintype.card V = 6)
    (lineF : V → V → Finset V) (hmem_lineF : ∀ x y z : V, z ∈ lineF x y ↔ z ∈ line x y)
    (hL_ge4 : ∀ x y : V, x ≠ y → 4 ≤ (lineF x y).card)
    (L : Finset V) (a' b' c' d' : V)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (had' : a' ≠ d')
    (hbc' : b' ≠ c') (hbd' : b' ≠ d') (hcd' : c' ≠ d')
    (hLeq : L = {a', b', c', d'})
    (h13 : ¬ adj a' c') (hL13 : lineF a' c' = L)
    (h24 : ¬ adj b' d') (hL24 : lineF b' d' = L)
    (h12e : adj a' b') (hL12 : lineF a' b' = L)
    (hL34_ne : lineF c' d' ≠ L) : False := by
  have h14 : adj a' d' := adj_comm.mp
    ((mem_line_of_not_adj h12 hac' h13 had'.symm hcd'.symm).mp (by rw [← hmem_lineF, hL13, hLeq]; simp)).1
  have h23 : adj b' c' := adj_comm.mp
    ((mem_line_of_not_adj h12 hbd' h24 hbc'.symm hcd').mp (by rw [← hmem_lineF, hL24, hLeq]; simp)).1
  have h34 : adj c' d' :=
    ((mem_line_of_not_adj h12 hbd' h24 hbc'.symm hcd').mp (by rw [← hmem_lineF, hL24, hLeq]; simp)).2
  have hLsub : L ⊆ lineF c' d' := by
    intro x hx; rw [hLeq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [hmem_lineF]
    rcases hx with hx | hx | hx | hx <;> rw [hx]
    · exact (mem_line_of_adj h12 h34 hac' had').mpr (iff_of_false h13 (not_not.mpr h14))
    · exact (mem_line_of_adj h12 h34 hbc' hbd').mpr (iff_of_true h23 h24)
    · exact mem_line_left c' d'
    · exact mem_line_right c' d'
  have hex_u : ∃ u : V, u ∈ lineF c' d' ∧ u ∉ L := by
    by_contra h; push Not at h
    exact hL34_ne (Finset.Subset.antisymm h hLsub)
  obtain ⟨u, hu34, huL⟩ := hex_u
  have hua : u ≠ a' := fun h => huL (by rw [h, hLeq]; simp)
  have hub : u ≠ b' := fun h => huL (by rw [h, hLeq]; simp)
  have huc : u ≠ c' := fun h => huL (by rw [h, hLeq]; simp)
  have hud : u ≠ d' := fun h => huL (by rw [h, hLeq]; simp)
  have huc_xor : adj u c' ↔ ¬ adj u d' :=
    (mem_line_of_adj h12 h34 huc hud).mp ((hmem_lineF c' d' u).mp hu34)
  have h1 : ¬ (adj u a' ∧ adj u c') := fun h =>
    huL (hL13 ▸ (hmem_lineF a' c' u).mpr ((mem_line_of_not_adj h12 hac' h13 hua huc).mpr h))
  have h2 : ¬ (adj u b' ∧ adj u d') := fun h =>
    huL (hL24 ▸ (hmem_lineF b' d' u).mpr ((mem_line_of_not_adj h12 hbd' h24 hub hud).mpr h))
  have h3 : adj u a' ↔ adj u b' := by
    have hn : ¬ (adj u a' ↔ ¬ adj u b') := fun h =>
      huL (hL12 ▸ (hmem_lineF a' b' u).mpr ((mem_line_of_adj h12 h12e hua hub).mpr h))
    tauto
  by_cases huc_adj : adj u c'
  · have hua_not : ¬ adj u a' := fun h => h1 ⟨h, huc_adj⟩
    have hub_not : ¬ adj u b' := fun h => hua_not (h3.mpr h)
    have hud_not : ¬ adj u d' := huc_xor.mp huc_adj
    have hsub : lineF u a' ⊆ Finset.univ \ {b', c', d'} := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or]
      rw [hmem_lineF] at hx
      refine ⟨?_, ?_, ?_⟩
      · intro hxb; rw [hxb] at hx
        exact hub_not (adj_comm.mp ((mem_line_of_not_adj h12 hua hua_not hub.symm hab'.symm).mp hx).1)
      · intro hxc; rw [hxc] at hx
        exact h13 (adj_comm.mp ((mem_line_of_not_adj h12 hua hua_not huc.symm hac'.symm).mp hx).2)
      · intro hxd; rw [hxd] at hx
        exact hud_not (adj_comm.mp ((mem_line_of_not_adj h12 hua hua_not hud.symm had'.symm).mp hx).1)
    have h3card : ({b', c', d'} : Finset V).card = 3 := card_finset_three b' c' d' hbc' hbd' hcd'
    have hle3 : (lineF u a').card ≤ 3 := by
      have := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn6_eq, h3card] at this
      exact this
    have hge4 : 4 ≤ (lineF u a').card := hL_ge4 u a' hua
    omega
  · have hud_adj : adj u d' := by tauto
    have hub_not : ¬ adj u b' := fun h => h2 ⟨h, hud_adj⟩
    have hua_not : ¬ adj u a' := fun h => hub_not (h3.mp h)
    have hsub : lineF u b' ⊆ Finset.univ \ {a', c', d'} := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or]
      rw [hmem_lineF] at hx
      refine ⟨?_, ?_, ?_⟩
      · intro hxa; rw [hxa] at hx
        exact hua_not (adj_comm.mp ((mem_line_of_not_adj h12 hub hub_not hua.symm hab').mp hx).1)
      · intro hxc; rw [hxc] at hx
        exact huc_adj (adj_comm.mp ((mem_line_of_not_adj h12 hub hub_not huc.symm hbc'.symm).mp hx).1)
      · intro hxd; rw [hxd] at hx
        exact h24 (adj_comm.mp ((mem_line_of_not_adj h12 hub hub_not hud.symm hbd'.symm).mp hx).2)
    have h3card : ({a', c', d'} : Finset V).card = 3 := card_finset_three a' c' d' hac' had' hcd'
    have hle3 : (lineF u b').card ≤ 3 := by
      have := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn6_eq, h3card] at this
      exact this
    have hge4 : 4 ≤ (lineF u b').card := hL_ge4 u b' hub
    omega

private lemma twoDist_n6_L5_aux {V : Type} [MetricSpace V] [Fintype V] [DecidableEq V]
    (h12 : ∀ x y : V, x ≠ y → dist x y = 1 ∨ dist x y = 2)
    (hn6_eq : Fintype.card V = 6)
    (hftf : ∀ x y : V, x ≠ y → ¬ ∀ z : V, adj z x ↔ adj z y)
    (lineF : V → V → Finset V) (hmem_lineF : ∀ x y z : V, z ∈ lineF x y ↔ z ∈ line x y)
    (L : Finset V) (hL5 : L.card = 5) (a b c d : V)
    (haL : a ∈ L) (hbL : b ∈ L) (hcL : c ∈ L) (hdL : d ∈ L)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) (hcd : c ≠ d)
    (hab_n : ¬ adj a b) (hLab : lineF a b = L)
    (hac_e : adj a c) (hLac : lineF a c = L)
    (hbd_e : adj b d) (hLbd : lineF b d = L) : False := by
  have h4card : ({a, b, c, d} : Finset V).card = 4 :=
    card_finset_four a b c d hab hca.symm hda.symm hcb.symm hdb.symm hcd
  have hex_e : ∃ e ∈ L, e ∉ ({a, b, c, d} : Finset V) := by
    by_contra h; push Not at h
    have : L.card ≤ 4 := h4card ▸ Finset.card_le_card h
    omega
  obtain ⟨e, heL, he4⟩ := hex_e
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he4
  have hea : e ≠ a := he4.1
  have heb : e ≠ b := he4.2.1
  have hec : e ≠ c := he4.2.2.1
  have hed : e ≠ d := he4.2.2.2
  have hL_eq5 : L = {a, b, c, d, e} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact haL
      · exact hbL
      · exact hcL
      · exact hdL
      · exact heL
    · rw [card_finset_five a b c d e hab hca.symm hda.symm hea.symm
        hcb.symm hdb.symm heb.symm hcd hec.symm hed.symm, hL5]
  have hcomp1 : (Finset.univ \ L).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn6_eq, hL5]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcomp1
  have hcov6 : ∀ x : V, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = z := by
    intro x
    by_cases hxL : x ∈ L
    · rw [hL_eq5] at hxL; simp only [Finset.mem_insert, Finset.mem_singleton] at hxL; tauto
    · have : x ∈ Finset.univ \ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxL⟩
      rw [hz_eq, Finset.mem_singleton] at this
      tauto
  have hca_adj : adj c a := adj_comm.mp hac_e
  have hcb_adj : adj c b :=
    ((mem_line_of_not_adj h12 hab hab_n hca hcb).mp (by rw [← hmem_lineF, hLab]; exact hcL)).2
  have hda_adj : adj d a :=
    ((mem_line_of_not_adj h12 hab hab_n hda hdb).mp (by rw [← hmem_lineF, hLab]; exact hdL)).1
  have hdb_adj : adj d b := adj_comm.mp hbd_e
  have hea_adj : adj e a :=
    ((mem_line_of_not_adj h12 hab hab_n hea heb).mp (by rw [← hmem_lineF, hLab]; exact heL)).1
  have heb_adj : adj e b :=
    ((mem_line_of_not_adj h12 hab hab_n hea heb).mp (by rw [← hmem_lineF, hLab]; exact heL)).2
  have hdc_not : ¬ adj d c :=
    ((mem_line_of_adj h12 hac_e hda hcd.symm).mp (by rw [← hmem_lineF, hLac]; exact hdL)).mp hda_adj
  have hec_not : ¬ adj e c :=
    ((mem_line_of_adj h12 hac_e hea hec).mp (by rw [← hmem_lineF, hLac]; exact heL)).mp hea_adj
  have hed_not : ¬ adj e d :=
    ((mem_line_of_adj h12 hbd_e heb hed).mp (by rw [← hmem_lineF, hLbd]; exact heL)).mp heb_adj
  have htw_cd : (adj z c ↔ adj z d) → False := fun hzcd => by
    apply hftf c d hcd; intro x
    rcases hcov6 x with hx | hx | hx | hx | hx | hx <;> rw [hx]
    · exact iff_of_true (adj_comm.mp hca_adj) (adj_comm.mp hda_adj)
    · exact iff_of_true (adj_comm.mp hcb_adj) (adj_comm.mp hdb_adj)
    · exact iff_of_false (adj_irrefl c) (not_adj_symm hdc_not)
    · exact iff_of_false hdc_not (adj_irrefl d)
    · exact iff_of_false hec_not hed_not
    · exact hzcd
  have htw_ce : (adj z c ↔ adj z e) → False := fun hzce => by
    apply hftf c e hec.symm; intro x
    rcases hcov6 x with hx | hx | hx | hx | hx | hx <;> rw [hx]
    · exact iff_of_true (adj_comm.mp hca_adj) (adj_comm.mp hea_adj)
    · exact iff_of_true (adj_comm.mp hcb_adj) (adj_comm.mp heb_adj)
    · exact iff_of_false (adj_irrefl c) (not_adj_symm hec_not)
    · exact iff_of_false hdc_not (not_adj_symm hed_not)
    · exact iff_of_false hec_not (adj_irrefl e)
    · exact hzce
  have htw_de : (adj z d ↔ adj z e) → False := fun hzde => by
    apply hftf d e hed.symm; intro x
    rcases hcov6 x with hx | hx | hx | hx | hx | hx <;> rw [hx]
    · exact iff_of_true (adj_comm.mp hda_adj) (adj_comm.mp hea_adj)
    · exact iff_of_true (adj_comm.mp hdb_adj) (adj_comm.mp heb_adj)
    · exact iff_of_false (not_adj_symm hdc_not) (not_adj_symm hec_not)
    · exact iff_of_false (adj_irrefl d) (not_adj_symm hed_not)
    · exact iff_of_false hed_not (adj_irrefl e)
    · exact hzde
  by_cases hzc : adj z c <;> by_cases hzd : adj z d <;> by_cases hze : adj z e
  · exact htw_cd (iff_of_true hzc hzd)
  · exact htw_cd (iff_of_true hzc hzd)
  · exact htw_ce (iff_of_true hzc hze)
  · exact htw_de (iff_of_false hzd hze)
  · exact htw_de (iff_of_true hzd hze)
  · exact htw_ce (iff_of_false hzc hze)
  · exact htw_cd (iff_of_false hzc hzd)
  · exact htw_cd (iff_of_false hzc hzd)

private lemma twoDist_falseTwinFree {V : Type} [MetricSpace V] [Fintype V]
    (h12 : ∀ x y : V, x ≠ y → dist x y = 1 ∨ dist x y = 2)
    (hn6 : 6 ≤ Fintype.card V)
    (hnoU : ¬ ∃ x y : V, x ≠ y ∧ line x y = Set.univ)
    (hftf : ∀ x y : V, x ≠ y → ¬ ∀ z : V, adj z x ↔ adj z y) :
    Fintype.card V ≤ (lines V).ncard := by
  classical
  let lineF (x y : V) : Finset V := Finset.univ.filter (fun z => z ∈ line x y)
  have hmem_lineF : ∀ x y z : V, z ∈ lineF x y ↔ z ∈ line x y := by
    intro x y z; simp [lineF]
  let linesF : Finset (Finset V) :=
    ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V => p.1 ≠ p.2)).image (fun p => lineF p.1 p.2)
  have hcard_linesF : linesF.card = (lines V).ncard := by
    let g : Finset V → Set V := fun L => (L : Set V)
    have hginj : Function.Injective g := Finset.coe_injective
    have himg : (linesF.image g : Set (Set V)) = lines V := by
      ext M
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, linesF,
        Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, lines, Set.mem_ofPred_eq, g]
      constructor
      · rintro ⟨L, ⟨⟨x, y⟩, hxy, rfl⟩, rfl⟩
        refine ⟨x, y, hxy, ?_⟩
        ext z; simp [lineF]
      · rintro ⟨x, y, hxy, rfl⟩
        refine ⟨lineF x y, ⟨(x, y), hxy, rfl⟩, ?_⟩
        ext z; simp [lineF]
    rw [← himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ hginj]
  rw [← hcard_linesF]
  let Gen (L : Finset V) : Finset (V × V) :=
    (L ×ˢ L).filter (fun p => p.1 ≠ p.2 ∧ lineF p.1 p.2 = L)
  let NOrd (L : Finset V) : Finset (V × V) :=
    (L ×ˢ L).filter (fun p => p.1 ≠ p.2 ∧ ¬ adj p.1 p.2 ∧ lineF p.1 p.2 = L)
  let EOrd (L : Finset V) : Finset (V × V) :=
    (L ×ˢ L).filter (fun p => p.1 ≠ p.2 ∧ adj p.1 p.2 ∧ lineF p.1 p.2 = L)
  have hGen_split : ∀ L : Finset V, (Gen L).card = (NOrd L).card + (EOrd L).card := by
    intro L
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p
      simp only [Gen, NOrd, EOrd, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [NOrd, EOrd, Finset.mem_filter] at hp1 hp2
      exact hp1.2.2.1 hp2.2.2.1
  have hsum_gen : ∑ L ∈ linesF, (Gen L).card = Fintype.card V * (Fintype.card V - 1) := by
    let OffDiag := (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V => p.1 ≠ p.2)
    have hoff_card : OffDiag.card = Fintype.card V * (Fintype.card V - 1) := by
      have h1 : OffDiag = Finset.offDiag (Finset.univ : Finset V) := by
        ext p; simp [OffDiag, Finset.mem_offDiag]
      rw [h1, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_left_distrib, mul_one]
    rw [← hoff_card]
    have hfib : ∑ L ∈ linesF, (OffDiag.filter (fun p => lineF p.1 p.2 = L)).card = OffDiag.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, linesF, Finset.mem_image, OffDiag]
        constructor
        · rintro ⟨L, _, hp, _⟩; exact hp
        · intro hp; exact ⟨lineF p.1 p.2, ⟨p, hp, rfl⟩, hp, rfl⟩
      · intro L1 _ L2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2
        exact hne (hp1.2.symm.trans hp2.2)
    rw [← hfib]
    apply Finset.sum_congr rfl
    intro L _
    congr 1; ext p
    simp only [Gen, OffDiag, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hne, hEq⟩; exact ⟨hne, hEq⟩
    · rintro ⟨hne, hEq⟩
      refine ⟨⟨?_, ?_⟩, hne, hEq⟩
      · rw [← hEq, hmem_lineF]; exact mem_line_left p.1 p.2
      · rw [← hEq, hmem_lineF]; exact mem_line_right p.1 p.2
  have hN_uniq : ∀ L x y1 y2,
      (x ≠ y1 ∧ ¬ adj x y1 ∧ lineF x y1 = L) →
      (x ≠ y2 ∧ ¬ adj x y2 ∧ lineF x y2 = L) → y1 = y2 := by
    intro L x y1 y2 h1 h2
    by_contra hne
    have hy2_in : y2 ∈ line x y1 := by
      rw [← hmem_lineF, h1.2.2, ← h2.2.2, hmem_lineF]; exact mem_line_right x y2
    have hadj : adj y2 x := ((mem_line_of_not_adj h12 h1.1 h1.2.1 h2.1.symm (Ne.symm hne)).mp hy2_in).1
    exact h2.2.1 (adj_comm.mp hadj)
  have hN_props : ∀ L : Finset V, Even (NOrd L).card ∧ (NOrd L).card ≤ 2 * (L.card / 2) := by
    intro L
    let R (x y : V) : Prop := x ≠ y ∧ ¬ adj x y ∧ lineF x y = L
    have hsym : ∀ x y, R x y → R y x := fun x y ⟨hne, hna, hEq⟩ =>
      ⟨hne.symm, not_adj_symm hna, by rw [← hEq]; ext z; simp [hmem_lineF, line_comm]⟩
    exact card_matching_even_and_le L R hsym (fun x h => h.1 rfl) (hN_uniq L)
  have hE_uniq : ∀ L x y1 y2,
      (x ≠ y1 ∧ adj x y1 ∧ lineF x y1 = L) →
      (x ≠ y2 ∧ adj x y2 ∧ lineF x y2 = L) → y1 = y2 := by
    intro L x y1 y2 h1 h2
    by_contra hne
    have hy2_in : y2 ∈ line x y1 := by
      rw [← hmem_lineF, h1.2.2, ← h2.2.2, hmem_lineF]; exact mem_line_right x y2
    have hnot12 : ¬ adj y2 y1 :=
      ((mem_line_of_adj h12 h1.2.1 h2.1.symm (Ne.symm hne)).mp hy2_in).mp (adj_comm.mp h2.2.1)
    apply hftf y1 y2 hne
    intro z
    by_cases hzy1 : z = y1
    · rw [hzy1]; exact iff_of_false (adj_irrefl y1) (not_adj_symm hnot12)
    by_cases hzy2 : z = y2
    · rw [hzy2]; exact iff_of_false hnot12 (adj_irrefl y2)
    by_cases hzx : z = x
    · rw [hzx]; exact iff_of_true h1.2.1 h2.2.1
    have hiff : z ∈ line x y1 ↔ z ∈ line x y2 := by
      rw [← hmem_lineF, ← hmem_lineF, h1.2.2, h2.2.2]
    rw [mem_line_of_adj h12 h1.2.1 hzx hzy1, mem_line_of_adj h12 h2.2.1 hzx hzy2] at hiff
    tauto
  have hE_props : ∀ L : Finset V, Even (EOrd L).card ∧ (EOrd L).card ≤ 2 * (L.card / 2) := by
    intro L
    let R (x y : V) : Prop := x ≠ y ∧ adj x y ∧ lineF x y = L
    have hsym : ∀ x y, R x y → R y x := fun x y ⟨hne, ha, hEq⟩ =>
      ⟨hne.symm, adj_comm.mp ha, by rw [← hEq]; ext z; simp [hmem_lineF, line_comm]⟩
    exact card_matching_even_and_le L R hsym (fun x h => h.1 rfl) (hE_uniq L)
  have hinter_hit : ∀ L u w x y,
      (u, w) ∈ NOrd L → (x, y) ∈ EOrd L → x = u ∨ x = w ∨ y = u ∨ y = w := by
    intro L u w x y hN hE
    simp only [NOrd, EOrd, Finset.mem_filter, Finset.mem_product] at hN hE
    by_contra h
    push Not at h
    obtain ⟨hxu, hxw, hyu, hyw⟩ := h
    have hx_in : x ∈ line u w := by rw [← hmem_lineF, hN.2.2.2]; exact hE.1.1
    have hy_in : y ∈ line u w := by rw [← hmem_lineF, hN.2.2.2]; exact hE.1.2
    have hux : adj u x := adj_comm.mp ((mem_line_of_not_adj h12 hN.2.1 hN.2.2.1 hxu hxw).mp hx_in).1
    have huy : adj u y := adj_comm.mp ((mem_line_of_not_adj h12 hN.2.1 hN.2.2.1 hyu hyw).mp hy_in).1
    have hu_in : u ∈ line x y := by rw [← hmem_lineF, hE.2.2.2]; exact hN.1.1
    have hcontra := (mem_line_of_adj h12 hE.2.2.1 hxu.symm hyu.symm).mp hu_in
    exact hcontra.mp hux huy
  have hinter_not_both : ∀ L x x' y y', 5 ≤ L.card →
      (x, x') ∈ NOrd L → (y, y') ∈ NOrd L → (x, y) ∉ EOrd L := by
    intro L x x' y y' hL5 hNx hNy hExy
    simp only [NOrd, EOrd, Finset.mem_filter, Finset.mem_product] at hNx hNy hExy
    have h4 : ({x, x', y, y'} : Finset V).card ≤ 4 := by
      calc ({x, x', y, y'} : Finset V).card ≤ ({x', y, y'} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({y, y'} : Finset V).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({y'} : Finset V).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    have hex : ∃ z ∈ L, z ∉ ({x, x', y, y'} : Finset V) := by
      by_contra h; push Not at h
      have : L.card ≤ ({x, x', y, y'} : Finset V).card := Finset.card_le_card h
      omega
    obtain ⟨z, hzL, hz4⟩ := hex
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz4
    obtain ⟨hzx, hzx', hzy, hzy'⟩ := hz4
    have hzx_adj : adj z x :=
      ((mem_line_of_not_adj h12 hNx.2.1 hNx.2.2.1 hzx hzx').mp (by rw [← hmem_lineF, hNx.2.2.2]; exact hzL)).1
    have hzy_adj : adj z y :=
      ((mem_line_of_not_adj h12 hNy.2.1 hNy.2.2.1 hzy hzy').mp (by rw [← hmem_lineF, hNy.2.2.2]; exact hzL)).1
    have hz_in : z ∈ line x y := by rw [← hmem_lineF, hExy.2.2.2]; exact hzL
    exact ((mem_line_of_adj h12 hExy.2.2.1 hzx hzy).mp hz_in).mp hzx_adj hzy_adj
  -- Helper: if 3 ≤ (NOrd L).card and 5 ≤ L.card, then EOrd L = ∅
  have hE_empty_of_Nge3 : ∀ L : Finset V, 5 ≤ L.card → 3 ≤ (NOrd L).card → EOrd L = ∅ := by
    intro L hL5 hN3
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ hxy
    obtain ⟨⟨u, w⟩, huw⟩ := Finset.card_pos.mp (by omega : 0 < (NOrd L).card)
    have hex2 : ∃ p ∈ NOrd L, p ≠ (u, w) ∧ p ≠ (w, u) := by
      by_contra h; push Not at h
      have hsub : NOrd L ⊆ {(u, w), (w, u)} := fun p hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : p = (u, w)
        · exact Or.inl h1
        · exact Or.inr (h p hp h1)
      have : (NOrd L).card ≤ 2 := le_trans (Finset.card_le_card hsub) Finset.card_le_two
      omega
    obtain ⟨⟨u', w'⟩, huw', hne1, hne2⟩ := hex2
    have huw_f := huw; have huw'_f := huw'
    simp only [NOrd, Finset.mem_filter, Finset.mem_product] at huw_f huw'_f
    have hwu : w ≠ u ∧ ¬ adj w u ∧ lineF w u = L :=
      ⟨huw_f.2.1.symm, not_adj_symm huw_f.2.2.1, by rw [← huw_f.2.2.2]; ext z; simp [hmem_lineF, line_comm]⟩
    have hw'u' : w' ≠ u' ∧ ¬ adj w' u' ∧ lineF w' u' = L :=
      ⟨huw'_f.2.1.symm, not_adj_symm huw'_f.2.2.1, by rw [← huw'_f.2.2.2]; ext z; simp [hmem_lineF, line_comm]⟩
    have hu'_not : u' ≠ u ∧ u' ≠ w := ⟨
      fun h => hne1 (Prod.ext h (hN_uniq L u' w' w huw'_f.2 (h ▸ huw_f.2))),
      fun h => hne2 (Prod.ext h (hN_uniq L u' w' u huw'_f.2 (h ▸ hwu)))⟩
    have hw'_not : w' ≠ u ∧ w' ≠ w := ⟨
      fun h => hne2 (Prod.ext (hN_uniq L w' u' w hw'u' (h ▸ huw_f.2)) h),
      fun h => hne1 (Prod.ext (hN_uniq L w' u' u hw'u' (h ▸ hwu)) h)⟩
    have hwu_mem : (w, u) ∈ NOrd L := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huw_f.1.2, huw_f.1.1⟩, hwu⟩
    have hw'u'_mem : (w', u') ∈ NOrd L := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huw'_f.1.2, huw'_f.1.1⟩, hw'u'⟩
    have hyx_mem : (y, x) ∈ EOrd L := by
      simp only [EOrd, Finset.mem_filter, Finset.mem_product] at hxy ⊢
      exact ⟨⟨hxy.1.2, hxy.1.1⟩, hxy.2.1.symm, adj_comm.mp hxy.2.2.1,
        by rw [← hxy.2.2.2]; ext z; simp [hmem_lineF, line_comm]⟩
    have hh1 := hinter_hit L u w x y huw hxy
    have hh2 := hinter_hit L u' w' x y huw' hxy
    rcases hh1 with h1 | h1 | h1 | h1 <;> rcases hh2 with h2 | h2 | h2 | h2
    · exact hu'_not.1 (h2.symm.trans h1)
    · exact hw'_not.1 (h2.symm.trans h1)
    · rw [h1, h2] at hxy; exact hinter_not_both L u w u' w' hL5 huw huw' hxy
    · rw [h1, h2] at hxy; exact hinter_not_both L u w w' u' hL5 huw hw'u'_mem hxy
    · exact hu'_not.2 (h2.symm.trans h1)
    · exact hw'_not.2 (h2.symm.trans h1)
    · rw [h1, h2] at hxy; exact hinter_not_both L w u u' w' hL5 hwu_mem huw' hxy
    · rw [h1, h2] at hxy; exact hinter_not_both L w u w' u' hL5 hwu_mem hw'u'_mem hxy
    · rw [h1, h2] at hyx_mem; exact hinter_not_both L u w u' w' hL5 huw huw' hyx_mem
    · rw [h1, h2] at hyx_mem; exact hinter_not_both L u w w' u' hL5 huw hw'u'_mem hyx_mem
    · exact hu'_not.1 (h2.symm.trans h1)
    · exact hw'_not.1 (h2.symm.trans h1)
    · rw [h1, h2] at hyx_mem; exact hinter_not_both L w u u' w' hL5 hwu_mem huw' hyx_mem
    · rw [h1, h2] at hyx_mem; exact hinter_not_both L w u w' u' hL5 hwu_mem hw'u'_mem hyx_mem
    · exact hu'_not.2 (h2.symm.trans h1)
    · exact hw'_not.2 (h2.symm.trans h1)
  have hGen_bound_ge5 : ∀ L : Finset V, 5 ≤ L.card →
      (Gen L).card ≤ max 6 (2 * (L.card / 2)) := by
    intro L hL5
    rw [hGen_split L]
    by_cases hN0 : (NOrd L).card = 0
    · have := (hE_props L).2; omega
    by_cases hN2 : (NOrd L).card ≤ 2
    · obtain ⟨⟨u, w⟩, huw⟩ := Finset.card_pos.mp (by omega : 0 < (NOrd L).card)
      let E1 := (EOrd L).filter (fun p => p.1 = u ∨ p.1 = w)
      let E2 := (EOrd L).filter (fun p => p.2 = u ∨ p.2 = w)
      have hEsub : EOrd L ⊆ E1 ∪ E2 := by
        intro ⟨x, y⟩ hxy
        simp only [Finset.mem_union, E1, E2, Finset.mem_filter]
        have := hinter_hit L u w x y huw hxy
        tauto
      have hE1_le : E1.card ≤ 2 := by
        have himg : (E1.image Prod.fst).card ≤ ({u, w} : Finset V).card := by
          apply Finset.card_le_card
          intro a ha
          obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp ha
          simp only [E1, Finset.mem_filter] at hxy
          simp [hxy.2]
        have hEq : E1.card = (E1.image Prod.fst).card := by
          symm; apply Finset.card_image_of_injOn
          intro p1 hp1 p2 hp2 heq
          simp only [Finset.mem_coe, E1, EOrd, Finset.mem_filter] at hp1 hp2
          exact Prod.ext heq (hE_uniq L p1.1 p1.2 p2.2 hp1.1.2 (heq ▸ hp2.1.2))
        have h2 : ({u, w} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      have hE2_le : E2.card ≤ 2 := by
        have himg : (E2.image Prod.snd).card ≤ ({u, w} : Finset V).card := by
          apply Finset.card_le_card
          intro a ha
          obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp ha
          simp only [E2, Finset.mem_filter] at hxy
          simp [hxy.2]
        have hEq : E2.card = (E2.image Prod.snd).card := by
          symm; apply Finset.card_image_of_injOn
          intro p1 hp1 p2 hp2 heq
          simp only [Finset.mem_coe, E2, EOrd, Finset.mem_filter] at hp1 hp2
          have hs1 : p1.2 ≠ p1.1 ∧ adj p1.2 p1.1 ∧ lineF p1.2 p1.1 = L :=
            ⟨hp1.1.2.1.symm, adj_comm.mp hp1.1.2.2.1, by rw [← hp1.1.2.2.2]; ext z; simp [hmem_lineF, line_comm]⟩
          have hs2 : p2.2 ≠ p2.1 ∧ adj p2.2 p2.1 ∧ lineF p2.2 p2.1 = L :=
            ⟨hp2.1.2.1.symm, adj_comm.mp hp2.1.2.2.1, by rw [← hp2.1.2.2.2]; ext z; simp [hmem_lineF, line_comm]⟩
          exact Prod.ext (hE_uniq L p1.2 p1.1 p2.1 hs1 (heq ▸ hs2)) heq
        have h2 : ({u, w} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      have hEle4 : (EOrd L).card ≤ 4 := by
        calc (EOrd L).card ≤ (E1 ∪ E2).card := Finset.card_le_card hEsub
          _ ≤ E1.card + E2.card := Finset.card_union_le _ _
          _ ≤ 4 := by omega
      omega
    · rw [hE_empty_of_Nge3 L hL5 (by omega), Finset.card_empty, add_zero]
      have := (hN_props L).2; omega
  have hL_lt_n : ∀ L ∈ linesF, L.card ≤ Fintype.card V - 1 := by
    intro L hL
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := Finset.mem_image.mp hL
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    have hne : lineF x y ≠ Finset.univ := by
      intro huniv
      apply hnoU
      refine ⟨x, y, hp, ?_⟩
      ext z; simp only [Set.mem_univ, ← hmem_lineF, huniv, Finset.mem_univ]
    have hlt : (lineF x y).card < Fintype.card V := by
      rw [← Finset.card_univ]
      exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
    dsimp only; omega
  -- Case A: n ≥ 9
  by_cases hn9 : 9 ≤ Fintype.card V
  · have hbound : ∀ L ∈ linesF, (Gen L).card ≤ Fintype.card V - 1 := by
      intro L hL
      have hLn := hL_lt_n L hL
      by_cases h5 : 5 ≤ L.card
      · have := hGen_bound_ge5 L h5; omega
      · rw [hGen_split L]; have := (hN_props L).2; have := (hE_props L).2; omega
    have hle : Fintype.card V * (Fintype.card V - 1) ≤ linesF.card * (Fintype.card V - 1) := by
      rw [← hsum_gen]
      calc ∑ L ∈ linesF, (Gen L).card ≤ ∑ _L ∈ linesF, (Fintype.card V - 1) := Finset.sum_le_sum hbound
        _ = linesF.card * (Fintype.card V - 1) := by simp
    exact Nat.le_of_mul_le_mul_right hle (by omega)
  -- Now 6 ≤ n ≤ 8!
  by_cases hbig : ∃ L ∈ linesF, 7 ≤ (Gen L).card
  · obtain ⟨L, hL, hGen7⟩ := hbig
    have hLn := hL_lt_n L hL
    have hL4 : L.card = 4 := by
      by_cases h5 : 5 ≤ L.card
      · have := hGen_bound_ge5 L h5; omega
      · rw [hGen_split L] at hGen7; have := (hN_props L).2; have := (hE_props L).2; omega
    have hN_le4 : (NOrd L).card ≤ 4 := by have := (hN_props L).2; rw [hL4] at this; omega
    have hE_le4 : (EOrd L).card ≤ 4 := by have := (hE_props L).2; rw [hL4] at this; omega
    obtain ⟨mN, hmN⟩ := (hN_props L).1
    obtain ⟨mE, hmE⟩ := (hE_props L).1
    have hN4 : (NOrd L).card = 4 := by rw [hGen_split L] at hGen7; omega
    have hE4 : (EOrd L).card = 4 := by rw [hGen_split L] at hGen7; omega
    obtain ⟨⟨a, c⟩, hac_mem⟩ := Finset.card_pos.mp (by omega : 0 < (NOrd L).card)
    have hex_bd : ∃ p ∈ NOrd L, p ≠ (a, c) ∧ p ≠ (c, a) := by
      by_contra h; push Not at h
      have hsub : NOrd L ⊆ {(a, c), (c, a)} := fun p hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : p = (a, c)
        · exact Or.inl h1
        · exact Or.inr (h p hp h1)
      have : (NOrd L).card ≤ 2 := le_trans (Finset.card_le_card hsub) Finset.card_le_two
      omega
    obtain ⟨⟨b, d⟩, hbd_mem, hne1, hne2⟩ := hex_bd
    simp only [NOrd, Finset.mem_filter, Finset.mem_product] at hac_mem hbd_mem
    have hca : c ≠ a ∧ ¬ adj c a ∧ lineF c a = L :=
      ⟨hac_mem.2.1.symm, not_adj_symm hac_mem.2.2.1,
        by rw [← hac_mem.2.2.2]; ext z; simp [hmem_lineF, line_comm]⟩
    have hdb : d ≠ b ∧ ¬ adj d b ∧ lineF d b = L :=
      ⟨hbd_mem.2.1.symm, not_adj_symm hbd_mem.2.2.1,
        by rw [← hbd_mem.2.2.2]; ext z; simp [hmem_lineF, line_comm]⟩
    have hab : a ≠ b := fun h => hne1 (Prod.ext h.symm (hN_uniq L a d c (h ▸ hbd_mem.2) hac_mem.2))
    have hbc : b ≠ c := fun h => hne2 (Prod.ext h (hN_uniq L b d a hbd_mem.2 (h ▸ hca)))
    have had : a ≠ d := fun h => hne2 (Prod.ext (hN_uniq L a b c (h ▸ hdb) hac_mem.2) h.symm)
    have hcd : c ≠ d := fun h => hne1 (Prod.ext (hN_uniq L c b a (h ▸ hdb) hca) h.symm)
    have hL_eq_fin : L = {a, b, c, d} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hac_mem.1.1
        · exact hbd_mem.1.1
        · exact hac_mem.1.2
        · exact hbd_mem.1.2
      · rw [card_finset_four a b c d hab hac_mem.2.1 had hbc hbd_mem.2.1 hcd, hL4]
    have hL_coe : (L : Set V) = {a, b, c, d} := by
      rw [hL_eq_fin]; ext u; simp
    have hLine_eq : ∀ u v, lineF u v = L → line u v = (L : Set V) := by
      intro u v h; ext z; rw [← hmem_lineF, h]; rfl
    -- (EOrd L).image Prod.fst = L (both card 4, subset)
    have hE_img : (EOrd L).image Prod.fst = L := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · have hEq : ((EOrd L).image Prod.fst).card = (EOrd L).card := by
          apply Finset.card_image_of_injOn
          intro p1 hp1 p2 hp2 heq
          simp only [Finset.mem_coe, EOrd, Finset.mem_filter] at hp1 hp2
          exact Prod.ext heq (hE_uniq L p1.1 p1.2 p2.2 hp1.2 (heq ▸ hp2.2))
        rw [hEq, hE4, hL4]
    have ha_img : a ∈ (EOrd L).image Prod.fst := by rw [hE_img]; exact hac_mem.1.1
    have hc_img : c ∈ (EOrd L).image Prod.fst := by rw [hE_img]; exact hac_mem.1.2
    obtain ⟨⟨a0, x⟩, hax_E, ha0⟩ := Finset.mem_image.mp ha_img
    obtain ⟨⟨c0, y⟩, hcy_E, hc0⟩ := Finset.mem_image.mp hc_img
    dsimp only at ha0 hc0; rw [ha0] at hax_E; rw [hc0] at hcy_E
    simp only [EOrd, Finset.mem_filter, Finset.mem_product] at hax_E hcy_E
    have hxy_ne : x ≠ y := by
      intro h; subst h
      have hxa : x ≠ a ∧ adj x a ∧ lineF x a = L :=
        ⟨hax_E.2.1.symm, adj_comm.mp hax_E.2.2.1, by rw [← hax_E.2.2.2]; ext z; simp [hmem_lineF, line_comm]⟩
      have hxc : x ≠ c ∧ adj x c ∧ lineF x c = L :=
        ⟨hcy_E.2.1.symm, adj_comm.mp hcy_E.2.2.1, by rw [← hcy_E.2.2.2]; ext z; simp [hmem_lineF, line_comm]⟩
      exact hac_mem.2.1 (hE_uniq L x a c hxa hxc)
    have hx_bd : x = b ∨ x = d := by
      have hxL : x ∈ ({a, b, c, d} : Finset V) := hL_eq_fin ▸ hax_E.1.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxL
      rcases hxL with h | h | h | h
      · exact absurd h.symm hax_E.2.1
      · exact Or.inl h
      · exact absurd (h ▸ hax_E.2.2.1) hac_mem.2.2.1
      · exact Or.inr h
    have hy_bd : y = b ∨ y = d := by
      have hyL : y ∈ ({a, b, c, d} : Finset V) := hL_eq_fin ▸ hcy_E.1.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyL
      rcases hyL with h | h | h | h
      · exact absurd (adj_comm.mp (h ▸ hcy_E.2.2.1)) hac_mem.2.2.1
      · exact Or.inl h
      · exact absurd h.symm hcy_E.2.1
      · exact Or.inr h
    have h8_card : 8 ≤ (lines V).ncard := by
      rcases hx_bd with rfl | rfl <;> rcases hy_bd with rfl | rfl
      · exact absurd rfl hxy_ne
      · exact twoDist_C4_eight_lines h12 hnoU hftf a x c y hab hac_mem.2.1 had hbc hbd_mem.2.1 hcd
          hac_mem.2.2.1 hbd_mem.2.2.1 hax_E.2.2.1 hcy_E.2.2.1 (L : Set V) hL_coe
          (hLine_eq a c hac_mem.2.2.2) (hLine_eq x y hbd_mem.2.2.2)
          (hLine_eq a x hax_E.2.2.2) (hLine_eq c y hcy_E.2.2.2)
      · have hL_perm2 : (L : Set V) = {a, x, c, y} := by
          rw [hL_coe]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
        exact twoDist_C4_eight_lines h12 hnoU hftf a x c y had hac_mem.2.1 hab hcd.symm hbd_mem.2.1.symm hbc.symm
          hac_mem.2.2.1 (not_adj_symm hbd_mem.2.2.1) hax_E.2.2.1 hcy_E.2.2.1 (L : Set V) hL_perm2
          (hLine_eq a c hac_mem.2.2.2) (hLine_eq x y hdb.2.2)
          (hLine_eq a x hax_E.2.2.2) (hLine_eq c y hcy_E.2.2.2)
      · exact absurd rfl hxy_ne
    rw [hcard_linesF]; omega
  push Not at hbig
  have hGen6 : ∀ L ∈ linesF, (Gen L).card ≤ 6 := fun L hL => Nat.lt_succ_iff.mp (hbig L hL)
  have hle6 : Fintype.card V * (Fintype.card V - 1) ≤ linesF.card * 6 := by
    rw [← hsum_gen]
    calc ∑ L ∈ linesF, (Gen L).card ≤ ∑ _L ∈ linesF, 6 := Finset.sum_le_sum hGen6
      _ = linesF.card * 6 := by simp
  by_cases hn7 : 7 ≤ Fintype.card V
  · have h78 : Fintype.card V = 7 ∨ Fintype.card V = 8 := by omega
    rcases h78 with h | h <;> rw [h] at hle6 ⊢ <;> omega
  -- Remaining case: n = 6!
  have hn6_eq : Fintype.card V = 6 := by omega
  by_contra hlt6
  have hcards5 : linesF.card ≤ 5 := by omega
  have hGen_eq6 : ∀ L ∈ linesF, (Gen L).card = 6 := by
    intro L hL
    by_contra hne6
    have hlt : (Gen L).card < 6 := lt_of_le_of_ne (hGen6 L hL) hne6
    have hsum_lt : ∑ M ∈ linesF, (Gen M).card < ∑ _M ∈ linesF, 6 :=
      Finset.sum_lt_sum hGen6 ⟨L, hL, hlt⟩
    rw [hsum_gen, hn6_eq] at hsum_lt
    simp only [Finset.sum_const, smul_eq_mul] at hsum_lt
    omega
  have hL_ge4 : ∀ L ∈ linesF, 4 ≤ L.card := by
    intro L hL
    have h6 := hGen_eq6 L hL
    rw [hGen_split L] at h6
    have := (hN_props L).2; have := (hE_props L).2; omega
  have hlines_ne : linesF.Nonempty := by
    rw [hn6_eq] at hle6
    exact Finset.card_pos.mp (by omega)
  obtain ⟨L, hL⟩ := hlines_ne
  have hLn := hL_lt_n L hL
  have hL45 : L.card = 4 ∨ L.card = 5 := by have := hL_ge4 L hL; omega
  have hGenL6 : (Gen L).card = 6 := hGen_eq6 L hL
  rcases hL45 with hL4 | hL5
  · -- Subcase L.card = 4
    have hNE_sum : (NOrd L).card + (EOrd L).card = 6 := by rw [← hGen_split L, hGenL6]
    have hN4 : (NOrd L).card ≤ 4 := by have := (hN_props L).2; rw [hL4] at this; omega
    have hE4 : (EOrd L).card ≤ 4 := by have := (hE_props L).2; rw [hL4] at this; omega
    obtain ⟨mN, hmN⟩ := (hN_props L).1
    have hcases : ((NOrd L).card = 4 ∧ (EOrd L).card = 2) ∨ ((NOrd L).card = 2 ∧ (EOrd L).card = 4) := by
      omega
    rcases hcases with ⟨hN_eq4, hE_eq2⟩ | ⟨hN_eq2, hE_eq4⟩
    · -- |NOrd| = 4, |EOrd| = 2
      obtain ⟨⟨a, c⟩, hac_mem⟩ := Finset.card_pos.mp (by omega : 0 < (NOrd L).card)
      have hex_bd : ∃ p ∈ NOrd L, p ≠ (a, c) ∧ p ≠ (c, a) := by
        by_contra h; push Not at h
        have hsub : NOrd L ⊆ {(a, c), (c, a)} := fun p hp => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases h1 : p = (a, c)
          · exact Or.inl h1
          · exact Or.inr (h p hp h1)
        have : (NOrd L).card ≤ 2 := le_trans (Finset.card_le_card hsub) Finset.card_le_two
        omega
      obtain ⟨⟨b, d⟩, hbd_mem, hne1, hne2⟩ := hex_bd
      simp only [NOrd, Finset.mem_filter, Finset.mem_product] at hac_mem hbd_mem
      have hca : c ≠ a ∧ ¬ adj c a ∧ lineF c a = L :=
        ⟨hac_mem.2.1.symm, not_adj_symm hac_mem.2.2.1,
          by rw [← hac_mem.2.2.2]; ext z; simp [hmem_lineF, line_comm]⟩
      have hdb : d ≠ b ∧ ¬ adj d b ∧ lineF d b = L :=
        ⟨hbd_mem.2.1.symm, not_adj_symm hbd_mem.2.2.1,
          by rw [← hbd_mem.2.2.2]; ext z; simp [hmem_lineF, line_comm]⟩
      have hab : a ≠ b := fun h => hne1 (Prod.ext h.symm (hN_uniq L a d c (h ▸ hbd_mem.2) hac_mem.2))
      have hbc : b ≠ c := fun h => hne2 (Prod.ext h (hN_uniq L b d a hbd_mem.2 (h ▸ hca)))
      have had : a ≠ d := fun h => hne2 (Prod.ext (hN_uniq L a b c (h ▸ hdb) hac_mem.2) h.symm)
      have hcd : c ≠ d := fun h => hne1 (Prod.ext (hN_uniq L c b a (h ▸ hdb) hca) h.symm)
      have hL_eq_fin : L = {a, b, c, d} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact hac_mem.1.1
          · exact hbd_mem.1.1
          · exact hac_mem.1.2
          · exact hbd_mem.1.2
        · rw [card_finset_four a b c d hab hac_mem.2.1 had hbc hbd_mem.2.1 hcd, hL4]
      have hL_ge4' : ∀ x y : V, x ≠ y → 4 ≤ (lineF x y).card := fun x y hxy =>
        hL_ge4 (lineF x y) (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hxy⟩, rfl⟩)
      have hsub_i : ∀ a' b' c' d' : V,
          a' ≠ b' → a' ≠ c' → a' ≠ d' → b' ≠ c' → b' ≠ d' → c' ≠ d' →
          L = {a', b', c', d'} →
          ¬ adj a' c' → lineF a' c' = L → ¬ adj b' d' → lineF b' d' = L →
          adj a' b' → lineF a' b' = L → lineF c' d' ≠ L → False :=
        fun a' b' c' d' hab' hac' had' hbc' hbd' hcd' hLeq h13 hL13 h24 hL24 h12e hL12 hL34_ne =>
          twoDist_n6_L4_sub1_aux h12 hn6_eq lineF hmem_lineF hL_ge4' L a' b' c' d' hab' hac' had' hbc' hbd' hcd'
            hLeq h13 hL13 h24 hL24 h12e hL12 hL34_ne
      obtain ⟨⟨u, v⟩, huv_E⟩ := Finset.card_pos.mp (by omega : 0 < (EOrd L).card)
      have hE_eq_pair : EOrd L = {(u, v), (v, u)} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact huv_E
          · simp only [EOrd, Finset.mem_filter, Finset.mem_product] at huv_E ⊢
            exact ⟨⟨huv_E.1.2, huv_E.1.1⟩, huv_E.2.1.symm, adj_comm.mp huv_E.2.2.1,
              by rw [← huv_E.2.2.2]; ext z; simp [hmem_lineF, line_comm]⟩
        · simp only [EOrd, Finset.mem_filter] at huv_E
          have hne_pair : (u, v) ≠ (v, u) := fun h => huv_E.2.1 (congrArg Prod.fst h)
          rw [Finset.card_pair hne_pair, hE_eq2]
      have hfl_sym : ∀ p q, lineF p q = L → lineF q p = L := fun p q h => by
        rw [← h]; ext z; simp [hmem_lineF, line_comm]
      -- Swap (u, v) if needed so x ∈ {a, c} and y ∈ {b, d}
      have hex_xy : ∃ x y : V, (x = a ∨ x = c) ∧ (y = b ∨ y = d) ∧
          adj x y ∧ lineF x y = L ∧ EOrd L = {(x, y), (y, x)} := by
        simp only [EOrd, Finset.mem_filter, Finset.mem_product] at huv_E
        have huL : u ∈ ({a, b, c, d} : Finset V) := hL_eq_fin ▸ huv_E.1.1
        have hvL : v ∈ ({a, b, c, d} : Finset V) := hL_eq_fin ▸ huv_E.1.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at huL hvL
        have hpair_sw : ({(u, v), (v, u)} : Finset (V × V)) = {(v, u), (u, v)} := Finset.pair_comm _ _
        rcases huL with hu | hu | hu | hu
        · rcases hvL with hv | hv | hv | hv
          · exact absurd (hu.trans hv.symm) huv_E.2.1
          · exact ⟨u, v, Or.inl hu, Or.inl hv, huv_E.2.2.1, huv_E.2.2.2, hE_eq_pair⟩
          · exact absurd (hu ▸ hv ▸ huv_E.2.2.1) hac_mem.2.2.1
          · exact ⟨u, v, Or.inl hu, Or.inr hv, huv_E.2.2.1, huv_E.2.2.2, hE_eq_pair⟩
        · rcases hvL with hv | hv | hv | hv
          · exact ⟨v, u, Or.inl hv, Or.inl hu, adj_comm.mp huv_E.2.2.1, hfl_sym _ _ huv_E.2.2.2, hE_eq_pair.trans hpair_sw⟩
          · exact absurd (hu.trans hv.symm) huv_E.2.1
          · exact ⟨v, u, Or.inr hv, Or.inl hu, adj_comm.mp huv_E.2.2.1, hfl_sym _ _ huv_E.2.2.2, hE_eq_pair.trans hpair_sw⟩
          · exact absurd (hu ▸ hv ▸ huv_E.2.2.1) hbd_mem.2.2.1
        · rcases hvL with hv | hv | hv | hv
          · exact absurd (adj_comm.mp (hu ▸ hv ▸ huv_E.2.2.1)) hac_mem.2.2.1
          · exact ⟨u, v, Or.inr hu, Or.inl hv, huv_E.2.2.1, huv_E.2.2.2, hE_eq_pair⟩
          · exact absurd (hu.trans hv.symm) huv_E.2.1
          · exact ⟨u, v, Or.inr hu, Or.inr hv, huv_E.2.2.1, huv_E.2.2.2, hE_eq_pair⟩
        · rcases hvL with hv | hv | hv | hv
          · exact ⟨v, u, Or.inl hv, Or.inr hu, adj_comm.mp huv_E.2.2.1, hfl_sym _ _ huv_E.2.2.2, hE_eq_pair.trans hpair_sw⟩
          · exact absurd (adj_comm.mp (hu ▸ hv ▸ huv_E.2.2.1)) hbd_mem.2.2.1
          · exact ⟨v, u, Or.inr hv, Or.inr hu, adj_comm.mp huv_E.2.2.1, hfl_sym _ _ huv_E.2.2.2, hE_eq_pair.trans hpair_sw⟩
          · exact absurd (hu.trans hv.symm) huv_E.2.1
      obtain ⟨x, y, hxac, hybd, hxy_e, hLxy, hE_xy⟩ := hex_xy
      have hnot_in_E : ∀ p q, p ∈ L → q ∈ L → p ≠ q → adj p q →
          p ≠ x → p ≠ y → lineF p q ≠ L := by
        intro p q hp hq hpq hadj h1 h2 hEq
        have hmem : (p, q) ∈ EOrd L := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq, hadj, hEq⟩
        rw [hE_xy] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h, _⟩ | ⟨h, _⟩
        · exact h1 h
        · exact h2 h
      have h14 : adj a d := adj_comm.mp
        ((mem_line_of_not_adj h12 hac_mem.2.1 hac_mem.2.2.1 had.symm hcd.symm).mp (by rw [← hmem_lineF, hac_mem.2.2.2, hL_eq_fin]; simp)).1
      have h23 : adj b c := adj_comm.mp
        ((mem_line_of_not_adj h12 hbd_mem.2.1 hbd_mem.2.2.1 hbc.symm hcd).mp (by rw [← hmem_lineF, hbd_mem.2.2.2, hL_eq_fin]; simp)).1
      have h12e : adj a b := adj_comm.mp
        ((mem_line_of_not_adj h12 hac_mem.2.1 hac_mem.2.2.1 hab.symm hbc).mp (by rw [← hmem_lineF, hac_mem.2.2.2, hL_eq_fin]; simp)).1
      have h34e : adj c d :=
        ((mem_line_of_not_adj h12 hbd_mem.2.1 hbd_mem.2.2.1 hbc.symm hcd).mp (by rw [← hmem_lineF, hbd_mem.2.2.2, hL_eq_fin]; simp)).2
      have hL_perm : ∀ p1 p2 p3 p4 : V,
          (∀ z : V, (z = a ∨ z = b ∨ z = c ∨ z = d) ↔ (z = p1 ∨ z = p2 ∨ z = p3 ∨ z = p4)) →
          L = {p1, p2, p3, p4} := by
        intro p1 p2 p3 p4 hiff; rw [hL_eq_fin]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hiff z
      rcases hxac with hxa | hxc <;> rcases hybd with hyb | hyd
      · rw [hxa, hyb] at hLxy hE_xy
        exact hsub_i a b c d hab hac_mem.2.1 had hbc hbd_mem.2.1 hcd hL_eq_fin
          hac_mem.2.2.1 hac_mem.2.2.2 hbd_mem.2.2.1 hbd_mem.2.2.2 h12e hLxy
          (hnot_in_E c d hac_mem.1.2 hbd_mem.1.2 hcd h34e (hxa ▸ hac_mem.2.1.symm) (hyb ▸ hbc.symm))
      · rw [hxa, hyd] at hLxy hE_xy
        exact hsub_i a d c b had hac_mem.2.1 hab hcd.symm hbd_mem.2.1.symm hbc.symm
          (hL_perm a d c b (fun z => ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩))
          hac_mem.2.2.1 hac_mem.2.2.2 hdb.2.1 hdb.2.2 h14 hLxy
          (hnot_in_E c b hac_mem.1.2 hbd_mem.1.1 hbc.symm (adj_comm.mp h23) (hxa ▸ hac_mem.2.1.symm) (hyd ▸ hcd))
      · rw [hxc, hyb] at hLxy hE_xy
        exact hsub_i c b a d hbc.symm hac_mem.2.1.symm hcd hab.symm hbd_mem.2.1 had
          (hL_perm c b a d (fun z => ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩))
          hca.2.1 hca.2.2 hbd_mem.2.2.1 hbd_mem.2.2.2 (adj_comm.mp h23) hLxy
          (hnot_in_E a d hac_mem.1.1 hbd_mem.1.2 had h14 (hxc ▸ hac_mem.2.1) (hyb ▸ hab))
      · rw [hxc, hyd] at hLxy hE_xy
        exact hsub_i c d a b hcd hac_mem.2.1.symm hbc.symm had.symm hbd_mem.2.1.symm hab
          (hL_perm c d a b (fun z => ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩))
          hca.2.1 hca.2.2 hdb.2.1 hdb.2.2 h34e hLxy
          (hnot_in_E a b hac_mem.1.1 hbd_mem.1.1 hab h12e (hxc ▸ hac_mem.2.1) (hyd ▸ had))
    · -- |NOrd| = 2, |EOrd| = 4: (EOrd L).image Prod.fst = L gives c, d directly!
      obtain ⟨⟨a, b⟩, hab_N⟩ := Finset.card_pos.mp (by omega : 0 < (NOrd L).card)
      have hN_eq_pair : NOrd L = {(a, b), (b, a)} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact hab_N
          · simp only [NOrd, Finset.mem_filter, Finset.mem_product] at hab_N ⊢
            exact ⟨⟨hab_N.1.2, hab_N.1.1⟩, hab_N.2.1.symm, not_adj_symm hab_N.2.2.1,
              by rw [← hab_N.2.2.2]; ext z; simp [hmem_lineF, line_comm]⟩
        · simp only [NOrd, Finset.mem_filter] at hab_N
          have hne_pair : (a, b) ≠ (b, a) := fun h => hab_N.2.1 (congrArg Prod.fst h)
          rw [Finset.card_pair hne_pair, hN_eq2]
      have hE_img : (EOrd L).image Prod.fst = L := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        · have hEq : ((EOrd L).image Prod.fst).card = (EOrd L).card := by
            apply Finset.card_image_of_injOn
            intro p1 hp1 p2 hp2 heq
            simp only [Finset.mem_coe, EOrd, Finset.mem_filter] at hp1 hp2
            exact Prod.ext heq (hE_uniq L p1.1 p1.2 p2.2 hp1.2 (heq ▸ hp2.2))
          rw [hEq, hE_eq4, hL4]
      simp only [NOrd, Finset.mem_filter, Finset.mem_product] at hab_N
      have ha_img : a ∈ (EOrd L).image Prod.fst := by rw [hE_img]; exact hab_N.1.1
      have hb_img : b ∈ (EOrd L).image Prod.fst := by rw [hE_img]; exact hab_N.1.2
      obtain ⟨⟨a0, c⟩, hac_E, ha0⟩ := Finset.mem_image.mp ha_img
      obtain ⟨⟨b0, d⟩, hbd_E, hb0⟩ := Finset.mem_image.mp hb_img
      dsimp only at ha0 hb0; rw [ha0] at hac_E; rw [hb0] at hbd_E
      simp only [EOrd, Finset.mem_filter, Finset.mem_product] at hac_E hbd_E
      have hab' : a ≠ b := hab_N.2.1
      have hac' : a ≠ c := hac_E.2.1
      have hbd' : b ≠ d := hbd_E.2.1
      have hbc' : b ≠ c := fun h => hab_N.2.2.1 (h ▸ hac_E.2.2.1)
      have had' : a ≠ d := fun h => hab_N.2.2.1 (adj_comm.mp (h ▸ hbd_E.2.2.1))
      have hcd' : c ≠ d := by
        intro h; subst h
        have hca : c ≠ a ∧ adj c a ∧ lineF c a = L :=
          ⟨hac'.symm, adj_comm.mp hac_E.2.2.1, by rw [← hac_E.2.2.2]; ext z; simp [hmem_lineF, line_comm]⟩
        have hcb : c ≠ b ∧ adj c b ∧ lineF c b = L :=
          ⟨hbd'.symm, adj_comm.mp hbd_E.2.2.1, by rw [← hbd_E.2.2.2]; ext z; simp [hmem_lineF, line_comm]⟩
        exact hab' (hE_uniq L c a b hca hcb)
      have hLeq : L = {a, b, c, d} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hab_N.1.1
          · exact hab_N.1.2
          · exact hac_E.1.2
          · exact hbd_E.1.2
        · rw [card_finset_four a b c d hab' hac' had' hbc' hbd' hcd', hL4]
      have h14 : adj a d := adj_comm.mp
        ((mem_line_of_not_adj h12 hab' hab_N.2.2.1 had'.symm hbd'.symm).mp (by rw [← hmem_lineF, hab_N.2.2.2, hLeq]; simp)).1
      have h23 : adj b c := adj_comm.mp
        ((mem_line_of_not_adj h12 hab' hab_N.2.2.1 hac'.symm hbc'.symm).mp (by rw [← hmem_lineF, hab_N.2.2.2, hLeq]; simp)).2
      have h34_not : ¬ adj c d := by
        have hd_in : d ∈ line a c := by rw [← hmem_lineF, hac_E.2.2.2, hLeq]; simp
        exact not_adj_symm (((mem_line_of_adj h12 hac_E.2.2.1 had'.symm hcd'.symm).mp hd_in).mp (adj_comm.mp h14))
      have hL_eq_cd : lineF c d = L := by
        ext w
        constructor
        · intro hw
          by_contra hwL
          have hwa : w ≠ a := fun h => hwL (by rw [h, hLeq]; simp)
          have hwb : w ≠ b := fun h => hwL (by rw [h, hLeq]; simp)
          have hwc : w ≠ c := fun h => hwL (by rw [h, hLeq]; simp)
          have hwd : w ≠ d := fun h => hwL (by rw [h, hLeq]; simp)
          have ⟨hwc_adj, hwd_adj⟩ := (mem_line_of_not_adj h12 hcd' h34_not hwc hwd).mp ((hmem_lineF c d w).mp hw)
          have hwa_adj : adj w a := by
            by_contra h
            exact hwL (hac_E.2.2.2 ▸ (hmem_lineF a c w).mpr ((mem_line_of_adj h12 hac_E.2.2.1 hwa hwc).mpr (by tauto)))
          have hwb_adj : adj w b := by
            by_contra h
            exact hwL (hbd_E.2.2.2 ▸ (hmem_lineF b d w).mpr ((mem_line_of_adj h12 hbd_E.2.2.1 hwb hwd).mpr (by tauto)))
          exact hwL (hab_N.2.2.2 ▸ (hmem_lineF a b w).mpr ((mem_line_of_not_adj h12 hab' hab_N.2.2.1 hwa hwb).mpr ⟨hwa_adj, hwb_adj⟩))
        · intro hw; rw [hLeq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [hmem_lineF]
          rcases hw with hw | hw | hw | hw <;> rw [hw]
          · exact (mem_line_of_not_adj h12 hcd' h34_not hac' had').mpr ⟨hac_E.2.2.1, h14⟩
          · exact (mem_line_of_not_adj h12 hcd' h34_not hbc' hbd').mpr ⟨h23, hbd_E.2.2.1⟩
          · exact mem_line_left c d
          · exact mem_line_right c d
      have hcd_in_N : (c, d) ∈ NOrd L := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨by rw [hLeq]; simp, by rw [hLeq]; simp⟩, hcd', h34_not, hL_eq_cd⟩
      rw [hN_eq_pair] at hcd_in_N
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hcd_in_N
      rcases hcd_in_N with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hac' h1.symm
      · exact hbc' h1.symm
  · -- Subcase L.card = 5: |NOrd| = 2 and |EOrd| = 4!
    have hNE_sum : (NOrd L).card + (EOrd L).card = 6 := by rw [← hGen_split L, hGenL6]
    have hN4 : (NOrd L).card ≤ 4 := by have := (hN_props L).2; rw [hL5] at this; omega
    have hE4 : (EOrd L).card ≤ 4 := by have := (hE_props L).2; rw [hL5] at this; omega
    have hN_le2 : (NOrd L).card ≤ 2 := by
      by_contra h
      have hE0 := hE_empty_of_Nge3 L (by omega) (by omega)
      rw [hE0, Finset.card_empty] at hNE_sum
      omega
    have hE_eq4 : (EOrd L).card = 4 := by omega
    obtain ⟨⟨a, b⟩, hab_N⟩ := Finset.card_pos.mp (by omega : 0 < (NOrd L).card)
    -- Every (x, y) ∈ EOrd L hits {a, b}; since |EOrd L| = 4, both a and b have mates in EOrd L!
    have hhit_ab : ∀ x y, (x, y) ∈ EOrd L → x = a ∨ x = b ∨ y = a ∨ y = b :=
      fun x y h => hinter_hit L a b x y hab_N h
    have hex_mate : ∀ u v : V, (∀ x y, (x, y) ∈ EOrd L → x = u ∨ x = v ∨ y = u ∨ y = v) →
        ∃ c : V, (u, c) ∈ EOrd L := by
      intro u v hhit
      by_contra hno; push Not at hno
      have hsub : EOrd L ⊆ (EOrd L).filter (fun p => p.1 = v) ∪ (EOrd L).filter (fun p => p.2 = v) := by
        intro ⟨x, y⟩ hxy
        simp only [Finset.mem_union, Finset.mem_filter]
        rcases hhit x y hxy with rfl | rfl | rfl | rfl
        · exact absurd hxy (hno y)
        · exact Or.inl ⟨hxy, rfl⟩
        · simp only [EOrd, Finset.mem_filter, Finset.mem_product] at hxy
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxy.1.2, hxy.1.1⟩,
            hxy.2.1.symm, adj_comm.mp hxy.2.2.1, by rw [← hxy.2.2.2]; ext z; simp [hmem_lineF, line_comm]⟩) (hno x)
        · exact Or.inr ⟨hxy, rfl⟩
      have h1_le : ((EOrd L).filter (fun p => p.1 = v)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro p1 hp1 p2 hp2
        simp only [EOrd, Finset.mem_filter] at hp1 hp2
        exact Prod.ext (hp1.2.trans hp2.2.symm) (hE_uniq L v p1.2 p2.2 (hp1.2 ▸ hp1.1.2) (hp2.2 ▸ hp2.1.2))
      have h2_le : ((EOrd L).filter (fun p => p.2 = v)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro p1 hp1 p2 hp2
        simp only [EOrd, Finset.mem_filter] at hp1 hp2
        have s1 : v ≠ p1.1 ∧ adj v p1.1 ∧ lineF v p1.1 = L :=
          ⟨(hp1.2 ▸ hp1.1.2.1).symm, adj_comm.mp (hp1.2 ▸ hp1.1.2.2.1),
            by rw [← hp1.1.2.2.2, hp1.2]; ext z; simp [hmem_lineF, line_comm]⟩
        have s2 : v ≠ p2.1 ∧ adj v p2.1 ∧ lineF v p2.1 = L :=
          ⟨(hp2.2 ▸ hp2.1.2.1).symm, adj_comm.mp (hp2.2 ▸ hp2.1.2.2.1),
            by rw [← hp2.1.2.2.2, hp2.2]; ext z; simp [hmem_lineF, line_comm]⟩
        exact Prod.ext (hE_uniq L v p1.1 p2.1 s1 s2) (hp1.2.trans hp2.2.symm)
      have hle2 : (EOrd L).card ≤ 2 := by
        calc (EOrd L).card ≤ _ := Finset.card_le_card hsub
          _ ≤ _ + _ := Finset.card_union_le _ _
          _ ≤ 2 := by omega
      omega
    obtain ⟨c, hac_E⟩ := hex_mate a b hhit_ab
    obtain ⟨d, hbd_E⟩ := hex_mate b a (fun x y h => by have := hhit_ab x y h; tauto)
    simp only [NOrd, EOrd, Finset.mem_filter, Finset.mem_product] at hab_N hac_E hbd_E
    have hcL : c ∈ L := hac_E.1.2
    have hdL : d ∈ L := hbd_E.1.2
    have hca : c ≠ a := hac_E.2.1.symm
    have hcb : c ≠ b := fun h => hab_N.2.2.1 (h ▸ hac_E.2.2.1)
    have hda : d ≠ a := fun h => hab_N.2.2.1 (adj_comm.mp (h ▸ hbd_E.2.2.1))
    have hdb : d ≠ b := hbd_E.2.1.symm
    have hcd : c ≠ d := by
      intro h; subst h
      have s1 : c ≠ a ∧ adj c a ∧ lineF c a = L :=
        ⟨hca, adj_comm.mp hac_E.2.2.1, by rw [← hac_E.2.2.2]; ext z; simp [hmem_lineF, line_comm]⟩
      have s2 : c ≠ b ∧ adj c b ∧ lineF c b = L :=
        ⟨hdb, adj_comm.mp hbd_E.2.2.1, by rw [← hbd_E.2.2.2]; ext z; simp [hmem_lineF, line_comm]⟩
      exact hab_N.2.1 (hE_uniq L c a b s1 s2)
    have hac_e : adj a c := hac_E.2.2.1
    have hLac : lineF a c = L := hac_E.2.2.2
    have hbd_e : adj b d := hbd_E.2.2.1
    have hLbd : lineF b d = L := hbd_E.2.2.2
    exact twoDist_n6_L5_aux h12 hn6_eq hftf lineF hmem_lineF L hL5 a b c d hab_N.1.1 hab_N.1.2 hcL hdL
      hab_N.2.1 hca hcb hda hdb hcd hab_N.2.2.1 hab_N.2.2.2 hac_e hLac hbd_e hLbd

private lemma dichotomy_twoDist :
    ∀ (n : ℕ) (V : Type) [MetricSpace V] [Fintype V],
      Fintype.card V = n → 2 ≤ n →
      (∀ x y : V, x ≠ y → dist x y = 1 ∨ dist x y = 2) →
      Fintype.card V ≤ (lines V).ncard ∨ ∃ x y : V, x ≠ y ∧ line x y = Set.univ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ hcard hn2 h12
    classical
    by_cases h5 : n ≤ 5
    · exact dichotomy_le_5 (by omega) (by omega)
    by_cases hu : ∃ x y : V, x ≠ y ∧ line x y = Set.univ
    · exact Or.inr hu
    left
    by_cases hft : ∃ x y : V, x ≠ y ∧ ∀ z : V, adj z x ↔ adj z y
    · by_cases hgood : ∃ x y : V, x ≠ y ∧ (∀ z : V, adj z x ↔ adj z y) ∧
          ¬ ∃ u v : V, u ≠ v ∧ u ≠ y ∧ v ≠ y ∧ ∀ z : V, z ≠ y → z ∈ line u v
      · obtain ⟨x, y, hxy, htwin, hnoU'⟩ := hgood
        let V' := {z : V // z ≠ y}
        have hcard' : Fintype.card V' = n - 1 := by
          have := Fintype.card_subtype_compl (fun z : V => z = y)
          simp only [Fintype.card_unique] at this
          rw [← hcard]
          exact this
        have h12' : ∀ u v : V', u ≠ v → dist u v = 1 ∨ dist u v = 2 := fun u v huv =>
          h12 u.1 v.1 (fun h => huv (Subtype.ext h))
        have hih := ih (n - 1) (by omega) V' hcard' (by omega) h12'
        have hnoU_sub : ¬ ∃ u v : V', u ≠ v ∧ line u v = Set.univ := by
          rintro ⟨u, v, huv, huniv⟩
          apply hnoU'
          refine ⟨u.1, v.1, fun h => huv (Subtype.ext h), u.2, v.2, ?_⟩
          intro z hz
          have hz' : (⟨z, hz⟩ : V') ∈ line u v := by rw [huniv]; trivial
          exact hz'
        have hcount' : n - 1 ≤ (lines V').ncard := by
          rcases hih with hle | hu'
          · rw [hcard'] at hle; exact hle
          · exact absurd hu' hnoU_sub
        let res : Set V → Set V' := fun M => Subtype.val ⁻¹' M
        have hres_line : ∀ u v : V', res (line u.1 v.1) = line u v := by
          intro u v; ext z; rfl
        have hlines'_sub : lines V' ⊆ res '' lines V := by
          rintro M' ⟨u, v, huv, rfl⟩
          exact ⟨line u.1 v.1, line_mem_lines (fun h => huv (Subtype.ext h)), hres_line u v⟩
        have hex_w : ∃ w : V, w ∉ line x y := by
          by_contra h; push Not at h
          exact hu ⟨x, y, hxy, Set.eq_univ_iff_forall.mpr h⟩
        obtain ⟨w, hw⟩ := hex_w
        have hnot_xy : ¬ adj x y := fun h => adj_irrefl x ((htwin x).mpr h)
        have hwx : w ≠ x := fun h => hw (h ▸ mem_line_left x y)
        have hwy : w ≠ y := fun h => hw (h ▸ mem_line_right x y)
        have hnot_wx : ¬ adj w x := by
          intro h
          have hwy_adj : adj w y := (htwin w).mp h
          exact hw ((mem_line_of_not_adj h12 hxy hnot_xy hwx hwy).mpr ⟨h, hwy_adj⟩)
        have hnot_wy : ¬ adj w y := fun h => hnot_wx ((htwin w).mpr h)
        let L := line y w
        have hL_mem : L ∈ lines V := line_mem_lines hwy.symm
        have hy_in_L : y ∈ L := mem_line_left y w
        have hx_not_L : x ∉ L := by
          intro hxL
          have hxw : adj x w := ((mem_line_of_not_adj h12 hwy.symm (not_adj_symm hnot_wy) hxy hwx.symm).mp hxL).2
          exact hnot_wx (adj_comm.mp hxw)
        have hfinV : (lines V).Finite := Set.toFinite _
        have hfinV' : (lines V').Finite := Set.toFinite _
        by_cases hR : res L ∈ lines V'
        · obtain ⟨u, v, huv, hReq⟩ := hR
          let L' := line u.1 v.1
          have hL'_mem : L' ∈ lines V := line_mem_lines (fun h => huv (Subtype.ext h))
          have hres_L' : res L' = res L := by rw [hres_line, ← hReq]
          have hxu : x ≠ u.1 := fun h => hx_not_L (by
            have huR : u ∈ res L := by rw [hReq]; exact mem_line_left u v
            exact h ▸ huR)
          have hxv : x ≠ v.1 := fun h => hx_not_L (by
            have hvR : v ∈ res L := by rw [hReq]; exact mem_line_right u v
            exact h ▸ hvR)
          have hx_not_L' : x ∉ L' := by
            intro hxL'
            have hxR : (⟨x, hxy⟩ : V') ∈ res L' := hxL'
            rw [hres_L'] at hxR
            exact hx_not_L hxR
          have hy_not_L' : y ∉ L' := by
            intro hyL'
            have hux : adj x u.1 ↔ adj y u.1 := by rw [adj_comm, htwin u.1, adj_comm]
            have hvx : adj x v.1 ↔ adj y v.1 := by rw [adj_comm, htwin v.1, adj_comm]
            by_cases huv_adj : adj u.1 v.1
            · have hy_iff := (mem_line_of_adj h12 huv_adj u.2.symm v.2.symm).mp hyL'
              have hx_in : x ∈ L' := (mem_line_of_adj h12 huv_adj hxu hxv).mpr (by tauto)
              exact hx_not_L' hx_in
            · have hy_and := (mem_line_of_not_adj h12 (fun h => huv (Subtype.ext h)) huv_adj u.2.symm v.2.symm).mp hyL'
              have hx_in : x ∈ L' := (mem_line_of_not_adj h12 (fun h => huv (Subtype.ext h)) huv_adj hxu hxv).mpr (by tauto)
              exact hx_not_L' hx_in
          have hL'_ne_L : L' ≠ L := fun h => hy_not_L' (h ▸ hy_in_L)
          have hsub_diff : lines V' ⊆ res '' (lines V \ {L}) := by
            intro M' hM'
            by_cases hMR : M' = res L
            · exact ⟨L', ⟨hL'_mem, hL'_ne_L⟩, hres_L'.trans hMR.symm⟩
            · obtain ⟨M, hM, rfl⟩ := hlines'_sub hM'
              exact ⟨M, ⟨hM, fun h => hMR (congrArg res h)⟩, rfl⟩
          have hle1 : (lines V').ncard ≤ (res '' (lines V \ {L})).ncard :=
            Set.ncard_le_ncard hsub_diff ((hfinV.subset Set.sdiff_subset).image res)
          have hle2 : (res '' (lines V \ {L})).ncard ≤ (lines V \ {L}).ncard :=
            Set.ncard_image_le (hfinV.subset Set.sdiff_subset)
          have hdiff : (lines V \ {L}).ncard + 1 = (lines V).ncard := by
            rw [Set.ncard_sdiff_singleton_of_mem hL_mem]
            have hpos : 0 < (lines V).ncard := (Set.ncard_pos hfinV).mpr ⟨L, hL_mem⟩
            omega
          omega
        · have hsub_ins : insert (res L) (lines V') ⊆ res '' lines V := by
            intro M' hM'
            rcases hM' with rfl | hM'
            · exact ⟨L, hL_mem, rfl⟩
            · exact hlines'_sub hM'
          have hle1 : (insert (res L) (lines V')).ncard ≤ (res '' lines V).ncard :=
            Set.ncard_le_ncard hsub_ins (hfinV.image res)
          have hle2 : (res '' lines V).ncard ≤ (lines V).ncard := Set.ncard_image_le hfinV
          rw [Set.ncard_insert_of_notMem hR hfinV'] at hle1
          omega
      · push Not at hgood
        exact twoDist_falseTwin_allUniv h12 hu hft hgood
    · have hftf : ∀ x y : V, x ≠ y → ¬ ∀ z : V, adj z x ↔ adj z y :=
        fun x y hxy h => hft ⟨x, y, hxy, h⟩
      exact twoDist_falseTwinFree h12 (by omega) hu hftf

end TwoDist

end Arxiv1812_06288_H3

theorem OMA.solution : OMA.R_arxiv_1812_06288_R1.H3 := by
  intro V _ _ hn hcase
  rcases hcase with h5 | h12
  · exact Arxiv1812_06288_H3.dichotomy_le_5 hn h5
  · exact Arxiv1812_06288_H3.dichotomy_twoDist (Fintype.card V) V rfl hn h12
