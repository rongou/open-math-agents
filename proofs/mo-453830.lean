import OMAStatements.S_mo_453830
import Mathlib

namespace OMA.MO453830

open OMA.S_mo_453830

open OMA.S_mo_453830

noncomputable abbrev Qsub : AddSubgroup ℝ := ((Rat.castHom ℝ : ℚ →+* ℝ) : ℚ →+ ℝ).range

theorem mk_eq_iff (x y : ℝ) :
    (QuotientAddGroup.mk x : ℝ ⧸ Qsub) = QuotientAddGroup.mk y ↔ ∃ q : ℚ, y = x + q := by
  rw [QuotientAddGroup.eq, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h : (q : ℝ) = -x + y := hq
    linarith
  · rintro ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    show ((q : ℚ) : ℝ) = -x + (x + q)
    ring

theorem exists_strong_darboux :
    ∃ F : ℝ → ℝ, ∀ a b y : ℝ, a < b → ∃ x, a < x ∧ x < b ∧ F x = y := by
  classical
  have hfib : ∀ c : ℝ ⧸ Qsub,
      Cardinal.mk ((QuotientAddGroup.mk : ℝ → ℝ ⧸ Qsub) ⁻¹' {c}) ≤ Cardinal.aleph0 := by
    intro c
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    have hsub : (QuotientAddGroup.mk : ℝ → ℝ ⧸ Qsub) ⁻¹' {QuotientAddGroup.mk x} ⊆
        Set.range (fun q : ℚ => x + (q : ℝ)) := by
      intro y hy
      have hy' : (QuotientAddGroup.mk x : ℝ ⧸ Qsub) = QuotientAddGroup.mk y :=
        (Set.mem_singleton_iff.mp hy).symm
      obtain ⟨q, hq⟩ := (mk_eq_iff x y).mp hy'
      exact ⟨q, hq.symm⟩
    exact Cardinal.le_aleph0_iff_set_countable.mpr ((Set.countable_range _).mono hsub)
  have h1 : Cardinal.mk ℝ ≤ Cardinal.mk (ℝ ⧸ Qsub) * Cardinal.aleph0 :=
    Cardinal.mk_le_mk_mul_of_mk_preimage_le _ hfib
  have h2 : Cardinal.mk ℝ ≤ Cardinal.mk (ℝ ⧸ Qsub) := by
    rcases lt_or_ge (Cardinal.mk (ℝ ⧸ Qsub)) Cardinal.aleph0 with hlt | hge
    · exfalso
      have h3 : Cardinal.mk (ℝ ⧸ Qsub) * Cardinal.aleph0 ≤ Cardinal.aleph0 * Cardinal.aleph0 :=
        mul_le_mul' hlt.le le_rfl
      rw [Cardinal.aleph0_mul_aleph0] at h3
      have h4 := h1.trans h3
      rw [Cardinal.mk_real] at h4
      exact absurd h4 (not_le.mpr Cardinal.aleph0_lt_continuum)
    · rwa [Cardinal.mul_aleph0_eq hge] at h1
  obtain ⟨i⟩ := (Cardinal.le_def _ _).mp h2
  refine ⟨fun x => Function.invFun i (QuotientAddGroup.mk x), ?_⟩
  intro a b y hab
  obtain ⟨x0, hx0⟩ := QuotientAddGroup.mk_surjective (i y)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_sub_right hab x0)
  refine ⟨x0 + q, by linarith, by linarith, ?_⟩
  have h5 : (QuotientAddGroup.mk (x0 + q) : ℝ ⧸ Qsub) = QuotientAddGroup.mk x0 :=
    ((mk_eq_iff x0 (x0 + q)).mpr ⟨q, rfl⟩).symm
  show Function.invFun i (QuotientAddGroup.mk (x0 + q)) = y
  rw [h5, hx0]
  exact Function.leftInverse_invFun i.injective y

theorem main' :
    (∀ g : ℝ → ℝ, Continuous g → fixedPointSentence g) ∧
    ∃ f : ℝ → ℝ,
      (∀ a b : ℝ, a ≤ b → ∀ y ∈ Set.uIcc (f a) (f b),
        ∃ z ∈ Set.Icc a b, f z = y) ∧
      ¬ fixedPointSentence f := by
  classical
  constructor
  · intro g hg a b
    by_cases h : max a (g a) = g a ∧ max (g b) b = b
    · have ha : a ≤ g a := max_eq_right_iff.mp h.1
      have hb : g b ≤ b := max_eq_right_iff.mp h.2
      have hcont : ContinuousOn (fun x => g x - x) (Set.uIcc a b) :=
        (hg.sub continuous_id).continuousOn
      have h0 : (0 : ℝ) ∈ Set.uIcc (g a - a) (g b - b) := by
        rw [Set.mem_uIcc]
        right
        constructor <;> linarith
      obtain ⟨z, _, hz0⟩ := intermediate_value_uIcc hcont h0
      refine ⟨z, fun _ => ?_⟩
      have hz1 : g z - z = 0 := hz0
      linarith
    · exact ⟨0, fun h' => absurd h' h⟩
  · obtain ⟨F, hF⟩ := exists_strong_darboux
    have key : ∀ a b y : ℝ, a < b →
        ∃ x, a < x ∧ x < b ∧ (if F x = x then x + 1 else F x) = y := by
      intro a b y hab
      by_cases hy : y ≤ (a + b) / 2
      · obtain ⟨x, hx1, hx2, hx3⟩ := hF ((a + b) / 2) b y (by linarith)
        refine ⟨x, by linarith, hx2, ?_⟩
        rw [if_neg (by rw [hx3]; intro h; linarith), hx3]
      · obtain ⟨x, hx1, hx2, hx3⟩ := hF a ((a + b) / 2) y (by linarith)
        refine ⟨x, hx1, by linarith, ?_⟩
        rw [if_neg (by rw [hx3]; intro h; linarith), hx3]
    have nofix : ∀ x : ℝ, (if F x = x then x + 1 else F x) ≠ x := by
      intro x
      by_cases hx : F x = x
      · rw [if_pos hx]
        linarith
      · rw [if_neg hx]
        exact hx
    refine ⟨fun x => if F x = x then x + 1 else F x, ?_, ?_⟩
    · intro a b hab y hy
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rw [Set.uIcc_self, Set.mem_singleton_iff] at hy
        exact ⟨a, ⟨le_rfl, le_rfl⟩, hy.symm⟩
      · obtain ⟨x, hx1, hx2, hx3⟩ := key a b y hlt
        exact ⟨x, ⟨hx1.le, hx2.le⟩, hx3⟩
    · intro hfix
      obtain ⟨a, ha1, ha2, ha3⟩ := key 0 1 5 (by norm_num)
      obtain ⟨b, hb1, hb2, hb3⟩ := key 0 1 (-5) (by norm_num)
      obtain ⟨z, hz⟩ := hfix a b
      have hza : max a (if F a = a then a + 1 else F a) = (if F a = a then a + 1 else F a) :=
        max_eq_right (by rw [ha3]; linarith)
      have hzb : max (if F b = b then b + 1 else F b) b = b :=
        max_eq_right (by rw [hb3]; linarith)
      exact nofix z (hz ⟨hza, hzb⟩)

end OMA.MO453830

theorem OMA.solution : type_of% @OMA.S_mo_453830.main := by
  exact OMA.MO453830.main'
