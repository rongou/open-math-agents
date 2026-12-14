import OMAStatements.S_mo_302325
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302325.main := by
  intro f hf code
  by_contra h
  push Not at h
  have hinj : Set.InjOn f (Set.Iio (Cardinal.aleph 1).ord) := by
    intro α hα β hβ hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨n, hn⟩ := (hf α β hlt hβ).exists
      rw [hab] at hn; exact lt_irrefl _ hn
    · obtain ⟨n, hn⟩ := (hf β α hlt hα).exists
      rw [hab] at hn; exact lt_irrefl _ hn
  have hsub : f '' Set.Iio (Cardinal.aleph 1).ord ⊆ Set.range code := by
    rintro _ ⟨α, hα, rfl⟩
    obtain ⟨k, hk⟩ := h α hα
    exact ⟨k, hk⟩
  have hc : (f '' Set.Iio (Cardinal.aleph 1).ord).Countable :=
    (Set.countable_range code).mono hsub
  have hc2 : (Set.Iio (Cardinal.aleph 1).ord).Countable :=
    (Set.mapsTo_image f _).countable_of_injOn hinj hc
  rw [← Cardinal.le_aleph0_iff_set_countable] at hc2
  rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord] at hc2
  simp at hc2
