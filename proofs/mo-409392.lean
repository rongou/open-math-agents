import OMAStatements.S_mo_409392

open OMA.S_mo_409392

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_409392.main := by
  intro X Y V F μ ν hν probe u hμ hs hA
  intro f
  choose sv hsv using hs
  choose A hAm hA using hA
  have hf : ∀ r, f r = sv r := by
    intro r
    show (∫ s, s ∂(ν (F (probe r)) (u r))) = sv r
    rw [hsv r, integral_dirac]
  have key : ∀ r t, f r ≤ t ↔ r ∈ A t := by
    intro r t
    have h := hA t (probe r) (u r)
    rw [hsv r, hμ r, Measure.dirac_apply, Measure.dirac_apply] at h
    rw [hf r]
    constructor
    · intro hle
      by_contra hn
      rw [indicator_of_mem (show sv r ∈ Iic t from hle), indicator_of_notMem hn] at h
      simp at h
    · intro hm
      by_contra hn
      rw [indicator_of_notMem (show sv r ∉ Iic t from hn), indicator_of_mem hm] at h
      simp at h
  have hpre : ∀ t, f ⁻¹' Iic t = A t := fun t => by
    ext r
    exact key r t
  have hfm : Measurable f := measurable_of_Iic (fun t => by rw [hpre t]; exact hAm t)
  refine ⟨hfm, ?_, ?_⟩
  · intro x v
    apply Measure.ext_of_Iic
    intro t
    rw [Measure.map_apply hfm measurableSet_Iic, hpre t, hA t x v]
  · intro g _ hgeq r
    have hgr : ∀ t : ℝ, g r ≤ (t : WithTop ℝ) ↔ f r ≤ t := by
      intro t
      have h := hgeq (probe r) (u r) t
      rw [hsv r, hμ r, Measure.dirac_apply, Measure.dirac_apply] at h
      rw [hf r]
      constructor
      · intro hle
        by_contra hn
        rw [indicator_of_notMem (show sv r ∉ Iic t from hn),
          indicator_of_mem (show r ∈ {r | g r ≤ (t : WithTop ℝ)} from hle)] at h
        simp at h
      · intro hm
        by_contra hn
        rw [indicator_of_mem (show sv r ∈ Iic t from hm),
          indicator_of_notMem (show r ∉ {r | g r ≤ (t : WithTop ℝ)} from hn)] at h
        simp at h
    cases hr : g r with
    | top =>
      have h1 := (hgr (f r)).2 le_rfl
      rw [hr] at h1
      simp at h1
    | coe a =>
      have h1 := (hgr a).1 (by rw [hr])
      have h2 := (hgr (f r)).2 le_rfl
      rw [hr] at h2
      have h2' : a ≤ f r := WithTop.coe_le_coe.1 h2
      rw [le_antisymm h2' h1]
