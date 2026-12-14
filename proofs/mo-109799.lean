import OMAStatements.S_mo_109799

open OMA.S_mo_109799
open Set MeasureTheory Function

theorem OMA.solution : type_of% @OMA.S_mo_109799.main := by
  classical
  intro X _ K f g hK hf hg t
  have hs : Monotone (strictValues K f g) := by
    intro a b hab y hy
    obtain ⟨x, ⟨hx, hxg⟩, rfl⟩ := hy
    exact ⟨x, ⟨hx, lt_of_lt_of_le hxg hab⟩, rfl⟩
  have hc : Monotone (closedValues K f g) := by
    intro a b hab y hy
    obtain ⟨x, ⟨hx, hxg⟩, rfl⟩ := hy
    exact ⟨x, ⟨hx, le_trans hxg hab⟩, rfl⟩
  have hsc (a b : ℝ) (hab : a ≤ b) :
      strictValues K f g a ⊆ closedValues K f g b := by
    intro y hy
    obtain ⟨x, ⟨hx, hxg⟩, rfl⟩ := hy
    exact ⟨x, ⟨hx, le_trans (le_of_lt hxg) hab⟩, rfl⟩
  have hcs (a b : ℝ) (hab : a < b) :
      closedValues K f g a ⊆ strictValues K f g b := by
    intro y hy
    obtain ⟨x, ⟨hx, hxg⟩, rfl⟩ := hy
    exact ⟨x, ⟨hx, lt_of_le_of_lt hxg hab⟩, rfl⟩
  have hcomp (a : ℝ) : IsCompact (closedValues K f g a) :=
    (hK.inter_right (isClosed_Iic.preimage hg)).image hf
  have hu : strictValues K f g t =
      ⋃ a : Iio t, strictValues K f g a := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxg⟩, rfl⟩
      obtain ⟨a, ha, hat⟩ := exists_between (show g x < t from hxg)
      exact mem_iUnion.mpr ⟨⟨a, hat⟩, ⟨x, ⟨hx, ha⟩, rfl⟩⟩
    · intro hy
      obtain ⟨a, ha⟩ := mem_iUnion.mp hy
      exact hs (le_of_lt a.property) ha
  have hi : closedValues K f g t =
      ⋂ a : Ioi t, closedValues K f g a := by
    ext y
    constructor
    · intro hy
      exact mem_iInter.mpr fun a => hc (le_of_lt a.property) hy
    · intro hy
      let a : Ioi t := ⟨t + 1, by change t < t + 1; linarith⟩
      obtain ⟨z, ⟨hz, _⟩, hzy⟩ := mem_iInter.mp hy a
      have hfiber : IsCompact (K ∩ f ⁻¹' {y}) :=
        hK.inter_right (isClosed_singleton.preimage hf)
      obtain ⟨x, hx, hmin⟩ := hfiber.exists_isMinOn
        (show (K ∩ f ⁻¹' {y}).Nonempty from ⟨z, hz, by simpa using hzy⟩)
        hg.continuousOn
      have hxle : g x ≤ t := by
        by_contra! hn
        obtain ⟨b, htb, hbx⟩ := exists_between hn
        obtain ⟨w, ⟨hw, hwg⟩, hwy⟩ := mem_iInter.mp hy ⟨b, htb⟩
        have hh : g x ≤ g w := hmin (show w ∈ K ∩ f ⁻¹' {y} from
          ⟨hw, by simpa using hwy⟩)
        exact (not_lt_of_ge (hh.trans hwg)) hbx
      exact ⟨x, ⟨hx.1, hxle⟩, by simpa using hx.2⟩
  let F : ℝ → ENNReal := fun a => volume (strictValues K f g a)
  have hm : Monotone F := fun _ _ hab => measure_mono (hs hab)
  have hl : leftLim F t = F t := by
    rw [hm.leftLim_eq_sSup, sSup_image']
    change (⨆ a : Iio t, volume (strictValues K f g a)) = volume (strictValues K f g t)
    rw [hu]
    exact (Monotone.measure_iUnion (μ := volume)
      (show Monotone (fun a : Iio t => strictValues K f g a) from
        fun _ _ hab => hs hab)).symm
  have hv : volume (closedValues K f g t) =
      ⨅ a : Ioi t, volume (closedValues K f g a) := by
    rw [hi]
    exact Monotone.measure_iInter
      (show Monotone (fun a : Ioi t => closedValues K f g a) from
        fun _ _ hab => hc hab)
      (fun a => (hcomp a).isClosed.measurableSet.nullMeasurableSet)
      ⟨⟨t + 1, by change t < t + 1; linarith⟩, (hcomp (t + 1)).measure_lt_top.ne⟩
  have hr : rightLim F t = volume (closedValues K f g t) := by
    rw [hm.rightLim_eq_sInf, sInf_image']
    apply le_antisymm
    · rw [hv]
      apply le_iInf
      intro a
      obtain ⟨b, htb, hba⟩ := exists_between (show t < (a : ℝ) from a.property)
      exact (iInf_le (fun c : Ioi t => F c) ⟨b, htb⟩).trans
        (measure_mono (hsc b a hba.le))
    · exact le_iInf fun a => measure_mono (hcs t a a.property)
  change ContinuousAt F t ↔ F t = volume (closedValues K f g t)
  rw [hm.continuousAt_iff_leftLim_eq_rightLim, hl, hr]
