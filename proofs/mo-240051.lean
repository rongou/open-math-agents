import OMAStatements.S_mo_240051

open OMA.S_mo_240051

namespace OMA.P_mo_240051

open MeasureTheory

lemma fin (A : Set (Set.Icc (0:ℝ) 1)) :
    volume ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) '' A) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (measure_Icc_lt_top (a := (0:ℝ)) (b := 1)).ne (measure_mono ?_)
  rintro _ ⟨x, -, rfl⟩
  exact x.2

lemma sub (f g h : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1) :
    ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) '' {x | f x ≠ h x}) ⊆
    ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) '' {x | f x ≠ g x}) ∪
    ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) '' {x | g x ≠ h x}) := by
  rintro _ ⟨x, hx, rfl⟩
  by_cases h1 : f x = g x
  · right
    refine ⟨x, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [← h1]
    exact hx
  · left
    exact ⟨x, h1, rfl⟩

lemma pos (f g : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1) (x : Set.Icc (0:ℝ) 1)
    (hx : f x ≠ g x) :
    0 < volume ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) '' {x | f x ≠ g x}) := by
  have hU : IsOpen {x | f x ≠ g x} := isOpen_ne_fun f.continuous g.continuous
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp hU
  have hxV : (x:ℝ) ∈ V := by
    have : x ∈ (Subtype.val ⁻¹' V : Set (Set.Icc (0:ℝ) 1)) := by rw [hVU]; exact hx
    exact this
  obtain ⟨ε, εpos, hε⟩ := Metric.isOpen_iff.mp hV _ hxV
  have hsub : Set.Ioo (max ((x:ℝ) - ε) 0) (min ((x:ℝ) + ε) 1) ⊆
      ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) '' {x | f x ≠ g x}) := by
    intro y hy
    obtain ⟨h1, h2⟩ := hy
    rw [max_lt_iff] at h1
    rw [lt_min_iff] at h2
    have hyI : y ∈ Set.Icc (0:ℝ) 1 := ⟨h1.2.le, h2.2.le⟩
    refine ⟨⟨y, hyI⟩, ?_, rfl⟩
    have : (⟨y, hyI⟩ : Set.Icc (0:ℝ) 1) ∈ (Subtype.val ⁻¹' V : Set (Set.Icc (0:ℝ) 1)) := by
      show y ∈ V
      apply hε
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [h1.1, h2.1]
    rw [hVU] at this
    exact this
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, ENNReal.ofReal_pos, sub_pos]
  have h0 := x.2.1
  have h1 := x.2.2
  simp only [max_lt_iff, lt_min_iff]
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by norm_num⟩

end OMA.P_mo_240051

theorem OMA.solution : type_of% @OMA.S_mo_240051.main := by
  refine ⟨fun f g => ENNReal.toReal_nonneg, fun f g => ?_, fun f g => ?_, fun f g h => ?_⟩
  · constructor
    · intro h0
      by_contra hne
      obtain ⟨x, hx⟩ : ∃ x, f x ≠ g x := by
        by_contra hc
        push Not at hc
        exact hne (Homeomorph.ext hc)
      have := OMA.P_mo_240051.pos f g x hx
      unfold d at h0
      rw [ENNReal.toReal_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · rw [h0] at this
        exact lt_irrefl _ this
      · exact OMA.P_mo_240051.fin _ h0
    · rintro rfl
      simp [d]
  · unfold d
    rw [show {x | f x ≠ g x} = {x | g x ≠ f x} from Set.ext fun x => ne_comm]
  · unfold d
    rw [← ENNReal.toReal_add (OMA.P_mo_240051.fin _) (OMA.P_mo_240051.fin _)]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨OMA.P_mo_240051.fin _, OMA.P_mo_240051.fin _⟩)
      ((MeasureTheory.measure_mono (OMA.P_mo_240051.sub f g h)).trans (MeasureTheory.measure_union_le _ _))
