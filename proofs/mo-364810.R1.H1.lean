import OMAReductions.R_mo_364810_R1
import Mathlib

open MeasureTheory OMA.S_mo_364810

theorem OMA.solution : OMA.R_mo_364810_R1.H1 := by
  intro f hf C hC
  rcases hC with ⟨⟨A, B⟩, hAB⟩
  have h1 : volume C.1 ≤ volume ((f (C, B)).1 ∩ C.1) := by
    have h := (hf C B).2.2.2.1 A
    rw [hAB, Set.inter_self] at h
    exact h
  have h2 : volume ((f (C, B)).1 ∩ C.1) ≤ volume ((f (C, C)).1 ∩ C.1) :=
    (hf C C).2.2.2.2 B
  have hvol : volume C.1 ≤ volume (C.1 ∩ (f (C, C)).1) := by
    rw [Set.inter_comm]
    exact h1.trans h2
  set D : Set ℝ := (f (C, C)).1
  have hD_closed : IsClosed D := by
    rcases (f (C, C)).2.2.2 with ⟨m, c, d, _, hD_eq⟩
    dsimp only [D]
    rw [hD_eq]
    exact isClosed_iUnion_of_finite fun _ => isClosed_Icc
  have hD_meas : MeasurableSet D := hD_closed.measurableSet
  have hC_ne_top : volume C.1 ≠ ⊤ := by
    have hle : volume C.1 ≤ volume (Set.Icc (0 : ℝ) 1) := measure_mono C.2.2.1
    rw [Real.volume_Icc] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  intro x hxC
  by_contra hxD
  rcases C.2.2.2 with ⟨n, a, b, hab, hC_eq⟩
  have hx_mem : x ∈ ⋃ i : Fin n, Set.Icc (a i) (b i) := hC_eq ▸ hxC
  rcases Set.mem_iUnion.mp hx_mem with ⟨i, hx_i⟩
  rcases Metric.isOpen_iff.mp hD_closed.isOpen_compl x hxD with ⟨ε, hε, hball⟩
  set u : ℝ := max (a i) (x - ε / 2)
  set v : ℝ := min (b i) (x + ε / 2)
  have huv : u < v :=
    lt_min (max_lt (hab i) (by linarith [hx_i.2])) (max_lt (by linarith [hx_i.1]) (by linarith))
  have hsub : Set.Icc u v ⊆ C.1 \ D := by
    intro y hy
    refine ⟨?_, ?_⟩
    · rw [hC_eq]
      exact Set.mem_iUnion.mpr ⟨i, (le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩
    · apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1' : x - ε / 2 ≤ y := (le_max_right _ _).trans hy.1
      have h2' : y ≤ x + ε / 2 := hy.2.trans (min_le_right _ _)
      constructor <;> linarith
  have hdiff_pos : 0 < volume (C.1 \ D) := by
    have hpos : 0 < volume (Set.Icc u v) := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
    exact hpos.trans_le (measure_mono hsub)
  have hadd : volume (C.1 ∩ D) + volume (C.1 \ D) = volume C.1 :=
    measure_inter_add_sdiff C.1 hD_meas
  have hlt : volume C.1 < volume C.1 := calc
    volume C.1 < volume C.1 + volume (C.1 \ D) := ENNReal.lt_add_right hC_ne_top hdiff_pos.ne'
    _ ≤ volume (C.1 ∩ D) + volume (C.1 \ D) := add_le_add_left hvol _
    _ = volume C.1 := hadd
  exact lt_irrefl _ hlt
