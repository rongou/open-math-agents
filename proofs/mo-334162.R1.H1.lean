import OMAReductions.R_mo_334162_R1
import Mathlib

-- Step mo-334162.R1.H1: hypothesis H1 of reduction mo-334162.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory Metric
open MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal Function
open OMA.S_mo_334162


namespace OMA.AuxStep
open OMA.S_mo_334162 OMA.R_mo_334162_R1 MeasureTheory Metric Set
open scoped ENNReal

theorem weak_aux {d : ℕ} (hd : 0 < d) : weakBound d ((4 : ℝ) ^ d) := by
  intro f hf t ht
  let ν := volume.withDensity fun x ↦ ENNReal.ofReal |f x|
  have hmass : ν univ = ENNReal.ofReal (∫ x, |f x|) := by
    simpa [ν] using density_measure_apply hf MeasurableSet.univ
  have hopen : IsOpen (superlevel f t) := by
    rw [← measureLevel_density hf ht]; exact isOpen_measureLevel hd ν t
  have hC : (0:ℝ) ≤ 4 ^ d := by positivity
  rw [ENNReal.ofReal_mul (div_nonneg hC ht.le), ← hmass]
  rw [hopen.measure_eq_iSup_isCompact volume]
  refine iSup_le fun K ↦ iSup_le fun hsub ↦ iSup_le fun hK ↦ ?_
  have hex : ∀ x : K, ∃ r : ℝ, 0 < r ∧
      ENNReal.ofReal t * volume (ball x.1 r) < ν (ball x.1 r) := by
    intro x
    have hx := hsub x.2
    rw [← measureLevel_density hf ht] at hx
    exact hx
  choose r hr hw using hex
  have hU : K ⊆ ⋃ x : K, ball x.1 (r x) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (r x))
    (fun _ ↦ isOpen_ball) hU
  obtain ⟨R, hR⟩ := (T.finite_toSet.image r).bddAbove
  obtain ⟨u, huT, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    (↑T : Set K) (fun a : K ↦ a.1) r R
    (fun a ha ↦ hR ⟨a, ha, rfl⟩) 4 (by norm_num)
  have hcount : (u : Set K).Countable := (T.finite_toSet.subset huT).countable
  have h1 : K ⊆ ⋃ b ∈ u, ball b.1 (4 * r b) := by
    intro y hy
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hT hy)
    obtain ⟨haT, hya⟩ := Set.mem_iUnion.mp ha
    obtain ⟨b, hb, hsb⟩ := hcov a haT
    exact Set.mem_biUnion hb (hsb hya)
  have h2 : volume K ≤ ∑' b : u, ENNReal.ofReal ((4:ℝ)^d) * volume (ball b.1.1 (r b.1)) := by
    refine (measure_mono h1).trans ((measure_biUnion_le volume hcount _).trans ?_)
    refine ENNReal.tsum_le_tsum fun b ↦ le_of_eq ?_
    rw [ball_volume_factor hd b.1.1 (4 * r b.1), ball_volume_factor hd b.1.1 (r b.1),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), mul_pow]
    simp only [ENNReal.ofReal_ofNat]
    ring
  have h3 : ∑' b : u, ENNReal.ofReal t * volume (ball b.1.1 (r b.1)) ≤ ν univ := by
    calc _ ≤ ∑' b : u, ν (ball b.1.1 (r b.1)) :=
          ENNReal.tsum_le_tsum fun b ↦ (hw b.1).le
      _ = ν (⋃ b ∈ u, ball b.1 (r b)) :=
          (measure_biUnion hcount hdisj fun _ _ ↦ measurableSet_ball).symm
      _ ≤ _ := measure_mono (Set.subset_univ _)
  have htne : ENNReal.ofReal t ≠ 0 := by simpa using ht
  have h4 : ENNReal.ofReal t * volume K ≤ ENNReal.ofReal ((4:ℝ)^d) * ν univ := by
    calc _ ≤ ENNReal.ofReal t * ∑' b : u, ENNReal.ofReal ((4:ℝ)^d) * volume (ball b.1.1 (r b.1)) :=
          by gcongr
      _ = ENNReal.ofReal ((4:ℝ)^d) * ∑' b : u, ENNReal.ofReal t * volume (ball b.1.1 (r b.1)) := by
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          congr 1; ext b; ring
      _ ≤ _ := by gcongr
  rw [ENNReal.ofReal_div_of_pos ht, div_eq_mul_inv]
  calc volume K = (ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal t * volume K) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel htne ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal ((4:ℝ)^d) * ν univ) := by gcongr
    _ = _ := by ring

end OMA.AuxStep

theorem OMA.solution : OMA.R_mo_334162_R1.H1 := by
  intro d hd
  exact ⟨(4:ℝ)^d, by positivity, OMA.AuxStep.weak_aux hd⟩
