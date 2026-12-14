import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R2_H1_R1
import Mathlib

-- READY step Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3.H3.R2.H1.R1.H1 | PR 94484 | by LB1 (claude-code, claude-opus-5-5)

open Finset
open scoped EuclideanGeometry

theorem det_ne {x y z : ℝ²} (h : ¬ Collinear ℝ ({x, y, z} : Set ℝ²)) :
    (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) ≠ 0 := by
  intro hD
  apply h
  rw [collinear_iff_of_mem (p₀ := x) (by simp)]
  by_cases h0 : y 0 - x 0 = 0
  · by_cases h1 : y 1 - x 1 = 0
    · refine ⟨z - x, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp | hp | hp <;> rw [hp]
      · exact ⟨0, by simp⟩
      · refine ⟨0, ?_⟩
        ext i
        fin_cases i
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, zero_add]
          simp only [Fin.zero_eta, Fin.isValue]
          linarith
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, zero_add]
          simp only [Fin.mk_one, Fin.isValue]
          linarith
      · exact ⟨1, by simp⟩
    · refine ⟨y - x, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp | hp | hp <;> rw [hp]
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · refine ⟨(z 1 - x 1) / (y 1 - x 1), ?_⟩
        have hz0 : z 0 - x 0 = 0 := by
          have : (y 1 - x 1) * (z 0 - x 0) = 0 := by rw [h0] at hD; linarith
          rcases mul_eq_zero.mp this with h' | h'
          · exact absurd h' h1
          · exact h'
        ext i
        fin_cases i
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          simp only [Fin.zero_eta, Fin.isValue]
          rw [h0]; linarith
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          simp only [Fin.mk_one, Fin.isValue]
          field_simp <;> ring
  · refine ⟨y - x, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hp | hp | hp <;> rw [hp]
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨(z 0 - x 0) / (y 0 - x 0), ?_⟩
      ext i
      fin_cases i
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        simp only [Fin.zero_eta, Fin.isValue]
        field_simp <;> ring
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        simp only [Fin.mk_one, Fin.isValue]
        have e : z 1 - x 1 = (y 1 - x 1) * (z 0 - x 0) / (y 0 - x 0) := by
          field_simp
          linarith
        have e2 : z 1 = (y 1 - x 1) * (z 0 - x 0) / (y 0 - x 0) + x 1 := by linarith
        rw [e2]
        field_simp <;> ring

theorem lm (u v : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap u v r : ℝ²) i = r * (v i - u i) + u i := by
  simp [AffineMap.lineMap_apply]

theorem coord (x y z w' w'' p a1 a2 a3 s t u : ℝ)
    (hw' : z = a2 * x + (1 - a2) * w') (hw'' : z = a3 * w'' + (1 - a3) * y)
    (hp1 : p = s * (w'' - x) + x) (hp2 : p = t * (w' - y) + y)
    (hp3 : p = u * ((a1 * x + (1 - a1) * y) - z) + z) :
    ((1 - a2) * u * (1 - a1) - (1 - a2) + t * (1 - a2)) * (y - x)
      + ((1 - a2) * (1 - u) - t) * (z - x) = 0 ∧
    (a3 * u * (1 - a1) + s * (1 - a3)) * (y - x) + (a3 * (1 - u) - s) * (z - x) = 0 := by
  constructor
  · linear_combination (-t) * hw' + (1 - a2) * hp2 - (1 - a2) * hp3
  · linear_combination (-s) * hw'' + a3 * hp1 - a3 * hp3

theorem split (α β Y0 Y1 Z0 Z1 : ℝ) (hD : Y0 * Z1 - Y1 * Z0 ≠ 0)
    (h0 : α * Y0 + β * Z0 = 0) (h1 : α * Y1 + β * Z1 = 0) : α = 0 ∧ β = 0 := by
  constructor
  · have : α * (Y0 * Z1 - Y1 * Z0) = 0 := by linear_combination Z1 * h0 - Z0 * h1
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hD
  · have : β * (Y0 * Z1 - Y1 * Z0) = 0 := by linear_combination Y0 * h1 - Y1 * h0
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hD

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R2_H1_R1.H1 := by
  intro x y z w w' w'' hxyz hp a₁ a₂ a₃ h1 h2 h3 ha1 ha3
  have hD := det_ne hxyz
  have ha2 : 1 - a₂ ≠ 0 := by
    intro h
    apply hxyz
    have ha : a₂ = 1 := by linarith
    have hzx : z = x := by rw [h2, ha]; simp
    rw [hzx, Set.insert_eq_of_mem (by simp)]
    exact collinear_pair ℝ _ _
  have ha3' : a₃ ≠ 0 := by
    intro h
    apply hxyz
    have hzy : z = y := by rw [h3, h]; simp
    rw [hzy, Set.insert_eq_of_mem (Set.mem_singleton y)]
    exact collinear_pair ℝ _ _
  obtain ⟨p, hp1, hp2, hp3⟩ := hp
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp1 hp2 hp3
  obtain ⟨s, hs⟩ := hp1
  obtain ⟨t, ht⟩ := hp2
  obtain ⟨u, hu⟩ := hp3
  have cc : ∀ i : Fin 2,
      (((1 - a₂) * u * (1 - a₁) - (1 - a₂) + t * (1 - a₂)) * (y i - x i)
      + ((1 - a₂) * (1 - u) - t) * (z i - x i) = 0) ∧
      ((a₃ * u * (1 - a₁) + s * (1 - a₃)) * (y i - x i) + (a₃ * (1 - u) - s) * (z i - x i) = 0) := by
    intro i
    apply coord (x i) (y i) (z i) (w' i) (w'' i) (p i) a₁ a₂ a₃ s t u
    · conv_lhs => rw [h2]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · conv_lhs => rw [h3]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · rw [← hs, lm]
    · rw [← ht, lm]
    · rw [← hu, lm]
      have : w i = a₁ * x i + (1 - a₁) * y i := by
        rw [h1]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [this]
  obtain ⟨c10, c20⟩ := cc 0
  obtain ⟨c11, c21⟩ := cc 1
  obtain ⟨e1, e2⟩ := split _ _ _ _ _ _ hD c10 c11
  obtain ⟨e3, e4⟩ := split _ _ _ _ _ _ hD c20 c21
  have f1 : u * (a₂ - a₁) - a₂ = 0 := by
    have : (1 - a₂) * (u * (a₂ - a₁) - a₂) = 0 := by linear_combination e1 + (1 - a₂) * e2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h ha2
    · exact h
  have f2 : u * (a₃ - a₁) - (a₃ - 1) = 0 := by
    have : a₃ * (u * (a₃ - a₁) - (a₃ - 1)) = 0 := by linear_combination e3 + (1 - a₃) * e4
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h ha3'
    · exact h
  have hden : a₁ * (1 - a₃) ≠ 0 := mul_ne_zero ha1 (sub_ne_zero.mpr (Ne.symm ha3))
  rw [div_eq_iff hden]
  linear_combination (a₁ - a₃) * f1 + (a₂ - a₁) * f2
