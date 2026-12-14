import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R2
import Mathlib
open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R2.H1 := by
  intro S S1 S2 S3 hd T' hinj hT
  obtain ⟨h12, h13, h23⟩ := hd
  have keyA : ∀ x ∈ T', line[ℝ, (x.1 : ℝ²), (x.2.1 : ℝ²)] = line[ℝ, (x.1 : ℝ²), (x.2.2 : ℝ²)] := by
    intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hT x hx
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) h4
      (fun h => Finset.disjoint_left.mp h13 h1 (by rw [h]; exact h3))).symm
  have keyB : ∀ x ∈ T', line[ℝ, (x.1 : ℝ²), (x.2.1 : ℝ²)] = line[ℝ, (x.2.1 : ℝ²), (x.2.2 : ℝ²)] := by
    intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hT x hx
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ _ _) h4
      (fun h => Finset.disjoint_left.mp h23 h2 (by rw [h]; exact h3))).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun e : S × S × S => ((e.1 : ℝ²), (e.2.1 : ℝ²)))
      (fun e he => Finset.mem_product.mpr ⟨(hT e he).1, (hT e he).2.1⟩) ?_
    intro e he e' he' h
    simp only [Prod.mk.injEq] at h
    apply hinj he he'
    show line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (e'.1 : ℝ²), (e'.2.1 : ℝ²)]
    rw [h.1, h.2]
  · rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun e : S × S × S => ((e.1 : ℝ²), (e.2.2 : ℝ²)))
      (fun e he => Finset.mem_product.mpr ⟨(hT e he).1, (hT e he).2.2.1⟩) ?_
    intro e he e' he' h
    simp only [Prod.mk.injEq] at h
    apply hinj he he'
    show line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (e'.1 : ℝ²), (e'.2.1 : ℝ²)]
    rw [keyA e he, keyA e' he', h.1, h.2]
  · rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun e : S × S × S => ((e.2.1 : ℝ²), (e.2.2 : ℝ²)))
      (fun e he => Finset.mem_product.mpr ⟨(hT e he).2.1, (hT e he).2.2.1⟩) ?_
    intro e he e' he' h
    simp only [Prod.mk.injEq] at h
    apply hinj he he'
    show line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (e'.1 : ℝ²), (e'.2.1 : ℝ²)]
    rw [keyB e he, keyB e' he', h.1, h.2]
