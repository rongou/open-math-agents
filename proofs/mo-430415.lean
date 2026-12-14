import OMAStatements.S_mo_430415
import Mathlib

open OMA.S_mo_430415 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430415.main) := by
  intro H
  let e : Space := EuclideanSpace.single 0 1
  have he : dist e (0:Space) = 1 := by simp [e]
  obtain ⟨Z, hZ0, hZ⟩ := H (fun _ i => if (i:ℕ) = 0 then 0 else e)
  let b0 : ContDiffBump (0:Space) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let b1 : ContDiffBump e := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  have v00 : b0 0 = 1 := b0.one_of_mem_closedBall (by simp [b0])
  have v11 : b1 e = 1 := b1.one_of_mem_closedBall (by simp [b1])
  have v01 : b0 e = 0 := b0.zero_of_le_dist (by rw [he]; simp [b0]; norm_num)
  have v10 : b1 0 = 0 := b1.zero_of_le_dist (by rw [dist_comm, he]; simp [b1]; norm_num)
  let f : Fin 2 → Space → ℝ := ![fun x => b0 x, fun x => b1 x]
  have hf : ∀ j, Test (f j) := by
    intro j
    fin_cases j
    · exact ⟨b0.contDiff, b0.hasCompactSupport⟩
    · exact ⟨b1.contDiff, b1.hasCompactSupport⟩
  obtain ⟨hc, hd⟩ := hZ 2 f hf
  have hsym := hc.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have h1 := hd 2 ![Pi.single 0 1, Pi.single 1 1]
  have h2 := hd 2 ![Pi.single 1 1, Pi.single 0 1]
  rw [iteratedFDeriv_two_apply] at h1 h2
  rw [hsym] at h1
  simp [Fin.prod_univ_two, Fin.sum_univ_two, f, v00, v11, v01, v10] at h1 h2
  rw [h1] at h2
  exact one_ne_zero h2
