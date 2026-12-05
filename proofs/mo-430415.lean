import OMAStatements.S_mo_430415
import Mathlib

open scoped ContDiff

-- A smooth compactly supported bump equal to 1 at c and 0 at a point q at distance at least 1.
lemma OMA.exists_bump_430415 (c q : OMA.S_mo_430415.Space) (hq : 1 ≤ dist q c) :
    ∃ f : OMA.S_mo_430415.Space → ℝ, OMA.S_mo_430415.Test f ∧ f c = 1 ∧ f q = 0 := by
  let b : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport⟩,
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), b.zero_of_le_dist ?_⟩
  show (1 : ℝ) ≤ dist q c
  exact hq

-- The prescribed second derivative is not symmetric, contradicting smoothness at 0.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430415.main) := by
  intro h
  obtain ⟨p, hp⟩ : ∃ p : OMA.S_mo_430415.Space, ‖p‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨Z, -, hZ⟩ := h (fun n i => if (i : ℕ) = 0 then 0 else p)
  obtain ⟨f0, hT0, h00, h0p⟩ := OMA.exists_bump_430415 0 p (by simp [hp])
  obtain ⟨f1, hT1, h1p, -⟩ := OMA.exists_bump_430415 p 0 (by simp [hp])
  have hT : ∀ j : Fin 2, OMA.S_mo_430415.Test ((![f0, f1]) j) := by
    intro j
    fin_cases j
    · exact hT0
    · exact hT1
  obtain ⟨hsm, hder⟩ := hZ 2 ![f0, f1] hT
  have hsymm := hsm.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)
  have e := IsSymmSndFDerivAt.iteratedFDeriv_cons (hf := hsymm) (v := ![1, 0]) (w := ![0, 1])
  rw [hder 2, hder 2] at e
  simp [Fin.prod_univ_two, Fin.sum_univ_two, h00, h0p, h1p] at e
