import OMAStatements.S_mse_4937560
import Mathlib
open OMA.S_mse_4937560
private def P : Fin 5 → Point := ![(0,0),(4,0),(4,4),(1,4),(0,3)]
private def turn (a b c : Point) := cross (vecSub b a) (vecSub c b)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4937560.main) := by
  intro h
  have hc : IsStrictlyConvexPentagon P := by
    intro i
    fin_cases i
    · change 0 < turn (0,0) (4,0) (4,4); norm_num [turn,cross,vecSub]
    · change 0 < turn (4,0) (4,4) (1,4); norm_num [turn,cross,vecSub]
    · change 0 < turn (4,4) (1,4) (0,3); norm_num [turn,cross,vecSub]
    · change 0 < turn (1,4) (0,3) (0,0); norm_num [turn,cross,vecSub]
    · change 0 < turn (0,3) (0,0) (4,0); norm_num [turn,cross,vecSub]
  have hr : ¬ IsRegularPentagon P := by
    intro r
    have e := r.1 0 2
    change euclidDist (0,0) (4,0) = euclidDist (4,4) (1,4) at e
    norm_num [euclidDist] at e
  obtain ⟨s, L, hs, hn, hd, -⟩ := h P hc hr
  have k := hn 0
  rw [hs] at k
  obtain ⟨_, ⟨a, ha⟩, ⟨b, hb⟩⟩ := k 3
  obtain ⟨_, ⟨c, hc'⟩, ⟨d, hd'⟩⟩ := k 4
  let V (p q r : Point) (t : ℝ) := vecAdd q (smulPt t (vecAdd (unitVec q p) (unitVec q r)))
  change s 1 3 = V (0,3) (0,0) (4,0) a at ha
  change s 1 3 = V (0,0) (4,0) (4,4) b at hb
  change s 1 4 = V (0,0) (4,0) (4,4) c at hc'
  change s 1 4 = V (4,0) (4,4) (1,4) d at hd'
  norm_num [V, unitVec, vecAdd, vecSub, smulPt, euclidDist] at ha hb hc' hd'
  have e := ha.symm.trans hb
  have f := hc'.symm.trans hd'
  simp only [Prod.mk.injEq] at e f
  apply hd 1 3
  change s 1 3 = s 1 4
  rw [ha, hc']
  ext <;> dsimp <;> linarith
