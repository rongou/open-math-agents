import OMAStatements.S_mo_378391

-- Problem: Least amount of pairwise distances needed to embed k points positions in the plane
-- Upstream: formal-conjectures statements/mo-378391.lean:0 (declaration OMA.S_mo_378391.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Disproof at k = 4. A set S of at most 5 pairs misses some pair (i, j). Reflecting the point j in the
-- line through the other two points keeps the five other distances and changes the distance i-j.
-- The four points are 520 * ((0,0), (1,0), (0,1), (2,3)), so that all six mirror images are integral.

namespace OMA.Mo378391

def P : Fin 4 → ℤ × ℤ := ![(0, 0), (520, 0), (0, 520), (1040, 1560)]

def R : Fin 4 → Fin 4 → ℤ × ℤ :=
  ![![(0, 0), (-520, 1040), (1248, 104), (-1040, -520)],
    ![(0, 0), (0, 0), (480, 200), (-1040, 1560)],
    ![(0, 0), (0, 0), (0, 0), (1040, -1560)],
    ![(0, 0), (0, 0), (0, 0), (0, 0)]]

def Q (i j : Fin 4) (t : Fin 4) : ℤ × ℤ := if t = j then R i j else P t

def sq (u v : ℤ × ℤ) : ℤ := (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2

def pt (u : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) := !₂[(u.1 : ℝ), (u.2 : ℝ)]

theorem table : ∀ i j : Fin 4, i < j →
    (∀ a b : Fin 4, a < b → (a, b) ≠ (i, j) → sq (Q i j a) (Q i j b) = sq (P a) (P b)) ∧
      sq (Q i j i) (Q i j j) ≠ sq (P i) (P j) := by
  decide

theorem dist_pt (u v : ℤ × ℤ) : dist (pt u) (pt v) = Real.sqrt ((sq u v : ℤ) : ℝ) := by
  rw [EuclideanSpace.dist_eq]
  simp [pt, sq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem card_pairs : (Finset.univ.filter (fun e : Fin 4 × Fin 4 => e.1 < e.2)).card = 6 := by
  decide

theorem sq_nonneg' (u v : ℤ × ℤ) : (0 : ℝ) ≤ ((sq u v : ℤ) : ℝ) := by
  have : 0 ≤ sq u v := by unfold sq; positivity
  exact_mod_cast this

end OMA.Mo378391

open OMA.Mo378391 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378391.main) := by
  intro h
  obtain ⟨S, hS1, hS2, hS3⟩ := h 4 (by norm_num) (fun t => pt (P t))
  obtain ⟨i, j, hij, hnot⟩ : ∃ i j : Fin 4, i < j ∧ (i, j) ∉ S := by
    by_contra hc
    push_neg at hc
    have hsub : (Finset.univ.filter (fun e : Fin 4 × Fin 4 => e.1 < e.2)) ⊆ S := by
      intro e he
      exact hc e.1 e.2 (Finset.mem_filter.mp he).2
    have := Finset.card_le_card hsub
    rw [card_pairs] at this
    omega
  obtain ⟨hk1, hk2⟩ := table i j hij
  have hq := hS3 (fun t => pt (Q i j t)) (by
    intro e he
    rw [dist_pt, dist_pt, hk1 e.1 e.2 (hS1 e he) (fun hh => hnot (hh ▸ he))]) i j
  rw [dist_pt, dist_pt, Real.sqrt_inj (sq_nonneg' _ _) (sq_nonneg' _ _)] at hq
  exact hk2 (by exact_mod_cast hq)
