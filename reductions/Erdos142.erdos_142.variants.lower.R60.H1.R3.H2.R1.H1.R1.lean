import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1_H1_R1

open Filter Real

-- A quantitative corners bound in a cube. Each arm changes one coordinate.
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ C : ℕ, 0 < C →
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset (Fin m → ℕ),
      (∀ a ∈ A, ∀ j, a j < N) →
      (N : ℝ) ^ m < C * A.card * log (N : ℝ) ^ 4 →
      ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧
        ∀ j : Fin m, Function.update a j (a j + d) ∈ A

-- Average translated inverse images under the linear map with columns (j,1).
-- Integer translations allow both signs without wraparound.
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, 0 < C ∧
    ∀ N : ℕ, 0 < N → ∀ G : Finset (ℕ × ℕ),
      G ⊆ (Finset.Icc 1 (k * N)).product (Finset.Icc 1 N) →
      ∃ A : Finset (Fin (k - 1) → ℕ),
        (∀ a ∈ A, ∀ j, a j < N) ∧
        (N : ℝ) ^ (k - 1) * G.card ≤ C * A.card * (N : ℝ) ^ 2 ∧
        ∃ u v : ℤ, ∀ a ∈ A, ∃ p ∈ G,
          (p.1 : ℤ) = u + ∑ j, (j.val : ℤ) * a j ∧
          (p.2 : ℤ) = v + ∑ j, (a j : ℤ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1.H1 := by
  intro corners lift k hk _
  obtain ⟨C, hC, project⟩ := lift k hk
  filter_upwards [corners (k - 1) (by omega) (2 * C) (by omega),
    eventually_gt_atTop (0 : ℕ)] with N findCorner hN
  intro G box dense
  obtain ⟨A, cube, mass, u, v, image⟩ := project N hN G box
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hdens : (N : ℝ) ^ (k - 1) < ((2 * C : ℕ) : ℝ) * A.card * log (N : ℝ) ^ 4 := by
    push_cast
    apply lt_of_mul_lt_mul_right (a := (N : ℝ) ^ 2)
    calc
      _ < (N : ℝ) ^ (k - 1) * (2 * G.card * log (N : ℝ) ^ 4) :=
        mul_lt_mul_of_pos_left dense (pow_pos hn _)
      _ ≤ _ := by
        have weight : 0 ≤ 2 * log (N : ℝ) ^ 4 := by positivity
        nlinarith only [mul_le_mul_of_nonneg_right mass weight]
    positivity
  obtain ⟨a, ha, d, hd, arms⟩ := findCorner A cube hdens
  obtain ⟨p, hp, hx, hy⟩ := image a ha
  refine ⟨p.1, p.2, d, hd, hp, ?_⟩
  intro i hi
  let j : Fin (k - 1) := ⟨i, hi⟩
  obtain ⟨q, hq, hX, hY⟩ := image _ (arms j)
  have upd (l : Fin (k - 1)) :
      (Function.update a j (a j + d) l : ℤ) =
        (a l : ℤ) + (if l = j then (d : ℤ) else 0) := by
    by_cases h : l = j
    · subst l
      simp
    · simp [Function.update_of_ne h, h]
  simp_rw [upd, mul_add] at hX
  simp_rw [upd] at hY
  simp [Finset.sum_add_distrib, mul_ite] at hX hY
  have eqx : q.1 = p.1 + i * d := by exact_mod_cast (show
    (q.1 : ℤ) = (p.1 : ℤ) + (i : ℤ) * d by dsimp [j] at hX; linarith)
  have eqy : q.2 = p.2 + d := by omega
  simpa only [← eqx, ← eqy, Prod.mk.eta] using hq

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1_H1_R1
