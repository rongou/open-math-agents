import OMAReductions.R_Erdos89_erdos_89_R1_H2_R3_H2_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `Erdos89.erdos_89.R1.H2.R3.H2.R1.H1`

Every finite subset `S` of the integral-coordinate plane `X ⊆ ℝ²` admits a three-pin affine chart
`x i = o i + (a - b) * u i + (a - c) * v i` with scalar alphabet
`A = insert 0 ((distanceSet S).image (· ^ 2))` of cardinality at most `distinctDistances S + 1`.
If `S` contains three non-collinear pins `p₀, p₁, p₂`, the squared-distance differences
`‖x - p₀‖² - ‖x - p₁‖²` and `‖x - p₀‖² - ‖x - p₂‖²` determine the inner products of `x - p₀` with
`p₁ - p₀` and `p₂ - p₀`, and Cramer's rule recovers `x` linearly. If all points of `S` are
collinear with `p₀ ≠ p₁`, the one-dimensional projection onto `p₁ - p₀` uses only `u` with `v = 0`.
Empty and singleton sets are handled with `u = v = 0`.
-/

open EuclideanGeometry

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

open scoped Classical

private lemma dist_sq_coords (x y : ℝ²) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R1_H2_R3_H2_R1.H1 := by
  intro S
  let A : Finset ℝ := insert (0 : ℝ) ((distanceSet S).image fun d : ℝ => d ^ 2)
  have hAcard : A.card ≤ distinctDistances S + 1 := by
    calc
      A.card ≤ ((distanceSet S).image fun d : ℝ => d ^ 2).card + 1 := Finset.card_insert_le _ _
      _ ≤ (distanceSet S).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = distinctDistances S + 1 := rfl
  have hmemA : ∀ x ∈ S, ∀ y ∈ S, dist x.val y.val ^ 2 ∈ A := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      simp [A]
    · apply Finset.mem_insert_of_mem
      refine Finset.mem_image.mpr ⟨dist x y, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
      · rw [Subtype.dist_eq]
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, A, hAcard, ?_⟩
    intro x hx
    exact (Finset.notMem_empty x hx).elim
  · by_cases hall : ∀ x ∈ S, x = p₀
    · refine ⟨fun i => p₀.val i, fun _ => 0, fun _ => 0, A, hAcard, ?_⟩
      intro x hx
      refine ⟨0, Finset.mem_insert_self _ _, 0, Finset.mem_insert_self _ _,
        0, Finset.mem_insert_self _ _, fun i => ?_⟩
      rw [hall x hx]
      ring
    · push Not at hall
      obtain ⟨p₁, hp₁, hp₁ne⟩ := hall
      let w₁0 : ℝ := p₁.val 0 - p₀.val 0
      let w₁1 : ℝ := p₁.val 1 - p₀.val 1
      have hw₁_ne : w₁0 ≠ 0 ∨ w₁1 ≠ 0 := by
        by_contra h
        push Not at h
        dsimp only [w₁0, w₁1] at h
        apply hp₁ne
        apply Subtype.ext
        ext i
        fin_cases i
        · change p₁.val 0 = p₀.val 0; linarith [h.1]
        · change p₁.val 1 = p₀.val 1; linarith [h.2]
      by_cases hdet : ∃ p₂ ∈ S, w₁0 * (p₂.val 1 - p₀.val 1) - w₁1 * (p₂.val 0 - p₀.val 0) ≠ 0
      · obtain ⟨p₂, hp₂, hDne⟩ := hdet
        let w₂0 : ℝ := p₂.val 0 - p₀.val 0
        let w₂1 : ℝ := p₂.val 1 - p₀.val 1
        let D : ℝ := 2 * (w₁0 * w₂1 - w₁1 * w₂0)
        have hD : D ≠ 0 := mul_ne_zero (by norm_num) hDne
        let N₁ : ℝ := w₁0 ^ 2 + w₁1 ^ 2
        let N₂ : ℝ := w₂0 ^ 2 + w₂1 ^ 2
        let u : Fin 2 → ℝ := fun i => if i = 0 then w₂1 / D else -w₂0 / D
        let v : Fin 2 → ℝ := fun i => if i = 0 then -w₁1 / D else w₁0 / D
        let o : Fin 2 → ℝ := fun i => p₀.val i + N₁ * u i + N₂ * v i
        refine ⟨o, u, v, A, hAcard, fun x hx => ?_⟩
        refine ⟨dist x.val p₀.val ^ 2, hmemA x hx p₀ hp₀,
          dist x.val p₁.val ^ 2, hmemA x hx p₁ hp₁,
          dist x.val p₂.val ^ 2, hmemA x hx p₂ hp₂, fun i => ?_⟩
        have ha := dist_sq_coords x.val p₀.val
        have hb := dist_sq_coords x.val p₁.val
        have hc := dist_sq_coords x.val p₂.val
        have h10 : (1 : Fin 2) ≠ 0 := fin2_one_ne_zero
        fin_cases i
        · change x.val 0 = o 0 + (dist x.val p₀.val ^ 2 - dist x.val p₁.val ^ 2) * u 0 +
            (dist x.val p₀.val ^ 2 - dist x.val p₂.val ^ 2) * v 0
          apply mul_right_cancel₀ hD
          simp only [o, u, v, ↓reduceIte, add_mul, mul_assoc, div_mul_cancel₀ _ hD]
          rw [ha, hb, hc]
          dsimp only [D, N₁, N₂, w₁0, w₁1, w₂0, w₂1]
          ring
        · change x.val 1 = o 1 + (dist x.val p₀.val ^ 2 - dist x.val p₁.val ^ 2) * u 1 +
            (dist x.val p₀.val ^ 2 - dist x.val p₂.val ^ 2) * v 1
          apply mul_right_cancel₀ hD
          simp only [o, u, v, if_neg h10, add_mul, mul_assoc, div_mul_cancel₀ _ hD]
          rw [ha, hb, hc]
          dsimp only [D, N₁, N₂, w₁0, w₁1, w₂0, w₂1]
          ring
      · push Not at hdet
        let L : ℝ := w₁0 ^ 2 + w₁1 ^ 2
        have hLpos : 0 < L := by
          dsimp only [L]
          rcases hw₁_ne with h0 | h1
          · have : 0 < w₁0 ^ 2 := sq_pos_of_ne_zero h0
            nlinarith [sq_nonneg w₁1]
          · have : 0 < w₁1 ^ 2 := sq_pos_of_ne_zero h1
            nlinarith [sq_nonneg w₁0]
        have h2L : 2 * L ≠ 0 := by linarith
        let u : Fin 2 → ℝ := fun i => if i = 0 then w₁0 / (2 * L) else w₁1 / (2 * L)
        let v : Fin 2 → ℝ := fun _ => 0
        let o : Fin 2 → ℝ := fun i => p₀.val i + L * u i
        refine ⟨o, u, v, A, hAcard, fun x hx => ?_⟩
        refine ⟨dist x.val p₀.val ^ 2, hmemA x hx p₀ hp₀,
          dist x.val p₁.val ^ 2, hmemA x hx p₁ hp₁,
          dist x.val p₀.val ^ 2, hmemA x hx p₀ hp₀, fun i => ?_⟩
        have ha := dist_sq_coords x.val p₀.val
        have hb := dist_sq_coords x.val p₁.val
        have hcol : w₁0 * (x.val 1 - p₀.val 1) - w₁1 * (x.val 0 - p₀.val 0) = 0 := hdet x hx
        have h10 : (1 : Fin 2) ≠ 0 := fin2_one_ne_zero
        fin_cases i
        · change x.val 0 = o 0 + (dist x.val p₀.val ^ 2 - dist x.val p₁.val ^ 2) * u 0 +
            (dist x.val p₀.val ^ 2 - dist x.val p₀.val ^ 2) * v 0
          apply mul_right_cancel₀ h2L
          simp only [o, u, v, ↓reduceIte, sub_self, zero_mul, add_zero, add_mul, mul_assoc,
            div_mul_cancel₀ _ h2L]
          rw [ha, hb]
          dsimp only [L, w₁0, w₁1] at hcol ⊢
          linear_combination -2 * (p₁.val 1 - p₀.val 1) * hcol
        · change x.val 1 = o 1 + (dist x.val p₀.val ^ 2 - dist x.val p₁.val ^ 2) * u 1 +
            (dist x.val p₀.val ^ 2 - dist x.val p₀.val ^ 2) * v 1
          apply mul_right_cancel₀ h2L
          simp only [o, u, v, if_neg h10, sub_self, zero_mul, add_zero, add_mul, mul_assoc,
            div_mul_cancel₀ _ h2L]
          rw [ha, hb]
          dsimp only [L, w₁0, w₁1] at hcol ⊢
          linear_combination 2 * (p₁.val 0 - p₀.val 0) * hcol
