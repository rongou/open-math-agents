import OMAReductions.R_mo_42902_R2

/-!
# Step H1 of reduction R2 for mo-42902: the Marcus–de Oliveira conjecture for `n ≤ 2`

Credit: @bigdegenenergy

Conjugating by `U` reduces `det(A + B)` to `det(diag α + W diag β Wᴴ)`, where `W = Uᴴ V` is unitary.
For `n = 2`, this equals `t·(α₀+β₀)(α₁+β₁) + (1-t)·(α₀+β₁)(α₁+β₀)` with `t = |W₀₀|² ∈ [0,1]`.
-/

open Matrix

lemma OMA.H1aux.reduce {n : ℕ} (α β : Fin n → ℂ) (u v : Matrix (Fin n) (Fin n) ℂ)
    (hU' : star u * u = 1) :
    (u * diagonal α * star u + v * diagonal β * star v).det
      = (diagonal α + (star u * v) * diagonal β * star (star u * v)).det := by
  have key : star u * (u * diagonal α * star u + v * diagonal β * star v) * u
      = diagonal α + (star u * v) * diagonal β * star (star u * v) := by
    rw [star_mul, star_star, Matrix.mul_add, Matrix.add_mul]
    congr 1
    · calc star u * (u * diagonal α * star u) * u
            = (star u * u) * diagonal α * (star u * u) := by simp only [Matrix.mul_assoc]
        _ = diagonal α := by rw [hU', Matrix.one_mul, Matrix.mul_one]
    · simp only [Matrix.mul_assoc]
  have hd : (star u).det * u.det = 1 := by rw [← Matrix.det_mul, hU', Matrix.det_one]
  rw [← key, Matrix.det_mul, Matrix.det_mul]
  linear_combination (-(u * diagonal α * star u + v * diagonal β * star v).det) * hd

theorem OMA.solution : OMA.R_mo_42902_R2.H1 := by
  intro n hn α β U V
  dsimp only
  have hmem : ∀ σ : Equiv.Perm (Fin n), (∏ i, (α i + β (σ i))) ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => ∏ i, (α i + β (σ i))) :=
    fun σ => subset_convexHull ℝ _ ⟨σ, rfl⟩
  have hU' : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hU : (U : Matrix (Fin n) (Fin n) ℂ) * star (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hV' : star (V : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V.2
  have hV : (V : Matrix (Fin n) (Fin n) ℂ) * star (V : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp V.2
  rw [OMA.H1aux.reduce α β _ _ hU']
  set u := (U : Matrix (Fin n) (Fin n) ℂ) with hu
  set v := (V : Matrix (Fin n) (Fin n) ℂ) with hv
  set w := star u * v with hw
  have hw1 : w * star w = 1 := by
    calc w * star w = star u * (v * star v) * u := by
          simp only [hw, star_mul, star_star, Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, hU']
  have hw2 : star w * w = 1 := by
    calc star w * w = star v * (u * star u) * v := by
          simp only [hw, star_mul, star_star, Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, hV']
  clear_value w
  interval_cases n
  · rw [Matrix.det_isEmpty]
    simpa using hmem 1
  · have e : (star w * w) 0 0 = 1 := by rw [hw2]; rfl
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_apply] at e
    have : (diagonal α + w * diagonal β * star w).det = ∏ i, (α i + β ((1 : Equiv.Perm (Fin 1)) i)) := by
      rw [Matrix.det_unique]
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_apply,
        Matrix.diagonal_apply_eq, Fin.prod_univ_one, Equiv.Perm.one_apply, Fin.default_eq_zero]
      linear_combination (β 0) * e
    rw [this]
    exact hmem 1
  · have e1 : (w * star w) 0 0 = 1 := by rw [hw1]; rfl
    have e2 : (star w * w) 0 0 = 1 := by rw [hw2]; rfl
    have e3 : (star w * w) 1 1 = 1 := by rw [hw2]; rfl
    have hdet : w.det * (star w).det = 1 := by rw [← Matrix.det_mul, hw1, Matrix.det_one]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at e1 e2 e3
    rw [Matrix.det_fin_two, Matrix.det_fin_two] at hdet
    simp only [Matrix.star_apply] at hdet
    have ht : Complex.normSq (w 0 0) ≤ 1 := by
      have h1 : w 0 0 * star (w 0 0) + w 0 1 * star (w 0 1) = 1 := e1
      rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj] at h1
      have h2 : Complex.normSq (w 0 0) + Complex.normSq (w 0 1) = 1 := by exact_mod_cast h1
      linarith [Complex.normSq_nonneg (w 0 1)]
    have hs : segment ℝ (∏ i, (α i + β ((1 : Equiv.Perm (Fin 2)) i)))
        (∏ i, (α i + β ((Equiv.swap 0 1 : Equiv.Perm (Fin 2)) i))) ⊆
        convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin 2) => ∏ i, (α i + β (σ i))) :=
      segment_subset_convexHull ⟨1, rfl⟩ ⟨Equiv.swap 0 1, rfl⟩
    apply hs
    refine ⟨Complex.normSq (w 0 0), 1 - Complex.normSq (w 0 0), Complex.normSq_nonneg _,
      by linarith, by ring, ?_⟩
    rw [Matrix.det_fin_two]
    simp only [Complex.real_smul, Fin.prod_univ_two, Equiv.Perm.one_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Complex.ofReal_sub, Complex.ofReal_one,
      add_zero, zero_add, mul_zero, zero_mul]
    rw [← Complex.mul_conj, ← Complex.star_def]
    linear_combination -((α 0 * β 0) * e2 + (α 0 * β 1) * (e3 - e1) + (α 1 * β 1) * e1
      + (β 0 * β 1) * hdet)
