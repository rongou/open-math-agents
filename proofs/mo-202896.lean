import OMAStatements.S_mo_202896

open OMA.S_mo_202896

theorem OMA.solution : type_of% @OMA.S_mo_202896.main := by
  intro a l k r μ ha hm hsum
  let N := (a : ℝ)^k
  let W : ℝ := (l+1-k : ℕ)
  let p := @occurrence a l k μ
  change (∑ w, (1 - (1-p w)^r)) ≤ N * (1 - (max 0 (1-W/N))^r)
  have G : 0 < N := by dsimp [N]; positivity
  have H (w) : p w ≤ 1 := hsum ▸ Finset.sum_le_sum fun s _ => by split <;> simp [hm]
  have A : ∑ w, p w ≤ W := by
    simp only [p, occurrence]
    rw [Finset.sum_comm]
    calc
      _ = ∑ s, ((windows k s).card : ℝ) * μ s := by
        congr 1; ext s
        rw [← Finset.sum_filter]
        simp
      _ ≤ ∑ s, W * μ s := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (by
        dsimp [W]
        exact_mod_cast (show (windows k s).card ≤ l+1-k by
          simpa [windows] using (Finset.card_image_le (s := Finset.univ)
            (f := fun (j : Fin (l+1-k)) (i : Fin k) =>
              s ⟨j.val+i.val, by have := j.isLt; have := i.isLt; omega⟩)))) (hm s)
      _ = W := by rw [← Finset.mul_sum, hsum, mul_one]
  have J := Real.pow_arith_mean_le_arith_mean_pow Finset.univ
    (fun _ => N⁻¹) (1 - p ·)
    (fun _ _ => inv_nonneg.mpr G.le)
    (by simp [N, ha.ne']) (fun w _ => sub_nonneg.mpr (H w)) r
  simp only [← Finset.mul_sum] at J
  have B : (∑ w : Fin k → Fin a, 1) = N  := by simp [N]
  have Z : 0 ≤ ∑ w, (1-p w) := Finset.sum_nonneg fun w _ => sub_nonneg.mpr (H w)
  have D : max 0 (1-W/N) ≤ N⁻¹ * ∑ w, (1-p w) := by
    apply max_le (mul_nonneg (inv_nonneg.mpr G.le) Z)
    rw [Finset.sum_sub_distrib, B, sub_le_iff_le_add]
    field_simp
    nlinarith
  have E := (pow_le_pow_left₀ (le_max_left _ _) D r).trans J
  rw [Finset.sum_sub_distrib, B]
  have e : (max 0 (1-W/N))^r * N ≤ ∑ w, (1-p w)^r :=
    (le_div_iff₀ G).mp (by simpa [div_eq_inv_mul] using E)
  linarith

