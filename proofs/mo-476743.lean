import OMAStatements.S_mo_476743

open OMA.S_mo_476743

private theorem allOrthogonal_iff_mem_ker (e o : Entries 4) :
    AllOrthogonal (assemble e o) ↔ o ∈ (sliceMap e).ker := by
  let T := assemble e o
  have h : sliceMap e o = ![
      star (∑ i, ∑ j, T i j 0 * star (T i j 1)),
      star (∑ i, ∑ k, T i 0 k * star (T i 1 k)),
      star (∑ j, ∑ k, T 0 j k * star (T 1 j k))] := by
    funext i
    fin_cases i <;> simp [sliceMap, T, assemble, Fin.sum_univ_two, star_mul] <;> ring
  rw [LinearMap.mem_ker, h]
  change AllOrthogonal T ↔ _
  simp only [AllOrthogonal, Matrix.cons_eq_zero_iff, Matrix.zero_empty, eq_self, and_true,
    star_eq_zero]

private theorem entries_finrank (n : ℕ) : Module.finrank ℝ (Entries n) = n * 2 := by
  simp [Entries, Module.finrank_pi_fintype, Complex.finrank_real_complex]

private noncomputable def leadingSliceMap (e : Entries 4) : Entries 3 →ₗ[ℝ] Entries 3 :=
  let embed : Entries 3 →ₗ[ℝ] Entries 4 :=
    { toFun := fun u => completeOdd u 0
      map_add' := by
        intro u v
        funext i
        fin_cases i <;> simp [completeOdd]
      map_smul' := by
        intro c u
        funext i
        fin_cases i <;> simp [completeOdd] }
  (sliceMap e).comp embed

private theorem leadingSliceMap_injective (e : Entries 4)
    (h : ‖e 1‖ + ‖e 2‖ + ‖e 3‖ < ‖e 0‖) :
    Function.Injective (leadingSliceMap e) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  change sliceMap e (completeOdd u 0) = 0 at hu
  let s := ‖e 1‖ + ‖e 2‖ + ‖e 3‖
  have h0 : 0 < ‖e 0‖ := lt_of_le_of_lt (by positivity : 0 ≤ s) h
  -- Each coordinate is bounded by the sup norm times the dominance ratio.
  have hcoord (i j k : Fin 3) (a b : ℂ) (hab : ‖a‖ + ‖b‖ ≤ s)
      (heq : star (e 0) * u i + a * star (u j) + b * star (u k) = 0) :
      ‖u i‖ ≤ s * ‖u‖ / ‖e 0‖ := by
    apply (le_div_iff₀ h0).2
    rw [mul_comm ‖u i‖, ← norm_star (e 0), ← norm_mul]
    have hz : star (e 0) * u i = -(a * star (u j) + b * star (u k)) :=
      eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using heq)
    rw [hz, norm_neg]
    calc
      _ ≤ ‖a * star (u j)‖ + ‖b * star (u k)‖ := norm_add_le _ _
      _ ≤ (‖a‖ + ‖b‖) * ‖u‖ := by
        rw [norm_mul, norm_mul, norm_star, norm_star, add_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm u j) (norm_nonneg a))
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm u k) (norm_nonneg b))
      _ ≤ s * ‖u‖ := mul_le_mul_of_nonneg_right hab (norm_nonneg u)
  have hnorm : ‖u‖ ≤ s * ‖u‖ / ‖e 0‖ := by
    apply (pi_norm_le_iff_of_nonempty u).2
    intro i
    fin_cases i
    · exact hcoord 0 1 2 (e 1) (e 2) (le_add_of_nonneg_right (norm_nonneg (e 3)))
        (by simpa [sliceMap, completeOdd] using congr_fun hu (0 : Fin 3))
    · exact hcoord 1 0 2 (e 1) (e 3) (by dsimp [s]; linarith [norm_nonneg (e 2)])
        (by simpa [sliceMap, completeOdd] using congr_fun hu (1 : Fin 3))
    · exact hcoord 2 0 1 (e 2) (e 3) (by dsimp [s]; linarith [norm_nonneg (e 1)])
        (by simpa [sliceMap, completeOdd] using congr_fun hu (2 : Fin 3))
  by_contra hn
  have hmul := (le_div_iff₀ h0).1 hnorm
  rw [mul_comm ‖u‖] at hmul
  exact (not_le_of_gt h) (le_of_mul_le_mul_right hmul (norm_pos_iff.mpr hn))

private theorem existsUnique_completion (e : Entries 4)
    (h : ‖e 1‖ + ‖e 2‖ + ‖e 3‖ < ‖e 0‖) (w : ℂ) :
    ∃! u : Entries 3, AllOrthogonal (assemble e (completeOdd u w)) := by
  have hinj := leadingSliceMap_injective e h
  have hsurj := LinearMap.surjective_of_injective hinj
  have hiff (u : Entries 3) : AllOrthogonal (assemble e (completeOdd u w)) ↔
      leadingSliceMap e u = -sliceMap e (completeOdd 0 w) := by
    have hsplit : completeOdd u w = completeOdd u 0 + completeOdd 0 w := by
      funext i
      fin_cases i <;> simp [completeOdd]
    rw [allOrthogonal_iff_mem_ker, LinearMap.mem_ker, hsplit, map_add]
    change leadingSliceMap e u + sliceMap e (completeOdd 0 w) = 0 ↔ _
    exact ⟨eq_neg_of_add_eq_zero_left, fun hu => by rw [hu, neg_add_cancel]⟩
  obtain ⟨u, hu⟩ := hsurj (-sliceMap e (completeOdd 0 w))
  exact ⟨u, (hiff u).2 hu, fun v hv => hinj (((hiff v).1 hv).trans hu.symm)⟩

theorem OMA.solution : type_of% @OMA.S_mo_476743.main := by
  refine ⟨?_, allOrthogonal_iff_mem_ker, ?_, ?_⟩
  · intro T
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  · intro e
    have h := (sliceMap e).finrank_range_add_finrank_ker
    have hle := Submodule.finrank_le (sliceMap e).range
    rw [entries_finrank] at h hle
    omega
  · exact existsUnique_completion
