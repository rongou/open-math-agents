import OMAReductions.R_arxiv_2103_10004_R2

-- Step arxiv-2103.10004.R2.H2: hypothesis H2 of reduction arxiv-2103.10004.R2
-- Credit: @MatEE404
-- H2 := a convex body between the unit ball and the ball of radius R is sandwiched by the
-- convex hull of a bounded set of mesh-1/M grid points, inside (1 + n/M) K.
-- Proof: take every grid point u with |u i| <= (R+1) M whose point u/M lies in (1 + n/M) K.
-- The hull lies in (1 + n/M) K by convexity. A point x of K lies in the grid cube spanned by
-- floor(M x)/M and its neighbours (convexHull_pi, convexHull_pair). Each cube corner y has
-- |M (y i - x i)| <= 1, so z = (M/n) (y - x) lies in the unit ball, hence in K, and
-- y = (1 + n/M) (x + (n/M) z) / (1 + n/M) is a convex combination scaled by 1 + n/M.

open Set Metric

namespace OMA.A2103Grid

noncomputable def gp (n M : ℕ) (u : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (u i : ℝ) / (M : ℝ))

theorem key (n R M : ℕ) (hn : 0 < n) (hM : 0 < M) (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : Convex ℝ K) (h1 : closedBall 0 1 ⊆ K) (h2 : K ⊆ closedBall 0 (R : ℝ)) :
    ∃ S : Finset (Fin n → ℤ), (∀ u ∈ S, ∀ i, |u i| ≤ (((R + 1) * M : ℕ) : ℤ)) ∧
      K ⊆ convexHull ℝ (gp n M '' (S : Set (Fin n → ℤ))) ∧
      convexHull ℝ (gp n M '' (S : Set (Fin n → ℤ))) ⊆
        (fun x ↦ (1 + (n : ℝ) / M) • x) '' K := by
  classical
  set p : ℝ := 1 + (n : ℝ) / M with hp
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hppos : 0 < p := by positivity
  set Bd : ℤ := (((R + 1) * M : ℕ) : ℤ) with hBd
  let S := (Fintype.piFinset fun _ : Fin n => Finset.Icc (-Bd) Bd).filter
    (fun u => gp n M u ∈ (fun x ↦ p • x) '' K)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro u hu i
    have h := (Finset.mem_filter.mp hu).1
    rw [Fintype.mem_piFinset] at h
    exact abs_le.mpr (Finset.mem_Icc.mp (h i))
  · intro x hx
    have hxR : ‖x‖ ≤ R := by
      have := h2 hx
      rwa [mem_closedBall, dist_zero_right] at this
    let f : Fin n → ℤ := fun i => ⌊(M : ℝ) * x i⌋
    have hf1 : ∀ i, (f i : ℝ) ≤ (M : ℝ) * x i := fun i => Int.floor_le _
    have hf2 : ∀ i, (M : ℝ) * x i < (f i : ℝ) + 1 := fun i => Int.lt_floor_add_one _
    let C : Set (Fin n → ℝ) := Set.univ.pi (fun i => ({(f i : ℝ) / M, ((f i : ℝ) + 1) / M} : Set ℝ))
    have hxC : WithLp.ofLp x ∈ convexHull ℝ C := by
      rw [convexHull_pi]
      intro i _
      have hle : (f i : ℝ) / M ≤ ((f i : ℝ) + 1) / M := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      show x i ∈ convexHull ℝ ({(f i : ℝ) / M, ((f i : ℝ) + 1) / M} : Set ℝ)
      rw [convexHull_pair, segment_eq_Icc hle]
      have e1 := hf1 i
      have e2 := hf2 i
      constructor
      · rw [div_le_iff₀ (by positivity)]
        change (f i : ℝ) ≤ x i * M
        linarith
      · rw [le_div_iff₀ (by positivity)]
        change x i * M ≤ (f i : ℝ) + 1
        linarith
    have himg := LinearMap.image_convexHull (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap C
    simp only [LinearEquiv.coe_coe, WithLp.coe_symm_linearEquiv] at himg
    have hx' : x ∈ convexHull ℝ (WithLp.toLp 2 '' C) := by
      rw [← himg]
      exact ⟨WithLp.ofLp x, hxC, rfl⟩
    refine convexHull_mono ?_ hx'
    rintro _ ⟨y, hy, rfl⟩
    let g : Fin n → ℤ := fun i => if y i = (f i : ℝ) / M then f i else f i + 1
    have hg : ∀ i, y i = (g i : ℝ) / M := by
      intro i
      have hyi := hy i (Set.mem_univ i)
      simp only [g]
      split_ifs with h
      · exact h
      · rcases hyi with h' | h'
        · exact absurd h' h
        · rw [h']
          push_cast
          rfl
    have hgM : ∀ i, (M : ℝ) * y i = g i := by
      intro i
      rw [hg i]
      field_simp
    have hgb : ∀ i, (f i : ℝ) ≤ g i ∧ (g i : ℝ) ≤ f i + 1 := by
      intro i
      simp only [g]
      split_ifs <;> push_cast <;> constructor <;> linarith
    have hyeq : WithLp.toLp 2 y = gp n M g := by
      unfold gp
      congr 1
      funext i
      exact hg i
    refine ⟨g, ?_, hyeq.symm⟩
    rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · intro i
      rw [Finset.mem_Icc]
      have hxi : |x i| ≤ R := by
        have := PiLp.norm_apply_le x i
        rw [Real.norm_eq_abs] at this
        linarith
      have hxi' := abs_le.mp hxi
      have e1 := hf1 i
      have e2 := hf2 i
      have gb := hgb i
      have hBr : (Bd : ℝ) = ((R : ℝ) + 1) * M := by
        rw [hBd]
        push_cast
        ring
      have m1 : (M : ℝ) * x i ≤ M * R := by nlinarith
      have m2 : -((M : ℝ) * R) ≤ M * x i := by nlinarith
      have c1 : -(Bd : ℝ) ≤ g i := by nlinarith
      have c2 : (g i : ℝ) ≤ Bd := by nlinarith
      exact ⟨by exact_mod_cast c1, by exact_mod_cast c2⟩
    · rw [← hyeq]
      set y' := WithLp.toLp 2 y with hy'
      let z : EuclideanSpace ℝ (Fin n) := ((M : ℝ) / n) • (y' - x)
      have hzi : ∀ i, z i = ((M : ℝ) * y i - M * x i) / n := by
        intro i
        simp only [z, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hy']
        ring
      have hz : z ∈ K := by
        apply h1
        rw [mem_closedBall, dist_zero_right]
        have hsq : ‖z‖ ^ 2 ≤ 1 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          calc (∑ i, (z i) ^ 2) ≤ ∑ _i : Fin n, (1 / (n : ℝ) ^ 2) := by
                apply Finset.sum_le_sum
                intro i _
                rw [hzi i, hgM i, div_pow]
                apply div_le_div_of_nonneg_right _ (by positivity)
                have e1 := hf1 i
                have e2 := hf2 i
                have gb := hgb i
                nlinarith
            _ = 1 / n := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp
            _ ≤ 1 := by
                rw [div_le_one (by positivity)]
                exact hnr
        nlinarith [norm_nonneg z]
      refine ⟨p⁻¹ • x + (p⁻¹ * ((n : ℝ) / M)) • z, ?_, ?_⟩
      · apply hK hx hz (by positivity) (by positivity)
        rw [← mul_one_add, mul_comm, ← hp]
        field_simp
      · simp only
        rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hppos.ne', one_smul,
          ← mul_assoc, mul_inv_cancel₀ hppos.ne', one_mul]
        simp only [z, smul_smul]
        rw [show (n : ℝ) / M * (M / n) = 1 by field_simp, one_smul]
        abel
  · apply convexHull_min
    · rintro _ ⟨u, hu, rfl⟩
      exact (Finset.mem_filter.mp hu).2
    · simpa only [Set.image_smul] using hK.smul p

end OMA.A2103Grid

theorem OMA.solution : OMA.R_arxiv_2103_10004_R2.H2 := by
  intro n R M hn hM K hK h1 h2
  exact OMA.A2103Grid.key n R M hn hM K hK h1 h2
