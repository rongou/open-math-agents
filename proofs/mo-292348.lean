import OMAStatements.S_mo_292348

/- References:
T. Le, Entry-wise interpolation of operators, MathOverflow (2018), https://mathoverflow.net/questions/292348
Aljoša Peperko, Inequalities on the spectral radius, operator norm and numerical radius of the Hadamard weighted geometric mean of positive kernel operators (2018), https://doi.org/10.1080/03081087.2018.1465885
Hölder inequality, Mathlib, https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/MeanInequalities.html#Real.inner_le_Lp_mul_Lq
-/

open scoped ENNReal

namespace Mo292348

open OMA.S_mo_292348

theorem mix_tsum {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (u v : ℕ → ℝ)
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j) (su : Summable u) (sv : Summable v) :
    Summable (fun j => u j ^ t * v j ^ (1 - t)) ∧
      (∑' j, u j ^ t * v j ^ (1 - t)) ≤ (∑' j, u j) ^ t * (∑' j, v j) ^ (1 - t) := by
  have hs : 0 < 1 - t := sub_pos.mpr ht1
  have hpq : (t⁻¹).HolderConjugate ((1 - t)⁻¹) := by
    rw [Real.holderConjugate_iff]
    constructor
    · rw [one_lt_inv₀ ht]
      exact ht1
    · simp
  have hfin (s : Finset ℕ) : ∑ j ∈ s, u j ^ t * v j ^ (1 - t) ≤
      (∑' j, u j) ^ t * (∑' j, v j) ^ (1 - t) := by
    have h := Real.inner_le_Lp_mul_Lq s (fun j => u j ^ t) (fun j => v j ^ (1 - t)) hpq
    have hu' (j : ℕ) : |u j ^ t| ^ t⁻¹ = u j := by
      rw [abs_of_nonneg (Real.rpow_nonneg (hu j) _), ← Real.rpow_mul (hu j),
        mul_inv_cancel₀ ht.ne', Real.rpow_one]
    have hv' (j : ℕ) : |v j ^ (1 - t)| ^ (1 - t)⁻¹ = v j := by
      rw [abs_of_nonneg (Real.rpow_nonneg (hv j) _), ← Real.rpow_mul (hv j),
        mul_inv_cancel₀ hs.ne', Real.rpow_one]
    simp only [hu', hv', one_div, inv_inv] at h
    refine h.trans (mul_le_mul ?_ ?_ (Real.rpow_nonneg (Finset.sum_nonneg fun j _ => hv j) _)
      (Real.rpow_nonneg (tsum_nonneg hu) _))
    · exact Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => hu j)
        (su.sum_le_tsum s (fun j _ => hu j)) ht.le
    · exact Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => hv j)
        (sv.sum_le_tsum s (fun j _ => hv j)) hs.le
  have hsum := summable_of_sum_le
    (f := fun j => u j ^ t * v j ^ (1 - t))
    (fun j => mul_nonneg (Real.rpow_nonneg (hu j) _) (Real.rpow_nonneg (hv j) _)) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

theorem lp_square (x : L2) : ‖x‖ ^ 2 = ∑' j, ‖x j‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ), Real.rpow_natCast] using
    lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x

theorem lp_square_summable (x : L2) : Summable (fun j => ‖x j‖ ^ 2) := by
  have h := (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp x)
  simpa only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ), Real.rpow_natCast] using h

noncomputable def absVector (x : L2) : L2 :=
  ⟨fun j => (‖x j‖ : ℂ), (memℓp_gen_iff (p := 2) (by norm_num)).mpr (by
    simpa only [Complex.norm_of_nonneg (norm_nonneg _), ENNReal.toReal_ofNat,
      ← Nat.cast_ofNat (R := ℝ), Real.rpow_natCast] using lp_square_summable x)⟩

theorem absVector_norm (x : L2) : ‖absVector x‖ = ‖x‖ := by
  apply le_antisymm <;> apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <;>
    rw [lp_square, lp_square] <;>
    simp [absVector]

theorem hasSum_row (A : L2 →L[ℂ] L2) (a : ℕ → ℕ → ℝ)
    (ha : ∀ i j, entry A i j = (a i j : ℂ)) (x : L2) (i : ℕ) :
    HasSum (fun j => a i j * ‖x j‖) ((A (absVector x) i).re) := by
  let e := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i
  have h := (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) (absVector x)).map
    (e.comp A) (e.comp A).continuous
  have hr := h.map Complex.reCLM Complex.reCLM.continuous
  refine hr.congr_fun ?_
  intro j
  change a i j * ‖x j‖ = (A (lp.single 2 j (‖x j‖ : ℂ)) i).re
  have hj : lp.single 2 j (‖x j‖ : ℂ) =
      (‖x j‖ : ℂ) • lp.single (E := fun _ : ℕ => ℂ) 2 j (1 : ℂ) := by
    simpa using lp.single_smul (E := fun _ : ℕ => ℂ) 2 j (‖x j‖ : ℂ) (1 : ℂ)
  rw [hj, map_smul, lp.coeFn_smul, Pi.smul_apply]
  change _ = ((‖x j‖ : ℂ) * entry A i j).re
  rw [ha, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]


theorem rpow_square (x : ℝ) (hx : 0 ≤ x) (s : ℝ) :
    (x ^ s) ^ 2 = (x ^ 2) ^ s := by
  calc
    _ = x ^ (s * ((2 : ℕ) : ℝ)) := by rw [Real.rpow_mul hx, Real.rpow_natCast]
    _ = x ^ (((2 : ℕ) : ℝ) * s) := by rw [mul_comm]
    _ = _ := by rw [Real.rpow_mul hx, Real.rpow_natCast]

theorem construct (A B : L2 →L[ℂ] L2) (a b : ℕ → ℕ → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i j, 0 ≤ b i j)
    (hA : ∀ i j, entry A i j = (a i j : ℂ))
    (hB : ∀ i j, entry B i j = (b i j : ℂ))
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    ∃ C : L2 →L[ℂ] L2,
      (∀ i j, entry C i j = (a i j ^ t * b i j ^ (1 - t) : ℝ)) ∧
      ‖C‖ ≤ ‖A‖ ^ t * ‖B‖ ^ (1 - t) := by
  let c (i j : ℕ) := a i j ^ t * b i j ^ (1 - t)
  have hc i j : 0 ≤ c i j :=
    mul_nonneg (Real.rpow_nonneg (ha i j) _) (Real.rpow_nonneg (hb i j) _)
  let row (x : L2) (i : ℕ) : ℂ := ∑' j, (c i j : ℂ) * x j
  have hrows (x : L2) (i : ℕ) :
      Summable (fun j => ‖(c i j : ℂ) * x j‖) ∧
        ‖row x i‖ ≤ ‖A (absVector x) i‖ ^ t * ‖B (absVector x) i‖ ^ (1 - t) := by
    have hAx := hasSum_row A a hA x i
    have hBx := hasSum_row B b hB x i
    have hu j : 0 ≤ a i j * ‖x j‖ := mul_nonneg (ha i j) (norm_nonneg _)
    have hv j : 0 ≤ b i j * ‖x j‖ := mul_nonneg (hb i j) (norm_nonneg _)
    obtain ⟨hs, hbound⟩ := mix_tsum ht ht1 _ _ hu hv hAx.summable hBx.summable
    have heq j : (a i j * ‖x j‖) ^ t * (b i j * ‖x j‖) ^ (1 - t) =
        ‖(c i j : ℂ) * x j‖ := by
      rw [Real.mul_rpow (ha i j) (norm_nonneg _), Real.mul_rpow (hb i j) (norm_nonneg _),
        norm_mul, Complex.norm_of_nonneg (hc i j)]
      change _ = (a i j ^ t * b i j ^ (1 - t)) * ‖x j‖
      rw [mul_mul_mul_comm, ← Real.rpow_add_of_nonneg (norm_nonneg (x j)) ht.le
        (sub_nonneg.mpr ht1.le), add_sub_cancel, Real.rpow_one]
    have hnorm := hs.congr heq
    refine ⟨hnorm, (norm_tsum_le_tsum_norm hnorm).trans ?_⟩
    calc
      _ = ∑' j, (a i j * ‖x j‖) ^ t * (b i j * ‖x j‖) ^ (1 - t) :=
        tsum_congr (fun j => (heq j).symm)
      _ ≤ _ := hbound
      _ ≤ _ := by
        refine mul_le_mul (Real.rpow_le_rpow (tsum_nonneg hu) ?_ ht.le)
          (Real.rpow_le_rpow (tsum_nonneg hv) ?_ (sub_nonneg.mpr ht1.le))
          (Real.rpow_nonneg (tsum_nonneg hv) _) (Real.rpow_nonneg (norm_nonneg _) _)
        · rw [hAx.tsum_eq]
          exact Complex.re_le_norm _
        · rw [hBx.tsum_eq]
          exact Complex.re_le_norm _
  have hsum (x : L2) (i : ℕ) : Summable (fun j => (c i j : ℂ) * x j) :=
    (hrows x i).1.of_norm_bounded (fun _ => le_rfl)
  have hsquares (x : L2) :
      Summable (fun i => ‖row x i‖ ^ 2) ∧
        (∑' i, ‖row x i‖ ^ 2) ≤ (‖A‖ ^ t * ‖B‖ ^ (1 - t) * ‖x‖) ^ 2 := by
    let u (i : ℕ) := ‖A (absVector x) i‖ ^ 2
    let v (i : ℕ) := ‖B (absVector x) i‖ ^ 2
    have hu i : 0 ≤ u i := sq_nonneg _
    have hv i : 0 ≤ v i := sq_nonneg _
    obtain ⟨hs, hbound⟩ := mix_tsum ht ht1 u v hu hv
      (lp_square_summable _) (lp_square_summable _)
    have hpoint i : ‖row x i‖ ^ 2 ≤ u i ^ t * v i ^ (1 - t) := by
      have h := (sq_le_sq₀ (norm_nonneg (row x i))
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))).mpr
          (hrows x i).2
      simpa only [u, v, mul_pow, rpow_square _ (norm_nonneg _)] using h
    have hf := Summable.of_nonneg_of_le (fun i => sq_nonneg ‖row x i‖) hpoint hs
    refine ⟨hf, (hf.tsum_le_tsum hpoint hs).trans (hbound.trans ?_)⟩
    change (∑' i, ‖A (absVector x) i‖ ^ 2) ^ t *
      (∑' i, ‖B (absVector x) i‖ ^ 2) ^ (1 - t) ≤ _
    rw [← lp_square, ← lp_square, ← rpow_square _ (norm_nonneg _),
      ← rpow_square _ (norm_nonneg _), ← mul_pow]
    apply (sq_le_sq₀ (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)).mpr
    have hAl : ‖A (absVector x)‖ ≤ ‖A‖ * ‖x‖ := by
      simpa only [absVector_norm] using A.le_opNorm (absVector x)
    have hBl : ‖B (absVector x)‖ ≤ ‖B‖ * ‖x‖ := by
      simpa only [absVector_norm] using B.le_opNorm (absVector x)
    calc
      _ ≤ (‖A‖ * ‖x‖) ^ t * (‖B‖ * ‖x‖) ^ (1 - t) :=
        mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hAl ht.le)
          (Real.rpow_le_rpow (norm_nonneg _) hBl (sub_nonneg.mpr ht1.le))
          (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _)
      _ = _ := by
        rw [Real.mul_rpow (norm_nonneg A) (norm_nonneg x),
          Real.mul_rpow (norm_nonneg B) (norm_nonneg x), mul_mul_mul_comm,
          ← Real.rpow_add_of_nonneg (norm_nonneg x) ht.le (sub_nonneg.mpr ht1.le),
          add_sub_cancel, Real.rpow_one]
  let f (x : L2) : L2 := ⟨row x, (memℓp_gen_iff (p := 2) (by norm_num)).mpr (by
    simpa only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ), Real.rpow_natCast]
      using (hsquares x).1)⟩
  let L : L2 →ₗ[ℂ] L2 :=
    { toFun := f
      map_add' := by
        intro x y
        apply lp.ext
        funext i
        change row (x + y) i = row x i + row y i
        simp only [row, lp.coeFn_add, Pi.add_apply, mul_add]
        exact (hsum x i).tsum_add (hsum y i)
      map_smul' := by
        intro z x
        apply lp.ext
        funext i
        change row (z • x) i = z * row x i
        simp only [row, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        simp only [mul_left_comm (c i _ : ℂ) z, tsum_mul_left] }
  have hL (x : L2) : ‖L x‖ ≤ (‖A‖ ^ t * ‖B‖ ^ (1 - t)) * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [lp_square]
    exact (hsquares x).2
  refine ⟨L.mkContinuous _ hL, ?_, L.mkContinuous_norm_le (by positivity) hL⟩
  intro i j
  change row (lp.single 2 j (1 : ℂ)) i = (c i j : ℂ)
  unfold row
  rw [tsum_eq_single j]
  · simp
  · intro k hk
    rw [lp.single_apply_ne _ _ _ hk, mul_zero]

end Mo292348

theorem OMA.solution : type_of% @OMA.S_mo_292348.main := by
  intro A B a b ha hb hA hB t ht ht1
  rcases ht.eq_or_lt with h | h
  · subst t
    exact ⟨B, by simpa using hB, by simp⟩
  rcases ht1.eq_or_lt with h' | h'
  · subst t
    exact ⟨A, by simpa using hA, by simp⟩
  exact Mo292348.construct A B a b ha hb hA hB t h h'
