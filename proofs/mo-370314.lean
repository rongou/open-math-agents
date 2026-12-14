import OMAStatements.S_mo_370314

namespace OMA.S_mo_370314

private lemma zSign_add_one (i : ℤ) : zSign (i + 1) = -zSign i := by
  unfold zSign
  split_ifs <;> omega

private lemma zSign_sub_one (i : ℤ) : zSign (i - 1) = -zSign i := by
  have h := zSign_add_one (i - 1)
  have hsub : (i - 1) + 1 = i := sub_add_cancel i 1
  rw [hsub] at h
  omega

private lemma zSign_neg_nat (p : ℕ) : zSign (-(p : ℤ)) = (-1 : ℤ) ^ p := by
  induction p with
  | zero =>
    simp [zSign]
  | succ p ih =>
    have h1 : -((p + 1 : ℕ) : ℤ) = -(p : ℤ) - 1 := by omega
    rw [h1, zSign_sub_one, ih, pow_succ]
    omega

private lemma finrank_range_le_domain {A B : Type}
    [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
    [AddCommGroup B] [Module ℚ B]
    (f : A →ₗ[ℚ] B) :
    Module.finrank ℚ (LinearMap.range f) ≤ Module.finrank ℚ A := by
  have h := LinearMap.finrank_range_add_finrank_ker f
  omega

private lemma finrank_range_le_codomain {A B : Type}
    [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B]
    (f : A →ₗ[ℚ] B) :
    Module.finrank ℚ (LinearMap.range f) ≤ Module.finrank ℚ B :=
  Submodule.finrank_le (LinearMap.range f)

private lemma exact_dim_eq {A B C : Type}
    [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B]
    [AddCommGroup C] [Module ℚ C]
    {f : A →ₗ[ℚ] B} {g : B →ₗ[ℚ] C} (hfg : IsExactAt f g) :
    Module.finrank ℚ B =
      Module.finrank ℚ (LinearMap.range f) + Module.finrank ℚ (LinearMap.range g) := by
  have h := LinearMap.finrank_range_add_finrank_ker g
  unfold IsExactAt at hfg
  rw [← hfg] at h
  omega

private lemma sum_telescope_sub (F : ℕ → ℤ) (len : ℕ) :
    ∑ k ∈ Finset.range len, (F k - F (k + 1)) = F 0 - F len := by
  induction len with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    omega

private lemma sum_telescope_add (F : ℕ → ℤ) (len : ℕ) :
    ∑ k ∈ Finset.range len, (F (k + 1) - F k) = F len - F 0 := by
  induction len with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    omega

private lemma range_d_le_ker_d (C : CochainComplex) (j : ℤ) :
    LinearMap.range (C.d j) ≤ LinearMap.ker (C.d (j + 1)) := by
  rintro y ⟨x, rfl⟩
  rw [LinearMap.mem_ker]
  have h := LinearMap.congr_fun (C.d_comp_d j) x
  simpa [LinearMap.comp_apply] using h

private lemma finrank_range_d_le_ker_d_aux (C : CochainComplex) (j i : ℤ) (h : j + 1 = i) :
    Module.finrank ℚ (LinearMap.range (C.d j)) ≤ Module.finrank ℚ (LinearMap.ker (C.d i)) := by
  subst h
  exact Submodule.finrank_mono (range_d_le_ker_d C j)

private lemma finrank_range_d_le_ker_d (C : CochainComplex) (i : ℤ) :
    Module.finrank ℚ (LinearMap.range (C.d (i - 1))) ≤
      Module.finrank ℚ (LinearMap.ker (C.d i)) :=
  finrank_range_d_le_ker_d_aux C (i - 1) i (sub_add_cancel i 1)

private lemma finrank_range_d_eq_zero_of_codomain_aux (C : CochainComplex) (j i : ℤ)
    (h : j + 1 = i) (h0 : dimAt C.toZGradedSpace i = 0) :
    Module.finrank ℚ (LinearMap.range (C.d j)) = 0 := by
  subst h
  have hle := finrank_range_le_codomain (C.d j)
  change Module.finrank ℚ (C.space (j + 1)) = 0 at h0
  omega

lemma euler_poincare (C : CochainComplex) (a : ℤ) (len : ℕ)
    (hsupp : IsSupportedIn C.toZGradedSpace a len) :
    cohomVirtualDim C a len = virtualDim C.toZGradedSpace a len := by
  let r : ℤ → ℤ := fun i => (Module.finrank ℚ (LinearMap.range (C.d i)) : ℤ)
  let F : ℕ → ℤ := fun k => zSign (a + (k : ℤ) - 1) * r (a + (k : ℤ) - 1)
  have hterm : ∀ k ∈ Finset.range len,
      zSign (a + (k : ℤ)) * (cohomDim C (a + (k : ℤ)) : ℤ) -
        zSign (a + (k : ℤ)) * (dimAt C.toZGradedSpace (a + (k : ℤ)) : ℤ) =
        F k - F (k + 1) := by
    intro k _
    set i : ℤ := a + (k : ℤ)
    have hrn := LinearMap.finrank_range_add_finrank_ker (C.d i)
    have hle := finrank_range_d_le_ker_d C i
    have hcd : (cohomDim C i : ℤ) =
        (dimAt C.toZGradedSpace i : ℤ) - r i - r (i - 1) := by
      unfold cohomDim dimAt
      change ((Module.finrank ℚ (LinearMap.ker (C.d i)) -
          Module.finrank ℚ (LinearMap.range (C.d (i - 1))) : ℕ) : ℤ) =
        (Module.finrank ℚ (C.space i) : ℤ) -
          (Module.finrank ℚ (LinearMap.range (C.d i)) : ℤ) -
          (Module.finrank ℚ (LinearMap.range (C.d (i - 1))) : ℤ)
      omega
    have hFk1 : F (k + 1) = zSign i * r i := by
      dsimp only [F]
      have hidx : a + ((k + 1 : ℕ) : ℤ) - 1 = i := by omega
      rw [hidx]
    have hFk : F k = zSign (i - 1) * r (i - 1) := rfl
    rw [hcd, hFk, hFk1, zSign_sub_one i]
    have h1 : zSign i * ((dimAt C.toZGradedSpace i : ℤ) - r i - r (i - 1)) -
        zSign i * (dimAt C.toZGradedSpace i : ℤ) =
        zSign i * (-r i - r (i - 1)) := by
      rw [← mul_sub]
      congr 1
      omega
    rw [h1, mul_sub, mul_neg, neg_mul]
    omega
  have hdiff : cohomVirtualDim C a len - virtualDim C.toZGradedSpace a len = F 0 - F len := by
    unfold cohomVirtualDim virtualDim
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm, sum_telescope_sub]
  have hF0 : F 0 = 0 := by
    dsimp only [F, r]
    have hidx : a + ((0 : ℕ) : ℤ) - 1 = a - 1 := by omega
    rw [hidx]
    have h0 : dimAt C.toZGradedSpace (a - 1) = 0 := hsupp (a - 1) (Or.inl (by omega))
    have hle := finrank_range_le_domain (C.d (a - 1))
    change Module.finrank ℚ (C.space (a - 1)) = 0 at h0
    have hr0 : Module.finrank ℚ (LinearMap.range (C.d (a - 1))) = 0 := by omega
    simp [hr0]
  have hFlen : F len = 0 := by
    dsimp only [F, r]
    have h0 : dimAt C.toZGradedSpace (a + (len : ℤ)) = 0 :=
      hsupp (a + (len : ℤ)) (Or.inr (le_refl _))
    have hr0 : Module.finrank ℚ (LinearMap.range (C.d (a + (len : ℤ) - 1))) = 0 :=
      finrank_range_d_eq_zero_of_codomain_aux C (a + (len : ℤ) - 1) (a + (len : ℤ))
        (sub_add_cancel _ 1) h0
    simp [hr0]
  omega

private lemma exact_at_F_dim {HF HU HRel : ZGradedSpace} (L : TransitivityLES HF HU HRel)
    (j i : ℤ) (h : j + 1 = i) :
    dimAt HF i =
      Module.finrank ℚ (LinearMap.range (L.delta j)) +
        Module.finrank ℚ (LinearMap.range (L.f i)) := by
  subst h
  exact exact_dim_eq (L.exact_at_F j)

lemma upper_amplitude_bound (n : ℤ) (HF HU HRel : ZGradedSpace)
    (hn : 1 ≤ n) (hL : Nonempty (TransitivityLES HF HU HRel))
    (hU : ∀ i : ℤ, 0 < i → dimAt HU i = 0)
    (hRel : ∀ i : ℤ, n - 1 < i → dimAt HRel i = 0)
    (i : ℤ) (hi : n < i) :
    dimAt HF i = 0 := by
  obtain ⟨L⟩ := hL
  have hF := exact_at_F_dim L (i - 1) i (sub_add_cancel i 1)
  have h1 : Module.finrank ℚ (LinearMap.range (L.delta (i - 1))) = 0 := by
    have hle := finrank_range_le_domain (L.delta (i - 1))
    have h0 : dimAt HRel (i - 1) = 0 := hRel (i - 1) (by omega)
    unfold dimAt at h0
    omega
  have h2 : Module.finrank ℚ (LinearMap.range (L.f i)) = 0 := by
    have hle := finrank_range_le_codomain (L.f i)
    have h0 : dimAt HU i = 0 := hU i (by omega)
    unfold dimAt at h0
    omega
  omega

private lemma finrank_range_delta_eq_zero_of_codomain_aux {HF HU HRel : ZGradedSpace}
    (L : TransitivityLES HF HU HRel) (j i : ℤ) (h : j + 1 = i) (h0 : dimAt HF i = 0) :
    Module.finrank ℚ (LinearMap.range (L.delta j)) = 0 := by
  subst h
  have hle := finrank_range_le_codomain (L.delta j)
  unfold dimAt at h0
  omega

lemma virtualDim_additivity (HF HU HRel : ZGradedSpace) (a : ℤ) (len : ℕ)
    (hL : Nonempty (TransitivityLES HF HU HRel))
    (hF : IsSupportedIn HF a len) (_hU : IsSupportedIn HU a len) (hRel : IsSupportedIn HRel a len) :
    virtualDim HF a len = virtualDim HU a len - virtualDim HRel a len := by
  obtain ⟨L⟩ := hL
  let d : ℤ → ℤ := fun i => (Module.finrank ℚ (LinearMap.range (L.delta i)) : ℤ)
  let G : ℕ → ℤ := fun k => zSign (a + (k : ℤ) - 1) * d (a + (k : ℤ) - 1)
  have hterm : ∀ k ∈ Finset.range len,
      zSign (a + (k : ℤ)) * (dimAt HF (a + (k : ℤ)) : ℤ) -
        zSign (a + (k : ℤ)) * (dimAt HU (a + (k : ℤ)) : ℤ) +
        zSign (a + (k : ℤ)) * (dimAt HRel (a + (k : ℤ)) : ℤ) =
        G (k + 1) - G k := by
    intro k _
    set i : ℤ := a + (k : ℤ)
    have hdimF := exact_at_F_dim L (i - 1) i (sub_add_cancel i 1)
    have hdimU : dimAt HU i =
        Module.finrank ℚ (LinearMap.range (L.f i)) +
          Module.finrank ℚ (LinearMap.range (L.g i)) := exact_dim_eq (L.exact_at_U i)
    have hdimRel : dimAt HRel i =
        Module.finrank ℚ (LinearMap.range (L.g i)) +
          Module.finrank ℚ (LinearMap.range (L.delta i)) := exact_dim_eq (L.exact_at_Rel i)
    have hcomb : (dimAt HF i : ℤ) - (dimAt HU i : ℤ) + (dimAt HRel i : ℤ) = d (i - 1) + d i := by
      dsimp only [d]
      omega
    have hGk1 : G (k + 1) = zSign i * d i := by
      dsimp only [G]
      have hidx : a + ((k + 1 : ℕ) : ℤ) - 1 = i := by omega
      rw [hidx]
    have hGk : G k = zSign (i - 1) * d (i - 1) := rfl
    have hfactor : zSign i * (dimAt HF i : ℤ) - zSign i * (dimAt HU i : ℤ) +
        zSign i * (dimAt HRel i : ℤ) =
        zSign i * ((dimAt HF i : ℤ) - (dimAt HU i : ℤ) + (dimAt HRel i : ℤ)) := by
      rw [mul_add, mul_sub]
    rw [hfactor, hcomb, hGk, hGk1, zSign_sub_one i, mul_add, neg_mul]
    omega
  have hsum : virtualDim HF a len - virtualDim HU a len + virtualDim HRel a len = G len - G 0 := by
    unfold virtualDim
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl hterm, sum_telescope_add]
  have hG0 : G 0 = 0 := by
    dsimp only [G, d]
    have hidx : a + ((0 : ℕ) : ℤ) - 1 = a - 1 := by omega
    rw [hidx]
    have h0 : dimAt HRel (a - 1) = 0 := hRel (a - 1) (Or.inl (by omega))
    have hle := finrank_range_le_domain (L.delta (a - 1))
    unfold dimAt at h0
    have hd0 : Module.finrank ℚ (LinearMap.range (L.delta (a - 1))) = 0 := by omega
    simp [hd0]
  have hGlen : G len = 0 := by
    dsimp only [G, d]
    have h0 : dimAt HF (a + (len : ℤ)) = 0 := hF (a + (len : ℤ)) (Or.inr (le_refl _))
    have hd0 : Module.finrank ℚ (LinearMap.range (L.delta (a + (len : ℤ) - 1))) = 0 :=
      finrank_range_delta_eq_zero_of_codomain_aux L (a + (len : ℤ) - 1) (a + (len : ℤ))
        (sub_add_cancel _ 1) h0
    simp [hd0]
  omega

private def finGraded (m : ℤ → ℕ) : ZGradedSpace where
  space i := Fin (m i) → ℚ
  addCommGroup _ := inferInstance
  moduleRat _ := inferInstance
  finiteDim _ := inferInstance

private lemma dimAt_finGraded (m : ℤ → ℕ) (i : ℤ) : dimAt (finGraded m) i = m i := by
  unfold dimAt finGraded
  exact Module.finrank_fin_fun ℚ

private def shiftedPointComplex (p : ℕ) : CochainComplex where
  toZGradedSpace := finGraded (fun i => if i = -(p : ℤ) then 1 else 0)
  d _ := 0
  d_comp_d _ := by simp

private lemma cohomDim_shiftedPointComplex (p : ℕ) (i : ℤ) :
    cohomDim (shiftedPointComplex p) i = if i = -(p : ℤ) then 1 else 0 := by
  unfold cohomDim
  have hker : LinearMap.ker ((shiftedPointComplex p).d i) = ⊤ := LinearMap.ker_zero
  have hrange : LinearMap.range ((shiftedPointComplex p).d (i - 1)) = ⊥ := LinearMap.range_zero
  rw [hker, hrange, finrank_top, finrank_bot, Nat.sub_zero]
  exact Module.finrank_fin_fun ℚ

lemma unbounded_negative_amplitude (p : ℕ) :
    ∃ C : CochainComplex,
      IsSupportedIn C.toZGradedSpace (-(p : ℤ)) (p + 2) ∧
      cohomDim C (-(p : ℤ)) = 1 ∧
      (∀ i : ℤ, i ≠ -(p : ℤ) → cohomDim C i = 0) ∧
      cohomVirtualDim C (-(p : ℤ)) (p + 2) = (-1 : ℤ) ^ p := by
  refine ⟨shiftedPointComplex p, ?_, ?_, ?_, ?_⟩
  · intro i hi
    change dimAt (finGraded (fun j => if j = -(p : ℤ) then 1 else 0)) i = 0
    rw [dimAt_finGraded]
    have hne : i ≠ -(p : ℤ) := by omega
    simp [hne]
  · simp [cohomDim_shiftedPointComplex]
  · intro i hi
    simp [cohomDim_shiftedPointComplex, hi]
  · unfold cohomVirtualDim
    rw [Finset.sum_eq_single 0]
    · simp [cohomDim_shiftedPointComplex, zSign_neg_nat]
    · intro k _ hk0
      have hne : -(p : ℤ) + (k : ℤ) ≠ -(p : ℤ) := by omega
      simp [cohomDim_shiftedPointComplex, hne]
    · intro h0
      exfalso
      exact h0 (Finset.mem_range.mpr (by omega))

private def finCast (m n : ℤ → ℕ) (i j : ℤ) (h : m i = n j) :
    (finGraded m).space i →ₗ[ℚ] (finGraded n).space j where
  toFun v k := v (Fin.cast h.symm k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finCast_range (m n : ℤ → ℕ) (i j : ℤ) (h : m i = n j) :
    LinearMap.range (finCast m n i j h) = ⊤ := by
  ext v
  simp only [Submodule.mem_top, iff_true, LinearMap.mem_range]
  refine ⟨fun k => v (Fin.cast h k), ?_⟩
  funext k
  change v (Fin.cast h (Fin.cast h.symm k)) = v k
  simp

private lemma finCast_ker (m n : ℤ → ℕ) (i j : ℤ) (h : m i = n j) :
    LinearMap.ker (finCast m n i j h) = ⊥ := by
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_bot]
  constructor
  · intro hv
    funext k
    have hk := congr_fun hv (Fin.cast h k)
    change v (Fin.cast h.symm (Fin.cast h k)) = 0 at hk
    change v k = 0
    simpa using hk
  · intro hv
    subst hv
    simp

private lemma submodule_eq_of_finGraded_zero (m : ℤ → ℕ) (i : ℤ) (hm : m i = 0)
    (S T : Submodule ℚ ((finGraded m).space i)) : S = T := by
  ext v
  have hv : v = 0 := by
    funext k
    exact Fin.elim0 (Fin.cast hm k)
  rw [hv]
  exact ⟨fun _ => T.zero_mem, fun _ => S.zero_mem⟩

private def quotientStackLES (d g : ℕ) :
    TransitivityLES
      (finGraded (fun i => if i = 0 then d else if i = 1 then g else 0))
      (finGraded (fun i => if i = 0 then d else 0))
      (finGraded (fun i => if i = 0 then g else 0)) where
  f i :=
    if h : i = 0 then
      finCast (fun i => if i = 0 then d else if i = 1 then g else 0)
        (fun i => if i = 0 then d else 0) i i (by simp [h])
    else
      0
  g _ := 0
  delta i :=
    if h : i = 0 then
      finCast (fun i => if i = 0 then g else 0)
        (fun i => if i = 0 then d else if i = 1 then g else 0) i (i + 1) (by simp [h])
    else
      0
  exact_at_U i := by
    unfold IsExactAt
    by_cases h : i = 0
    · rw [dif_pos h, finCast_range, LinearMap.ker_zero]
    · exact submodule_eq_of_finGraded_zero _ i (by simp [h]) _ _
  exact_at_Rel i := by
    unfold IsExactAt
    by_cases h : i = 0
    · rw [dif_pos h, LinearMap.range_zero, finCast_ker]
    · exact submodule_eq_of_finGraded_zero _ i (by simp [h]) _ _
  exact_at_F i := by
    unfold IsExactAt
    by_cases h0 : i = 0
    · have h1 : ¬ (i + 1 = 0) := by omega
      rw [dif_pos h0, dif_neg h1, finCast_range, LinearMap.ker_zero]
    · by_cases hm1 : i + 1 = 0
      · rw [dif_neg h0, dif_pos hm1, LinearMap.range_zero, finCast_ker]
      · have hne1 : i + 1 ≠ 1 := by omega
        exact submodule_eq_of_finGraded_zero _ (i + 1) (by simp [hm1, hne1]) _ _

lemma quotient_stack_realization (d g : ℕ) :
    ∃ (HF HU HRel : ZGradedSpace),
      Nonempty (TransitivityLES HF HU HRel) ∧
      IsSupportedIn HF 0 2 ∧ IsSupportedIn HU 0 2 ∧ IsSupportedIn HRel 0 2 ∧
      dimAt HU 0 = d ∧ dimAt HU 1 = 0 ∧
      dimAt HRel 0 = g ∧ dimAt HRel 1 = 0 ∧
      dimAt HF 0 = d ∧ dimAt HF 1 = g ∧
      virtualDim HF 0 2 = (d : ℤ) - (g : ℤ) := by
  let HF := finGraded (fun i => if i = 0 then d else if i = 1 then g else 0)
  let HU := finGraded (fun i => if i = 0 then d else 0)
  let HRel := finGraded (fun i => if i = 0 then g else 0)
  refine ⟨HF, HU, HRel, ⟨quotientStackLES d g⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [dimAt_finGraded]
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simp [h0, h1]
  · intro i hi
    rw [dimAt_finGraded]
    have h0 : i ≠ 0 := by omega
    simp [h0]
  · intro i hi
    rw [dimAt_finGraded]
    have h0 : i ≠ 0 := by omega
    simp [h0]
  · simp [HU, dimAt_finGraded]
  · simp [HU, dimAt_finGraded]
  · simp [HRel, dimAt_finGraded]
  · simp [HRel, dimAt_finGraded]
  · simp [HF, dimAt_finGraded]
  · simp [HF, dimAt_finGraded]
  · unfold virtualDim
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [HF, dimAt_finGraded, zSign]
    omega

end OMA.S_mo_370314

theorem OMA.solution : type_of% @OMA.S_mo_370314.main :=
  ⟨OMA.S_mo_370314.euler_poincare,
   OMA.S_mo_370314.upper_amplitude_bound,
   OMA.S_mo_370314.virtualDim_additivity,
   OMA.S_mo_370314.unbounded_negative_amplitude,
   OMA.S_mo_370314.quotient_stack_realization⟩
