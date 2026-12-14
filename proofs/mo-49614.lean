import OMAStatements.S_mo_49614

open OMA.S_mo_49614
open scoped TensorProduct

namespace OMA.MO49614

noncomputable abbrev J : Ideal Series := Ideal.span (Set.range MvPowerSeries.X)

lemma compComplete (M : Type*) [AddCommGroup M] [Module Poly M] :
    letI : Module Series (AdicCompletion originIdeal M) := Module.compHom _ completionEquiv.toRingHom
    IsAdicComplete J (AdicCompletion originIdeal M) := by
  let e := MvPowerSeries.toAdicCompletionAlgEquiv (Fin 2) ℂ
  letI : Module Series (AdicCompletion originIdeal M) := Module.compHom _ completionEquiv.toRingHom
  have : IsScalarTower Poly Series (AdicCompletion originIdeal M) :=
    IsScalarTower.of_algebraMap_smul fun r x => by
      change completionEquiv (algebraMap Poly Series r) • x = r • x
      rw [show completionEquiv (algebraMap Poly Series r) = algebraMap Poly (AdicCompletion originIdeal Poly) r from e.commutes r]
      exact algebraMap_smul _ _ _
  have he : Ideal.map (algebraMap Poly Series) originIdeal = J := by
    rw [originIdeal, MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp [MvPowerSeries.algebraMap_apply']
  rw [← he, IsAdicComplete.map_algebraMap_iff]
  exact AdicCompletion.isAdicComplete (IsNoetherian.noetherian _)

noncomputable abbrev H : Series := MvPowerSeries.X 1
noncomputable abbrev L (a : ℂ) : Series := MvPowerSeries.X 0 - MvPowerSeries.C a * H
noncomputable def shearArgs (a : ℂ) : Fin 2 → Series :=
  Fin.cases (MvPowerSeries.X 0 + MvPowerSeries.C a * MvPowerSeries.X 1)
    (fun i => MvPowerSeries.X i.succ)
lemma shearHas (a : ℂ) : MvPowerSeries.HasSubst (shearArgs a) := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [shearArgs]
    · change IsNilpotent (MvPowerSeries.constantCoeff (MvPowerSeries.X i.succ : Series))
      simp
  · intro d
    exact Set.toFinite _
noncomputable def shear (a : ℂ) : Series →ₐ[ℂ] Series := MvPowerSeries.substAlgHom (shearHas a)
@[simp] lemma shear_zero (a : ℂ) : shear a (MvPowerSeries.X 0) =
    MvPowerSeries.X 0 + MvPowerSeries.C a * MvPowerSeries.X 1 := by
  rw [shear, MvPowerSeries.substAlgHom_X]
  rfl
@[simp] lemma shear_one (a : ℂ) : shear a (MvPowerSeries.X 1) = MvPowerSeries.X 1 := by
  rw [shear, MvPowerSeries.substAlgHom_X]
  rfl
@[simp] lemma shear_C (a b : ℂ) : shear a (MvPowerSeries.C b) = MvPowerSeries.C b :=
  (shear a).commutes b
lemma shear_inv (a : ℂ) (p : Series) : shear (-a) (shear a p) = p := by
  have hh : (fun i => shear (-a) (shearArgs a i)) = MvPowerSeries.X := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · change shear (-a) (MvPowerSeries.X 0 + MvPowerSeries.C a * MvPowerSeries.X 1) = MvPowerSeries.X 0
      simp only [map_add, map_mul, shear_zero, shear_one, shear_C, map_neg]
      ring
    · have : i = 0 := Subsingleton.elim _ _
      subst i
      exact shear_one _
  simp only [shear, MvPowerSeries.substAlgHom_apply] at hh
  rw [shear, shear, MvPowerSeries.substAlgHom_comp_substAlgHom_apply]
  simp only [MvPowerSeries.substAlgHom_apply, hh, MvPowerSeries.subst_self, id_eq]

abbrev D := MvPowerSeries (Fin 1) ℂ
noncomputable abbrev U : D := MvPowerSeries.X 0
noncomputable def atLine (a : ℂ) : Series →+* D :=
  PowerSeries.constantCoeff.comp ((MvPowerSeries.finSuccEquiv ℂ 1).toRingEquiv.toRingHom.comp (shear a).toRingHom)
lemma finSucc_H : (MvPowerSeries.finSuccEquiv ℂ 1) H = PowerSeries.C U :=
  MvPowerSeries.finSuccEquiv_X_succ (0 : Fin 1)
@[simp] lemma atLine_H (a : ℂ) : atLine a H = U := by
  change PowerSeries.constantCoeff ((MvPowerSeries.finSuccEquiv ℂ 1) (shear a H)) = U
  rw [shear_one, finSucc_H]
  simp
@[simp] lemma atLine_X0 (a : ℂ) : atLine a (MvPowerSeries.X 0) = MvPowerSeries.C a * U := by
  change PowerSeries.constantCoeff ((MvPowerSeries.finSuccEquiv ℂ 1) (shear a (MvPowerSeries.X 0))) = _
  rw [shear_zero, map_add, map_mul, finSucc_H]
  simp
@[simp] lemma atLine_C (a b : ℂ) : atLine a (MvPowerSeries.C b) = MvPowerSeries.C b := by simp [atLine]
lemma atLine_ker (a : ℂ) : RingHom.ker (atLine a) = lineIdeal a := by
  apply le_antisymm
  · intro p hp
    change atLine a p = 0 at hp
    let e := MvPowerSeries.finSuccEquiv ℂ 1
    have h : PowerSeries.X ∣ e (shear a p) := PowerSeries.X_dvd_iff.mpr hp
    obtain ⟨q, hq⟩ := h
    have he : e.symm PowerSeries.X = MvPowerSeries.X 0 := by apply e.injective; simp [e]
    have hh := congrArg (fun s => shear (-a) (e.symm s)) hq
    change shear (-a) (e.symm (e (shear a p))) = shear (-a) (e.symm (PowerSeries.X * q)) at hh
    simp only [AlgEquiv.symm_apply_apply, map_mul, he, shear_inv] at hh
    exact Ideal.mem_span_singleton.mpr ⟨shear (-a) (e.symm q), by simpa [sub_eq_add_neg] using hh⟩
  · apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    change atLine a (L a) = 0
    simp [L]
lemma atLine_surj (a : ℂ) : Function.Surjective (atLine a) := by
  intro d
  let e := MvPowerSeries.finSuccEquiv ℂ 1
  refine ⟨shear (-a) (e.symm (PowerSeries.C d)), ?_⟩
  change PowerSeries.constantCoeff (e (shear a (shear (-a) (e.symm (PowerSeries.C d))))) = d
  rw [show ∀ p, shear a (shear (-a) p) = p from fun p => by simpa using shear_inv (-a) p]
  simp
noncomputable def lineEquiv (a : ℂ) : (Series ⧸ lineIdeal a) ≃+* D :=
  (Ideal.quotEquivOfEq (atLine_ker a).symm).trans (RingHom.quotientKerEquivOfSurjective (atLine_surj a))
@[simp] lemma lineEquiv_mk (a : ℂ) (p : Series) : lineEquiv a (Ideal.Quotient.mk _ p) = atLine a p := by
  simp [lineEquiv]
lemma U_ne : U ≠ 0 := by
  intro h
  have hh := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 1)) h
  simp at hh
lemma line_ne_mem {a b : ℂ} (h : a ≠ b) : L a ∉ lineIdeal b := by
  rw [← atLine_ker]
  change atLine b (L a) ≠ 0
  simp only [L, map_sub, map_mul, atLine_H, atLine_C, atLine_X0, ← sub_mul]
  exact mul_ne_zero (sub_ne_zero.mpr (fun e => h (MvPowerSeries.C_injective e).symm)) U_ne
lemma line_le (a : ℂ) : lineIdeal a ≤ J := by
  apply Ideal.span_le.mpr
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  exact J.sub_mem (Ideal.subset_span ⟨0, rfl⟩) (J.mul_mem_left _ (Ideal.subset_span ⟨1, rfl⟩))
lemma sepLines (s : Set ℂ) (hs : s.Infinite) (p : Series)
    (hp : ∀ a ∈ s, p ∈ lineIdeal a) : p = 0 := by
  apply IsHausdorff.haus' (I := J) p
  intro n
  rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, show (⊤ : Ideal Series) = 1 from Ideal.one_eq_top.symm, mul_one]
  induction n generalizing s p with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, ha⟩ := hs.nonempty
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp (hp a ha)
    rw [pow_succ']
    refine Ideal.mul_mem_mul (line_le a (Ideal.subset_span (Set.mem_singleton _))) (ih (s \ {a}) (hs.sdiff (Set.finite_singleton _)) q ?_)
    intro b hb
    have : IsDomain D := NoZeroDivisors.to_isDomain _
    have hprime : (lineIdeal b).IsPrime := by rw [← atLine_ker]; exact RingHom.ker_isPrime _
    exact (hprime.mem_or_mem (hp b hb.1)).resolve_left (line_ne_mem (by simpa [eq_comm] using hb.2))

lemma imageJ (a : ℂ) : J.map (Ideal.Quotient.mk (lineIdeal a)) = Ideal.span {Ideal.Quotient.mk (lineIdeal a) H} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · change Ideal.Quotient.mk (lineIdeal a) (MvPowerSeries.X 0) ∈ Ideal.span {Ideal.Quotient.mk (lineIdeal a) H}
      have he : Ideal.Quotient.mk (lineIdeal a) (MvPowerSeries.X 0) =
          Ideal.Quotient.mk (lineIdeal a) (MvPowerSeries.C a * H) := by
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [he, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · have : i = 0 := Subsingleton.elim _ _
      subst i
      exact Ideal.subset_span (Set.mem_singleton _)
  · exact Ideal.span_le.mpr fun _ hx => (Set.mem_singleton_iff.mp hx) ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨1, rfl⟩)

lemma lineHaus (a : ℂ) : IsHausdorff (J.map (Ideal.Quotient.mk (lineIdeal a))) (Series ⧸ lineIdeal a) := by
  apply (IsHausdorff.congr_ringEquiv _ (lineEquiv a)).mp
  rw [imageJ, Ideal.map_span, Set.image_singleton]
  simp only [lineEquiv_mk, atLine_H]
  have he : Set.range (MvPowerSeries.X : Fin 1 → D) = {U} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      rw [show i = 0 from Subsingleton.elim _ _]
      rfl
    · rintro (rfl : x = U)
      exact ⟨0, rfl⟩
  rw [← he]
  infer_instance

lemma line_pow (a : ℂ) (n : ℕ) :
    (Ideal.Quotient.mk (lineIdeal a) H) ^ n ∉ Ideal.span {(Ideal.Quotient.mk (lineIdeal a) H) ^ (n+1)} := by
  intro h
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp h
  have he := congrArg (lineEquiv a) hy
  simp only [map_pow, map_mul, lineEquiv_mk, atLine_H, pow_succ, mul_assoc] at he
  have h_one : (1 : D) = U * lineEquiv a y := mul_left_cancel₀ (pow_ne_zero n U_ne) (by simpa only [mul_one] using he)
  have hh := congrArg MvPowerSeries.constantCoeff h_one
  simp at hh

section
variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]

lemma precomplete_quot {N : Type*} [AddCommGroup N]
    [Module R N] (I : Ideal R) [IsPrecomplete I M]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) : IsPrecomplete I N := by
  apply AdicCompletion.of_surjective_iff.1
  intro x
  obtain ⟨y, rfl⟩ := AdicCompletion.map_surjective I hf x
  obtain ⟨m, rfl⟩ := AdicCompletion.of_surjective I M y
  exact ⟨f m, (AdicCompletion.map_of I f m).symm⟩

lemma finite_index (b : Module.Basis ι R M) (u : R)
    (hu : ∀ n : ℕ, u ^ n ∉ Ideal.span {u ^ (n + 1)})
    [IsPrecomplete (Ideal.span {u}) M] : Finite ι := by
  classical
  by_contra hn
  have : Infinite ι := not_finite_iff_infinite.mp hn
  let e := Infinite.natEmbedding ι
  let I : Ideal R := Ideal.span {u}
  let p (n : ℕ) : M := ∑ i ∈ Finset.range n, u ^ i • b (e i)
  have hc : ∀ {m n : ℕ}, m ≤ n → p m ≡ p n [SMOD (I ^ m • ⊤ : Submodule R M)] := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      refine ih.trans ?_
      apply SModEq.sub_mem.mpr
      have hnt : u ^ n • b (e n) ∈ (I ^ n • ⊤ : Submodule R M) :=
        Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton u)) n) trivial
      have ht := (Submodule.pow_smul_top_le I M hn) hnt
      simpa [p, Finset.sum_range_succ, sub_add_eq_sub_sub] using Submodule.neg_mem _ ht
  obtain ⟨x, hx⟩ := IsPrecomplete.prec (I := I) (inferInstance : IsPrecomplete I M) hc
  obtain ⟨n, hn⟩ : ∃ n, e n ∉ (b.repr x).support := by
    by_contra! hh
    exact Set.infinite_range_of_injective e.injective ((b.repr x).support.finite_toSet.subset (Set.range_subset_iff.mpr hh))
  let c := b.coord (e n)
  have hc' : c (p (n+1)) = u ^ n := by
    simp [c, p, Module.Basis.coord_apply, Finsupp.single_apply, e.injective.eq_iff, eq_comm]
  have hr := Submodule.mem_map_of_mem (f := c) (SModEq.sub_mem.mp (hx (n+1)))
  have hx' : c x = 0 := by simpa [c, Module.Basis.coord_apply, Finsupp.mem_support_iff] using hn
  rw [Submodule.map_smul'', map_sub, hc', hx', sub_zero] at hr
  apply hu n
  rw [← Ideal.span_singleton_pow]
  exact Ideal.mul_le_left hr

lemma finsupp_mem {I : Ideal R} {x : ι →₀ R} :
    x ∈ I • (⊤ : Submodule R (ι →₀ R)) ↔ ∀ i, x i ∈ I := by
  classical
  constructor
  · intro h i
    let ev : (ι →₀ R) →ₗ[R] R := Finsupp.lapply i
    have hh := Submodule.mem_map_of_mem (f := ev) h
    rw [Submodule.map_smul''] at hh
    exact Ideal.mul_le_left hh
  · intro h
    rw [← Finsupp.sum_single x]
    exact Submodule.sum_mem _ fun i _ => by
      simpa using (Submodule.smul_mem_smul (h i) (show Finsupp.single i (1 : R) ∈ (⊤ : Submodule R (ι →₀ R)) from trivial))

lemma precomplete_finsupp (I : Ideal R) [IsPrecomplete I R] [Finite ι] :
    IsPrecomplete I (ι →₀ R) := by
  classical
  have := Fintype.ofFinite ι
  constructor
  intro f hf
  have hh : ∀ i : ι, ∃ l : R, ∀ n, f n i - l ∈ I ^ n := by
    intro i
    have hc : ∀ {m n : ℕ}, m ≤ n → f m i ≡ f n i [SMOD (I ^ m • ⊤ : Submodule R R)] := by
      intro m n h
      have ht := (finsupp_mem.mp (SModEq.sub_mem.mp (hf h))) i
      simpa [SModEq.sub_mem, Ideal.smul_eq_mul] using ht
    obtain ⟨l, hl⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I R) hc
    exact ⟨l, fun n => by simpa [SModEq.sub_mem, Ideal.smul_eq_mul] using hl n⟩
  choose l hl using hh
  refine ⟨Finsupp.equivFunOnFinite.symm l, fun n => SModEq.sub_mem.mpr (finsupp_mem.mpr fun i => ?_)⟩
  simpa using hl i n

lemma injective_of_split (I : Ideal R) [IsHausdorff I R] [Module.Projective R M]
    (f : (ι →₀ R) →ₗ[R] M) (hf : Function.Surjective f)
    (hk : f.ker ≤ I • ⊤) : Function.Injective f := by
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  let p : (ι →₀ R) →ₗ[R] (ι →₀ R) := LinearMap.id - g.comp f
  have hp (x) (hx : f x = 0) : p x = x := by simp [p, hx]
  have hpr : p.range ≤ f.ker := by
    rintro x ⟨y, rfl⟩
    have he := LinearMap.congr_fun hg (f y)
    simpa [p, sub_eq_zero] using he.symm
  have hh : f.ker ≤ I • f.ker := by
    intro y hy
    have hmap := Submodule.mem_map_of_mem (f := p) (hk hy)
    rw [Submodule.map_smul'', Submodule.map_top, hp y hy] at hmap
    exact Submodule.smul_mono (le_refl I) hpr hmap
  have hn (n : ℕ) : f.ker ≤ I ^ n • (⊤ : Submodule R (ι →₀ R)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Submodule.mul_smul]; exact hh.trans (Submodule.smul_mono (le_refl I) ih)
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm _ bot_le
  intro x hx
  change x = 0
  apply Finsupp.ext
  intro i
  simp only [Finsupp.zero_apply]
  apply IsHausdorff.haus' (I := I)
  intro n
  simpa [SModEq.sub_mem, Ideal.smul_eq_mul] using (finsupp_mem.mp (hn n hx) i)

noncomputable abbrev Q (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] := (R ⧸ I) ⊗[R] M
noncomputable abbrev q (I : Ideal R) : M →ₗ[R] Q I M := TensorProduct.mk R (R ⧸ I) M 1
lemma qsurj (I : Ideal R) : Function.Surjective (q (M := M) I) := by
  intro z
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (I • (⊤ : Submodule R M)) (TensorProduct.quotTensorEquivQuotSMul M I z)
  exact ⟨x, (TensorProduct.quotTensorEquivQuotSMul M I).injective (by simpa using hx)⟩
lemma qker (I : Ideal R) : (q (M := M) I).ker = I • ⊤ := by
  ext x
  change q I x = 0 ↔ _
  rw [← (TensorProduct.quotTensorEquivQuotSMul M I).map_eq_zero_iff]
  simp

noncomputable def qs (I : Ideal R) : M →ₛₗ[Ideal.Quotient.mk I] Q I M where
  toFun := q I
  map_add' := (q I).map_add
  map_smul' r x := by
    change (1 : R ⧸ I) ⊗ₜ[R] (r • x) = _
    rw [← TensorProduct.smul_tmul]
    rfl

noncomputable def coeffMap (I : Ideal R) : R →ₛₗ[Ideal.Quotient.mk I] (R ⧸ I) where
  toFun := Ideal.Quotient.mk I
  map_add' := map_add _
  map_smul' := map_mul _
noncomputable abbrev fsQ (I : Ideal R) : (ι →₀ R) →ₛₗ[Ideal.Quotient.mk I] (ι →₀ R ⧸ I) :=
  Finsupp.mapRange.linearMap (coeffMap I)
lemma fsQsurj (I : Ideal R) : Function.Surjective (fsQ (ι := ι) I) :=
  Finsupp.mapRange_surjective _ (map_zero (coeffMap I)) Ideal.Quotient.mk_surjective
@[simp] lemma fsQ_apply (I : Ideal R) (x : ι →₀ R) (i : ι) : fsQ I x i = Ideal.Quotient.mk I (x i) := by rfl

noncomputable abbrev combQ (I : Ideal R) (v : ι → M) : (ι →₀ R ⧸ I) →ₗ[R ⧸ I] Q I M :=
  Finsupp.linearCombination (R ⧸ I) (q I ∘ v)
lemma combQ_comm (I : Ideal R) (v : ι → M) (x : ι →₀ R) :
    combQ I v (fsQ I x) = q I (Finsupp.linearCombination R v x) := by
  classical
  have hh : (combQ I v).comp (fsQ I) = (qs I).comp (Finsupp.linearCombination R v) := by
    apply Finsupp.lhom_ext
    intro i r
    simp only [LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
      Finsupp.linearCombination_single, Function.comp_apply]
    exact ((qs I).map_smulₛₗ r (v i)).symm
  exact LinearMap.congr_fun hh x

lemma coeff_in_ideal {I K : Ideal R} (hIK : I ≤ K) {r : R}
    (h : Ideal.Quotient.mk I r ∈ K.map (Ideal.Quotient.mk I)) : r ∈ K := by
  obtain ⟨y, hy, he⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h
  have hh : r - y ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, he, sub_self]
  simpa using K.add_mem (hIK hh) hy

lemma mem_map_smul (I K : Ideal R) {x : M} (hx : x ∈ K • (⊤ : Submodule R M)) :
    q I x ∈ K.map (Ideal.Quotient.mk I) • (⊤ : Submodule (R ⧸ I) (Q I M)) := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr y hy
    exact (qs I).map_smulₛₗ r y ▸ Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr) trivial
  · intro u v hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv

end

set_option maxHeartbeats 1000000 in
lemma freeOfLines (N : Type*) [AddCommGroup N] [Module Series N] [IsAdicComplete J N]
    (s : Set ℂ) (hs : s.Infinite) (hfree : ∀ a ∈ s, Module.Free (Series ⧸ lineIdeal a) (Q (lineIdeal a) N)) :
    Module.Free Series N := by
  classical
  obtain ⟨a, ha⟩ := hs.nonempty
  let I := lineIdeal a
  have hfa : Module.Free (Series ⧸ I) (Q I N) := hfree a ha
  let b := Module.Free.chooseBasis (Series ⧸ I) (Q I N)
  let ι := Module.Free.ChooseBasisIndex (Series ⧸ I) (Q I N)
  have hs0 : IsPrecomplete J (Q I N) := precomplete_quot J (q I) (qsurj I)
  have hs1 : IsPrecomplete (Ideal.span {Ideal.Quotient.mk I H}) (Q I N) := by
    rw [← imageJ a]
    exact IsPrecomplete.map_algebraMap_iff.mpr hs0
  have hi : Finite ι := finite_index b (Ideal.Quotient.mk I H) (line_pow a)
  choose v hv using fun i : ι => qsurj I (b i)
  let f : (ι →₀ Series) →ₗ[Series] N := Finsupp.linearCombination Series v
  have hcomb : combQ I v = b.repr.symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro i r
    simp [hv]
  have hpre (x : ι →₀ Series) (hx : f x ∈ J • (⊤ : Submodule Series N)) : x ∈ J • (⊤ : Submodule Series (ι →₀ Series)) := by
    have hp := mem_map_smul I J hx
    rw [← combQ_comm I v x, hcomb] at hp
    have ht := Submodule.mem_map_of_mem (f := b.repr.toLinearMap) hp
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range] at ht
    change b.repr (b.repr.symm (fsQ I x)) ∈ _ at ht
    rw [LinearEquiv.apply_symm_apply] at ht
    exact finsupp_mem.mpr fun i => coeff_in_ideal (I := I) (K := J) (line_le a) (finsupp_mem.mp ht i)
  have hf : Function.Surjective f := by
    have : IsPrecomplete J (ι →₀ Series) := precomplete_finsupp J
    apply surjective_of_mkQ_comp_surjective (I := J)
    intro z
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨x, hx⟩ := fsQsurj I (b.repr (q I y))
    have he : q I (f x) = q I y := by
      rw [← combQ_comm I v x, hcomb, hx]
      simp
    have hh : f x - y ∈ (q (M := N) I).ker := by
      change q I (f x - y) = 0
      rw [map_sub, he, sub_self]
    rw [qker] at hh
    use x
    exact SModEq.sub_mem.mpr (Submodule.smul_mono (line_le a) le_rfl hh)
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    apply le_antisymm _ bot_le
    intro x hx
    change f x = 0 at hx
    change x = 0
    apply Finsupp.ext
    intro i
    simp only [Finsupp.zero_apply]
    apply sepLines s hs
    intro c hc
    let K := lineIdeal c
    have : Module.Free (Series ⧸ K) (Q K N) := hfree c hc
    have : IsHausdorff (J.map (Ideal.Quotient.mk K)) (Series ⧸ K) := lineHaus c
    have hsurj : Function.Surjective (combQ K v) := by
      intro z
      obtain ⟨y, rfl⟩ := qsurj K z
      obtain ⟨w, hw⟩ := hf y
      exact ⟨fsQ K w, (combQ_comm K v w).trans (congrArg (q K) hw)⟩
    have hk : (combQ K v).ker ≤ J.map (Ideal.Quotient.mk K) • ⊤ := by
      intro z hz
      obtain ⟨w, rfl⟩ := fsQsurj K z
      have hw : f w ∈ (q (M := N) K).ker := by
        change q K (Finsupp.linearCombination Series v w) = 0
        rw [← combQ_comm K v w]
        exact hz
      rw [qker] at hw
      have hn := hpre w (Submodule.smul_mono (line_le c) le_rfl hw)
      exact finsupp_mem.mpr fun j => by
        rw [fsQ_apply]
        exact Ideal.mem_map_of_mem _ (finsupp_mem.mp hn j)
    have hInj := injective_of_split _ _ hsurj hk
    have hzero : fsQ K x = 0 := by
      apply hInj
      rw [combQ_comm, map_zero, show Finsupp.linearCombination Series v x = 0 from hx, map_zero]
    change x i ∈ K
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact congrArg (fun z : ι →₀ (Series ⧸ K) => z i) hzero
  exact Module.Free.of_equiv (LinearEquiv.ofBijective f ⟨hinj, hf⟩)

end OMA.MO49614

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_49614.main := by
  intro M _ _ _ h
  letI : Module Series (AdicCompletion originIdeal M) := Module.compHom _ completionEquiv.toRingHom
  have hc : IsAdicComplete OMA.MO49614.J (AdicCompletion originIdeal M) := OMA.MO49614.compComplete M
  have := OMA.MO49614.freeOfLines (AdicCompletion originIdeal M) _ h (fun _ h => h)
  infer_instance
