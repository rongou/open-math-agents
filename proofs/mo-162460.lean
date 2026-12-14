import OMAStatements.S_mo_162460

/-!
The interpolated norm is the supremum of the infimal convolutions of the
projective norm divided by n + 1 and the injective norm multiplied by n + 1.
The bounded coefficients argument rules out an ℓ₁ sequence by constructing
finite combinations with arbitrarily large coefficient mass and bounded norm.
The injective estimate on projective balls uses the real Rosenthal dichotomy
and the compactness of probability measures on the space of signed tests.
-/

open OMA.S_mo_162460 TopologicalSpace
open MeasureTheory Filter
open scoped BigOperators NNReal TensorProduct Topology

private theorem independent_of_containsEll1
    {V : Type*} [AddCommGroup V] [Module ℝ V] {n : V → ℝ}
    (hn : n 0 = 0) (h : ContainsEll1 n) : ∃ u : ℕ → V, LinearIndependent ℝ u := by
  obtain ⟨u, c, C, hc, _, h⟩ := h
  refine ⟨u, linearIndependent_iff'.2 ?_⟩
  intro s a hs i hi
  have hb := (h s a).1
  rw [hs, hn] at hb
  have hsum : (∑ j ∈ s, |a j|) ≤ 0 := nonpos_of_mul_nonpos_right hb hc
  have hterm : |a i| ≤ ∑ j ∈ s, |a j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (a j)) hi
  exact abs_eq_zero.mp (le_antisymm (hterm.trans hsum) (abs_nonneg _))

private theorem noEll1_of_finiteDimensional
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n : V → ℝ} (hn : n 0 = 0) : ¬ ContainsEll1 n := by
  intro h
  obtain ⟨u, hu⟩ := independent_of_containsEll1 hn h
  exact Module.Finite.not_linearIndependent_of_infinite u hu

private theorem finite_lift (α : TensorNorm) (E F : BanachSpace)
    (u : E ⊗[ℝ] F) (r : ℝ) (hr : α.norm E F u < r) :
    ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
      (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N)
      (v : M ⊗[ℝ] N),
      TensorProduct.map M.subtype N.subtype v = u ∧ α.norm ⟨M⟩ ⟨N⟩ v < r := by
  let A : Set ℝ := {q | ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
    (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N)
    (v : M ⊗[ℝ] N),
    TensorProduct.map M.subtype N.subtype v = u ∧ α.norm ⟨M⟩ ⟨N⟩ v = q}
  have hA : A.Nonempty := by
    obtain ⟨M, N, hM, hN, h⟩ := TensorProduct.exists_finite_submodule_of_setFinite
      {u} (Set.finite_singleton u)
    obtain ⟨v, hv⟩ := h (Set.mem_singleton u)
    exact ⟨α.norm ⟨M⟩ ⟨N⟩ v, M, N, hM, hN, v, hv, rfl⟩
  have hinf : sInf A = α.norm E F u := (α.finitely_generated E F u).symm
  rw [← hinf] at hr
  obtain ⟨q, ⟨M, N, hM, hN, v, hv, rfl⟩, hq⟩ := exists_lt_of_csInf_lt hA hr
  exact ⟨M, N, hM, hN, v, hv, hq⟩

private theorem separable_envelope (E : BanachSpace) (M : ℕ → Submodule ℝ E)
    (hM : ∀ i, FiniteDimensional ℝ (M i)) :
    ∃ (L : Submodule ℝ E), IsClosed (L : Set E) ∧ SeparableSpace L ∧ ∀ i, M i ≤ L := by
  let S : Set E := ⋃ i, (M i : Set E)
  let L := (Submodule.span ℝ S).topologicalClosure
  have hS : IsSeparable S := isSeparable_iUnion.2 fun i => by
    letI := hM i
    exact IsSeparable.of_subtype (M i : Set E)
  have hL : IsSeparable (L : Set E) := by
    rw [Submodule.topologicalClosure_coe]
    exact (hS.span (R := ℝ)).closure
  refine ⟨L, Submodule.isClosed_topologicalClosure _, hL.separableSpace, ?_⟩
  intro i x hx
  exact Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_iUnion.2 ⟨i, hx⟩))

private def submoduleInclusion {E : BanachSpace} {M L : Submodule ℝ E} (h : M ≤ L) :
    M →L[ℝ] L := (Submodule.inclusion h).mkContinuous 1 (by intro x; simp)

private theorem norm_submoduleInclusion_le {E : BanachSpace} {M L : Submodule ℝ E}
    (h : M ≤ L) : ‖submoduleInclusion h‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (by intro x; simp)

private theorem norm_map_le_of_contractions (α : TensorNorm)
    {E₁ E₂ F₁ F₂ : BanachSpace} (S : E₁ →L[ℝ] E₂) (T : F₁ →L[ℝ] F₂)
    (hS : ‖S‖ ≤ 1) (hT : ‖T‖ ≤ 1) (u : E₁ ⊗[ℝ] F₁) :
    α.norm E₂ F₂ (TensorProduct.map S.toLinearMap T.toLinearMap u) ≤ α.norm E₁ F₁ u := by
  have hu := α.norm_nonneg E₁ F₁ u
  calc
    _ ≤ ‖S‖ * ‖T‖ * α.norm E₁ F₁ u := α.map_le E₁ E₂ F₁ F₂ S T u
    _ ≤ 1 * 1 * α.norm E₁ F₁ u := by gcongr
    _ = α.norm E₁ F₁ u := by simp

private theorem simultaneous_finite_lifts {ι : Type*} [Fintype ι]
    (α : ι → TensorNorm) (E F : BanachSpace) (u : ι → E ⊗[ℝ] F) (r : ι → ℝ)
    (hr : ∀ i, (α i).norm E F (u i) < r i) :
    ∃ (L : Submodule ℝ E) (K : Submodule ℝ F)
      (_ : FiniteDimensional ℝ L) (_ : FiniteDimensional ℝ K) (v : ι → L ⊗[ℝ] K),
      ∀ i, TensorProduct.map L.subtype K.subtype (v i) = u i ∧
        (α i).norm ⟨L⟩ ⟨K⟩ (v i) < r i := by
  classical
  have h (i : ι) := finite_lift (α i) E F (u i) (r i) (hr i)
  choose M N hM hN w hw hwr using h
  let L : Submodule ℝ E := Finset.univ.sup M
  let K : Submodule ℝ F := Finset.univ.sup N
  have hML (i : ι) : M i ≤ L := Finset.le_sup (f := M) (Finset.mem_univ i)
  have hNK (i : ι) : N i ≤ K := Finset.le_sup (f := N) (Finset.mem_univ i)
  let hL : FiniteDimensional ℝ L := (Submodule.fg_iff_finiteDimensional L).mp
    (Submodule.fg_finset_sup _ M fun i _ => (Submodule.fg_iff_finiteDimensional _).mpr (hM i))
  let hK : FiniteDimensional ℝ K := (Submodule.fg_iff_finiteDimensional K).mp
    (Submodule.fg_finset_sup _ N fun i _ => (Submodule.fg_iff_finiteDimensional _).mpr (hN i))
  let v (i : ι) := TensorProduct.map (Submodule.inclusion (hML i))
    (Submodule.inclusion (hNK i)) (w i)
  refine ⟨L, K, hL, hK, v, fun i => ⟨?_, ?_⟩⟩
  · dsimp [v]
    rw [TensorProduct.map_map]
    exact hw i
  · let hMi := hM i
    let hNi := hN i
    have hle := norm_map_le_of_contractions (α i)
      (E₁ := ⟨M i⟩) (F₁ := ⟨N i⟩) (E₂ := ⟨L⟩) (F₂ := ⟨K⟩)
      (submoduleInclusion (hML i)) (submoduleInclusion (hNK i))
      (norm_submoduleInclusion_le (hML i)) (norm_submoduleInclusion_le (hNK i)) (w i)
    exact hle.trans_lt (hwr i)

private theorem norm_finset_sum_le (α : TensorNorm) (E F : BanachSpace)
    (s : Finset ℕ) (t : ℕ → E ⊗[ℝ] F) :
    α.norm E F (∑ i ∈ s, t i) ≤ ∑ i ∈ s, α.norm E F (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(α.norm_eq_zero E F 0).2 rfl]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (α.norm_add_le E F _ _).trans (add_le_add_right ih _)

private theorem rosental_submodule (E : BanachSpace) (L : Submodule ℝ E)
    [CompleteSpace L] (hE : IsRosenthal E) : IsRosenthal (⟨L⟩ : BanachSpace) := by
  intro hL
  obtain ⟨u, c, C, hc, hC, h⟩ := hL
  apply hE
  refine ⟨fun i => L.subtype (u i), c, C, hc, hC, ?_⟩
  intro s a
  have heq : ∑ i ∈ s, a i • L.subtype (u i) = L.subtype (∑ i ∈ s, a i • u i) := by
    simp
  rw [heq]
  exact h s a

private theorem separable_counterexample (α : TensorNorm) (E F : BanachSpace)
    (hE : IsRosenthal E) (hF : IsRosenthal F) (h : ContainsEll1 (α.norm E F)) :
    ∃ E' F' : BanachSpace, SeparableSpace E' ∧ SeparableSpace F' ∧
      IsRosenthal E' ∧ IsRosenthal F' ∧ ContainsEll1 (α.norm E' F') := by
  obtain ⟨u, c, C, hc, hC, hu⟩ := h
  have hbound (i : ℕ) : α.norm E F (u i) ≤ C := by
    simpa using (hu {i} (fun _ => 1)).2
  have hlift (i : ℕ) := finite_lift α E F (u i) (C + 1) (by linarith [hbound i])
  choose M N hM hN v hv hvnorm using hlift
  obtain ⟨L, hL, hLsep, hML⟩ := separable_envelope E M hM
  obtain ⟨K, hK, hKsep, hNK⟩ := separable_envelope F N hN
  letI : CompleteSpace L := hL.completeSpace_coe
  letI : CompleteSpace K := hK.completeSpace_coe
  let E' : BanachSpace := ⟨L⟩
  let F' : BanachSpace := ⟨K⟩
  let t (i : ℕ) : E' ⊗[ℝ] F' := TensorProduct.map
    (Submodule.inclusion (hML i)) (Submodule.inclusion (hNK i)) (v i)
  let f : E' ⊗[ℝ] F' →ₗ[ℝ] E ⊗[ℝ] F := TensorProduct.map L.subtype K.subtype
  have hmap (i : ℕ) : f (t i) = u i := by
    change TensorProduct.map L.subtype K.subtype
      (TensorProduct.map (Submodule.inclusion (hML i)) (Submodule.inclusion (hNK i)) (v i)) = u i
    rw [TensorProduct.map_map]
    exact hv i
  have ht (i : ℕ) : α.norm E' F' (t i) ≤ C + 1 := by
    letI := hM i
    letI := hN i
    have hle := norm_map_le_of_contractions α
      (E₁ := ⟨M i⟩) (F₁ := ⟨N i⟩) (E₂ := E') (F₂ := F')
      (submoduleInclusion (hML i)) (submoduleInclusion (hNK i))
      (norm_submoduleInclusion_le (hML i)) (norm_submoduleInclusion_le (hNK i)) (v i)
    exact hle.trans (hvnorm i).le
  refine ⟨E', F', hLsep, hKsep, rosental_submodule E L hE, rosental_submodule F K hF,
    t, c, C + 1, hc, by linarith, ?_⟩
  intro s a
  constructor
  · have heq : f (∑ i ∈ s, a i • t i) = ∑ i ∈ s, a i • u i := by simp [hmap]
    have hle := norm_map_le_of_contractions α (E₁ := E') (F₁ := F') (E₂ := E) (F₂ := F)
      L.subtypeL K.subtypeL (Submodule.norm_subtypeL_le L) (Submodule.norm_subtypeL_le K)
      (∑ i ∈ s, a i • t i)
    change α.norm E F (f (∑ i ∈ s, a i • t i)) ≤ _ at hle
    rw [heq] at hle
    exact (hu s a).1.trans hle
  · calc
      _ ≤ ∑ i ∈ s, α.norm E' F' (a i • t i) := norm_finset_sum_le α E' F' s _
      _ ≤ ∑ i ∈ s, |a i| * (C + 1) := by
        apply Finset.sum_le_sum
        intro i _
        rw [α.norm_smul]
        exact mul_le_mul_of_nonneg_left (ht i) (abs_nonneg _)
      _ = _ := by simp_rw [mul_comm _ (C + 1), Finset.mul_sum]

private noncomputable def asSeminorm (α : TensorNorm) (E F : BanachSpace) :
    Seminorm ℝ (E ⊗[ℝ] F) :=
  Seminorm.of (α.norm E F) (α.norm_add_le E F) (by simpa only [Real.norm_eq_abs] using α.norm_smul E F)

private def scale (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1

private theorem scale_pos (n : ℕ) : 0 < (scale n : ℝ) := by
  change 0 < (n : ℝ) + 1
  positivity

private theorem one_le_scale (n : ℕ) : 1 ≤ (scale n : ℝ) := by
  change 1 ≤ (n : ℝ) + 1
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

private noncomputable def slice (ε π : TensorNorm) (E F : BanachSpace) (n : ℕ) :
    Seminorm ℝ (E ⊗[ℝ] F) :=
  ((scale n)⁻¹ • asSeminorm π E F) ⊓ (scale n • asSeminorm ε E F)

private theorem slice_le_projective (ε π : TensorNorm) (E F : BanachSpace)
    (n : ℕ) (u : E ⊗[ℝ] F) : slice ε π E F n u ≤ (scale n : ℝ)⁻¹ * π.norm E F u := by
  exact inf_le_left (a := (scale n)⁻¹ • asSeminorm π E F) (b := scale n • asSeminorm ε E F) u

private theorem slice_le_injective (ε π : TensorNorm) (E F : BanachSpace)
    (n : ℕ) (u : E ⊗[ℝ] F) : slice ε π E F n u ≤ (scale n : ℝ) * ε.norm E F u := by
  exact inf_le_right (a := (scale n)⁻¹ • asSeminorm π E F) (b := scale n • asSeminorm ε E F) u

private theorem slice_eq_iInf (ε π : TensorNorm) (E F : BanachSpace)
    (n : ℕ) (u : E ⊗[ℝ] F) :
    slice ε π E F n u = ⨅ v : E ⊗[ℝ] F,
      (scale n : ℝ)⁻¹ * π.norm E F v + (scale n : ℝ) * ε.norm E F (u - v) := rfl

private theorem slice_le_cost (ε π : TensorNorm) (E F : BanachSpace)
    (n : ℕ) (u v : E ⊗[ℝ] F) :
    slice ε π E F n u ≤ (scale n : ℝ)⁻¹ * π.norm E F v + (scale n : ℝ) * ε.norm E F (u - v) := by
  exact ciInf_le (Seminorm.bddBelow_range_add (p := (scale n)⁻¹ • asSeminorm π E F)
    (q := scale n • asSeminorm ε E F) (x := u)) v

private theorem slice_le_projective' (ε π : TensorNorm) (E F : BanachSpace)
    (n : ℕ) : slice ε π E F n ≤ asSeminorm π E F := by
  intro u
  apply (slice_le_projective ε π E F n u).trans
  change _ ≤ π.norm E F u
  have hinv : (scale n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_scale n)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv (π.norm_nonneg E F u)

private theorem slices_bounded (ε π : TensorNorm) (E F : BanachSpace) :
    BddAbove (Set.range (slice ε π E F)) := by
  refine ⟨asSeminorm π E F, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact slice_le_projective' ε π E F n

private noncomputable def mixed (ε π : TensorNorm) (E F : BanachSpace) :
    Seminorm ℝ (E ⊗[ℝ] F) := ⨆ n, slice ε π E F n

private theorem slice_le_mixed (ε π : TensorNorm) (E F : BanachSpace) (n : ℕ) :
    slice ε π E F n ≤ mixed ε π E F := le_ciSup (slices_bounded ε π E F) n

private theorem mixed_le_projective (ε π : TensorNorm) (E F : BanachSpace) :
    mixed ε π E F ≤ asSeminorm π E F := ciSup_le (slice_le_projective' ε π E F)

private theorem injective_le_mixed (ε π : TensorNorm) (E F : BanachSpace)
    (h : asSeminorm ε E F ≤ asSeminorm π E F) : asSeminorm ε E F ≤ mixed ε π E F := by
  apply le_trans _ (slice_le_mixed ε π E F 0)
  simpa [slice, scale, inf_eq_right.mpr h]

private theorem mixed_map_le (ε π : TensorNorm) (E₁ E₂ F₁ F₂ : BanachSpace)
    (S : E₁ →L[ℝ] E₂) (T : F₁ →L[ℝ] F₂) (u : E₁ ⊗[ℝ] F₁) :
    mixed ε π E₂ F₂ (TensorProduct.map S.toLinearMap T.toLinearMap u) ≤
      ‖S‖ * ‖T‖ * mixed ε π E₁ F₁ u := by
  let f := TensorProduct.map S.toLinearMap T.toLinearMap
  let K : ℝ := ‖S‖ * ‖T‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  change mixed ε π E₂ F₂ (f u) ≤ K * mixed ε π E₁ F₁ u
  rw [mixed, Seminorm.iSup_apply (slices_bounded ε π E₂ F₂)]
  apply ciSup_le
  intro n
  have hslice : slice ε π E₂ F₂ n (f u) ≤ K * slice ε π E₁ F₁ n u := by
    simp only [slice, Seminorm.inf_apply, Seminorm.smul_apply]
    rw [Real.mul_iInf_of_nonneg hK]
    apply le_ciInf
    intro v
    apply ciInf_le_of_le
      (Seminorm.bddBelow_range_add (p := (scale n)⁻¹ • asSeminorm π E₂ F₂)
        (q := scale n • asSeminorm ε E₂ F₂) (x := f u)) (f v)
    rw [← map_sub]
    have hp := π.map_le E₁ E₂ F₁ F₂ S T v
    have he := ε.map_le E₁ E₂ F₁ F₂ S T (u - v)
    change π.norm E₂ F₂ (f v) ≤ K * π.norm E₁ F₁ v at hp
    change ε.norm E₂ F₂ (f (u - v)) ≤ K * ε.norm E₁ F₁ (u - v) at he
    change (scale n : ℝ)⁻¹ * π.norm E₂ F₂ (f v) + (scale n : ℝ) * ε.norm E₂ F₂ (f (u - v)) ≤
      K * ((scale n : ℝ)⁻¹ * π.norm E₁ F₁ v + (scale n : ℝ) * ε.norm E₁ F₁ (u - v))
    calc
      _ ≤ (scale n : ℝ)⁻¹ * (K * π.norm E₁ F₁ v) +
            (scale n : ℝ) * (K * ε.norm E₁ F₁ (u - v)) :=
        add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
          (mul_le_mul_of_nonneg_left he (by positivity))
      _ = _ := by ring
  exact hslice.trans (mul_le_mul_of_nonneg_left (slice_le_mixed ε π E₁ F₁ n u) hK)

private theorem mixed_finite_lift (ε π : TensorNorm) (E F : BanachSpace)
    (u : E ⊗[ℝ] F) (r : ℝ) (hr : mixed ε π E F u < r) :
    ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
      (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N) (v : M ⊗[ℝ] N),
      TensorProduct.map M.subtype N.subtype v = u ∧ mixed ε π ⟨M⟩ ⟨N⟩ v < r := by
  classical
  let δ := (r - mixed ε π E F u) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδr : mixed ε π E F u + 3 * δ < r := by dsimp [δ]; linarith
  let P := π.norm E F u + 1
  obtain ⟨k, hk⟩ := exists_nat_gt (P / δ)
  have htail (n : ℕ) (hn : k ≤ n) : (scale n : ℝ)⁻¹ * P ≤ δ := by
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (scale_pos n), ← div_le_iff₀' hδ]
    have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hn
    change P / δ ≤ (n : ℝ) + 1
    linarith
  have approx (i : Fin k) : ∃ a : E ⊗[ℝ] F,
      (scale i : ℝ)⁻¹ * π.norm E F a + (scale i : ℝ) * ε.norm E F (u - a) <
        mixed ε π E F u + δ := by
    apply exists_lt_of_ciInf_lt
    rw [← slice_eq_iInf]
    exact (slice_le_mixed ε π E F i u).trans_lt (lt_add_of_pos_right _ hδ)
  choose a ha using approx
  let ι := Option (Fin k × Bool)
  let endpoint : ι → TensorNorm
    | none => π
    | some (_, false) => π
    | some (_, true) => ε
  let term : ι → E ⊗[ℝ] F
    | none => u
    | some (i, false) => a i
    | some (i, true) => u - a i
  let price : ι → ℝ
    | none => P
    | some (i, false) => π.norm E F (a i) + δ
    | some (i, true) => ε.norm E F (u - a i) + δ / (scale i : ℝ)
  have hprice (i : ι) : (endpoint i).norm E F (term i) < price i := by
    rcases i with _ | ⟨i, b⟩
    · exact lt_add_of_pos_right _ zero_lt_one
    · cases b
      · exact lt_add_of_pos_right _ hδ
      · exact lt_add_of_pos_right _ (div_pos hδ (scale_pos i))
  obtain ⟨M, N, hM, hN, v, hv⟩ := simultaneous_finite_lifts endpoint E F term price hprice
  let E' : BanachSpace := ⟨M⟩
  let F' : BanachSpace := ⟨N⟩
  let f : E' ⊗[ℝ] F' →ₗ[ℝ] E ⊗[ℝ] F := TensorProduct.map M.subtype N.subtype
  have hf : Function.Injective f := TensorProduct.map_injective_of_flat_flat _ _
    M.subtype_injective N.subtype_injective
  refine ⟨M, N, hM, hN, v none, (hv none).1, ?_⟩
  have hle (n : ℕ) : slice ε π E' F' n (v none) ≤ mixed ε π E F u + 3 * δ := by
    by_cases hn : n < k
    · let i : Fin k := ⟨n, hn⟩
      have hEq : v none - v (some (i, false)) = v (some (i, true)) := by
        apply hf
        rw [map_sub]
        exact congrArg₂ (· - ·) (hv none).1 (hv (some (i, false))).1 |>.trans
          (hv (some (i, true))).1.symm
      have hp : π.norm E' F' (v (some (i, false))) < π.norm E F (a i) + δ :=
        (hv (some (i, false))).2
      have he : ε.norm E' F' (v (some (i, true))) < ε.norm E F (u - a i) + δ / (scale n : ℝ) :=
        (hv (some (i, true))).2
      have hP := mul_le_mul_of_nonneg_left hp.le (inv_nonneg.mpr (scale_pos n).le)
      have hE := mul_le_mul_of_nonneg_left he.le (scale_pos n).le
      have hInv := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (one_le_scale n)) hδ.le
      have hDiv : (scale n : ℝ) * (δ / (scale n : ℝ)) = δ := by
        field_simp [(scale_pos n).ne']
      have hSlice := slice_le_cost ε π E' F' n (v none) (v (some (i, false)))
      rw [hEq] at hSlice
      have hA := ha i
      change (scale n : ℝ)⁻¹ * π.norm E F (a i) + (scale n : ℝ) * ε.norm E F (u - a i) < _ at hA
      simp only [mul_add, hDiv, one_mul] at hP hE hInv
      linarith
    · have hP : π.norm E' F' (v none) ≤ P := (hv none).2.le
      calc
        _ ≤ (scale n : ℝ)⁻¹ * π.norm E' F' (v none) := slice_le_projective ε π E' F' n _
        _ ≤ (scale n : ℝ)⁻¹ * P := mul_le_mul_of_nonneg_left hP (inv_nonneg.mpr (scale_pos n).le)
        _ ≤ δ := htail n (Nat.le_of_not_gt hn)
        _ ≤ _ := by linarith [apply_nonneg (mixed ε π E F) u]
  change mixed ε π E' F' (v none) < r
  rw [mixed, Seminorm.iSup_apply (slices_bounded ε π E' F')]
  exact lt_of_le_of_lt (ciSup_le hle) hδr

private theorem mixed_finitely_generated (ε π : TensorNorm) (E F : BanachSpace)
    (u : E ⊗[ℝ] F) :
    mixed ε π E F u = sInf {r : ℝ | ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
      (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N)
      (v : M ⊗[ℝ] N),
      TensorProduct.map M.subtype N.subtype v = u ∧ mixed ε π ⟨M⟩ ⟨N⟩ v = r} := by
  symm
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨M, N, hM, hN, v, hv, _⟩ := mixed_finite_lift ε π E F u
      (mixed ε π E F u + 1) (lt_add_of_pos_right _ zero_lt_one)
    exact ⟨mixed ε π ⟨M⟩ ⟨N⟩ v, M, N, hM, hN, v, hv, rfl⟩
  · rintro _ ⟨M, N, hM, hN, v, rfl, rfl⟩
    have hle := mixed_map_le ε π ⟨M⟩ E ⟨N⟩ F M.subtypeL N.subtypeL v
    calc
      _ ≤ ‖M.subtypeL‖ * ‖N.subtypeL‖ * mixed ε π ⟨M⟩ ⟨N⟩ v := hle
      _ ≤ 1 * 1 * mixed ε π ⟨M⟩ ⟨N⟩ v := by
        have := Submodule.norm_subtypeL_le M
        have := Submodule.norm_subtypeL_le N
        gcongr
      _ = _ := by simp
  · intro r hr
    obtain ⟨M, N, hM, hN, v, hv, h⟩ := mixed_finite_lift ε π E F u r hr
    exact ⟨mixed ε π ⟨M⟩ ⟨N⟩ v, ⟨M, N, hM, hN, v, hv, rfl⟩, h⟩

private noncomputable def interpolatedTensorNorm (ε π : TensorNorm)
    (h : ∀ E F, asSeminorm ε E F ≤ asSeminorm π E F) : TensorNorm where
  norm E F := mixed ε π E F
  norm_nonneg E F u := apply_nonneg (mixed ε π E F) u
  norm_eq_zero E F u := by
    constructor
    · intro hu
      have hle := injective_le_mixed ε π E F (h E F) u
      rw [hu] at hle
      exact (ε.norm_eq_zero E F u).mp (le_antisymm hle (ε.norm_nonneg E F u))
    · rintro rfl
      exact map_zero _
  norm_add_le E F := map_add_le_add (mixed ε π E F)
  norm_smul E F := by simpa only [Real.norm_eq_abs] using map_smul_eq_mul (mixed ε π E F)
  norm_tmul_le E F x y := (mixed_le_projective ε π E F _).trans (π.norm_tmul_le E F x y)
  dual_le_norm E F f g u := (ε.dual_le_norm E F f g u).trans
    (mul_le_mul_of_nonneg_left (injective_le_mixed ε π E F (h E F) u) (by positivity))
  map_le := mixed_map_le ε π
  finitely_generated := mixed_finitely_generated ε π

private def HasEll1Lower {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : V → ℝ) (u : ℕ → V) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ (s : Finset ℕ) (a : ℕ → ℝ),
    d * (∑ i ∈ s, |a i|) ≤ p (∑ i ∈ s, a i • u i)

private theorem mixed_bounded_approximation (ε π : TensorNorm) (E F : BanachSpace)
    (u : ℕ → E ⊗[ℝ] F) {C : ℝ} (hC : 0 ≤ C) (hu : ∀ i, mixed ε π E F (u i) ≤ C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (v : ℕ → E ⊗[ℝ] F) (P : ℝ),
      (∀ i, π.norm E F (v i) ≤ P) ∧ (∀ i, ε.norm E F (u i - v i) < δ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + 1) / δ)
  have hn' : C + 1 < (scale n : ℝ) * δ := by
    apply (div_lt_iff₀ hδ).mp
    change (C + 1) / δ < (n : ℝ) + 1
    linarith
  have approx (i : ℕ) : ∃ v : E ⊗[ℝ] F,
      (scale n : ℝ)⁻¹ * π.norm E F v + (scale n : ℝ) * ε.norm E F (u i - v) < C + 1 := by
    apply exists_lt_of_ciInf_lt
    rw [← slice_eq_iInf]
    exact ((slice_le_mixed ε π E F n (u i)).trans (hu i)).trans_lt (by linarith)
  choose v hv using approx
  refine ⟨v, (scale n : ℝ) * (C + 1), ?_, ?_⟩
  · intro i
    have hnon := mul_nonneg (scale_pos n).le (ε.norm_nonneg E F (u i - v i))
    have hle : (scale n : ℝ)⁻¹ * π.norm E F (v i) ≤ C + 1 := by linarith [hv i]
    rw [mul_comm, ← div_eq_mul_inv] at hle
    exact (div_le_iff₀ (scale_pos n)).mp hle |>.trans_eq (mul_comm _ _)
  · intro i
    have hnon := mul_nonneg (inv_nonneg.mpr (scale_pos n).le) (π.norm_nonneg E F (v i))
    exact lt_of_mul_lt_mul_left (show (scale n : ℝ) * ε.norm E F (u i - v i) <
      (scale n : ℝ) * δ by linarith [hv i]) (scale_pos n).le

private theorem no_injective_lower_of_mixed_bounded (ε π : TensorNorm) (E F : BanachSpace)
    (hpre : ∀ (v : ℕ → E ⊗[ℝ] F) (P : ℝ),
      (∀ i, π.norm E F (v i) ≤ P) → ¬ HasEll1Lower (ε.norm E F) v)
    (u : ℕ → E ⊗[ℝ] F) {C : ℝ} (hC : 0 ≤ C) (hu : ∀ i, mixed ε π E F (u i) ≤ C) :
    ¬ HasEll1Lower (ε.norm E F) u := by
  rintro ⟨c, hc, hlower⟩
  obtain ⟨v, P, hP, hv⟩ := mixed_bounded_approximation ε π E F u hC hu (δ := c / 2) (by positivity)
  refine hpre v P hP ⟨c / 2, by positivity, ?_⟩
  intro s a
  have hdiff : (∑ i ∈ s, a i • u i) - (∑ i ∈ s, a i • v i) =
      ∑ i ∈ s, a i • (u i - v i) := by
    rw [← Finset.sum_sub_distrib]; simp_rw [smul_sub]
  have htriangle := ε.norm_add_le E F
    ((∑ i ∈ s, a i • u i) - (∑ i ∈ s, a i • v i)) (∑ i ∈ s, a i • v i)
  rw [sub_add_cancel, hdiff] at htriangle
  have herr : ε.norm E F (∑ i ∈ s, a i • (u i - v i)) ≤ c / 2 * (∑ i ∈ s, |a i|) := by
    apply (norm_finset_sum_le ε E F s _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [ε.norm_smul, mul_comm (c / 2)]
    exact mul_le_mul_of_nonneg_left (hv i).le (abs_nonneg _)
  linarith [hlower s a]

private theorem small_tail_combination {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : Seminorm ℝ V) (u : ℕ → V) (m : ℕ)
    (h : ¬ HasEll1Lower p (fun i => u (i + m))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset ℕ) (a : ℕ → ℝ), (∀ i ∈ s, m ≤ i) ∧
      (∑ i ∈ s, |a i|) = 1 ∧ p (∑ i ∈ s, a i • u i) < δ := by
  classical
  have hfail : ∃ (s : Finset ℕ) (a : ℕ → ℝ),
      p (∑ i ∈ s, a i • u (i + m)) < δ * (∑ i ∈ s, |a i|) := by
    by_contra! hn
    exact h ⟨δ, hδ, hn⟩
  obtain ⟨s, a, ha⟩ := hfail
  let A := ∑ i ∈ s, |a i|
  have hA : 0 < A := pos_of_mul_pos_right ((apply_nonneg p _).trans_lt ha) hδ.le
  let emb : ℕ ↪ ℕ := ⟨fun j => j + m, fun _ _ h => Nat.add_right_cancel h⟩
  have hemb (j : ℕ) : emb j = j + m := rfl
  let b (j : ℕ) := A⁻¹ * a (j - m)
  refine ⟨s.map emb, b, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    change m ≤ j + m
    omega
  · rw [Finset.sum_map]
    simp only [b, hemb, Nat.add_sub_cancel, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hA.le), ← Finset.mul_sum]
    exact inv_mul_cancel₀ hA.ne'
  · rw [Finset.sum_map]
    simp only [b, hemb, Nat.add_sub_cancel, mul_smul,
      ← Finset.smul_sum, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hA.le)]
    have hle := mul_lt_mul_of_pos_left ha (inv_pos.mpr hA)
    calc
      _ < A⁻¹ * (δ * A) := hle
      _ = δ := by field_simp [hA.ne']

private theorem merge_combinations {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : ℕ → V) (s t : Finset ℕ) (a b : ℕ → ℝ) (hst : Disjoint s t) :
    ∃ d : ℕ → ℝ, (∑ i ∈ s ∪ t, |d i|) = (∑ i ∈ s, |a i|) + (∑ i ∈ t, |b i|) ∧
      (∑ i ∈ s ∪ t, d i • u i) = (∑ i ∈ s, a i • u i) + (∑ i ∈ t, b i • u i) := by
  refine ⟨fun i => if i ∈ s then a i else b i, ?_, ?_⟩
  · rw [Finset.sum_union hst]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by simp [hi]
    · exact Finset.sum_congr rfl fun i hi => by
        have hni : i ∉ s := fun h => Finset.disjoint_left.mp hst h hi
        simp [hni]
  · rw [Finset.sum_union hst]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by simp [hi]
    · exact Finset.sum_congr rfl fun i hi => by
        have hni : i ∉ s := fun h => Finset.disjoint_left.mp hst h hi
        simp [hni]

private theorem bounded_combinations (ε π : TensorNorm) (E F : BanachSpace)
    (hpre : ∀ (v : ℕ → E ⊗[ℝ] F) (P : ℝ),
      (∀ i, π.norm E F (v i) ≤ P) → ¬ HasEll1Lower (ε.norm E F) v)
    (u : ℕ → E ⊗[ℝ] F) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ (s : Finset ℕ) (a : ℕ → ℝ), mixed ε π E F (∑ i ∈ s, a i • u i) ≤
      C * (∑ i ∈ s, |a i|)) (N : ℕ) :
    ∃ (s : Finset ℕ) (a : ℕ → ℝ), (∑ i ∈ s, |a i|) = N ∧
      ∀ n : ℕ, slice ε π E F n (∑ i ∈ s, a i • u i) ≤ C + (1 - (1 / 2 : ℝ) ^ N) := by
  classical
  have hsingle (i : ℕ) : mixed ε π E F (u i) ≤ C := by
    simpa using hu {i} (fun _ => 1)
  induction N with
  | zero => exact ⟨∅, 0, by simp, fun n => by simpa using hC⟩
  | succ N ih =>
    obtain ⟨s, a, ha, hsa⟩ := ih
    let z := ∑ i ∈ s, a i • u i
    let m := s.sup id + 1
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * π.norm E F z)
    have htail (n : ℕ) (hn : k ≤ n) : slice ε π E F n z ≤ 1 / 2 := by
      apply (slice_le_projective ε π E F n z).trans
      rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (scale_pos n)]
      have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hn
      change π.norm E F z ≤ (1 / 2) * ((n : ℝ) + 1)
      linarith
    let η : ℝ := (1 / 2) ^ (N + 1)
    have hη : 0 < η := by dsimp [η]; positivity
    have hηle : η ≤ 1 / 2 := by
      dsimp [η]
      rw [pow_succ]
      exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    have hno := no_injective_lower_of_mixed_bounded ε π E F hpre (fun i => u (i + m)) hC
      (fun i => hsingle (i + m))
    obtain ⟨t, b, htm, hb, ht⟩ := small_tail_combination (asSeminorm ε E F) u m hno
      (div_pos hη (scale_pos k))
    let w := ∑ i ∈ t, b i • u i
    have hnw : 0 ≤ ε.norm E F w := ε.norm_nonneg E F w
    have hw : mixed ε π E F w ≤ C := by simpa only [w, hb, mul_one] using hu t b
    have hdis : Disjoint s t := Finset.disjoint_left.mpr fun i his hit => by
      have hi := Finset.le_sup (f := id) his
      have hm := htm i hit
      dsimp [m, id] at hi hm
      omega
    obtain ⟨d, hd, hsum⟩ := merge_combinations u s t a b hdis
    refine ⟨s ∪ t, d, by rw [hd, ha, hb, Nat.cast_succ], fun n => ?_⟩
    rw [hsum]
    change slice ε π E F n (z + w) ≤ C + (1 - η)
    apply (map_add_le_add (slice ε π E F n) z w).trans
    by_cases hn : k ≤ n
    · have hs := htail n hn
      have ht := (slice_le_mixed ε π E F n w).trans hw
      linarith
    · have hnk : (scale n : ℝ) ≤ (scale k : ℝ) := by
        change (n : ℝ) + 1 ≤ (k : ℝ) + 1
        have hnk' : n ≤ k := Nat.le_of_lt (Nat.lt_of_not_ge hn)
        exact add_le_add_left (show (n : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr hnk') 1
      have hwsmall : slice ε π E F n w ≤ η := by
        apply (slice_le_injective ε π E F n w).trans
        apply (mul_le_mul_of_nonneg_right hnk hnw).trans
        have ht' : ε.norm E F w < η / (scale k : ℝ) := ht
        rw [mul_comm]
        exact ((lt_div_iff₀ (scale_pos k)).mp ht').le
      have hηeq : (1 / 2 : ℝ) ^ N = 2 * η := by dsimp [η]; rw [pow_succ]; ring
      linarith [hsa n]

private def projectiveCosts (E F : BanachSpace) (u : E ⊗[ℝ] F) : Set ℝ :=
  {r | ∃ (k : ℕ) (x : Fin k → E) (y : Fin k → F),
    (∑ i, x i ⊗ₜ[ℝ] y i) = u ∧ (∑ i, ‖x i‖ * ‖y i‖) = r}

private theorem projectiveCosts_nonempty (E F : BanachSpace) (u : E ⊗[ℝ] F) :
    (projectiveCosts E F u).Nonempty := by
  obtain ⟨k, x, y, h⟩ := TensorProduct.exists_sum_tmul_eq u
  exact ⟨_, k, x, y, h.symm, rfl⟩

private theorem projectiveCosts_nonneg {E F : BanachSpace} {u : E ⊗[ℝ] F}
    {r : ℝ} (hr : r ∈ projectiveCosts E F u) : 0 ≤ r := by
  obtain ⟨k, x, y, _, rfl⟩ := hr
  positivity

private noncomputable def projectiveValue (E F : BanachSpace) (u : E ⊗[ℝ] F) : ℝ :=
  sInf (projectiveCosts E F u)

private theorem projectiveValue_nonneg (E F : BanachSpace) (u : E ⊗[ℝ] F) :
    0 ≤ projectiveValue E F u :=
  le_csInf (projectiveCosts_nonempty E F u) fun _ h => projectiveCosts_nonneg h

private theorem projectiveValue_le_cost {E F : BanachSpace} {u : E ⊗[ℝ] F}
    {r : ℝ} (hr : r ∈ projectiveCosts E F u) : projectiveValue E F u ≤ r :=
  csInf_le ⟨0, fun _ h => projectiveCosts_nonneg h⟩ hr

private theorem projectiveValue_tmul_le (E F : BanachSpace) (x : E) (y : F) :
    projectiveValue E F (x ⊗ₜ[ℝ] y) ≤ ‖x‖ * ‖y‖ := by
  apply projectiveValue_le_cost
  exact ⟨1, fun _ => x, fun _ => y, by simp, by simp⟩

private theorem projectiveValue_zero (E F : BanachSpace) : projectiveValue E F 0 = 0 := by
  apply le_antisymm _ (projectiveValue_nonneg E F 0)
  apply projectiveValue_le_cost
  exact ⟨0, Fin.elim0, Fin.elim0, by simp, by simp⟩

private theorem projective_add_cost {E F : BanachSpace} {u v : E ⊗[ℝ] F} {r t : ℝ}
    (hr : r ∈ projectiveCosts E F u) (ht : t ∈ projectiveCosts E F v) :
    r + t ∈ projectiveCosts E F (u + v) := by
  obtain ⟨k, x, y, hx, rfl⟩ := hr
  obtain ⟨l, p, q, hy, rfl⟩ := ht
  refine ⟨k + l, Fin.addCases x p, Fin.addCases y q, ?_, ?_⟩
  · simp [Fin.sum_univ_add, hx, hy]
  · simp [Fin.sum_univ_add]

private theorem projectiveValue_add_le (E F : BanachSpace) (u v : E ⊗[ℝ] F) :
    projectiveValue E F (u + v) ≤ projectiveValue E F u + projectiveValue E F v := by
  by_contra! h
  let δ := (projectiveValue E F (u + v) - (projectiveValue E F u + projectiveValue E F v)) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨r, hr, hru⟩ := exists_lt_of_csInf_lt (projectiveCosts_nonempty E F u)
    (lt_add_of_pos_right (projectiveValue E F u) hδ)
  obtain ⟨t, ht, htv⟩ := exists_lt_of_csInf_lt (projectiveCosts_nonempty E F v)
    (lt_add_of_pos_right (projectiveValue E F v) hδ)
  have hle := projectiveValue_le_cost (projective_add_cost hr ht)
  dsimp [δ] at hru htv
  linarith

private theorem projectiveValue_smul_le (E F : BanachSpace) (c : ℝ) (u : E ⊗[ℝ] F) :
    projectiveValue E F (c • u) ≤ ‖c‖ * projectiveValue E F u := by
  change _ ≤ ‖c‖ * sInf (projectiveCosts E F u)
  rw [sInf_eq_iInf', Real.mul_iInf_of_nonneg (norm_nonneg c)]
  haveI := (projectiveCosts_nonempty E F u).coe_sort
  apply le_ciInf
  rintro ⟨r, k, x, y, h, rfl⟩
  apply projectiveValue_le_cost
  refine ⟨k, fun i => c • x i, y, ?_, ?_⟩
  · simpa only [Finset.smul_sum, TensorProduct.smul_tmul'] using
      congrArg (fun t : E ⊗[ℝ] F => c • t) h
  · change (∑ i, ‖c • x i‖ * ‖y i‖) = ‖c‖ * ∑ i, ‖x i‖ * ‖y i‖
    simp_rw [norm_smul, mul_assoc, Finset.mul_sum]

private noncomputable def projectiveSeminorm (E F : BanachSpace) :
    Seminorm ℝ (E ⊗[ℝ] F) :=
  Seminorm.ofSMulLE (projectiveValue E F) (projectiveValue_zero E F)
    (projectiveValue_add_le E F) (projectiveValue_smul_le E F)

private theorem dualPair_tmul {E F : BanachSpace} (f : StrongDual ℝ E) (g : StrongDual ℝ F)
    (x : E) (y : F) : dualPair f g (x ⊗ₜ[ℝ] y) = f x * g y := rfl

private theorem dualPair_le_projective (E F : BanachSpace) (f : StrongDual ℝ E) (g : StrongDual ℝ F)
    (u : E ⊗[ℝ] F) : |dualPair f g u| ≤ ‖f‖ * ‖g‖ * projectiveValue E F u := by
  change _ ≤ ‖f‖ * ‖g‖ * sInf (projectiveCosts E F u)
  rw [sInf_eq_iInf', Real.mul_iInf_of_nonneg (by positivity : 0 ≤ ‖f‖ * ‖g‖)]
  haveI := (projectiveCosts_nonempty E F u).coe_sort
  apply le_ciInf
  rintro ⟨r, k, x, y, h, rfl⟩
  change |dualPair f g u| ≤ ‖f‖ * ‖g‖ * ∑ i, ‖x i‖ * ‖y i‖
  rw [← h, map_sum, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [dualPair_tmul, abs_mul]
  calc
    _ ≤ (‖f‖ * ‖x i‖) * (‖g‖ * ‖y i‖) := by
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using f.le_opNorm (x i))
        (by simpa only [Real.norm_eq_abs] using g.le_opNorm (y i)) (abs_nonneg _) (by positivity)
    _ = _ := by ring

private theorem projectiveValue_map_le (E₁ E₂ F₁ F₂ : BanachSpace)
    (S : E₁ →L[ℝ] E₂) (T : F₁ →L[ℝ] F₂) (u : E₁ ⊗[ℝ] F₁) :
    projectiveValue E₂ F₂ (TensorProduct.map S.toLinearMap T.toLinearMap u) ≤
      ‖S‖ * ‖T‖ * projectiveValue E₁ F₁ u := by
  change _ ≤ ‖S‖ * ‖T‖ * sInf (projectiveCosts E₁ F₁ u)
  rw [sInf_eq_iInf', Real.mul_iInf_of_nonneg (by positivity : 0 ≤ ‖S‖ * ‖T‖)]
  haveI := (projectiveCosts_nonempty E₁ F₁ u).coe_sort
  apply le_ciInf
  rintro ⟨r, k, x, y, h, rfl⟩
  have hcost : (∑ i, ‖S (x i)‖ * ‖T (y i)‖) ∈ projectiveCosts E₂ F₂
      (TensorProduct.map S.toLinearMap T.toLinearMap u) := by
    refine ⟨k, fun i => S (x i), fun i => T (y i), ?_, rfl⟩
    rw [← h, map_sum]
    simp
  apply (projectiveValue_le_cost hcost).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ (‖S‖ * ‖x i‖) * (‖T‖ * ‖y i‖) :=
      mul_le_mul (S.le_opNorm _) (T.le_opNorm _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem dualPair_map (E₁ E₂ F₁ F₂ : BanachSpace)
    (S : E₁ →L[ℝ] E₂) (T : F₁ →L[ℝ] F₂)
    (f : StrongDual ℝ E₂) (g : StrongDual ℝ F₂) (u : E₁ ⊗[ℝ] F₁) :
    dualPair f g (TensorProduct.map S.toLinearMap T.toLinearMap u) =
      dualPair (f.comp S) (g.comp T) u := by
  induction u with
  | zero => simp
  | tmul x y => simp [dualPair_tmul]
  | add u v hu hv => simp [hu, hv]

private theorem dualPair_scale {E F : BanachSpace} (f : StrongDual ℝ E) (g : StrongDual ℝ F)
    (a b : ℝ) (u : E ⊗[ℝ] F) : dualPair (a • f) (b • g) u = (a * b) * dualPair f g u := by
  induction u with
  | zero => simp
  | tmul x y => simp [dualPair_tmul]; ring
  | add u v hu hv => simp [hu, hv, mul_add]

private def UnitDual (E : BanachSpace) := {f : StrongDual ℝ E // ‖f‖ ≤ 1}

private noncomputable def pairSeminorm (E F : BanachSpace) (z : UnitDual E × UnitDual F) :
    Seminorm ℝ (E ⊗[ℝ] F) := (normSeminorm ℝ ℝ).comp (dualPair z.1.val z.2.val)

private theorem pairSeminorm_le_projective (E F : BanachSpace) (z : UnitDual E × UnitDual F) :
    pairSeminorm E F z ≤ projectiveSeminorm E F := by
  intro u
  change ‖dualPair z.1.val z.2.val u‖ ≤ projectiveValue E F u
  rw [Real.norm_eq_abs]
  have hprod : ‖z.1.val‖ * ‖z.2.val‖ ≤ 1 := by
    simpa using mul_le_mul z.1.property z.2.property (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have h := mul_le_mul_of_nonneg_right hprod (projectiveValue_nonneg E F u)
  exact (dualPair_le_projective E F z.1.val z.2.val u).trans (by simpa using h)

private theorem pairSeminorms_bounded (E F : BanachSpace) :
    BddAbove (Set.range (pairSeminorm E F)) := by
  refine ⟨projectiveSeminorm E F, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact pairSeminorm_le_projective E F z

private noncomputable def injectiveSeminorm (E F : BanachSpace) : Seminorm ℝ (E ⊗[ℝ] F) :=
  ⨆ z, pairSeminorm E F z

private theorem unitDual_nonempty (E : BanachSpace) : Nonempty (UnitDual E) :=
  ⟨⟨0, by simp⟩⟩

private theorem injective_le_projective (E F : BanachSpace) :
    injectiveSeminorm E F ≤ projectiveSeminorm E F := by
  haveI := unitDual_nonempty E
  haveI := unitDual_nonempty F
  exact ciSup_le (pairSeminorm_le_projective E F)

private theorem dualPair_le_injective (E F : BanachSpace) (f : StrongDual ℝ E) (g : StrongDual ℝ F)
    (u : E ⊗[ℝ] F) : |dualPair f g u| ≤ ‖f‖ * ‖g‖ * injectiveSeminorm E F u := by
  by_cases hf : f = 0
  · subst f
    have h := dualPair_scale (0 : StrongDual ℝ E) g 0 1 u
    simp at h
    simp [h]
  by_cases hg : g = 0
  · subst g
    have h := dualPair_scale f (0 : StrongDual ℝ F) 1 0 u
    simp at h
    simp [h]
  have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hgpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  let f' : UnitDual E := ⟨‖f‖⁻¹ • f, by rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hfpos.le), inv_mul_cancel₀ hfpos.ne']⟩
  let g' : UnitDual F := ⟨‖g‖⁻¹ • g, by rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hgpos.le), inv_mul_cancel₀ hgpos.ne']⟩
  have h := le_ciSup (pairSeminorms_bounded E F) (f', g') u
  change ‖dualPair (‖f‖⁻¹ • f) (‖g‖⁻¹ • g) u‖ ≤ injectiveSeminorm E F u at h
  rw [dualPair_scale, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hfpos.le) (inv_nonneg.mpr hgpos.le)),
    ← mul_inv, ← div_eq_inv_mul] at h
  exact ((div_le_iff₀ (mul_pos hfpos hgpos)).mp h).trans_eq (mul_comm _ _)

private theorem injective_map_le (E₁ E₂ F₁ F₂ : BanachSpace)
    (S : E₁ →L[ℝ] E₂) (T : F₁ →L[ℝ] F₂) (u : E₁ ⊗[ℝ] F₁) :
    injectiveSeminorm E₂ F₂ (TensorProduct.map S.toLinearMap T.toLinearMap u) ≤
      ‖S‖ * ‖T‖ * injectiveSeminorm E₁ F₁ u := by
  haveI := unitDual_nonempty E₂
  haveI := unitDual_nonempty F₂
  rw [injectiveSeminorm, Seminorm.iSup_apply (pairSeminorms_bounded E₂ F₂)]
  apply ciSup_le
  intro z
  change ‖dualPair z.1.val z.2.val (TensorProduct.map S.toLinearMap T.toLinearMap u)‖ ≤ _
  rw [Real.norm_eq_abs, dualPair_map]
  have hS : ‖z.1.val.comp S‖ ≤ ‖S‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa using mul_le_mul_of_nonneg_right z.1.property (norm_nonneg S))
  have hT : ‖z.2.val.comp T‖ ≤ ‖T‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa using mul_le_mul_of_nonneg_right z.2.property (norm_nonneg T))
  exact (dualPair_le_injective E₁ F₁ _ _ u).trans (by gcongr)

private theorem injective_submodule (E F : BanachSpace) (M : Submodule ℝ E) (N : Submodule ℝ F)
    [CompleteSpace M] [CompleteSpace N] (u : M ⊗[ℝ] N) :
    injectiveSeminorm E F (TensorProduct.map M.subtype N.subtype u) =
      injectiveSeminorm ⟨M⟩ ⟨N⟩ u := by
  refine le_antisymm ?_ ?_
  · have hle := injective_map_le ⟨M⟩ E ⟨N⟩ F M.subtypeL N.subtypeL u
    have h : ‖M.subtypeL‖ * ‖N.subtypeL‖ ≤ 1 := by
      simpa using mul_le_mul (Submodule.norm_subtypeL_le M) (Submodule.norm_subtypeL_le N)
        (norm_nonneg N.subtypeL) (by norm_num : (0 : ℝ) ≤ 1)
    exact hle.trans (by simpa using mul_le_mul_of_nonneg_right h (apply_nonneg (injectiveSeminorm ⟨M⟩ ⟨N⟩) u))
  · let E' : BanachSpace := ⟨M⟩
    let F' : BanachSpace := ⟨N⟩
    haveI := unitDual_nonempty E'
    haveI := unitDual_nonempty F'
    change injectiveSeminorm E' F' u ≤ _
    rw [injectiveSeminorm, Seminorm.iSup_apply (pairSeminorms_bounded E' F')]
    apply ciSup_le
    intro z
    obtain ⟨f, hf, hfn⟩ := exists_extension_norm_eq M z.1.val
    obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq N z.2.val
    have hf' : f.comp M.subtypeL = z.1.val := ContinuousLinearMap.ext hf
    have hg' : g.comp N.subtypeL = z.2.val := ContinuousLinearMap.ext hg
    let w : UnitDual E × UnitDual F := ⟨⟨f, hfn.trans_le z.1.property⟩, ⟨g, hgn.trans_le z.2.property⟩⟩
    have he := le_ciSup (pairSeminorms_bounded E F) w (TensorProduct.map M.subtype N.subtype u)
    change ‖dualPair f g (TensorProduct.map M.subtypeL.toLinearMap N.subtypeL.toLinearMap u)‖ ≤ _ at he
    rw [dualPair_map E' E F' F, hf', hg'] at he
    exact he

private theorem finite_tensor_eq_zero_of_pairings (E F : BanachSpace)
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {u : E ⊗[ℝ] F}
    (h : ∀ (f : StrongDual ℝ E) (g : StrongDual ℝ F), dualPair f g u = 0) : u = 0 := by
  let b := Module.finBasis ℝ E
  let c := Module.finBasis ℝ F
  apply (b.tensorProduct c).repr.injective
  ext ij
  let f : StrongDual ℝ E := (b.coord ij.1).toContinuousLinearMap
  let g : StrongDual ℝ F := (c.coord ij.2).toContinuousLinearMap
  have he (v : E ⊗[ℝ] F) : (b.tensorProduct c).repr v ij = dualPair f g v := by
    induction v with
    | zero => simp
    | tmul x y =>
      rw [Module.Basis.tensorProduct_repr_tmul_apply]
      simp [f, g, dualPair_tmul, Module.Basis.coord_apply, smul_eq_mul, mul_comm]
    | add u v hu hv => simp [hu, hv]
  rw [he, h]
  simp

private theorem injective_eq_zero (E F : BanachSpace) (u : E ⊗[ℝ] F) :
    injectiveSeminorm E F u = 0 ↔ u = 0 := by
  constructor
  · intro hu
    obtain ⟨M, N, hM, hN, h⟩ := TensorProduct.exists_finite_submodule_of_setFinite {u} (Set.finite_singleton u)
    obtain ⟨v, hv⟩ := h (Set.mem_singleton u)
    let E' : BanachSpace := ⟨M⟩
    let F' : BanachSpace := ⟨N⟩
    have hu' : injectiveSeminorm E' F' v = 0 := (injective_submodule E F M N v).symm.trans (by
      change TensorProduct.map M.subtype N.subtype v = u at hv
      rw [hv, hu])
    have hvzero : v = 0 := finite_tensor_eq_zero_of_pairings E' F' fun f g => by
      have hle := dualPair_le_injective E' F' f g v
      rw [hu', mul_zero] at hle
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    rw [← hv, hvzero, map_zero]
  · rintro rfl
    exact map_zero _

private theorem finitely_generated_of_lifts
    (q : ∀ E F : BanachSpace, E ⊗[ℝ] F → ℝ)
    (hmap : ∀ (E F : BanachSpace) (M : Submodule ℝ E) (N : Submodule ℝ F)
      [FiniteDimensional ℝ M] [FiniteDimensional ℝ N] (v : M ⊗[ℝ] N),
      q E F (TensorProduct.map M.subtype N.subtype v) ≤ q ⟨M⟩ ⟨N⟩ v)
    (hlift : ∀ (E F : BanachSpace) (u : E ⊗[ℝ] F) (r : ℝ), q E F u < r →
      ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
        (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N) (v : M ⊗[ℝ] N),
        TensorProduct.map M.subtype N.subtype v = u ∧ q ⟨M⟩ ⟨N⟩ v < r)
    (E F : BanachSpace) (u : E ⊗[ℝ] F) :
    q E F u = sInf {r : ℝ | ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
      (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N) (v : M ⊗[ℝ] N),
      TensorProduct.map M.subtype N.subtype v = u ∧ q ⟨M⟩ ⟨N⟩ v = r} := by
  symm
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨M, N, hM, hN, v, hv, _⟩ := hlift E F u (q E F u + 1) (lt_add_of_pos_right _ zero_lt_one)
    exact ⟨q ⟨M⟩ ⟨N⟩ v, M, N, hM, hN, v, hv, rfl⟩
  · rintro _ ⟨M, N, hM, hN, v, rfl, rfl⟩
    exact hmap E F M N v
  · intro r hr
    obtain ⟨M, N, hM, hN, v, hv, h⟩ := hlift E F u r hr
    exact ⟨q ⟨M⟩ ⟨N⟩ v, ⟨M, N, hM, hN, v, hv, rfl⟩, h⟩

private theorem projectiveValue_finite_lift (E F : BanachSpace) (u : E ⊗[ℝ] F)
    (r : ℝ) (hr : projectiveValue E F u < r) :
    ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
      (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N) (v : M ⊗[ℝ] N),
      TensorProduct.map M.subtype N.subtype v = u ∧ projectiveValue ⟨M⟩ ⟨N⟩ v < r := by
  obtain ⟨t, ht, htr⟩ := exists_lt_of_csInf_lt (projectiveCosts_nonempty E F u) hr
  obtain ⟨k, x, y, hu, rfl⟩ := ht
  let M := Submodule.span ℝ (Set.range x)
  let N := Submodule.span ℝ (Set.range y)
  let hM : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let hN : FiniteDimensional ℝ N := FiniteDimensional.span_of_finite ℝ (Set.finite_range y)
  let x' (i : Fin k) : M := ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩
  let y' (i : Fin k) : N := ⟨y i, Submodule.subset_span (Set.mem_range_self i)⟩
  let E' : BanachSpace := ⟨M⟩
  let F' : BanachSpace := ⟨N⟩
  refine ⟨M, N, hM, hN, ∑ i, x' i ⊗ₜ[ℝ] y' i, ?_, ?_⟩
  · simpa [x', y'] using hu
  · have hcost : (∑ i, ‖x i‖ * ‖y i‖) ∈ projectiveCosts E' F' (∑ i, x' i ⊗ₜ[ℝ] y' i) :=
      ⟨k, x', y', rfl, rfl⟩
    exact (projectiveValue_le_cost hcost).trans_lt htr

private noncomputable def projectiveTensorNorm : TensorNorm where
  norm := projectiveValue
  norm_nonneg := projectiveValue_nonneg
  norm_eq_zero E F u := by
    constructor
    · intro h
      have hle := injective_le_projective E F u
      change _ ≤ projectiveValue E F u at hle
      rw [h] at hle
      exact (injective_eq_zero E F u).mp (le_antisymm hle (apply_nonneg (injectiveSeminorm E F) u))
    · rintro rfl
      exact projectiveValue_zero E F
  norm_add_le := projectiveValue_add_le
  norm_smul E F c u := by
    have h := map_smul_eq_mul (projectiveSeminorm E F) c u
    rw [Real.norm_eq_abs] at h
    exact h
  norm_tmul_le := projectiveValue_tmul_le
  dual_le_norm := dualPair_le_projective
  map_le := projectiveValue_map_le
  finitely_generated := finitely_generated_of_lifts projectiveValue (by
    intro E F M N hM hN u
    have h := projectiveValue_map_le ⟨M⟩ E ⟨N⟩ F M.subtypeL N.subtypeL u
    apply h.trans
    have hP := projectiveValue_nonneg ⟨M⟩ ⟨N⟩ u
    calc
      _ ≤ 1 * 1 * projectiveValue ⟨M⟩ ⟨N⟩ u := by
        have := Submodule.norm_subtypeL_le M
        have := Submodule.norm_subtypeL_le N
        gcongr
      _ = _ := by simp) projectiveValue_finite_lift

private noncomputable def injectiveTensorNorm : TensorNorm where
  norm E F := injectiveSeminorm E F
  norm_nonneg E F := apply_nonneg (injectiveSeminorm E F)
  norm_eq_zero := injective_eq_zero
  norm_add_le E F := map_add_le_add (injectiveSeminorm E F)
  norm_smul E F := by simpa only [Real.norm_eq_abs] using map_smul_eq_mul (injectiveSeminorm E F)
  norm_tmul_le E F x y := (injective_le_projective E F _).trans (projectiveValue_tmul_le E F x y)
  dual_le_norm := dualPair_le_injective
  map_le := injective_map_le
  finitely_generated := finitely_generated_of_lifts (fun E F => injectiveSeminorm E F)
    (fun E F M N _ _ v => (injective_submodule E F M N v).le) (by
      intro E F u r hr
      obtain ⟨M, N, hM, hN, h⟩ := TensorProduct.exists_finite_submodule_of_setFinite {u} (Set.finite_singleton u)
      obtain ⟨v, hv⟩ := h (Set.mem_singleton u)
      have he := injective_submodule E F M N v
      change TensorProduct.map M.subtype N.subtype v = u at hv
      rw [hv] at he
      exact ⟨M, N, hM, hN, v, hv, he.symm.trans_lt hr⟩)

private def weakUnitBall (E : BanachSpace) : Set (WeakDual ℝ E) :=
  WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1

private instance weakUnitBall_compact (E : BanachSpace) : CompactSpace (weakUnitBall E) :=
  isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1)

private theorem weakUnitBall_norm_le {E : BanachSpace} (f : weakUnitBall E) :
    ‖WeakDual.toStrongDual f.val‖ ≤ 1 := by
  simpa [weakUnitBall, Metric.mem_closedBall, dist_zero_right] using f.property

private noncomputable def weakUnitBallEval (E : BanachSpace) (x : E) : C(weakUnitBall E, ℝ) :=
  ⟨fun f => f.val x, (WeakDual.eval_continuous x).comp continuous_subtype_val⟩

private noncomputable def tensorEvaluation (E F : BanachSpace) :
    E ⊗[ℝ] F →ₗ[ℝ] C(weakUnitBall E × weakUnitBall F, ℝ) :=
  TensorProduct.lift <| LinearMap.mk₂ ℝ
    (fun x y => (weakUnitBallEval E x).comp ContinuousMap.fst *
      (weakUnitBallEval F y).comp ContinuousMap.snd)
    (by intro x x' y; ext z; simp [weakUnitBallEval, add_mul])
    (by intro a x y; ext z; simp [weakUnitBallEval, smul_eq_mul, mul_assoc])
    (by intro x y y'; ext z; simp [weakUnitBallEval, mul_add])
    (by intro a x y; ext z; simp [weakUnitBallEval, smul_eq_mul, mul_left_comm])

private theorem tensorEvaluation_apply (E F : BanachSpace) (u : E ⊗[ℝ] F)
    (z : weakUnitBall E × weakUnitBall F) : tensorEvaluation E F u z =
      dualPair (WeakDual.toStrongDual z.1.val) (WeakDual.toStrongDual z.2.val) u := by
  induction u with
  | zero => simp
  | tmul x y => rfl
  | add u v hu hv => simp [hu, hv]

private theorem norm_tensorEvaluation (E F : BanachSpace) (u : E ⊗[ℝ] F) :
    ‖tensorEvaluation E F u‖ = injectiveSeminorm E F u := by
  refine le_antisymm ?_ ?_
  · apply (ContinuousMap.norm_le _ (apply_nonneg (injectiveSeminorm E F) u)).mpr
    intro z
    rw [tensorEvaluation_apply]
    let w : UnitDual E × UnitDual F :=
      ⟨⟨WeakDual.toStrongDual z.1.val, weakUnitBall_norm_le z.1⟩,
       ⟨WeakDual.toStrongDual z.2.val, weakUnitBall_norm_le z.2⟩⟩
    exact le_ciSup (pairSeminorms_bounded E F) w u
  · haveI := unitDual_nonempty E
    haveI := unitDual_nonempty F
    rw [injectiveSeminorm, Seminorm.iSup_apply (pairSeminorms_bounded E F)]
    apply ciSup_le
    intro z
    let zE : weakUnitBall E := ⟨StrongDual.toWeakDual z.1.val, by
      simpa [weakUnitBall, Metric.mem_closedBall, dist_zero_right] using z.1.property⟩
    let zF : weakUnitBall F := ⟨StrongDual.toWeakDual z.2.val, by
      simpa [weakUnitBall, Metric.mem_closedBall, dist_zero_right] using z.2.property⟩
    have hle := ContinuousMap.norm_coe_le_norm (tensorEvaluation E F u) (zE, zF)
    rwa [tensorEvaluation_apply] at hle

private def unitSimpleFunctions (E F : BanachSpace) :
    Set C(weakUnitBall E × weakUnitBall F, ℝ) :=
  {z | ∃ (x : E) (y : F), ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ tensorEvaluation E F (x ⊗ₜ[ℝ] y) = z}

private theorem zero_mem_unitSimpleFunctions (E F : BanachSpace) :
    0 ∈ unitSimpleFunctions E F := ⟨0, 0, by simp, by simp, by simp⟩

private theorem normalized_simple_function (E F : BanachSpace) (x : E) (y : F) :
    ∃ z ∈ unitSimpleFunctions E F, (‖x‖ * ‖y‖) • z = tensorEvaluation E F (x ⊗ₜ[ℝ] y) := by
  by_cases hx : x = 0
  · subst x
    exact ⟨0, zero_mem_unitSimpleFunctions E F, by simp⟩
  by_cases hy : y = 0
  · subst y
    exact ⟨0, zero_mem_unitSimpleFunctions E F, by simp⟩
  have hx' := norm_ne_zero_iff.mpr hx
  have hy' := norm_ne_zero_iff.mpr hy
  let x' := ‖x‖⁻¹ • x
  let y' := ‖y‖⁻¹ • y
  have hxnorm : ‖x'‖ ≤ 1 := by
    rw [show x' = ‖x‖⁻¹ • x from rfl, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg x), inv_mul_cancel₀ hx']
  have hynorm : ‖y'‖ ≤ 1 := by
    rw [show y' = ‖y‖⁻¹ • y from rfl, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg y), inv_mul_cancel₀ hy']
  refine ⟨tensorEvaluation E F (x' ⊗ₜ[ℝ] y'), ⟨x', y', hxnorm, hynorm, rfl⟩, ?_⟩
  rw [← map_smul, ← TensorProduct.smul_tmul_smul]
  rw [show ‖x‖ • x' = x from smul_inv_smul₀ hx' x,
      show ‖y‖ • y' = y from smul_inv_smul₀ hy' y]

private theorem projectiveValue_mem_convexHull (E F : BanachSpace) (u : E ⊗[ℝ] F)
    (B : ℝ) (hB : 0 < B) (hu : projectiveValue E F u < B) :
    B⁻¹ • tensorEvaluation E F u ∈ convexHull ℝ (unitSimpleFunctions E F) := by
  obtain ⟨r, hr, hrB⟩ := exists_lt_of_csInf_lt (projectiveCosts_nonempty E F u) hu
  obtain ⟨k, x, y, huv, rfl⟩ := hr
  have hnorm (i : Fin k) := normalized_simple_function E F (x i) (y i)
  choose z hz hsz using hnorm
  let w (i : Fin k) : ℝ := B⁻¹ * (‖x i‖ * ‖y i‖)
  let w' : Fin (k + 1) → ℝ := Fin.cases (1 - ∑ i, w i) w
  let z' : Fin (k + 1) → C(weakUnitBall E × weakUnitBall F, ℝ) := Fin.cases 0 z
  have hsum : ∑ i, w i ≤ 1 := by
    change ∑ i, B⁻¹ * (‖x i‖ * ‖y i‖) ≤ 1
    rw [← Finset.mul_sum, ← div_eq_inv_mul, div_le_iff₀ hB, one_mul]
    exact hrB.le
  have hw' (i : Fin (k + 1)) : 0 ≤ w' i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact sub_nonneg.mpr hsum
    · change 0 ≤ B⁻¹ * (‖x j‖ * ‖y j‖)
      positivity
  have hwOne : ∑ i, w' i = 1 := by rw [Fin.sum_univ_succ]; simp [w']
  have hz' (i : Fin (k + 1)) : z' i ∈ convexHull ℝ (unitSimpleFunctions E F) := by
    apply subset_convexHull ℝ _
    exact Fin.cases (zero_mem_unitSimpleFunctions E F) hz i
  have hmem := (convex_convexHull ℝ (unitSimpleFunctions E F)).sum_mem
    (t := Finset.univ) (fun i _ => hw' i) hwOne (fun i _ => hz' i)
  rw [Fin.sum_univ_succ] at hmem
  simp only [w', z', Fin.cases_zero, Fin.cases_succ, smul_zero, zero_add] at hmem
  have he : (∑ i : Fin k, w i • z i) = B⁻¹ • tensorEvaluation E F u := by
    simp only [w, mul_smul, hsz, ← Finset.smul_sum, ← map_sum, huv]
  exact he ▸ hmem

private theorem sparse_picker (M : ℕ → Set ℕ) (hM : ∀ n, (M n).Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, φ n ∈ M n := by
  choose pick hp hlt using fun n b => (hM n).exists_gt b
  let φ : ℕ → ℕ := Nat.rec (pick 0 0) (fun n v => pick (n + 1) v)
  refine ⟨φ, strictMono_nat_of_lt_succ fun n => hlt (n + 1) (φ n), ?_⟩
  intro n
  cases n with
  | zero => exact hp 0 0
  | succ n => exact hp (n + 1) (φ n)

private theorem real_cauchy_of_no_rational_oscillation (u : ℕ → ℝ)
    (hu : ∀ n, |u n| ≤ 1)
    (h : ∀ a b : ℚ, a < b →
      ¬ (({n | u n ≤ (a : ℝ)} : Set ℕ).Infinite ∧ ({n | (b : ℝ) ≤ u n} : Set ℕ).Infinite)) :
    CauchySeq u := by
  classical
  have hb (n : ℕ) : u n ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hu n)
  obtain ⟨x, _, φ, hφ, hx⟩ := isCompact_Icc.isSeqCompact hb
  by_contra hn
  have hnt : ¬ Tendsto u atTop (𝓝 x) := fun ht => hn ht.cauchySeq
  rw [Metric.tendsto_atTop] at hnt
  push_neg at hnt
  obtain ⟨ε, hε, hfar⟩ := hnt
  let S : Set ℕ := {n | ε ≤ dist (u n) x}
  have hS : S.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨m, hm, hfar'⟩ := hfar (n + 1)
    exact ⟨m, hfar', Nat.lt_of_succ_le hm⟩
  obtain ⟨ψ, hψ, hψS⟩ := sparse_picker (fun _ => S) (fun _ => hS)
  obtain ⟨y, _, χ, hχ, hy⟩ := isCompact_Icc.isSeqCompact (fun n => hb (ψ n))
  have hyx : Tendsto (fun n => dist (u (ψ (χ n))) x) atTop (𝓝 (dist y x)) :=
    hy.dist tendsto_const_nhds
  have hxy : ε ≤ dist y x := ge_of_tendsto hyx
    (Eventually.of_forall fun n => show ε ≤ dist (u (ψ (χ n))) x from hψS (χ n))
  have hne : x ≠ y := by
    rintro rfl
    rw [dist_self] at hxy
    exact hε.not_ge hxy
  have hInfLow {q : ℝ} {l : ℝ} {τ : ℕ → ℕ} (hτ : StrictMono τ)
      (hl : Tendsto (u ∘ τ) atTop (𝓝 l)) (hql : l < q) :
      ({n | u n ≤ q} : Set ℕ).Infinite := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds hql))
    apply Set.infinite_of_forall_exists_gt
    intro n
    let m := max N (n + 1)
    exact ⟨τ m, (hN m (le_max_left _ _)).le,
      (Nat.lt_succ_self n).trans_le ((le_max_right _ _).trans (hτ.id_le m))⟩
  have hInfHigh {q : ℝ} {l : ℝ} {τ : ℕ → ℕ} (hτ : StrictMono τ)
      (hl : Tendsto (u ∘ τ) atTop (𝓝 l)) (hql : q < l) :
      ({n | q ≤ u n} : Set ℕ).Infinite := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.eventually (lt_mem_nhds hql))
    apply Set.infinite_of_forall_exists_gt
    intro n
    let m := max N (n + 1)
    exact ⟨τ m, (hN m (le_max_left _ _)).le,
      (Nat.lt_succ_self n).trans_le ((le_max_right _ _).trans (hτ.id_le m))⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨a, ha, hay⟩ := exists_rat_btwn hlt
    obtain ⟨b, hab, hb'⟩ := exists_rat_btwn hay
    exact h a b (by exact_mod_cast hab) ⟨hInfLow hφ hx ha, hInfHigh (hψ.comp hχ) hy hb'⟩
  · obtain ⟨a, ha, hax⟩ := exists_rat_btwn hlt
    obtain ⟨b, hab, hb'⟩ := exists_rat_btwn hax
    exact h a b (by exact_mod_cast hab) ⟨hInfLow (hψ.comp hχ) hy ha, hInfHigh hφ hx hb'⟩

private def IndependentAt {K : Type*} (f : ℕ → K → ℝ) (φ : ℕ → ℕ) (a b : ℝ) : Prop :=
  ∀ (s : Finset ℕ) (A : Set ℕ), ∃ t : K,
    ∀ i ∈ s, (i ∈ A → b ≤ f (φ i) t) ∧ (i ∉ A → f (φ i) t ≤ a)

private def NoOscillationOn {K : Type*} (f : ℕ → K → ℝ) (M : Set ℕ) (a b : ℝ) : Prop :=
  ∀ t : K, ¬ (({n ∈ M | f n t ≤ a} : Set ℕ).Infinite ∧ ({n ∈ M | b ≤ f n t} : Set ℕ).Infinite)

private noncomputable def natPrefix (M : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun i => i ∈ M)

private theorem mem_natPrefix {M : Set ℕ} {n i : ℕ} : i ∈ natPrefix M n ↔ i < n ∧ i ∈ M := by
  classical
  simp [natPrefix]

private def PrefixAccepts (B : Set (Finset ℕ)) (s : Finset ℕ) (M : Set ℕ) : Prop :=
  ∀ A : Set ℕ, A.Infinite → A ⊆ M ∩ Set.Ioi (s.sup id) →
    ∃ n, natPrefix ((↑s : Set ℕ) ∪ A) n ∈ B

private def PrefixRejects (B : Set (Finset ℕ)) (s : Finset ℕ) (M : Set ℕ) : Prop :=
  ∀ A : Set ℕ, A.Infinite → A ⊆ M → ¬ PrefixAccepts B s A

private theorem accepts_tail {B : Set (Finset ℕ)} {s : Finset ℕ} {M N : Set ℕ}
    (h : PrefixAccepts B s M) (hsub : N ∩ Set.Ioi (s.sup id) ⊆ M) : PrefixAccepts B s N :=
  fun A hA hAN => h A hA (fun i hi => ⟨hsub (hAN hi), (hAN hi).2⟩)

private theorem rejects_tail {B : Set (Finset ℕ)} {s : Finset ℕ} {M N : Set ℕ}
    (h : PrefixRejects B s M) (hsub : N ∩ Set.Ioi (s.sup id) ⊆ M) : PrefixRejects B s N := by
  intro A hA hAN ha
  let A' := A ∩ Set.Ioi (s.sup id)
  have hA' : A'.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨i, hi, hbig⟩ := hA.exists_gt (max n (s.sup id))
    exact ⟨i, ⟨hi, (le_max_right _ _).trans_lt hbig⟩, (le_max_left _ _).trans_lt hbig⟩
  exact h A' hA' (fun i hi => hsub ⟨hAN hi.1, hi.2⟩) (accepts_tail ha (fun _ hi => hi.1.1))

private theorem decide_prefix_family (B : Set (Finset ℕ)) (T : Finset (Finset ℕ))
    (M : Set ℕ) (hM : M.Infinite) : ∃ N : Set ℕ, N.Infinite ∧ N ⊆ M ∧
      ∀ s ∈ T, PrefixAccepts B s N ∨ PrefixRejects B s N := by
  classical
  induction T using Finset.induction_on generalizing M with
  | empty => exact ⟨M, hM, Set.Subset.rfl, by simp⟩
  | insert s T _ ih =>
    obtain ⟨N, hN, hsub, hd⟩ := ih M hM
    by_cases ha : ∃ A : Set ℕ, A.Infinite ∧ A ⊆ N ∧ PrefixAccepts B s A
    · obtain ⟨A, hA, hAN, ha⟩ := ha
      refine ⟨A, hA, hAN.trans hsub, fun t ht => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact Or.inl ha
      · exact (hd _ ht).imp (fun h => accepts_tail h (fun _ hi => hAN hi.1))
          (fun h => rejects_tail h (fun _ hi => hAN hi.1))
    · refine ⟨N, hN, hsub, fun t ht => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact Or.inr (fun A hA hAN ha' => ha ⟨A, hA, hAN, ha'⟩)
      · exact hd _ ht

private structure PrefixFusionState (B : Set (Finset ℕ)) where
  chosen : Finset ℕ
  tail : Set ℕ
  infinite_tail : tail.Infinite
  later : ∀ i ∈ tail, chosen.sup id < i
  decided : ∀ s ⊆ chosen, PrefixAccepts B s tail ∨ PrefixRejects B s tail

private theorem fusion_step (B : Set (Finset ℕ)) (D : PrefixFusionState B) (m : ℕ) (hm : m ∈ D.tail) :
    ∃ D' : PrefixFusionState B, D'.chosen = insert m D.chosen ∧ D'.tail ⊆ D.tail := by
  classical
  let A := D.tail ∩ Set.Ioi m
  have hA : A.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨i, hi, hbig⟩ := D.infinite_tail.exists_gt (max n m)
    exact ⟨i, ⟨hi, (le_max_right _ _).trans_lt hbig⟩, (le_max_left _ _).trans_lt hbig⟩
  obtain ⟨N, hN, hNA, hd⟩ := decide_prefix_family B (insert m D.chosen).powerset A hA
  refine ⟨⟨insert m D.chosen, N, hN, ?_, fun s hs => hd s (Finset.mem_powerset.mpr hs)⟩,
    rfl, fun _ hi => (hNA hi).1⟩
  intro i hi
  simpa only [Finset.sup_insert, id_eq, sup_eq_left.mpr (D.later m hm).le, Set.mem_Ioi] using (hNA hi).2

private theorem decisive_prefix_set (B : Set (Finset ℕ)) (M : Set ℕ) (hM : M.Infinite) :
    ∃ N : Set ℕ, N.Infinite ∧ N ⊆ M ∧ ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ N →
      PrefixAccepts B s N ∨ PrefixRejects B s N := by
  classical
  let A := M ∩ Set.Ioi 0
  have hA : A.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨i, hi, hbig⟩ := hM.exists_gt n
    exact ⟨i, ⟨hi, (Nat.zero_le n).trans_lt hbig⟩, hbig⟩
  obtain ⟨N₀, hN₀, hN₀A, hd₀⟩ := decide_prefix_family B {∅} A hA
  let D₀ : PrefixFusionState B := ⟨∅, N₀, hN₀, fun i hi => by simpa using (hN₀A hi).2,
    fun s hs => hd₀ s (by simpa using hs)⟩
  let pick (D : PrefixFusionState B) := D.infinite_tail.nonempty.choose
  have hp (D : PrefixFusionState B) : pick D ∈ D.tail := D.infinite_tail.nonempty.choose_spec
  let step (D : PrefixFusionState B) := (fusion_step B D (pick D) (hp D)).choose
  let D : ℕ → PrefixFusionState B := Nat.rec D₀ (fun _ d => step d)
  let φ (n : ℕ) := pick (D n)
  have hchosen (n : ℕ) : (D (n + 1)).chosen = insert (φ n) (D n).chosen :=
    (fusion_step B (D n) _ (hp (D n))).choose_spec.1
  have htail (n : ℕ) : (D (n + 1)).tail ⊆ (D n).tail :=
    (fusion_step B (D n) _ (hp (D n))).choose_spec.2
  have ha : Antitone (fun n => (D n).tail) := antitone_nat_of_succ_le htail
  have hc : Monotone (fun n => (D n).chosen) := monotone_nat_of_le_succ fun n => by
    rw [hchosen]
    exact Finset.subset_insert _ _
  have hmem (n : ℕ) : φ n ∈ (D (n + 1)).chosen := by rw [hchosen]; exact Finset.mem_insert_self _ _
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n =>
    (Finset.le_sup (f := id) (hmem n)).trans_lt ((D (n + 1)).later _ (hp (D (n + 1))))
  refine ⟨Set.range φ, Set.infinite_range_of_injective hφ.injective, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (hN₀A (ha (Nat.zero_le n) (hp (D n)))).1
  · intro s hs
    by_cases hse : s.Nonempty
    · obtain ⟨n, hn⟩ := hs (Finset.max'_mem s hse)
      have hsc : s ⊆ (D (n + 1)).chosen := by
        intro i hi
        obtain ⟨j, rfl⟩ := hs hi
        have hle := Finset.le_max' s _ hi
        rw [← hn] at hle
        exact hc (Nat.succ_le_succ (hφ.le_iff_le.mp hle)) (hmem j)
      have hst : Set.range φ ∩ Set.Ioi (s.sup id) ⊆ (D (n + 1)).tail := by
        rintro _ ⟨⟨j, rfl⟩, hj⟩
        have hle := Finset.le_sup (f := id) (Finset.max'_mem s hse)
        have hj' : φ n < φ j := (show φ n ≤ s.sup id from hn.trans_le hle).trans_lt hj
        exact ha (Nat.succ_le_of_lt (hφ.lt_iff_lt.mp hj')) (hp (D j))
      exact ((D (n + 1)).decided s hsc).imp (fun h => accepts_tail h hst) (fun h => rejects_tail h hst)
    · have hse' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hse
      subst s
      have hst : Set.range φ ∩ Set.Ioi ((∅ : Finset ℕ).sup id) ⊆ N₀ := by
        rintro _ ⟨⟨j, rfl⟩, _⟩
        exact ha (Nat.zero_le j) (hp (D j))
      exact (hd₀ ∅ (by simp)).imp (fun h => accepts_tail h hst) (fun h => rejects_tail h hst)

private theorem finite_accepting_extensions (B : Set (Finset ℕ)) (N : Set ℕ) (s : Finset ℕ)
    (hs : PrefixRejects B s N) :
    ({i ∈ N | s.sup id < i ∧ PrefixAccepts B (insert i s) N} : Set ℕ).Finite := by
  classical
  by_contra hfin
  let P := {i ∈ N | s.sup id < i ∧ PrefixAccepts B (insert i s) N}
  have hP : P.Infinite := hfin
  apply hs P hP (fun _ hi => hi.1)
  intro A hA hAP
  let m := Nat.find hA.nonempty
  have hm : m ∈ A := Nat.find_spec hA.nonempty
  have hmp : m ∈ P := (hAP hm).1
  let A' := A ∩ Set.Ioi m
  have hA' : A'.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨i, hi, hbig⟩ := hA.exists_gt (max n m)
    exact ⟨i, ⟨hi, (le_max_right _ _).trans_lt hbig⟩, (le_max_left _ _).trans_lt hbig⟩
  have hsub : A' ⊆ N ∩ Set.Ioi ((insert m s).sup id) := by
    intro i hi
    refine ⟨(hAP hi.1).1.1, ?_⟩
    simpa [Finset.sup_insert, sup_eq_left.mpr hmp.2.1.le] using hi.2
  obtain ⟨n, hn⟩ := hmp.2.2 A' hA' hsub
  refine ⟨n, ?_⟩
  have he : ((↑(insert m s) : Set ℕ) ∪ A') = (↑s : Set ℕ) ∪ A := by
    ext i
    simp only [Finset.coe_insert, Set.mem_union, Set.mem_insert_iff, A', Set.mem_inter_iff, Set.mem_Ioi]
    constructor
    · rintro ((rfl | hi) | ⟨hi, _⟩)
      · exact Or.inr hm
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (hi | hi)
      · exact Or.inl (Or.inr hi)
      · have hle : m ≤ i := Nat.find_min' hA.nonempty hi
        rcases lt_or_eq_of_le hle with hlt | hEq
        · exact Or.inr ⟨hi, hlt⟩
        · exact Or.inl (Or.inl hEq.symm)
  rwa [he] at hn

private theorem reject_next (B : Set (Finset ℕ)) (N : Set ℕ) (hN : N.Infinite)
    (hd : ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ N → PrefixAccepts B s N ∨ PrefixRejects B s N)
    (s : Finset ℕ) (hs : (↑s : Set ℕ) ⊆ N) (hr : ∀ t ⊆ s, PrefixRejects B t N) :
    ∃ m ∈ N, s.sup id < m ∧ ∀ t ⊆ insert m s, PrefixRejects B t N := by
  classical
  let Q (t : Finset ℕ) := {i ∈ N | t.sup id < i ∧ PrefixAccepts B (insert i t) N}
  let Bad := ⋃ t ∈ (↑s.powerset : Set (Finset ℕ)), Q t
  have hBad : Bad.Finite := s.powerset.finite_toSet.biUnion fun t ht =>
    finite_accepting_extensions B N t (hr t (Finset.mem_powerset.mp ht))
  obtain ⟨m, hm, hmlt⟩ := (hN.diff hBad).exists_gt (s.sup id)
  refine ⟨m, hm.1, hmlt, fun t ht => ?_⟩
  by_cases hmt : m ∈ t
  · let t' := t.erase m
    have hts : t' ⊆ s := by
      intro i hi
      have he := Finset.mem_erase.mp hi
      exact (Finset.mem_insert.mp (ht he.2)).resolve_left he.1
    have he : insert m t' = t := Finset.insert_erase hmt
    rcases hd t (fun i hi => (Finset.mem_insert.mp (ht hi)).elim (fun h => h ▸ hm.1) (fun h => hs h)) with ha | hb
    · exfalso
      apply hm.2
      have hle : t'.sup id ≤ s.sup id := Finset.sup_le fun _ hi => Finset.le_sup (hts hi)
      exact Set.mem_iUnion.2 ⟨t', Set.mem_iUnion.2 ⟨Finset.mem_powerset.mpr hts,
        hm.1, hle.trans_lt hmlt, he.symm ▸ ha⟩⟩
    · exact hb
  · exact hr t (fun i hi => (Finset.mem_insert.mp (ht hi)).resolve_left fun h => hmt (h ▸ hi))

private theorem galvin_prefix (B : Set (Finset ℕ)) (M : Set ℕ) (hM : M.Infinite) :
    ∃ N : Set ℕ, N.Infinite ∧ N ⊆ M ∧
      ((∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ N → s ∉ B) ∨
       ∀ A : Set ℕ, A.Infinite → A ⊆ N → ∃ n, natPrefix A n ∈ B) := by
  classical
  obtain ⟨N, hN, hNM, hd⟩ := decisive_prefix_set B M hM
  rcases hd ∅ (by simp) with ha | hr
  · refine ⟨N ∩ Set.Ioi 0, ?_, fun _ hi => hNM hi.1, Or.inr fun A hA hAN => ?_⟩
    · apply Set.infinite_of_forall_exists_gt
      intro n
      obtain ⟨i, hi, hbig⟩ := hN.exists_gt n
      exact ⟨i, ⟨hi, (Nat.zero_le n).trans_lt hbig⟩, hbig⟩
    · obtain ⟨n, hn⟩ := ha A hA (by simpa using hAN)
      exact ⟨n, by simpa using hn⟩
  · let State := {s : Finset ℕ // (↑s : Set ℕ) ⊆ N ∧ ∀ t ⊆ s, PrefixRejects B t N}
    let init : State := ⟨∅, by simp, fun t ht => Finset.subset_empty.mp ht ▸ hr⟩
    let pick (D : State) := (reject_next B N hN hd D.val D.property.1 D.property.2).choose
    have hp (D : State) : pick D ∈ N ∧ D.val.sup id < pick D ∧
        ∀ t ⊆ insert (pick D) D.val, PrefixRejects B t N :=
      (reject_next B N hN hd D.val D.property.1 D.property.2).choose_spec
    let step (D : State) : State := ⟨insert (pick D) D.val,
      fun i hi => (Finset.mem_insert.mp hi).elim (fun h => h ▸ (hp D).1) (fun h => D.property.1 h), (hp D).2.2⟩
    let H : ℕ → State := Nat.rec init (fun _ s => step s)
    let φ (n : ℕ) := pick (H n)
    have hstep (n : ℕ) : (H (n + 1)).val = insert (φ n) (H n).val := rfl
    have hm (n : ℕ) : φ n ∈ (H (n + 1)).val := by rw [hstep]; exact Finset.mem_insert_self _ _
    have hmono : Monotone (fun n => (H n).val) := monotone_nat_of_le_succ fun n => by
      rw [hstep]
      exact Finset.subset_insert _ _
    have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n =>
      (Finset.le_sup (f := id) (hm n)).trans_lt (hp (H (n + 1))).2.1
    refine ⟨Set.range φ, Set.infinite_range_of_injective hφ.injective, ?_, Or.inl fun s hs hB => ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact hNM (hp (H i)).1
    · obtain ⟨n, hn⟩ : ∃ n, s ⊆ (H n).val := by
        clear hB
        induction s using Finset.induction_on with
        | empty => exact ⟨0, Finset.empty_subset _⟩
        | insert a s _ ih =>
          obtain ⟨m, hm'⟩ := ih (fun _ hi => hs (Finset.mem_insert_of_mem hi))
          obtain ⟨j, rfl⟩ := hs (Finset.mem_insert_self a s)
          refine ⟨max m (j + 1), fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact hmono (le_max_right _ _) (hm j)
          · exact hmono (le_max_left _ _) (hm' hi)
      apply (H n).property.2 s hn N hN Set.Subset.rfl
      intro A hA hAN
      refine ⟨s.sup id + 1, ?_⟩
      have he : natPrefix ((↑s : Set ℕ) ∪ A) (s.sup id + 1) = s := by
        ext i
        rw [mem_natPrefix]
        constructor
        · rintro ⟨hi, hs' | ha'⟩
          · exact hs'
          · have := (hAN ha').2
            change s.sup id < i at this
            omega
        · intro hi
          exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hi), Or.inl hi⟩
      rwa [he]

private def Alternating {K : Type*} (f : ℕ → K → ℝ) (a b : ℝ) (s : Finset ℕ) (t : K) : Prop :=
  ∀ i ∈ s, (Even (s.filter (· < i)).card → f i t ≤ a) ∧
    (Odd (s.filter (· < i)).card → b ≤ f i t)

private theorem cardinal_before_map (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : Finset ℕ) (i : ℕ) :
    (((s.map ⟨φ, hφ.injective⟩).filter (· < φ i)).card) = (s.filter (· < i)).card := by
  have he : (s.map ⟨φ, hφ.injective⟩).filter (· < φ i) =
      (s.filter (· < i)).map ⟨φ, hφ.injective⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h⟩
      exact ⟨x, ⟨hx, hφ.lt_iff_lt.mp h⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hl⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hφ hl⟩
  rw [he, Finset.card_map]

private theorem spaced_sign_pattern (s : Finset ℕ) (A : Set ℕ) :
    ∃ r : Finset ℕ, (∀ j ∈ r, ∃ i ∈ s, j = 2 * i ∨ j = 2 * i + 1) ∧
      ∀ i ∈ s, 2 * i + 1 ∈ r ∧ (Even (r.filter (· < 2 * i + 1)).card ↔ i ∉ A) := by
  classical
  induction s using Finset.induction_on_max with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨r, hr, hs⟩ := ih
    have hlt (j : ℕ) (hj : j ∈ r) : j < 2 * i := by
      obtain ⟨k, hk, hj' | hj'⟩ := hr j hj <;> have := hi k hk <;> omega
    let r' := if (Even r.card ↔ i ∉ A) then r else insert (2 * i) r
    have hnew : 2 * i ∉ r := fun h => (lt_irrefl _ (hlt _ h))
    have hlt' (j : ℕ) (hj : j ∈ r') : j < 2 * i + 1 := by
      dsimp [r'] at hj
      split at hj
      · have := hlt _ hj
        omega
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · omega
        · have := hlt _ hj
          omega
    have hpar : Even r'.card ↔ i ∉ A := by
      dsimp [r']
      split
      · assumption
      · rw [Finset.card_insert_of_notMem hnew]
        rename_i h
        grind [Nat.even_add_one]
    refine ⟨insert (2 * i + 1) r', ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨i, Finset.mem_insert_self _ _, Or.inr rfl⟩
      dsimp [r'] at hj
      have hb : j = 2 * i ∨ j ∈ r := by
        split at hj
        · exact Or.inr hj
        · exact Finset.mem_insert.mp hj
      rcases hb with rfl | hj
      · exact ⟨i, Finset.mem_insert_self _ _, Or.inl rfl⟩
      · obtain ⟨k, hk, he⟩ := hr _ hj
        exact ⟨k, Finset.mem_insert_of_mem hk, he⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · refine ⟨Finset.mem_insert_self _ _, ?_⟩
        have he : ((insert (2 * j + 1) r').filter (· < 2 * j + 1)) = r' := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨h, hk⟩ => h.resolve_left (ne_of_lt hk), fun h => ⟨Or.inr h, hlt' _ h⟩⟩
        rw [he]
        exact hpar
      · have hjlt := hi _ hj
        obtain ⟨hm, hpar'⟩ := hs j hj
        have hin : r ⊆ r' := by
          intro k hk
          dsimp [r']
          split
          · exact hk
          · exact Finset.mem_insert_of_mem hk
        refine ⟨Finset.mem_insert_of_mem (hin hm), ?_⟩
        have he : ((insert (2 * i + 1) r').filter (· < 2 * j + 1)) = r.filter (· < 2 * j + 1) := by
          have h1 : ¬ 2 * i + 1 < 2 * j + 1 := by omega
          have h2 : ¬ 2 * i < 2 * j + 1 := by omega
          rw [Finset.filter_insert, if_neg h1]
          dsimp [r']
          split
          · rfl
          · rw [Finset.filter_insert, if_neg h2]
        rw [he]
        exact hpar'

private theorem threshold_alternative {K : Type*} (f : ℕ → K → ℝ) (M : Set ℕ)
    (hM : M.Infinite) (a b : ℝ) (hab : a < b) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ IndependentAt f φ a b) ∨
      ∃ A : Set ℕ, A.Infinite ∧ A ⊆ M ∧ NoOscillationOn f A a b := by
  classical
  let B : Set (Finset ℕ) := {s | ¬ ∃ t, Alternating f a b s t}
  obtain ⟨N, hN, hNM, h⟩ := galvin_prefix B M hM
  rcases h with hgood | hbad
  · left
    obtain ⟨φ, hφ, hφN⟩ := sparse_picker (fun _ => N) (fun _ => hN)
    refine ⟨fun i => φ (2 * i + 1), hφ.comp (fun i j hij => by omega), ?_⟩
    intro s A
    obtain ⟨r, hr, hp⟩ := spaced_sign_pattern s A
    let q := r.map ⟨φ, hφ.injective⟩
    have hqN : (↑q : Set ℕ) ⊆ N := by
      intro j hj
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
      exact hφN k
    obtain ⟨t, ht⟩ : ∃ t, Alternating f a b q t := by
      by_contra h'
      exact hgood q hqN h'
    refine ⟨t, fun i hi => ?_⟩
    obtain ⟨hm, hpar⟩ := hp i hi
    have htm := ht (φ (2 * i + 1)) (Finset.mem_map.2 ⟨2 * i + 1, hm, rfl⟩)
    change (Even (((r.map ⟨φ, hφ.injective⟩).filter (· < φ (2 * i + 1))).card) → _) ∧
      (Odd (((r.map ⟨φ, hφ.injective⟩).filter (· < φ (2 * i + 1))).card) → _) at htm
    rw [cardinal_before_map φ hφ] at htm
    exact ⟨fun hmem => htm.2 (Nat.not_even_iff_odd.mp fun he => hpar.mp he hmem),
      fun hmem => htm.1 (hpar.mpr hmem)⟩
  · right
    refine ⟨N, hN, hNM, fun t ⟨hlo, hhi⟩ => ?_⟩
    let sets (n : ℕ) := if Even n then {i ∈ N | f i t ≤ a} else {i ∈ N | b ≤ f i t}
    have hs (n : ℕ) : (sets n).Infinite := by
      dsimp [sets]
      split <;> assumption
    obtain ⟨φ, hφ, hφmem⟩ := sparse_picker sets hs
    have hsub : Set.range φ ⊆ N := by
      rintro _ ⟨i, rfl⟩
      have hmem := hφmem i
      dsimp [sets] at hmem
      split at hmem <;> exact hmem.1
    obtain ⟨n, hn⟩ := hbad (Set.range φ) (Set.infinite_range_of_injective hφ.injective) hsub
    apply hn
    refine ⟨t, fun i hi => ?_⟩
    obtain ⟨hin, k, rfl⟩ := mem_natPrefix.mp hi
    have hcard : ((natPrefix (Set.range φ) n).filter (· < φ k)).card = k := by
      have he : (natPrefix (Set.range φ) n).filter (· < φ k) = (Finset.range k).map ⟨φ, hφ.injective⟩ := by
        ext j
        simp only [Finset.mem_filter, mem_natPrefix, Set.mem_range, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨_, i, rfl⟩, hj⟩
          exact ⟨i, hφ.lt_iff_lt.mp hj, rfl⟩
        · rintro ⟨i, hik, rfl⟩
          exact ⟨⟨(hφ hik).trans hin, i, rfl⟩, hφ hik⟩
      rw [he, Finset.card_map, Finset.card_range]
    rw [hcard]
    have hmem := hφmem k
    by_cases hEven : Even k
    · have hl : φ k ∈ N ∧ f (φ k) t ≤ a := by simpa [sets, hEven] using hmem
      exact ⟨fun _ => hl.2, fun hOdd => (Nat.not_even_iff_odd.mpr hOdd hEven).elim⟩
    · have hh : φ k ∈ N ∧ b ≤ f (φ k) t := by simpa [sets, hEven] using hmem
      exact ⟨fun hn => (hEven hn).elim, fun _ => hh.2⟩

private theorem real_function_dichotomy {K : Type*} (f : ℕ → K → ℝ) (hf : ∀ n t, |f n t| ≤ 1) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ t, CauchySeq (fun n => f (φ n) t)) ∨
      ∃ (φ : ℕ → ℕ) (a b : ℝ), StrictMono φ ∧ a < b ∧
        ∀ (s : Finset ℕ) (A : Set ℕ), ∃ t : K,
          ∀ i ∈ s, (i ∈ A → b ≤ f (φ i) t) ∧ (i ∉ A → f (φ i) t ≤ a) := by
  classical
  by_cases h : ∃ (φ : ℕ → ℕ) (a b : ℝ), StrictMono φ ∧ a < b ∧ IndependentAt f φ a b
  · exact Or.inr h
  left
  let lo (n : ℕ) : ℚ := ((Encodable.decode (α := ℚ × ℚ) n).getD (0, 1)).1
  let hi (n : ℕ) : ℚ := ((Encodable.decode (α := ℚ × ℚ) n).getD (0, 1)).2
  have hshrink (n : ℕ) (M : Set ℕ) (hM : M.Infinite) :
      ∃ A : Set ℕ, A.Infinite ∧ A ⊆ M ∧ (lo n < hi n → NoOscillationOn f A (lo n) (hi n)) := by
    by_cases hab : lo n < hi n
    · have hcast : (lo n : ℝ) < (hi n : ℝ) := by exact_mod_cast hab
      rcases threshold_alternative f M hM (lo n) (hi n) hcast with ⟨φ, hφ, h'⟩ | ⟨A, hA, hsub, h'⟩
      · exact (h ⟨φ, lo n, hi n, hφ, hcast, h'⟩).elim
      · exact ⟨A, hA, hsub, fun _ => h'⟩
    · exact ⟨M, hM, Set.Subset.rfl, fun h' => (hab h').elim⟩
  let next (n : ℕ) (M : {s : Set ℕ // s.Infinite}) : {s : Set ℕ // s.Infinite} :=
    ⟨(hshrink n M.val M.property).choose, (hshrink n M.val M.property).choose_spec.1⟩
  let M : ℕ → {s : Set ℕ // s.Infinite} := Nat.rec ⟨Set.univ, Set.infinite_univ⟩ next
  have hnext (n : ℕ) : (M (n + 1)).val ⊆ (M n).val := (hshrink n (M n).val (M n).property).choose_spec.2.1
  have hanti : Antitone (fun n => (M n).val) := antitone_nat_of_succ_le hnext
  obtain ⟨φ, hφ, hφM⟩ := sparse_picker (fun n => (M (n + 1)).val) (fun n => (M (n + 1)).property)
  refine ⟨φ, hφ, fun t => real_cauchy_of_no_rational_oscillation (fun n => f (φ n) t)
    (fun n => hf (φ n) t) ?_⟩
  intro a b hab ⟨hA, hB⟩
  let n := Encodable.encode (a, b)
  have hlo : lo n = a := by simp [lo, n]
  have hhi : hi n = b := by simp [hi, n]
  have hnosc := (hshrink n (M n).val (M n).property).choose_spec.2.2 (by simpa [hlo, hhi] using hab) t
  change ¬ (({i ∈ (M (n + 1)).val | f i t ≤ (lo n : ℝ)} : Set ℕ).Infinite ∧
    ({i ∈ (M (n + 1)).val | (hi n : ℝ) ≤ f i t} : Set ℕ).Infinite) at hnosc
  rw [hlo, hhi] at hnosc
  have hm (i : ℕ) (hi : n ≤ i) : φ i ∈ (M (n + 1)).val := hanti (Nat.succ_le_succ hi) (hφM i)
  apply hnosc
  constructor
  · have h' := hA.diff (Set.finite_Iio n)
    exact (h'.image hφ.injective.injOn).mono (by
      rintro _ ⟨i, ⟨hi, hin⟩, rfl⟩
      exact ⟨hm i (Nat.le_of_not_gt hin), hi⟩)
  · have h' := hB.diff (Set.finite_Iio n)
    exact (h'.image hφ.injective.injOn).mono (by
      rintro _ ⟨i, ⟨hi, hin⟩, rfl⟩
      exact ⟨hm i (Nat.le_of_not_gt hin), hi⟩)

private theorem rosenthal_weakCauchy (E : BanachSpace) (hE : IsRosenthal E)
    (x : ℕ → E) (hx : ∀ n, ‖x n‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ f : StrongDual ℝ E, CauchySeq (fun n => f (x (φ n))) := by
  classical
  let f (n : ℕ) (t : UnitDual E) := t.val (x n)
  have hbound (n : ℕ) (t : UnitDual E) : |f n t| ≤ 1 := by
    have h := t.val.le_opNorm (x n)
    have hp : ‖t.val‖ * ‖x n‖ ≤ 1 := by
      simpa using mul_le_mul t.property (hx n) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    exact (Real.norm_eq_abs _ ▸ h).trans hp
  rcases real_function_dichotomy f hbound with ⟨φ, hφ, h⟩ | ⟨φ, a, b, hφ, hab, h⟩
  · refine ⟨φ, hφ, fun g => ?_⟩
    by_cases hg : g = 0
    · subst g
      simpa using (cauchySeq_const (0 : ℝ) : CauchySeq (fun _ : ℕ => (0 : ℝ)))
    have hgn := norm_pos_iff.mpr hg
    let g' : UnitDual E := ⟨‖g‖⁻¹ • g, by rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hgn.le), inv_mul_cancel₀ hgn.ne']⟩
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (h g')
    have he (n : ℕ) : g (x (φ n)) = ‖g‖ * f (φ n) g' := by
      simp [f, g', smul_eq_mul, ← mul_assoc, hgn.ne']
    rw [funext he]
    exact (tendsto_const_nhds.mul hl).cauchySeq
  · exfalso
    apply hE
    refine ⟨x ∘ φ, (b - a) / 2, 1, by linarith, zero_lt_one, ?_⟩
    intro s w
    let A : Set ℕ := {i | 0 ≤ w i}
    obtain ⟨p, hp⟩ := h s A
    obtain ⟨q, hq⟩ := h s Aᶜ
    let v := ∑ i ∈ s, w i • x (φ i)
    have hterm (i : ℕ) (hi : i ∈ s) :
        (b - a) * |w i| ≤ w i * (p.val (x (φ i)) - q.val (x (φ i))) := by
      by_cases hw : 0 ≤ w i
      · have hpb : b ≤ p.val (x (φ i)) := (hp i hi).1 hw
        have hqa : q.val (x (φ i)) ≤ a := (hq i hi).2 (by simpa [A] using hw)
        rw [abs_of_nonneg hw, mul_comm (b - a)]
        exact mul_le_mul_of_nonneg_left (by linarith) hw
      · have hpa : p.val (x (φ i)) ≤ a := (hp i hi).2 hw
        have hqb : b ≤ q.val (x (φ i)) := (hq i hi).1 hw
        rw [abs_of_neg (lt_of_not_ge hw), mul_comm (b - a), neg_mul, ← mul_neg]
        exact mul_le_mul_of_nonpos_left (by linarith) (le_of_lt (lt_of_not_ge hw))
    have hsum : (b - a) * (∑ i ∈ s, |w i|) ≤ p.val v - q.val v := by
      rw [Finset.mul_sum]
      have hh := Finset.sum_le_sum (s := s) hterm
      simpa [v, map_sum, map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib] using hh
    have hpv : p.val v ≤ ‖v‖ :=
      (le_abs_self _).trans ((show |p.val v| ≤ ‖p.val‖ * ‖v‖ by simpa only [Real.norm_eq_abs] using p.val.le_opNorm v).trans
        (by simpa using mul_le_mul_of_nonneg_right p.property (norm_nonneg v)))
    have hqv : -‖v‖ ≤ q.val v := by
      have h := (show |q.val v| ≤ ‖q.val‖ * ‖v‖ by simpa only [Real.norm_eq_abs] using q.val.le_opNorm v).trans
        (by simpa using mul_le_mul_of_nonneg_right q.property (norm_nonneg v))
      exact (abs_le.mp h).1
    constructor
    · change (b - a) / 2 * (∑ i ∈ s, |w i|) ≤ ‖v‖
      linarith
    · rw [one_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs]
        simpa using mul_le_mul_of_nonneg_left (hx (φ i)) (abs_nonneg (w i)))

private def testerSign (b : Bool) : ℝ := if b then 1 else -1

private theorem norm_testerSign (b : Bool) : ‖testerSign b‖ = 1 := by
  cases b <;> simp [testerSign]

private noncomputable def signedTestFunction {K : Type*} [TopologicalSpace K] (f : C(K, ℝ)) :
    C(K × Bool, ℝ) :=
  ⟨fun z => testerSign z.2 * f z.1,
    ((continuous_of_discreteTopology : Continuous testerSign).comp continuous_snd).mul
      (f.continuous.comp continuous_fst)⟩

private noncomputable def signedTestEval {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] : C(K, ℝ) →ₗ[ℝ] C(ProbabilityMeasure (K × Bool), ℝ) where
  toFun f := ⟨fun μ => ∫ z, signedTestFunction f z ∂(μ : Measure (K × Bool)),
    ProbabilityMeasure.continuous_integral_continuousMap (signedTestFunction f)⟩
  map_add' f g := by
    ext μ
    change (∫ z, signedTestFunction (f + g) z ∂(μ : Measure (K × Bool))) = _
    have hf : Integrable (signedTestFunction f) (μ : Measure (K × Bool)) :=
      (signedTestFunction f).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hg : Integrable (signedTestFunction g) (μ : Measure (K × Bool)) :=
      (signedTestFunction g).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    rw [show (fun z => signedTestFunction (f + g) z) =
      (fun z => signedTestFunction f z + signedTestFunction g z) from funext fun z => by
        simp [signedTestFunction, mul_add], integral_add hf hg]
    rfl
  map_smul' c f := by
    ext μ
    change (∫ z, signedTestFunction (c • f) z ∂(μ : Measure (K × Bool))) = _
    rw [show (fun z => signedTestFunction (c • f) z) =
      (fun z => c * signedTestFunction f z) from funext fun z => by
        simp [signedTestFunction, smul_eq_mul, mul_left_comm], integral_const_mul]
    rfl

private theorem signedTestEval_le {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (f : C(K, ℝ)) (μ : ProbabilityMeasure (K × Bool)) :
    ‖signedTestEval f μ‖ ≤ ‖f‖ := by
  change ‖∫ z, signedTestFunction f z ∂(μ : Measure (K × Bool))‖ ≤ ‖f‖
  apply (norm_integral_le_of_norm_le_const (C := ‖f‖) ?_).trans
  · simp
  · exact ae_of_all _ fun z => by
      change ‖testerSign z.2 * f z.1‖ ≤ ‖f‖
      simpa only [norm_mul, norm_testerSign, one_mul] using f.norm_coe_le_norm z.1

private theorem signedTestEval_pointwise_cauchy {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (f : ℕ → C(K, ℝ))
    (hf : ∀ n, ‖f n‖ ≤ 1) (hpt : ∀ k, CauchySeq (fun n => f n k))
    (μ : ProbabilityMeasure (K × Bool)) : CauchySeq (fun n => signedTestEval (f n) μ) := by
  have h (k : K) := cauchySeq_tendsto_of_complete (hpt k)
  choose g hg using h
  apply Filter.Tendsto.cauchySeq (x := ∫ z, testerSign z.2 * g z.1 ∂(μ : Measure (K × Bool)))
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    exact (signedTestFunction (f n)).continuous.measurable.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ fun z => by
      change ‖testerSign z.2 * f n z.1‖ ≤ 1
      rw [norm_mul, norm_testerSign, one_mul]
      exact ((f n).norm_coe_le_norm z.1).trans (hf n)
  · exact ae_of_all _ fun z => tendsto_const_nhds.mul (hg z.1)

private theorem continuousMap_L1_norm {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] (f : C(K, ℝ)) :
    ‖ContinuousMap.toLp 1 μ ℝ f‖ = ∫ x, ‖f x‖ ∂μ := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (μ := μ) (𝕜 := ℝ) f] with x hx
  rw [hx]

private theorem L1_cauchy_of_pointwise_cauchy {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (f : ℕ → C(K, ℝ)) (hf : ∀ n, ‖f n‖ ≤ 1) (hpt : ∀ k, CauchySeq (fun n => f n k)) :
    CauchySeq (fun n => ContinuousMap.toLp 1 μ ℝ (f n)) := by
  let h (p : ℕ × ℕ) (x : K) := ‖f p.1 x - f p.2 x‖
  have hdom : ∀ p, ∀ x, h p x ≤ 2 := fun p x =>
    (norm_sub_le _ _).trans (by linarith [((f p.1).norm_coe_le_norm x).trans (hf p.1),
      ((f p.2).norm_coe_le_norm x).trans (hf p.2)])
  have hlim (x : K) : Tendsto (fun p : ℕ × ℕ => h p x) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hpt x) δ hδ
    have he : ∀ᶠ p : ℕ × ℕ in atTop, (N, N) ≤ p := eventually_ge_atTop _
    filter_upwards [he] with p hp
    simpa [h, dist_eq_norm, Real.norm_of_nonneg (norm_nonneg _)] using hN p.1 hp.1 p.2 hp.2
  have hlimInt : Tendsto (fun p => ∫ x, h p x ∂μ) atTop (𝓝 0) := by
    have hb (p : ℕ × ℕ) : Continuous (h p) := ((f p.1).continuous.sub (f p.2).continuous).norm
    simpa using tendsto_integral_filter_of_dominated_convergence (fun _ : K => (2 : ℝ))
      (Eventually.of_forall fun p => (hb p).measurable.aestronglyMeasurable)
      (Eventually.of_forall fun p => ae_of_all _ fun x => by simpa [h, norm_norm] using hdom p x)
      (integrable_const _) (ae_of_all _ hlim)
  apply Metric.cauchySeq_iff.2
  intro δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlimInt.eventually (gt_mem_nhds hδ))
  refine ⟨max N.1 N.2, ?_⟩
  intro m hm n hn
  have hp : N ≤ (m, n) := ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hn⟩
  rw [dist_eq_norm, ← map_sub, continuousMap_L1_norm]
  exact hN (m, n) hp

private theorem totallyBounded_of_cauchy_subsequences {X : Type*} [MetricSpace X] [CompleteSpace X]
    (S : Set X) (hS : ∀ x : ℕ → X, (∀ i, x i ∈ S) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun i => x (φ i))) : TotallyBounded S := by
  apply (show IsSeqCompact (closure S) from ?_).totallyBounded.subset subset_closure
  intro x hx
  have ha (i : ℕ) : ∃ y ∈ S, dist (x i) y < 1 / ((i : ℝ) + 1) :=
    Metric.mem_closure_iff.1 (hx i) _ (by positivity)
  choose y hy hdist using ha
  obtain ⟨φ, hφ, hφy⟩ := hS y hy
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hφy
  refine ⟨z, mem_closure_of_tendsto hz (Eventually.of_forall fun i => hy (φ i)), φ, hφ, ?_⟩
  have hbound : Tendsto (fun i : ℕ => 1 / ((φ i : ℝ) + 1)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have he : Tendsto (fun i => dist (x (φ i)) (y (φ i))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun i => (hdist (φ i)).le) hbound
  exact hz.congr_dist (show Tendsto (fun i => dist (y (φ i)) (x (φ i))) atTop (𝓝 0) by
    convert he using 1
    exact funext fun i => dist_comm _ _)

private noncomputable def finiteLaw {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (z : ι → X) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : ProbabilityMeasure X :=
  ⟨Measure.sum (fun i => ENNReal.ofReal (w i) • Measure.dirac (z i)),
    HasSum.isProbabilityMeasure_sum_dirac hw (by simpa only [hs] using hasSum_fintype w)⟩

private theorem integral_finiteLaw {X ι : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype ι] (z : ι → X) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (f : X → ℝ) : ∫ x, f x ∂(finiteLaw z w hw hs : Measure X) = ∑ i, w i * f (z i) := by
  change ∫ x, f x ∂Measure.sum (fun i => ENNReal.ofReal (w i) • Measure.dirac (z i)) = _
  rw [integral_sum_dirac (fun i => ENNReal.ofReal_ne_top)]
  simp [tsum_fintype, ENNReal.toReal_ofReal, hw, smul_eq_mul]

private theorem continuousLinearMap_pi_sum {k : ℕ} (l : (Fin k → ℝ) →L[ℝ] ℝ) (v : Fin k → ℝ) :
    l v = ∑ i, l (Pi.single i 1) * v i := by
  have he : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  conv_lhs => rw [he, map_sum]
  simp [mul_comm]

private theorem exists_finite_sign_tester {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] [Nonempty K]
    (u : ℕ → C(K, ℝ)) {c : ℝ} (hc : 0 < c)
    (hu : ∀ (s : Finset ℕ) (a : ℕ → ℝ), c * (∑ i ∈ s, |a i|) ≤ ‖∑ i ∈ s, a i • u i‖)
    (k : ℕ) (σ : Fin k → Bool) :
    ∃ μ : ProbabilityMeasure (K × Bool), ∀ i : Fin k, signedTestEval (u i) μ = c * testerSign (σ i) := by
  let V (z : K × Bool) (i : Fin k) := signedTestFunction (u i) z
  let b (i : Fin k) := c * testerSign (σ i)
  let C := closure (convexHull ℝ (Set.range V))
  have hb : b ∈ C := by
    by_contra h
    obtain ⟨l, t, hC, ht⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (Set.range V)).closure isClosed_closure h
    let a (i : Fin k) := l (Pi.single i 1)
    let a' (i : ℕ) : ℝ := if hi : i < k then a ⟨i, hi⟩ else 0
    let g : C(K, ℝ) := ∑ i : Fin k, a i • u i
    have hlower : c * (∑ i : Fin k, |a i|) ≤ ‖g‖ := by
      have hh := hu (Finset.range k) a'
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hh
      simpa [a', g] using hh
    have he (z : K × Bool) : l (V z) = testerSign z.2 * g z.1 := by
      rw [continuousLinearMap_pi_sum]
      simp [V, a, g, signedTestFunction, Finset.sum_apply, Finset.mul_sum, mul_left_comm, smul_eq_mul]
    have hgt (x : K) : ‖g x‖ ≤ t := by
      have hp := hC (V (x, true)) (subset_closure (subset_convexHull ℝ _ (Set.mem_range_self _)))
      have hn := hC (V (x, false)) (subset_closure (subset_convexHull ℝ _ (Set.mem_range_self _)))
      rw [he] at hp hn
      simp [testerSign] at hp hn
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have ht0 : 0 ≤ t := (norm_nonneg _).trans (hgt (Classical.choice ‹Nonempty K›))
    have hg := (g.norm_le ht0).2 hgt
    have hLb : l b ≤ c * ∑ i, |a i| := by
      rw [continuousLinearMap_pi_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      change a i * (c * testerSign (σ i)) ≤ c * |a i|
      have hsign : |testerSign (σ i)| = 1 := norm_testerSign (σ i)
      calc
        _ ≤ |a i * (c * testerSign (σ i))| := le_abs_self _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_pos hc, hsign, mul_one, mul_comm]
    linarith
  let I (μ : ProbabilityMeasure (K × Bool)) (i : Fin k) := signedTestEval (u i) μ
  have hI : Continuous I := continuous_pi fun i => (signedTestEval (u i)).continuous
  have hr : IsClosed (Set.range I) := (isCompact_range hI).isClosed
  have hsubset : convexHull ℝ (Set.range V) ⊆ Set.range I := by
    intro x hx
    obtain ⟨ι, hι, w, v, hw, hs, hv, he⟩ := mem_convexHull_iff_exists_fintype.mp hx
    choose z hz using hv
    refine ⟨finiteLaw z w hw hs, ?_⟩
    ext i
    change (∫ t, signedTestFunction (u i) t ∂(finiteLaw z w hw hs : Measure (K × Bool))) = x i
    rw [integral_finiteLaw, ← he]
    simp [← hz, V, Finset.sum_apply, smul_eq_mul]
  obtain ⟨μ, hμ⟩ := closure_minimal hsubset hr hb
  exact ⟨μ, fun i => congrFun hμ i⟩

private def flipSign {k : ℕ} (i : Fin k) (σ : Fin k → Bool) : Fin k → Bool :=
  fun j => if j = i then !σ j else σ j

private theorem flipSign_involutive {k : ℕ} (i : Fin k) : Function.Involutive (flipSign i) := by
  intro σ
  funext j
  by_cases hj : j = i <;> simp [flipSign, hj]

private theorem signAverage {k : ℕ} (i j : Fin k) (hij : i ≠ j) {c : ℝ} (hc : 0 < c) :
    (∑ σ : Fin k → Bool, ‖c * testerSign (σ i) - c * testerSign (σ j)‖) =
      (Fintype.card (Fin k → Bool) : ℝ) * c := by
  let d (σ : Fin k → Bool) := ‖c * testerSign (σ i) - c * testerSign (σ j)‖
  have hpair (σ : Fin k → Bool) : d σ + d (flipSign i σ) = 2 * c := by
    have hj : j ≠ i := hij.symm
    cases hi : σ i <;> cases ht : σ j <;>
      simp [d, flipSign, hj, hi, ht, testerSign, Real.norm_eq_abs] <;>
      first | rw [abs_of_nonneg (by linarith)]; linarith | rw [abs_of_nonpos (by linarith)]; linarith
  let e : (Fin k → Bool) ≃ (Fin k → Bool) :=
    ⟨flipSign i, flipSign i, flipSign_involutive i, flipSign_involutive i⟩
  have hsum : (∑ σ, d (flipSign i σ)) = ∑ σ, d σ := e.sum_comp d
  have h := congrArg (fun f : (Fin k → Bool) → ℝ => ∑ σ, f σ) (funext hpair)
  simp only [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  change (∑ σ, d σ) = _
  linarith

private theorem exists_separating_test_law {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [MetrizableSpace K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace (ProbabilityMeasure (K × Bool))] [BorelSpace (ProbabilityMeasure (K × Bool))]
    (u : ℕ → C(K, ℝ)) (hu : HasEll1Lower (fun z => ‖z‖) u) :
    ∃ (ν : ProbabilityMeasure (ProbabilityMeasure (K × Bool))) (δ : ℝ), 0 < δ ∧
      ∀ i j : ℕ, i ≠ j → δ ≤ ∫ μ, ‖signedTestEval (u i - u j) μ‖ ∂
        (ν : Measure (ProbabilityMeasure (K × Bool))) := by
  obtain ⟨c, hc, hlower⟩ := hu
  haveI : Nonempty K := by
    by_contra! h
    let hEmpty : IsEmpty K := h
    have hz : u 0 = 0 := by ext x; exact isEmptyElim x
    have hh := hlower {0} (fun _ => 1)
    simp [hz] at hh
    linarith
  let P := ProbabilityMeasure (K × Bool)
  let A (i j : ℕ) : C(P, ℝ) := ⟨fun μ => ‖signedTestEval (u i - u j) μ‖,
    (signedTestEval (u i - u j)).continuous.norm⟩
  let B (p : ℕ × ℕ) : Set (ProbabilityMeasure P) :=
    {ν | p.1 ≠ p.2 → c ≤ ∫ μ, A p.1 p.2 μ ∂(ν : Measure P)}
  have hclosed (p : ℕ × ℕ) : IsClosed (B p) := by
    by_cases h : p.1 = p.2
    · simp [B, h]
    · simpa [B, h] using isClosed_le continuous_const
        (ProbabilityMeasure.continuous_integral_continuousMap (A p.1 p.2))
  have hfinite (s : Finset (ℕ × ℕ)) : (⋂ p ∈ s, B p).Nonempty := by
    classical
    let k := s.sup (fun p => max p.1 p.2) + 1
    have h (σ : Fin k → Bool) := exists_finite_sign_tester u hc hlower k σ
    choose q hq using h
    let d : ℝ := (Fintype.card (Fin k → Bool) : ℝ)
    have hd : 0 < d := by
      change 0 < (Fintype.card (Fin k → Bool) : ℝ)
      exact_mod_cast Fintype.card_pos
    let ν : ProbabilityMeasure P := finiteLaw q (fun _ => d⁻¹) (fun _ => inv_nonneg.mpr hd.le) (by
      simp [d, hd.ne'])
    refine ⟨ν, Set.mem_iInter.2 fun p => Set.mem_iInter.2 fun hp => ?_⟩
    intro hne
    have hp' : max p.1 p.2 < k := Nat.lt_succ_of_le (Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hp)
    let i : Fin k := ⟨p.1, (le_max_left _ _).trans_lt hp'⟩
    let j : Fin k := ⟨p.2, (le_max_right _ _).trans_lt hp'⟩
    have hij : i ≠ j := fun h => hne (congrArg Fin.val h)
    rw [integral_finiteLaw]
    have hA (σ : Fin k → Bool) : A i j (q σ) = ‖c * testerSign (σ i) - c * testerSign (σ j)‖ := by
      change ‖signedTestEval (u i - u j) (q σ)‖ = _
      rw [map_sub]
      change ‖signedTestEval (u i) (q σ) - signedTestEval (u j) (q σ)‖ = _
      rw [hq, hq]
    change c ≤ ∑ σ : Fin k → Bool, d⁻¹ * A i j (q σ)
    simp only [hA, ← Finset.mul_sum, signAverage i j hij hc]
    change c ≤ d⁻¹ * (d * c)
    rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
  obtain ⟨ν, hν⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  exact ⟨ν, c, hc, fun i j hij => Set.mem_iInter.1 hν (i, j) hij⟩

private theorem noEll1_convexHull_of_pointwise_precompact
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [MetrizableSpace K]
    (S : Set C(K, ℝ))
    (hS : ∀ z ∈ S, ‖z‖ ≤ 1)
    (hseq : ∀ x : ℕ → C(K, ℝ), (∀ n, x n ∈ S) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ t : K, CauchySeq (fun n => x (φ n) t))
    (u : ℕ → C(K, ℝ)) (hu : ∀ n, u n ∈ convexHull ℝ S) :
    ¬ HasEll1Lower (fun z => ‖z‖) u := by
  intro h
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  letI : MeasurableSpace (ProbabilityMeasure (K × Bool)) := borel _
  letI : BorelSpace (ProbabilityMeasure (K × Bool)) := ⟨rfl⟩
  obtain ⟨ν, δ, hδ, hsep⟩ := exists_separating_test_law u h
  let μ : Measure (ProbabilityMeasure (K × Bool)) := ν
  let hμ : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (ν : Measure (ProbabilityMeasure (K × Bool))))
  let L : C(K, ℝ) →ₗ[ℝ] Lp ℝ 1 μ :=
    (ContinuousMap.toLp 1 μ ℝ).toLinearMap.comp signedTestEval
  have hLt : TotallyBounded (L '' S) := by
    apply totallyBounded_of_cauchy_subsequences
    intro y hy
    choose z hz hLz using hy
    obtain ⟨φ, hφ, hpt⟩ := hseq z hz
    refine ⟨φ, hφ, ?_⟩
    simp only [← hLz]
    exact L1_cauchy_of_pointwise_cauchy μ (fun i => signedTestEval (z (φ i)))
      (fun i => (ContinuousMap.norm_le _ zero_le_one).mpr fun t =>
        (signedTestEval_le _ t).trans (hS _ (hz (φ i))))
      (signedTestEval_pointwise_cauchy (fun i => z (φ i)) (fun i => hS _ (hz (φ i))) hpt)
  have hb : TotallyBounded (L '' convexHull ℝ S) := by
    rw [L.image_convexHull]
    exact hLt.convexHull
  have hu' (i : ℕ) : L (u i) ∈ closure (L '' convexHull ℝ S) := subset_closure ⟨u i, hu i, rfl⟩
  have hcompact := (totallyBounded_closure.mpr hb).isCompact_of_isClosed isClosed_closure
  obtain ⟨_, _, φ, hφ, hlim⟩ := hcompact.isSeqCompact hu'
  have hdist (i j : ℕ) (hij : i ≠ j) : δ ≤ dist (L (u i)) (L (u j)) := by
    rw [dist_eq_norm, ← map_sub]
    change δ ≤ ‖ContinuousMap.toLp 1 μ ℝ (signedTestEval (u i - u j))‖
    rw [continuousMap_L1_norm]
    exact hsep i j hij
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq δ hδ
  exact (not_lt_of_ge (hdist _ _ (hφ.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N)))))
    (hN N le_rfl (N + 1) (Nat.le_succ _))

private theorem unit_simple_norm_le (E F : BanachSpace)
    (z : C(weakUnitBall E × weakUnitBall F, ℝ)) (hz : z ∈ unitSimpleFunctions E F) : ‖z‖ ≤ 1 := by
  obtain ⟨x, y, hx, hy, rfl⟩ := hz
  rw [norm_tensorEvaluation]
  calc
    _ ≤ projectiveValue E F (x ⊗ₜ[ℝ] y) := injective_le_projective E F _
    _ ≤ ‖x‖ * ‖y‖ := projectiveValue_tmul_le E F x y
    _ ≤ 1 := by simpa using mul_le_mul hx hy (norm_nonneg y) (by norm_num : (0 : ℝ) ≤ 1)

private theorem unit_simple_pointwise_precompact (E F : BanachSpace)
    (hE : IsRosenthal E) (hF : IsRosenthal F)
    (z : ℕ → C(weakUnitBall E × weakUnitBall F, ℝ)) (hz : ∀ n, z n ∈ unitSimpleFunctions E F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ t, CauchySeq (fun n => z (φ n) t) := by
  choose x y hx hy he using hz
  obtain ⟨φ, hφ, hE'⟩ := rosenthal_weakCauchy E hE x hx
  obtain ⟨ψ, hψ, hF'⟩ := rosenthal_weakCauchy F hF (fun n => y (φ n)) (fun n => hy (φ n))
  refine ⟨φ ∘ ψ, hφ.comp hψ, fun t => ?_⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hE' (WeakDual.toStrongDual t.1.val))
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (hF' (WeakDual.toStrongDual t.2.val))
  have h1 := ha.comp hψ.tendsto_atTop
  have he' (n : ℕ) : z ((φ ∘ ψ) n) t = ((WeakDual.toStrongDual t.1.val) (x (φ (ψ n)))) *
      ((WeakDual.toStrongDual t.2.val) (y (φ (ψ n)))) := by
    rw [← he ((φ ∘ ψ) n), tensorEvaluation_apply, dualPair_tmul]
    rfl
  rw [funext he']
  exact (h1.mul hb).cauchySeq

private theorem endpoint_tensor_norms :
    ∃ ε π : TensorNorm, (∀ E F, asSeminorm ε E F ≤ asSeminorm π E F) ∧
      ∀ E F : BanachSpace, SeparableSpace E → SeparableSpace F →
        IsRosenthal E → IsRosenthal F → ∀ (u : ℕ → E ⊗[ℝ] F) (C : ℝ),
        (∀ i, π.norm E F (u i) ≤ C) → ¬ HasEll1Lower (ε.norm E F) u := by
  refine ⟨injectiveTensorNorm, projectiveTensorNorm, injective_le_projective, ?_⟩
  intro E F hEsep hFsep hE hF u C hu hlower
  let hEmet : MetrizableSpace (weakUnitBall E) := WeakDual.metrizable_of_isCompact ℝ E
    (weakUnitBall E) (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1)
  let hFmet : MetrizableSpace (weakUnitBall F) := WeakDual.metrizable_of_isCompact ℝ F
    (weakUnitBall F) (WeakDual.isCompact_closedBall (0 : StrongDual ℝ F) 1)
  have hC : 0 ≤ C := (projectiveValue_nonneg E F (u 0)).trans (hu 0)
  have hB : 0 < C + 1 := by linarith
  let v (n : ℕ) := (C + 1)⁻¹ • tensorEvaluation E F (u n)
  have hv (n : ℕ) : v n ∈ convexHull ℝ (unitSimpleFunctions E F) :=
    projectiveValue_mem_convexHull E F (u n) (C + 1) hB ((hu n).trans_lt (by linarith))
  apply noEll1_convexHull_of_pointwise_precompact (unitSimpleFunctions E F)
    (unit_simple_norm_le E F) (unit_simple_pointwise_precompact E F hE hF) v hv
  obtain ⟨d, hd, hlower⟩ := hlower
  refine ⟨(C + 1)⁻¹ * d, mul_pos (inv_pos.mpr hB) hd, fun s a => ?_⟩
  have he : (∑ i ∈ s, a i • v i) = (C + 1)⁻¹ • tensorEvaluation E F (∑ i ∈ s, a i • u i) := by
    simp only [v, smul_comm (a _), Finset.smul_sum, map_sum, map_smul]
  change _ ≤ ‖∑ i ∈ s, a i • v i‖
  rw [he, norm_smul, norm_inv, Real.norm_of_nonneg hB.le, norm_tensorEvaluation, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hlower s a) (inv_nonneg.mpr hB.le)

private theorem interpolation_preserves_rosenthal (ε π : TensorNorm) (E F : BanachSpace)
    (hpre : ∀ (u : ℕ → E ⊗[ℝ] F) (C : ℝ),
      (∀ i, π.norm E F (u i) ≤ C) → ¬ HasEll1Lower (ε.norm E F) u) :
    ¬ ContainsEll1 (mixed ε π E F) := by
  rintro ⟨u, c, C, hc, hC, hu⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((C + 1) / c)
  obtain ⟨s, a, ha, hs⟩ := bounded_combinations ε π E F hpre u hC.le (fun s a => (hu s a).2) N
  have hupper : mixed ε π E F (∑ i ∈ s, a i • u i) ≤ C + 1 := by
    rw [mixed, Seminorm.iSup_apply (slices_bounded ε π E F)]
    exact ciSup_le fun n => (hs n).trans (by
      have : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
      linarith)
  have hlower := (hu s a).1
  rw [ha] at hlower
  have hlt := (div_lt_iff₀ hc).mp hN
  linarith

private theorem separable_tensor_norm_preserving_rosenthal :
    ∃ α : TensorNorm, ∀ E F : BanachSpace,
      SeparableSpace E → SeparableSpace F → IsRosenthal E → IsRosenthal F →
      ¬ (FiniteDimensional ℝ E ∧ FiniteDimensional ℝ F) → ¬ ContainsEll1 (α.norm E F) := by
  obtain ⟨ε, π, hle, hpre⟩ := endpoint_tensor_norms
  refine ⟨interpolatedTensorNorm ε π hle, ?_⟩
  intro E F hEsep hFsep hE hF _
  exact interpolation_preserves_rosenthal ε π E F (hpre E F hEsep hFsep hE hF)

theorem OMA.solution : type_of% @OMA.S_mo_162460.main := by
  obtain ⟨α, hα⟩ := separable_tensor_norm_preserving_rosenthal
  refine ⟨α, ?_⟩
  intro E F hE hF h
  obtain ⟨E', F', hEsep, hFsep, hE', hF', h'⟩ := separable_counterexample α E F hE hF h
  by_cases hfin : FiniteDimensional ℝ E' ∧ FiniteDimensional ℝ F'
  · letI := hfin.1
    letI := hfin.2
    exact noEll1_of_finiteDimensional ((α.norm_eq_zero E' F' 0).2 rfl) h'
  · exact hα E' F' hEsep hFsep hE' hF' hfin h'
