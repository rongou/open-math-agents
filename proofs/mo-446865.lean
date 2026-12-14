import OMAStatements.S_mo_446865
import Mathlib

-- Problem: mo-446865
-- Upstream: https://mathoverflow.net/questions/446865
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Set Filter Topology Function
open scoped symmDiff


namespace OMA.Aux_mo_446865

private theorem eq_of_dense {X : Type*} [TopologicalSpace X] {D : Set X}
    (hD : Dense D) {f g : C(X, ℂ)} (h : Set.EqOn f g D) : f = g := by
  apply ContinuousMap.ext
  intro x
  exact closure_minimal h (isClosed_eq f.continuous g.continuous) (hD x)

private theorem indicator_eq_of_notMem_symmDiff {X : Type*} {U K : Set X} {x : X}
    (h : x ∉ U ∆ K) :
    K.indicator (fun _ => (1 : ℂ)) x = U.indicator (fun _ => (1 : ℂ)) x := by
  by_cases hu : x ∈ U <;> by_cases hk : x ∈ K <;>
    simp_all [Set.mem_symmDiff, Set.indicator_of_mem, Set.indicator_of_notMem]

private theorem projection_sum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ℕ → H →L[ℂ] H)
    (hstar : ∀ i, star (P i) = P i) (hsq : ∀ i, P i * P i = P i)
    (horth : ∀ i j, i ≠ j → P i * P j = 0) :
    ∃ Q : H →L[ℂ] H, ∀ v, HasSum (fun i => P i v) (Q v) := by
  classical
  have bound (s : Finset ℕ) (v : H) : ‖∑ i ∈ s, P i v‖ ≤ ‖v‖ := by
    let B : H →L[ℂ] H := ∑ i ∈ s, P i
    have hBstar : star B = B := by simp [B, star_sum, hstar]
    have hBsq : B * B = B := by
      simp only [B, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum, Finset.sum_eq_single i, hsq]
      · intro j _ hj
        exact horth i j (Ne.symm hj)
      · exact fun h => (h hi).elim
    have hnorm : ‖B‖ * ‖B‖ = ‖B‖ := by
      rw [← CStarRing.norm_star_mul_self, hBstar, hBsq]
    have hle : ‖B‖ ≤ 1 := by nlinarith [norm_nonneg B]
    have hv := B.le_opNorm v
    rw [show B v = ∑ i ∈ s, P i v by simp [B]] at hv
    exact hv.trans (by simpa using mul_le_mul_of_nonneg_right hle (norm_nonneg v))
  let R (i : ℕ) := (P i).toLinearMap.range
  let V (i : ℕ) := (R i).subtypeₗᵢ
  have hV : OrthogonalFamily ℂ (fun i => R i) V := by
    intro i j hij u w
    obtain ⟨a, ha⟩ := u.property
    obtain ⟨b, hb⟩ := w.property
    change P i a = (u : H) at ha
    change P j b = (w : H) at hb
    change inner ℂ (u : H) (w : H) = 0
    rw [← ha, ← hb, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hstar,
      ← mul_apply_eq_comp, horth j i hij.symm]
    simp
  have hs (v : H) : Summable (fun i => P i v) := by
    let w (i : ℕ) : R i := ⟨P i v, ⟨v, rfl⟩⟩
    change Summable (fun i => V i (w i))
    apply (hV.summable_iff_norm_sq_summable w).2
    refine summable_of_sum_le (c := ‖v‖ ^ 2) (fun i => sq_nonneg _) fun s => ?_
    rw [← hV.norm_sum w s]
    exact pow_le_pow_left₀ (norm_nonneg _) (bound s v) _
  let L : H →ₗ[ℂ] H :=
    { toFun := fun v => ∑' i, P i v
      map_add' := fun v w => by
        simp only [map_add]
        exact (hs v).tsum_add (hs w)
      map_smul' := fun c v => by
        simp only [RingHom.id_apply, map_smul]
        exact (hs v).tsum_const_smul c }
  have hL (v : H) : ‖L v‖ ≤ 1 * ‖v‖ := by
    rw [one_mul]
    exact le_of_tendsto' (((hs v).hasSum.tendsto_sum_nat).norm)
      (fun k => bound (Finset.range k) v)
  exact ⟨L.mkContinuous 1 hL, fun v => (hs v).hasSum⟩

end OMA.Aux_mo_446865

theorem OMA.solution : type_of% @OMA.S_mo_446865.main := by
  classical
  intro H X _ _ _ _ _ _ A Γ T μ hΓ hclosed hμ M hM hdisj
  let U : Set ℂ := ⋃ i, M i
  choose K hK herror hchar using fun i => hμ (M i) (hM i)
  obtain ⟨KU, hKU, herrU, hcharU⟩ := hμ U (MeasurableSet.iUnion hM)
  let D : Set X := (((Γ T ⁻¹' U) ∆ KU) ∪ ⋃ i, (Γ T ⁻¹' M i) ∆ K i)ᶜ
  have hD : Dense D := dense_of_mem_residual (herrU.union (isMeagre_iUnion herror))
  let P (i : ℕ) := μ (M i)
  let PU := μ U
  have value (x : X) (hx : x ∈ D) (i : ℕ) :
      Γ (P i) x = if Γ T x ∈ M i then 1 else 0 := by
    rw [hchar i x, OMA.Aux_mo_446865.indicator_eq_of_notMem_symmDiff
      (fun he => hx (Or.inr (mem_iUnion_of_mem i he)))]
    by_cases h : Γ T x ∈ M i <;> simp [h]
  have valueU (x : X) (hx : x ∈ D) :
      Γ PU x = if Γ T x ∈ U then 1 else 0 := by
    rw [hcharU x, OMA.Aux_mo_446865.indicator_eq_of_notMem_symmDiff
      (fun he => hx (Or.inl he))]
    by_cases h : Γ T x ∈ U <;> simp [h]
  have hstar (i : ℕ) : star (P i) = P i := by
    apply hΓ
    apply OMA.Aux_mo_446865.eq_of_dense hD
    intro x hx
    rw [map_star, ContinuousMap.star_apply, value x hx i]
    split <;> simp
  have hsq (i : ℕ) : P i * P i = P i := by
    apply hΓ
    apply OMA.Aux_mo_446865.eq_of_dense hD
    intro x hx
    rw [map_mul, ContinuousMap.mul_apply, value x hx i]
    split <;> simp
  have horth (i j : ℕ) (hij : i ≠ j) : P i * P j = 0 := by
    apply hΓ
    apply OMA.Aux_mo_446865.eq_of_dense hD
    intro x hx
    rw [map_mul, ContinuousMap.mul_apply, value x hx i, value x hx j, map_zero]
    by_cases hi : Γ T x ∈ M i
    · have hj : Γ T x ∉ M j := fun hj => Set.disjoint_left.mp (hdisj hij) hi hj
      simp [hi, hj]
    · simp [hi]
  have hPU (i : ℕ) : P i * PU = P i := by
    apply hΓ
    apply OMA.Aux_mo_446865.eq_of_dense hD
    intro x hx
    rw [map_mul, ContinuousMap.mul_apply, value x hx i, valueU x hx]
    by_cases hi : Γ T x ∈ M i
    · simp [hi, show Γ T x ∈ U from mem_iUnion_of_mem i hi]
    · simp [hi]
  obtain ⟨Q, hQ⟩ := OMA.Aux_mo_446865.projection_sum (fun i => A.subtype (P i))
    (fun i => by rw [← map_star, hstar])
    (fun i => by rw [← map_mul, hsq])
    (fun i j hij => by rw [← map_mul, horth i j hij, map_zero])
  have ht v := (hQ v).tendsto_sum_nat
  have hmem : Q ∈ A := by
    apply hclosed (fun k => ∑ i ∈ Finset.range k, P i)
    intro v
    simpa only [map_sum, sum_apply] using ht v
  let Q₀ : A := ⟨Q, hmem⟩
  have hQPU : Q₀ * PU = Q₀ := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    change Q (A.subtype PU v) = Q v
    rw [← (hQ (A.subtype PU v)).tsum_eq, ← (hQ v).tsum_eq]
    apply tsum_congr
    intro i
    rw [← mul_apply_eq_comp, ← map_mul, hPU]
  have hQP (i : ℕ) : Q₀ * P i = P i := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    change Q (A.subtype (P i) v) = A.subtype (P i) v
    rw [← (hQ (A.subtype (P i) v)).tsum_eq]
    rw [tsum_eq_single i]
    · rw [← mul_apply_eq_comp, ← map_mul, hsq]
    · intro j hji
      rw [← mul_apply_eq_comp, ← map_mul, horth j i hji, map_zero]
      rfl
  have heq : Q₀ = PU := by
    apply hΓ
    apply OMA.Aux_mo_446865.eq_of_dense hD
    intro x hx
    by_cases hu : Γ T x ∈ U
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hu
      have hh := congrArg (fun a : A => Γ a x) (hQP i)
      simpa only [map_mul, ContinuousMap.mul_apply, value x hx i, if_pos hi, mul_one,
        valueU x hx, if_pos hu] using hh
    · have hh := congrArg (fun a : A => Γ a x) hQPU
      simpa only [map_mul, ContinuousMap.mul_apply, valueU x hx, if_neg hu, mul_zero,
        eq_comm (a := (0 : ℂ))] using hh
  have heqQ : Q = A.subtype PU := congrArg (fun a : A => A.subtype a) heq
  have hs (v : H) : HasSum (fun i => A.subtype (P i) v) (A.subtype PU v) :=
    heqQ ▸ hQ v
  have uniq (R : H →L[ℂ] H)
      (hR : ∀ v, Tendsto (fun k => ∑ i ∈ Finset.range k, A.subtype (P i) v)
        atTop (𝓝 (R v))) : R = A.subtype PU :=
    ContinuousLinearMap.ext fun v => tendsto_nhds_unique (hR v) ((hs v).tendsto_sum_nat)
  refine ⟨hs, uniq, fun R hR => ⟨KU, hKU, herrU, ?_⟩⟩
  have hR' : R = PU := Subtype.ext (uniq (A.subtype R) hR)
  simpa only [hR'] using hcharU
