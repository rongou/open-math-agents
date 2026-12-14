import OMAStatements.S_mo_289408

open OMA.S_mo_289408

namespace OMA.P_mo_289408

theorem key {Z B : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : Z →ₗᵢ[ℝ] B) {n : ℕ} (L : Fin n → B)
    (hF : ∀ (z : Z) (c : Fin n → ℝ), e z = ∑ i, c i • L i → z = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ (z : Z) (c : Fin n → ℝ), ‖z‖ ≤ D * ‖e z - ∑ i, c i • L i‖ := by
  let F : Submodule ℝ B := Submodule.span ℝ (Set.range L)
  haveI : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ (Set.finite_range L)
  let E : Submodule ℝ B := LinearMap.range e.toLinearMap
  have hEmem : ∀ z : Z, e z ∈ E := fun z => ⟨z, rfl⟩
  haveI : IsClosed (E : Set B) := by
    have := e.isometry.isClosedEmbedding.isClosed_range
    convert this using 1
    ext x
    simp [E]
  let h : F →ₗ[ℝ] (B ⧸ E) := E.mkQ ∘ₗ F.subtype
  have hinj : Function.Injective h := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have hgE : (g : B) ∈ E := by
      have : E.mkQ (g : B) = 0 := hg
      simpa [Submodule.Quotient.mk_eq_zero] using this
    obtain ⟨z, hz⟩ := hgE
    have hz' : e z = g := hz
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 g.2
    have hz0 : z = 0 := hF z c (by rw [hz', hc])
    subst hz0
    apply Subtype.ext
    rw [← hz']
    simp
  obtain ⟨K, -, hK⟩ := h.injective_iff_antilipschitz.mp hinj
  refine ⟨1 + K, by positivity, fun z c => ?_⟩
  set g : B := ∑ i, c i • L i with hgdef
  have hg : g ∈ F :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h1 : ‖(⟨g, hg⟩ : F)‖ ≤ K * ‖h ⟨g, hg⟩‖ := hK.le_mul_norm (map_zero h) ⟨g, hg⟩
  have h2 : h ⟨g, hg⟩ = E.mkQ (g - e z) := by
    show Submodule.Quotient.mk g = Submodule.Quotient.mk (g - e z)
    rw [Submodule.Quotient.eq]
    simpa using hEmem z
  have h3 : ‖h ⟨g, hg⟩‖ ≤ ‖e z - g‖ := by
    rw [h2, norm_sub_rev]
    exact Submodule.Quotient.norm_mk_le _ _
  have h4 : ‖z‖ = ‖e z‖ := (e.norm_map z).symm
  have h5 : ‖e z‖ ≤ ‖e z - g‖ + ‖g‖ := norm_le_norm_sub_add _ _
  have h6 : ‖g‖ = ‖(⟨g, hg⟩ : F)‖ := rfl
  have hK0 : (0 : ℝ) ≤ K := K.2
  nlinarith


theorem hb {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    (S : V →L[ℝ] (Fin n → ℝ)) (a : V →L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v, S v = 0 → ‖a v‖ ≤ M * ‖v‖) :
    ∃ φ : V →L[ℝ] ℝ, ‖φ‖ ≤ M ∧ ∀ v, S v = 0 → φ v = a v := by
  let Kp : Subspace ℝ V := LinearMap.ker (S : V →ₗ[ℝ] (Fin n → ℝ))
  let ℓ : StrongDual ℝ Kp := a.comp Kp.subtypeL
  have hℓ : ∀ x : Kp, ℓ x = a x := fun x => rfl
  have hℓn : ‖ℓ‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
    rw [hℓ]
    exact h x (LinearMap.mem_ker.mp x.2)
  obtain ⟨φ, hφ, hφn⟩ := exists_extension_norm_eq Kp ℓ
  refine ⟨φ, hφn ▸ hℓn, fun v hv => ?_⟩
  have := hφ ⟨v, LinearMap.mem_ker.mpr hv⟩
  rw [hℓ] at this
  exact this

theorem gen {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] {n : ℕ}
    (S : StrongDual ℝ Z →L[ℝ] (Fin n → ℝ))
    (hsep : ∀ z : Z, (∀ f : StrongDual ℝ Z, S f = 0 → f z = 0) → z = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Z, ∃ f : StrongDual ℝ Z, S f = 0 ∧ ‖f‖ ≤ 1 ∧ ‖z‖ ≤ C * ‖f z‖ := by
  let Lc : Fin n → StrongDual ℝ (StrongDual ℝ Z) :=
    fun i => (ContinuousLinearMap.proj i).comp S
  have hLc : ∀ i f, Lc i f = S f i := fun i f => rfl
  let e := NormedSpace.inclusionInDoubleDualLi ℝ (E := Z)
  have he : ∀ z f, e z f = f z := fun z f => rfl
  have hF : ∀ (z : Z) (c : Fin n → ℝ), e z = ∑ i, c i • Lc i → z = 0 := by
    intro z c hz
    apply hsep z
    intro f hf
    have := congrArg (fun φ : StrongDual ℝ (StrongDual ℝ Z) => φ f) hz
    simp only [he, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, hLc] at this
    rw [this, hf]
    simp
  obtain ⟨D, Dpos, hD⟩ := key e Lc hF
  refine ⟨2 * D, by positivity, fun z => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hz : 0 < ‖z‖ := by
    have := hcon 0 (by simp) (by simp)
    simpa using this
  have hbound : ∀ f : StrongDual ℝ Z, S f = 0 → ‖f z‖ ≤ ‖z‖ / (2 * D) * ‖f‖ := by
    intro f hf
    by_cases hf0 : f = 0
    · subst hf0; simp
    have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    have hu := hcon (‖f‖⁻¹ • f) (by rw [map_smul, hf, smul_zero])
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hfn.ne'])
    rw [ContinuousLinearMap.smul_apply, norm_smul, norm_inv, norm_norm] at hu
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : 2 * D * ‖f z‖ < ‖z‖ * ‖f‖ := by
      have h' : 2 * D * (‖f‖⁻¹ * ‖f z‖) * ‖f‖ < ‖z‖ * ‖f‖ :=
        mul_lt_mul_of_pos_right hu hfn
      have : 2 * D * (‖f‖⁻¹ * ‖f z‖) * ‖f‖ = 2 * D * ‖f z‖ := by
        field_simp
      linarith
    linarith
  obtain ⟨φ, hφn, hφ⟩ := hb S (e z) (M := ‖z‖ / (2 * D)) (by positivity) (fun f hf => by
    rw [he]; exact hbound f hf)
  let ψ : StrongDual ℝ (StrongDual ℝ Z) := e z - φ
  have hψa : ∀ f, ψ f = f z - φ f := fun f => rfl
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ,
      ∑ i, c i • ((Lc i : StrongDual ℝ Z →ₗ[ℝ] ℝ)) =
        (ψ : StrongDual ℝ Z →ₗ[ℝ] ℝ) := by
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).1 (mem_span_of_iInf_ker_le_ker ?_)
    intro f hf
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf ⊢
    have hSf : S f = 0 := by
      funext i
      rw [← hLc]
      exact hf i
    rw [hψa, hφ f hSf, he]
    simp
  have hgψ : ∑ i, c i • Lc i = ψ := by
    ext f
    have := LinearMap.congr_fun hc f
    simpa using this
  have key := hD z c
  rw [hgψ] at key
  have hψ' : e z - ψ = φ := by
    simp [ψ]
  rw [hψ'] at key
  have : D * ‖φ‖ ≤ D * (‖z‖ / (2 * D)) := mul_le_mul_of_nonneg_left hφn Dpos.le
  have h2 : D * (‖z‖ / (2 * D)) = ‖z‖ / 2 := by field_simp
  linarith

end OMA.P_mo_289408

theorem OMA.solution : type_of% @OMA.S_mo_289408.main := by
  intro X _ _ _ Y _ n T hsep
  let P : StrongDual ℝ (X ⧸ Y) →L[ℝ] StrongDual ℝ X :=
    (ContinuousLinearMap.compL ℝ X (X ⧸ Y) ℝ).flip Y.mkQL
  exact OMA.P_mo_289408.gen (T.comp P) hsep
