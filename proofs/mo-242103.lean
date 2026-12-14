import OMAStatements.S_mo_242103

open OMA.S_mo_242103

namespace OMA.P_mo_242103

open Filter Set Topology

lemma frontier_infinite (S : Set ℂ) (hc : IsCompact S) (hinf : S.Infinite) :
    (frontier S).Infinite := by
  intro hfin
  have hconn : IsConnected (frontier S)ᶜ :=
    hfin.countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have hcl : IsClosed S := hc.isClosed
  have hint : interior S = ∅ := by
    by_contra hne
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨b, hb⟩ : (Sᶜ).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
      exact noncompact_univ ℂ (h ▸ hc)
    have := hconn.isPreconnected (interior S) Sᶜ isOpen_interior hcl.isOpen_compl ?_ ?_ ?_
    · obtain ⟨x, -, hx1, hx2⟩ := this
      exact hx2 (interior_subset hx1)
    · intro x hx
      by_cases h : x ∈ S
      · left
        have h3 : x ∉ frontier S := hx
        rw [frontier, hcl.closure_eq] at h3
        by_contra h'
        exact h3 ⟨h, h'⟩
      · right
        exact h
    · refine ⟨a, ?_, ha⟩
      intro hf
      exact hf.2 ha
    · refine ⟨b, ?_, hb⟩
      intro hf
      have := frontier_subset_closure hf
      rw [hcl.closure_eq] at this
      exact hb this
  apply hinf
  have : frontier S = S := by
    rw [frontier, hcl.closure_eq, hint, Set.diff_empty]
  rw [← this]
  exact hfin

lemma pow_apply_eig {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (μ : ℂ) (v : X) (hv : T v = μ • v) (k : ℕ) :
    (T ^ k) v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply, hv, map_smul, ih, smul_smul, pow_succ, mul_comm]

lemma vanish {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (φ : X →L[ℂ] ℂ) (hφ : QuasiNilpotentFunctional T φ) (μ : ℂ) (hμ : μ ≠ 0)
    (v : X) (hv : T v = μ • v) : φ v = 0 := by
  by_contra hne
  have hvne : v ≠ 0 := by
    rintro rfl
    simp at hne
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  set c : ℝ := ‖φ v‖ / ‖v‖ with hcdef
  have hc : 0 < c := div_pos (norm_pos_iff.mpr hne) hvpos
  have hbound : ∀ k : ℕ, ‖μ‖ ^ k * c ≤ ‖φ.comp (T ^ k)‖ := by
    intro k
    rw [hcdef, mul_div_assoc', div_le_iff₀ hvpos]
    have h1 := (φ.comp (T ^ k)).le_opNorm v
    rw [ContinuousLinearMap.comp_apply, pow_apply_eig T μ v hv k, map_smul, smul_eq_mul,
      norm_mul, norm_pow] at h1
    exact h1
  have hlow : ∀ k : ℕ, k ≠ 0 →
      ‖μ‖ * c ^ (1 / (k:ℝ)) ≤ ‖φ.comp (T ^ k)‖ ^ (1 / (k:ℝ)) := by
    intro k hk
    have := Real.rpow_le_rpow (mul_nonneg (by positivity) hc.le) (hbound k)
      (by positivity : (0:ℝ) ≤ 1 / (k:ℝ))
    rw [Real.mul_rpow (by positivity) hc.le, one_div,
      Real.pow_rpow_inv_natCast (norm_nonneg _) hk] at this
    rwa [one_div]
  have hlim : Tendsto (fun k : ℕ => ‖μ‖ * c ^ (1 / (k:ℝ))) atTop (𝓝 (‖μ‖ * 1)) := by
    apply Tendsto.const_mul
    have h0 : Tendsto (fun k : ℕ => (1 / (k:ℝ))) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 := ((Real.continuousAt_const_rpow hc.ne').tendsto).comp h0
    rw [Real.rpow_zero] at h2
    exact h2
  have hle : ‖μ‖ * 1 ≤ 0 := le_of_tendsto_of_tendsto hlim hφ
    (eventually_atTop.2 ⟨1, fun k hk => hlow k (by omega)⟩)
  rw [mul_one] at hle
  exact hμ (norm_le_zero_iff.mp hle)

end OMA.P_mo_242103

theorem OMA.solution : type_of% @OMA.S_mo_242103.main := by
  intro X _ _ _ T h0 heig _ _ hinf _ _ _ _ hspan
  rintro ⟨φ, hφne, hφ⟩
  have hcpt : IsCompact (spectrum ℂ T) := spectrum.isCompact T
  have hF : (frontier (spectrum ℂ T) \ {0}).Infinite :=
    (OMA.P_mo_242103.frontier_infinite _ hcpt hinf).diff (Set.finite_singleton 0)
  set M := frontier (spectrum ℂ T) \ {0} with hM
  have hev : ∀ μ : M, ∃ v, Module.End.HasEigenvector T.toLinearMap (μ : ℂ) v := fun μ =>
    (heig μ μ.2.1).exists_hasEigenvector
  choose xs hxs using hev
  have hli := Module.End.eigenvectors_linearIndependent T.toLinearMap M xs hxs
  let e := hF.natEmbedding
  have hli' : LinearIndependent ℂ (xs ∘ e) := hli.comp e e.injective
  have hd := hspan (xs ∘ e) hli' (fun n => ⟨_, hxs (e n)⟩)
  apply hφne
  have hle : (Submodule.span ℂ (Set.range (xs ∘ e))).topologicalClosure ≤
      LinearMap.ker (φ : X →ₗ[ℂ] ℂ) := by
    apply Submodule.topologicalClosure_minimal
    · rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      simp only [Function.comp_apply, SetLike.mem_coe, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe]
      exact OMA.P_mo_242103.vanish T φ hφ _ (e n).2.2 _ (hxs (e n)).apply_eq_smul
    · exact φ.isClosed_ker
  rw [hd, top_le_iff] at hle
  ext x
  have : x ∈ LinearMap.ker (φ : X →ₗ[ℂ] ℂ) := hle ▸ Submodule.mem_top
  simpa using this
