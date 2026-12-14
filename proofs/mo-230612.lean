import OMAStatements.S_mo_230612
import Mathlib

-- Problem: mo-230612
-- Upstream: https://mathoverflow.net/questions/230612
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_230612

open scoped BigOperators
open Module Matrix

theorem monomial_basis {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (z a : K) (m : ℕ) (hm : 0 < m) (q : F)
    (hz : z ^ m = 1) (ha : a ^ m = algebraMap F K q)
    (hgen : IntermediateField.adjoin F ({z, a} : Set K) = ⊤) :
    ∃ (d : ℕ) (B : Basis (Fin d) F K),
      ∀ i, ∃ e f : Fin m, B i = z ^ e.val * a ^ f.val := by
  classical
  let S : Set K := {x | ∃ e f : Fin m, x = z ^ e.val * a ^ f.val}
  have hspan : ⊤ ≤ Submodule.span F S := by
    have h : Algebra.adjoin F ({z, a} : Set K) = ⊤ := by
      rw [← IntermediateField.adjoin_toSubalgebra, hgen]
      rfl
    rw [← Algebra.top_toSubmodule, ← h, Algebra.adjoin_eq_span]
    apply Submodule.span_le.mpr
    intro x hx
    have he : ∃ e f : ℕ, x = z ^ e * a ^ f := by
      induction hx using Submonoid.closure_induction with
      | mem y hy =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · exact ⟨1, 0, by simp⟩
        · exact ⟨0, 1, by simp⟩
      | one => exact ⟨0, 0, by simp⟩
      | mul x y hx hy ihx ihy =>
        obtain ⟨e, f, rfl⟩ := ihx
        obtain ⟨g, h, rfl⟩ := ihy
        exact ⟨e + g, f + h, by simp only [pow_add]; ring⟩
    obtain ⟨e, f, rfl⟩ := he
    have heq : z ^ e = z ^ (e % m) := by
      conv_lhs => rw [← Nat.mod_add_div e m]
      simp [pow_add, pow_mul, hz]
    have hfq : a ^ f = a ^ (f % m) * (algebraMap F K q) ^ (f / m) := by
      conv_lhs => rw [← Nat.mod_add_div f m]
      rw [pow_add, pow_mul, ha]
    rw [heq, hfq, ← mul_assoc, mul_comm _ ((algebraMap F K q) ^ (f / m)), ← map_pow, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e % m, Nat.mod_lt _ hm⟩,
      ⟨f % m, Nat.mod_lt _ hm⟩, rfl⟩)
  let B := Basis.ofSpan hspan
  let := FiniteDimensional.fintypeBasisIndex B
  let E := Fintype.equivFin ((linearIndepOn_empty F id).extend (Set.empty_subset S))
  refine ⟨_, B.reindex E, fun i => ?_⟩
  exact Basis.ofSpan_subset hspan ⟨E.symm i, by simp [B]⟩

variable {p : ℕ} [Fact p.Prime]
variable {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [FiniteDimensional ℚ_[p] K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
theorem embedding_norm (σ : K →ₐ[ℚ_[p]] PadicAlgCl p) (x : K) : ‖σ x‖ = ‖x‖ := by
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p] (σ x),
      NormedAlgebra.norm_eq_spectralNorm ℚ_[p] x]
  unfold spectralNorm
  congr 1
  exact minpoly.algHom_eq σ σ.injective x

omit [IsUltrametricDist K] in
theorem norm_eq_pow (x : K) :
    ‖Algebra.norm ℚ_[p] x‖ = ‖x‖ ^ Module.finrank ℚ_[p] K := by
  classical
  rw [← norm_algebraMap' (PadicAlgCl p), Algebra.norm_eq_prod_embeddings _ (PadicAlgCl p)]
  simp [norm_prod, embedding_norm]

omit [IsUltrametricDist K] in
theorem trace_le_one (x : K) (hx : ‖x‖ ≤ 1) : ‖Algebra.trace ℚ_[p] K x‖ ≤ 1 := by
  classical
  rw [← norm_algebraMap' (PadicAlgCl p), trace_eq_sum_embeddings]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    (fun σ _ => by rwa [embedding_norm])

theorem det_le_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ_[p])
    (hA : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  classical
  rw [Matrix.det_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro σ _
  rw [norm_units_zsmul, norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hA _ _)

omit [IsUltrametricDist K] in
theorem coords_bound {d : ℕ} (B : Basis (Fin d) ℚ_[p] K)
    (hB : ∀ i, ‖B i‖ ≤ 1) (x : K) (hx : ‖x‖ ≤ 1) (i : Fin d) :
    ‖Algebra.discr ℚ_[p] B * B.equivFun x i‖ ≤ 1 := by
  classical
  let A := Algebra.traceMatrix ℚ_[p] B
  have hA : ∀ i j, ‖A i j‖ ≤ 1 := by
    intro i j
    change ‖Algebra.trace ℚ_[p] K (B i * B j)‖ ≤ 1
    apply trace_le_one
    rw [norm_mul]
    exact mul_le_one₀ (hB i) (norm_nonneg _) (hB j)
  let v : Fin d → ℚ_[p] := fun j => Algebra.trace ℚ_[p] K (x * B j)
  have hv : ∀ j, ‖v j‖ ≤ 1 := by
    intro j
    apply trace_le_one
    rw [norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) (hB j)
  have hdet : IsUnit A.det := by
    exact isUnit_iff_ne_zero.mpr (Algebra.discr_not_zero_of_basis _ B)
  have hh : A *ᵥ B.equivFun x = v := Algebra.traceMatrix_of_basis_mulVec B x
  have hc := Matrix.mulVec_cramer A v
  rw [← hh, ← Matrix.mulVec_smul] at hc
  have hc' := congrArg (fun w => A⁻¹ *ᵥ w) hc
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec] at hc'
  have hi := congrFun hc' i
  rw [hh] at hi
  change A.cramer v i = A.det * B.equivFun x i at hi
  change ‖A.det * B.equivFun x i‖ ≤ 1
  rw [← hi, Matrix.cramer_apply]
  apply det_le_one
  intro j k
  by_cases h : k = i
  · subst k
    simpa using hv j
  · simpa [Matrix.updateCol_apply, h] using hA j k


omit [IsUltrametricDist K] in
theorem exists_best :
    ∃ x : K, (p : ℝ)⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1 ∧
      ∀ y : K, 0 < ‖y‖ → ‖y‖ < 1 → ‖y‖ ≤ ‖x‖ := by
  classical
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hd : 0 < Module.finrank ℚ_[p] K := Module.finrank_pos
  let P : ℕ → Prop := fun m => ∃ x : K, 0 < ‖x‖ ∧ ‖x‖ < 1 ∧
    ‖Algebra.norm ℚ_[p] x‖ = (p : ℝ) ^ (-(m : ℤ))
  have hP : ∃ m, P m := by
    refine ⟨Module.finrank ℚ_[p] K, algebraMap ℚ_[p] K (p : ℚ_[p]), ?_, ?_, ?_⟩
    · rw [norm_algebraMap', Padic.norm_p]
      positivity
    · rw [norm_algebraMap']
      exact Padic.norm_p_lt_one
    · rw [Algebra.norm_algebraMap, Padic.norm_p_pow]
  obtain ⟨x, hx0, hx1, hx⟩ := Nat.find_spec hP
  have hbest : ∀ y : K, 0 < ‖y‖ → ‖y‖ < 1 → ‖y‖ ≤ ‖x‖ := by
    intro y hy0 hy1
    have hyN0 : Algebra.norm ℚ_[p] y ≠ 0 := Algebra.norm_ne_zero_iff.mpr (norm_pos_iff.mp hy0)
    have hyN1 : ‖Algebra.norm ℚ_[p] y‖ ≤ 1 := by
      rw [norm_eq_pow]
      exact pow_le_one₀ (norm_nonneg _) hy1.le
    have hval := (Padic.norm_le_one_iff_val_nonneg _).mp hyN1
    let m := (Algebra.norm ℚ_[p] y).valuation.toNat
    have hm : (m : ℤ) = (Algebra.norm ℚ_[p] y).valuation := Int.toNat_of_nonneg hval
    have hyN : ‖Algebra.norm ℚ_[p] y‖ = (p : ℝ) ^ (-(m : ℤ)) := by
      rw [hm, Padic.norm_eq_zpow_neg_valuation hyN0]
    have hle := Nat.find_min' hP (show P m from ⟨y, hy0, hy1, hyN⟩)
    have hN : ‖Algebra.norm ℚ_[p] y‖ ≤ ‖Algebra.norm ℚ_[p] x‖ := by
      rw [hyN, hx, zpow_le_zpow_iff_right₀ hp]
      exact neg_le_neg (by exact_mod_cast hle)
    rw [norm_eq_pow, norm_eq_pow] at hN
    by_contra! h
    exact (not_lt_of_ge hN) (pow_lt_pow_left₀ h (norm_nonneg _) hd.ne')
  refine ⟨x, ?_, hx1, hbest⟩
  have h := hbest (algebraMap ℚ_[p] K (p : ℚ_[p])) (by
    rw [norm_algebraMap', Padic.norm_p]
    positivity) (by rw [norm_algebraMap']; exact Padic.norm_p_lt_one)
  simpa only [norm_algebraMap', Padic.norm_p] using h

omit [IsUltrametricDist K] in
theorem discr_power {d : ℕ} (B : Basis (Fin d) ℚ_[p] K) (hB : ∀ i, ‖B i‖ ≤ 1) :
    ∃ D : ℕ, ‖Algebra.discr ℚ_[p] B‖ = ((p : ℝ) ^ D)⁻¹ := by
  have hD : ‖Algebra.discr ℚ_[p] B‖ ≤ 1 := by
    apply det_le_one
    intro i j
    change ‖Algebra.trace ℚ_[p] K (B i * B j)‖ ≤ 1
    apply trace_le_one
    rw [norm_mul]
    exact mul_le_one₀ (hB i) (norm_nonneg _) (hB j)
  have hv := (Padic.norm_le_one_iff_val_nonneg _).mp hD
  refine ⟨(Algebra.discr ℚ_[p] B).valuation.toNat, ?_⟩
  rw [Padic.norm_eq_zpow_neg_valuation (Algebra.discr_not_zero_of_basis _ B), _root_.zpow_neg,
    ← Int.toNat_of_nonneg hv, zpow_natCast]
  simp [max_eq_left hv]

theorem approximate {d : ℕ} (B : Basis (Fin d) ℚ_[p] K)
    (hB : ∀ i, ‖B i‖ ≤ 1) (D : ℕ)
    (hD : ‖Algebra.discr ℚ_[p] B‖ = ((p : ℝ) ^ D)⁻¹)
    (x : K) (hx : ‖x‖ ≤ 1) :
    ∃ c : Fin d → Fin (p ^ (D + 2)),
      ‖x - OMA.S_mo_230612.sample B D c‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  classical
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let P := (p : ℚ_[p]) ^ D
  have hP : ‖P‖ = ((p : ℝ) ^ D)⁻¹ := by
    simp [P]
  have hPpos : 0 < ‖P‖ := by rw [hP]; positivity
  have hPne : P ≠ 0 := norm_pos_iff.mp hPpos
  have hb i : ‖P * B.equivFun x i‖ ≤ 1 := by
    have h := coords_bound B hB x hx i
    rwa [norm_mul, hD, ← hP, ← norm_mul] at h
  let t : Fin d → ℤ_[p] := fun i => ⟨P * B.equivFun x i, hb i⟩
  let c : Fin d → Fin (p ^ (D + 2)) := fun i => ⟨(t i).appr _, (t i).appr_lt _⟩
  refine ⟨c, ?_⟩
  have happrox i : ‖P * B.equivFun x i - ((c i).val : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-(↑(D + 2) : ℤ)) := by
    have h := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (PadicInt.appr_spec (D + 2) (t i))
    rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] at h
    exact h
  have hxsum : P • x = ∑ i, (P * B.equivFun x i) • B i := by
    simp only [mul_smul, ← Finset.smul_sum, Basis.equivFun_apply, Basis.sum_repr]
  have hsample : P • OMA.S_mo_230612.sample B D c =
      ∑ i, ((c i).val : ℚ_[p]) • B i := by
    rw [OMA.S_mo_230612.sample, Algebra.smul_def, ← mul_assoc,
      show (p : ℚ_[p]) ^ D = P from rfl, mul_inv_cancel₀ ((map_ne_zero (algebraMap ℚ_[p] K)).mpr hPne), one_mul]
    simp only [Nat.cast_smul_eq_nsmul]
  have hdif : P • (x - OMA.S_mo_230612.sample B D c) =
      ∑ i, (P * B.equivFun x i - ((c i).val : ℚ_[p])) • B i := by
    rw [smul_sub, hxsum, hsample, ← Finset.sum_sub_distrib]
    simp only [sub_smul]
  have hnorm : ‖P • (x - OMA.S_mo_230612.sample B D c)‖ ≤
      (p : ℝ) ^ (-(↑(D + 2) : ℤ)) := by
    rw [hdif]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i _
    rw [norm_smul]
    calc
      _ ≤ ‖P * B.equivFun x i - ((c i).val : ℚ_[p])‖ * 1 :=
        mul_le_mul_of_nonneg_left (hB i) (norm_nonneg _)
      _ ≤ _ := by simpa using happrox i
  rw [norm_smul] at hnorm
  have hpow : (p : ℝ) ^ (-(↑(D + 2) : ℤ)) = ‖P‖ * (p : ℝ)⁻¹ ^ 2 := by
    rw [_root_.zpow_neg, zpow_natCast, pow_add, _root_.mul_inv_rev, hP, inv_pow, mul_comm]
  rw [hpow] at hnorm
  exact le_of_mul_le_mul_left hnorm hPpos

end OMA.Aux_mo_230612

open OMA.S_mo_230612 OMA.Aux_mo_230612 in
theorem OMA.solution : type_of% @OMA.S_mo_230612.main := by
  classical
  intro p n hp hn K instF instA instD z a hz ha hgen
  let : NormedField K := spectralNorm.normedField ℚ_[p] K
  let : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  have : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (isNonarchimedean_spectralNorm (K := ℚ_[p]) (L := K))
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : 0 < (p : ℝ) := by positivity
  have hm : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos _
  have ha' : a ^ (p ^ n) = algebraMap ℚ_[p] K (p : ℚ_[p]) := by
    simpa only [map_natCast] using ha
  obtain ⟨d, B, hB⟩ := monomial_basis z a (p ^ n) hm (p : ℚ_[p]) hz.pow_eq_one ha' hgen
  have hz1 : ‖z‖ ≤ 1 := by
    have h := congrArg norm hz.pow_eq_one
    rw [norm_pow, norm_one] at h
    by_contra! hc
    have := one_lt_pow₀ hc hm.ne'
    linarith
  have ha1 : ‖a‖ ≤ 1 := by
    have h := congrArg norm ha'
    rw [norm_pow, norm_algebraMap'] at h
    have h' := Padic.norm_p_lt_one (p := p)
    by_contra! hc
    have := one_lt_pow₀ hc hm.ne'
    linarith
  have hB1 i : ‖B i‖ ≤ 1 := by
    obtain ⟨e, f, he⟩ := hB i
    rw [he, norm_mul, norm_pow, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hz1) (by positivity)
      (pow_le_one₀ (norm_nonneg _) ha1)
  obtain ⟨D, hD⟩ := discr_power B hB1
  refine ⟨d, B, hB, D, ?_, ?_⟩
  · exact hD
  obtain ⟨x, hx0, hx1, hxbest⟩ := exists_best (p := p) (K := K)
  obtain ⟨c, hc⟩ := approximate B hB1 D hD x hx1.le
  refine ⟨c, ?_⟩
  dsimp only
  let u := sample B D c
  have hsmall : ‖x - u‖ < ‖x‖ := by
    apply lt_of_le_of_lt hc
    apply lt_of_lt_of_le _ hx0
    have hinv : 0 < (p : ℝ)⁻¹ := by positivity
    have hinv1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    nlinarith
  have hu : ‖u‖ = ‖x‖ := by
    have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (show ‖x‖ ≠ ‖-(x - u)‖ by rw [norm_neg]; exact hsmall.ne')
    rw [max_eq_left (by rw [norm_neg]; exact hsmall.le),
        show x + -(x - u) = u by abel] at h
    exact h
  have hd : 0 < Module.finrank ℚ_[p] K := Module.finrank_pos
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx0
  change 0 < ‖Algebra.norm ℚ_[p] u‖ ∧ ‖Algebra.norm ℚ_[p] u‖ < 1 ∧
    ∀ y : K, 0 < ‖Algebra.norm ℚ_[p] y‖ → ‖Algebra.norm ℚ_[p] y‖ < 1 →
      ‖Algebra.norm ℚ_[p] y‖ ≤ ‖Algebra.norm ℚ_[p] u‖
  rw [norm_eq_pow, hu]
  refine ⟨pow_pos hxpos _, pow_lt_one₀ (norm_nonneg _) hx1 hd.ne', ?_⟩
  intro y hy0 hy1
  rw [norm_eq_pow] at hy0 hy1 ⊢
  have hypos : 0 < ‖y‖ := by
    by_contra! h
    have : ‖y‖ = 0 := le_antisymm h (norm_nonneg _)
    simp [this, hd.ne'] at hy0
  have hylt : ‖y‖ < 1 := by
    by_contra! h
    exact (not_le_of_gt hy1) (one_le_pow₀ h)
  exact pow_le_pow_left₀ (norm_nonneg _) (hxbest y hypos hylt) _
