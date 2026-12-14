import OMAStatements.S_mo_52643

/-!
# A real proof of the cyclic determinant test

Source: https://mathoverflow.net/questions/52643
Credit: @Qianfanshuihe

Average the powers of T = -ρ(g) to project onto its fixed subspace.
The trace of the projection gives the alternating character sum.
On the complementary invariant subspace T has no positive real eigenvalue,
so its monic characteristic polynomial is positive at zero. This determines
the sign of the determinant without extending scalars.
-/

open LinearMap Module Module.End Filter

namespace CyclicDeterminant

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The real characteristic polynomial is positive at zero if there is
no positive eigenvalue. For a periodic map only 1 has to be excluded. -/
private theorem det_complement (T : End ℝ V) (m : ℕ) (hm : 0 < m)
    (hT : T ^ (2 * m) = 1)
    (hfix : ∀ x, T x = x → x = 0) : LinearMap.det (-T) = 1 := by
  have hpos : 0 ≤ LinearMap.det (-T) := by
    by_cases hv : Nontrivial V
    · have hdeg : 0 < T.charpoly.degree := by
        rw [← Polynomial.natDegree_pos_iff_degree_pos, T.charpoly_natDegree]
        exact Module.finrank_pos
      have ht := T.charpoly.tendsto_atTop_of_leadingCoeff_nonneg hdeg
        (by rw [T.charpoly_monic.leadingCoeff]; exact zero_le_one)
      obtain ⟨t, ht₁, ht₂⟩ :=
        ((eventually_gt_atTop (0 : ℝ)).and (ht.eventually_gt_atTop 0)).exists
      by_contra! h
      have h0 : T.charpoly.eval 0 < 0 := by
        rw [LinearMap.eval_charpoly, map_zero, zero_sub]
        exact h
      obtain ⟨r, hr, heval⟩ := intermediate_value_Icc ht₁.le
        T.charpoly.continuous.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨h0.le, ht₂.le⟩)
      have he : T.HasEigenvalue r := (hasEigenvalue_iff_isRoot_charpoly T r).mpr heval
      have hr1 : r = 1 := by
        apply (pow_left_inj₀ hr.1 zero_le_one (show 2 * m ≠ 0 from by omega)).mp
        obtain ⟨w, hw⟩ := (he.pow (2 * m)).exists_hasEigenvector
        apply smul_left_injective ℝ hw.2
        simpa [hT] using hw.apply_eq_smul.symm
      obtain ⟨v, hv⟩ := he.exists_hasEigenvector
      exact hv.2 (hfix v (by simpa [hr1] using hv.apply_eq_smul))
    · let := not_nontrivial_iff_subsingleton.mp hv
      rw [LinearMap.det_eq_one_of_subsingleton]
      exact zero_le_one
  apply (pow_left_inj₀ hpos zero_le_one (show 2 * m ≠ 0 from by omega)).mp
  rw [← map_pow, Even.neg_pow (even_two_mul m), hT, map_one, one_pow]

private theorem alternating (T : End ℝ V) (m : ℕ) (hm : 0 < m)
    (hT : T ^ (2 * m) = 1) :
    ∃ N : ℕ, 2 * (m : ℝ) * N =
        ∑ k ∈ Finset.range (2 * m), LinearMap.trace ℝ V (T ^ k) ∧
      LinearMap.det (-T) = (-1 : ℝ) ^ N := by
  let W := LinearMap.ker (T - 1)
  let P : End ℝ V := (2 * (m : ℝ))⁻¹ • ∑ k ∈ Finset.range (2 * m), T ^ k
  have hm' : 2 * (m : ℝ) ≠ 0 := by positivity
  have hW (x : V) : x ∈ W ↔ T x = x := by
    simp [W, sub_eq_zero]
  have hP : LinearMap.IsProj W P := by
    constructor
    · intro x
      apply LinearMap.mem_ker.mpr
      rw [← Module.End.mul_apply]
      simp only [P, mul_smul_comm, mul_geom_sum, hT, sub_self, smul_zero, LinearMap.zero_apply]
    · intro x hx
      have hpow (k : ℕ) : (T ^ k) x = x := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, (hW x).mp hx]
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, hpow,
        Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_mul,
        Nat.cast_ofNat, inv_smul_smul₀ hm']
  refine ⟨Module.finrank ℝ W, ?_, ?_⟩
  · rw [← hP.trace]
    simp only [P, map_smul, map_sum, smul_eq_mul, mul_inv_cancel_left₀ hm']
  · have hpT : P * (T - 1) = 0 := by
      simp only [P, smul_mul_assoc, geom_sum_mul, hT, sub_self, smul_zero]
    have hinv : ∀ x ∈ LinearMap.ker P, T x ∈ LinearMap.ker P := by
      intro x hx
      apply LinearMap.mem_ker.mpr
      have aux := DFunLike.congr_fun hpT x
      simpa only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
        LinearMap.mem_ker.mp hx, sub_zero, LinearMap.zero_apply] using aux
    let U : End ℝ (LinearMap.ker P) := T.restrict hinv
    have hU : U ^ (2 * m) = 1 := by
      have aux (k : ℕ) (x : LinearMap.ker P) : ((U ^ k) x : V) = (T ^ k) x := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', pow_succ' T, Module.End.mul_apply, Module.End.mul_apply, ← ih]
          rfl
      apply LinearMap.ext
      intro x
      exact Subtype.ext (by rw [aux, hT]; rfl)
    have hfix : ∀ x, U x = x → x = 0 := by
      intro x hx
      have hx' : T (x : V) = x := congrArg Subtype.val hx
      apply Subtype.ext
      exact (hP.map_id x ((hW _).mpr hx')).symm.trans (LinearMap.mem_ker.mp x.property)
    let e := W.prodEquivOfIsCompl _ hP.isCompl
    have he : -T = e.conj (LinearMap.prodMap ((-1 : ℝ) • (1 : End ℝ W)) (-U)) := by
      apply LinearMap.ext
      intro x
      obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective x
      rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
      change -T ((a : V) + b) = (((-1 : ℝ) • a : W) : V) + ((-(U b) : LinearMap.ker P) : V)
      rw [map_add, (hW a).mp a.property, neg_one_smul, neg_add]
      rfl
    rw [he, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_prodMap,
      LinearMap.det_smul, map_one, det_complement U m hm hU hfix, mul_one, mul_one]

end CyclicDeterminant

theorem OMA.solution : type_of% @OMA.S_mo_52643.main := by
  intro G _ _ n ρ g
  let A : Matrix (Fin n) (Fin n) ℝ := ρ g
  have hA : A ^ orderOf g = 1 := by
    change (↑(ρ g) : Matrix (Fin n) (Fin n) ℝ) ^ orderOf g = 1
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one]
    rfl
  have hT : (-(Matrix.toLin' A : End ℝ (Fin n → ℝ))) ^ (2 * orderOf g) = 1 := by
    have hA' : Matrix.toLin' A ^ (2 * orderOf g) = (1 : End ℝ (Fin n → ℝ)) := by
      rw [← Matrix.toLin'_pow, mul_comm, pow_mul, hA, one_pow, Matrix.toLin'_one]
      rfl
    exact ((even_two_mul (orderOf g)).neg_pow (Matrix.toLin' A : End ℝ (Fin n → ℝ))).trans hA'
  obtain ⟨N, hn, hd⟩ := CyclicDeterminant.alternating _ _ (orderOf_pos g) hT
  refine ⟨N, hn.trans ?_, by simpa [A] using hd⟩
  apply Finset.sum_congr rfl
  intro k _
  rw [← neg_one_smul ℝ (Matrix.toLin' A), smul_pow, map_smul, smul_eq_mul,
    ← Matrix.toLin'_pow, Matrix.trace_toLin'_eq, map_pow]
  rfl
