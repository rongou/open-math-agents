import OMAStatements.S_mo_173667
import Mathlib

namespace OMA.Aux173667

open LieModule LieAlgebra

lemma lie_eq_zero_of_mem_derived {k L V : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
    (χ : L → k) (y : L) (hy : y ∈ derivedSeries k L 1) (v : V) (hv : v ∈ weightSpace V χ) :
    ⁅y, v⁆ = 0 := by
  rw [mem_weightSpace] at hv
  replace hy : y ∈ Submodule.span k {⁅u, v⁆ | (u : L) (v : L)} := by
    rw [← LieAlgebra.coe_derivedSeries_one_eq]; exact hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, rfl⟩ := hz
    rw [lie_lie, hv a, hv b, lie_smul, lie_smul, hv a, hv b, smul_smul, smul_smul, mul_comm,
      sub_self]
  | zero => simp
  | add a b _ _ ha hb => rw [add_lie, ha, hb, add_zero]
  | smul c a _ ha => rw [smul_lie, ha, smul_zero]

theorem isNilpotent_toEnd_mul {k L : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [IsSolvable L] (x y : L) (hy : y ∈ derivedSeries k L 1) :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
      [FiniteDimensional k V], Module.finrank k V ≤ n →
      IsNilpotent (toEnd k L V x * toEnd k L V y) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ _ _ hV
    have hs : Subsingleton V := Module.finrank_zero_iff.mp (Nat.le_zero.mp hV)
    refine ⟨1, ?_⟩
    exact LinearMap.ext fun v => Subsingleton.elim _ _
  | succ n ih =>
    intro V _ _ _ _ _ hV
    rcases subsingleton_or_nontrivial V with hs | hn
    · refine ⟨1, ?_⟩
      exact LinearMap.ext fun v => Subsingleton.elim _ _
    obtain ⟨χ, hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable k L V
    set W : LieSubmodule k L V := weightSpace V χ with hW
    have hlt : Module.finrank k (V ⧸ W) ≤ n := by
      have h1 := Submodule.finrank_quotient_add_finrank (W : Submodule k V)
      have h2 : 0 < Module.finrank k (W : Submodule k V) := Module.finrank_pos
      have h3 : Module.finrank k (V ⧸ W) = Module.finrank k (V ⧸ (W : Submodule k V)) := rfl
      omega
    obtain ⟨m, hm⟩ := ih (V ⧸ W) hlt
    refine ⟨m + 1, ?_⟩
    have key : ∀ (j : ℕ) (v : V),
        LieSubmodule.Quotient.mk' W (((toEnd k L V x * toEnd k L V y) ^ j) v) =
          ((toEnd k L (V ⧸ W) x * toEnd k L (V ⧸ W) y) ^ j) (LieSubmodule.Quotient.mk' W v) := by
      intro j
      induction j with
      | zero => intro v; simp
      | succ j ihj =>
        intro v
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ihj]
        simp
    apply LinearMap.ext
    intro v
    have hmem : ((toEnd k L V x * toEnd k L V y) ^ m) v ∈ W := by
      rw [← LieSubmodule.Quotient.mk_eq_zero, key, hm]
      simp
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, toEnd_apply_apply,
      toEnd_apply_apply, lie_eq_zero_of_mem_derived χ y hy _ hmem, lie_zero]
    rfl

open scoped TensorProduct in
theorem killingForm_eq_zero_of_isSolvable {K L : Type} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [IsSolvable L] (x y : L)
    (hy : y ∈ derivedSeries K L 1) : killingForm K L x y = 0 := by
  have hy' : (1 : AlgebraicClosure K) ⊗ₜ[K] y ∈
      derivedSeries (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L) 1 := by
    rw [derivedSeries_baseChange]
    exact Submodule.tmul_mem_baseChange_of_mem 1 hy
  have hnil := isNilpotent_toEnd_mul (k := AlgebraicClosure K) (L := AlgebraicClosure K ⊗[K] L)
    ((1 : AlgebraicClosure K) ⊗ₜ[K] x) ((1 : AlgebraicClosure K) ⊗ₜ[K] y) hy' _
    (AlgebraicClosure K ⊗[K] L) le_rfl
  have htr := (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  have h2 : algebraMap K (AlgebraicClosure K) (killingForm K L x y) = 0 := by
    rw [traceForm_apply_apply, ← LinearMap.trace_baseChange, LinearMap.baseChange_comp,
      ← toEnd_baseChange, ← toEnd_baseChange]
    exact htr
  exact (map_eq_zero (algebraMap K (AlgebraicClosure K))).mp h2

open OMA.S_mo_173667

lemma C_antisymm {K L ι : Type} [Field K] [LieRing L] [LieAlgebra K L]
    (T : Module.Basis ι K L) (i j k : ι) : C T i j k = - C T j i k := by
  unfold C
  rw [← lie_skew (T i) (T j), map_neg]
  rfl

lemma g_eq {K L ι : Type} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [Fintype ι] (T : Module.Basis ι K L) (j m : ι) :
    g T j m = killingForm K L (T j) (T m) := by
  classical
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace K T, LinearMap.toMatrix_comp T T T,
    Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, LinearMap.toMatrix_apply, LieAlgebra.ad_apply]
  unfold g
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [C_antisymm T b j a, C_antisymm T a m b]
  unfold C
  ring

lemma S_eq {K L ι : Type} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [Fintype ι] (T : Module.Basis ι K L) (i j m : ι) :
    S T i j m = killingForm K L ⁅T i, T j⁆ (T m) := by
  unfold S
  simp only [g_eq]
  conv_rhs => rw [← T.sum_repr ⁅T i, T j⁆]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

end OMA.Aux173667

theorem OMA.solution : type_of% @OMA.S_mo_173667.main := by
  intro K _ _ L _ _ _ _ ι _ T
  simp only [OMA.Aux173667.S_eq]
  constructor
  · intro h
    have h1 : ∀ i j z, killingForm K L ⁅T i, T j⁆ z = 0 := fun i j z =>
      LinearMap.congr_fun
        (T.ext (f₁ := killingForm K L ⁅T i, T j⁆) (f₂ := 0) (fun m => h i j m)) z
    have h2 : ∀ (i : ι) (b z : L), killingForm K L ⁅T i, b⁆ z = 0 := by
      intro i b z
      have := T.ext (f₁ := (killingForm K L) ∘ₗ (LieAlgebra.ad K L (T i))) (f₂ := 0)
        (fun j => by ext z; simpa using h1 i j z)
      simpa using LinearMap.congr_fun (LinearMap.congr_fun this b) z
    have h3 : ∀ a b z : L, killingForm K L ⁅a, b⁆ z = 0 := by
      intro a b z
      have := T.ext (f₁ := (killingForm K L) ∘ₗ (LieAlgebra.ad K L b)) (f₂ := 0)
        (fun j => by
          ext z
          have := h2 j b z
          rw [← lie_skew (T j) b, map_neg, LinearMap.neg_apply, neg_eq_zero] at this
          simpa using this)
      have h4 := LinearMap.congr_fun (LinearMap.congr_fun this a) z
      rw [← lie_skew a b, map_neg, LinearMap.neg_apply, neg_eq_zero]
      simpa using h4
    apply LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero (R := K)
    intro x y hy
    replace hy : y ∈ Submodule.span K {⁅u, v⁆ | (u : L) (v : L)} := by
      rw [← LieAlgebra.coe_derivedSeries_one_eq]; exact hy
    rw [LieModule.traceForm_comm]
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, b, rfl⟩ := hz
      exact h3 a b x
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
  · intro hsol i j m
    rw [LieModule.traceForm_comm]
    apply OMA.Aux173667.killingForm_eq_zero_of_isSolvable
    have hmem : ⁅T i, T j⁆ ∈ Submodule.span K {⁅u, v⁆ | (u : L) (v : L)} :=
      Submodule.subset_span ⟨_, _, rfl⟩
    rw [← LieAlgebra.coe_derivedSeries_one_eq] at hmem
    exact hmem
