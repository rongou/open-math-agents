import OMAStatements.S_mo_209737
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_209737 Matrix

namespace OMA.P_mo_209737

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

theorem necessary (E : EllipticPairing F V) {v f : V} (hv : E.LStar v = 0)
    (hf : ∃ u, E.L u = f) : E.pair f v = 0 := by
  obtain ⟨u, rfl⟩ := hf
  have hz : E.pair u (0 : V) = 0 := by
    simpa using E.pair_smul_right 0 u (0 : V)
  rw [E.adjoint, hv, hz]

theorem same_image (E : EllipticPairing F V) (u v : V) :
    E.L u = E.L v ↔ ∃ c : F, u = v + c • E.one := by
  have ho : E.L E.one = 0 := (E.ker_L _).2 ⟨1, by simp⟩
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (E.ker_L (u - v)).1 (by simp [map_sub, h])
    exact ⟨c, by rw [← hc]; abel⟩
  · rintro ⟨c, rfl⟩
    simp [ho]

theorem centered (E : EllipticPairing F V) {ρ f : V} (hρ : E.pair E.one ρ = 1)
    (hf : ∃ u, E.L u = f) : ∃! v, E.L v = f ∧ E.pair v ρ = 0 := by
  obtain ⟨u, hu⟩ := hf
  let v := u + (-E.pair u ρ) • E.one
  have hv : E.L v = f := ((same_image E v u).2 ⟨_, rfl⟩).trans hu
  have hp : E.pair v ρ = 0 := by
    dsimp only [v]
    rw [E.pair_add_left, E.pair_smul_left, hρ, mul_one, add_neg_cancel]
  refine ⟨v, ⟨hv, hp⟩, ?_⟩
  intro w hw
  obtain ⟨c, hc⟩ := (same_image E w v).1 (hw.1.trans hv.symm)
  have hzero := hw.2
  rw [hc, E.pair_add_left, E.pair_smul_left, hp, hρ, mul_one, zero_add] at hzero
  simpa [hzero] using hc

theorem finite_case {F : Type} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (ρ : Fin n → F) (hA : ∀ u, A.mulVec u = 0 ↔ ∃ c : F, u = fun _ => c)
    (ht : A.transpose.mulVec ρ = 0) (hs : (∑ i, ρ i) = 1) :
    (∀ ψ, A.transpose.mulVec ψ = 0 ↔ ∃ c : F, ψ = c • ρ) ∧
    (∀ f, (∃ u, A.mulVec u = f) ↔ ∑ i, f i * ρ i = 0) ∧
    (∀ f, ∑ i, f i * ρ i = 0 → ∃! u, A.mulVec u = f ∧ ∑ i, u i * ρ i = 0) := by
  classical
  let e : Fin n → F := fun _ => 1
  have hec (c : F) : c • e = fun _ => c := by
    funext i
    simp [e, Pi.smul_apply, smul_eq_mul]
  let E : EllipticPairing F (Fin n → F) :=
    { pair := dotProduct
      pair_add_left := add_dotProduct
      pair_smul_left := smul_dotProduct
      pair_add_right := dotProduct_add
      pair_smul_right := dotProduct_smul
      L := A.mulVecLin
      LStar := A.transpose.mulVecLin
      adjoint := fun u v => by
        change A.mulVec u ⬝ᵥ v = u ⬝ᵥ A.transpose.mulVec v
        rw [dotProduct_comm (A.mulVec u) v, dotProduct_mulVec, ← vecMul_transpose,
          transpose_transpose, dotProduct_comm]
      one := e
      ker_L := fun u => by
        change A.mulVec u = 0 ↔ _
        simpa [hec] using hA u }
  have he : e ⬝ᵥ ρ = 1 := by simpa [dotProduct, e] using hs
  have he0 : e ≠ 0 := by
    intro h
    simpa [h] using he
  have hρ0 : ρ ≠ 0 := by
    intro h
    simpa [h] using he
  have hk : LinearMap.ker A.mulVecLin = Submodule.span F {e} := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    change A.mulVec x = 0 ↔ ∃ c : F, c • e = x
    simpa [hec, eq_comm] using hA x
  have hdim := A.mulVecLin.finrank_range_add_finrank_ker
  rw [hk, finrank_span_singleton he0] at hdim
  have htr := A.transpose.mulVecLin.finrank_range_add_finrank_ker
  change A.transpose.rank + _ = _ at htr
  rw [Matrix.rank_transpose] at htr
  have hkt : LinearMap.ker A.transpose.mulVecLin = Submodule.span F {ρ} := by
    symm
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ht)
    · rw [finrank_span_singleton hρ0]
      change A.rank + 1 = _ at hdim
      omega
  let p : (Fin n → F) →ₗ[F] F :=
    { toFun := fun u => u ⬝ᵥ ρ
      map_add' := fun _ _ => add_dotProduct _ _ _
      map_smul' := fun _ _ => smul_dotProduct _ _ _ }
  have hp : Function.Surjective p := by
    intro c
    exact ⟨c • e, by change (c • e) ⬝ᵥ ρ = c; rw [smul_dotProduct, he, smul_eq_mul, mul_one]⟩
  have hpd := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hp, finrank_top, Module.finrank_self] at hpd
  have hr : LinearMap.range A.mulVecLin = LinearMap.ker p := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro x ⟨u, rfl⟩
      exact necessary E ht ⟨u, rfl⟩
    · omega
  have solve (f : Fin n → F) : (∃ u, A.mulVec u = f) ↔ ∑ i, f i * ρ i = 0 := by
    change f ∈ LinearMap.range A.mulVecLin ↔ _
    rw [hr, LinearMap.mem_ker]
    rfl
  refine ⟨fun ψ => ?_, solve, fun f hf => centered E he ((solve f).2 hf)⟩
  change ψ ∈ LinearMap.ker A.transpose.mulVecLin ↔ _
  rw [hkt, Submodule.mem_span_singleton]
  simp only [eq_comm]

theorem example_kernel (u : Fin 3 → ℚ) :
    nonDivMatrix.mulVec u = 0 ↔ ∃ c : ℚ, u = fun _ => c := by
  constructor
  · intro h
    have h0 := congrFun h (0 : Fin 3)
    have h1 := congrFun h (1 : Fin 3)
    norm_num [nonDivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at h0 h1
    refine ⟨u 0, ?_⟩
    funext i
    have h10 : u 1 = u 0 := by linarith
    have h20 : u 2 = u 0 := by linarith
    fin_cases i
    · rfl
    · exact h10
    · exact h20
  · rintro ⟨c, rfl⟩
    funext i
    fin_cases i <;> norm_num [nonDivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> ring

end OMA.P_mo_209737

open OMA.P_mo_209737

theorem OMA.solution : type_of% @OMA.S_mo_209737.main := by
  refine ⟨?_, finite_case, ?_⟩
  · intro F V _ _ _ E ρ hρ hs
    exact ⟨fun _ => necessary E hρ, same_image E, fun _ => centered E hs,
      fun h _ => necessary E h⟩
  have ht : nonDivMatrix.transpose.mulVec nonDivDensity = 0 := by
    funext i
    fin_cases i <;> norm_num [nonDivMatrix, nonDivDensity, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  have hs : (∑ i, nonDivDensity i) = 1 := by
    norm_num [nonDivDensity, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  have solve := (finite_case nonDivMatrix nonDivDensity example_kernel ht hs).2.1
  refine ⟨example_kernel, ht, ?_, hs, ⟨![1, 0, -1], ?_, ?_⟩, ⟨![2, 0, -1], ?_, ?_⟩⟩
  · intro i
    fin_cases i <;> norm_num [nonDivDensity]
  · norm_num [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · rw [solve]
    norm_num [nonDivDensity, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · rw [solve]
    norm_num [nonDivDensity, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
