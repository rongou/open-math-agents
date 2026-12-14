import OMAStatements.S_mo_361809
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.RingTheory.TwoSidedIdeal.Lattice

open OMA.S_mo_361809
open scoped Matrix.Norms.L2Operator

namespace OMA.P_mo_361809

abbrev D := Fin 2 → ℂ
abbrev T := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def diag : D →⋆ₐ[ℂ] T where
  toAlgHom := Matrix.diagonalAlgHom ℂ
  map_star' x := by
    change Matrix.diagonal (star x) = (Matrix.diagonal x).conjTranspose
    exact (Matrix.diagonal_conjTranspose x).symm

def seq : ℕ → Type
  | 0 => D
  | _ + 1 => T

noncomputable instance seqCStar (n : ℕ) : CStarAlgebra (seq n) := by
  cases n
  · exact inferInstanceAs (CStarAlgebra D)
  · exact inferInstanceAs (CStarAlgebra T)

noncomputable def inc (n : ℕ) : seq n →⋆ₐ[ℂ] seq (n + 1) := by
  cases n
  · exact diag
  · exact StarAlgHom.id ℂ T

noncomputable def coc (n : ℕ) : seq n →⋆ₐ[ℂ] T := by
  cases n
  · exact diag
  · exact StarAlgHom.id ℂ T

theorem lim : IsCStarDirectLimit seq inc T coc := by
  constructor
  · intro n
    cases n <;> exact StarAlgHom.id_comp _
  · intro B _ ψ hψ
    have hh (n : ℕ) : ψ (n + 1) = ψ 1 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have h := hψ (n + 1)
        change (ψ (n + 1 + 1)).comp (StarAlgHom.id ℂ T) = ψ (n + 1) at h
        have h' : ψ (n+1+1) = ψ (n+1) := by
          with_unfolding_all exact StarAlgHom.ext (fun x => DFunLike.congr_fun h x)
        exact h'.trans ih
    refine ⟨ψ 1, ?_, ?_⟩
    · intro n
      cases n with
      | zero => exact hψ 0
      | succ n =>
        change (ψ 1).comp (StarAlgHom.id ℂ T) = ψ (n + 1)
        exact (StarAlgHom.comp_id (show T →⋆ₐ[ℂ] B from ψ 1)).trans (hh n).symm
    · intro Φ hΦ
      have h := hΦ 1
      change Φ.comp (StarAlgHom.id ℂ T) = ψ 1 at h
      simpa only [StarAlgHom.comp_id] using h

theorem primitiveT : IsPrimitiveIdeal (⊥ : TwoSidedIdeal T) := by
  classical
  refine ⟨D, inferInstance, inferInstance, ?_, ?_⟩
  · apply isSimpleModule_iff_toSpanSingleton_surjective.mpr
    refine ⟨inferInstance, ?_⟩
    intro x hx y
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    let a : T := Matrix.of (fun i k => if k = j then y i / x j else 0)
    refine ⟨a, ?_⟩
    change a • x = y
    ext i
    simp [Matrix.smul_eq_mulVec, Matrix.mulVec, dotProduct, a, Finset.sum_ite_eq', hj]
  · intro a
    rw [TwoSidedIdeal.mem_bot]
    constructor
    · rintro rfl m
      exact zero_smul T m
    · intro h
      exact Matrix.ext_iff_smul.mpr (fun v => (h v).trans (zero_smul T v).symm)

theorem notPrim (I : TwoSidedIdeal D) (hI : ∀ a ∈ I, a = 0) :
    ¬ IsPrimitiveIdeal I := by
  classical
  rintro ⟨M, _, _, hs, ha⟩
  letI : IsSimpleModule D M := hs
  let e : D := Pi.single 0 1
  let q : D := Pi.single 1 1
  have he : e ≠ 0 := by
    intro h
    have h' := congrFun h 0
    simpa [e] using h'
  have hq : q ≠ 0 := by
    intro h
    have h' := congrFun h 1
    simpa [q] using h'
  have heq : q * e = 0 := by
    ext i
    fin_cases i <;> simp [e, q, Pi.mul_apply]
  obtain ⟨m, hm⟩ : ∃ m : M, e • m ≠ 0 := by
    by_contra! h
    exact he (hI e ((ha e).mpr h))
  apply hq (hI q ((ha q).mpr ?_))
  intro x
  obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective D hm x
  change r • (e • m) = x at hr
  rw [← hr, ← mul_smul, ← mul_smul, mul_comm q r, mul_assoc, heq, mul_zero, zero_smul]

end OMA.P_mo_361809

open OMA.P_mo_361809

theorem OMA.solution : type_of% @OMA.S_mo_361809.main := by
  intro h
  obtain ⟨Iseq, hi, _, hall⟩ := h seq inc T coc lim ⊥
    (by rw [TwoSidedIdeal.coe_bot]; exact isClosed_singleton)
    primitiveT (by exact ⟨1, fun a => by simp⟩)
  have hz : ∀ a ∈ Iseq 0, a = 0 := by
    intro a ha
    have hh : coc 0 a ∈ closure (⋃ n, coc n '' (Iseq n : Set (seq n))) :=
      subset_closure (Set.mem_iUnion.mpr ⟨0, a, ha, rfl⟩)
    rw [← hall, TwoSidedIdeal.coe_bot, Set.mem_singleton_iff] at hh
    exact Matrix.diagonal_eq_zero.mp hh
  exact notPrim (Iseq 0) hz (hi 0).2.1
