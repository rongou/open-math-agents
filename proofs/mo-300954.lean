import OMAStatements.S_mo_300954
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable

private lemma mulVec_pow_eig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (v : Fin n → ℂ)
    (hv : A.mulVec v = μ • v) :
    ∀ k : ℕ, (A ^ k).mulVec v = (μ ^ k) • v
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, mulVec_pow_eig A μ v hv k,
      smul_smul, pow_succ, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_300954.main := by
  intro n m A hm hAm
  have hsep : (Polynomial.X ^ m - (1 : Polynomial ℂ)).Separable := by
    have h1 : (Polynomial.X ^ m - Polynomial.C (1 : ℂ)).Separable :=
      Polynomial.separable_X_pow_sub_C (1 : ℂ) (Nat.cast_ne_zero.mpr hm.ne') one_ne_zero
    simpa only [map_one] using h1
  have hsq : Squarefree (Polynomial.X ^ m - (1 : Polynomial ℂ)) := hsep.squarefree
  refine ⟨?_, ?_, ?_⟩
  · intro μ v hv hAv
    have hpow := mulVec_pow_eig A μ v hAv m
    rw [hAm, Matrix.one_mulVec] at hpow
    have hμm : μ ^ m = 1 := by
      have hsub : (μ ^ m - 1) • v = 0 := by
        rw [sub_smul, one_smul, ← hpow, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)
    refine ⟨hμm, ?_⟩
    have hnorm : ‖μ‖ ^ m = 1 := by
      rw [← norm_pow, hμm, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg μ) hm.ne').mp hnorm
  · have hdvd : minpoly ℂ A ∣ Polynomial.X ^ m - 1 := by
      apply minpoly.dvd
      simp [hAm]
    exact ⟨hdvd, hsq.squarefree_of_dvd hdvd⟩
  · have haeval : Polynomial.aeval (A.toLin' : Module.End ℂ (Fin n → ℂ))
        (Polynomial.X ^ m - (1 : Polynomial ℂ)) = 0 := by
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, ← Matrix.toLin'_pow, hAm,
        Matrix.toLin'_one]
      exact sub_self 1
    have hss : Module.End.IsSemisimple (A.toLin' : Module.End ℂ (Fin n → ℂ)) :=
      Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq haeval
    exact hss.iSup_eigenspace_eq_top
