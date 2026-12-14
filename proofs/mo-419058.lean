import OMAStatements.S_mo_419058
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Data.Complex.Basic

open Polynomial OMA.S_mo_419058

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419058.main) := by
  intro h
  obtain ⟨e⟩ := h ℂ
  let R := Polynomial (Polynomial ℂ)
  let g : originIdeal ℂ := e 1
  have hXmem : (C X : R) ∈ originIdeal ℂ := by
    change ((C X : R).eval 0).eval 0 = 0
    simp
  have hYmem : (X : R) ∈ originIdeal ℂ := by
    change ((X : R).eval 0).eval 0 = 0
    simp
  let a : R := e.symm ⟨C X, hXmem⟩
  let b : R := e.symm ⟨X, hYmem⟩
  have hag : a * g.1 = C X := by
    have h1 : e a = ⟨C X, hXmem⟩ := e.apply_symm_apply ⟨C X, hXmem⟩
    have h2 : e a = a • e 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    have h3 : (a • g).1 = C X := by
      rw [← h2, h1]
    exact h3
  have hbg : b * g.1 = X := by
    have h1 : e b = ⟨X, hYmem⟩ := e.apply_symm_apply ⟨X, hYmem⟩
    have h2 : e b = b • e 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    have h3 : (b • g).1 = X := by
      rw [← h2, h1]
    exact h3
  have hCX_ne : (C X : R) ≠ 0 := by
    intro h0
    have := congrArg (fun p : R => p.coeff 0) h0
    simp at this
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hag
    exact hCX_ne hag.symm
  have hg_ne : g.1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hag
    exact hCX_ne hag.symm
  have hdeg : g.1.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul ha_ne hg_ne
    rw [hag, Polynomial.natDegree_C] at hmul
    omega
  have hg_eq : g.1 = C (g.1.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  let ev0 : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom 0
  have hmap_g : Polynomial.map ev0 g.1 = 0 := by
    rw [hg_eq, Polynomial.map_C]
    have hg0 : ev0 (g.1.coeff 0) = 0 := by
      change (g.1.coeff 0).eval 0 = 0
      have hg2 : (g.1.eval 0).eval 0 = 0 := g.2
      rw [hg_eq, Polynomial.eval_C] at hg2
      exact hg2
    rw [hg0, map_zero]
  have hmap_bg : Polynomial.map ev0 (b * g.1) = Polynomial.map ev0 (X : R) :=
    congrArg (Polynomial.map ev0) hbg
  rw [Polynomial.map_mul, hmap_g, mul_zero, Polynomial.map_X] at hmap_bg
  exact Polynomial.X_ne_zero hmap_bg.symm
