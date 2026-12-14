import OMAStatements.S_mo_52516
import Mathlib.Analysis.SpecialFunctions.Complex.Log

theorem OMA.solution : type_of% @OMA.S_mo_52516.main := by
  let i : ℤ →+ ℂ :=
    { toFun := fun k => (2 * Real.pi * k : ℂ) * Complex.I
      map_zero' := by simp
      map_add' := fun a b => by push_cast; ring }
  let p : Multiplicative ℂ →* ℂˣ :=
    { toFun := fun z => Units.mk0 (Complex.exp (Multiplicative.toAdd z)) (Complex.exp_ne_zero _)
      map_one' := by
        ext
        simp
      map_mul' := fun x y => by
        ext
        simp [Complex.exp_add] }
  refine ⟨i, p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; rfl
  · intro z; rfl
  · intro a b hab
    have hpi : (2 * (Real.pi : ℂ)) * Complex.I ≠ 0 := by
      have h1 : (2 : ℂ) ≠ 0 := by norm_num
      have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero h1 h2) Complex.I_ne_zero
    have hmul : (2 * (Real.pi : ℂ) * Complex.I) * (a : ℂ) = (2 * (Real.pi : ℂ) * Complex.I) * (b : ℂ) := by
      have hab' : (2 * (Real.pi : ℂ) * (a : ℂ)) * Complex.I = (2 * (Real.pi : ℂ) * (b : ℂ)) * Complex.I := hab
      linear_combination hab'
    have hcast : (a : ℂ) = (b : ℂ) := mul_left_cancel₀ hpi hmul
    exact Int.cast_injective hcast
  · intro u
    refine ⟨Multiplicative.ofAdd (Complex.log (u : ℂ)), ?_⟩
    ext
    exact Complex.exp_log u.ne_zero
  · intro z
    constructor
    · intro hz
      have hexp : Complex.exp z = 1 := congrArg Units.val hz
      rw [Complex.exp_eq_one_iff] at hexp
      rcases hexp with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      change (2 * (Real.pi : ℂ) * (k : ℂ)) * Complex.I = z
      rw [hk]
      ring
    · rintro ⟨k, hk⟩
      ext
      change Complex.exp z = 1
      rw [← hk]
      rw [Complex.exp_eq_one_iff]
      refine ⟨k, ?_⟩
      change (2 * (Real.pi : ℂ) * (k : ℂ)) * Complex.I = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
      ring
  · rintro ⟨s, hs⟩
    let u : ℂˣ := -1
    have hu2 : u * u = 1 := by
      ext
      norm_num [u]
    have hs2 : s u * s u = 1 := by
      rw [← map_mul, hu2, map_one]
    have hadd : Multiplicative.toAdd (s u) + Multiplicative.toAdd (s u) = 0 := by
      have h := congrArg Multiplicative.toAdd hs2
      simpa using h
    have hzero : Multiplicative.toAdd (s u) = 0 := by
      have h2 : (2 : ℂ) * Multiplicative.toAdd (s u) = 0 := by
        linear_combination hadd
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hpsu : (p (s u) : ℂ) = 1 := by
      change Complex.exp (Multiplicative.toAdd (s u)) = 1
      rw [hzero, Complex.exp_zero]
    have hval : (p (s u) : ℂ) = -1 := by
      rw [hs u]
      rfl
    have hcontra : (1 : ℂ) = -1 := hpsu.symm.trans hval
    norm_num at hcontra
