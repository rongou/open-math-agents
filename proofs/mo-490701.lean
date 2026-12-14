import OMAStatements.S_mo_490701
import Mathlib
open OMA.S_mo_490701

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490701.main) := by
  intro h
  let a := Real.sqrt 2
  have i : Irrational a := irrational_sqrt_two
  have j : DenseRange (fun n : ℤ => n • (a : Circle1)) := AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using i)
  let f : Circle1 → Quotient (leaves a) := fun y => Quotient.mk _ (0,y)
  have k : Continuous f := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)
  have l : f = fun _ => f 0 := by
    apply j.equalizer k continuous_const
    funext n
    apply Quotient.sound
    refine ⟨-(n : ℝ), ?_, ?_⟩
    · simp
    · change (0 : Circle1) = n • (a : Circle1) + ↑(a * -(n : ℝ))
      rw [← AddCircle.coe_zsmul, ← AddCircle.coe_add, zsmul_eq_mul]
      ring_nf
      simp
  obtain ⟨t, p, q⟩ := Quotient.exact (congrFun l (((1/2 : ℝ) : Circle1)))
  change (0 : Circle1) = 0 + ↑t at p
  change (0 : Circle1) = ↑(1/2 : ℝ) + ↑(a*t) at q
  rw [zero_add] at p
  rw [← AddCircle.coe_add] at q
  obtain ⟨n, u⟩ := (AddCircle.coe_eq_zero_iff _).mp p.symm
  obtain ⟨m, v⟩ := (AddCircle.coe_eq_zero_iff _).mp q.symm
  simp [zsmul_eq_mul] at u v
  subst t
  by_cases w : n = 0
  · subst n
    norm_num at v
    have : (2 : ℤ)*m = 1 := by exact_mod_cast (show (2 : ℝ)*m = 1 by linarith)
    omega
  · apply i
    refine ⟨((m : ℚ)-1/2)/n, ?_⟩
    push_cast
    apply (div_eq_iff (by exact_mod_cast w)).mpr
    linarith
