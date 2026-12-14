import OMAStatements.S_mo_422031
import Mathlib

open OMA.S_mo_422031 in
theorem OMA.mo422031_units : ∀ u : (ZMod 2)ˣ, u = 1 := by decide

open OMA.S_mo_422031 in
theorem OMA.solution : type_of% @OMA.S_mo_422031.main := by
  intro h
  classical
  let g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) :=
    ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two_of]; decide⟩
  have hR : g ∈ {g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) | ∀ s ∈ Sk, g * s = s * g} := by
    intro s hs
    obtain ⟨t, ht⟩ := hs
    have ht1 : t = 1 := OMA.mo422031_units t
    subst ht1
    have hs1 : s = 1 := by
      apply Subtype.ext
      rw [ht]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diag]
    rw [hs1, mul_one, one_mul]
  have hZ : g ∈ ZGSk := by rw [h]; exact hR
  obtain ⟨t0, ht0⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht0
  obtain ⟨h0, h1⟩ := ht0
  have hE := congrFun (congrFun (hZ (Units.mk0 t0 h0)) 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, diag, g] at hE
  have h2 : (2 : K) = 0 := by
    have := CharP.cast_eq_zero K 2
    exact_mod_cast this
  have hsq : t0 * t0 = 1 := by
    have := mul_inv_cancel₀ h0
    rw [hE] at this
    exact this
  have : (t0 - 1) * (t0 - 1) = 0 := by
    have e : (t0 - 1) * (t0 - 1) = t0 * t0 + 1 - 2 * t0 := by ring
    rw [e, hsq, h2]
    have e2 : (1 : K) + 1 = 2 := by norm_num
    rw [e2, h2]
    ring
  rcases mul_self_eq_zero.mp this with h3
  exact h1 (sub_eq_zero.mp h3)
