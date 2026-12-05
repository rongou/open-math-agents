import OMAStatements.S_mo_422031
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422031.main := by
  classical
  intro h
  obtain ⟨g, hgdef⟩ : ∃ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2),
      (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) = !![1, 1; 0, 1] :=
    ⟨⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩, rfl⟩
  have hg : ∀ s ∈ OMA.S_mo_422031.Sk, g * s = s * g := by
    intro s hs
    obtain ⟨t, ht⟩ := hs
    have ht1 : t = 1 := (by decide : ∀ t : (ZMod 2)ˣ, t = 1) t
    have hs1 : s = 1 := by
      apply Subtype.ext
      rw [ht, ht1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_422031.diag]
    rw [hs1]; simp
  have hg' : g ∈ OMA.S_mo_422031.ZGSk := by
    rw [h]; exact hg
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset OMA.S_mo_422031.K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  have key := hg' (Units.mk0 x hx.1)
  have e := congrFun (congrFun key 0) 1
  rw [hgdef] at e
  simp [OMA.S_mo_422031.diag, Matrix.mul_apply, Fin.sum_univ_two] at e
  have hxx : x * x = 1 := by
    have := mul_inv_cancel₀ hx.1
    rwa [e] at this
  have h2 : x + x = 0 := CharTwo.add_self_eq_zero x
  have h3 : (1 : OMA.S_mo_422031.K) + 1 = 0 := CharTwo.add_self_eq_zero 1
  have hsq : (x + 1) * (x + 1) = 0 := by
    linear_combination hxx + h2 + h3
  have hx1 : x + 1 = 0 := by simpa using hsq
  have : x = 1 := by
    linear_combination hx1 - h3
  exact hx.2 this
