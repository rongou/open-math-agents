import OMAStatements.S_mo_491703
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_491703.main := by
  intro E _ _ _ hfd
  by_contra hcon
  push_neg at hcon
  classical
  let b := Module.Free.chooseBasis ℂ E
  have hinf : Infinite (Module.Free.ChooseBasisIndex ℂ E) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact hfd (Module.Finite.of_basis b)
  let e := Infinite.natEmbedding (Module.Free.ChooseBasisIndex ℂ E)
  let g : Module.Free.ChooseBasisIndex ℂ E → ℂ := fun i =>
    if h : ∃ n, e n = i then ((h.choose : ℂ) + 1) * ((‖b i‖ : ℝ) : ℂ) else 0
  let f : E →ₗ[ℂ] ℂ := b.constr ℂ g
  have hf : ∀ n : ℕ, f (b (e n)) = ((n : ℂ) + 1) * ((‖b (e n)‖ : ℝ) : ℂ) := by
    intro n
    have h : ∃ m, e m = e n := ⟨n, rfl⟩
    have hc : h.choose = n := e.injective h.choose_spec
    simp only [f, Module.Basis.constr_basis, g, dif_pos h, hc]
  let F : E →L[ℂ] ℂ := ⟨f, hcon f⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖F‖
  have h1 := F.le_opNorm (b (e n))
  have h2 : F (b (e n)) = f (b (e n)) := rfl
  rw [h2, hf n] at h1
  have h3 : ‖((n : ℂ) + 1) * ((‖b (e n)‖ : ℝ) : ℂ)‖ = ((n : ℝ) + 1) * ‖b (e n)‖ := by
    rw [norm_mul, Complex.norm_real, norm_norm]
    congr 1
    have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h3] at h1
  have hpos : 0 < ‖b (e n)‖ := norm_pos_iff.mpr (b.ne_zero _)
  have h4 := le_of_mul_le_mul_right h1 hpos
  linarith
