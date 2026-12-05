import OMAStatements.S_mo_495297
import Mathlib

open Polynomial OMA.S_mo_495297

lemma mo495297_hev (z : ℂ) : (pc (X ^ 2 : ℚ[X])).eval z = z ^ 2 := by simp [pc]

lemma mo495297_hder (z : ℂ) : (derivative (pc (X ^ 2 : ℚ[X]))).eval z = 2 * z := by
  simp [pc]
  left; norm_num

lemma mo495297_hneg (z : ℂ) (hz : (pc (X ^ 2 : ℚ[X])).eval z = 1) :
    (pc (X ^ 2 : ℚ[X])).eval (-z) = 1 := by
  rw [mo495297_hev] at hz ⊢
  simpa using hz

lemma mo495297_crit (w : ℂ) (hw : w ≠ 0) : w ∉ critVal (X ^ 2 : ℚ[X]) := by
  rintro ⟨z, h1, h2⟩
  rw [mo495297_hder] at h1
  rw [mo495297_hev] at h2
  have hz : z = 0 := by simpa using h1
  subst hz
  exact hw (by rw [← h2]; simp)

lemma mo495297_key : ∃ σ : Equiv.Perm (Fiber (X ^ 2 : ℚ[X]) 1),
    IsMonodromy (X ^ 2 : ℚ[X]) 1 σ ∧ ∀ z, (σ z).1 = -z.1 := by
  refine ⟨⟨fun z => ⟨-z.1, mo495297_hneg _ z.2⟩, fun z => ⟨-z.1, mo495297_hneg _ z.2⟩,
    fun z => Subtype.ext (neg_neg _), fun z => Subtype.ext (neg_neg _)⟩, ?_, fun z => rfl⟩
  refine ⟨{ toFun := fun t => Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ))
            continuous_toFun := by fun_prop
            source' := by simp
            target' := by simp }, ?_, ?_⟩
  · intro t
    exact mo495297_crit _ (Complex.exp_ne_zero _)
  · intro z
    have hz : z.1 ^ 2 = 1 := by
      have := z.2
      rwa [mo495297_hev] at this
    refine ⟨{ toFun := fun t => z.1 * Complex.exp (Real.pi * Complex.I * ((t : ℝ) : ℂ))
              continuous_toFun := by fun_prop
              source' := by simp
              target' := by simp }, ?_⟩
    intro t
    show (pc (X ^ 2 : ℚ[X])).eval (z.1 * Complex.exp (Real.pi * Complex.I * ((t : ℝ) : ℂ)))
      = Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ))
    rw [mo495297_hev, mul_pow, hz, one_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495297.main) := by
  intro h
  obtain ⟨σ, hσ, h1⟩ := mo495297_key
  obtain ⟨e⟩ := h (X ^ 2) (by simp) 1 (mo495297_crit 1 one_ne_zero)
  have hsub : Subsingleton (monodromyGroup (X ^ 2 : ℚ[X]) 1) := e.toEquiv.subsingleton
  have hmem : σ ∈ monodromyGroup (X ^ 2 : ℚ[X]) 1 := Subgroup.subset_closure hσ
  have h2 : (⟨σ, hmem⟩ : monodromyGroup (X ^ 2 : ℚ[X]) 1) = 1 := Subsingleton.elim _ _
  have h3 : σ = 1 := congrArg Subtype.val h2
  have h4 := h1 ⟨1, by rw [mo495297_hev]; simp⟩
  rw [h3] at h4
  have h5 : (1 : ℂ) = -1 := h4
  norm_num at h5
