import OMAStatements.S_mo_300829
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_300829.main := by
  intro P hP hmem
  open OMA.S_mo_300829 MvPolynomial in
  let v : Fin 5 → ℂ := ![1, 1, -2, 1/3, 8/3]
  have hI : ∀ f ∈ Iq, eval v f = 0 := by
    intro f hf
    have : Iq ≤ RingHom.ker (eval v) := by
      rw [Iq, Ideal.span_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl <;> simp [v] <;> norm_num
    exact this hf
  have hs : ∀ f : MvPolynomial (Fin 5) ℂ, eval v (s1 f) = eval v f := by
    intro f
    simp only [s1, eval_rename]
    have : v ∘ ⇑(Equiv.swap (0 : Fin 5) 1) = v := by
      funext i
      fin_cases i <;> simp [v, Equiv.swap_apply_def]
    rw [this]
  have h1 := hI _ hmem
  have h2 := hI _ hP
  rw [map_add, hs] at h1
  rw [map_sub] at h2
  have h3 : eval v Sq = 4/3 := by simp [Sq, v]; norm_num
  have h4 : (MvPolynomial.eval v) P = 0 := by
    have : (2 : ℂ) * (MvPolynomial.eval v) P = 0 := by rw [two_mul]; exact h1
    simpa using this
  rw [h4, h3] at h2
  norm_num at h2
