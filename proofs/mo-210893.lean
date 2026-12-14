import OMAStatements.S_mo_210893
import Mathlib
open OMA.S_mo_210893 Real

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_210893.main) := by
  intro h
  have hb : ∀ x u v, B (A sin x u) v + B u (A sin x v) = 0 := by
    intro x u v
    simp only [B, A]
    ring
  have hh : ∀ x u v, H (A sin x u) v = H u (A sin x v) := by
    intro x u v
    unfold H B cartan A
    generalize sin x = r
    simp [star_mul'] <;> ring
  let u : ℝ → V := fun _ => (1,0)
  have hz := h sin ⟨contDiff_sin, sin_periodic⟩ hb hh u ⟨contDiff_const, fun _ => rfl⟩ 0
  have hd : HasDerivAt (fun t => (sin t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_sin (0 : ℝ)).ofReal_comp
  have hp : HasDerivAt (fun t => A sin t (u t)) ((1,0) : V) 0 := by
    simpa [A,u] using hd.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  rw [mixed, hp.deriv] at hz
  have hf := congrArg Prod.fst hz
  norm_num [A] at hf
