import OMAStatements.S_mo_489837
import Mathlib
open OMA.S_mo_489837

theorem OMA.solution : type_of% @OMA.S_mo_489837.main := by
  classical
  intro A _ I _ X _ _ η h
  let e := η 1
  let ev : (X →ₗ[A] X) →ₗ[A] X := LinearMap.applyₗ e
  have j : Function.Injective ev := by
    intro f g he
    have t : g.comp η = f.comp η := LinearMap.ext_ring he.symm
    obtain ⟨k, _, w⟩ := h.2 X h.1 (f.comp η)
    exact (w f rfl).trans (w g t).symm
  have s : Function.Surjective ev := by
    intro x
    let g : A →ₗ[A] X := (LinearMap.id : A →ₗ[A] A).smulRight x
    obtain ⟨f, d, _⟩ := h.2 X h.1 g
    refine ⟨f, ?_⟩
    change f (η 1) = x
    simpa [g] using LinearMap.congr_fun d 1
  let m := (LinearEquiv.ofBijective ev ⟨j, s⟩).symm.toLinearMap
  have r (x : X) : m x e = x := (LinearEquiv.ofBijective ev ⟨j, s⟩).apply_symm_apply x
  have v : m e = LinearMap.id := j (r e)
  refine ⟨m, fun x => by change m e x = x; rw [v]; rfl, ?_, ?_⟩
  · intro x y
    have q : m x = m.flip x := by
      apply j
      change m x e = m e x
      rw [r, v]; rfl
    exact LinearMap.congr_fun q y
  · intro x y z
    have q : m (m x y) = (m x).comp (m y) := by
      apply j
      change m (m x y) e = m x (m y e)
      rw [r, r]
    exact LinearMap.congr_fun q z
