import OMAStatements.S_mo_91483
import Mathlib
-- Credit: @pankajarm

namespace OMA.X199w4B

def adjB : Fin 6 → Fin 6 → Bool := fun a b =>
  (a.val, b.val) ∈ [(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,4),(4,3),(2,5),(5,2),(3,5),(5,3)]

def G : SimpleGraph (Fin 6) where
  Adj a b := adjB a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩


set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem rigid_aux : ∀ a0 a1 : Fin 6, adjB a0 a1 = true → ∀ a2 : Fin 6, adjB a1 a2 = true → a2 ≠ a0 →
    ∀ a3 : Fin 6, adjB a2 a3 = true → a3 ≠ a1 → a3 ≠ a0 →
    ∀ a4 : Fin 6, adjB a3 a4 = true → a4 ≠ a2 → a4 ≠ a1 → a4 ≠ a0 →
    ∀ a5 : Fin 6, adjB a2 a5 = true → adjB a3 a5 = true → a5 ≠ a0 → a5 ≠ a1 → a5 ≠ a4 →
    a0 = 0 ∧ a1 = 1 ∧ a2 = 2 ∧ a3 = 3 ∧ a4 = 4 ∧ a5 = 5 := by
  decide

theorem rigid (φ : G ≃g G) : φ = SimpleGraph.Iso.refl := by
  have h : ∀ a b : Fin 6, G.Adj a b → G.Adj (φ a) (φ b) := fun a b h => φ.map_adj_iff.mpr h
  have ne : ∀ a b : Fin 6, a ≠ b → φ a ≠ φ b := fun a b h e => h (φ.injective e)
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := rigid_aux (φ 0) (φ 1) (h 0 1 (by rfl)) (φ 2)
    (h 1 2 (by rfl)) (ne 2 0 (by decide)) (φ 3) (h 2 3 (by rfl)) (ne 3 1 (by decide))
    (ne 3 0 (by decide)) (φ 4) (h 3 4 (by rfl)) (ne 4 2 (by decide)) (ne 4 1 (by decide))
    (ne 4 0 (by decide)) (φ 5) (h 2 5 (by rfl)) (h 3 5 (by rfl)) (ne 5 0 (by decide))
    (ne 5 1 (by decide)) (ne 5 4 (by decide))
  apply RelIso.ext
  intro x
  fin_cases x
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

end OMA.X199w4B

theorem OMA.solution : type_of% @OMA.S_mo_91483.main := ⟨OMA.X199w4B.G, OMA.X199w4B.rigid⟩
