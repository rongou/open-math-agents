import OMAStatements.S_mo_366376
import Mathlib

namespace OMA.P366

theorem mem_row (I : LowerSet (Fin 2)) (x : Fin 2) :
    x ∈ OMA.S_mo_366376.row I ↔
      ∃ y : Fin 2, (y ∉ I ∧ ∀ z : Fin 2, z ∉ I → z ≤ y → y ≤ z) ∧ x ≤ y := by
  unfold OMA.S_mo_366376.row
  rw [mem_lowerClosure]
  rfl

theorem mem_star (a b : LowerSet (Fin 2)) (x : Fin 2) :
    x ∈ OMA.S_mo_366376.star a b ↔ (x ∈ a ∨ x ∈ b) ∧ ∃ y : Fin 2, ((¬ (y ∈ a ∧ y ∈ b)) ∧
      ∀ z : Fin 2, ¬ (z ∈ a ∧ z ∈ b) → z ≤ y → y ≤ z) ∧ x ≤ y := by
  unfold OMA.S_mo_366376.star
  exact and_congr Iff.rfl (mem_row _ x)

theorem mtop (x : Fin 2) : x ∈ (⊤ : LowerSet (Fin 2)) ↔ True := iff_of_true trivial trivial
theorem mbot (x : Fin 2) : x ∈ (⊥ : LowerSet (Fin 2)) ↔ False := iff_of_false (fun h => h) id

theorem low (a : LowerSet (Fin 2)) : (1 : Fin 2) ∈ a → (0 : Fin 2) ∈ a :=
  fun h => a.lower (by decide) h

end OMA.P366

theorem OMA.solution : type_of% @OMA.S_mo_366376.main := by
  refine ⟨fun h => ?_, fun ⟨e, he⟩ => ?_⟩
  · have := h (LowerSet.Iic 0) ⊤ ⊤
    have h0 := congrArg (fun s : LowerSet (Fin 2) => (0 : Fin 2) ∈ s) this
    simp only [OMA.P366.mem_star, LowerSet.mem_Iic_iff, OMA.P366.mtop, Fin.exists_fin_two,
      Fin.forall_fin_two, eq_iff_iff] at h0
    simp at h0
  · have h1 := congrArg (fun s : LowerSet (Fin 2) => (1 : Fin 2) ∈ s) (he ⊤)
    have h0 := congrArg (fun s : LowerSet (Fin 2) => (0 : Fin 2) ∈ s) (he ⊥)
    have hl := OMA.P366.low e
    simp only [OMA.P366.mem_star, OMA.P366.mtop, OMA.P366.mbot, Fin.exists_fin_two,
      Fin.forall_fin_two, eq_iff_iff] at h1 h0
    by_cases p : (0 : Fin 2) ∈ e <;> by_cases q : (1 : Fin 2) ∈ e <;> simp_all
