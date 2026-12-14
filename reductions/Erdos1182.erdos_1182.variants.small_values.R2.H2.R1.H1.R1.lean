import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1

/-! One template per step: the four universal-containment statements of step H1 (orders 7 and 8), so that each
vertex-extension certificate is checked on its own. -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1
open SimpleGraph

/-- Universal containment for the order-7 template with mask 8757838336. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 13), C.CliqueFree 3 →
    let G : SimpleGraph (Fin 7) :=
      { Adj := fun i j => i ≠ j ∧ (8757838336 : ℕ).testBit ((min i j).val*7+(max i j).val) = false
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ

/-- Universal containment for the order-7 template with mask 33688088. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 13), C.CliqueFree 3 →
    let G : SimpleGraph (Fin 7) :=
      { Adj := fun i j => i ≠ j ∧ (33688088 : ℕ).testBit ((min i j).val*7+(max i j).val) = false
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ

/-- Universal containment for the order-8 template with mask 36169948434793600. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 15), C.CliqueFree 3 →
    let G : SimpleGraph (Fin 8) :=
      { Adj := fun i j => i ≠ j ∧ (36169948434793600 : ℕ).testBit ((min i j).val*8+(max i j).val) = false
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ

/-- Universal containment for the order-8 template with mask 70781333153792. -/
def H4 : Prop :=
  ∀ C : SimpleGraph (Fin 15), C.CliqueFree 3 →
    let G : SimpleGraph (Fin 8) :=
      { Adj := fun i j => i ≠ j ∧ (70781333153792 : ℕ).testBit ((min i j).val*8+(max i j).val) = false
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · intro m hm C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact h1 C hC
    · exact h2 C hC
  · intro m hm C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact h3 C hC
    · exact h4 C hC

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1
