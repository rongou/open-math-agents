import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1

/-! Separate the tripartite triple expansions from the two larger palettes.
A tripartite base embeds into the complete rainbow base of its colouring. -/

open SimpleGraph Finset Filter
open scoped Classical Topology

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R2

/-- The complete tripartite triple system with three private witnesses per edge. -/
def H1 : Prop := ∀ (s : ℕ) (b : Fin s → Fin 3), ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    (extremalNumber n (SimpleGraph.fromRel (fun (a z : Fin s ⊕ ({e : Finset (Fin s) // e.card=3 ∧ ∃ i j k, b i=0 ∧ b j=1 ∧ b k=2 ∧ e={i,j,k}} × Fin 3)) =>
      ∃ i e k, a=Sum.inl i ∧ z=Sum.inr (e,k) ∧ i ∈ e.val)) : ℝ) ≤ (1+ε)*(1/2)*(n:ℝ)^(5/3:ℝ)

/-- The two palette templates whose triples admit no rainbow three-colouring. -/
def H2 : Prop := ∀ (s : ℕ) (c : (Fin s → Bool) ⊕ (Fin s → Fin s → Fin 3)),
    let P := fun e : Finset (Fin s) => e.card = 3 ∧ c.elim
      (fun (b : Fin s → Bool) => (∃ i ∈ e, b i = true) ∧ ∃ i ∈ e, b i = false)
      (fun (q : Fin s → Fin s → Fin 3) => ∃ i j k, i<j ∧ j<k ∧ e={i,j,k} ∧ q i j=0 ∧ q i k=1 ∧ q j k=2)
    (¬ ∃ b : Fin s → Fin 3, ∀ e, P e → ∃ i j k, b i=0 ∧ b j=1 ∧ b k=2 ∧ e={i,j,k}) →
    ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    (extremalNumber n (SimpleGraph.fromRel (fun (a z : Fin s ⊕ ({e : Finset (Fin s) // P e} × Fin 3)) =>
      ∃ i e k, a=Sum.inl i ∧ z=Sum.inr (e,k) ∧ i ∈ e.val)) : ℝ) ≤ (1+ε)*(1/2)*(n:ℝ)^(5/3:ℝ)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro part rest s c
  let P := fun e : Finset (Fin s) => e.card = 3 ∧ c.elim
      (fun (b : Fin s → Bool) => (∃ i ∈ e, b i = true) ∧ ∃ i ∈ e, b i = false)
      (fun (q : Fin s → Fin s → Fin 3) => ∃ i j k, i<j ∧ j<k ∧ e={i,j,k} ∧ q i j=0 ∧ q i k=1 ∧ q j k=2)
  by_cases h : ∃ b : Fin s → Fin 3, ∀ e, P e → ∃ i j k, b i=0 ∧ b j=1 ∧ b k=2 ∧ e={i,j,k}
  · obtain ⟨b,hb⟩ := h
    let Q := fun e : Finset (Fin s) => e.card=3 ∧ ∃ i j k, b i=0 ∧ b j=1 ∧ b k=2 ∧ e={i,j,k}
    have sub := E713Class.expansion_mono P Q (fun e he => ⟨he.1,hb e he⟩)
    intro ε he
    filter_upwards [part s b ε he] with n upper
    exact le_trans (Nat.cast_le.mpr (sub.extremalNumber_le)) upper
  · exact rest s c h

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R2
