-- Credit: @MBimrose
import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H1_R1

/-! Closed leaf H3 of reduction R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H1_R1:
a five-point packet argument on the labels 5,6,7,8,9 (packet axiom only). -/

namespace Erdos107Leaf

def Packet (g : Fin 16 → Fin 16 → Fin 16 → Bool) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem five_point_core (g : Fin 16 → Fin 16 → Fin 16 → Bool) (hp : Packet g)
    (h567 : g 5 6 7 = true) (h568 : g 5 6 8 = false) (_h678 : g 6 7 8 = false)
    (h569 : g 5 6 9 = true) (h789 : g 7 8 9 = false) : False := by
  have h578 : g 5 7 8 = false := by
    have f := hp 5 6 7 8 (by decide) (by decide) (by decide)
    rcases f with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · rw [h567, h568] at e; exact absurd e (by decide)
    · rw [h567, h568] at e; exact absurd e (by decide)
    · rw [h568] at e; exact e.symm
  have h589 : g 5 8 9 = true := by
    have f := hp 5 6 8 9 (by decide) (by decide) (by decide)
    rcases f with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · rw [h568, h569] at e; exact absurd e (by decide)
    · rw [h568, h569] at e; exact absurd e (by decide)
    · rw [h569] at e; exact e.symm
  have f := hp 5 7 8 9 (by decide) (by decide) (by decide)
  rcases f with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [h578] at e1
    rw [← e1, h589] at e2
    exact absurd e2 (by decide)
  · rw [h589, h789] at e2
    exact absurd e2 (by decide)
  · rw [h589, h789] at e2
    exact absurd e2 (by decide)

end Erdos107Leaf

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H1_R1.H3 := by
  intro g hp _ _ _ _ _ h567 h678 h789 _ h569 _ h568
  exact Erdos107Leaf.five_point_core g (by simpa [Erdos107Leaf.Packet] using hp) h567 h568 h678 h569 h789
