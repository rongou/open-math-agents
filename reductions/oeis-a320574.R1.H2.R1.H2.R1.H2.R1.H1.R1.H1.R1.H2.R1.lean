import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @mathceo
namespace OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
def H1 : Prop :=
  ∀ p : Equiv.Perm (Fin 13), Fin.revPerm * p * Fin.revPerm = p → (min (p 0).val (p 0).rev.val ≤ 1) →
      ∃ x y : Fin 13, x ≠ y ∧
        (∀ i : Fin 13, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin 13) =>
          (Finset.univ.filter (fun p : Fin 13 × Fin 13 => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (p * Equiv.swap x y) \ colors p).card

def H2 : Prop :=
  ∀ p : Equiv.Perm (Fin 13), Fin.revPerm * p * Fin.revPerm = p → (2 ≤ min (p 0).val (p 0).rev.val ∧ min (p 0).val (p 0).rev.val ≤ 3) →
      ∃ x y : Fin 13, x ≠ y ∧
        (∀ i : Fin 13, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin 13) =>
          (Finset.univ.filter (fun p : Fin 13 × Fin 13 => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (p * Equiv.swap x y) \ colors p).card

def H3 : Prop :=
  ∀ p : Equiv.Perm (Fin 13), Fin.revPerm * p * Fin.revPerm = p → (4 ≤ min (p 0).val (p 0).rev.val) →
      ∃ x y : Fin 13, x ≠ y ∧
        (∀ i : Fin 13, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin 13) =>
          (Finset.univ.filter (fun p : Fin 13 × Fin 13 => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (p * Equiv.swap x y) \ colors p).card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro a b c n par lo hi p turn
  obtain ⟨k,hk⟩ := par
  have eq : n = 13 := by omega
  clear hk
  subst n
  by_cases first : min (p 0).val (p 0).rev.val ≤ 1
  · exact a p turn first
  by_cases second : min (p 0).val (p 0).rev.val ≤ 3
  · exact b p turn ⟨by omega,second⟩
  exact c p turn (by omega)

end OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
