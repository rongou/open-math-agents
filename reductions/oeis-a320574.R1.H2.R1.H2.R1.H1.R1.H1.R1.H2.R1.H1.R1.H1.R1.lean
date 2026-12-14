import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Credit: @mathceo
namespace OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
def H1 : Prop :=
  ∀ p : Equiv.Perm (Fin 14), Fin.revPerm * p * Fin.revPerm = p → (min (min (p 0).val (p 0).rev.val) (min (p.symm 0).val (p.symm 0).rev.val) ≤ 1) →
      ∃ x y : Fin 14, x ≠ y ∧
        (∀ i : Fin 14, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin 14) =>
          (Finset.univ.filter (fun p : Fin 14 × Fin 14 => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (p * Equiv.swap x y) \ colors p).card

def H2 : Prop :=
  ∀ p : Equiv.Perm (Fin 14), Fin.revPerm * p * Fin.revPerm = p → (2 ≤ min (min (p 0).val (p 0).rev.val) (min (p.symm 0).val (p.symm 0).rev.val) ∧ min (min (p 0).val (p 0).rev.val) (min (p.symm 0).val (p.symm 0).rev.val) ≤ 3) →
      ∃ x y : Fin 14, x ≠ y ∧
        (∀ i : Fin 14, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin 14) =>
          (Finset.univ.filter (fun p : Fin 14 × Fin 14 => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (p * Equiv.swap x y) \ colors p).card

def H3 : Prop :=
  ∀ p : Equiv.Perm (Fin 14), Fin.revPerm * p * Fin.revPerm = p → (4 ≤ min (min (p 0).val (p 0).rev.val) (min (p.symm 0).val (p.symm 0).rev.val) ∧ min (min (p 0).val (p 0).rev.val) (min (p.symm 0).val (p.symm 0).rev.val) ≤ 5) →
      ∃ x y : Fin 14, x ≠ y ∧
        (∀ i : Fin 14, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin 14) =>
          (Finset.univ.filter (fun p : Fin 14 × Fin 14 => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (p * Equiv.swap x y) \ colors p).card

def H4 : Prop :=
  ∀ p : Equiv.Perm (Fin 14), Fin.revPerm * p * Fin.revPerm = p → (6 ≤ min (min (p 0).val (p 0).rev.val) (min (p.symm 0).val (p.symm 0).rev.val)) →
      ∃ x y : Fin 14, x ≠ y ∧
        (∀ i : Fin 14, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin 14) =>
          (Finset.univ.filter (fun p : Fin 14 × Fin 14 => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (p * Equiv.swap x y) \ colors p).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro b1 b2 b3 b4 n par lo hi p turn
  obtain ⟨k,hk⟩ := par
  have eq : n = 14 := by omega
  clear hk
  subst n
  by_cases h1 : min (min (p 0).val (p 0).rev.val) (min (p.symm 0).val (p.symm 0).rev.val) ≤ 1
  · exact b1 p turn h1
  by_cases h3 : min (min (p 0).val (p 0).rev.val) (min (p.symm 0).val (p.symm 0).rev.val) ≤ 3
  · exact b2 p turn ⟨by omega,h3⟩
  by_cases h5 : min (min (p 0).val (p 0).rev.val) (min (p.symm 0).val (p.symm 0).rev.val) ≤ 5
  · exact b3 p turn ⟨by omega,h5⟩
  exact b4 p turn (by omega)

end OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
