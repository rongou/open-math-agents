import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @mathceo
namespace OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 6 ≤ n → n ≤ 11 → ∀ σ : Equiv.Perm (Fin n),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 12 ≤ n → n ≤ 13 → ∀ σ : Equiv.Perm (Fin n),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

theorem main : H1 → H2 → OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro low high n odd lo hi
  by_cases h : n ≤ 11
  · exact low n odd lo h
  exact high n odd (by omega) hi
end OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
