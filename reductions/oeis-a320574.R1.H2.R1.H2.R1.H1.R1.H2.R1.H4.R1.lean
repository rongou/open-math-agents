import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @mathceo
namespace OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∀ n : ℕ, Even n → 5207 ≤ n → n ≤ 5699 → ∀ σ : Equiv.Perm (Fin n),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

def H2 : Prop :=
  ∀ n : ℕ, Even n → 5700 ≤ n → n ≤ 12820 → ∀ σ : Equiv.Perm (Fin n),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

def H3 : Prop :=
  ∀ n : ℕ, Even n → 12821 ≤ n → n ≤ 63813 → ∀ σ : Equiv.Perm (Fin n),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

def H4 : Prop :=
  ∀ n : ℕ, Even n → 63814 ≤ n → n ≤ 790000 → ∀ σ : Equiv.Perm (Fin n),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro s1 s2 s3 s4 n par lo hi
  by_cases h1 : n ≤ 5699
  · exact s1 n par (by omega) h1
  by_cases h2 : n ≤ 12820
  · exact s2 n par (by omega) h2
  by_cases h3 : n ≤ 63813
  · exact s3 n par (by omega) h3
  exact s4 n par (by omega) hi

end OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
