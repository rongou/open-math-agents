import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3_H1_R1

-- Terminal vertices have no smaller support prime dividing their shift.
def H1 : Prop :=
  ∃ B : ℕ, ∀ a : ℕ, ∀ P : Finset ℕ,
    ((a.Prime ∧ 269 ≤ a) ∨
      (a % 16 = 8 ∧ ((a/8).Prime ∨ ∃ r : ℕ, r.Prime ∧ a/8 = r^2)) ∨
      (a = 2^(a.factorization 2) ∧ 20 ≤ a.factorization 2)) →
    14 ≤ a →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    (2^a+1)*2^15*(∏ p ∈ P, (p+1)) = 2^(a+1)*19683*(∏ p ∈ P, p) →
    (2^a+1)*(∏ p ∈ P, ordCompl[2](p+1)) = 19683*(∏ p ∈ P, p) →
    (P.filter (fun p => ∀ q ∈ P, q < p → ¬ q ∣ p+1)).card ≤ B

def H2 : Prop :=
  ∃ D : ℕ, ∀ a : ℕ, ∀ P : Finset ℕ,
    ((a.Prime ∧ 269 ≤ a) ∨
      (a % 16 = 8 ∧ ((a/8).Prime ∨ ∃ r : ℕ, r.Prime ∧ a/8 = r^2)) ∨
      (a = 2^(a.factorization 2) ∧ 20 ≤ a.factorization 2)) →
    14 ≤ a →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    (2^a+1)*2^15*(∏ p ∈ P, (p+1)) = 2^(a+1)*19683*(∏ p ∈ P, p) →
    (2^a+1)*(∏ p ∈ P, ordCompl[2](p+1)) = 19683*(∏ p ∈ P, p) →
    ∀ L : List ℕ, (∀ p ∈ L, p ∈ P) →
      L.IsChain (fun p q => q < p ∧ q ∣ p+1) → L.length ≤ D

-- A descending forest is covered by one root-to-terminal path per terminal.
def H3 : Prop :=
  ∀ (P : Finset ℕ) (D : ℕ),
    (∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q < p → q < r → q ∣ p+1 → q ∣ r+1 → p = r) →
    (∀ L : List ℕ, (∀ p ∈ L, p ∈ P) →
      L.IsChain (fun p q => q < p ∧ q ∣ p+1) → L.length ≤ D) →
    P.card ≤ (P.filter (fun p => ∀ q ∈ P, q < p → ¬ q ∣ p+1)).card * D

def H4 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    (2^a+1)*(∏ p ∈ P, ordCompl[2](p+1)) = 19683*(∏ p ∈ P, p) →
    ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q < p → q < r → q ∣ p+1 → q ∣ r+1 → p = r

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3.H1 := by
  rintro ⟨B, terminals⟩ ⟨D, depth⟩ forest unique
  refine ⟨B * D, ?_⟩
  intro a P shape low good full stripped
  exact (forest P D (unique a P good stripped) (depth a P shape low good full stripped)).trans
    (Nat.mul_le_mul_right D (terminals a P shape low good full stripped))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3_H1_R1
