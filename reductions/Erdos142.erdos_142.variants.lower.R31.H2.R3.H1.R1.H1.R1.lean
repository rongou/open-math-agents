import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H1_R1_H1_R1

/- Binary line-free families are antichains in the Boolean lattice. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ A : Finset (Fin n → Fin 2),
    δ * (2 : ℝ) ^ n ≤ A.card →
    ∃ (S : Finset (Fin n)) (w : Fin n → Fin 2), S.Nonempty ∧
      ∀ a : Fin 2, (fun i => if i ∈ S then a else w i) ∈ A

/- Alphabet induction via a uniform density increment. The input dimension can
depend on the desired output dimension and the current density. The gain only
depends on the alphabet and the initial positive density floor. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ A : Finset (Fin n → Fin k),
      δ * (k : ℝ) ^ n ≤ A.card →
      ∃ (S : Finset (Fin n)) (w : Fin n → Fin k), S.Nonempty ∧
        ∀ a : Fin k, (fun i => if i ∈ S then a else w i) ∈ A) →
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ d : ℝ, δ ≤ d →
      ∀ m : ℕ, ∃ n : ℕ, ∀ A : Finset (Fin n → Fin (k+1)),
        d * ((k+1 : ℕ) : ℝ) ^ n ≤ A.card →
        (∀ (S : Finset (Fin n)) (w : Fin n → Fin (k+1)), S.Nonempty →
          ∃ a : Fin (k+1), (fun i => if i ∈ S then a else w i) ∉ A) →
        ∃ B : Finset (Fin m → Fin (k+1)),
          (d+c) * ((k+1 : ℕ) : ℝ) ^ m ≤ B.card ∧
          ∀ (S : Finset (Fin m)) (w : Fin m → Fin (k+1)), S.Nonempty →
            ∃ a : Fin (k+1), (fun i => if i ∈ S then a else w i) ∉ B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H1_R1.H1 := by
  classical
  intro base increment k hk
  have hk' : 2 ≤ k := by omega
  clear hk
  induction k, hk' using Nat.le_induction with
  | base => exact base
  | succ k hk' ih =>
    intro δ hδ
    obtain ⟨c, hc, step⟩ := increment k hk' ih δ hδ
    by_contra! bad
    let P (d : ℝ) := ∀ m : ℕ, ∃ B : Finset (Fin m → Fin (k+1)),
      d * ((k+1 : ℕ) : ℝ) ^ m ≤ B.card ∧
        ∀ (S : Finset (Fin m)) (w : Fin m → Fin (k+1)), S.Nonempty →
          ∃ a : Fin (k+1), (fun i => if i ∈ S then a else w i) ∉ B
    have iter (j : ℕ) : P (δ + j * c) := by
      induction j with
      | zero => simpa [P] using bad
      | succ j hj =>
        intro m
        obtain ⟨n, hn⟩ := step (δ + j * c) (le_add_of_nonneg_right (by positivity)) m
        obtain ⟨A, ha, hf⟩ := hj n
        simpa [Nat.cast_succ, add_mul, add_assoc] using hn A ha hf
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / c)
    obtain ⟨B, hB, _⟩ := iter j 0
    have hcard : B.card ≤ 1 := by simpa using B.card_le_univ
    have hr : (B.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    simp only [pow_zero, mul_one] at hB
    linarith [(div_lt_iff₀ hc).mp hj]

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H1_R1_H1_R1
