import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H2_R1

/-- Bound the number of squarefree prime components for each repeated part. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ r : ℕ, ∀ (T : Finset ℕ) (p c : ℕ), 1 < K →
    p ∈ T → 2 < p → p + 1 = 2 ^ c →
    (∀ q ∈ K.primeFactors, p < q ∧ 2 ≤ K.factorization q) →
    (∀ q ∈ T, Nat.Prime q ∧ p ≤ q ∧ q ∉ K.primeFactors) →
    let U := (∏ q ∈ K.primeFactors, (1 + q ^ K.factorization q)) * ∏ q ∈ T, (1 + q)
    U + 2 * (U / 2 ^ padicValNat 2 U) = 2 * K * ∏ q ∈ T, q → T.card ≤ r

/-- Fixed-length rational product rigidity. Sorting the factors gives tuples
of bounded length. Two distinct coordinatewise comparable tuples of the same
length have strictly different products of the ratios, by strict decrease
of each ratio in its denominator. Dickson's lemma gives finiteness. -/
def H2 : Prop :=
  ∀ A B r : ℕ, 0 < A → 0 < B → ∃ L : ℕ, ∀ (T : Finset ℕ) (d : ℕ),
    T.card ≤ r → 0 < d → (∀ q ∈ T, 0 < q) →
    (d + 2) * (A * ∏ q ∈ T, (1 + q)) = d * (B * ∏ q ∈ T, q) →
    ∀ q ∈ T, q ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3.H2 := by
  intro hcount hbound K
  obtain ⟨r, hr⟩ := hcount K
  by_cases hK : 1 < K
  · let A := ∏ q ∈ K.primeFactors, (1 + q ^ K.factorization q)
    obtain ⟨L, hL⟩ := hbound A (2 * K) r (by dsimp [A]; positivity) (by omega)
    refine ⟨Finset.range (L + 1), ?_⟩
    intro T p c hk hp hgt hc hf ht
    dsimp only
    intro heq
    let U := A * ∏ q ∈ T, (1 + q)
    let d := 2 ^ padicValNat 2 U
    change U + 2 * (U / d) = 2 * K * ∏ q ∈ T, q at heq
    have hcancel : d * (U / d) = U := Nat.mul_div_cancel' (pow_padicValNat_dvd)
    have he : (d + 2) * U = d * (2 * K * ∏ q ∈ T, q) := by
      rw [← heq, Nat.mul_add, Nat.add_mul]
      nlinarith only [hcancel]
    intro q hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (hL T d (hr T p c hk hp hgt hc hf ht heq) (by dsimp [d]; positivity)
        (fun x hx => (ht x hx).1.pos) he q hq))
  · exact ⟨∅, fun _ _ _ hk => (hK hk).elim⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H2_R1
