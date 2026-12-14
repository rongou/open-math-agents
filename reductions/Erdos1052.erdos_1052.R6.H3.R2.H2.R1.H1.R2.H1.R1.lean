import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R2

/-! Split the Euler factor at two using the Sophie Germain identity. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    50 ≤ padicValNat 2 n → padicValNat 2 n % 20 = 10 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    25 ∣ n → 41 ^ 2 ∣ n →
    let x := 2 ^ (padicValNat 2 n / 4)
    ∀ q : ℕ, q.Prime → q ∣ 2 * x ^ 2 + 1 - 2 * x → q ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    50 ≤ padicValNat 2 n → padicValNat 2 n % 20 = 10 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    25 ∣ n → 41 ^ 2 ∣ n →
    let x := 2 ^ (padicValNat 2 n / 4)
    ∀ q : ℕ, q.Prime → q ∣ 2 * x ^ 2 + 1 + 2 * x → q ≤ B

lemma sophie_germain (x : ℕ) (hx : 0 < x) :
    1 + 4 * x ^ 4 =
      (2 * x ^ 2 + 1 - 2 * x) * (2 * x ^ 2 + 1 + 2 * x) := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  have h : 2 * y.succ ^ 2 + 1 - 2 * y.succ = 2 * y ^ 2 + 2 * y + 1 := by
    apply Nat.sub_eq_of_eq_add
    simp only [Nat.succ_eq_add_one]
    ring
  rw [h]
  simp only [Nat.succ_eq_add_one]
  ring

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn ha hr hm h25 h41 q hq hd
  let k := padicValNat 2 n / 4
  have he : padicValNat 2 n = k * 4 + 2 := by dsimp [k]; omega
  have hf : 1 + 2 ^ padicValNat 2 n = 1 + 4 * (2 ^ k) ^ 4 := by
    conv_lhs => rw [he, pow_add, pow_mul]
    ring
  rw [hf, sophie_germain _ (by positivity)] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact (hA n hn ha hr hm h25 h41 q hq h).trans (le_max_left _ _)
  · exact (hB n hn ha hr hm h25 h41 q hq h).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R2_H1_R1
