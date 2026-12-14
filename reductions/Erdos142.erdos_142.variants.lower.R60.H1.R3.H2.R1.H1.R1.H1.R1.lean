import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1_H1_R1_H1_R1

open Filter Real

-- Quantitative unoriented corners. The signed difference may point backwards.
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ K : ℕ, 0 < K →
    ∀ᶠ N : ℕ in atTop, ∀ B : Finset (Fin m → ℕ),
      (∀ b ∈ B, ∀ j, b j < N) →
      (N : ℝ) ^ m < K * B.card * log (N : ℝ) ^ 8 →
      ∃ a ∈ B, ∃ z : ℤ, z ≠ 0 ∧ ∀ j : Fin m, ∃ b ∈ B,
        ∀ i, (b i : ℤ) = a i + (if i = j then z else 0)

-- Pigeonhole ordered pairs by their coordinatewise sum.
def H2 : Prop :=
  ∀ m N : ℕ, 0 < N → ∀ A : Finset (Fin m → ℕ),
    (∀ a ∈ A, ∀ j, a j < N) →
    ∃ B : Finset (Fin m → ℕ), B ⊆ A ∧
      (A.card : ℝ) ^ 2 ≤ (2 : ℝ) ^ m * (N : ℝ) ^ m * B.card ∧
      ∃ t : Fin m → ℕ, ∀ b ∈ B, ∃ c ∈ B, ∀ i, b i + c i = t i

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1_H1_R1.H1 := by
  intro signed symm m hm C hC
  filter_upwards [signed m hm (C ^ 2 * 2 ^ m) (by positivity),
    eventually_gt_atTop (0 : ℕ)] with N findCorner hN
  intro A box mass
  obtain ⟨B, sub, size, t, reflect⟩ := symm m N hN A box
  have pos : 0 < (N : ℝ) ^ m := by positivity
  have sq := mul_self_lt_mul_self (le_of_lt pos) mass
  have thick : (N : ℝ) ^ m < ((C ^ 2 * 2 ^ m : ℕ) : ℝ) * B.card * log (N : ℝ) ^ 8 := by
    push_cast
    apply lt_of_mul_lt_mul_left (a := (N : ℝ) ^ m)
    · nlinarith only [sq, mul_le_mul_of_nonneg_right size
        (show 0 ≤ (C : ℝ) ^ 2 * log (N : ℝ) ^ 8 by positivity)]
    · positivity
  obtain ⟨a, ha, z, hz, arms⟩ := findCorner B (fun b hb => box b (sub hb)) thick
  by_cases hp : 0 < z
  · refine ⟨a, sub ha, z.toNat, by omega, ?_⟩
    intro j
    obtain ⟨b, hb, eqn⟩ := arms j
    suffices Function.update a j (a j + z.toNat) = b by simpa [this] using sub hb
    funext i
    specialize eqn i
    split_ifs at eqn with h
    · subst i
      simp
      omega
    · rw [Function.update_of_ne h]
      omega
  · obtain ⟨c, hc, ac⟩ := reflect a ha
    refine ⟨c, sub hc, (-z).toNat, by omega, ?_⟩
    intro j
    obtain ⟨b, hb, eqn⟩ := arms j
    obtain ⟨e, he, be⟩ := reflect b hb
    suffices Function.update c j (c j + (-z).toNat) = e by simpa [this] using sub he
    funext i
    specialize eqn i
    specialize ac i
    specialize be i
    split_ifs at eqn with h
    · subst i
      simp
      omega
    · rw [Function.update_of_ne h]
      omega

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1_H1_R1_H1_R1
