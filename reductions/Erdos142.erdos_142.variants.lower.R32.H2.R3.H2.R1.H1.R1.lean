import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R3_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R3_H2_R1_H1_R1

open Real Filter

/-- At reciprocal density m, bound the logarithm of a sufficient interval
length by a sublinear power of m, with a length-dependent constant. -/
def H1 : Prop :=
  ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ k : ℕ, 3 ≤ k → ¬ 5 ∣ k →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      ∃ L : ℕ, 0 < L ∧ log L ≤ C * (m : ℝ) ^ s ∧
        ∀ A ⊆ Finset.range L, L ≤ m * A.card →
          ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A

/-- Choose an integer reciprocal density that both fits the interval inside
the modulus and detects sets above the cyclic density threshold. -/
def H2 : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 → ∃ e : ℝ, 0 < e ∧ ∀ C : ℝ, 0 < C →
    ∀ M : ℕ, ∀ᶠ q : ℕ in atTop, ∃ m : ℕ, M ≤ m ∧
      C * (m : ℝ) ^ s < log q ∧ ∀ b : ℕ,
        (q : ℝ) / log (q : ℝ) ^ (1 + e) < b → q ≤ m * b

/-- Averaging all translates finds a dense interval. Its translation maps
ordinary progressions back into the original set with nonzero difference. -/
def H3 : Prop :=
  ∀ q L m k : ℕ, q.Prime → 0 < L → L < q → 3 ≤ k →
    ∀ B : Finset (ZMod q), q ≤ m * B.card →
      ∃ A ⊆ Finset.range L, L ≤ m * A.card ∧
        ∀ a d : ℕ, 0 < d → (∀ i : ℕ, i < k → a + i * d ∈ A) →
          ∃ x t : ZMod q, t ≠ 0 ∧ ∀ i : ℕ, i < k → x + i * t ∈ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R3_H2_R1.H1 := by
  intro intervals scales transfer
  obtain ⟨s, hs, hs', lengths⟩ := intervals
  obtain ⟨e, he, chooseScale⟩ := scales s hs hs'
  refine ⟨e, he, ?_⟩
  intro k hk hdiv
  obtain ⟨C, hC, eventual⟩ := lengths k hk hdiv
  obtain ⟨M, hM⟩ := eventually_atTop.1 eventual
  filter_upwards [chooseScale C hC M] with q hq
  intro prime B dense
  obtain ⟨m, hm, small, mass⟩ := hq
  obtain ⟨L, hL, bound, findAP⟩ := hM m hm
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast prime.pos
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast hL
  have fits : L < q := by
    exact_mod_cast (Real.log_lt_log_iff hLpos hqpos).mp (bound.trans_lt small)
  obtain ⟨A, sub, card, liftAP⟩ := transfer q L m k prime hL fits hk B (mass _ dense)
  obtain ⟨a, d, hd, terms⟩ := findAP A sub card
  exact liftAP a d hd terms

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R3_H2_R1_H1_R1
