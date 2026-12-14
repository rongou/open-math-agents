import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1

-- The earlier split #89580 uses a supply bound and a residual core.
-- These finite successor certificates strengthen the repeated exponent before that tail.

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R2

/-- Finite seed obstructions for the three repeated-prime bases. -/
def H1 : Prop :=
  ∀ z ∈ ({11, 17, 19} : Finset ℕ), ∀ a e : ℕ, e ≠ 0 → 8 ∣ e → a % 4 = 2 →
    (∀ d w : ℕ, 0 < d → Odd w → e = d * w →
      ∀ b : ℕ, b ∣ 2 ^ a + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z →
        ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →
    2 ^ (if z = 11 then 13 else if z = 17 then 9 else 17) ∣ e

/-- The remaining uniform bound after restricting the repeated exponent. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({11, 17, 19} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    2 ^ (if z = 11 then 13 else if z = 17 then 9 else 17) ∣ n.factorization z →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → (¬ 13 ∣ n → z < 211) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →
      Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro hfinite
  rintro ⟨A, htail⟩
  refine ⟨A, fun n hn z hz hsq he8 ha h20 h28 h3 h5 h7 h13 hs => ?_⟩
  have hzp : Nat.Prime z := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> norm_num
  have hepos : 2 ≤ n.factorization z :=
    (hzp.pow_dvd_iff_le_factorization hn.2.ne').mp ((hsq z).mpr rfl).2.2
  have ha' : n.factorization 2 % 4 = 2 := by
    rwa [Nat.factorization_def n Nat.prime_two]
  have he : 2 ^ (if z = 11 then 13 else if z = 17 then 9 else 17) ∣ n.factorization z :=
    hfinite z hz (n.factorization 2) (n.factorization z) (by omega)
      (Nat.dvd_of_mod_eq_zero he8) ha' (fun d w hd hw heq => (hs d w hd hw heq).2)
  exact htail n hn z hz hsq he ha h20 h28 h3 h5 h7 h13 hs

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R2
