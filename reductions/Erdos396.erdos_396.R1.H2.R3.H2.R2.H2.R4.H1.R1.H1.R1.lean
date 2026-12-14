import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1_H1_R1

-- Seek a window with squarefree large parts and one carry for each large factor.
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 2 * k → p ^ ((k + 1) ^ 2) ∣ n + 1) ∧
    ∀ i : ℕ, i ≤ k → ∀ p : ℕ, p.Prime → 2 * k < p → p ∣ n - i →
      ¬ p ^ 2 ∣ n - i ∧ ∃ j : ℕ, p ^ j ≤ 2 * ((n - i) % p ^ j)

-- A carry across a power of p contributes a prime factor to the middle coefficient.
def H2 : Prop :=
  ∀ m p j : ℕ, p.Prime → p ^ j ≤ 2 * (m % p ^ j) → p ∣ Nat.centralBinom m

-- A common prime factor surviving gcd cancellation occurred at least twice.
def H3 : Prop :=
  ∀ a b p : ℕ, p.Prime → p ∣ b → p ∣ a / Nat.gcd a b → p ^ 2 ∣ a

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1.H1 := by
  intro hw hc hs k hk
  obtain ⟨n, hn, hsmall, hwindow⟩ := hw k hk
  refine ⟨n, hn, hsmall, ?_⟩
  intro i hi p hp hd
  by_contra! hlarge
  have hm : p ∣ n - i := dvd_trans hd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  obtain ⟨honce, j, hj⟩ := hwindow i hi p hp hlarge hm
  exact honce (hs _ _ _ hp (hc _ _ j hp hj) hd)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1_H1_R1
