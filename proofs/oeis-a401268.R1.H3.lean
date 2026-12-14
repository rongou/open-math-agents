import OMAReductions.R_oeis_a401268_R1

-- Credit: @eltociear
-- p and p+2 prime with p > 3 forces p ≡ 5 (mod 6), so x = (7p+4)/3 is odd; q is a prime ≥ x ≥ 13, hence odd, so q - x is even.

namespace EltQ_oeis_a401268_R1

open OMA.S_oeis_a401268

theorem keyT : (∀ p q, LesserTwin p → 3 < p → IsLeast {q | LesserTwin q ∧ (7 * p + 4) / 3 ≤ q} q →
    Even (q - (7 * p + 4) / 3)) := by
  intro p q hp hp3 hq
  obtain ⟨⟨⟨hqp, _⟩, hxq⟩, _⟩ := hq
  have h3p : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.1).mp h; omega
  have h3p2 : ¬ 3 ∣ p + 2 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.2).mp h; omega
  have h2p : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.1).mp h; omega
  have hq2 : ¬ 2 ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp h; omega
  rw [Nat.even_iff]
  omega

end EltQ_oeis_a401268_R1

theorem OMA.solution : OMA.R_oeis_a401268_R1.H3 := EltQ_oeis_a401268_R1.keyT
