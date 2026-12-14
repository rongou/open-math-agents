import OMAReductions.R_mo_461219_R3
import Mathlib

-- Source: reductions/mo-461219.R3.lean
namespace OMA.R_mo_461219_R3_H1_R1

private def ds (a : ℕ) := ∑ d ∈ a.divisors, d

private theorem split_sum {r b p k : ℕ} (bp : b.Prime) (fresh : ¬ b ∣ r)
    (hk : b + 1 = p * k) : ds (r*b) = ds r * (p*k) := by
  unfold ds
  rw [(bp.coprime_iff_not_dvd.mpr fresh).symm.sum_divisors_mul,
    bp.divisors, Finset.sum_pair bp.one_lt.ne, ← hk, Nat.add_comm 1 b]

def H1 : Prop := ∀ c p b r k : ℕ,
  0 < c → p.Prime → (∀ f : ℕ, f.Prime → f ∣ c → f ≤ p) →
  p ≤ c → b.Prime → 1 < r → ¬ b ∣ r → b+1 = p*k →
  r*b+1 = 2*(c*p) → r ≡ 1 [MOD p] →
  c*Nat.totient (2*(c*p)) ∣ ds r * k * ds (2*(c*p)+1) → False

def H2 : Prop := ∀ c p b r k : ℕ,
  0 < c → p.Prime → (∀ f : ℕ, f.Prime → f ∣ c → f ≤ p) →
  p ≤ c → b.Prime → 0 < r → ¬ b ∣ r → b+1 = p*k →
  r*b = 2*(c*p)+1 → p ∣ r+1 →
  c*Nat.totient (2*(c*p)) ∣ ds (2*(c*p)-1) * ds r * k →
  (2*(c*p)-1).Prime

theorem main : H1 → H2 → OMA.R_mo_461219_R3.H1 := by
  intro h1 h2 c p b r hc hp hm hl hb hr fresh div sides dvd
  obtain ⟨k, hk⟩ := div
  change c*p*Nat.totient (2*(c*p)) ∣ ds (2*(c*p)-1) * ds (2*(c*p)+1) at dvd
  rw [show c*p*Nat.totient (2*(c*p)) = p*(c*Nat.totient (2*(c*p))) by ring] at dvd
  have hs := split_sum hb fresh hk
  rcases sides with ⟨eq, rem⟩ | ⟨eq, rem⟩
  · by_cases one : r = 1
    · rw [one, one_mul] at eq
      rw [show 2*(c*p)-1 = b by omega]
      exact hb
    exfalso
    apply h1 c p b r k hc hp hm hl hb (by omega) fresh hk eq rem
    apply Nat.dvd_of_mul_dvd_mul_left hp.pos
    rw [show 2*(c*p)-1 = r*b by omega, hs] at dvd
    convert dvd using 1 <;> ring
  · apply h2 c p b r k hc hp hm hl hb hr fresh hk eq rem
    apply Nat.dvd_of_mul_dvd_mul_left hp.pos
    rw [← eq, hs] at dvd
    convert dvd using 1 <;> ring

end OMA.R_mo_461219_R3_H1_R1
