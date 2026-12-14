import OMAReductions.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1

/-! Remove the largest prime factor p from a putative composite Lehmer
number. The remaining squarefree factor m must satisfy m-1 = (p-1)c.
The Lehmer quotient is then (m+c)/φ(m). -/

namespace OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/10539
-- Credit: @marcusbuffett for the squarefreeness argument.
private theorem squarefree_of_dvd (n : ℕ) (hn : 1 < n) (hsq : ¬ Squarefree n) : ¬ n.totient ∣ n - 1 := by
  intro hdvd
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p, hp, c, hc⟩ := hsq
  have hpt : p ∣ n.totient := by
    rw [hc, mul_assoc, Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right p c)]
    exact dvd_mul_right p _
  have hpn : p ∣ n := by
    rw [hc, mul_assoc]
    exact dvd_mul_right p _
  have h1 : p ∣ n - (n - 1) := Nat.dvd_sub hpn (hpt.trans hdvd)
  rw [show n - (n - 1) = 1 by omega] at h1
  have h2 := Nat.le_of_dvd Nat.one_pos h1
  have h3 := hp.one_lt
  omega

/-- Exclude quotient two on the smaller squarefree cofactor. -/
def H1 : Prop :=
  ∀ m p c : ℕ, 1 < m → Squarefree m → p.Prime →
    (∀ q ∈ m.primeFactors, q < p) → 0 < c → m - 1 = (p - 1) * c →
    m + c ≠ 2 * m.totient

/-- Exclude larger integral quotients on the same cofactor. -/
def H2 : Prop :=
  ∀ m p c k : ℕ, 1 < m → Squarefree m → p.Prime →
    (∀ q ∈ m.primeFactors, q < p) → 0 < c → m - 1 = (p - 1) * c →
    3 ≤ k → m + c ≠ k * m.totient

theorem main : H1 → H2 → OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1.H1 := by
  intro h1 h2 n hn hd
  by_contra hnp
  have hs : Squarefree n := by
    by_contra h
    exact squarefree_of_dvd n hn h hd
  have hne := Nat.nonempty_primeFactors.mpr hn
  let p := n.primeFactors.max' hne
  obtain ⟨hp, hpd, hn0⟩ := Nat.mem_primeFactors.mp (Finset.max'_mem _ hne)
  obtain ⟨m, hm⟩ := hpd
  change n = p * m at hm
  have hpm : Squarefree (p * m) := hm ▸ hs
  obtain ⟨hco, _, hsm⟩ := Nat.squarefree_mul_iff.mp hpm
  have hm1 : 1 < m := by
    have hm0 : m ≠ 0 := fun h => hn0 (by rw [hm, h, mul_zero])
    have hmn : m ≠ 1 := by
      intro h
      apply hnp
      rw [hm, h, mul_one]
      exact hp.prime
    omega
  have hmax : ∀ q ∈ m.primeFactors, q < p := by
    intro q hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    have hqn : q ∣ n := by rw [hm]; exact hqd.trans (dvd_mul_left m p)
    have hle : q ≤ p := Finset.le_max' _ _ (hqp.mem_primeFactors hqn hn0)
    exact lt_of_le_of_ne hle (by
      intro he
      have hpdiv : p ∣ m := by rw [← he]; exact hqd
      exact (hp.coprime_iff_not_dvd.mp hco) hpdiv)
  rw [hm, Nat.totient_mul hco, Nat.totient_prime hp] at hd
  have hp1 : 1 < p := hp.one_lt
  have hid : p * m - 1 = (p - 1) * m + (m - 1) := by
    rw [Nat.sub_mul, one_mul]
    have : m ≤ p * m := Nat.le_mul_of_pos_left m hp.pos
    omega
  rw [hid] at hd
  obtain ⟨k, hk⟩ := hd
  have hdiv : p - 1 ∣ (p - 1) * m + (m - 1) := ⟨m.totient * k, by rw [hk, mul_assoc]⟩
  have hrem : p - 1 ∣ m - 1 := by
    simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hdiv (dvd_mul_right (p - 1) m)
  obtain ⟨c, hc⟩ := hrem
  have hc0 : 0 < c := by
    by_contra! hz
    rw [show c = 0 by omega, mul_zero] at hc
    omega
  have heq : m + c = k * m.totient := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p - 1 by omega)
    rw [mul_add, ← hc, hk, mul_assoc, mul_comm m.totient k]
  have hk2 : 2 ≤ k := by
    have hlt := Nat.totient_lt m hm1
    by_contra! h
    have hu := Nat.mul_le_mul_right m.totient (show k ≤ 1 by omega)
    rw [one_mul] at hu
    omega
  rcases hk2.eq_or_lt with rfl | h
  · exact h1 m p c hm1 hsm hp hmax hc0 hc heq
  · exact h2 m p c k hm1 hsm hp hmax hc0 hc h heq

end OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2
