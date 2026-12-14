import OMAReductions.R_oeis_a099468_R1

-- Step oeis-a099468.R1.H1: hypothesis H1 of reduction oeis-a099468.R1
-- Credit: @MMace31
-- H1 := ∀ n : ℕ, n ≤ 400 → Odd n → Good n → n ∈ terms
-- For every odd n ≤ 400 outside terms, some k ≤ 8 gives a prime m(n,k) < 2n (checked by the kernel
-- with a trial-division test), so n is not Good.

namespace OMA.A099468H1

open OMA.S_oeis_a099468

/-- Trial division up to `p`. -/
def primeB (p : ℕ) : Bool :=
  2 ≤ p && (List.range p).all (fun d => d < 2 || p % d != 0)

theorem primeB_spec {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine Nat.prime_def_lt.2 ⟨h.1, fun m hm hd => ?_⟩
  rcases h.2 m hm with h0 | h0
  · interval_cases m
    · rw [Nat.zero_dvd] at hd
      omega
    · rfl
  · exact absurd (Nat.mod_eq_zero_of_dvd hd) h0

theorem witnesses : ∀ n, n < 401 → n % 2 = 1 →
    ¬ (n = 1 ∨ n = 21 ∨ n = 45 ∨ n = 51 ∨ n = 81 ∨ n = 213 ∨ n = 249 ∨ n = 315) →
    ∃ k, k < 9 ∧ m n k < 2 * n ∧ primeB (m n k) = true := by
  decide +kernel

end OMA.A099468H1

theorem OMA.solution : OMA.R_oeis_a099468_R1.H1 := by
  intro n hn hodd hgood
  by_contra hnt
  have hne : ¬ (n = 1 ∨ n = 21 ∨ n = 45 ∨ n = 51 ∨ n = 81 ∨ n = 213 ∨ n = 249 ∨ n = 315) := by
    intro h
    apply hnt
    rcases h with h | h | h | h | h | h | h | h <;> subst h <;> decide
  obtain ⟨k, -, hk, hp⟩ := OMA.A099468H1.witnesses n (by omega) (Nat.odd_iff.1 hodd) hne
  exact hgood k hk (OMA.A099468H1.primeB_spec hp)
