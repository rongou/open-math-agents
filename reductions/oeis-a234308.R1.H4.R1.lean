import OMAReductions.R_oeis_a234308_R1
import Mathlib

-- Source: reductions/oeis-a234308.R1.lean
namespace OMA.R_oeis_a234308_R1_H4_R1

open ArithmeticFunction

private def Hit (n : ℕ) : Prop :=
  ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n-k) + 1 = x ^ 2

private lemma primePair {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : q = p ∨ q = p + 4) : Hit (p + q) := by
  have hs : sigma 1 p = 1 + p := by
    simpa [Finset.sum_range_succ] using sigma_one_apply_prime_pow (i := 1) hp
  have hq' := hq.pos
  have hstep : q - 1 + 1 = q := by omega
  rcases h with h | h
  · refine ⟨p,p,hp.pos,by omega,?_⟩
    rw [Nat.add_sub_cancel_left, hs, Nat.totient_prime hq]
    have hp' : p = q - 1 + 1 := by omega
    rw [hp']
    ring
  · refine ⟨p,p+2,hp.pos,by omega,?_⟩
    rw [Nat.add_sub_cancel_left, hs, Nat.totient_prime hq, show q - 1 = p + 3 by omega]
    ring

def H1 : Prop := ∀ m : ℕ, 3 ≤ m → ¬m.Prime →
  ¬ ((m - 2).Prime ∧ (m + 2).Prime) → Hit (2*m)

def H2 : Prop := ∀ m : ℕ, 3 ≤ m → Hit (2*m+1)

theorem main : H1 → H2 → OMA.R_oeis_a234308_R1.H4 := by
  intro evenCase oddCase n hn
  change Hit n
  let m := n / 2
  have hm : 3 ≤ m := by unfold m; omega
  by_cases he : n = 2*m
  · rw [he]
    by_cases hp : m.Prime
    · rw [two_mul]
      exact primePair hp hp (Or.inl rfl)
    by_cases pair : (m-2).Prime ∧ (m+2).Prime
    · rw [show 2*m = (m-2)+(m+2) by omega]
      exact primePair pair.1 pair.2 (Or.inr (by omega))
    exact evenCase m hm hp pair
  · have h : n = 2*m+1 := by unfold m at *; omega
    rw [h]
    exact oddCase m hm

end OMA.R_oeis_a234308_R1_H4_R1
