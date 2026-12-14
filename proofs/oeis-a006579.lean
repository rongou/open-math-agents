import OMAStatements.S_oeis_a006579

-- Varun Vejalla (2025) found this counterexample to Thomas Ordowski's conjecture.
-- The gcd sum over a full residue system is the convolution of totient and identity.

open Finset ArithmeticFunction OMA.S_oeis_a006579

def φ : ArithmeticFunction ℕ := ⟨Nat.totient, Nat.totient_zero⟩
def P : ArithmeticFunction ℕ := ArithmeticFunction.id * φ

lemma a (n : ℕ) : P n = ∑ d ∈ n.divisors, (n / d).totient * d := by
  rw [P, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d e => ArithmeticFunction.id d * φ e)]
  simp [φ, mul_comm]

lemma b (n : ℕ) (d : 0 < n) : gcdSum n + n = P n := by
  trans (range n).sum n.gcd
  · rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot d, Nat.gcd_zero_right, gcdSum, add_comm]
  · rw [a]
    refine (sum_fiberwise_of_maps_to' (g := n.gcd) (t := n.divisors)
      (fun k _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n k, d.ne'⟩) id).symm.trans ?_
    exact sum_congr rfl fun d k => by
      rw [sum_const, nsmul_eq_mul, ← Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors k)]
      rfl

lemma c {p : ℕ} (e : p.Prime) : P p = 2 * p - 1 := by
  rw [a, e.divisors, sum_pair e.ne_one.symm]
  simp [Nat.totient_prime e, Nat.div_self e.pos]
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a006579.main) := by
  intro h
  let n := 23492890653051
  let j : Finset ℕ := {3, 37, 43, 42307, 116341}
  have e : ∀ p ∈ j, Nat.Prime p := by norm_num [j, forall_mem_insert]
  have l : P.IsMultiplicative := isMultiplicative_id.mul ⟨by simp [φ], Nat.totient_mul⟩
  have i : P n = 610815156979325 := by
    rw [show n = ∏ p ∈ j, p by decide, l.map_prod_of_prime _ e]
    exact (prod_congr rfl fun p g => c (e p g)).trans (by decide)
  apply h n (by decide) (by norm_num [n])
  rw [Nat.eq_sub_of_add_eq ((b n (by decide)).trans i)]
  decide

