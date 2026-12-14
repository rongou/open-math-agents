import OMAReductions.R_mse_2045783_R1

/-!
# Step H1 of mse-2045783.R1

If `p ^ 2 ∣ n` for a prime `p`, then modulo `p` the sum `∑_{k<n} k ^ (n - 1)` consists of `n / p`
copies of the full residue sum `∑_{j<p} j ^ (n - 1)`, and `p ∣ n / p`, so the sum is `0` modulo
`p`. Then `1 + ∑_{k<n} k ^ (n - 1)` is `1` modulo `p`, so `p` does not divide it, and neither
does `n`.
-/

namespace OMAGiugaSq

/-- Modulo `p`, a sum over `k < p * c` of a function of `k` that depends only on `k mod p` is `c`
copies of the sum over one period. -/
theorem sum_blocks (p e c : ℕ) :
    ∑ k ∈ Finset.range (p * c), ((k : ZMod p) ^ e) =
      (c : ZMod p) * ∑ j ∈ Finset.range p, ((j : ZMod p) ^ e) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have hblock : ∑ j ∈ Finset.range p, (((p * c + j : ℕ) : ZMod p) ^ e) =
        ∑ j ∈ Finset.range p, ((j : ZMod p) ^ e) := by
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hblock]
    push_cast
    ring

end OMAGiugaSq

theorem OMA.solution : OMA.R_mse_2045783_R1.H1 := by
  intro n hn hsq hdvd
  obtain ⟨p, hp, hpp⟩ : ∃ p : ℕ, p.Prime ∧ p * p ∣ n := by grind [Nat.squarefree_iff_prime_squarefree]
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := hpp
  -- `n = p * (p * c)`
  have hn' : n = p * (p * c) := by grind
  have hdiv : p ∣ 1 + ∑ k ∈ Finset.range n, k ^ (n - 1) :=
    (Dvd.intro (p * c) hn'.symm).trans hdvd
  rw [← ZMod.natCast_eq_zero_iff] at hdiv
  push_cast at hdiv
  rw [hn', OMAGiugaSq.sum_blocks] at hdiv
  simp at hdiv
