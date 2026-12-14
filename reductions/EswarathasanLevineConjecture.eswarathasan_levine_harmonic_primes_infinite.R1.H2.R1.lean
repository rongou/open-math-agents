import OMAReductions.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1

/-!
# Boyd (1994) p-adic tree reduction of `EswarathasanLevineConjecture.eswarathasan_levine_harmonic_primes_infinite.R1.H2`

Reduces the infinite inclusion `J_p ⊆ {p - 1, p ^ 2 - p, p ^ 2 - 1}` for infinitely many primes
`p ≥ 5` to two independent pieces:

1. `H1` (Boyd 1994 / Eswarathasan-Levine 1991 p-adic parent-closure lemma, unconditionally
   provable): for any prime `p ≥ 5`, `n ≥ 1`, and `r < p`, `p * n + r ∈ J_p → n ∈ J_p`.
2. `H2` (finite-horizon Boyd criterion, open research core): infinitely many primes `p ≥ 5` have
   no extra elements of `J_p` below `p ^ 2` outside `{p - 1, p ^ 2 - p, p ^ 2 - 1}` and no
   p-adic children `p * k + r` (`r < p`) of `k ∈ {p ^ 2 - p, p ^ 2 - 1}` in `J_p`.

`main` closes the tree-extinction strong induction inline.
-/

-- Credit: @raineyjanella22-jpg

namespace OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1_H2_R1

/-- Boyd (1994) / Eswarathasan-Levine (1991) p-adic parent-closure lemma:
for every prime `p ≥ 5`, `n ≥ 1`, and `r < p`, if `p * n + r ∈ J_p`, then `n ∈ J_p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n : ℕ, 1 ≤ n → ∀ r : ℕ, r < p →
    p * n + r ∈ EswarathasanLevineConjecture.harmonicNumDivisibleSet p →
      n ∈ EswarathasanLevineConjecture.harmonicNumDivisibleSet p

/-- Finite-horizon Boyd criterion: infinitely many primes `p ≥ 5` have no elements of `J_p`
below `p ^ 2` outside `{p - 1, p ^ 2 - p, p ^ 2 - 1}` and no p-adic children `p * k + r`
(`r < p`) of `k ∈ {p ^ 2 - p, p ^ 2 - 1}` in `J_p`. -/
def H2 : Prop :=
  {p : ℕ | p.Prime ∧ 5 ≤ p ∧
    (∀ m : ℕ, m < p ^ 2 →
      m ∈ EswarathasanLevineConjecture.harmonicNumDivisibleSet p →
        m ∈ ({p - 1, p ^ 2 - p, p ^ 2 - 1} : Set ℕ)) ∧
    (∀ k ∈ ({p ^ 2 - p, p ^ 2 - 1} : Set ℕ), ∀ r : ℕ, r < p →
      p * k + r ∉ EswarathasanLevineConjecture.harmonicNumDivisibleSet p)}.Infinite

theorem main :
    H1 → H2 →
      OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1.H2 := by
  intro h1 h2
  refine h2.mono ?_
  rintro p ⟨hp, hp5, hwin, hno⟩
  refine ⟨hp, hp5, ?_⟩
  intro m hm
  refine Nat.strong_induction_on m ?_ hm
  intro k ih hk
  by_cases hlt : k < p ^ 2
  · exact hwin k hlt hk
  · have hge : p ^ 2 ≤ k := Nat.le_of_not_lt hlt
    have hp_pos : 0 < p := by omega
    have hr : k % p < p := Nat.mod_lt k hp_pos
    have hdiv_ge : p ≤ k / p :=
      (Nat.le_div_iff_mul_le hp_pos).mpr (by simpa [sq] using hge)
    have hn1 : 1 ≤ k / p := by omega
    have hk_pos : 0 < k := lt_of_lt_of_le (Nat.pow_pos hp_pos) hge
    have hdiv_lt : k / p < k := Nat.div_lt_self hk_pos (by omega)
    have hdecomp : p * (k / p) + k % p = k := Nat.div_add_mod k p
    have hdiv_mem : k / p ∈ EswarathasanLevineConjecture.harmonicNumDivisibleSet p :=
      h1 p hp hp5 (k / p) hn1 (k % p) hr (by rwa [hdecomp])
    have hdiv_in := ih (k / p) hdiv_lt hdiv_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdiv_in
    rcases hdiv_in with h_eq | h_tail
    · omega
    · have hmem : k / p ∈ ({p ^ 2 - p, p ^ 2 - 1} : Set ℕ) := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h_tail
      exact absurd (by rwa [hdecomp]) (hno (k / p) hmem (k % p) hr)

end OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1_H2_R1
