import OMAReductions.R_Singmaster_singmaster_R1_H3_R1

/-! A filter on the target value in the small-column regime of @galkatz373's
Singmaster reduction. It uses the prime-power bound for binomial coefficients
in Mathlib. The obstruction involves the factorization of t alone. -/

namespace OMA.R_Singmaster_singmaster_R1_H3_R1_H1_R1

/-- Every earlier column gives a binomial bound on each prime-power part
of a value represented in the left half. -/
def H1 : Prop := ∀ n k s p : ℕ, 0 < n → s ≤ k → 2*k ≤ n →
    (p ^ (n.choose k).factorization p).choose s ≤ n.choose k

/-- Only targets in which every prime-power part passes the fifth-column test remain. -/
def H2 : Prop := ∃ C : ℕ, ∀ t : ℕ, 1 < t →
    (∀ p : ℕ, p.Prime → (p ^ t.factorization p).choose 5 ≤ t) →
    {a : ℕ × ℕ | a ∈ Singmaster.solutions t ∧ 5 ≤ a.2 ∧ 2 * a.2 ≤ a.1 ∧
      2 ^ a.2 ≤ t ∧ (a.2 : ℝ) ≤ Real.log (a.1 : ℝ)}.ncard ≤ C

theorem main : H1 → H2 → OMA.R_Singmaster_singmaster_R1_H3_R1.H1 := by
  rintro bound ⟨C, small⟩
  refine ⟨C, ?_⟩
  intro t ht
  by_cases passes : ∀ p : ℕ, p.Prime → (p ^ t.factorization p).choose 5 ≤ t
  · exact small t ht passes
  · push Not at passes
    obtain ⟨p, _hp, hbig⟩ := passes
    have empty : {a : ℕ × ℕ | a ∈ Singmaster.solutions t ∧ 5 ≤ a.2 ∧ 2 * a.2 ≤ a.1 ∧
        2 ^ a.2 ≤ t ∧ (a.2 : ℝ) ≤ Real.log (a.1 : ℝ)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ⟨n,k⟩ ⟨⟨_, hkn, hvalue⟩, hk, hhalf, _, _⟩
      have test := bound n k 5 p (by omega) hk hhalf
      rw [hvalue] at test
      exact hbig.not_ge test
    rw [empty, Set.ncard_empty]
    exact Nat.zero_le C

end OMA.R_Singmaster_singmaster_R1_H3_R1_H1_R1
