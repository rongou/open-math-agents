import OMAStatements.S_oeis_a245664

/-! Take `P1 = {a, b}`. For a composition `n1 + n2 = a + b`: if `n2 = 1` then `a ∣ n1 = (2k+1) a`.
If `q = minFac n2 ∉ {a, b}`, `q` is the prime witness on the right. Otherwise `n2` is prime (else
`q² ≤ n2 < a + b < a²`), so `n2 ∈ {a, b}` and then also `n1 ∈ {a, b}`. -/

open OMA.S_oeis_a245664 Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a245664.main := fun a b k _ _ _ _ hab _ _ _ => by
  unfold PrimePartitionable InA245664
  refine ⟨⟨{a,b}, ?_, ?H⟩, {a,b}, Finset.card_pair hab.ne, ?_, ?H⟩ <;> try (simp_all; omega)
  intro n1 n2 h1 h2 s
  obtain rfl | h := eq_or_ne n2 1
  · exact .inl ⟨a, by simp, Dvd.intro (2*k+1) (by linarith)⟩
  by_cases hq : n2.minFac ∈ ({a, b} : Finset ℕ)
  · have : n2.Prime := by
      by_contra c
      have := minFac_sq_le_self h2 c
      have : a ≤ n2.minFac := by simp at hq; omega
      nlinarith [show 2*k+3 ≤ a by omega]
    simp [this.minFac_eq] at hq
    exact .inl ⟨n1, by simp; omega, dvd_rfl⟩
  · exact .inr ⟨_, minFac_prime h, by have := minFac_le h2; omega, hq, minFac_dvd _⟩
