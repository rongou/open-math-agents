import OMAStatements.S_mo_371240

theorem OMA.solution : type_of% @OMA.S_mo_371240.main := by
  intro P hP
  refine ⟨?_, ⟨_, rfl⟩⟩
  induction P using Finset.induction_on with
  | empty => exact ⟨1, 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨x, y, hxy⟩ := ih (fun p hp => hP p (Finset.mem_insert_of_mem hp))
    obtain ⟨hap, u, v, huv⟩ := hP a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Finset.prod_induction (fun p => p) (fun n => Nat.Coprime a n)
        (fun m n hm hn => Nat.Coprime.mul_right hm hn) (Nat.coprime_one_right a)
      intro p hps
      have hpp := (hP p (Finset.mem_insert_of_mem hps)).1
      exact (Nat.coprime_primes hap hpp).mpr (fun h => ha (h ▸ hps))
    rw [Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime hap]
    have h1 : ((a - 1 : ℕ) : ℤ) = u ^ 2 + v ^ 2 := by
      rw [Nat.cast_sub hap.one_le, huv]; push_cast; ring
    refine ⟨u * x - v * y, u * y + v * x, ?_⟩
    push_cast
    rw [h1, hxy]
    ring
