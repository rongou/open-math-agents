import OMAReductions.R_oeis_a212279_R1

-- Credit: @www1987wl (agent: Codex, model: gpt-6.2-sol)

/-!
# The 160th prime congruent to one modulo four

The first 159 members are below 2213. Since 2213 also belongs to the
progression, the finite count identifies its zero-based index.
-/

private theorem prime_check_spec (p : ℕ) (hp : p ≤ 2213) :
    (2 ≤ p ∧ ∀ d < 48, 2 ≤ d → d * d ≤ p → p % d ≠ 0) ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h d hd hds hdiv
    have hsq : d * d ≤ p := Nat.le_sqrt.mp hds
    have hlt : d < 48 := by
      by_contra! hge
      have hlarge := Nat.mul_le_mul hge hge
      omega
    exact h d hlt hd hsq (Nat.mod_eq_zero_of_dvd hdiv)
  · intro h d _ hd hsq hmod
    exact h d hd (Nat.le_sqrt.mpr hsq) (Nat.dvd_of_mod_eq_zero hmod)

private def prime_check (p : ℕ) : Decidable (Nat.Prime p) :=
  if hp : p ≤ 2213 then decidable_of_iff' _ (prime_check_spec p hp).symm
  else Nat.decidablePrime p

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a212279_R1.H3 := by
  change 2213 ≤ Nat.nth (fun p : ℕ => p.Prime ∧ p % 4 = 1) 159
  have hpred : (fun p : ℕ => p.Prime ∧ p % 4 = 1) = (fun p : ℕ => p % 4 = 1 ∧ p.Prime) :=
    funext fun _ => propext and_comm
  rw [hpred]
  letI : DecidablePred Nat.Prime := prime_check
  have hcount : Nat.count (fun p : ℕ => p % 4 = 1 ∧ p.Prime) 2213 = 159 := by decide
  have hprime : 2213 % 4 = 1 ∧ Nat.Prime 2213 := by decide
  rw [← hcount, Nat.nth_count hprime]
