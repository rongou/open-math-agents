import OMAReductions.R_mse_1348354_R1

-- Step mse-1348354.R1.H1: hypothesis H1 of reduction mse-1348354.R1
-- Credit: @MMace31
-- H1 := ∀ n m, n ≤ 150 → n.factorial + 1 = m ^ 2 → n = 4 ∨ n = 5 ∨ n = 7
-- For every other n ≤ 150 some modulus q < 200 has n! + 1 a non-square mod q (checked numerically:
-- q ≤ 173 suffices). The kernel computes n! mod q with facmod, linked to Nat.factorial by facmod_eq.

namespace OMA.MSE1348354H1

/-- `n! mod q`, computed by reducing mod q at each step. -/
def facmod (q : ℕ) : ℕ → ℕ
  | 0 => 1 % q
  | n + 1 => (n + 1) * facmod q n % q

theorem facmod_eq (q : ℕ) : ∀ n, facmod q n = n.factorial % q := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [facmod, ih, Nat.factorial_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- No residue `x < q` has `x * x ≡ n! + 1 (mod q)`. -/
def nonsq (n q : ℕ) : Bool :=
  (List.range q).all (fun x => x * x % q != (facmod q n + 1) % q)

theorem witnesses : ∀ n, n < 151 → n ≠ 4 → n ≠ 5 → n ≠ 7 →
    ∃ q, q < 200 ∧ 0 < q ∧ nonsq n q = true := by
  decide +kernel

end OMA.MSE1348354H1

theorem OMA.solution : OMA.R_mse_1348354_R1.H1 := by
  intro n m hn h
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨q, -, hq, hs⟩ := OMA.MSE1348354H1.witnesses n (by omega) hne.1 hne.2.1 hne.2.2
  simp only [OMA.MSE1348354H1.nonsq, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq,
    OMA.MSE1348354H1.facmod_eq] at hs
  apply hs (m % q) (Nat.mod_lt _ hq)
  rw [← Nat.mul_mod, ← sq, ← h]
  exact (Nat.mod_add_mod _ _ _).symm
