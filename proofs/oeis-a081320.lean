import OMAStatements.S_oeis_a081320

open OMA.S_oeis_a081320

-- Uses Charles R. Greathouse IV's strong-divisibility argument from OEIS.
-- The first Lean proof is credited to @bnb9001 in PR #29067.
private lemma index_gcd (n : ℕ) (hn : n % 12 ≠ 0) :
    a n = smooth3Part (Nat.fib ((n % 12).gcd 12)) := by
  have hg : (n % 12).gcd 12 = n.gcd 12 :=
    (Nat.gcd_rec 12 n).symm.trans (Nat.gcd_comm 12 n)
  have table : ∀ r : Fin 12, r.val ≠ 0 →
      ((r.val.gcd 12).fib).factorization 2 < (Nat.fib 12).factorization 2 ∧
      ((r.val.gcd 12).fib).factorization 3 < (Nat.fib 12).factorization 3 := by
    decide +kernel
  obtain ⟨h₂, h₃⟩ := table ⟨n % 12, Nat.mod_lt _ (by decide)⟩ hn
  simp only [hg, Nat.fib_gcd] at h₂ h₃ ⊢
  have hf := Nat.factorization_gcd (Nat.fib_pos.mpr (by omega : 0 < n)).ne'
    (by decide : Nat.fib 12 ≠ 0)
  have keep (p : ℕ) (h : (n.fib.gcd (Nat.fib 12)).factorization p <
      (Nat.fib 12).factorization p) :
      n.fib.factorization p = (n.fib.gcd (Nat.fib 12)).factorization p := by
    have hp := congrArg (fun f : ℕ →₀ ℕ => f p) hf
    change (n.fib.gcd (Nat.fib 12)).factorization p =
      min (n.fib.factorization p) ((Nat.fib 12).factorization p) at hp
    omega
  simp only [a, smooth3Part, keep 2 h₂, keep 3 h₃]

theorem OMA.solution : type_of% @OMA.S_oeis_a081320.main := by
  intro n hn hmod
  rw [index_gcd n hmod, index_gcd (n - 12) (by omega), show n % 12 = (n - 12) % 12 by omega]
