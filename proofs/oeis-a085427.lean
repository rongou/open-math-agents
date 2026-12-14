import OMAStatements.S_oeis_a085427

-- Repeated squaring and its cast lemma adapted from the previous disproof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/oeis-a085427.lean#L3-L9 (via LTS Wiki)
def sr (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => sr m n (x ^ 2 % m)

theorem ss (m : ℕ) : ∀ n x, (sr m n x : ZMod m) = x ^ 2 ^ n
  | 0, x => by simp [sr]
  | n + 1, x => by rw [sr, ss, ZMod.natCast_mod, Nat.cast_pow, ← pow_mul, pow_succ']

theorem fermat (k n : ℕ) (hk : 0 < k) (hp : (k * 2 ^ n - 1).Prime) :
    let p := k * 2 ^ n - 1
    sr p n (3 ^ k) % p = 3 ^ 2 % p := by
  intro p
  have : Fact p.Prime := ⟨hp⟩
  have e := ss p n (3 ^ k)
  have he : k * 2 ^ n = p + 1 := (Nat.sub_add_cancel (Nat.mul_pos hk (pow_pos two_pos n))).symm
  rw [Nat.cast_pow, ← pow_mul, he, pow_succ, ZMod.pow_card, ← sq, ← Nat.cast_pow] at e
  simpa only [ZMod.val_natCast] using congrArg ZMod.val e

-- T. D. Noe's counterexample. Every multiplier fails the same Fermat test.
set_option maxHeartbeats 2000000 in
theorem table624 (b : Fin 26) : ∀ i : Fin 72,
    let k := 72 * b.val + i.val
    let p := k * 2 ^ 624 - 1
    sr p 624 (3 ^ k) % p ≠ 3 ^ 2 % p := by
  fin_cases b <;> decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a085427.main) := by
  intro h
  obtain ⟨k, hk, lt, hp⟩ := h 624 (by decide)
  have t := table624 ⟨k / 72, by omega⟩ ⟨k % 72, by omega⟩
  dsimp only at t
  rw [Nat.div_add_mod] at t
  exact t (fermat k 624 hk hp)
