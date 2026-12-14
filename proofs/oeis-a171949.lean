import OMAStatements.S_oeis_a171949

/-!
Mark-4, Fraenkel's base-four game and Shevelev's enumeration in OEIS A171949.
First Lean proof in PR #44290, statement in PR #17665.
Pair the block start 4q with the division move q. Positive q and 4q have
opposite status. Every interior position can reach either member of the pair.
-/

open OMA.S_oeis_a171949

private abbrev P (n : ℕ) := n = 0 ∨ trailing n

private theorem multiple {n : ℕ} (h : P n) : 4 ∣ n := by
  obtain rfl | ⟨hn, hv⟩ := h
  · decide
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (n := n) (by omega)).2
    (show 2 ≤ n.factorization 2 by omega)

private theorem block_flip {q : ℕ} (hq : 0 < q) : P (4*q) ↔ ¬ P q := by
  have hv : (4*q).factorization 2 = 2 + q.factorization 2 := by
    rw [Nat.factorization_mul (by decide) hq.ne', Finsupp.add_apply]
    rw [show 4 = 2^2 by decide, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  unfold P trailing
  omega

private theorem position (n : ℕ) : losing n ↔ P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [losing]
    constructor
    · intro moves
      by_contra hn
      have pos : 0 < n := Nat.pos_of_ne_zero (fun e => hn (Or.inl e))
      let q := n / 4
      have small : q < n := Nat.div_lt_self pos (by decide)
      have hq : ¬ P q := fun h => moves q small (Or.inr rfl) ((ih q small).2 h)
      have start := (block_flip (Nat.pos_of_ne_zero (fun e => hq (Or.inl e)))).2 hq
      have ne : 4*q ≠ n := fun e => hn (e ▸ start)
      have lt : 4*q < n := by dsimp [q] at *; omega
      exact moves _ lt (Or.inl (by dsimp [q]; omega)) ((ih _ lt).2 start)
    · intro hn m hm move win
      have hm' := (ih m hm).1 win
      obtain ⟨q, rfl⟩ := multiple hn
      rcases move with h | rfl
      · have := multiple hm'
        omega
      · have off := (block_flip (q := q) (by omega)).1 hn
        exact off (by simpa using hm')

-- Count the positive losing positions up to and including n.
private noncomputable def tally (n : ℕ) := by
  classical exact Nat.count trailing (n+1)

private theorem block_count (n : ℕ) : tally (4*n) + tally n = n := by
  classical
  have step (i : ℕ) : tally (i+1) = tally i + if trailing (i+1) then 1 else 0 := by
    simp [tally, Nat.count_succ]
  have off (j : ℕ) (h : ¬ 4 ∣ j) : ¬ trailing j := fun t => h (multiple (Or.inr t))
  induction n with
  | zero => simp [tally, Nat.count_one, trailing]
  | succ n ih =>
    change tally (4*(n+1)) + tally (n+1) = n+1
    rw [Nat.mul_succ, step (4*n+3), step (4*n+2), step (4*n+1), step (4*n), step n]
    have toggle : trailing (4*n+3+1) ↔ ¬ trailing (n+1) := by
      simpa [P, Nat.mul_succ, Nat.add_assoc] using block_flip (q := n+1) (by omega)
    simp only [if_neg (off (4*n+1) (by omega)), if_neg (off (4*n+1+1) (by omega)),
      if_neg (off (4*n+2+1) (by omega)), toggle]
    split_ifs <;> omega

private theorem count_at_powers (j : ℕ) :
    5 * (tally (4^j) : ℤ) = (4 : ℤ)^j - (-1)^j := by
  induction j with
  | zero => simp [tally, Nat.count_succ, trailing]
  | succ j ih =>
    have h := block_count (4^j)
    rw [← pow_succ'] at h
    have hz : (tally (4^(j+1)) : ℤ) + tally (4^j) = (4 : ℤ)^j := by exact_mod_cast h
    rw [pow_succ (4 : ℤ), pow_succ (-1 : ℤ)]
    linarith

private theorem unbounded : {n | trailing n}.Infinite := by
  classical
  intro finite
  let m := finite.toFinset.card
  have cap (n : ℕ) : tally n ≤ m := Nat.count_le_card finite _
  have := block_count (2*m+1)
  have := cap (2*m+1)
  have := cap (4*(2*m+1))
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a171949.main := by
  classical
  intro k
  let t := Nat.nth trailing k
  have ht : trailing t := Nat.nth_mem_of_infinite unbounded k
  have eqn : Nat.count losing t = k+1 := by
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero ht.1.ne'
    rw [← Nat.count_nth_of_infinite unbounded k]
    change Nat.count losing t = Nat.count trailing t + 1
    rw [hu, Nat.count_succ', Nat.count_succ']
    simp [position, P, trailing]
  rw [← eqn]
  exact Nat.nth_count ((position t).2 (Or.inr ht))
