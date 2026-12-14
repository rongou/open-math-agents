-- Credit: @MBimrose
import OMAStatements.S_oeis_a365259

-- Reduction oeis-a365259.R2 of oeis-a365259
-- `main` from `p`-clean density alone.
-- Reuses our proof proofs/oeis-a365259.R1.H2.lean (the clean/candidate counting argument) and
-- proofs/oeis-a365259.R1.H1.lean (all multiples of `p` from clean density); the lemmas are
-- reproduced below because those are proof files, not importable modules.

namespace OMA.R_oeis_a365259_R2

open OMA.S_oeis_a365259 (Eligible)

/-- `H1`: a sequence satisfying the greedy clauses of A365259 at every position `n ≥ 3` exists.
This is the existence half of the target (which additionally asserts that the sequence is a
permutation); it says nothing about which values occur. -/
def H1 : Prop :=
  ∃ a : ℕ → ℕ, a 1 = 1 ∧ a 2 = 2 ∧
    (∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))

/-- `H2`: **`p`-clean density** for every greedy sequence -- for every prime `p` and every bound `N`
there is a position `n > N` at which `p` divides the previous term and every term queued at `n`.

This mentions neither surjectivity of the sequence nor the "unused" clause of `Eligible`, so it is
strictly weaker than the target and does not restate it.  At such a position every unused multiple
of `p` is an eligible value, which bounds the greedy value by the least unused multiple. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 1 = 1 → a 2 = 2 →
    (∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n)) →
    ∀ p : ℕ, p.Prime → ∀ N : ℕ, ∃ n, N < n ∧ 3 ≤ n ∧ p ∣ a (n - 1) ∧
      ∀ i, 2 ≤ i → i < n → i + a i = n → p ∣ a i

/-- The greedy A365259 sequence is a permutation of the positive integers, given `p`-clean density. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365259.main := by
  rintro ⟨a, h1, h2, hmin⟩ hdens
  have hdens := hdens a h1 h2 hmin
  refine ⟨a, h1, h2, hmin, ?_⟩
  -- distinct positions below `n` carry distinct values (the "unused" clause of `Eligible`)
  have hinj : ∀ i j : ℕ, 0 < i → i < j → a i ≠ a j := by
    intro i j hi hij
    by_cases hj : 3 ≤ j
    · exact ((hmin j hj).1 : Eligible a j (a j)).2.1 i hi hij
    · have ei : i = 1 := by omega
      have ej : j = 2 := by omega
      simp [ei, ej, h1, h2]
  -- every positive multiple of every prime occurs
  have hmult : ∀ p k : ℕ, p.Prime → 0 < k → ∃ i, 0 < i ∧ a i = k * p := by
    intro p k hp hk
    by_contra! hcon
    -- at a `p`-clean position the unused multiple `k * p` is eligible
    have helig : ∀ n : ℕ, 3 ≤ n → p ∣ a (n - 1) →
        (∀ i, 2 ≤ i → i < n → i + a i = n → p ∣ a i) → Eligible a n (k * p) := by
      intro n _ hprev hq
      have hkp : 0 < k * p := Nat.mul_pos hk hp.pos
      refine ⟨hkp, fun i hi _ => fun h => hcon i hi h, ?_, ?_⟩
      · have hd : p ∣ Nat.gcd (a (n - 1)) (k * p) :=
          Nat.dvd_gcd hprev (Dvd.dvd.mul_left dvd_rfl k)
        exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hkp) hd)
      · intro i hi hin hs
        have hd : p ∣ Nat.gcd (a i) (k * p) :=
          Nat.dvd_gcd (hq i hi hin hs) (Dvd.dvd.mul_left dvd_rfl k)
        exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hkp) hd)
    -- so all `p`-clean positions carry one of the finitely many values `1, …, k * p`
    have hfin : Set.Finite {n : ℕ | 3 ≤ n ∧ p ∣ a (n - 1) ∧
        ∀ i, 2 ≤ i → i < n → i + a i = n → p ∣ a i} := by
      have hmaps : Set.MapsTo a {n : ℕ | 3 ≤ n ∧ p ∣ a (n - 1) ∧
          ∀ i, 2 ≤ i → i < n → i + a i = n → p ∣ a i}
          (↑(Finset.Icc 1 (k * p)) : Set ℕ) := by
        rintro n ⟨hn3, hprev, hq⟩
        have hpos : 0 < a n := ((hmin n hn3).1 : Eligible a n (a n)).1
        have hle : a n ≤ k * p := (hmin n hn3).2 (helig n hn3 hprev hq)
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hpos, hle⟩)
      have hinjOn : Set.InjOn a {n : ℕ | 3 ≤ n ∧ p ∣ a (n - 1) ∧
          ∀ i, 2 ≤ i → i < n → i + a i = n → p ∣ a i} := by
        rintro x ⟨hx3, _⟩ y ⟨hy3, _⟩ hxy
        rcases Nat.lt_trichotomy x y with h | h | h
        · exact absurd hxy (hinj x y (by omega) h)
        · exact h
        · exact absurd hxy.symm (hinj y x (by omega) h)
      exact Set.Finite.of_injOn hmaps hinjOn (Finset.finite_toSet _)
    obtain ⟨B, hB⟩ := hfin.bddAbove
    obtain ⟨n, hnB, hn3, hprev, hq⟩ := hdens p hp B
    exact absurd (hB ⟨hn3, hprev, hq⟩) (not_le_of_gt hnB)
  -- so every positive integer occurs, at a unique positive position
  intro m hm
  have hex : ∃ i, 0 < i ∧ a i = m := by
    rcases Nat.lt_or_ge 1 m with hm1 | hm1
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
      have hk : 0 < m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
      obtain ⟨i, hi, hgi⟩ := hmult p (m / p) hp hk
      exact ⟨i, hi, by rw [hgi, Nat.div_mul_cancel hpm]⟩
    · have hone : m = 1 := by omega
      exact ⟨1, by omega, by rw [hone]; exact h1⟩
  obtain ⟨i, hi, he⟩ := hex
  refine ⟨i, ⟨hi, he⟩, fun j hj => ?_⟩
  rcases lt_trichotomy j i with h | h | h
  · exact (hinj j i hj.1 h (hj.2.trans he.symm)).elim
  · exact h
  · exact (hinj i j hi h (he.trans hj.2.symm)).elim

end OMA.R_oeis_a365259_R2
