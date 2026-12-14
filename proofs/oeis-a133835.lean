import OMAStatements.S_oeis_a133835

open OMA.S_oeis_a133835

/-! Every admissible seed's sequence passes through a large prime containing every
decimal digit at least twice (Dirichlet's theorem for primes ending in a block that
holds each digit twice), so it meets the sequence from 11. Same argument as the
merged proof of A131194, with two shared digits instead of three. -/

private theorem universal_prime (N : ℕ) :
    ∃ q : ℕ, N < q ∧ q.Prime ∧
      ∀ d : ℕ, d < 10 → 2 ≤ (Nat.digits 10 q).count d := by
  obtain ⟨q, hN, hq, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N
      (q := 10 ^ 21) (a := 123456789012345678901)
      (by decide) (by decide)
  refine ⟨q, hN, hq, ?_⟩
  have hrem : q % 10 ^ 21 = 123456789012345678901 := Eq.trans hmod (by decide)
  have heq : 123456789012345678901 + 10 ^ 21 * (q / 10 ^ 21) = q := by
    rw [← hrem]
    exact Nat.mod_add_div q (10 ^ 21)
  have hS : ∀ d < 10, 2 ≤ (Nat.digits 10 123456789012345678901).count d := by
    intro d hd
    interval_cases d <;> decide
  intro d hd
  have hds : Nat.digits 10 q =
      Nat.digits 10 123456789012345678901 ++ Nat.digits 10 (q / 10 ^ 21) := by
    rw [Nat.digits_append_digits (by decide),
      show (Nat.digits 10 123456789012345678901).length = 21 from by decide, heq]
  rw [hds, List.count_append]
  have := hS d hd
  omega

/-- The first two decimal digits, with multiplicity, occur in both numbers. -/
private lemma common (p q : ℕ) (hp : 10 ≤ p)
    (hq : ∀ d : ℕ, d < 10 → 2 ≤ (Nat.digits 10 q).count d) :
    2 ≤ commonDigitCount p q := by
  let ds := (Nat.digits 10 p).take 2
  have hs : ds.Sublist (Nat.digits 10 p) := List.take_sublist ..
  have hl : ds.length = 2 := by
    change ((Nat.digits 10 p).take 2).length = 2
    rw [List.length_take, min_eq_left]
    exact (Nat.lt_digits_length_iff (by decide) p).2 (by simpa using hp)
  have hc : (∑ d ∈ Finset.range 10, ds.count d) = ds.length := by
    simpa only [Multiset.coe_count, Multiset.coe_card] using
      Multiset.sum_count_eq_card (s := Finset.range 10) (m := (ds : Multiset ℕ))
        (fun d hd => Finset.mem_range.mpr (Nat.digits_lt_base (by decide) (hs.subset (by simpa using hd))))
  rw [← hl, ← hc]
  exact Finset.sum_le_sum fun d hd =>
    le_min (hs.count_le d) (List.count_le_length.trans (by simpa only [hl] using hq d (Finset.mem_range.mp hd)))

private lemma term_next (seed i : ℕ) :
    term (nextPrime seed) i =
      term seed (i + 1) := by
  induction i with
  | zero => rfl
  | succ i hi =>
    simp only [term, hi]

private lemma reaches (q seed : ℕ) (hq : q.Prime) (hs : 10 ≤ seed) (hsq : seed ≤ q)
    (hcommon : ∀ p : ℕ, 10 ≤ p → 2 ≤ commonDigitCount p q) :
    ∃ i, term seed i = q := by
  induction h : q - seed using Nat.strong_induction_on generalizing seed with
  | h d ih =>
    by_cases heq : seed = q
    · exact ⟨0, heq⟩
    let S : Set ℕ := {r | seed < r ∧ r.Prime ∧
      2 ≤ commonDigitCount seed r}
    have hmemq : q ∈ S := ⟨by omega, hq, hcommon seed hs⟩
    have hmem : nextPrime seed ∈ S := Nat.sInf_mem ⟨q, hmemq⟩
    have hnext : nextPrime seed ≤ q := csInf_le' hmemq
    have hlt := hmem.1
    obtain ⟨i, hi⟩ := ih (q - nextPrime seed) (by omega)
      (nextPrime seed) (by omega) hnext rfl
    exact ⟨i + 1, (term_next seed i).symm.trans hi⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a133835.main := by
  intro seed _ hseed
  obtain ⟨q, hbound, hprime, hcounts⟩ := universal_prime (max seed 11)
  have hcommon : ∀ p : ℕ, 10 ≤ p →
      2 ≤ commonDigitCount p q :=
    fun p hp => common p q hp hcounts
  obtain ⟨i, hi⟩ := reaches q seed hprime hseed
    ((le_max_left seed 11).trans hbound.le) hcommon
  obtain ⟨j, hj⟩ := reaches q 11 hprime (by decide)
    ((le_max_right seed 11).trans hbound.le) hcommon
  refine ⟨i, j, ?_, hi.trans hj.symm⟩
  simpa only [hi] using hprime
