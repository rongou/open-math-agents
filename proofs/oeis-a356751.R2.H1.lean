import OMAReductions.R_oeis_a356751_R2

open OMA.S_oeis_a356751

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
   269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma smallPrimes_spec :
    ∀ p : Fin 378, p.val ∈ smallPrimes ↔ p.val.Prime := by
  decide +kernel

private def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes.all (fun p => decide (p ∣ n → n < p * p))

private lemma primeTest_spec (n : ℕ) (hn : n < 378 * 378) :
    primeTest n = true ↔ n.Prime := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hn2, h⟩
    by_contra hnp
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hsq : n.minFac * n.minFac ≤ n := by
      simpa only [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hbound : n.minFac < 378 := by
      by_contra! hlarge
      exact (not_le_of_gt hn) ((Nat.mul_le_mul hlarge hlarge).trans hsq)
    have hmem : n.minFac ∈ smallPrimes := (smallPrimes_spec ⟨n.minFac, hbound⟩).mpr hp
    exact (not_lt_of_ge hsq) (h _ hmem (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro p hmem hd
    rcases (Nat.dvd_prime hp).mp hd with h | rfl
    · subst p
      exact False.elim ((by decide : 1 ∉ smallPrimes) hmem)
    · simpa only [one_mul] using mul_lt_mul_of_pos_right hp.one_lt hp.pos

-- OEIS A356751 gives the count by direct enumeration. This version enumerates it
-- using only the possible least prime factors of a value in the finite range.
private def testTerm (m : ℕ) : Prop :=
  0 < m ∧ m < 2 * ((Finset.Icc 1 m).filter (fun x => primeTest (x ^ 2 - x + m) = true)).card

private instance (m : ℕ) : Decidable (testTerm m) := by
  unfold testTerm
  infer_instance

private lemma term_iff (m : ℕ) (hm : m ≤ 377) : T m ↔ testTerm m := by
  have hfilter : ((Finset.Icc 1 m).filter (fun x => (x ^ 2 - x + m).Prime)) =
      (Finset.Icc 1 m).filter (fun x => primeTest (x ^ 2 - x + m) = true) := by
    apply Finset.filter_congr
    intro x hx
    have hsq : x ^ 2 ≤ 377 ^ 2 := Nat.pow_le_pow_left ((Finset.mem_Icc.mp hx).2.trans hm) 2
    exact (primeTest_spec _ (by omega)).symm
  unfold T testTerm
  rw [hfilter]

private def terms : Finset ℕ :=
  {3, 5, 7, 11, 17, 41, 47, 59, 67, 101, 107, 161, 221, 227, 347, 377}

-- The reduction already excludes positive even numbers and multiples of 3 above 3.
-- Check the two remaining residue classes up to the stated bound.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma one_band :
    ∀ i : Fin 63, testTerm (6 * i.val + 1) ↔ 6 * i.val + 1 ∈ terms := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma five_band :
    ∀ i : Fin 63, testTerm (6 * i.val + 5) ↔ 6 * i.val + 5 ∈ terms := by
  decide +kernel

private lemma term_residues :
    ∀ i : ↥terms, i.val = 3 ∨ i.val % 6 = 1 ∨ i.val % 6 = 5 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a356751_R2.H1 := by
  intro m hm
  have hset : (terms : Set ℕ) =
      ({3, 5, 7, 11, 17, 41, 47, 59, 67, 101, 107, 161, 221, 227, 347, 377} : Set ℕ) := by
    ext i
    simp [terms]
  rw [← hset]
  change T m ↔ m ∈ terms
  by_cases hm3 : m = 3
  · subst m
    rw [term_iff 3 hm]
    decide +kernel
  by_cases hm0 : m = 0
  · subst m
    rw [term_iff 0 hm]
    decide +kernel
  by_cases h1 : m % 6 = 1
  · rw [term_iff m hm]
    let i : Fin 63 := ⟨m / 6, by omega⟩
    have hi : 6 * i.val + 1 = m := by
      dsimp [i]
      omega
    simpa only [hi] using one_band i
  by_cases h5 : m % 6 = 5
  · rw [term_iff m hm]
    let i : Fin 63 := ⟨m / 6, by omega⟩
    have hi : 6 * i.val + 5 = m := by
      dsimp [i]
      omega
    simpa only [hi] using five_band i
  have hnotmem : m ∉ terms := by
    intro ht
    rcases term_residues ⟨m, ht⟩ with h | h | h
    · exact hm3 h
    · exact h1 h
    · exact h5 h
  have hnot : ¬ T m := by
    by_cases he : m % 2 = 0
    · exact OMA.R_oeis_a356751_R2.even_not_term m (by omega) (Nat.even_iff.mpr he)
    · have hd : 3 ∣ m := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      exact OMA.R_oeis_a356751_R2.three_dvd_not_term m (by omega) hd
  exact iff_of_false hnot hnotmem
