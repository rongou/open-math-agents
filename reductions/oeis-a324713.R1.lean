import OMAStatements.S_oeis_a324713

/-!
The even-perfect-number classification below is adapted from Aaron Anderson's
Lean proof in Mathlib's Archive/Wiedijk100Theorems/PerfectNumbers.lean
(Copyright 2020 Aaron Anderson, Apache-2.0).
-/

namespace A324713EvenPerfect

open ArithmeticFunction Finset
open scoped sigma

theorem sigma_two_pow_eq_mersenne_succ (k : ℕ) : σ 1 (2 ^ k) = mersenne (k + 1) := by
  simp_rw [sigma_one_apply, mersenne, ← one_add_one_eq_two, ← geom_sum_mul_add 1 (k + 1)]
  norm_num

theorem eq_two_pow_mul_odd {n : ℕ} (hpos : 0 < n) : ∃ k m : ℕ, n = 2 ^ k * m ∧ ¬Even m := by
  have h := Nat.finiteMultiplicity_iff.2 ⟨Nat.prime_two.ne_one, hpos⟩
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 n
  use multiplicity 2 n, m
  refine ⟨hm, ?_⟩
  rw [even_iff_two_dvd]
  have hg := h.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  contrapose hg
  rcases hg with ⟨k, rfl⟩
  apply Dvd.intro k
  rw [pow_succ, mul_assoc, ← hm]

/-- **Perfect Number Theorem**: Euler's theorem that even perfect numbers can be factored as a
  power of two times a Mersenne prime. -/
theorem eq_two_pow_mul_prime_mersenne_of_even_perfect {n : ℕ} (ev : Even n) (perf : Nat.Perfect n) :
    ∃ k : ℕ, Nat.Prime (mersenne (k + 1)) ∧ n = 2 ^ k * mersenne (k + 1) := by
  have hpos := perf.2
  rcases eq_two_pow_mul_odd hpos with ⟨k, m, rfl, hm⟩
  use k
  rw [even_iff_two_dvd] at hm
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_pow_of_not_dvd hm).symm,
    sigma_two_pow_eq_mersenne_succ, ← mul_assoc, ← pow_succ'] at perf
  obtain ⟨j, rfl⟩ := ((Odd.coprime_two_right (by simp)).pow_right _).dvd_of_dvd_mul_left
    (Dvd.intro _ perf)
  rw [← mul_assoc, mul_comm _ (mersenne _), mul_assoc] at perf
  have h := mul_left_cancel₀ (by positivity) perf
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, ← succ_mersenne, add_mul,
    one_mul, add_comm] at h
  have hj := add_left_cancel h
  cases Nat.sum_properDivisors_dvd (by rw [hj]; apply Dvd.intro_left (mersenne (k + 1)) rfl) with
  | inl h_1 =>
    have j1 : j = 1 := Eq.trans hj.symm h_1
    rw [j1, mul_one, Nat.sum_properDivisors_eq_one_iff_prime] at h_1
    simp [h_1, j1]
  | inr h_1 =>
    have jcon := Eq.trans hj.symm h_1
    rw [← one_mul j, ← mul_assoc, mul_one] at jcon
    have jcon2 := mul_right_cancel₀ ?_ jcon
    · exfalso
      match k with
      | 0 =>
        apply hm
        rw [← jcon2, pow_zero, one_mul, one_mul] at ev
        rw [← jcon2, one_mul]
        exact even_iff_two_dvd.mp ev
      | .succ k =>
        apply ne_of_lt _ jcon2
        rw [mersenne, ← Nat.pred_eq_sub_one, Nat.lt_pred_iff, ← pow_one (Nat.succ 1)]
        apply pow_lt_pow_right₀ (Nat.lt_succ_self 1) (Nat.succ_lt_succ k.succ_pos)
    contrapose hm
    simp [hm]


end A324713EvenPerfect

open OMA.S_oeis_a324713

namespace PerfectEncoding

theorem indices_sorted {l : List ℕ} (h : l.SortedLE) :
    (l.mapIdx fun i p => i + p.primeCounting').SortedLT := by
  rw [List.sortedLT_iff_getElem_lt_getElem_of_lt]
  intro i j hi hj hij
  have hi' : i < l.length := by simpa using hi
  have hj' : j < l.length := by simpa using hj
  have hz := Nat.monotone_primeCounting' (h.getElem_le_getElem_of_le (hi := hi') (hj := hj') hij.le)
  simp only [List.getElem_mapIdx]
  omega

theorem primes_indices {l : List ℕ} (h : ∀ p ∈ l, Nat.Prime p) :
    (l.mapIdx (fun i p => i + p.primeCounting')).mapIdx
      (fun i e => Nat.nth Nat.Prime (e - i)) = l := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hp := h l[i] (List.getElem_mem hj)
    simp only [List.getElem_mapIdx, Nat.add_sub_cancel_left]
    exact Nat.nth_count hp

theorem encoded_as_bits (n : ℕ) :
    encoded n = ((n.primeFactorsList.mapIdx fun i p => i + p.primeCounting').map
      fun e => 2 ^ e).sum := by
  rw [encoded]
  congr 1
  apply List.ext_getElem <;> simp

theorem encoded_indices (n : ℕ) :
    (encoded n).bitIndices = n.primeFactorsList.mapIdx (fun i p => i + p.primeCounting') := by
  rw [encoded_as_bits]
  exact Nat.bitIndices_sum_map_two_pow (indices_sorted (Nat.primeFactorsList_sorted n))

theorem encoded_inj {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (he : encoded n = encoded m) :
    n = m := by
  have hs := congrArg Nat.bitIndices he
  simp only [encoded_indices] at hs
  have hpr := congrArg (fun l : List ℕ => l.mapIdx (fun i e => Nat.nth Nat.Prime (e - i))) hs
  rw [primes_indices (fun _ => Nat.prime_of_mem_primeFactorsList),
    primes_indices (fun _ => Nat.prime_of_mem_primeFactorsList)] at hpr
  rw [← Nat.prod_primeFactorsList hn, ← Nat.prod_primeFactorsList hm, hpr]

theorem geom_sum (k r : ℕ) :
    ((List.range r).map fun i => 2 ^ (i + k)).sum = 2 ^ k * mersenne r := by
  induction r with
  | zero => simp [mersenne]
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [pow_add, mersenne, mersenne, pow_succ]
    have hp : 0 < 2 ^ r := by positivity
    have hsub : 2 ^ r * 2 - 1 = (2 ^ r - 1) + 2 ^ r := by omega
    rw [hsub, Nat.mul_add, mul_comm (2 ^ r)]

theorem encode_prime_power (k r : ℕ) :
    encoded ((Nat.nth Nat.Prime k) ^ r) = 2 ^ k * mersenne r := by
  rw [encoded_as_bits, (Nat.prime_nth_prime k).primeFactorsList_pow, ← geom_sum]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem pos_encoded {n : ℕ} (hn : 1 < n) : 0 < encoded n := by
  rw [encoded]
  cases h : n.primeFactorsList with
  | nil => exact False.elim (Nat.primeFactorsList_ne_nil n |>.mpr hn <| h)
  | cons p l => simp [List.mapIdx_cons]

theorem zero_iff_perfect {n : ℕ} (hn : 1 < n) : a n = 0 ↔ (encoded n).Perfect := by
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul (pos_encoded hn), a]
  change (2 * encoded n ^^^ ∑ d ∈ (encoded n).divisors, d) = 0 ↔ _
  rw [xor_eq_zero_iff, eq_comm]

end PerfectEncoding


namespace PerfectNumberResidues

open scoped BigOperators

private theorem sum_divisors_pair_zero {n modulus : ℕ}
    (pairs : ∀ a b : ZMod modulus, a * b = n → a + b = 0 ∧ a ≠ b) :
    ((∑ d ∈ n.divisors, d : ℕ) : ZMod modulus) = 0 := by
  have sum_zero : ∑ p ∈ n.divisorsAntidiagonal, (p.1 : ZMod modulus) = 0 := by
    have checked (p : ℕ × ℕ) (hp : p ∈ n.divisorsAntidiagonal) :
        (p.1 : ZMod modulus) + p.2 = 0 ∧ (p.1 : ZMod modulus) ≠ p.2 := by
      apply pairs
      rw [← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1]
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_
      (fun p hp => Nat.swap_mem_divisorsAntidiagonal.mpr hp) (fun _ _ => rfl)
    · exact fun p hp => (checked p hp).1
    · intro p hp _ same
      have h : p.1 = p.2 := (congrArg Prod.fst same).symm
      exact (checked p hp).2 (congrArg (fun d : ℕ => (d : ZMod modulus)) h)
  rw [← Nat.map_div_right_divisors, Finset.sum_map] at sum_zero
  change (∑ d ∈ n.divisors, (d : ZMod modulus)) = 0 at sum_zero
  simpa only [Nat.cast_sum] using sum_zero

private theorem odd_perfect_mod_four {n : ℕ} (hperf : n.Perfect) (hodd : Odd n) :
    n % 4 = 1 := by
  have parity : n % 2 = 1 := Nat.odd_iff.mp hodd
  by_contra hn
  have hn3 : (n : ZMod 4) = (3 : ℕ) :=
    (ZMod.natCast_eq_natCast_iff' n 3 4).2 (by omega)
  have pairs : ∀ a b : ZMod 4, a * b = (3 : ℕ) → a + b = 0 ∧ a ≠ b := by decide
  have hz := sum_divisors_pair_zero (n := n) (modulus := 4) (by simpa only [hn3] using pairs)
  rw [(Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf] at hz
  have hzero := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff (2 * n) 4).mp hz)
  omega

private theorem perfect_mod_three {n : ℕ} (hperf : n.Perfect) (h3 : ¬ 3 ∣ n) :
    n % 3 = 1 := by
  have hNZ : n % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  by_contra hn
  have hn2 : (n : ZMod 3) = (2 : ℕ) :=
    (ZMod.natCast_eq_natCast_iff' n 2 3).2 (by omega)
  have pairs : ∀ a b : ZMod 3, a * b = (2 : ℕ) → a + b = 0 ∧ a ≠ b := by decide
  have hz := sum_divisors_pair_zero (n := n) (modulus := 3) (by simpa only [hn2] using pairs)
  rw [(Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf] at hz
  have hzero := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff (2 * n) 3).mp hz)
  omega

private theorem nine_dvd_odd_perfect {n : ℕ} (hperf : n.Perfect) (hodd : Odd n)
    (hthree : 3 ∣ n) : 9 ∣ n := by
  by_contra h9
  obtain ⟨m, hm⟩ := hthree
  have not_dvd : ¬ 3 ∣ m := by
    rintro ⟨k, hk⟩
    exact h9 ⟨k, by rw [hm, hk]; ring⟩
  have coprime := Nat.prime_three.coprime_iff_not_dvd.mpr not_dvd
  have hs : ArithmeticFunction.sigma 1 n = 2 * n := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hs3 : ArithmeticFunction.sigma 1 3 = 4 := by
    norm_num [ArithmeticFunction.sigma_one_apply, Nat.prime_three.divisors]
  have hfour : 4 ∣ ArithmeticFunction.sigma 1 n := by
    rw [hm, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime coprime, hs3]
    exact dvd_mul_right _ _
  rw [hs] at hfour
  have hz := Nat.mod_eq_zero_of_dvd hfour
  have parity : n % 2 = 1 := Nat.odd_iff.mp hodd
  omega

/-- Touchard's necessary residue classes for an odd perfect number. -/
theorem touchard {n : ℕ} (hperf : n.Perfect) (hodd : Odd n) :
    n % 12 = 1 ∨ n % 36 = 9 := by
  have h4 := odd_perfect_mod_four hperf hodd
  by_cases h3 : 3 ∣ n
  · have h9 := Nat.mod_eq_zero_of_dvd (nine_dvd_odd_perfect hperf hodd h3)
    exact .inr (by omega)
  · have h33 := perfect_mod_three hperf h3
    exact .inl (by omega)

end PerfectNumberResidues


namespace OMA.R_oeis_a324713_R1

/-- Exclude odd perfect numbers in the first of Touchard's two residue classes. -/
def H1 : Prop :=
  ∀ n : ℕ, n.Perfect → n % 12 ≠ 1

/-- Exclude odd perfect numbers in the second residue class. -/
def H2 : Prop :=
  ∀ n : ℕ, n.Perfect → n % 36 ≠ 9

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a324713.main := by
  intro h₁ h₂ n hn hzero
  have hm := (PerfectEncoding.zero_iff_perfect hn).mp hzero
  have heven : Even (encoded n) := by
    by_contra neq
    rcases PerfectNumberResidues.touchard hm (Nat.not_even_iff_odd.mp neq) with h | h
    · exact h₁ _ hm h
    · exact h₂ _ hm h
  obtain ⟨k, hk, he⟩ := A324713EvenPerfect.eq_two_pow_mul_prime_mersenne_of_even_perfect
    heven hm
  have hencoded : encoded n = encoded ((Nat.nth Nat.Prime k) ^ (k+1)) := by
    rw [PerfectEncoding.encode_prime_power, he]
  have hk0 : (Nat.nth Nat.Prime k) ^ (k+1) ≠ 0 :=
    pow_ne_zero _ (Nat.prime_nth_prime k).ne_zero
  have hinj := PerfectEncoding.encoded_inj (by omega) hk0 hencoded
  exact ⟨k+1, by omega, hk, by simpa using hinj⟩

end OMA.R_oeis_a324713_R1
