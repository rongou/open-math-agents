import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R2

/-!
A prime of F₁₄ supplies 77508526903108177, which in turn supplies
38754263451554089. Its successor and 67+1 both contain 17. The balance
equation makes 17 simple, so these distinct successors cannot coexist.
The parent supplies the odd-multiple lifting lemma. The underlying balance
and uniqueness lemmas are from Adam Carter's reductions. The parallel
reduction by Matt Dorman also excludes this Fermat level, using a collision at 7.
-/

namespace FermatFourteen

/-- Lucas' criterion with the prime powers in a factorization of n−1. -/
private theorem certify (n a : ℕ) (factors : List (ℕ × ℕ))
    (factorization : n - 1 = (factors.map (fun d => d.1 ^ d.2)).prod)
    (primes : ∀ d ∈ factors, Nat.Prime d.1)
    (power : (a : ZMod n) ^ (n - 1) = 1)
    (proper : ∀ d ∈ factors, (a : ZMod n) ^ ((n - 1) / d.1) ≠ 1) : n.Prime := by
  apply lucas_primality n (a : ZMod n) power
  intro p hp hd
  rw [factorization] at hd
  obtain ⟨x, hx, hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes d hd)).mp (hp.dvd_of_dvd_pow hpx)
  simpa only [eq] using proper d hd

private theorem prime_4945231 : Nat.Prime 4945231 := by norm_num

private theorem prime_5613799 : Nat.Prime 5613799 := by norm_num

private theorem prime_9959563 : Nat.Prime 9959563 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_2937316727 : Nat.Prime 2937316727 := by
  refine certify _ 5 [(2, 1), (2833, 1), (518411, 1)] (by decide +kernel) ?_ (by reduce_mod_char) ?_
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> norm_num
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> (reduce_mod_char; decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_284489248969 : Nat.Prime 284489248969 := by
  refine certify _ 11 [(2, 3), (3, 2), (17, 1), (47, 1), (4945231, 1)] (by decide +kernel) ?_ (by reduce_mod_char) ?_
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> first
      | exact prime_4945231
      | norm_num
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_37552580863909 : Nat.Prime 37552580863909 := by
  refine certify _ 6 [(2, 2), (3, 1), (11, 1), (284489248969, 1)] (by decide +kernel) ?_ (by reduce_mod_char) ?_
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> first
      | exact prime_284489248969
      | norm_num
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_643620696810643 : Nat.Prime 643620696810643 := by
  refine certify _ 2 [(2, 1), (3, 2), (127, 1), (50153, 1), (5613799, 1)] (by decide +kernel) ?_ (by reduce_mod_char) ?_
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> first
      | exact prime_5613799
      | norm_num
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_38754263451554089 : Nat.Prime 38754263451554089 := by
  refine certify _ 19 [(2, 3), (3, 1), (43, 1), (37552580863909, 1)] (by decide +kernel) ?_ (by reduce_mod_char) ?_
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> first
      | exact prime_37552580863909
      | norm_num
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_77508526903108177 : Nat.Prime 77508526903108177 := by
  refine certify _ 5 [(2, 4), (3, 1), (43, 1), (37552580863909, 1)] (by decide +kernel) ?_ (by reduce_mod_char) ?_
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> first
      | exact prime_37552580863909
      | norm_num
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_761145015334071629 : Nat.Prime 761145015334071629 := by
  refine certify _ 2 [(2, 2), (13, 1), (1439, 1), (3463, 1), (2937316727, 1)] (by decide +kernel) ?_ (by reduce_mod_char) ?_
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> first
      | exact prime_2937316727
      | norm_num
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_8717008205877092841673 : Nat.Prime 8717008205877092841673 := by
  refine certify _ 10 [(2, 3), (3, 2), (188107, 1), (643620696810643, 1)] (by decide +kernel) ?_ (by reduce_mod_char) ?_
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> first
      | exact prime_643620696810643
      | norm_num
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 := by
  refine certify _ 5 [(2, 16), (3, 3), (9959563, 1), (761145015334071629, 1), (8717008205877092841673, 1)] (by decide +kernel) ?_ (by reduce_mod_char) ?_
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> first
      | exact prime_9959563
      | exact prime_761145015334071629
      | exact prime_8717008205877092841673
      | norm_num
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

end FermatFourteen

open FermatFourteen
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R2 (fermat_to_pow_add_one)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R2.H1 := by
  refine ⟨0, ?_⟩
  intro n hperfect unique he _ _ _ _ _ _ residue
  have hn0 := hperfect.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have pos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun h =>
      hr3 ((unique r).mp ⟨hp, hr2, (hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hperfect h3pf (by decide) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  obtain ⟨shift, seed, uniqueShift, _, _, _, fromThree, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := 11) (by decide : Nat.Prime 3)) E
  have root : 116928085873074369829035993834596371340386703423373313 ∈ P :=
    seed _ prime_116928085873074369829035993834596371340386703423373313 (by decide) (by decide)
      (fermat_to_pow_add_one (k := 14) residue (by decide +kernel))
  have first : 77508526903108177 ∈ P :=
    shift _ prime_77508526903108177 (by decide) (by decide) _ root (by decide +kernel)
  have second : 38754263451554089 ∈ P :=
    shift _ prime_38754263451554089 (by decide) (by decide) _ first (by decide +kernel)
  have small : 67 ∈ P := fromThree 67 (by norm_num) (by decide) (by decide) (by decide)
  have equal := uniqueShift 17 (by norm_num) (by decide) (by decide)
    _ small _ second (by decide) (by decide +kernel)
  exact ((by decide : (67 : ℕ) ≠ 38754263451554089) equal).elim
