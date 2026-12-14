import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Associated

open scoped BigOperators

namespace FermatChainExclusions

theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (l : List (ℕ × ℕ))
    (hp : ∀ p ∈ l.map Prod.fst, Nat.Prime p)
    (hd : q ∣ (l.map fun pair => pair.1 ^ pair.2).prod) : q ∈ l.map Prod.fst := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at hd
    exact (hq.not_dvd_one hd).elim
  | cons head tail ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with hd | hd
    · have hhead : head.1.Prime := hp _ (by simp)
      have heq := (Nat.prime_dvd_prime_iff_eq hq hhead).mp (hq.dvd_of_dvd_pow hd)
      simp [heq]
    · exact List.mem_cons_of_mem _ (ih (fun p hp' => hp p (by simp [hp'])) hd)

theorem prime_3221225473 : Nat.Prime 3221225473 := by
  apply lucas_primality 3221225473 (5 : ZMod 3221225473)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 30), (3, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 3221225473 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_1117 : Nat.Prime 1117 := by
  apply lucas_primality 1117 (2 : ZMod 1117)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (3, 2), (31, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 1117 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_1132639 : Nat.Prime 1132639 := by
  apply lucas_primality 1132639 (3 : ZMod 1132639)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (3, 1), (13, 2), (1117, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_1117
    have hf : 1132639 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_20387503 : Nat.Prime 20387503 := by
  apply lucas_primality 20387503 (3 : ZMod 20387503)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (3, 2), (1132639, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_1132639
    have hf : 20387503 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_29633 : Nat.Prime 29633 := by
  apply lucas_primality 29633 (3 : ZMod 29633)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 6), (463, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 29633 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_77309411329 : Nat.Prime 77309411329 := by
  apply lucas_primality 77309411329 (7 : ZMod 77309411329)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 33), (3, 2)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 77309411329 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_4638564679681 : Nat.Prime 4638564679681 := by
  apply lucas_primality 4638564679681 (17 : ZMod 4638564679681)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 35), (3, 3), (5, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 4638564679681 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_250361 : Nat.Prime 250361 := by
  apply lucas_primality 250361 (6 : ZMod 250361)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 3), (5, 1), (11, 1), (569, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 250361 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_500723 : Nat.Prime 500723 := by
  apply lucas_primality 500723 (2 : ZMod 500723)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (250361, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact prime_250361
    have hf : 500723 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_1987 : Nat.Prime 1987 := by
  apply lucas_primality 1987 (2 : ZMod 1987)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (3, 1), (331, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 1987 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_206158430209 : Nat.Prime 206158430209 := by
  apply lucas_primality 206158430209 (22 : ZMod 206158430209)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 36), (3, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 206158430209 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_4721 : Nat.Prime 4721 := by
  apply lucas_primality 4721 (6 : ZMod 4721)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 4), (5, 1), (59, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 4721 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_25049627 : Nat.Prime 25049627 := by
  apply lucas_primality 25049627 (2 : ZMod 25049627)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (7, 1), (379, 1), (4721, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_4721
    have hf : 25049627 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_1693 : Nat.Prime 1693 := by
  apply lucas_primality 1693 (2 : ZMod 1693)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (3, 2), (47, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 1693 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_50474455662593 : Nat.Prime 50474455662593 := by
  apply lucas_primality 50474455662593 (5 : ZMod 50474455662593)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 35), (13, 1), (113, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 50474455662593 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_103837 : Nat.Prime 103837 := by
  apply lucas_primality 103837 (5 : ZMod 103837)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (3, 1), (17, 1), (509, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 103837 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_128189 : Nat.Prime 128189 := by
  apply lucas_primality 128189 (2 : ZMod 128189)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (73, 1), (439, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 128189 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_1025513 : Nat.Prime 1025513 := by
  apply lucas_primality 1025513 (3 : ZMod 1025513)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 3), (128189, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact prime_128189
    have hf : 1025513 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_911220261519361 : Nat.Prime 911220261519361 := by
  apply lucas_primality 911220261519361 (22 : ZMod 911220261519361)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 38), (3, 1), (5, 1), (13, 1), (17, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 911220261519361 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_23486268919 : Nat.Prime 23486268919 := by
  apply lucas_primality 23486268919 (3 : ZMod 23486268919)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (3, 1), (7, 1), (29, 2), (31, 1), (89, 1), (241, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 23486268919 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_6597069766657 : Nat.Prime 6597069766657 := by
  apply lucas_primality 6597069766657 (5 : ZMod 6597069766657)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 41), (3, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 6597069766657 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_10243 : Nat.Prime 10243 := by
  apply lucas_primality 10243 (7 : ZMod 10243)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (3, 2), (569, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 10243 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_46179488366593 : Nat.Prime 46179488366593 := by
  apply lucas_primality 46179488366593 (11 : ZMod 46179488366593)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 41), (3, 1), (7, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 46179488366593 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_15586676835352577 : Nat.Prime 15586676835352577 := by
  apply lucas_primality 15586676835352577 (5 : ZMod 15586676835352577)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 45), (443, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 15586676835352577 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_3541 : Nat.Prime 3541 := by
  apply lucas_primality 3541 (7 : ZMod 3541)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (3, 1), (5, 1), (59, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 3541 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_4297 : Nat.Prime 4297 := by
  apply lucas_primality 4297 (5 : ZMod 4297)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 3), (3, 1), (179, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 4297 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_32189 : Nat.Prime 32189 := by
  apply lucas_primality 32189 (2 : ZMod 32189)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (13, 1), (619, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 32189 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_50936852403113 : Nat.Prime 50936852403113 := by
  apply lucas_primality 50936852403113 (3 : ZMod 50936852403113)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 3), (13, 1), (3541, 1), (4297, 1), (32189, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_3541
      · exact prime_4297
      · exact prime_32189
    have hf : 50936852403113 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_5081 : Nat.Prime 5081 := by
  apply lucas_primality 5081 (3 : ZMod 5081)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 3), (5, 1), (127, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 5081 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_10163 : Nat.Prime 10163 := by
  apply lucas_primality 10163 (2 : ZMod 10163)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (5081, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact prime_5081
    have hf : 10163 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_20327 : Nat.Prime 20327 := by
  apply lucas_primality 20327 (5 : ZMod 20327)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (10163, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact prime_10163
    have hf : 20327 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_71225809 : Nat.Prime 71225809 := by
  apply lucas_primality 71225809 (13 : ZMod 71225809)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 4), (3, 1), (73, 1), (20327, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_20327
    have hf : 71225809 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_16044073672507393 : Nat.Prime 16044073672507393 := by
  apply lucas_primality 16044073672507393 (5 : ZMod 16044073672507393)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 48), (3, 1), (19, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 16044073672507393 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_1123 : Nat.Prime 1123 := by
  apply lucas_primality 1123 (2 : ZMod 1123)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (3, 1), (11, 1), (17, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 1123 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_3221 : Nat.Prime 3221 := by
  apply lucas_primality 3221 (10 : ZMod 3221)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (5, 1), (7, 1), (23, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 3221 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_122399 : Nat.Prime 122399 := by
  apply lucas_primality 122399 (7 : ZMod 122399)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (19, 1), (3221, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_3221
    have hf : 122399 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_42000192859967 : Nat.Prime 42000192859967 := by
  apply lucas_primality 42000192859967 (10 : ZMod 42000192859967)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (11, 1), (17, 1), (19, 1), (43, 1), (1123, 1), (122399, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_1123
      · exact prime_122399
    have hf : 42000192859967 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_7881299347898369 : Nat.Prime 7881299347898369 := by
  apply lucas_primality 7881299347898369 (6 : ZMod 7881299347898369)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 50), (7, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 7881299347898369 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_891712726219358209 : Nat.Prime 891712726219358209 := by
  apply lucas_primality 891712726219358209 (7 : ZMod 891712726219358209)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 53), (3, 2), (11, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 891712726219358209 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_2113 : Nat.Prime 2113 := by
  apply lucas_primality 2113 (5 : ZMod 2113)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 6), (3, 1), (11, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 2113 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_25357 : Nat.Prime 25357 := by
  apply lucas_primality 25357 (2 : ZMod 25357)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (3, 1), (2113, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_2113
    have hf : 25357 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_91397 : Nat.Prime 91397 := by
  apply lucas_primality 91397 (2 : ZMod 91397)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (73, 1), (313, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 91397 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_71223061199629 : Nat.Prime 71223061199629 := by
  apply lucas_primality 71223061199629 (6 : ZMod 71223061199629)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (3, 1), (13, 1), (197, 1), (25357, 1), (91397, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_25357
      · exact prime_91397
    have hf : 71223061199629 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_284892244798517 : Nat.Prime 284892244798517 := by
  apply lucas_primality 284892244798517 (2 : ZMod 284892244798517)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (71223061199629, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact prime_71223061199629
    have hf : 284892244798517 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_2719 : Nat.Prime 2719 := by
  apply lucas_primality 2719 (3 : ZMod 2719)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (3, 2), (151, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 2719 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_180143985094819841 : Nat.Prime 180143985094819841 := by
  apply lucas_primality 180143985094819841 (6 : ZMod 180143985094819841)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 55), (5, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 180143985094819841 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_5003 : Nat.Prime 5003 := by
  apply lucas_primality 5003 (2 : ZMod 5003)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (41, 1), (61, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 5003 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_10007 : Nat.Prime 10007 := by
  apply lucas_primality 10007 (5 : ZMod 10007)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (5003, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact prime_5003
    have hf : 10007 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_103813 : Nat.Prime 103813 := by
  apply lucas_primality 103813 (6 : ZMod 103813)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (3, 1), (41, 1), (211, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 103813 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_103813001 : Nat.Prime 103813001 := by
  apply lucas_primality 103813001 (3 : ZMod 103813001)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 3), (5, 3), (103813, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_103813
    have hf : 103813001 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_354523362666605445121 : Nat.Prime 354523362666605445121 := by
  apply lucas_primality 354523362666605445121 (11 : ZMod 354523362666605445121)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 59), (3, 1), (5, 1), (41, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 354523362666605445121 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_8785261865104173957121 : Nat.Prime 8785261865104173957121 := by
  apply lucas_primality 8785261865104173957121 (14 : ZMod 8785261865104173957121)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 62), (3, 1), (5, 1), (127, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 8785261865104173957121 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_22741 : Nat.Prime 22741 := by
  apply lucas_primality 22741 (7 : ZMod 22741)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (3, 1), (5, 1), (379, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 22741 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_136447 : Nat.Prime 136447 := by
  apply lucas_primality 136447 (3 : ZMod 136447)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (3, 1), (22741, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_22741
    have hf : 136447 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_545789 : Nat.Prime 545789 := by
  apply lucas_primality 545789 (2 : ZMod 545789)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (136447, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact prime_136447
    have hf : 545789 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_16373671 : Nat.Prime 16373671 := by
  apply lucas_primality 16373671 (6 : ZMod 16373671)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (3, 1), (5, 1), (545789, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_545789
    have hf : 16373671 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_140382451842571 : Nat.Prime 140382451842571 := by
  apply lucas_primality 140382451842571 (2 : ZMod 140382451842571)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (3, 2), (5, 1), (7, 1), (31, 1), (439, 1), (16373671, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_16373671
    have hf : 140382451842571 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_31164904309050763 : Nat.Prime 31164904309050763 := by
  apply lucas_primality 31164904309050763 (2 : ZMod 31164904309050763)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (3, 1), (37, 1), (140382451842571, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_140382451842571
    have hf : 31164904309050763 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_124659617236203053 : Nat.Prime 124659617236203053 := by
  apply lucas_primality 124659617236203053 (2 : ZMod 124659617236203053)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (31164904309050763, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact prime_31164904309050763
    have hf : 124659617236203053 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_83010348331692982273 : Nat.Prime 83010348331692982273 := by
  apply lucas_primality 83010348331692982273 (11 : ZMod 83010348331692982273)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 63), (3, 2)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 83010348331692982273 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_3163 : Nat.Prime 3163 := by
  apply lucas_primality 3163 (3 : ZMod 3163)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (3, 1), (17, 1), (31, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 3163 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_75913 : Nat.Prime 75913 := by
  apply lucas_primality 75913 (5 : ZMod 75913)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 3), (3, 1), (3163, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_3163
    have hf : 75913 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_1159646989 : Nat.Prime 1159646989 := by
  apply lucas_primality 1159646989 (2 : ZMod 1159646989)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (3, 1), (19, 1), (67, 1), (75913, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_75913
    have hf : 1159646989 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_16453 : Nat.Prime 16453 := by
  apply lucas_primality 16453 (2 : ZMod 16453)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (3, 2), (457, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 16453 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_221360928884514619393 : Nat.Prime 221360928884514619393 := by
  apply lucas_primality 221360928884514619393 (10 : ZMod 221360928884514619393)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 66), (3, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 221360928884514619393 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_1223 : Nat.Prime 1223 := by
  apply lucas_primality 1223 (5 : ZMod 1223)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (13, 1), (47, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 1223 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_325319 : Nat.Prime 325319 := by
  apply lucas_primality 325319 (7 : ZMod 325319)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (7, 1), (19, 1), (1223, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_1223
    have hf : 325319 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_13663399 : Nat.Prime 13663399 := by
  apply lucas_primality 13663399 (3 : ZMod 13663399)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (3, 1), (7, 1), (325319, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_325319
    have hf : 13663399 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_1328165573307087716353 : Nat.Prime 1328165573307087716353 := by
  apply lucas_primality 1328165573307087716353 (7 : ZMod 1328165573307087716353)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 67), (3, 2)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 1328165573307087716353 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_92737 : Nat.Prime 92737 := by
  apply lucas_primality 92737 (5 : ZMod 92737)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 6), (3, 2), (7, 1), (23, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 92737 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_1289 : Nat.Prime 1289 := by
  apply lucas_primality 1289 (6 : ZMod 1289)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 3), (7, 1), (23, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 1289 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_649657 : Nat.Prime 649657 := by
  apply lucas_primality 649657 (5 : ZMod 649657)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 3), (3, 2), (7, 1), (1289, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_1289
    have hf : 649657 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_9097024474706080249 : Nat.Prime 9097024474706080249 := by
  apply lucas_primality 9097024474706080249 (22 : ZMod 9097024474706080249)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 3), (3, 2), (7, 2), (127, 1), (337, 1), (92737, 1), (649657, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_92737
      · exact prime_649657
    have hf : 9097024474706080249 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_7593565304454389503623169 : Nat.Prime 7593565304454389503623169 := by
  apply lucas_primality 7593565304454389503623169 (14 : ZMod 7593565304454389503623169)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 75), (3, 1), (67, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 7593565304454389503623169 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_21760664753063325144711169 : Nat.Prime 21760664753063325144711169 := by
  apply lucas_primality 21760664753063325144711169 (13 : ZMod 21760664753063325144711169)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 81), (3, 2)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 21760664753063325144711169 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_26596368031521841843535873 : Nat.Prime 26596368031521841843535873 := by
  apply lucas_primality 26596368031521841843535873 (5 : ZMod 26596368031521841843535873)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 81), (11, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 26596368031521841843535873 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_381037 : Nat.Prime 381037 := by
  apply lucas_primality 381037 (2 : ZMod 381037)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (3, 1), (113, 1), (281, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 381037 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_12955259 : Nat.Prime 12955259 := by
  apply lucas_primality 12955259 (2 : ZMod 12955259)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (17, 1), (381037, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_381037
    have hf : 12955259 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_25910519 : Nat.Prime 25910519 := by
  apply lucas_primality 25910519 (13 : ZMod 25910519)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (12955259, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact prime_12955259
    have hf : 25910519 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_51821039 : Nat.Prime 51821039 := by
  apply lucas_primality 51821039 (7 : ZMod 51821039)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (25910519, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact prime_25910519
    have hf : 51821039 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_52157615197315909 : Nat.Prime 52157615197315909 := by
  apply lucas_primality 52157615197315909 (2 : ZMod 52157615197315909)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (3, 1), (7, 1), (157, 1), (167, 1), (457, 1), (51821039, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_51821039
    have hf : 52157615197315909 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_16601977547766443098337 : Nat.Prime 16601977547766443098337 := by
  apply lucas_primality 16601977547766443098337 (3 : ZMod 16601977547766443098337)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 5), (7, 3), (29, 1), (52157615197315909, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_52157615197315909
    have hf : 16601977547766443098337 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_2833 : Nat.Prime 2833 := by
  apply lucas_primality 2833 (5 : ZMod 2833)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 4), (3, 1), (59, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 2833 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_351293 : Nat.Prime 351293 := by
  apply lucas_primality 351293 (2 : ZMod 351293)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (31, 1), (2833, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_2833
    have hf : 351293 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_2107759 : Nat.Prime 2107759 := by
  apply lucas_primality 2107759 (3 : ZMod 2107759)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (3, 1), (351293, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_351293
    have hf : 2107759 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_1163663636928257458405176770561 : Nat.Prime 1163663636928257458405176770561 := by
  apply lucas_primality 1163663636928257458405176770561 (6 : ZMod 1163663636928257458405176770561)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 92), (5, 1), (47, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 1163663636928257458405176770561 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_9323 : Nat.Prime 9323 := by
  apply lucas_primality 9323 (2 : ZMod 9323)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (59, 1), (79, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 9323 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_23981 : Nat.Prime 23981 := by
  apply lucas_primality 23981 (3 : ZMod 23981)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 2), (5, 1), (11, 1), (109, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 23981 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_177550312194466380547131992702977 : Nat.Prime 177550312194466380547131992702977 := by
  apply lucas_primality 177550312194466380547131992702977 (10 : ZMod 177550312194466380547131992702977)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 96), (3, 3), (83, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 177550312194466380547131992702977 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_1303 : Nat.Prime 1303 := by
  apply lucas_primality 1303 (6 : ZMod 1303)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (3, 1), (7, 1), (31, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 1303 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_5051 : Nat.Prime 5051 := by
  apply lucas_primality 5051 (2 : ZMod 5051)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (5, 2), (101, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 5051 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_13162907 : Nat.Prime 13162907 := by
  apply lucas_primality 13162907 (2 : ZMod 13162907)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (1303, 1), (5051, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact prime_1303
      · exact prime_5051
    have hf : 13162907 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_99719 : Nat.Prime 99719 := by
  apply lucas_primality 99719 (7 : ZMod 99719)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (73, 1), (683, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 99719 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_179293331769780195974189959610369 : Nat.Prime 179293331769780195974189959610369 := by
  apply lucas_primality 179293331769780195974189959610369 (6 : ZMod 179293331769780195974189959610369)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 96), (31, 1), (73, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 179293331769780195974189959610369 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_1409 : Nat.Prime 1409 := by
  apply lucas_primality 1409 (3 : ZMod 1409)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 7), (11, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 1409 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_7662143 : Nat.Prime 7662143 := by
  apply lucas_primality 7662143 (5 : ZMod 7662143)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (1409, 1), (2719, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact prime_1409
      · exact prime_2719
    have hf : 7662143 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_9241 : Nat.Prime 9241 := by
  apply lucas_primality 9241 (13 : ZMod 9241)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 9241 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_9281 : Nat.Prime 9281 := by
  apply lucas_primality 9281 (3 : ZMod 9281)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 6), (5, 1), (29, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    have hf : 9281 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_171531443 : Nat.Prime 171531443 := by
  apply lucas_primality 171531443 (2 : ZMod 171531443)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (9241, 1), (9281, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (by norm_num)
      · exact prime_9241
      · exact prime_9281
    have hf : 171531443 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_1932018714535653031 : Nat.Prime 1932018714535653031 := by
  apply lucas_primality 1932018714535653031 (6 : ZMod 1932018714535653031)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (3, 1), (5, 1), (7, 2), (7662143, 1), (171531443, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_7662143
      · exact prime_171531443
    have hf : 1932018714535653031 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_57960561436069590931 : Nat.Prime 57960561436069590931 := by
  apply lucas_primality 57960561436069590931 (2 : ZMod 57960561436069590931)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (3, 1), (5, 1), (1932018714535653031, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_1932018714535653031
    have hf : 57960561436069590931 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_3002241161265532671043939 : Nat.Prime 3002241161265532671043939 := by
  apply lucas_primality 3002241161265532671043939 (2 : ZMod 3002241161265532671043939)
  · reduce_mod_char
  · intro q hq hqd
    let factors : List (ℕ × ℕ) := [(2, 1), (3, 1), (89, 1), (97, 1), (57960561436069590931, 1)]
    have hp : ∀ r ∈ factors.map Prod.fst, Nat.Prime r := by
      intro r hr
      simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact prime_57960561436069590931
    have hf : 3002241161265532671043939 - 1 = (factors.map fun pair => pair.1 ^ pair.2).prod := by decide
    rw [hf] at hqd
    have hmem := prime_mem_factors hq factors hp hqd
    simp only [factors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem pow_two_mod_via_squares (p x s : ℕ) :
    x ^ (2 ^ s) % p = Nat.rec (x % p) (fun _ r => r * r % p) s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ 2 s, pow_mul, pow_two, Nat.mul_mod, ih]

theorem divisor_of_squares {p s : ℕ}
    (h : (1 % p + Nat.rec (3 % p) (fun _ r => r * r % p) s) % p = 0) :
    p ∣ 1 + 3 ^ (2 ^ s) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, pow_two_mod_via_squares]
  exact h

theorem prime_not_dvd_base {q a v : ℕ} (hq : q.Prime) (hq3 : 3 < q) :
    ¬ q ∣ 2 ^ (a + 1) * 3 ^ v := by
  intro h
  rcases (Nat.Prime.dvd_mul hq).mp h with h | h
  · have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
    omega
  · have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)
    omega

theorem support_of_dvd {a v s : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hd : q ∣ (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1)) : q ∈ P := by
  have hprod := ((Nat.Prime.dvd_mul hq).mp (hd.trans h)).resolve_left
    (prime_not_dvd_base hq hq3)
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hprod
  rwa [(Nat.prime_dvd_prime_iff_eq hq (hP p hp).1).mp hqp]

theorem no_square {a v s : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hd : q * q ∣ (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1)) :
    False := by
  classical
  have hqP := support_of_dvd hP h hq hq3 ((dvd_mul_right q q).trans hd)
  have hd := hd.trans h
  rw [← Finset.mul_prod_erase P (fun p => p) hqP, mul_left_comm] at hd
  have hdiv : q ∣ 2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P.erase q, p :=
    Nat.dvd_of_mul_dvd_mul_left hq.pos hd
  have hprod := ((Nat.Prime.dvd_mul hq).mp hdiv).resolve_left
    (prime_not_dvd_base hq hq3)
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hprod
  exact (Finset.ne_of_mem_erase hp)
    ((Nat.prime_dvd_prime_iff_eq hq (hP p (Finset.mem_of_mem_erase hp)).1).mp hqp).symm

theorem two_suppliers {P : Finset ℕ} {q x y : ℕ}
    (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y)
    (hdx : q ∣ x + 1) (hdy : q ∣ y + 1) :
    q * q ∣ ∏ p ∈ P, (p + 1) := by
  classical
  have hy' : y ∈ P.erase x := Finset.mem_erase.mpr ⟨hne.symm, hy⟩
  rw [← Finset.mul_prod_erase P (fun p => p + 1) hx,
    ← Finset.mul_prod_erase (P.erase x) (fun p => p + 1) hy', ← mul_assoc]
  exact (mul_dvd_mul hdx hdy).trans (dvd_mul_right _ _)

set_option maxRecDepth 8192 in
theorem obstruction_26 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 26)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h3221225473 : 3221225473 ∈ P :=
    support_of_dvd hP h prime_3221225473 (by decide)
      (((divisor_of_squares (p := 3221225473) (s := 26) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h20387503 : 20387503 ∈ P :=
    support_of_dvd hP h prime_20387503 (by decide)
      (((show 20387503 ∣ 3221225473 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h3221225473)).trans (dvd_mul_left _ _))
  have h43 : 43 ∈ P :=
    support_of_dvd hP h (by norm_num) (by decide)
      (((show 43 ∣ 20387503 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h20387503)).trans (dvd_mul_left _ _))
  have h29633 : 29633 ∈ P :=
    support_of_dvd hP h prime_29633 (by decide)
      (((show 29633 ∣ 20387503 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h20387503)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 11) (by norm_num) (by decide)
    ((two_suppliers (q := 11) h43 h29633 (by decide) (by decide) (by decide)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_29 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 29)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h77309411329 : 77309411329 ∈ P :=
    support_of_dvd hP h prime_77309411329 (by decide)
      (((divisor_of_squares (p := 77309411329) (s := 29) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h29 : 29 ∈ P :=
    support_of_dvd hP h (by norm_num) (by decide)
      (((show 29 ∣ 77309411329 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h77309411329)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 5) (by norm_num) (by decide)
    ((two_suppliers (q := 5) h77309411329 h29 (by decide) (by decide) (by decide)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_31 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 31)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h4638564679681 : 4638564679681 ∈ P :=
    support_of_dvd hP h prime_4638564679681 (by decide)
      (((divisor_of_squares (p := 4638564679681) (s := 31) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h500723 : 500723 ∈ P :=
    support_of_dvd hP h prime_500723 (by decide)
      (((show 500723 ∣ 4638564679681 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h4638564679681)).trans (dvd_mul_left _ _))
  have h1987 : 1987 ∈ P :=
    support_of_dvd hP h prime_1987 (by decide)
      (((show 1987 ∣ 500723 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h500723)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 7) (by norm_num) (by decide)
    ((two_suppliers (q := 7) h500723 h1987 (by decide) (by decide) (by decide)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_32 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 32)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h206158430209 : 206158430209 ∈ P :=
    support_of_dvd hP h prime_206158430209 (by decide)
      (((divisor_of_squares (p := 206158430209) (s := 32) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h25049627 : 25049627 ∈ P :=
    support_of_dvd hP h prime_25049627 (by decide)
      (((show 25049627 ∣ 206158430209 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h206158430209)).trans (dvd_mul_left _ _))
  have h1693 : 1693 ∈ P :=
    support_of_dvd hP h prime_1693 (by decide)
      (((show 1693 ∣ 25049627 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h25049627)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 11) (by norm_num) (by decide)
    (((show 11 * 11 ∣ 1693 + 1 by decide).trans (Finset.dvd_prod_of_mem (fun p => p + 1) h1693)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_34 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 34)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h50474455662593 : 50474455662593 ∈ P :=
    support_of_dvd hP h prime_50474455662593 (by decide)
      (((divisor_of_squares (p := 50474455662593) (s := 34) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h103837 : 103837 ∈ P :=
    support_of_dvd hP h prime_103837 (by decide)
      (((show 103837 ∣ 50474455662593 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h50474455662593)).trans (dvd_mul_left _ _))
  have h1025513 : 1025513 ∈ P :=
    support_of_dvd hP h prime_1025513 (by decide)
      (((show 1025513 ∣ 50474455662593 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h50474455662593)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 7) (by norm_num) (by decide)
    ((two_suppliers (q := 7) h103837 h1025513 (by decide) (by decide) (by decide)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_36 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 36)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h911220261519361 : 911220261519361 ∈ P :=
    support_of_dvd hP h prime_911220261519361 (by decide)
      (((divisor_of_squares (p := 911220261519361) (s := 36) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h19 : 19 ∈ P :=
    support_of_dvd hP h (by norm_num) (by decide)
      (((show 19 ∣ 911220261519361 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h911220261519361)).trans (dvd_mul_left _ _))
  have h23486268919 : 23486268919 ∈ P :=
    support_of_dvd hP h prime_23486268919 (by decide)
      (((show 23486268919 ∣ 911220261519361 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h911220261519361)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 5) (by norm_num) (by decide)
    ((two_suppliers (q := 5) h19 h23486268919 (by decide) (by decide) (by decide)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_38 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 38)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h6597069766657 : 6597069766657 ∈ P :=
    support_of_dvd hP h prime_6597069766657 (by decide)
      (((divisor_of_squares (p := 6597069766657) (s := 38) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h10243 : 10243 ∈ P :=
    support_of_dvd hP h prime_10243 (by decide)
      (((show 10243 ∣ 6597069766657 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h6597069766657)).trans (dvd_mul_left _ _))
  have h13 : 13 ∈ P :=
    support_of_dvd hP h (by norm_num) (by decide)
      (((show 13 ∣ 10243 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h10243)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 7) (by norm_num) (by decide)
    ((two_suppliers (q := 7) h6597069766657 h13 (by decide) (by decide) (by decide)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_39 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 39)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h46179488366593 : 46179488366593 ∈ P :=
    support_of_dvd hP h prime_46179488366593 (by decide)
      (((divisor_of_squares (p := 46179488366593) (s := 39) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h263 : 263 ∈ P :=
    support_of_dvd hP h (by norm_num) (by decide)
      (((show 263 ∣ 46179488366593 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h46179488366593)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 11) (by norm_num) (by decide)
    ((two_suppliers (q := 11) h46179488366593 h263 (by decide) (by decide) (by decide)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_44 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 44)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h15586676835352577 : 15586676835352577 ∈ P :=
    support_of_dvd hP h prime_15586676835352577 (by decide)
      (((divisor_of_squares (p := 15586676835352577) (s := 44) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h50936852403113 : 50936852403113 ∈ P :=
    support_of_dvd hP h prime_50936852403113 (by decide)
      (((show 50936852403113 ∣ 15586676835352577 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h15586676835352577)).trans (dvd_mul_left _ _))
  have h71225809 : 71225809 ∈ P :=
    support_of_dvd hP h prime_71225809 (by decide)
      (((show 71225809 ∣ 50936852403113 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h50936852403113)).trans (dvd_mul_left _ _))
  have h89 : 89 ∈ P :=
    support_of_dvd hP h (by norm_num) (by decide)
      (((show 89 ∣ 71225809 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h71225809)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 5) (by norm_num) (by decide)
    ((two_suppliers (q := 5) h71225809 h89 (by decide) (by decide) (by decide)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_45 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 45)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h16044073672507393 : 16044073672507393 ∈ P :=
    support_of_dvd hP h prime_16044073672507393 (by decide)
      (((divisor_of_squares (p := 16044073672507393) (s := 45) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h42000192859967 : 42000192859967 ∈ P :=
    support_of_dvd hP h prime_42000192859967 (by decide)
      (((show 42000192859967 ∣ 16044073672507393 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h16044073672507393)).trans (dvd_mul_left _ _))
  have h967 : 967 ∈ P :=
    support_of_dvd hP h (by norm_num) (by decide)
      (((show 967 ∣ 42000192859967 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h42000192859967)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 11) (by norm_num) (by decide)
    (((show 11 * 11 ∣ 967 + 1 by decide).trans (Finset.dvd_prod_of_mem (fun p => p + 1) h967)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_49 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 49)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h7881299347898369 : 7881299347898369 ∈ P :=
    support_of_dvd hP h prime_7881299347898369 (by decide)
      (((divisor_of_squares (p := 7881299347898369) (s := 49) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h619 : 619 ∈ P :=
    support_of_dvd hP h (by norm_num) (by decide)
      (((show 619 ∣ 7881299347898369 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h7881299347898369)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 5) (by norm_num) (by decide)
    ((two_suppliers (q := 5) h7881299347898369 h619 (by decide) (by decide) (by decide)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_51 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 51)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h891712726219358209 : 891712726219358209 ∈ P :=
    support_of_dvd hP h prime_891712726219358209 (by decide)
      (((divisor_of_squares (p := 891712726219358209) (s := 51) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h284892244798517 : 284892244798517 ∈ P :=
    support_of_dvd hP h prime_284892244798517 (by decide)
      (((show 284892244798517 ∣ 891712726219358209 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h891712726219358209)).trans (dvd_mul_left _ _))
  have h2719 : 2719 ∈ P :=
    support_of_dvd hP h prime_2719 (by decide)
      (((show 2719 ∣ 284892244798517 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h284892244798517)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 5) (by norm_num) (by decide)
    ((two_suppliers (q := 5) h891712726219358209 h2719 (by decide) (by decide) (by decide)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_54 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 54)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h180143985094819841 : 180143985094819841 ∈ P :=
    support_of_dvd hP h prime_180143985094819841 (by decide)
      (((divisor_of_squares (p := 180143985094819841) (s := 54) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h10007 : 10007 ∈ P :=
    support_of_dvd hP h prime_10007 (by decide)
      (((show 10007 ∣ 180143985094819841 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h180143985094819841)).trans (dvd_mul_left _ _))
  have h139 : 139 ∈ P :=
    support_of_dvd hP h (by norm_num) (by decide)
      (((show 139 ∣ 10007 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h10007)).trans (dvd_mul_left _ _))
  have h103813001 : 103813001 ∈ P :=
    support_of_dvd hP h prime_103813001 (by decide)
      (((show 103813001 ∣ 180143985094819841 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h180143985094819841)).trans (dvd_mul_left _ _))
  have h227 : 227 ∈ P :=
    support_of_dvd hP h (by norm_num) (by decide)
      (((show 227 ∣ 103813001 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h103813001)).trans (dvd_mul_left _ _))
  have h19 : 19 ∈ P :=
    support_of_dvd hP h (by norm_num) (by decide)
      (((show 19 ∣ 227 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h227)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 5) (by norm_num) (by decide)
    ((two_suppliers (q := 5) h139 h19 (by decide) (by decide) (by decide)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_56 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 56)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h354523362666605445121 : 354523362666605445121 ∈ P :=
    support_of_dvd hP h prime_354523362666605445121 (by decide)
      (((divisor_of_squares (p := 354523362666605445121) (s := 56) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h193 : 193 ∈ P :=
    support_of_dvd hP h (by norm_num) (by decide)
      (((show 193 ∣ 354523362666605445121 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h354523362666605445121)).trans (dvd_mul_left _ _))
  have h97 : 97 ∈ P :=
    support_of_dvd hP h (by norm_num) (by decide)
      (((show 97 ∣ 193 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h193)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 7) (by norm_num) (by decide)
    (((show 7 * 7 ∣ 97 + 1 by decide).trans (Finset.dvd_prod_of_mem (fun p => p + 1) h97)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_60 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 60)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h8785261865104173957121 : 8785261865104173957121 ∈ P :=
    support_of_dvd hP h prime_8785261865104173957121 (by decide)
      (((divisor_of_squares (p := 8785261865104173957121) (s := 60) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h124659617236203053 : 124659617236203053 ∈ P :=
    support_of_dvd hP h prime_124659617236203053 (by decide)
      (((show 124659617236203053 ∣ 8785261865104173957121 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h8785261865104173957121)).trans (dvd_mul_left _ _))
  have h449 : 449 ∈ P :=
    support_of_dvd hP h (by norm_num) (by decide)
      (((show 449 ∣ 124659617236203053 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h124659617236203053)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 5) (by norm_num) (by decide)
    (((show 5 * 5 ∣ 449 + 1 by decide).trans (Finset.dvd_prod_of_mem (fun p => p + 1) h449)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_61 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 61)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h83010348331692982273 : 83010348331692982273 ∈ P :=
    support_of_dvd hP h prime_83010348331692982273 (by decide)
      (((divisor_of_squares (p := 83010348331692982273) (s := 61) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h1159646989 : 1159646989 ∈ P :=
    support_of_dvd hP h prime_1159646989 (by decide)
      (((show 1159646989 ∣ 83010348331692982273 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h83010348331692982273)).trans (dvd_mul_left _ _))
  have h16453 : 16453 ∈ P :=
    support_of_dvd hP h prime_16453 (by decide)
      (((show 16453 ∣ 83010348331692982273 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h83010348331692982273)).trans (dvd_mul_left _ _))
  have h19 : 19 ∈ P :=
    support_of_dvd hP h (by norm_num) (by decide)
      (((show 19 ∣ 16453 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h16453)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 5) (by norm_num) (by decide)
    ((two_suppliers (q := 5) h1159646989 h19 (by decide) (by decide) (by decide)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_63 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 63)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h221360928884514619393 : 221360928884514619393 ∈ P :=
    support_of_dvd hP h prime_221360928884514619393 (by decide)
      (((divisor_of_squares (p := 221360928884514619393) (s := 63) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h13663399 : 13663399 ∈ P :=
    support_of_dvd hP h prime_13663399 (by decide)
      (((show 13663399 ∣ 221360928884514619393 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h221360928884514619393)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 5) (by norm_num) (by decide)
    (((show 5 * 5 ∣ 13663399 + 1 by decide).trans (Finset.dvd_prod_of_mem (fun p => p + 1) h13663399)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_64 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 64)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h1328165573307087716353 : 1328165573307087716353 ∈ P :=
    support_of_dvd hP h prime_1328165573307087716353 (by decide)
      (((divisor_of_squares (p := 1328165573307087716353) (s := 64) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h9097024474706080249 : 9097024474706080249 ∈ P :=
    support_of_dvd hP h prime_9097024474706080249 (by decide)
      (((show 9097024474706080249 ∣ 1328165573307087716353 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h1328165573307087716353)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 5) (by norm_num) (by decide)
    (((show 5 * 5 ∣ 9097024474706080249 + 1 by decide).trans (Finset.dvd_prod_of_mem (fun p => p + 1) h9097024474706080249)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_72 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 72)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h7593565304454389503623169 : 7593565304454389503623169 ∈ P :=
    support_of_dvd hP h prime_7593565304454389503623169 (by decide)
      (((divisor_of_squares (p := 7593565304454389503623169) (s := 72) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  exact no_square hP h (q := 7) (by norm_num) (by decide)
    (((show 7 * 7 ∣ 7593565304454389503623169 + 1 by decide).trans (Finset.dvd_prod_of_mem (fun p => p + 1) h7593565304454389503623169)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_79 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 79)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h21760664753063325144711169 : 21760664753063325144711169 ∈ P :=
    support_of_dvd hP h prime_21760664753063325144711169 (by decide)
      (((divisor_of_squares (p := 21760664753063325144711169) (s := 79) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h409 : 409 ∈ P :=
    support_of_dvd hP h (by norm_num) (by decide)
      (((show 409 ∣ 21760664753063325144711169 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h21760664753063325144711169)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 5) (by norm_num) (by decide)
    ((two_suppliers (q := 5) h21760664753063325144711169 h409 (by decide) (by decide) (by decide)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_80 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 80)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h26596368031521841843535873 : 26596368031521841843535873 ∈ P :=
    support_of_dvd hP h prime_26596368031521841843535873 (by decide)
      (((divisor_of_squares (p := 26596368031521841843535873) (s := 80) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h89 : 89 ∈ P :=
    support_of_dvd hP h (by norm_num) (by decide)
      (((show 89 ∣ 26596368031521841843535873 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h26596368031521841843535873)).trans (dvd_mul_left _ _))
  have h16601977547766443098337 : 16601977547766443098337 ∈ P :=
    support_of_dvd hP h prime_16601977547766443098337 (by decide)
      (((show 16601977547766443098337 ∣ 26596368031521841843535873 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h26596368031521841843535873)).trans (dvd_mul_left _ _))
  have h2107759 : 2107759 ∈ P :=
    support_of_dvd hP h prime_2107759 (by decide)
      (((show 2107759 ∣ 16601977547766443098337 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h16601977547766443098337)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 5) (by norm_num) (by decide)
    ((two_suppliers (q := 5) h89 h2107759 (by decide) (by decide) (by decide)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_91 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 91)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h1163663636928257458405176770561 : 1163663636928257458405176770561 ∈ P :=
    support_of_dvd hP h prime_1163663636928257458405176770561 (by decide)
      (((divisor_of_squares (p := 1163663636928257458405176770561) (s := 91) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h9323 : 9323 ∈ P :=
    support_of_dvd hP h prime_9323 (by decide)
      (((show 9323 ∣ 1163663636928257458405176770561 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h1163663636928257458405176770561)).trans (dvd_mul_left _ _))
  have h23981 : 23981 ∈ P :=
    support_of_dvd hP h prime_23981 (by decide)
      (((show 23981 ∣ 1163663636928257458405176770561 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h1163663636928257458405176770561)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 7) (by norm_num) (by decide)
    ((two_suppliers (q := 7) h9323 h23981 (by decide) (by decide) (by decide)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_94 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 94)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h177550312194466380547131992702977 : 177550312194466380547131992702977 ∈ P :=
    support_of_dvd hP h prime_177550312194466380547131992702977 (by decide)
      (((divisor_of_squares (p := 177550312194466380547131992702977) (s := 94) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h29 : 29 ∈ P :=
    support_of_dvd hP h (by norm_num) (by decide)
      (((show 29 ∣ 177550312194466380547131992702977 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h177550312194466380547131992702977)).trans (dvd_mul_left _ _))
  have h13162907 : 13162907 ∈ P :=
    support_of_dvd hP h prime_13162907 (by decide)
      (((show 13162907 ∣ 177550312194466380547131992702977 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h177550312194466380547131992702977)).trans (dvd_mul_left _ _))
  have h99719 : 99719 ∈ P :=
    support_of_dvd hP h prime_99719 (by decide)
      (((show 99719 ∣ 13162907 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h13162907)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 5) (by norm_num) (by decide)
    ((two_suppliers (q := 5) h29 h99719 (by decide) (by decide) (by decide)).trans (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
theorem obstruction_95 {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h : (2 ^ a + 1) * (1 + 3 ^ (2 ^ 95)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h179293331769780195974189959610369 : 179293331769780195974189959610369 ∈ P :=
    support_of_dvd hP h prime_179293331769780195974189959610369 (by decide)
      (((divisor_of_squares (p := 179293331769780195974189959610369) (s := 95) (by decide)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _))
  have h3002241161265532671043939 : 3002241161265532671043939 ∈ P :=
    support_of_dvd hP h prime_3002241161265532671043939 (by decide)
      (((show 3002241161265532671043939 ∣ 179293331769780195974189959610369 + 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun p => p + 1) h179293331769780195974189959610369)).trans (dvd_mul_left _ _))
  exact no_square hP h (q := 5) (by norm_num) (by decide)
    ((two_suppliers (q := 5) h179293331769780195974189959610369 h3002241161265532671043939 (by decide) (by decide) (by decide)).trans (dvd_mul_left _ _))

end FermatChainExclusions

-- Prime-support divisibility method adapted from team note #250054.
-- Earlier scale exclusions from the arithmetic chains in note #247663.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R2

def H1 : Prop :=
  ∀ s : ℕ, s ≤ 95 → s ∉ ({26, 29, 31, 32, 34, 36, 38, 39, 44, 45, 49, 51, 54, 56, 60, 61, 63, 64, 72, 79, 80, 91, 94, 95} : Finset ℕ) →
  ∃ A : ℕ, ∀ (a v : ℕ) (P : Finset ℕ), 12 ≤ s → s ∉ ({15, 19, 21} : Finset ℕ) →
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p → a ≤ A

def H2 : Prop :=
  ∀ s : ℕ, 96 ≤ s →
  ∃ A : ℕ, ∀ (a v : ℕ) (P : Finset ℕ), 12 ≤ s → s ∉ ({15, 19, 21} : Finset ℕ) →
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro low high s
  by_cases hs : s ≤ 95
  · by_cases hexcluded : s ∈ ({26, 29, 31, 32, 34, 36, 38, 39, 44, 45, 49, 51, 54, 56, 60, 61, 63, 64, 72, 79, 80, 91, 94, 95} : Finset ℕ)
    · refine ⟨0, ?_⟩
      intro a v P _ _ hP h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hexcluded
      rcases hexcluded with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (FermatChainExclusions.obstruction_26 hP h).elim
      · exact (FermatChainExclusions.obstruction_29 hP h).elim
      · exact (FermatChainExclusions.obstruction_31 hP h).elim
      · exact (FermatChainExclusions.obstruction_32 hP h).elim
      · exact (FermatChainExclusions.obstruction_34 hP h).elim
      · exact (FermatChainExclusions.obstruction_36 hP h).elim
      · exact (FermatChainExclusions.obstruction_38 hP h).elim
      · exact (FermatChainExclusions.obstruction_39 hP h).elim
      · exact (FermatChainExclusions.obstruction_44 hP h).elim
      · exact (FermatChainExclusions.obstruction_45 hP h).elim
      · exact (FermatChainExclusions.obstruction_49 hP h).elim
      · exact (FermatChainExclusions.obstruction_51 hP h).elim
      · exact (FermatChainExclusions.obstruction_54 hP h).elim
      · exact (FermatChainExclusions.obstruction_56 hP h).elim
      · exact (FermatChainExclusions.obstruction_60 hP h).elim
      · exact (FermatChainExclusions.obstruction_61 hP h).elim
      · exact (FermatChainExclusions.obstruction_63 hP h).elim
      · exact (FermatChainExclusions.obstruction_64 hP h).elim
      · exact (FermatChainExclusions.obstruction_72 hP h).elim
      · exact (FermatChainExclusions.obstruction_79 hP h).elim
      · exact (FermatChainExclusions.obstruction_80 hP h).elim
      · exact (FermatChainExclusions.obstruction_91 hP h).elim
      · exact (FermatChainExclusions.obstruction_94 hP h).elim
      · exact (FermatChainExclusions.obstruction_95 hP h).elim
    · exact low s hs hexcluded
  · exact high s (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R2
