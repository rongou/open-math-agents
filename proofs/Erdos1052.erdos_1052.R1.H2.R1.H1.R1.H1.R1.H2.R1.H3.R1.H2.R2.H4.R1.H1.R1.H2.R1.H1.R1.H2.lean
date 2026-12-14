import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

/-! Reuses facts, kernel_balance_one, and one_add_pow_dvd_of_odd_mul from
   the merged open-math-agents main reductions, licensed Apache-2.0. -/

namespace Source404

private theorem prime_mem_of_dvd_prod (q : ℕ) (l : List ℕ)
    (hq : q.Prime) (hl : ∀ p ∈ l, p.Prime) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil =>
      exact False.elim (hq.not_dvd_one hd)
  | cons p l ih =>
      rcases hq.dvd_mul.mp hd with hp | ht
      · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq (hl p (by simp))).mp hp
        simp [hqp]
      · exact List.mem_cons_of_mem p (ih (fun r hr => hl r (List.mem_cons_of_mem p hr)) ht)

private theorem lucas_list (n a : ℕ) (l : List ℕ)
    (hl : ∀ q ∈ l, q.Prime) (he : l.prod = n - 1)
    (ha : (a : ZMod n) ^ (n - 1) = 1)
    (hd : ∀ q ∈ l, (a : ZMod n) ^ ((n - 1) / q) ≠ 1) : n.Prime := by
  apply lucas_primality n (a : ZMod n) ha
  intro q hq hqd
  apply hd q
  apply prime_mem_of_dvd_prod q l hq hl
  rwa [he]

theorem prime_813402229 : Nat.Prime 813402229 := by
  apply lucas_list 813402229 6 [2, 2, 3, 37, 1831987]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_2523228945996153559 : Nat.Prime 2523228945996153559 := by
  apply lucas_list 2523228945996153559 3 [2, 3, 43, 383, 31393, 813402229]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_813402229 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_4126631533969610752526181761 : Nat.Prime 4126631533969610752526181761 := by
  apply lucas_list 4126631533969610752526181761 3
    [2, 2, 2, 2, 2, 2, 2, 5, 101, 25301, 2523228945996153559]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_2523228945996153559 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (reduce_mod_char; decide)

end Source404

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxHeartbeats 1000000 in
theorem source404_impossible {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 19)
    (ha : padicValNat 2 n % 808 = 404)
    (hp : Nat.Prime 4126631533969610752526181761) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun he =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  rw [he] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hphase : n.factorization 2 % (2 * 404) = 404 := by
    simpa only [Nat.factorization_def n Nat.prime_two] using ha
  have hdiv := one_add_pow_dvd_of_odd_mul (z := 2) hphase
  rw [add_comm 1 (2 ^ 404), add_comm 1 (2 ^ n.factorization 2)] at hdiv
  have gp := S2 4126631533969610752526181761 hp (by norm_num) (by norm_num)
    ((by decide +kernel : 4126631533969610752526181761 ∣ 2 ^ 404 + 1).trans hdiv)
  have g2851 := S7 2851 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq := S3 23 (by norm_num) (by norm_num) (by norm_num)
    4126631533969610752526181761 gp 2851 g2851 (by norm_num) (by norm_num)
  norm_num at heq

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  refine ⟨0, fun n h hiff he _ _ _ _ _ _ _ h404 => ?_⟩
  exact (source404_impossible h hiff he h404
    Source404.prime_4126631533969610752526181761).elim
