import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R3
import Mathlib

/-!
Give each prime an integer weight by expanding the prime divisors of its
successor, except when the prime divides the fixed coefficient. A marked
test counts occurrences of one prime in the resulting product.
-/

namespace OMA.P_Erdos1052_stopped_forest

open scoped BigOperators

private theorem q0 {q p : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hp : p ∈ (1 + q).primeFactors) : p < q := by
  by_cases hp2 : p = 2
  · omega
  · have hqOdd := hq.eq_two_or_odd.resolve_left (by omega)
    have hTwo : 2 ∣ 1 + q := by omega
    have hPrime := Nat.prime_of_mem_primeFactors hp
    have hDvd := Nat.dvd_of_mem_primeFactors hp
    have hProduct : p * 2 ∣ 1 + q :=
      Nat.Prime.dvd_mul_of_dvd_ne hp2 hPrime Nat.prime_two hDvd hTwo
    have hLe := Nat.le_of_dvd (show 0 < 1 + q by omega) hProduct
    omega

private noncomputable def q1 (c q : ℕ) : ℕ :=
  Nat.strongRecOn q fun n recur =>
    if h : n.Prime ∧ 3 ≤ n then
      if n ∣ c then n
      else n * ∏ p : (1 + n).primeFactors,
        recur p.1 (q0 h.1 h.2 p.2) ^ (1 + n).factorization p.1
    else 1

private theorem q2 (c q : ℕ) :
    q1 c q =
      if q.Prime ∧ 3 ≤ q then
        if q ∣ c then q
        else q * ∏ p : (1 + q).primeFactors, q1 c p.1 ^ (1 + q).factorization p.1
      else 1 := by
  unfold q1
  rw [Nat.strongRecOn_eq]
  by_cases h : q.Prime ∧ 3 ≤ q
  · rw [dif_pos h, if_pos h]
  · rw [dif_neg h, if_neg h]

private theorem q3 (c q : ℕ) : 0 < q1 c q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    rw [q2]
    by_cases hq : q.Prime ∧ 3 ≤ q
    · rw [if_pos hq]
      by_cases hd : q ∣ c
      · rw [if_pos hd]
        exact hq.1.pos
      · rw [if_neg hd]
        apply Nat.mul_pos hq.1.pos
        exact Finset.prod_pos fun p _ =>
          pow_pos (ih p.1 (q0 hq.1 hq.2 p.2)) _
    · rw [if_neg hq]
      exact Nat.one_pos

private def q4 (w : ℕ → ℕ) : ℕ →* ℕ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p e => w p ^ e
  map_one' := by simp
  map_mul' := by
    intro a b
    change (if a * b = 0 then 0 else (a * b).factorization.prod (fun p e => w p ^ e)) =
      (if a = 0 then 0 else a.factorization.prod (fun p e => w p ^ e)) *
      (if b = 0 then 0 else b.factorization.prod (fun p e => w p ^ e))
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    rw [if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb, Nat.factorization_mul ha hb]
    exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private theorem q5 (w : ℕ → ℕ) {n : ℕ} (hn : n ≠ 0) :
    q4 w n = ∏ p ∈ n.primeFactors, w p ^ n.factorization p := by
  change (if n = 0 then 0 else n.factorization.prod (fun p e => w p ^ e)) = _
  rw [if_neg hn, Nat.prod_factorization_eq_prod_primeFactors]

private theorem q6 (w : ℕ → ℕ) {q : ℕ} (hq : q.Prime) :
    q4 w q = w q := by
  rw [q5 w hq.ne_zero, hq.primeFactors, Finset.prod_singleton,
    hq.factorization_self, pow_one]

private noncomputable def q7 (c : ℕ) : ℕ →* ℕ := q4 (q1 c)

private theorem q8 (c : ℕ) : q7 c 0 = 0 := rfl

private theorem q9 (c : ℕ) : q7 c 2 = 1 := by
  unfold q7
  rw [q6 _ Nat.prime_two, q2]
  simp

private theorem q10 (c n : ℕ) (hn : 0 < n) : 0 < q7 c n := by
  unfold q7
  rw [q5 _ hn.ne']
  exact Finset.prod_pos fun p _ => pow_pos (q3 c p) _

private theorem q11 (c q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) :
    q7 c q = if q ∣ c then q else q * q7 c (1 + q) := by
  unfold q7
  rw [q6 _ hq, q2, if_pos ⟨hq, hq3⟩,
    q5 _ (show 1 + q ≠ 0 by omega)]
  by_cases hd : q ∣ c
  · simp [hd]
  · simp only [if_neg hd]
    exact congrArg (fun product : ℕ => q * product)
      (Finset.prod_coe_sort (1 + q).primeFactors
        (fun p => q1 c p ^ (1 + q).factorization p))

private theorem q12 (c : ℕ) (hc : Odd c) : q7 c c = c := by
  have hc0 : c ≠ 0 := by
    obtain ⟨j, hj⟩ := hc
    omega
  unfold q7
  rw [q5 _ hc0]
  calc
    _ = ∏ p ∈ c.primeFactors, p ^ c.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := fun h => hc.not_two_dvd_nat (h ▸ hdvd)
      have hp3 : 3 ≤ p := by have := hpp.two_le; omega
      rw [q2, if_pos ⟨hpp, hp3⟩, if_pos hdvd]
    _ = c := (Nat.prod_primeFactors_pow_factorization hc0).symm

private def q13 (r : ℕ) : ℕ →* ℕ where
  toFun n := if n = 0 then 0 else 2 ^ n.factorization r
  map_one' := by simp
  map_mul' := by
    intro a b
    change (if a * b = 0 then 0 else 2 ^ (a * b).factorization r) =
      (if a = 0 then 0 else 2 ^ a.factorization r) *
      (if b = 0 then 0 else 2 ^ b.factorization r)
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    rw [if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb, Nat.factorization_mul ha hb,
      Finsupp.add_apply, pow_add]

private theorem q14 (r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    q13 r n = 2 ^ n.factorization r := by
  change (if n = 0 then 0 else _) = _
  rw [if_neg hn]

private theorem q15 (r q : ℕ) (hq : q.Prime) :
    q13 r q = if q = r then 2 else 1 := by
  rw [q14 r hq.ne_zero, hq.factorization]
  by_cases h : q = r
  · simp [h]
  · simp [h, Ne.symm h]

private theorem q16 (c r n : ℕ) (hn : 0 < n) :
    0 < q13 r (q7 c n) := by
  rw [q14 r (q10 c n hn).ne']
  positivity

private theorem q17 (c r q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) :
    q13 r (q7 c q) ≤
      (if q = r then 2 else 1) * q13 r (q7 c (1 + q)) := by
  rw [q11 c q hq hq3]
  by_cases h : q ∣ c
  · rw [if_pos h, q15 r q hq]
    exact Nat.le_mul_of_pos_right _ (q16 c r (1 + q) (by omega))
  · rw [if_neg h, map_mul, q15 r q hq]

theorem q18 :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R3.H1 := by
  intro c hc
  refine ⟨q7 c, ⟨q8 c, q9 c, q10 c, q11 c⟩, ?_⟩
  intro x hx test r
  have htest := test r ((q13 r).comp (q7 c)) (by simp [q9])
    (q16 c r) (q17 c r)
  change q13 r (q7 c x) ≤ 2 * q13 r (q7 c c) at htest
  have hc0 : c ≠ 0 := by
    obtain ⟨j, hj⟩ := hc
    omega
  rw [q12 c hc, q14 r (q10 c x hx).ne',
    q14 r hc0, ← pow_succ'] at htest
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp htest |>.trans_eq (Nat.add_comm _ _)

end OMA.P_Erdos1052_stopped_forest

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R3.H1 :=
  OMA.P_Erdos1052_stopped_forest.q18
