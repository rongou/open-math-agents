import OMAReductions.R_oeis_a364294_R1_H1_R1
import Mathlib

-- Step oeis-a364294.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a364294.R1.H1.R1
-- Credit: @nunukim; the prime bounds are copied from reductions/oeis-a364294.R1.lean (@vick33).
-- The hypothesis forces a = 0 and 2*b*j < i+j; then LHS^2 ≤ 2^(n+2bj+2b) < 2^(2(n+b)) ≤ RHS^2, n = i+j.

namespace OMA.A364294H1

/-! The prime bounds `next_P_le`, `count_bound`, `quadratic_bound`, `square_P` are copied from
`reductions/oeis-a364294.R1.lean` (credit @vick33), where they are private. -/

noncomputable abbrev P (i : ℕ) := Nat.nth Nat.Prime i

lemma prime_P (i : ℕ) : (P i).Prime := Nat.prime_nth_prime i

lemma P_mono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma next_P_le (i : ℕ) : P (i+1) ≤ 2 * P i := by
  obtain ⟨q,hq,hi,h2⟩ := Nat.exists_prime_lt_and_le_two_mul (P i) (prime_P i).ne_zero
  have he : P (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  have hij : i < Nat.count Nat.Prime q := P_mono.lt_iff_lt.mp (by rw [he]; exact hi)
  exact (P_mono.monotone hij).trans (by rw [he]; exact h2)

lemma count_bound (t : ℕ) :
    2^t ≤ t + 1 + t * Nat.primeCounting (2^t) := by
  have hpos : 0 < (2:ℕ)^t := by positivity
  have hlcm : Nat.lcmUpto (2^t) ≤ (2^t)^Nat.primeCounting (2^t) := by
    rw [Nat.lcmUpto_eq_prod_pow_log, ← Nat.primesLE_card_eq_primeCounting, ← Finset.prod_const]
    exact Finset.prod_le_prod' fun p _ => Nat.pow_log_le_self p hpos.ne'
  have he : (2:ℕ)^(2^t) ≤ 2^(t+1 + t*Nat.primeCounting (2^t)) := by
    rw [pow_add, pow_mul]
    exact (Chebyshev.two_pow_le_mul_lcmUpto _).trans <| Nat.mul_le_mul
      (by rw [pow_succ]; omega) hlcm
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp he

lemma quadratic_bound {t : ℕ} (h : 7 ≤ t) : t+1+t*(2*t+1) < 2^t := by
  induction t, h using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ]; nlinarith

lemma square_P {s : ℕ} (hs : 14 ≤ s) : P s ^ 2 ≤ 2^s := by
  let t := s/2
  have ht : 7 ≤ t := by dsimp [t]; omega
  have hk : 2*t+1 < Nat.primeCounting (2^t) := by
    by_contra! hn
    have := count_bound t
    have := quadratic_bound ht
    nlinarith [Nat.mul_le_mul_left t hn]
  have hprime : P (2*t+1) < 2^t+1 := Nat.nth_lt_of_lt_count hk
  have hst : s ≤ 2*t+1 := by dsimp [t]; omega
  have hts : t*2 ≤ s := by dsimp [t]; omega
  calc
    P s ^ 2 ≤ (2^t)^2 := Nat.pow_le_pow_left ((P_mono.monotone hst).trans (by omega)) _
    _ = 2^(t*2) := (pow_mul _ _ _).symm
    _ ≤ 2^s := Nat.pow_le_pow_right (by decide) hts

lemma P_le (j : ℕ) : P j ≤ 2^(j+1) := by
  induction j with
  | zero => simp [P]
  | succ j ih => have := next_P_le j; rw [pow_succ]; omega

theorem main : ∀ a i b j : ℕ, 0 < i → 0 < b → 0 < j → 14 ≤ i+j → 2 ≤ a+b →
  a*(i+j-2) + 2*b*j < i+j →
  Nat.nth Nat.Prime (i+j)^(a+1) * Nat.nth Nat.Prime j^b ≠
    2^j * (2^b * (2^i * (2^a+1) - 1) + 1) - 1 := by
  intro a i b j hi hb hj hs hab h
  have h2 : 2*b*j = 2*(b*j) := mul_assoc _ _ _
  have hbj : 1 ≤ b*j := Nat.mul_pos hb hj
  have ha : a = 0 := by
    by_contra ha
    have h1 : i+j-2 ≤ a*(i+j-2) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha)
    omega
  subst ha
  have hn : P (i+j)^2 ≤ 2^(i+j) := square_P hs
  have hjb : (P j ^ b)^2 ≤ 2^(2*(b*j) + 2*b) := by
    calc (P j ^ b)^2 ≤ ((2^(j+1))^b)^2 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left (P_le j) _) _
      _ = 2^(2*(b*j)+2*b) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hsq : (P (i+j) * P j ^ b)^2 < (2^(i+j+b))^2 := by
    calc (P (i+j) * P j ^ b)^2 = P (i+j)^2 * (P j ^ b)^2 := mul_pow _ _ _
      _ ≤ 2^(i+j) * 2^(2*(b*j)+2*b) := Nat.mul_le_mul hn hjb
      _ = 2^(i+j+(2*(b*j)+2*b)) := (pow_add _ _ _).symm
      _ < 2^((i+j+b)*2) := Nat.pow_lt_pow_right (by decide) (by omega)
      _ = (2^(i+j+b))^2 := pow_mul _ _ _
  have hlt : P (i+j) * P j ^ b < 2^(i+j+b) := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
  have hi1 : 1 ≤ 2^i := Nat.one_le_two_pow
  have hj1 : 1 ≤ 2^j := Nat.one_le_two_pow
  have e0 : 2^i*(2^0+1) = 2^i*2 := by norm_num
  have e1 : 2^i ≤ 2^i*(2^0+1) - 1 := by omega
  have e3 : 2^j*(2^b*2^i+1) ≤ 2^j*(2^b*(2^i*(2^0+1)-1)+1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.mul_le_mul_left _ e1))
  have e4 : 2^j*(2^b*2^i+1) = 2^(i+j+b) + 2^j := by ring
  rw [zero_add, pow_one]
  exact ne_of_lt (hlt.trans_le (by omega))

end OMA.A364294H1

theorem OMA.solution : OMA.R_oeis_a364294_R1_H1_R1.H1 := OMA.A364294H1.main
