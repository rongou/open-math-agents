import OMAStatements.S_arxiv_2212_12451
import Mathlib

theorem anti_pow_left {R : Type} [Ring R] (x y : R) (h : x * y = -(y * x)) (a : ℕ) :
    x ^ a * y = (-1) ^ a * (y * x ^ a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, mul_assoc, h, mul_neg, ← mul_assoc, ih, pow_succ]
    have hc := ((Commute.neg_one_left y).pow_left a).eq
    noncomm_ring

theorem anti_pow {R : Type} [Ring R] (x y : R) (h : x * y = -(y * x)) (a b : ℕ) :
    x ^ a * y ^ b = (-1) ^ (a * b) * (y ^ b * x ^ a) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, mul_assoc, anti_pow_left x y h a]
    have hc : ∀ z : R, Commute ((-1 : R) ^ a) z := fun z => (Commute.neg_one_left z).pow_left a
    rw [← mul_assoc (y ^ b), ((hc (y ^ b)).eq).symm, mul_add, pow_add, mul_one]
    noncomm_ring

theorem anti_odd {R : Type} [Ring R] (x y : R) (h : x * y = -(y * x)) (k : ℕ) (hk : Odd k) :
    x ^ k * y ^ k + y ^ k * x ^ k = 0 := by
  rw [anti_pow x y h k k, (Nat.odd_mul.mpr ⟨hk, hk⟩).neg_one_pow]
  noncomm_ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_12451.main := by
  intro R _ n
  induction n with
  | zero => intro M _ k _; simp
  | succ n ih =>
    intro M hM k hk
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ih (fun i => M i.succ)
      (fun i j hij => hM _ _ (fun h => hij (Fin.succ_injective _ h))) k hk]
    have hcross : M 0 ^ k * (∑ i : Fin n, M i.succ ^ k) + (∑ i : Fin n, M i.succ ^ k) * M 0 ^ k = 0 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      exact anti_odd _ _ (hM 0 i.succ (Fin.succ_ne_zero i).symm) k hk
    set S := ∑ i : Fin n, M i.succ ^ k
    have hexp : (M 0 ^ k + S) ^ 2 = M 0 ^ k * M 0 ^ k + (M 0 ^ k * S + S * M 0 ^ k) + S ^ 2 := by
      noncomm_ring
    rw [hexp, hcross, add_zero, ← pow_mul, two_mul, pow_add]
