import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R2
import Mathlib

namespace OMAFaddatCunR2

theorem key (r q : ℕ) (hq : q.Prime) (h : q ∣ 2 ^ (2 ^ r) + 1) (i : ℕ) (hi : i < 2 ^ r)
    (hd : q ∣ 2 ^ i + 1) : False := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := (Nat.dvd_add_right (dvd_pow_self 2 (by positivity))).mp h
    omega
  haveI : Fact (2 < q) := ⟨by have := hq.two_le; omega⟩
  have hne : (-1 : ZMod q) ≠ 1 := ZMod.neg_one_ne_one
  have e1 : ((2 ^ (2 ^ r) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
  have e2 : ((2 ^ i + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at e1 e2
  have f1 : (2 : ZMod q) ^ (2 ^ r) = -1 := eq_neg_of_add_eq_zero_left e1
  have f2 : (2 : ZMod q) ^ i = -1 := eq_neg_of_add_eq_zero_left e2
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hnot : ¬ (2 : ZMod q) ^ (2 ^ r) = 1 := by rw [f1]; exact hne
  have hfin : (2 : ZMod q) ^ (2 ^ (r + 1)) = 1 := by
    rw [pow_succ, pow_mul, f1]; norm_num
  have hord : orderOf (2 : ZMod q) = 2 ^ (r + 1) := orderOf_eq_prime_pow hnot hfin
  have h2i : (2 : ZMod q) ^ (2 * i) = 1 := by
    rw [mul_comm, pow_mul, f2]; norm_num
  have hdvd := orderOf_dvd_of_pow_eq_one h2i
  rw [hord, pow_succ, mul_comm] at hdvd
  have hri : 2 ^ r ∣ i := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdvd
  obtain rfl := Nat.eq_zero_of_dvd_of_lt hri hi
  rw [pow_zero] at f2
  exact hne f2.symm

end OMAFaddatCunR2

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2.H2 :=
  OMAFaddatCunR2.key

