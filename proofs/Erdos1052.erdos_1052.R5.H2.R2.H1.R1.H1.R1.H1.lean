import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R5.H2.R2.H1.R1.H1.R1.H1: Least exponent d with q dividing 1+2^d divides a with odd quotient (order argument in ZMod q); the q-adic valuations agree by lifting the exponent since q does not divide a/d
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H1_R1.H1 := by
  intro a q hq ha h2a hdvd
  haveI : Fact q.Prime := ⟨hq⟩
  have cv : ∀ j : ℕ, q ∣ 1 + 2 ^ j ↔ (2 : ZMod q) ^ j = -1 := by
    intro j
    rw [← CharP.cast_eq_zero_iff (ZMod q) q (1 + 2 ^ j)]
    push_cast
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  have hex : ∃ j : ℕ, q ∣ 1 + 2 ^ j := ⟨a, hdvd⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Nat.find hex := ⟨_, rfl⟩
  have hdq : q ∣ 1 + 2 ^ d := by
    rw [hd]; exact Nat.find_spec hex
  have hmin : ∀ j < d, ¬ q ∣ 1 + 2 ^ j := by
    intro j hj
    rw [hd] at hj
    exact Nat.find_min hex hj
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exfalso
      rw [h, pow_zero] at hdq
      have h2 : q ≤ 1 + 1 := Nat.le_of_dvd (by norm_num) hdq
      omega
    · exact h
  have hxd : (2 : ZMod q) ^ d = -1 := (cv d).mp hdq
  have hxa : (2 : ZMod q) ^ a = -1 := (cv a).mp hdvd
  have hsplit : a = d * (a / d) + a % d := (Nat.div_add_mod a d).symm
  have hr : a % d < d := Nat.mod_lt a hd0
  have hx2 : (2 : ZMod q) ^ a = (-1) ^ (a / d) * (2 : ZMod q) ^ (a % d) := by
    have e0 : (2 : ZMod q) ^ a = (2 : ZMod q) ^ (d * (a / d) + a % d) := by
      rw [← hsplit]
    rw [e0, pow_add, pow_mul, hxd]
  have hkodd : Odd (a / d) := by
    rcases Nat.even_or_odd (a / d) with hev | hod
    · exfalso
      rw [Even.neg_one_pow hev, one_mul] at hx2
      have h3 : (2 : ZMod q) ^ (a % d) = -1 := by
        rw [← hx2]; exact hxa
      exact hmin (a % d) hr ((cv (a % d)).mpr h3)
    · exact hod
  have hr0 : a % d = 0 := by
    by_contra hne0
    rw [Odd.neg_one_pow hkodd] at hx2
    have h3 : (2 : ZMod q) ^ (a % d) = 1 := by
      linear_combination (-1 : ZMod q) * hxa + hx2
    have h5 : (2 : ZMod q) ^ (d - a % d) * (2 : ZMod q) ^ (a % d) = (2 : ZMod q) ^ d := by
      rw [← pow_add]
      congr 1
      omega
    rw [h3, mul_one, hxd] at h5
    exact hmin (d - a % d) (by omega) ((cv (d - a % d)).mpr h5)
  have hda : d ∣ a := Nat.dvd_of_mod_eq_zero hr0
  refine ⟨d, hda, hdq, hmin, ?_, hkodd⟩
  have hqodd : Odd q := hq.eq_two_or_odd'.resolve_left (by omega)
  have hsum : q ∣ 2 ^ d + 1 := by
    rw [add_comm]; exact hdq
  have hnd : ¬ q ∣ 2 ^ d := by
    intro h
    have h2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h)
    omega
  have L := padicValNat.pow_add_pow hqodd hsum hnd hkodd
  have hk0 : padicValNat q (a / d) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro h
    have hkpos : 0 < a / d := Nat.div_pos (Nat.le_of_dvd ha hda) hd0
    have h1 := Nat.le_of_dvd hkpos h
    have h2 : a / d ≤ a := Nat.div_le_self a d
    omega
  have e1 : (2 ^ d) ^ (a / d) = 2 ^ a := by
    rw [← pow_mul, Nat.mul_div_cancel' hda]
  rw [e1, one_pow, hk0, add_zero] at L
  rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq, add_comm 1 (2 ^ a), add_comm 1 (2 ^ d)]
  exact L
