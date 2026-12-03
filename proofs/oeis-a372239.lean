import OMAStatements.S_oeis_a372239

namespace OMA.P_oeis_a372239

open OMA.S_oeis_a372239 PowerSeries Finset

private noncomputable def B : PowerSeries ℤ :=
  PowerSeries.mk fun n => ∑ k ∈ range (n + 1), (2 : ℤ) ^ (n - k) * k.centralBinom

private lemma one_sub_two_X_mul_B : (1 - 2 * X : PowerSeries ℤ) * B = invSqrt := by
  ext n
  cases n with
  | zero => simp [B, invSqrt, sub_mul]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, show (2 * X : PowerSeries ℤ) * B = (2 : ℤ) • (X * B) by
      rw [zsmul_eq_mul]; ring, map_zsmul, coeff_succ_X_mul, zsmul_eq_mul]
    simp only [B, invSqrt, coeff_mk, sum_range_succ _ (n + 1), Nat.sub_self, pow_zero, one_mul,
      mul_sum]
    have h : ∑ k ∈ range (n + 1), (2 : ℤ) ^ (n + 1 - k) * k.centralBinom =
        ∑ k ∈ range (n + 1), 2 * ((2 : ℤ) ^ (n - k) * k.centralBinom) :=
      sum_congr rfl fun k hk => by
        rw [show n + 1 - k = (n - k) + 1 by have := mem_range.mp hk; omega, pow_succ]; ring
    simp only [Int.cast_ofNat] at *
    linarith

private lemma a_succ (n : ℕ) :
    a (n + 1) = ((n + 1).centralBinom : ℤ) +
      4 * ∑ k ∈ range (n + 1), (2 : ℤ) ^ (n - k) * k.centralBinom := by
  have hu : IsUnit (1 - 2 * X : PowerSeries ℤ) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hinv : Ring.inverse (1 - 2 * X : PowerSeries ℤ) * invSqrt = B := by
    rw [← one_sub_two_X_mul_B, Ring.inverse_mul_cancel_left _ _ hu]
  have hf : f = B + (2 : ℤ) • (X * B) := by
    rw [f, mul_assoc, hinv, zsmul_eq_mul]; ring
  have hrec := congrArg (coeff (n + 1)) one_sub_two_X_mul_B
  rw [sub_mul, one_mul, map_sub, show (2 * X : PowerSeries ℤ) * B = (2 : ℤ) • (X * B) by
    rw [zsmul_eq_mul]; ring, map_zsmul, coeff_succ_X_mul, zsmul_eq_mul, invSqrt, coeff_mk] at hrec
  rw [a, hf, map_add, map_zsmul, coeff_succ_X_mul, zsmul_eq_mul]
  have hBn : coeff n B = ∑ k ∈ range (n + 1), (2 : ℤ) ^ (n - k) * k.centralBinom := by
    simp [B]
  simp only [Int.cast_ofNat] at *
  linarith

private lemma key (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) :
    ((a p : ℤ) : ZMod p) = 2 + 4 * (-1) ^ (p / 2) := by
  have : Fact p.Prime := ⟨hp⟩
  set m := p / 2
  have hpm : p = 2 * m + 1 := by omega
  have hc : ∀ k < p, (k.centralBinom : ZMod p) = (-4) ^ k * (m.choose k : ZMod p) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 : ((k : ZMod p) + 1) * ((k + 1).centralBinom : ZMod p) =
          2 * (2 * (k : ZMod p) + 1) * (k.centralBinom : ZMod p) := by
        simpa [Nat.cast_add, Nat.cast_mul] using
          congrArg (Nat.cast : ℕ → ZMod p) (Nat.succ_mul_centralBinom_succ k)
      have h2 : ((k : ZMod p) + 1) * (m.choose (k + 1) : ZMod p) =
          ((m : ZMod p) - k) * (m.choose k : ZMod p) := by
        rcases le_or_gt k m with h | h
        · have := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq m k)
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h] at this
          push_cast at this; linear_combination this
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt h]; simp
      have hm : (2 : ZMod p) * m = -1 := by
        have h : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hpm, ZMod.natCast_self]
        push_cast at h; linear_combination h
      have hne : ((k : ZMod p) + 1) ≠ 0 := by
        rw [← Nat.cast_one, ← Nat.cast_add, Ne, ZMod.natCast_eq_zero_iff]
        exact fun hd => by have := Nat.le_of_dvd (Nat.succ_pos k) hd; omega
      apply mul_left_cancel₀ hne
      rw [h1, ih (by omega), pow_succ]
      linear_combination (2 * (-4) ^ k * (m.choose k : ZMod p)) * hm - (-4) ^ k * (-4) * h2
  have hcp : (p.centralBinom : ZMod p) = 2 := by
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * p) (k := p) (p := p)
    simp [Nat.mul_div_cancel 2 hp.pos, Nat.div_self hp.pos] at h
    rw [Nat.centralBinom_eq_two_mul_choose, (ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
    norm_num [Nat.choose]
  have h2 : (2 : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one fun h => by
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h')
      have := hp.two_le; omega
  have hsum : ∑ k ∈ range p, (2 : ZMod p) ^ (p - 1 - k) * k.centralBinom = (-1) ^ m := by
    have hterm : ∀ k ∈ range p, (2 : ZMod p) ^ (p - 1 - k) * k.centralBinom =
        (-2 : ZMod p) ^ k * 1 ^ (m - k) * m.choose k := fun k hk => by
      have hk' := mem_range.mp hk
      rw [hc k hk', one_pow, mul_one, ← mul_assoc, show (-4 : ZMod p) = 2 * (-2) by norm_num,
        mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega), h2, one_mul]
    rw [sum_congr rfl hterm, ← sum_subset (range_mono (by omega : m + 1 ≤ p)) fun x _ hx => by
      rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hx; omega)]; simp,
      ← add_pow (-2 : ZMod p) 1 m]
    norm_num
  have ha := a_succ (p - 1)
  rw [Nat.sub_add_cancel hp.one_le] at ha
  rw [ha]; push_cast; rw [hcp, hsum]

end OMA.P_oeis_a372239

theorem OMA.solution : type_of% @OMA.S_oeis_a372239.main :=
  ⟨fun p hp h4 => by
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [OMA.P_oeis_a372239.key p hp (by omega), (Nat.even_iff.mpr (by omega)).neg_one_pow]
    norm_num,
   fun p hp h4 => by
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [OMA.P_oeis_a372239.key p hp (by omega), (Nat.odd_iff.mpr (by omega)).neg_one_pow]
    norm_num⟩
