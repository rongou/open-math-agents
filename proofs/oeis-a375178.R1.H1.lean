import OMAReductions.R_oeis_a375178_R1

-- Credit: @sashaMSU

open Finset
namespace OMA.BinomialSupercongruence

private def invNatural (m k : ℕ) : ZMod m := (k : ZMod m)⁻¹

private def harmonic (m k : ℕ) : ZMod m :=
  ∑ j ∈ Ico 1 k, invNatural m j

private theorem reflect_interval {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) {p a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ p) :
    ∑ k ∈ Ico a b, f (p - k) = ∑ k ∈ Ico (p + 1 - b) (p + 1 - a), f k := by
  refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    obtain ⟨hka, hkb⟩ := mem_Ico.mp hk
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i hi j hj he
    obtain ⟨_, hi'⟩ := mem_Ico.mp hi
    obtain ⟨_, hj'⟩ := mem_Ico.mp hj
    omega
  · intro k hk
    obtain ⟨hkl, hku⟩ := mem_Ico.mp hk
    refine ⟨p - k, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩

private theorem reflect_whole {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) {p : ℕ} :
    ∑ k ∈ Ico 1 p, f (p - k) = ∑ k ∈ Ico 1 p, f k := by
  simpa only [show p + 1 - p = 1 by omega, Nat.add_sub_cancel] using
    reflect_interval f (p := p) (a := 1) (b := p) le_rfl le_rfl

private theorem sum_residues {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p) :
    ∑ k ∈ range p, f (k : ZMod p) = ∑ x : ZMod p, f x := by
  refine Finset.sum_bij (fun k _ => (k : ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj he
    have e := congrArg ZMod.val he
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),
      ZMod.val_natCast_of_lt (mem_range.mp hj)] using e
  · intro x _
    exact ⟨x.val, mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

private theorem inv_power_sum {p d : ℕ} [Fact p.Prime] (hd : 0 < d)
    (hp : d < p - 1) : ∑ k ∈ Ico 1 p, (invNatural p k) ^ d = 0 := by
  rw [Finset.sum_Ico_eq_sub _ (Fact.out : p.Prime).one_lt.le]
  have h0 : invNatural p 0 ^ d = 0 := by
    simp [invNatural, zero_pow hd.ne']
  rw [Finset.sum_range_one, h0, sub_zero]
  change (∑ k ∈ range p, ((k : ZMod p)⁻¹) ^ d) = 0
  rw [sum_residues (fun x : ZMod p => x⁻¹ ^ d)]
  calc
    ∑ x : ZMod p, (x⁻¹) ^ d = ∑ x : ZMod p, x ^ d :=
      Fintype.sum_equiv (Equiv.inv _) _ _ (fun _ => rfl)
    _ = 0 := FiniteField.sum_pow_lt_card_sub_one _ _ (by simpa only [ZMod.card] using hp)

private theorem inv_reflect_prime {p k : ℕ} [Fact p.Prime] (hk : k ≤ p) :
    invNatural p (p - k) = -invNatural p k := by
  simp [invNatural, Nat.cast_sub hk]

private theorem harmonic_reflect {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    {k : ℕ} (hk : k ∈ Ico 1 p) :
    harmonic p (p - k) = harmonic p k + invNatural p k := by
  obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
  have htot : ∑ j ∈ Ico 1 p, invNatural p j = 0 := by
    simpa only [pow_one] using inv_power_sum (p := p) (d := 1) (by decide) (by omega)
  have hreflect : ∑ j ∈ Ico (p - k) p, invNatural p j = -∑ j ∈ Ico 1 (k + 1), invNatural p j := by
    calc
      _ = ∑ j ∈ Ico (p - k) p, -invNatural p (p - j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [inv_reflect_prime (mem_Ico.mp hj).2.le, neg_neg]
      _ = -∑ j ∈ Ico (p - k) p, invNatural p (p - j) := Finset.sum_neg_distrib _
      _ = _ := by
        have h1 : p + 1 - p = 1 := by omega
        have h2 : p + 1 - (p - k) = k + 1 := by omega
        rw [reflect_interval _ (by omega : 1 ≤ p - k) le_rfl, h1, h2]
  have h := Finset.sum_Ico_consecutive (invNatural p) (show 1 ≤ p - k by omega)
    (show p - k ≤ p by omega)
  rw [htot, hreflect, Finset.sum_Ico_succ_top hk1] at h
  change harmonic p (p - k) + -(harmonic p k + invNatural p k) = 0 at h
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)

private theorem not_dvd_of_small {p k : ℕ} (hk : k ∈ Ico 1 p) : ¬ p ∣ k := by
  intro hd
  obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
  exact (not_le_of_gt hkp) (Nat.le_of_dvd (by omega) hd)

private theorem mixed_sum_prime {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    ∑ k ∈ Ico 1 p, invNatural p k ^ 3 * harmonic p k = 0 := by
  let S := ∑ k ∈ Ico 1 p, invNatural p k ^ 3 * harmonic p k
  have hS : S = -S := calc
    S = ∑ k ∈ Ico 1 p, invNatural p (p - k) ^ 3 * harmonic p (p - k) :=
      (reflect_whole (fun k => invNatural p k ^ 3 * harmonic p k)).symm
    _ = ∑ k ∈ Ico 1 p, (-(invNatural p k ^ 3 * harmonic p k) + -(invNatural p k ^ 4)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [inv_reflect_prime (mem_Ico.mp hk).2.le, harmonic_reflect hp hk]
      ring
    _ = -S := by
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib,
        inv_power_sum (by decide : 0 < 4) (by omega : 4 < p - 1)]
      simp [S]
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    exact (not_dvd_of_small (p := p) (k := 2) (mem_Ico.mpr ⟨by decide, by omega⟩))
      ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have h2 : 2 * S = 0 := by linear_combination hS
  exact (mul_eq_zero.mp h2).resolve_left htwo

private def reducePrime (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (show p ∣ p ^ 2 from ⟨p, pow_two p⟩) (ZMod p)

private theorem square_zero (p : ℕ) : ((p : ZMod (p ^ 2))) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private theorem inv_unit {p k : ℕ} (hp : p.Prime) (hk : k ∈ Ico 1 p) :
    IsUnit (k : ZMod (p ^ 2)) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr (not_dvd_of_small hk)

private theorem mul_inv_natural {p k : ℕ} (hp : p.Prime) (hk : k ∈ Ico 1 p) :
    (k : ZMod (p ^ 2)) * invNatural (p ^ 2) k = 1 :=
  ZMod.mul_inv_of_unit _ (inv_unit hp hk)

private theorem reduce_inverse {p k : ℕ} (hp : p.Prime) (hk : k ∈ Ico 1 p) :
    reducePrime p (invNatural (p ^ 2) k) = invNatural p k := by
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  simpa only [map_mul, map_natCast, map_one] using
    congrArg (reducePrime p) (mul_inv_natural hp hk)

private theorem reduce_harmonic {p k : ℕ} (hp : p.Prime) (hk : k ≤ p) :
    reducePrime p (harmonic (p ^ 2) k) = harmonic p k := by
  simp only [harmonic, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hj1, hjk⟩ := mem_Ico.mp hj
  exact reduce_inverse hp (mem_Ico.mpr ⟨hj1, hjk.trans_le hk⟩)

private theorem annihilate_kernel {p : ℕ} (hp : p.Prime) (x : ZMod (p ^ 2))
    (hx : reducePrime p x = 0) : (p : ZMod (p ^ 2)) * x = 0 := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hxval := ZMod.natCast_zmod_val x
  have hdvd : p ∣ x.val := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [← map_natCast (reducePrime p), hxval, hx])
  obtain ⟨j, hj⟩ := hdvd
  rw [← hxval, hj, Nat.cast_mul, ← mul_assoc, ← pow_two, square_zero, zero_mul]

private theorem inv_reflect_square {p k : ℕ} (hp : p.Prime) (hk : k ∈ Ico 1 p) :
    invNatural (p ^ 2) (p - k) =
      -invNatural (p ^ 2) k - (p : ZMod (p ^ 2)) * invNatural (p ^ 2) k ^ 2 := by
  have hk' := (mem_Ico.mp hk).2.le
  let A := invNatural (p ^ 2) k
  let P : ZMod (p ^ 2) := p
  let K : ZMod (p ^ 2) := k
  have hKA : K * A = 1 := mul_inv_natural hp hk
  have hPP : P ^ 2 = 0 := square_zero p
  unfold invNatural at ⊢
  apply ZMod.inv_eq_of_mul_eq_one
  rw [Nat.cast_sub hk']
  change (P - K) * (-A - P * A ^ 2) = 1
  calc
    _ = K * A + P * A * (K * A - 1) - P ^ 2 * A ^ 2 := by ring
    _ = 1 := by simp [hKA, hPP]

private theorem inverse_cube_sum {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    ∑ k ∈ Ico 1 p, (invNatural (p ^ 2) k) ^ 3 = 0 := by
  have hp' : p.Prime := Fact.out
  let P : ZMod (p ^ 2) := p
  let S := ∑ k ∈ Ico 1 p, invNatural (p ^ 2) k ^ 3
  let T := ∑ k ∈ Ico 1 p, invNatural (p ^ 2) k ^ 4
  have hT : P * T = 0 := by
    apply annihilate_kernel hp'
    dsimp [T]
    rw [map_sum]
    simp_rw [map_pow]
    calc
      _ = ∑ k ∈ Ico 1 p, invNatural p k ^ 4 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [reduce_inverse hp' hk]
      _ = 0 := inv_power_sum (by decide) (by omega)
  have hS : S = -S - (3 * P) * T := calc
    S = ∑ k ∈ Ico 1 p, invNatural (p ^ 2) (p - k) ^ 3 :=
      (reflect_whole (fun k => invNatural (p ^ 2) k ^ 3)).symm
    _ = ∑ k ∈ Ico 1 p, (-(invNatural (p ^ 2) k ^ 3) - (3 * P) * invNatural (p ^ 2) k ^ 4) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [inv_reflect_square hp' hk]
      change (-invNatural (p ^ 2) k - P * invNatural (p ^ 2) k ^ 2) ^ 3 = _
      have hP : P ^ 2 = 0 := square_zero p
      linear_combination -(3 * invNatural (p ^ 2) k ^ 5 + P * invNatural (p ^ 2) k ^ 6) * hP
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  have htwo : IsUnit (2 : ZMod (p ^ 2)) := inv_unit (k := 2) hp' (mem_Ico.mpr ⟨by decide, by omega⟩)
  apply htwo.mul_left_cancel
  rw [mul_zero]
  linear_combination hS - 3 * hT

private theorem mixed_sum_square {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    (p : ZMod (p ^ 2)) *
      (∑ k ∈ Ico 1 p, invNatural (p ^ 2) k ^ 3 * harmonic (p ^ 2) k) = 0 := by
  have hp' : p.Prime := Fact.out
  apply annihilate_kernel hp'
  rw [map_sum]
  calc
    _ = ∑ k ∈ Ico 1 p, invNatural p k ^ 3 * harmonic p k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [map_mul, map_pow, reduce_inverse hp' hk, reduce_harmonic hp' (mem_Ico.mp hk).2.le]
    _ = 0 := mixed_sum_prime hp


private def quotient (p k : ℕ) : ℕ := (p + k - 1).choose k / p

private theorem choose_normalization {p k : ℕ} (hp : p.Prime) (hk : k ∈ Ico 1 p) :
    (p + k - 1).choose k = p * quotient p k ∧
      k * quotient p k = (p + k - 1).choose (k - 1) := by
  have he := Nat.choose_succ_right_eq (p + k - 1) (k - 1)
  have hk1 := (mem_Ico.mp hk).1
  have hdiff : p + k - 1 - (k - 1) = p := by omega
  rw [Nat.sub_add_cancel hk1, hdiff] at he
  have hdiv : p ∣ (p + k - 1).choose k := (hp.dvd_mul.mp (he.symm ▸ dvd_mul_left p _)).resolve_right
    (not_dvd_of_small hk)
  have hq : (p + k - 1).choose k = p * quotient p k := (Nat.mul_div_cancel' hdiv).symm
  refine ⟨hq, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
  rw [← mul_assoc, mul_comm p k, mul_assoc, ← hq, mul_comm k, he, mul_comm]

/-- Expanding the product of the normalized factorial factors to first order in p. -/
private theorem choose_prefix {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    (((p + k).choose k : ℕ) : ZMod (p ^ 2)) =
      1 + (p : ZMod (p ^ 2)) * harmonic (p ^ 2) (k + 1) := by
  induction k with
  | zero => simp [harmonic]
  | succ k ih =>
    let R := ZMod (p ^ 2)
    let P : R := p
    let K : R := k + 1
    let A := invNatural (p ^ 2) (k + 1)
    let H := harmonic (p ^ 2) (k + 1)
    let C (i : ℕ) : R := ((p + i).choose i : ℕ)
    have hmem : k + 1 ∈ Ico 1 p := mem_Ico.mpr ⟨by omega, hk⟩
    have hunit : IsUnit K := by
      simpa only [K, R, Nat.cast_add, Nat.cast_one] using inv_unit hp hmem
    have hKA : K * A = 1 := by
      simpa only [K, A, R, Nat.cast_add, Nat.cast_one] using mul_inv_natural hp hmem
    have hstep : K * C (k + 1) = (P + K) * C k := by
      have hn := (Nat.add_one_mul_choose_eq (p + k) k).symm
      have hn' : (k + 1) * (p + (k + 1)).choose (k + 1) =
          (p + (k + 1)) * (p + k).choose k := by
        simpa only [Nat.add_assoc, Nat.mul_comm] using hn
      simpa only [K, C, P, R, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
        congrArg (fun t : ℕ => (t : ZMod (p ^ 2))) hn'
    have hrec : C (k + 1) = (1 + P * A) * C k := by
      apply hunit.mul_left_cancel
      calc
        _ = (P + K) * C k := hstep
        _ = (K + P * (K * A)) * C k := by rw [hKA, mul_one, add_comm]
        _ = K * ((1 + P * A) * C k) := by ring
    have hC : C k = 1 + P * H := ih (by omega)
    have hH : harmonic (p ^ 2) (k + 1 + 1) = H + A := by
      exact sum_Ico_succ_top (by omega : 1 ≤ k + 1) _
    change C (k + 1) = 1 + P * harmonic (p ^ 2) (k + 1 + 1)
    rw [hrec, hC, hH]
    have hPP : P ^ 2 = 0 := square_zero p
    linear_combination (A * H) * hPP

private theorem quotient_cube {p k : ℕ} (hp : p.Prime) (hk : k ∈ Ico 1 p) :
    (quotient p k : ZMod (p ^ 2)) ^ 3 =
      invNatural (p ^ 2) k ^ 3 +
        (3 * (p : ZMod (p ^ 2))) * (invNatural (p ^ 2) k ^ 3 * harmonic (p ^ 2) k) := by
  let R := ZMod (p ^ 2)
  let P : R := p
  let K : R := k
  let A := invNatural (p ^ 2) k
  let H := harmonic (p ^ 2) k
  let Q : R := quotient p k
  obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
  have hKA : K * A = 1 := mul_inv_natural hp hk
  have hmul := (choose_normalization hp hk).2
  rw [show p + k - 1 = p + (k - 1) by omega] at hmul
  have hmul' : K * Q = (((p + (k - 1)).choose (k - 1) : ℕ) : R) := by
    simpa only [K, Q, R, Nat.cast_mul] using
      congrArg (fun t : ℕ => (t : ZMod (p ^ 2))) hmul
  have hQ : Q = A * (1 + P * H) := by
    apply (inv_unit hp hk).mul_left_cancel
    rw [hmul', choose_prefix hp (by omega : k - 1 < p), Nat.sub_add_cancel hk1, ← mul_assoc, hKA, one_mul]
  change Q ^ 3 = A ^ 3 + (3 * P) * (A ^ 3 * H)
  rw [hQ]
  have hPP : P ^ 2 = 0 := square_zero p
  linear_combination (3 * A ^ 3 * H ^ 2 + P * A ^ 3 * H ^ 3) * hPP

private theorem quotient_sum_dvd {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    p ^ 2 ∣ ∑ k ∈ Ico 1 p, quotient p k ^ 3 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sum]
  simp_rw [Nat.cast_pow]
  calc
    _ = ∑ k ∈ Ico 1 p, (invNatural (p ^ 2) k ^ 3 +
            (3 * (p : ZMod (p ^ 2))) * (invNatural (p ^ 2) k ^ 3 * harmonic (p ^ 2) k)) :=
      sum_congr rfl (fun k hk => quotient_cube Fact.out hk)
    _ = 0 := by
      rw [sum_add_distrib, ← mul_sum, inverse_cube_sum hp, zero_add, mul_assoc, mixed_sum_square hp, mul_zero]

end OMA.BinomialSupercongruence

open OMA.BinomialSupercongruence in
theorem OMA.solution : OMA.R_oeis_a375178_R1.H1 := by
  intro p hp h7
  let _ : Fact p.Prime := ⟨hp⟩
  let f (k : ℕ) : ℤ := (((p + k - 1).choose k) ^ 3 : ℕ)
  let S := ∑ k ∈ Ico 1 p, quotient p k ^ 3
  have hS : p ^ 2 ∣ S := quotient_sum_dvd h7
  have hhead : ∑ k ∈ Ico 0 1, f k = 1 := by simp [f]
  have hsplit := sum_Ico_consecutive f (by decide : 0 ≤ 1) (by omega : 1 ≤ p)
  rw [hhead, Nat.Ico_zero_eq_range] at hsplit
  have he : OMA.S_oeis_a375178.a p - 1 = (p : ℤ) ^ 3 * (S : ℤ) := by
    change (∑ k ∈ range p, f k) - 1 = _
    rw [← hsplit, add_sub_cancel_left]
    dsimp [S]
    rw [Nat.cast_sum, mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [f]
    rw [(choose_normalization hp hk).1]
    push_cast
    ring
  obtain ⟨q, hq⟩ := hS
  refine ⟨(q : ℤ), ?_⟩
  rw [he, hq, Nat.cast_mul, Nat.cast_pow]
  ring
