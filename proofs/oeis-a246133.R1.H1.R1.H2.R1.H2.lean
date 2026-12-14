import OMAReductions.R_oeis_a246133_R1_H1_R1_H2_R1

/-!
# Tauraso's mod p^6 supercongruence for central binomial coefficients

Proves `OMA.R_oeis_a246133_R1_H1_R1_H2_R1.H2`: for every prime `p ≥ 7`,
`C(2p, p) ≡ 2 + 4 p H_1 + 4 p^3 3⁻¹ H_3 (mod p^6)`.
-/

namespace OMA.TaurasoModP6

open Finset

lemma isUnit_natCast (n a : ℕ) (hcop : Nat.Coprime a n) :
    IsUnit ((a : ℕ) : ZMod n) :=
  (ZMod.isUnit_iff_coprime a n).2 hcop

lemma mul_inv_of_coprime (n a : ℕ) (hcop : Nat.Coprime a n) :
    (a : ZMod n) * ((a : ZMod n))⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ (isUnit_natCast n a hcop)

/-- Second-order expansion of `2 * ∏ (1 + ε * b j)` when `ε ^ 3 = 0`. -/
lemma prod_two_mul_one_add_of_cube_zero {R ι : Type*} [CommRing R] (ε : R) (h : ε ^ 3 = 0)
    (s : Finset ι) (b : ι → R) :
    2 * ∏ j ∈ s, (1 + ε * b j) =
      2 + 2 * ε * (∑ j ∈ s, b j) + ε ^ 2 * ((∑ j ∈ s, b j) ^ 2 - ∑ j ∈ s, b j ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hmul : 2 * ((1 + ε * b a) * ∏ j ∈ s, (1 + ε * b j)) =
        (1 + ε * b a) * (2 * ∏ j ∈ s, (1 + ε * b j)) := by ring
    rw [hmul, ih]
    linear_combination (b a * ((∑ j ∈ s, b j) ^ 2 - ∑ j ∈ s, b j ^ 2)) * h

lemma prod_Ico_split_mid {M : Type*} [CommMonoid M] (p : ℕ) (hp : 1 ≤ p) (f : ℕ → M) :
    ∏ k ∈ Ico 1 p, f k =
      (∏ k ∈ Ico 1 (p / 2 + 1), f k) * ∏ k ∈ Ico (p / 2 + 1) p, f k := by
  have hle1 : 1 ≤ p / 2 + 1 := by omega
  have hle2 : p / 2 + 1 ≤ p := by omega
  exact (Finset.prod_Ico_consecutive f hle1 hle2).symm

lemma sum_Ico_split_mid {M : Type*} [AddCommMonoid M] (p : ℕ) (hp : 1 ≤ p) (f : ℕ → M) :
    ∑ k ∈ Ico 1 p, f k =
      (∑ k ∈ Ico 1 (p / 2 + 1), f k) + ∑ k ∈ Ico (p / 2 + 1) p, f k := by
  have hle1 : 1 ≤ p / 2 + 1 := by omega
  have hle2 : p / 2 + 1 ≤ p := by omega
  exact (Finset.sum_Ico_consecutive f hle1 hle2).symm

lemma prod_Ico_mid_reflect {M : Type*} [CommMonoid M] (p : ℕ) (hp_odd : p % 2 = 1) (f : ℕ → M) :
    ∏ k ∈ Ico (p / 2 + 1) p, f k = ∏ j ∈ Ico 1 (p / 2 + 1), f (p - j) := by
  refine (Finset.prod_nbij' (fun j => p - j) (fun k => p - k) ?_ ?_ ?_ ?_ ?_).symm
  · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
  · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
  · intro j hj; rw [Finset.mem_Ico] at hj; omega
  · intro k hk; rw [Finset.mem_Ico] at hk; omega
  · intro j _; rfl

lemma sum_Ico_mid_reflect {M : Type*} [AddCommMonoid M] (p : ℕ) (hp_odd : p % 2 = 1) (f : ℕ → M) :
    ∑ k ∈ Ico (p / 2 + 1) p, f k = ∑ j ∈ Ico 1 (p / 2 + 1), f (p - j) := by
  refine (Finset.sum_nbij' (fun j => p - j) (fun k => p - k) ?_ ?_ ?_ ?_ ?_).symm
  · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
  · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
  · intro j hj; rw [Finset.mem_Ico] at hj; omega
  · intro k hk; rw [Finset.mem_Ico] at hk; omega
  · intro j _; rfl

lemma sum_Ico_reflect_all {M : Type*} [AddCommMonoid M] (p : ℕ) (f : ℕ → M) :
    ∑ k ∈ Ico 1 p, f (p - k) = ∑ k ∈ Ico 1 p, f k := by
  refine Finset.sum_nbij' (fun k => p - k) (fun k => p - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
  · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
  · intro k hk; rw [Finset.mem_Ico] at hk; omega
  · intro k hk; rw [Finset.mem_Ico] at hk; omega
  · intro k _; rfl

theorem tauraso_mod_p6 (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    (Nat.centralBinom p : ZMod (p ^ 6)) =
      2 + 4 * (p : ZMod (p ^ 6)) * ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 6)))⁻¹ +
        4 * (p : ZMod (p ^ 6)) ^ 3 * (3 : ZMod (p ^ 6))⁻¹ *
          ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 6)))⁻¹ ^ 3 := by
  have : NeZero (p ^ 6) := ⟨(pow_pos hp.pos 6).ne'⟩
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hp6z : (p : ZMod (p ^ 6)) ^ 6 = 0 := by
    have := ZMod.natCast_self (p ^ 6)
    push_cast at this
    exact this
  have hcop_nat : ∀ k : ℕ, 1 ≤ k → k < p → Nat.Coprime k (p ^ 6) := fun k hk1 hkp =>
    Nat.Coprime.pow_right 6 ((Nat.coprime_of_lt_prime (by omega) hkp hp).symm)
  have hcop2 : Nat.Coprime 2 (p ^ 6) :=
    Nat.Coprime.pow_right 6 ((Nat.coprime_primes Nat.prime_two hp).2 (by omega))
  have hcop3 : Nat.Coprime 3 (p ^ 6) :=
    Nat.Coprime.pow_right 6 ((Nat.coprime_primes Nat.prime_three hp).2 (by omega))
  have hu2 : IsUnit (2 : ZMod (p ^ 6)) := by exact_mod_cast isUnit_natCast (p ^ 6) 2 hcop2
  have h3inv : (3 : ZMod (p ^ 6)) * ((3 : ZMod (p ^ 6)))⁻¹ = 1 :=
    by exact_mod_cast mul_inv_of_coprime (p ^ 6) 3 hcop3
  let w : ℕ → ZMod (p ^ 6) := fun k => (((k * (p - k) : ℕ) : ZMod (p ^ 6)))⁻¹
  have hw_symm : ∀ k ∈ Ico 1 p, w (p - k) = w k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    dsimp only [w]
    rw [Nat.sub_sub_self hk.2.le, mul_comm]
  have hw_mul : ∀ k ∈ Ico 1 p,
      ((k * (p - k) : ℕ) : ZMod (p ^ 6)) * w k = 1 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hcopk := hcop_nat k hk.1 hk.2
    have hcoppk := hcop_nat (p - k) (by omega) (by omega)
    exact mul_inv_of_coprime (p ^ 6) (k * (p - k)) (hcopk.mul_left hcoppk)
  -- Step 1: pair j and p - j in cb_mul_fact
  have hcb_nat : Nat.centralBinom p * (p - 1).factorial = 2 * ∏ k ∈ Ico 1 p, (p + k) := by
    have := OMA.R_oeis_a246133_R1.cb_mul_fact (p - 1)
    rwa [Nat.sub_add_cancel hp.one_le] at this
  have hF_nat : ∏ k ∈ Ico 1 p, k = (p - 1).factorial := by
    have := Finset.prod_Ico_id_eq_factorial (p - 1)
    rwa [Nat.sub_add_cancel hp.one_le] at this
  have hF_split : ((p - 1).factorial : ZMod (p ^ 6)) =
      ∏ j ∈ Ico 1 (p / 2 + 1), ((j * (p - j) : ℕ) : ZMod (p ^ 6)) := by
    rw [← hF_nat, Nat.cast_prod, prod_Ico_split_mid p hp.one_le, prod_Ico_mid_reflect p hp_odd,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    push_cast
    ring
  have hQ_split : ((∏ k ∈ Ico 1 p, (p + k) : ℕ) : ZMod (p ^ 6)) =
      ∏ j ∈ Ico 1 (p / 2 + 1), (((p + j : ℕ) : ZMod (p ^ 6)) * ((p + (p - j) : ℕ) : ZMod (p ^ 6))) := by
    rw [Nat.cast_prod, prod_Ico_split_mid p hp.one_le, prod_Ico_mid_reflect p hp_odd,
      ← Finset.prod_mul_distrib]
  have hQ_factor : ((∏ k ∈ Ico 1 p, (p + k) : ℕ) : ZMod (p ^ 6)) =
      ((p - 1).factorial : ZMod (p ^ 6)) *
        ∏ j ∈ Ico 1 (p / 2 + 1), (1 + 2 * (p : ZMod (p ^ 6)) ^ 2 * w j) := by
    rw [hQ_split, hF_split, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    have hj_mem : j ∈ Ico 1 p := Finset.mem_Ico.2 ⟨hj.1, by omega⟩
    have hmul := hw_mul j hj_mem
    have hid_z : ((p + j : ℕ) : ZMod (p ^ 6)) * ((p + (p - j) : ℕ) : ZMod (p ^ 6)) =
        ((j * (p - j) : ℕ) : ZMod (p ^ 6)) + 2 * (p : ZMod (p ^ 6)) ^ 2 := by
      rw [Nat.cast_mul]
      push_cast [Nat.cast_sub (show j ≤ p by omega)]
      ring
    rw [hid_z]
    linear_combination 2 * (p : ZMod (p ^ 6)) ^ 2 * hmul.symm
  have hF_unit : IsUnit (((p - 1).factorial : ℕ) : ZMod (p ^ 6)) := by
    refine isUnit_natCast (p ^ 6) (p - 1).factorial ?_
    refine Nat.Coprime.pow_right 6 ?_
    exact ((Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega)).symm
  have hstep1 : (Nat.centralBinom p : ZMod (p ^ 6)) =
      2 * ∏ j ∈ Ico 1 (p / 2 + 1), (1 + 2 * (p : ZMod (p ^ 6)) ^ 2 * w j) := by
    have hcb_z := congrArg (Nat.cast : ℕ → ZMod (p ^ 6)) hcb_nat
    rw [Nat.cast_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod (p ^ 6)) = 2 by norm_num, hQ_factor] at hcb_z
    exact hF_unit.mul_right_cancel (by linear_combination hcb_z)
  -- Step 2: second-order expansion and symmetry
  let S : ZMod (p ^ 6) := ∑ j ∈ Ico 1 (p / 2 + 1), w j
  let Q : ZMod (p ^ 6) := ∑ j ∈ Ico 1 (p / 2 + 1), w j ^ 2
  let W1 : ZMod (p ^ 6) := ∑ k ∈ Ico 1 p, w k
  let W2 : ZMod (p ^ 6) := ∑ k ∈ Ico 1 p, w k ^ 2
  have hW1 : W1 = 2 * S := by
    dsimp only [W1, S]
    rw [sum_Ico_split_mid p hp.one_le, sum_Ico_mid_reflect p hp_odd]
    have href : ∑ j ∈ Ico 1 (p / 2 + 1), w (p - j) = ∑ j ∈ Ico 1 (p / 2 + 1), w j := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' := Finset.mem_Ico.1 hj
      exact hw_symm j (Finset.mem_Ico.2 ⟨hj'.1, by omega⟩)
    rw [href, ← two_mul]
  have hW2 : W2 = 2 * Q := by
    dsimp only [W2, Q]
    rw [sum_Ico_split_mid p hp.one_le, sum_Ico_mid_reflect p hp_odd]
    have href : ∑ j ∈ Ico 1 (p / 2 + 1), w (p - j) ^ 2 = ∑ j ∈ Ico 1 (p / 2 + 1), w j ^ 2 := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' := Finset.mem_Ico.1 hj
      rw [hw_symm j (Finset.mem_Ico.2 ⟨hj'.1, by omega⟩)]
    rw [href, ← two_mul]
  have hstep2 : (Nat.centralBinom p : ZMod (p ^ 6)) =
      2 + 2 * (p : ZMod (p ^ 6)) ^ 2 * W1 + (p : ZMod (p ^ 6)) ^ 4 * W1 ^ 2 -
        2 * (p : ZMod (p ^ 6)) ^ 4 * W2 := by
    have heps3 : (2 * (p : ZMod (p ^ 6)) ^ 2) ^ 3 = 0 := by
      linear_combination 8 * hp6z
    have hexp := prod_two_mul_one_add_of_cube_zero (2 * (p : ZMod (p ^ 6)) ^ 2) heps3
      (Ico 1 (p / 2 + 1)) w
    rw [hstep1, hexp]
    change 2 + 2 * (2 * (p : ZMod (p ^ 6)) ^ 2) * S + (2 * (p : ZMod (p ^ 6)) ^ 2) ^ 2 * (S ^ 2 - Q) =
      2 + 2 * (p : ZMod (p ^ 6)) ^ 2 * W1 + (p : ZMod (p ^ 6)) ^ 4 * W1 ^ 2 -
        2 * (p : ZMod (p ^ 6)) ^ 4 * W2
    rw [hW1, hW2]
    ring
  -- Step 3: partial fractions p * W1 = 2 * H1
  let H1 : ZMod (p ^ 6) := ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 6)))⁻¹
  have hpW1 : (p : ZMod (p ^ 6)) * W1 = 2 * H1 := by
    dsimp only [W1, H1]
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ Ico 1 p,
        (p : ZMod (p ^ 6)) * w k =
          ((k : ZMod (p ^ 6)))⁻¹ + (((p - k : ℕ) : ZMod (p ^ 6)))⁻¹ := by
      intro k hk
      have hk' := Finset.mem_Ico.1 hk
      have hcopk := hcop_nat k hk'.1 hk'.2
      have hcoppk := hcop_nat (p - k) (by omega) (by omega)
      have huk : IsUnit (k : ZMod (p ^ 6)) := isUnit_natCast (p ^ 6) k hcopk
      have hupk : IsUnit ((p - k : ℕ) : ZMod (p ^ 6)) := isUnit_natCast (p ^ 6) (p - k) hcoppk
      have hinvk : (k : ZMod (p ^ 6)) * ((k : ZMod (p ^ 6)))⁻¹ = 1 :=
        mul_inv_of_coprime (p ^ 6) k hcopk
      have hinvpk : ((p - k : ℕ) : ZMod (p ^ 6)) * (((p - k : ℕ) : ZMod (p ^ 6)))⁻¹ = 1 :=
        mul_inv_of_coprime (p ^ 6) (p - k) hcoppk
      have hmul := hw_mul k hk
      have hp_add : (k : ZMod (p ^ 6)) + ((p - k : ℕ) : ZMod (p ^ 6)) = (p : ZMod (p ^ 6)) := by
        rw [Nat.cast_sub hk'.2.le]
        ring
      have hmul' : (k : ZMod (p ^ 6)) * ((p - k : ℕ) : ZMod (p ^ 6)) * w k = 1 := by
        simpa [Nat.cast_mul] using hmul
      refine (huk.mul hupk).mul_left_cancel ?_
      linear_combination (p : ZMod (p ^ 6)) * hmul' - (k : ZMod (p ^ 6)) * hinvpk -
        ((p - k : ℕ) : ZMod (p ^ 6)) * hinvk + hp_add.symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      sum_Ico_reflect_all p (fun k => ((k : ZMod (p ^ 6)))⁻¹), ← two_mul]
  have hstep3 : 2 * (p : ZMod (p ^ 6)) ^ 2 * W1 = 4 * (p : ZMod (p ^ 6)) * H1 := by
    linear_combination 2 * (p : ZMod (p ^ 6)) * hpW1
  -- Step 4: Wolstenholme forces p^4 * W1^2 = 0
  have hstep4 : (p : ZMod (p ^ 6)) ^ 4 * W1 ^ 2 = 0 := by
    have hwol := OMA.R_oeis_a246133_R1.wolstenholme p hp (by omega)
    obtain ⟨q, hq⟩ := hwol
    have h2le : 2 ≤ Nat.centralBinom p := Nat.two_le_centralBinom p hp.pos
    have hcb_q : (Nat.centralBinom p : ZMod (p ^ 6)) - 2 =
        (p : ZMod (p ^ 6)) ^ 3 * (q : ZMod (p ^ 6)) := by
      have hnat : Nat.centralBinom p = 2 + p ^ 3 * q := by omega
      have := congrArg (Nat.cast : ℕ → ZMod (p ^ 6)) hnat
      push_cast at this
      linear_combination this
    have hp3_cb : (p : ZMod (p ^ 6)) ^ 3 * ((Nat.centralBinom p : ZMod (p ^ 6)) - 2) = 0 := by
      rw [hcb_q]
      linear_combination (q : ZMod (p ^ 6)) * hp6z
    have hp5W1 : 2 * (p : ZMod (p ^ 6)) ^ 5 * W1 = 0 := by
      linear_combination hp3_cb - (p : ZMod (p ^ 6)) ^ 3 * hstep2 -
        (p : ZMod (p ^ 6)) * W1 ^ 2 * hp6z + 2 * (p : ZMod (p ^ 6)) * W2 * hp6z
    have hp5W1' : (p : ZMod (p ^ 6)) ^ 5 * W1 = 0 :=
      hu2.mul_left_cancel (by linear_combination hp5W1)
    have hval0 : ((p ^ 5 * W1.val : ℕ) : ZMod (p ^ 6)) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hp5W1'
    have hdvd6 : p ^ 6 ∣ p ^ 5 * W1.val := (ZMod.natCast_eq_zero_iff _ _).1 hval0
    have hdvd1 : p ∣ W1.val := by
      have hmul_dvd : p ^ 5 * p ∣ p ^ 5 * W1.val :=
        (dvd_of_eq (show p ^ 5 * p = p ^ 6 by ring)).trans hdvd6
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 5)).1 hmul_dvd
    obtain ⟨r, hr⟩ := hdvd1
    have hW1_mul : W1 = (p : ZMod (p ^ 6)) * (r : ZMod (p ^ 6)) := by
      rw [← ZMod.natCast_zmod_val W1, hr]
      push_cast
      ring
    rw [hW1_mul]
    linear_combination (r : ZMod (p ^ 6)) ^ 2 * hp6z
  -- Step 5: p^5 * H5 = 0 and p^4 * W2 = p^4 * H4
  let H3 : ZMod (p ^ 6) := ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 6)))⁻¹ ^ 3
  let H4 : ZMod (p ^ 6) := ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 6)))⁻¹ ^ 4
  let H5 : ZMod (p ^ 6) := ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 6)))⁻¹ ^ 5
  have hp5H5 : (p : ZMod (p ^ 6)) ^ 5 * H5 = 0 := by
    have hp5_term : ∀ k ∈ Ico 1 p,
        (p : ZMod (p ^ 6)) ^ 5 * ((k : ZMod (p ^ 6)))⁻¹ ^ 5 =
          (p : ZMod (p ^ 6)) ^ 5 * (k : ZMod (p ^ 6)) ^ (p - 6) := by
      intro k hk
      have hk' := Finset.mem_Ico.1 hk
      have hcopk1 : Nat.Coprime k p := (Nat.coprime_of_lt_prime (by omega) hk'.2 hp).symm
      have hfermat : k ^ (p - 1) ≡ 1 [MOD p] := by
        have := Nat.ModEq.pow_totient hcopk1
        rwa [Nat.totient_prime hp] at this
      have h1le : 1 ≤ k ^ (p - 1) := Nat.one_le_pow _ _ hk'.1
      obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' h1le).1 hfermat.symm
      have hk_p1 : (k : ZMod (p ^ 6)) ^ (p - 1) = 1 + (p : ZMod (p ^ 6)) * (t : ZMod (p ^ 6)) := by
        have hnat : k ^ (p - 1) = 1 + p * t := by omega
        have := congrArg (Nat.cast : ℕ → ZMod (p ^ 6)) hnat
        push_cast at this
        exact this
      have huk5 : IsUnit ((k : ZMod (p ^ 6)) ^ 5) :=
        (isUnit_natCast (p ^ 6) k (hcop_nat k hk'.1 hk'.2)).pow 5
      have hinvk := mul_inv_of_coprime (p ^ 6) k (hcop_nat k hk'.1 hk'.2)
      have hinv5 : (k : ZMod (p ^ 6)) ^ 5 * ((k : ZMod (p ^ 6)))⁻¹ ^ 5 = 1 := by
        rw [← mul_pow, hinvk, one_pow]
      have hpow_split : (k : ZMod (p ^ 6)) ^ 5 * (k : ZMod (p ^ 6)) ^ (p - 6) =
          (k : ZMod (p ^ 6)) ^ (p - 1) := by
        rw [← pow_add, show 5 + (p - 6) = p - 1 by omega]
      refine huk5.mul_left_cancel ?_
      calc (k : ZMod (p ^ 6)) ^ 5 * ((p : ZMod (p ^ 6)) ^ 5 * ((k : ZMod (p ^ 6)))⁻¹ ^ 5)
          = (p : ZMod (p ^ 6)) ^ 5 * ((k : ZMod (p ^ 6)) ^ 5 * ((k : ZMod (p ^ 6)))⁻¹ ^ 5) := by ring
        _ = (p : ZMod (p ^ 6)) ^ 5 := by rw [hinv5, mul_one]
        _ = (p : ZMod (p ^ 6)) ^ 5 * (1 + (p : ZMod (p ^ 6)) * (t : ZMod (p ^ 6))) := by
            linear_combination -(t : ZMod (p ^ 6)) * hp6z
        _ = (p : ZMod (p ^ 6)) ^ 5 * ((k : ZMod (p ^ 6)) ^ 5 * (k : ZMod (p ^ 6)) ^ (p - 6)) := by
            rw [← hk_p1, hpow_split]
        _ = (k : ZMod (p ^ 6)) ^ 5 * ((p : ZMod (p ^ 6)) ^ 5 * (k : ZMod (p ^ 6)) ^ (p - 6)) := by ring
    dsimp only [H5]
    rw [Finset.mul_sum, Finset.sum_congr rfl hp5_term, ← Finset.mul_sum]
    obtain ⟨u, hu⟩ := OMA.R_oeis_a246133_R1.dvd_sum_pow p hp (p - 6) (by omega) (by omega)
    have hsum_z : (∑ k ∈ Ico 1 p, (k : ZMod (p ^ 6)) ^ (p - 6)) =
        (p : ZMod (p ^ 6)) * (u : ZMod (p ^ 6)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (p ^ 6)) hu
      push_cast at this
      exact this
    rw [hsum_z]
    linear_combination (u : ZMod (p ^ 6)) * hp6z
  have hp4W2 : (p : ZMod (p ^ 6)) ^ 4 * W2 = (p : ZMod (p ^ 6)) ^ 4 * H4 := by
    have hterm : ∀ k ∈ Ico 1 p,
        (p : ZMod (p ^ 6)) ^ 4 * w k ^ 2 =
          (p : ZMod (p ^ 6)) ^ 4 * ((k : ZMod (p ^ 6)))⁻¹ ^ 4 +
            2 * (p : ZMod (p ^ 6)) ^ 5 * ((k : ZMod (p ^ 6)))⁻¹ ^ 5 := by
      intro k hk
      have hk' := Finset.mem_Ico.1 hk
      have hcopk := hcop_nat k hk'.1 hk'.2
      have hcoppk := hcop_nat (p - k) (by omega) (by omega)
      have huk : IsUnit (k : ZMod (p ^ 6)) := isUnit_natCast (p ^ 6) k hcopk
      have hupk : IsUnit ((p - k : ℕ) : ZMod (p ^ 6)) := isUnit_natCast (p ^ 6) (p - k) hcoppk
      have hinvk : (k : ZMod (p ^ 6)) * ((k : ZMod (p ^ 6)))⁻¹ = 1 :=
        mul_inv_of_coprime (p ^ 6) k hcopk
      have ha2 : (k : ZMod (p ^ 6)) ^ 2 * ((k : ZMod (p ^ 6)))⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, hinvk, one_pow]
      have hmul := hw_mul k hk
      have hpk_sub : ((p - k : ℕ) : ZMod (p ^ 6)) = (p : ZMod (p ^ 6)) - (k : ZMod (p ^ 6)) := by
        rw [Nat.cast_sub hk'.2.le]
      have hub2 : IsUnit ((k : ZMod (p ^ 6)) ^ 2 * ((p - k : ℕ) : ZMod (p ^ 6)) ^ 2) :=
        (huk.pow 2).mul (hupk.pow 2)
      refine hub2.mul_left_cancel ?_
      have hmul2 : ((k : ZMod (p ^ 6)) ^ 2 * ((p - k : ℕ) : ZMod (p ^ 6)) ^ 2) * w k ^ 2 = 1 := by
        have h1 : (k : ZMod (p ^ 6)) * ((p - k : ℕ) : ZMod (p ^ 6)) * w k = 1 := by
          simpa [Nat.cast_mul] using hmul
        calc ((k : ZMod (p ^ 6)) ^ 2 * ((p - k : ℕ) : ZMod (p ^ 6)) ^ 2) * w k ^ 2
            = ((k : ZMod (p ^ 6)) * ((p - k : ℕ) : ZMod (p ^ 6)) * w k) ^ 2 := by ring
          _ = 1 ^ 2 := by rw [h1]
          _ = 1 := one_pow 2
      have hLHS : ((k : ZMod (p ^ 6)) ^ 2 * ((p - k : ℕ) : ZMod (p ^ 6)) ^ 2) *
          ((p : ZMod (p ^ 6)) ^ 4 * w k ^ 2) = (p : ZMod (p ^ 6)) ^ 4 := by
        calc ((k : ZMod (p ^ 6)) ^ 2 * ((p - k : ℕ) : ZMod (p ^ 6)) ^ 2) *
              ((p : ZMod (p ^ 6)) ^ 4 * w k ^ 2)
            = (p : ZMod (p ^ 6)) ^ 4 *
                (((k : ZMod (p ^ 6)) ^ 2 * ((p - k : ℕ) : ZMod (p ^ 6)) ^ 2) * w k ^ 2) := by ring
          _ = (p : ZMod (p ^ 6)) ^ 4 := by rw [hmul2, mul_one]
      have hRHS : ((k : ZMod (p ^ 6)) ^ 2 * ((p - k : ℕ) : ZMod (p ^ 6)) ^ 2) *
          ((p : ZMod (p ^ 6)) ^ 4 * ((k : ZMod (p ^ 6)))⁻¹ ^ 4 +
            2 * (p : ZMod (p ^ 6)) ^ 5 * ((k : ZMod (p ^ 6)))⁻¹ ^ 5) =
          (p : ZMod (p ^ 6)) ^ 4 := by
        calc ((k : ZMod (p ^ 6)) ^ 2 * ((p - k : ℕ) : ZMod (p ^ 6)) ^ 2) *
              ((p : ZMod (p ^ 6)) ^ 4 * ((k : ZMod (p ^ 6)))⁻¹ ^ 4 +
                2 * (p : ZMod (p ^ 6)) ^ 5 * ((k : ZMod (p ^ 6)))⁻¹ ^ 5)
            = ((p : ZMod (p ^ 6)) - (k : ZMod (p ^ 6))) ^ 2 *
                ((p : ZMod (p ^ 6)) ^ 4 * ((k : ZMod (p ^ 6)) ^ 2 * ((k : ZMod (p ^ 6)))⁻¹ ^ 2) *
                    ((k : ZMod (p ^ 6)))⁻¹ ^ 2 +
                  2 * (p : ZMod (p ^ 6)) ^ 5 * ((k : ZMod (p ^ 6)) ^ 2 * ((k : ZMod (p ^ 6)))⁻¹ ^ 2) *
                    ((k : ZMod (p ^ 6)))⁻¹ ^ 3) := by
                rw [hpk_sub]; ring
          _ = ((p : ZMod (p ^ 6)) - (k : ZMod (p ^ 6))) ^ 2 *
                ((p : ZMod (p ^ 6)) ^ 4 * ((k : ZMod (p ^ 6)))⁻¹ ^ 2 +
                  2 * (p : ZMod (p ^ 6)) ^ 5 * ((k : ZMod (p ^ 6)))⁻¹ ^ 3) := by
                rw [ha2, mul_one, mul_one]
          _ = (p : ZMod (p ^ 6)) ^ 4 * ((k : ZMod (p ^ 6)) ^ 2 * ((k : ZMod (p ^ 6)))⁻¹ ^ 2) +
                2 * (p : ZMod (p ^ 6)) ^ 5 *
                  ((k : ZMod (p ^ 6)) ^ 2 * ((k : ZMod (p ^ 6)))⁻¹ ^ 2 -
                    (k : ZMod (p ^ 6)) * ((k : ZMod (p ^ 6)))⁻¹) * ((k : ZMod (p ^ 6)))⁻¹ +
                (p : ZMod (p ^ 6)) ^ 6 *
                  (((k : ZMod (p ^ 6)))⁻¹ ^ 2 + 2 * (p : ZMod (p ^ 6)) * ((k : ZMod (p ^ 6)))⁻¹ ^ 3 -
                    4 * (k : ZMod (p ^ 6)) * ((k : ZMod (p ^ 6)))⁻¹ ^ 3) := by
                ring
          _ = (p : ZMod (p ^ 6)) ^ 4 := by
                rw [ha2, hinvk, hp6z]; ring
      exact hLHS.trans hRHS.symm
    dsimp only [W2, H4]
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, mul_assoc (2 : ZMod (p ^ 6))]
    change (p : ZMod (p ^ 6)) ^ 4 * H4 + 2 * ((p : ZMod (p ^ 6)) ^ 5 * H5) =
      (p : ZMod (p ^ 6)) ^ 4 * H4
    rw [hp5H5, mul_zero, add_zero]
  -- Step 6: reflection on H3 gives 2 * p^3 * H3 = -3 * p^4 * H4
  have hp3H3 : 2 * (p : ZMod (p ^ 6)) ^ 3 * H3 = -3 * (p : ZMod (p ^ 6)) ^ 4 * H4 := by
    have hterm : ∀ k ∈ Ico 1 p,
        (p : ZMod (p ^ 6)) ^ 3 * (((p - k : ℕ) : ZMod (p ^ 6)))⁻¹ ^ 3 =
          -(p : ZMod (p ^ 6)) ^ 3 * ((k : ZMod (p ^ 6)))⁻¹ ^ 3 -
            3 * (p : ZMod (p ^ 6)) ^ 4 * ((k : ZMod (p ^ 6)))⁻¹ ^ 4 -
            6 * (p : ZMod (p ^ 6)) ^ 5 * ((k : ZMod (p ^ 6)))⁻¹ ^ 5 := by
      intro k hk
      have hk' := Finset.mem_Ico.1 hk
      have hcopk := hcop_nat k hk'.1 hk'.2
      have hcoppk := hcop_nat (p - k) (by omega) (by omega)
      have hupk3 : IsUnit (((p - k : ℕ) : ZMod (p ^ 6)) ^ 3) :=
        (isUnit_natCast (p ^ 6) (p - k) hcoppk).pow 3
      have hinvk := mul_inv_of_coprime (p ^ 6) k hcopk
      have hinvpk := mul_inv_of_coprime (p ^ 6) (p - k) hcoppk
      have hinvk2 : (k : ZMod (p ^ 6)) ^ 2 * ((k : ZMod (p ^ 6)))⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, hinvk, one_pow]
      have hinvk3 : (k : ZMod (p ^ 6)) ^ 3 * ((k : ZMod (p ^ 6)))⁻¹ ^ 3 = 1 := by
        rw [← mul_pow, hinvk, one_pow]
      have hinvpk3 : ((p - k : ℕ) : ZMod (p ^ 6)) ^ 3 * (((p - k : ℕ) : ZMod (p ^ 6)))⁻¹ ^ 3 = 1 := by
        rw [← mul_pow, hinvpk, one_pow]
      have hpk_sub : ((p - k : ℕ) : ZMod (p ^ 6)) = (p : ZMod (p ^ 6)) - (k : ZMod (p ^ 6)) := by
        rw [Nat.cast_sub hk'.2.le]
      refine hupk3.mul_left_cancel ?_
      have hLHS : ((p - k : ℕ) : ZMod (p ^ 6)) ^ 3 *
          ((p : ZMod (p ^ 6)) ^ 3 * (((p - k : ℕ) : ZMod (p ^ 6)))⁻¹ ^ 3) =
          (p : ZMod (p ^ 6)) ^ 3 := by
        calc ((p - k : ℕ) : ZMod (p ^ 6)) ^ 3 *
              ((p : ZMod (p ^ 6)) ^ 3 * (((p - k : ℕ) : ZMod (p ^ 6)))⁻¹ ^ 3)
            = (p : ZMod (p ^ 6)) ^ 3 *
                (((p - k : ℕ) : ZMod (p ^ 6)) ^ 3 * (((p - k : ℕ) : ZMod (p ^ 6)))⁻¹ ^ 3) := by ring
          _ = (p : ZMod (p ^ 6)) ^ 3 := by rw [hinvpk3, mul_one]
      have hRHS : ((p - k : ℕ) : ZMod (p ^ 6)) ^ 3 *
          (-(p : ZMod (p ^ 6)) ^ 3 * ((k : ZMod (p ^ 6)))⁻¹ ^ 3 -
            3 * (p : ZMod (p ^ 6)) ^ 4 * ((k : ZMod (p ^ 6)))⁻¹ ^ 4 -
            6 * (p : ZMod (p ^ 6)) ^ 5 * ((k : ZMod (p ^ 6)))⁻¹ ^ 5) =
          (p : ZMod (p ^ 6)) ^ 3 := by
        calc ((p - k : ℕ) : ZMod (p ^ 6)) ^ 3 *
              (-(p : ZMod (p ^ 6)) ^ 3 * ((k : ZMod (p ^ 6)))⁻¹ ^ 3 -
                3 * (p : ZMod (p ^ 6)) ^ 4 * ((k : ZMod (p ^ 6)))⁻¹ ^ 4 -
                6 * (p : ZMod (p ^ 6)) ^ 5 * ((k : ZMod (p ^ 6)))⁻¹ ^ 5)
            = (p : ZMod (p ^ 6)) ^ 3 * ((k : ZMod (p ^ 6)) ^ 3 * ((k : ZMod (p ^ 6)))⁻¹ ^ 3)
              + 3 * (p : ZMod (p ^ 6)) ^ 4 *
                  ((k : ZMod (p ^ 6)) ^ 3 * ((k : ZMod (p ^ 6)))⁻¹ ^ 3 -
                    (k : ZMod (p ^ 6)) ^ 2 * ((k : ZMod (p ^ 6)))⁻¹ ^ 2) * ((k : ZMod (p ^ 6)))⁻¹
              + 3 * (p : ZMod (p ^ 6)) ^ 5 *
                  (2 * ((k : ZMod (p ^ 6)) ^ 3 * ((k : ZMod (p ^ 6)))⁻¹ ^ 3) -
                    3 * ((k : ZMod (p ^ 6)) ^ 2 * ((k : ZMod (p ^ 6)))⁻¹ ^ 2) +
                    (k : ZMod (p ^ 6)) * ((k : ZMod (p ^ 6)))⁻¹) * ((k : ZMod (p ^ 6)))⁻¹ ^ 2
              + (p : ZMod (p ^ 6)) ^ 6 *
                  (-((k : ZMod (p ^ 6)))⁻¹ ^ 3 - 3 * (p : ZMod (p ^ 6)) * ((k : ZMod (p ^ 6)))⁻¹ ^ 4 -
                    6 * (p : ZMod (p ^ 6)) ^ 2 * ((k : ZMod (p ^ 6)))⁻¹ ^ 5 +
                    9 * (k : ZMod (p ^ 6)) * ((k : ZMod (p ^ 6)))⁻¹ ^ 4 +
                    18 * (p : ZMod (p ^ 6)) * (k : ZMod (p ^ 6)) * ((k : ZMod (p ^ 6)))⁻¹ ^ 5 -
                    18 * (k : ZMod (p ^ 6)) ^ 2 * ((k : ZMod (p ^ 6)))⁻¹ ^ 5) := by
                rw [hpk_sub]; ring
          _ = (p : ZMod (p ^ 6)) ^ 3 := by rw [hinvk, hinvk2, hinvk3, hp6z]; ring
      exact hLHS.trans hRHS.symm
    have hsum_ref : (p : ZMod (p ^ 6)) ^ 3 * H3 =
        ∑ k ∈ Ico 1 p, (p : ZMod (p ^ 6)) ^ 3 * (((p - k : ℕ) : ZMod (p ^ 6)))⁻¹ ^ 3 := by
      dsimp only [H3]
      rw [Finset.mul_sum, ← sum_Ico_reflect_all p (fun k => (p : ZMod (p ^ 6)) ^ 3 * ((k : ZMod (p ^ 6)))⁻¹ ^ 3)]
    rw [Finset.sum_congr rfl hterm] at hsum_ref
    have hsum_rhs : ∑ k ∈ Ico 1 p,
        (-(p : ZMod (p ^ 6)) ^ 3 * ((k : ZMod (p ^ 6)))⁻¹ ^ 3 -
          3 * (p : ZMod (p ^ 6)) ^ 4 * ((k : ZMod (p ^ 6)))⁻¹ ^ 4 -
          6 * (p : ZMod (p ^ 6)) ^ 5 * ((k : ZMod (p ^ 6)))⁻¹ ^ 5) =
        -(p : ZMod (p ^ 6)) ^ 3 * H3 - 3 * (p : ZMod (p ^ 6)) ^ 4 * H4 - 6 * ((p : ZMod (p ^ 6)) ^ 5 * H5) := by
      dsimp only [H3, H4, H5]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hsum_rhs, hp5H5, mul_zero, sub_zero] at hsum_ref
    linear_combination hsum_ref
  have hstep56 : -2 * (p : ZMod (p ^ 6)) ^ 4 * W2 =
      4 * (p : ZMod (p ^ 6)) ^ 3 * (3 : ZMod (p ^ 6))⁻¹ * H3 := by
    have h3 : (3 : ZMod (p ^ 6)) * ((3 : ZMod (p ^ 6)))⁻¹ = 1 := h3inv
    calc -2 * (p : ZMod (p ^ 6)) ^ 4 * W2
        = -2 * ((p : ZMod (p ^ 6)) ^ 4 * W2) := by ring
      _ = -2 * ((p : ZMod (p ^ 6)) ^ 4 * H4) := by rw [hp4W2]
      _ = (2 * ((3 : ZMod (p ^ 6)))⁻¹) * (-3 * (p : ZMod (p ^ 6)) ^ 4 * H4) +
            2 * (p : ZMod (p ^ 6)) ^ 4 * H4 * ((3 : ZMod (p ^ 6)) * ((3 : ZMod (p ^ 6)))⁻¹ - 1) := by
            ring
      _ = (2 * ((3 : ZMod (p ^ 6)))⁻¹) * (2 * (p : ZMod (p ^ 6)) ^ 3 * H3) +
            2 * (p : ZMod (p ^ 6)) ^ 4 * H4 * (1 - 1) := by
            rw [hp3H3, h3]
      _ = 4 * (p : ZMod (p ^ 6)) ^ 3 * (3 : ZMod (p ^ 6))⁻¹ * H3 := by ring
  calc (Nat.centralBinom p : ZMod (p ^ 6))
      = 2 + 2 * (p : ZMod (p ^ 6)) ^ 2 * W1 + (p : ZMod (p ^ 6)) ^ 4 * W1 ^ 2 -
          2 * (p : ZMod (p ^ 6)) ^ 4 * W2 := hstep2
    _ = 2 + 4 * (p : ZMod (p ^ 6)) * H1 + 0 + (-2 * (p : ZMod (p ^ 6)) ^ 4 * W2) := by
          rw [hstep3, hstep4]; ring
    _ = 2 + 4 * (p : ZMod (p ^ 6)) * H1 + 4 * (p : ZMod (p ^ 6)) ^ 3 * (3 : ZMod (p ^ 6))⁻¹ * H3 := by
          rw [hstep56, add_zero]

end OMA.TaurasoModP6

theorem OMA.solution : OMA.R_oeis_a246133_R1_H1_R1_H2_R1.H2 := by
  exact OMA.TaurasoModP6.tauraso_mod_p6
