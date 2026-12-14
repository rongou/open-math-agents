import OMAReductions.R_oeis_a246133_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.Bernoulli

/-!
# Glaisher's congruence modulo p^4 and Bernoulli numbers

Step oeis-a246133.R1.H1.R1.H2.R1.H1.

For every prime `p >= 5`, `p ^ 4 ∣ Nat.centralBinom p - 2` if and only if
`(p : ℤ) ∣ (bernoulli (p - 3)).num`.

Proof outline:
1. For `p = 5`, `bernoulli 2 = 1 / 6` has numerator `1` not divisible by `5`, and
   `5 ^ 4 = 625` does not divide `Nat.centralBinom 5 - 2 = 250`.
2. For `7 <= p`:
   - By von Staudt-Clausen (`Bernoulli.vonStaudt_clausen`), for `i < p - 1`, `p` does not divide
     `(bernoulli i).den`.
   - Applying Faulhaber's formula (`sum_range_pow`) at `n = p`, `k = p - 3` and reducing modulo
     `p ^ 2` gives `B.den * sum_{k=1}^{p-1} k^(p-3) = p * B.num` in `ZMod (p ^ 2)` where
     `B = bernoulli (p - 3)`.
   - Working with `T(X) = prod_{j=1}^{h} (X + j(p-j))` (`h = p / 2`) in `(ZMod (p ^ 2))[X]`,
     which reduces to `X^h - 1` modulo `p`, evaluating `sum_{k=1}^{p-1} u_k⁻¹ * T(u_k) = 0` at
     `u_k = -k(p-k)` yields `(h - 1) * W = sum_{k=1}^{p-1} k^(p-3)` in `ZMod (p ^ 2)` where
     `W = sum_{k=1}^{p-1} (k(p-k))⁻¹`.
   - Expanding `C(2p, p) * (p-1)! = 2 * prod_{k=1}^{p-1} (p + k)` in `ZMod (p ^ 4)` gives
     `(C(2p, p) + 2) * (C(2p, p) - 2) = 8 * p ^ 2 * S_4`, linking `p ^ 4 ∣ C(2p, p) - 2` to
     `W = 0` in `ZMod (p ^ 2)` and thus to `(p : ℤ) ∣ B.num`.
-/

namespace OMA.GlaisherBernoulli

open Finset

theorem not_dvd_bernoulli_den (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (i : ℕ) (hi : i < p - 1) :
    Nat.Coprime (bernoulli i).den p := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [bernoulli_zero]
  rcases eq_or_ne i 1 with rfl | hi1
  · rw [bernoulli_one]
    have hden : ((-1 : ℚ) / 2).den = 2 := by norm_num
    rw [hden]
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_)
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  rcases Nat.even_or_odd i with ⟨m, hm⟩ | hodd
  · have hm2 : i = 2 * m := by omega
    subst hm2
    have hm1 : 1 ≤ m := by omega
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
    set s := (range (2 * m + 2)).filter fun q => q.Prime ∧ (q - 1) ∣ 2 * m
    have hb : bernoulli (2 * m) = (z : ℚ) - ∑ q ∈ s, (1 : ℚ) / q := eq_sub_of_add_eq hz.symm
    have hdvd1 : (bernoulli (2 * m)).den ∣ (∑ q ∈ s, (1 : ℚ) / q).den := by
      rw [hb]
      have h := Rat.sub_den_dvd (z : ℚ) (∑ q ∈ s, (1 : ℚ) / q)
      have hzden : ((z : ℚ)).den = 1 := by simp
      rwa [hzden, one_mul] at h
    have hdvd2 : (∑ q ∈ s, (1 : ℚ) / q).den ∣ ∏ q ∈ s, ((1 : ℚ) / q).den :=
      Rat.den_sum_dvd_prod_den s (fun q => (1 : ℚ) / q)
    have hcop_prod : (∏ q ∈ s, ((1 : ℚ) / q).den).Coprime p := by
      refine Nat.Coprime.prod_left fun q hq => ?_
      simp only [s, mem_filter, mem_range] at hq
      obtain ⟨_, hqp, hqdvd⟩ := hq
      have hden : ((1 : ℚ) / q).den = q := by
        rw [one_div]
        simp [hqp.ne_zero]
      rw [hden]
      have hq_le : q - 1 ≤ 2 * m := Nat.le_of_dvd (by omega) hqdvd
      have hqp_lt : q < p := by omega
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
        (Nat.not_dvd_of_pos_of_lt hqp.pos hqp_lt))
    exact hcop_prod.coprime_dvd_left (hdvd1.trans hdvd2)
  · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
    simp

theorem dvd_sum_pow (p : ℕ) (hp : p.Prime) (i : ℕ) (hi0 : 0 < i) (hi : i < p - 1) :
    p ∣ ∑ k ∈ Ico 1 p, k ^ i := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have h := FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) i (by rwa [ZMod.card])
  have h2 : ∑ k ∈ range p, ((k : ℕ) : ZMod p) ^ i = ∑ x : ZMod p, x ^ i := by
    refine Finset.sum_nbij' (fun k => (k : ZMod p)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
    · intro k hk; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro k _; rfl
  rw [h, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos] at h2
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  simpa [hi0.ne'] using h2

theorem faulhaber_mod_sq (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    ((bernoulli (p - 3)).den : ZMod (p ^ 2)) *
        ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 3) =
      (p : ZMod (p ^ 2)) * ((bernoulli (p - 3)).num : ZMod (p ^ 2)) := by
  set d := p - 3 with hd_def
  have hd4 : 4 ≤ d := by omega
  set B := (bernoulli d).den with hB_def
  set D := (d + 1) * ∏ j ∈ range d, (bernoulli j).den with hD_def
  let M : ℕ → ℕ := fun i => ∏ j ∈ (range d).erase i, (bernoulli j).den
  have hD_cop : Nat.Coprime D p := by
    refine Nat.Coprime.mul_left ?_ ?_
    · exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
    · refine Nat.Coprime.prod_left fun j hj => ?_
      rw [mem_range] at hj
      exact not_dvd_bernoulli_den p hp (by omega) j (by omega)
  have hf := sum_range_pow p d
  have hsum_ico : (∑ k ∈ range p, (k : ℚ) ^ d) = ∑ k ∈ Ico 1 p, (k : ℚ) ^ d := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp [show d ≠ 0 by omega]
  rw [hsum_ico, Finset.sum_range_succ] at hf
  have hlast : bernoulli d * ((d + 1).choose d : ℚ) * (p : ℚ) ^ (d + 1 - d) / (d + 1) =
      bernoulli d * (p : ℚ) := by
    have hc : (d + 1).choose d = d + 1 := Nat.choose_succ_self_right d
    rw [hc, show d + 1 - d = 1 by omega, pow_one]
    have hd1 : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp [hd1]
  rw [hlast] at hf
  have hmul := congrArg (· * ((B : ℚ) * (D : ℚ))) hf
  have hlhs : (∑ k ∈ Ico 1 p, (k : ℚ) ^ d) * ((B : ℚ) * (D : ℚ)) =
      (((B : ℤ) * (D : ℤ) * ∑ k ∈ Ico 1 p, (k : ℤ) ^ d : ℤ) : ℚ) := by
    push_cast
    ring
  have hsum_terms : (∑ i ∈ range d, bernoulli i * ((d + 1).choose i : ℚ) *
        (p : ℚ) ^ (d + 1 - i) / (d + 1)) * ((B : ℚ) * (D : ℚ)) =
      (( (p : ℤ) ^ 2 * ∑ i ∈ range d, (B : ℤ) * (bernoulli i).num * ((d + 1).choose i : ℤ) *
        (p : ℤ) ^ (d - 1 - i) * (M i : ℤ) : ℤ) : ℚ) := by
    rw [Finset.sum_mul]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hD_eq : (D : ℚ) = ((d + 1 : ℕ) : ℚ) * ((bernoulli i).den : ℚ) * (M i : ℚ) := by
      have h1 : ∏ j ∈ range d, (bernoulli j).den = (bernoulli i).den * M i :=
        (Finset.mul_prod_erase (range d) (fun j => (bernoulli j).den) (mem_range.2 hi)).symm
      rw [hD_def, h1]
      push_cast
      ring
    have hd1_ne : ((d : ℚ) + 1) ≠ 0 := by positivity
    have hden_ne : ((bernoulli i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (bernoulli i).den_nz
    have hnum_den : bernoulli i * ((bernoulli i).den : ℚ) = ((bernoulli i).num : ℚ) :=
      ((div_eq_iff hden_ne).1 (Rat.num_div_den (bernoulli i))).symm
    have hpow : (p : ℚ) ^ (d + 1 - i) = (p : ℚ) ^ 2 * (p : ℚ) ^ (d - 1 - i) := by
      rw [← pow_add, show 2 + (d - 1 - i) = d + 1 - i by omega]
    calc bernoulli i * ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d + 1 - i) / (d + 1) *
          ((B : ℚ) * (D : ℚ))
        = (p : ℚ) ^ 2 * ((B : ℚ) * (bernoulli i * ((bernoulli i).den : ℚ)) *
            ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d - 1 - i) * (M i : ℚ)) *
            (((d : ℚ) + 1) / ((d : ℚ) + 1)) := by
          rw [hD_eq, hpow]
          push_cast
          ring
      _ = (p : ℚ) ^ 2 * ((B : ℚ) * ((bernoulli i).num : ℚ) * ((d + 1).choose i : ℚ) *
            (p : ℚ) ^ (d - 1 - i) * (M i : ℚ)) := by
          rw [hnum_den, div_self hd1_ne, mul_one]
  have hlast_mul : bernoulli d * (p : ℚ) * ((B : ℚ) * (D : ℚ)) =
      (((p : ℤ) * (bernoulli d).num * (D : ℤ) : ℤ) : ℚ) := by
    have hnum_den : bernoulli d * (B : ℚ) = ((bernoulli d).num : ℚ) := by
      rw [hB_def]
      exact ((div_eq_iff (Nat.cast_ne_zero.2 (bernoulli d).den_nz)).1
        (Rat.num_div_den (bernoulli d))).symm
    push_cast
    calc bernoulli d * (p : ℚ) * ((B : ℚ) * (D : ℚ))
        = (p : ℚ) * (bernoulli d * (B : ℚ)) * (D : ℚ) := by ring
      _ = (p : ℚ) * ((bernoulli d).num : ℚ) * (D : ℚ) := by rw [hnum_den]
  rw [hlhs, add_mul, hsum_terms, hlast_mul, ← Int.cast_add] at hmul
  have hint : (B : ℤ) * (D : ℤ) * ∑ k ∈ Ico 1 p, (k : ℤ) ^ d =
      (p : ℤ) ^ 2 * ∑ i ∈ range d, (B : ℤ) * (bernoulli i).num * ((d + 1).choose i : ℤ) *
        (p : ℤ) ^ (d - 1 - i) * (M i : ℤ) +
      (p : ℤ) * (bernoulli d).num * (D : ℤ) := Int.cast_injective hmul
  have hzmod := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hint
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    have := ZMod.natCast_self (p ^ 2)
    push_cast at this
    exact this
  push_cast at hzmod
  rw [hp2, zero_mul, zero_add] at hzmod
  have hD_unit : IsUnit (D : ZMod (p ^ 2)) :=
    (ZMod.isUnit_iff_coprime D (p ^ 2)).2 (hD_cop.pow_right 2)
  have hcancel : (D : ZMod (p ^ 2)) *
      ((B : ZMod (p ^ 2)) * ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ d) =
      (D : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * ((bernoulli d).num : ZMod (p ^ 2))) := by
    linear_combination hzmod
  exact hD_unit.mul_left_cancel hcancel

open Polynomial in
theorem coeff_zero_prod_X_add_C {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R) :
    (∏ i ∈ s, (X + C (f i))).coeff 0 = ∏ i ∈ s, f i := by
  rw [coeff_zero_eq_eval_zero, eval_prod]
  simp

open Polynomial in
theorem coeff_one_prod_X_add_C {R ι : Type*} [CommRing R] (s : Finset ι) (f g : ι → R)
    (hfg : ∀ i ∈ s, f i * g i = 1) :
    (∏ i ∈ s, (X + C (f i))).coeff 1 = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, f i * g i = 1 := fun i hi => hfg i (mem_insert_of_mem hi)
    have ha1 : f a * g a = 1 := hfg a (mem_insert_self a s)
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    set P := ∏ i ∈ s, (X + C (f i))
    have hP0 : P.coeff 0 = ∏ i ∈ s, f i := coeff_zero_prod_X_add_C s f
    have hP1 : P.coeff 1 = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := ih hs
    have hc : ((X + C (f a)) * P).coeff 1 = P.coeff 0 + f a * P.coeff 1 := by
      rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul]
    rw [hc, hP0, hP1]
    calc (∏ i ∈ s, f i) + f a * ((∏ i ∈ s, f i) * ∑ i ∈ s, g i)
        = (f a * g a) * (∏ i ∈ s, f i) + f a * ((∏ i ∈ s, f i) * ∑ i ∈ s, g i) := by
          rw [ha1, one_mul]
      _ = (f a * ∏ i ∈ s, f i) * (g a + ∑ i ∈ s, g i) := by ring

theorem prod_one_add_of_sq_zero {R ι : Type*} [CommRing R] (ε : R) (h : ε * ε = 0)
    (s : Finset ι) (b : ι → R) :
    ∏ k ∈ s, (1 + ε * b k) = 1 + ε * ∑ k ∈ s, b k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    linear_combination (b a * ∑ k ∈ s, b k) * h

theorem mul_eq_of_castHom_eq {p : ℕ} (hp : 0 < p) (x y w : ZMod (p ^ 2))
    (hxy : ZMod.castHom (show p ∣ p ^ 2 from ⟨p, by ring⟩) (ZMod p) x =
      ZMod.castHom (show p ∣ p ^ 2 from ⟨p, by ring⟩) (ZMod p) y)
    (hw : ZMod.castHom (show p ∣ p ^ 2 from ⟨p, by ring⟩) (ZMod p) w = 0) :
    x * w = y * w := by
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
  have hdvd : p ∣ p ^ 2 := ⟨p, by ring⟩
  have h1 : ZMod.castHom hdvd (ZMod p) (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hd1 : p ∣ (x - y).val := by
    rw [← ZMod.natCast_zmod_val (x - y), map_natCast] at h1
    exact (ZMod.natCast_eq_zero_iff _ _).1 h1
  have hd2 : p ∣ w.val := by
    rw [← ZMod.natCast_zmod_val w, map_natCast] at hw
    exact (ZMod.natCast_eq_zero_iff _ _).1 hw
  have hd12 : p ^ 2 ∣ (x - y).val * w.val := by
    have hmul_dvd := mul_dvd_mul hd1 hd2
    rwa [← sq] at hmul_dvd
  have hmul : (x - y) * w = 0 := by
    rw [← ZMod.natCast_zmod_val (x - y), ← ZMod.natCast_zmod_val w, ← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).2 hd12
  exact eq_of_sub_eq_zero (by rw [← sub_mul]; exact hmul)

open Polynomial in
theorem poly_bridge (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    ((p / 2 - 1 : ℕ) : ZMod (p ^ 2)) *
        ∑ k ∈ Ico 1 p, (((k * (p - k) : ℕ) : ZMod (p ^ 2)))⁻¹ =
      ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 3) := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Fact (1 < p ^ 2) := ⟨by nlinarith⟩
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  set h := p / 2 with hh_def
  have hp_eq : p = 2 * h + 1 := by omega
  have hh3 : 3 ≤ h := by omega
  let a : ℕ → ZMod (p ^ 2) := fun j => ((j * (p - j) : ℕ) : ZMod (p ^ 2))
  let u : ℕ → ZMod (p ^ 2) := fun k => - a k
  have ha_cop : ∀ k ∈ Ico 1 p, Nat.Coprime (k * (p - k)) (p ^ 2) := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := mem_Ico.1 hk
    refine Nat.Coprime.pow_right 2 (Nat.Coprime.mul_left ?_ ?_)
    · exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
        (Nat.not_dvd_of_pos_of_lt hk1 hkp))
    · exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  have ha_inv : ∀ k ∈ Ico 1 p, a k * (a k)⁻¹ = 1 := fun k hk =>
    ZMod.coe_mul_inv_eq_one (k * (p - k)) (ha_cop k hk)
  have hu_inv : ∀ k ∈ Ico 1 p, (- (a k)⁻¹) * u k = 1 := by
    intro k hk
    dsimp [u]
    rw [neg_mul_neg, mul_comm, ha_inv k hk]
  let T : Polynomial (ZMod (p ^ 2)) :=
    ∏ j ∈ Ico 1 (h + 1), (X + C (a j))
  have hT_monic : T.Monic :=
    monic_prod_of_monic _ _ fun j _ => monic_X_add_C (a j)
  have hT_deg : T.natDegree = h := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_add_C (a j)]
    simp [hh_def]
  have hdvd_p : p ∣ p ^ 2 := ⟨p, by ring⟩
  let φ : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom hdvd_p (ZMod p)
  have ha_mod : ∀ j ∈ Ico 1 (h + 1), φ (a j) = - (((j : ℕ) : ZMod p) ^ 2) := by
    intro j hj
    obtain ⟨hj1, hjh⟩ := mem_Ico.1 hj
    have hjp : j ≤ p := by omega
    dsimp [a]
    rw [map_natCast, Nat.cast_mul, Nat.cast_sub hjp, ZMod.natCast_self, zero_sub]
    ring
  have hT_map_eq_prod : T.map φ = ∏ j ∈ Ico 1 (h + 1), (X - C (((j : ℕ) : ZMod p) ^ 2)) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, ha_mod j hj, sub_eq_add_neg, C_neg]
  let sq_p : ℕ → ZMod p := fun j => ((j : ℕ) : ZMod p) ^ 2
  have hsq_inj : Set.InjOn sq_p (Ico 1 (h + 1)) := by
    intro j1 hj1 j2 hj2 heq
    obtain ⟨hj1_1, hj1_h⟩ := mem_Ico.1 hj1
    obtain ⟨hj2_1, hj2_h⟩ := mem_Ico.1 hj2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 heq with hpos | hneg
    · have := congrArg ZMod.val hpos
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
      exact this
    · have hsum : ((j1 + j2 : ℕ) : ZMod p) = 0 := by
        push_cast
        rw [hneg, neg_add_cancel]
      have hdvd_sum := (ZMod.natCast_eq_zero_iff _ _).1 hsum
      have hle := Nat.le_of_dvd (by omega) hdvd_sum
      omega
  set S : Finset (ZMod p) := (Ico 1 (h + 1)).image sq_p
  have hS_card : S.card = h := by
    rw [card_image_of_injOn hsq_inj]
    simp [hh_def]
  have hT_map_S : T.map φ = ∏ z ∈ S, (X - C z) := by
    rw [hT_map_eq_prod, prod_image hsq_inj]
  have hS_dvd : (∏ z ∈ S, (X - C z)) ∣ (X ^ h - C (1 : ZMod p)) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro z1 _ z2 _ hne
      exact pairwise_coprime_X_sub_C Function.injective_id hne
    · intro z hz
      rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_X_pow, eval_C, sub_eq_zero]
      rcases mem_image.1 hz with ⟨j, hj, rfl⟩
      obtain ⟨hj1, hjh⟩ := mem_Ico.1 hj
      have hj_ne : ((j : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have := (ZMod.natCast_eq_zero_iff _ _).1 h0
        have := Nat.le_of_dvd hj1 this
        omega
      dsimp [sq_p]
      rw [← pow_mul, show 2 * h = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hj_ne
  have hT_map : T.map φ = X ^ h - C (1 : ZMod p) := by
    rw [hT_map_S]
    refine (eq_of_monic_of_dvd_of_natDegree_le ?_ ?_ hS_dvd ?_).symm
    · exact monic_prod_X_sub_C _ _
    · exact monic_X_pow_sub_C 1 (by omega)
    · rw [natDegree_X_pow_sub_C, natDegree_finsetProd_X_sub_C_eq_card, hS_card]
  have hcoeff0_mod : φ (T.coeff 0) = -1 := by
    rw [← Polynomial.coeff_map, hT_map, coeff_sub, coeff_X_pow, if_neg (by omega), coeff_C,
      if_pos rfl, zero_sub]
  have hcoeff_mod : ∀ r, 1 ≤ r → r < h → φ (T.coeff r) = 0 := by
    intro r hr1 hrh
    rw [← Polynomial.coeff_map, hT_map, coeff_sub, coeff_X_pow, if_neg (by omega), coeff_C,
      if_neg (by omega), sub_zero]
  have hT_eval_zero : ∀ k ∈ Ico 1 p, T.eval (u k) = 0 := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := mem_Ico.1 hk
    rw [eval_prod]
    rcases le_or_gt k h with hkh | hhk
    · refine Finset.prod_eq_zero (mem_Ico.2 ⟨hk1, by omega⟩) ?_
      simp [u]
    · have hpk_mem : p - k ∈ Ico 1 (h + 1) := mem_Ico.2 ⟨by omega, by omega⟩
      refine Finset.prod_eq_zero hpk_mem ?_
      have heq : a (p - k) = a k := by
        dsimp [a]
        rw [Nat.sub_sub_self hkp.le, mul_comm]
      simp [u, heq]
  have hsum_eval : ∑ k ∈ Ico 1 p, (- (a k)⁻¹) * T.eval (u k) = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [hT_eval_zero k hk, mul_zero]
  have hexpand : ∀ k ∈ Ico 1 p, (- (a k)⁻¹) * T.eval (u k) =
      u k ^ (h - 1) +
      (∑ r ∈ Ico 2 h, T.coeff r * u k ^ (r - 1)) +
      T.coeff 1 +
      T.coeff 0 * (- (a k)⁻¹) := by
    intro k hk
    have hdeg_le : T.natDegree < h + 1 := by omega
    rw [eval_eq_sum_range' hdeg_le, sum_range_succ]
    have hlead : T.coeff h = 1 := by
      rw [← hT_deg]
      exact hT_monic.coeff_natDegree
    rw [hlead, one_mul, show h = 2 + (h - 2) by omega]
    have hsplit : ∑ x ∈ range (2 + (h - 2)), T.coeff x * u k ^ x =
        T.coeff 0 * u k ^ 0 + T.coeff 1 * u k ^ 1 +
        ∑ r ∈ Ico 2 (2 + (h - 2)), T.coeff r * u k ^ r := by
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega)]
      ring
    rw [show 2 + (h - 2) = h by omega] at hsplit ⊢
    rw [hsplit]
    have hu_h : (- (a k)⁻¹) * u k ^ h = u k ^ (h - 1) := by
      have hh_eq : u k ^ h = u k * u k ^ (h - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hh_eq, ← mul_assoc, hu_inv k hk, one_mul]
    have hu_1 : (- (a k)⁻¹) * (T.coeff 1 * u k ^ 1) = T.coeff 1 := by
      rw [pow_one]
      calc (- (a k)⁻¹) * (T.coeff 1 * u k) = T.coeff 1 * ((- (a k)⁻¹) * u k) := by ring
        _ = T.coeff 1 * 1 := by rw [hu_inv k hk]
        _ = T.coeff 1 := mul_one _
    have hu_0 : (- (a k)⁻¹) * (T.coeff 0 * u k ^ 0) = T.coeff 0 * (- (a k)⁻¹) := by
      rw [pow_zero, mul_one, mul_comm]
    have hu_mid : (- (a k)⁻¹) * ∑ r ∈ Ico 2 h, T.coeff r * u k ^ r =
        ∑ r ∈ Ico 2 h, T.coeff r * u k ^ (r - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      obtain ⟨hr2, hrh⟩ := mem_Ico.1 hr
      have hr_eq : u k ^ r = u k * u k ^ (r - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hr_eq]
      calc (- (a k)⁻¹) * (T.coeff r * (u k * u k ^ (r - 1)))
          = T.coeff r * (((- (a k)⁻¹) * u k) * u k ^ (r - 1)) := by ring
        _ = T.coeff r * (1 * u k ^ (r - 1)) := by rw [hu_inv k hk]
        _ = T.coeff r * u k ^ (r - 1) := by rw [one_mul]
    rw [mul_add, mul_add, mul_add, hu_h, hu_1, hu_0, hu_mid]
    ring
  rw [Finset.sum_congr rfl hexpand, sum_add_distrib, sum_add_distrib, sum_add_distrib] at hsum_eval
  have hu_mod_sq : ∀ k ∈ Ico 1 p, φ (u k) = ((k : ℕ) : ZMod p) ^ 2 := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := mem_Ico.1 hk
    dsimp [u, a]
    rw [map_neg, map_natCast, Nat.cast_mul, Nat.cast_sub hkp.le, ZMod.natCast_self, zero_sub]
    ring
  have hmid_zero : ∑ k ∈ Ico 1 p, ∑ r ∈ Ico 2 h, T.coeff r * u k ^ (r - 1) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r hr => ?_
    obtain ⟨hr2, hrh⟩ := mem_Ico.1 hr
    have hcoeff_r : φ (T.coeff r) = 0 := hcoeff_mod r (by omega) hrh
    have hterm_eq : ∑ k ∈ Ico 1 p, T.coeff r * u k ^ (r - 1) =
        T.coeff r * ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (2 * (r - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hpow_eq : φ (u k ^ (r - 1)) = φ (((k : ℕ) : ZMod (p ^ 2)) ^ (2 * (r - 1))) := by
        rw [map_pow, map_pow, hu_mod_sq k hk, map_natCast, ← pow_mul]
      rw [mul_comm (T.coeff r), mul_comm (T.coeff r)]
      exact mul_eq_of_castHom_eq hp.pos _ _ (T.coeff r) hpow_eq hcoeff_r
    rw [hterm_eq]
    obtain ⟨t, ht⟩ := dvd_sum_pow p hp (2 * (r - 1)) (by omega) (by omega)
    have hsum_cast : (∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (2 * (r - 1))) =
        (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) ht
      push_cast at this
      exact this
    rw [hsum_cast]
    have hzero : φ ((p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2))) = 0 := by
      simp [φ]
    have := mul_eq_of_castHom_eq hp.pos (T.coeff r) 0 ((p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)))
      (by rw [hcoeff_r, map_zero]) hzero
    simpa using this
  have htop_eq : ∑ k ∈ Ico 1 p, u k ^ (h - 1) =
      ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 3) := by
    have hp2z : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
      have := ZMod.natCast_self (p ^ 2)
      push_cast at this
      exact this
    have hu_exp : ∀ k ∈ Ico 1 p, u k ^ (h - 1) =
        ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 3) -
          ((h - 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
            ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 4) := by
      intro k hk
      obtain ⟨hk1, hkp⟩ := mem_Ico.1 hk
      have huk : u k = ((k : ℕ) : ZMod (p ^ 2)) ^ 2 -
          (p : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2)) := by
        dsimp [u, a]
        push_cast [Nat.cast_sub hkp.le]
        ring
      rw [huk, sub_eq_add_neg, add_pow]
      have hsplit : ∑ i ∈ range (h - 1 + 1), (((k : ℕ) : ZMod (p ^ 2)) ^ 2) ^ i *
          (-((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))) ^ (h - 1 - i) *
          ((h - 1).choose i : ZMod (p ^ 2)) =
          (((k : ℕ) : ZMod (p ^ 2)) ^ 2) ^ (h - 1) +
          (((k : ℕ) : ZMod (p ^ 2)) ^ 2) ^ (h - 2) *
            (-((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))) * ((h - 1 : ℕ) : ZMod (p ^ 2)) := by
        have hrest : ∑ i ∈ range (h - 2), (((k : ℕ) : ZMod (p ^ 2)) ^ 2) ^ i *
            (-((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))) ^ (h - 1 - i) *
            ((h - 1).choose i : ZMod (p ^ 2)) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [mem_range] at hi
          have hexp : h - 1 - i = 2 + (h - 3 - i) := by omega
          rw [hexp, pow_add]
          have hsq : (-((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))) ^ 2 = 0 := by
            linear_combination ((k : ZMod (p ^ 2)) ^ 2) * hp2z
          rw [hsq]
          ring
        rw [show h - 1 + 1 = (h - 2) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          hrest, zero_add]
        have hm1 : (h - 2) + 1 = h - 1 := by omega
        rw [hm1]
        have hch : (h - 1).choose (h - 2) = h - 1 := by
          rw [show h - 1 = (h - 2) + 1 by omega]
          exact Nat.choose_succ_self_right (h - 2)
        rw [show h - 1 - (h - 2) = 1 by omega, show h - 1 - (h - 1) = 0 by omega,
          pow_one, pow_zero, mul_one, hch, Nat.choose_self]
        push_cast
        ring
      rw [hsplit, ← pow_mul, ← pow_mul, show 2 * (h - 1) = p - 3 by omega]
      have hpow4 : ((k : ℕ) : ZMod (p ^ 2)) ^ (2 * (h - 2)) * (k : ZMod (p ^ 2)) =
          ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 4) := by
        rw [← pow_succ, show 2 * (h - 2) + 1 = p - 4 by omega]
      linear_combination -((h - 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * hpow4
    rw [Finset.sum_congr rfl hu_exp, Finset.sum_sub_distrib]
    obtain ⟨t, ht⟩ := dvd_sum_pow p hp (p - 4) (by omega) (by omega)
    have hsum_cast : (∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 4)) =
        (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) ht
      push_cast at this
      exact this
    have hsub_zero : ∑ k ∈ Ico 1 p,
        ((h - 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
          ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 4) = 0 := by
      rw [← Finset.mul_sum, hsum_cast]
      linear_combination ((h - 1 : ℕ) : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) * hp2z
    rw [hsub_zero, sub_zero]
  set Shalf : ZMod (p ^ 2) := ∑ j ∈ Ico 1 (h + 1), (a j)⁻¹
  set W : ZMod (p ^ 2) := ∑ k ∈ Ico 1 p, (a k)⁻¹
  have hW_eq : W = 2 * Shalf := by
    have hsplit : Ico 1 p = Ico 1 (h + 1) ∪ Ico (h + 1) p := by
      ext k
      simp only [mem_union, mem_Ico]
      omega
    have hdisj : Disjoint (Ico 1 (h + 1)) (Ico (h + 1) p) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [mem_Ico] at hk1 hk2
      omega
    have href : ∑ k ∈ Ico (h + 1) p, (a k)⁻¹ = ∑ j ∈ Ico 1 (h + 1), (a j)⁻¹ := by
      have hr := Finset.sum_Ico_reflect (fun j => (a j)⁻¹) 1 (m := h + 1) (n := p) (by omega)
      rw [show p + 1 - (h + 1) = h + 1 by omega, show p + 1 - 1 = p by omega] at hr
      rw [← hr]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hj1, hjh⟩ := mem_Ico.1 hj
      have heq : a (p - j) = a j := by
        dsimp [a]
        rw [Nat.sub_sub_self (by omega : j ≤ p), mul_comm]
      rw [heq]
    rw [show W = ∑ k ∈ Ico 1 p, (a k)⁻¹ from rfl, hsplit, Finset.sum_union hdisj, href, two_mul]
  have hT1 : T.coeff 1 = T.coeff 0 * Shalf := by
    rw [show T.coeff 0 = ∏ j ∈ Ico 1 (h + 1), a j from coeff_zero_prod_X_add_C _ _]
    exact coeff_one_prod_X_add_C (Ico 1 (h + 1)) a (fun j => (a j)⁻¹) fun j hj =>
      ha_inv j (mem_Ico.2 ⟨(mem_Ico.1 hj).1, by have := (mem_Ico.1 hj).2; omega⟩)
  have hcard_ico : (Ico 1 p).card = p - 1 := Nat.card_Ico 1 p
  have hr1_sum : ∑ _k ∈ Ico 1 p, T.coeff 1 = T.coeff 0 * Shalf * ((p - 1 : ℕ) : ZMod (p ^ 2)) := by
    rw [Finset.sum_const, hcard_ico, nsmul_eq_mul, hT1, mul_comm]
  have hr0_sum : ∑ k ∈ Ico 1 p, T.coeff 0 * (- (a k)⁻¹) = T.coeff 0 * (- W) := by
    rw [← Finset.mul_sum, Finset.sum_neg_distrib]
  rw [htop_eq, hmid_zero, add_zero, hr1_sum, hr0_sum] at hsum_eval
  have hbot_eq : T.coeff 0 * Shalf * ((p - 1 : ℕ) : ZMod (p ^ 2)) + T.coeff 0 * (-W) =
      T.coeff 0 * ((h - 1 : ℕ) : ZMod (p ^ 2)) * W := by
    rw [hW_eq]
    have hp1 : ((p - 1 : ℕ) : ZMod (p ^ 2)) = 2 * ((h : ℕ) : ZMod (p ^ 2)) := by
      rw [show p - 1 = 2 * h by omega]
      push_cast
      ring
    have hh1 : ((h - 1 : ℕ) : ZMod (p ^ 2)) = (h : ZMod (p ^ 2)) - 1 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ h)]
      ring
    rw [hp1, hh1]
    ring
  rw [add_assoc, hbot_eq] at hsum_eval
  have hW_mod : φ W = 0 := by
    have h0 := congrArg φ hsum_eval
    rw [map_add, map_zero, map_mul, map_mul, hcoeff0_mod] at h0
    obtain ⟨t, ht⟩ := dvd_sum_pow p hp (p - 3) (by omega) (by omega)
    have hsum_p : φ (∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 3)) = 0 := by
      have hs : (∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 3)) =
          (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) := by
        have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) ht
        push_cast at this
        exact this
      rw [hs, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [hsum_p, zero_add, map_natCast] at h0
    have hhm1_ne : (((h - 1 : ℕ) : ZMod p)) ≠ 0 := by
      intro hne
      have := (ZMod.natCast_eq_zero_iff _ _).1 hne
      have := Nat.le_of_dvd (by omega) this
      omega
    have hprod0 : (-1 : ZMod p) * ((h - 1 : ℕ) : ZMod p) * φ W = 0 := h0
    rcases mul_eq_zero.1 hprod0 with hm | hw
    · rcases mul_eq_zero.1 hm with h1 | h2
      · exfalso; revert h1; norm_num
      · exact absurd h2 hhm1_ne
    · exact hw
  have hcoeff0_W : T.coeff 0 * ((h - 1 : ℕ) : ZMod (p ^ 2)) * W =
      - (((h - 1 : ℕ) : ZMod (p ^ 2)) * W) := by
    have h1 := mul_eq_of_castHom_eq hp.pos (T.coeff 0) (-1) W
      (by rw [hcoeff0_mod, map_neg, map_one]) hW_mod
    calc T.coeff 0 * ((h - 1 : ℕ) : ZMod (p ^ 2)) * W
        = ((h - 1 : ℕ) : ZMod (p ^ 2)) * (T.coeff 0 * W) := by ring
      _ = ((h - 1 : ℕ) : ZMod (p ^ 2)) * ((-1) * W) := by rw [h1]
      _ = - (((h - 1 : ℕ) : ZMod (p ^ 2)) * W) := by ring
  rw [hcoeff0_W] at hsum_eval
  have hres : ((h - 1 : ℕ) : ZMod (p ^ 2)) * W =
      ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 3) :=
    (eq_of_sub_eq_zero (by linear_combination hsum_eval)).symm
  rwa [hh_def] at hres

theorem cb_mul_fact (m : ℕ) :
    Nat.centralBinom (m + 1) * m.factorial = 2 * ∏ k ∈ Ico 1 (m + 1), (m + 1 + k) := by
  have h1 := Nat.ascFactorial_eq_factorial_mul_choose (m + 1) (m + 1)
  rw [Nat.ascFactorial_eq_prod_range, Finset.prod_range_succ] at h1
  have h2 : ∏ k ∈ Ico 1 (m + 1), (m + 1 + k) = ∏ i ∈ range m, (m + 1 + 1 + i) := by
    rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    exact Finset.prod_congr rfl (fun i _ => by ring)
  have h3 : (m + 1 + (m + 1)).choose (m + 1) = Nat.centralBinom (m + 1) := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [h3, Nat.factorial_succ] at h1
  rw [h2]
  have h4 : (m + 1) * (Nat.centralBinom (m + 1) * m.factorial) =
      (m + 1) * (2 * ∏ i ∈ range m, (m + 1 + 1 + i)) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) h4

theorem centralBinom_iff_W_zero (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ^ 4 ∣ Nat.centralBinom p - 2 ↔
      ∑ k ∈ Ico 1 p, (((k * (p - k) : ℕ) : ZMod (p ^ 2)))⁻¹ = 0 := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have h1p : 1 ≤ p := hp.one_le
  have hp4z : (p : ZMod (p ^ 4)) ^ 4 = 0 := by
    have := ZMod.natCast_self (p ^ 4)
    push_cast at this
    exact this
  have hA : Nat.centralBinom p * (p - 1).factorial = 2 * ∏ k ∈ Ico 1 p, (p + k) := by
    have := cb_mul_fact (p - 1)
    rwa [Nat.sub_add_cancel h1p] at this
  have hQ' : ∏ k ∈ Ico 1 p, (p + (p - k)) = ∏ k ∈ Ico 1 p, (p + k) := by
    have := Finset.prod_Ico_reflect (fun j => p + j) 1 (m := p) (n := p) (Nat.le_succ p)
    simpa using this
  have hF : ∏ k ∈ Ico 1 p, k = (p - 1).factorial := by
    have := Finset.prod_Ico_id_eq_factorial (p - 1)
    rwa [Nat.sub_add_cancel h1p] at this
  have hF' : ∏ k ∈ Ico 1 p, (p - k) = (p - 1).factorial := by
    have := Finset.prod_Ico_reflect (fun j => j) 1 (m := p) (n := p) (Nat.le_succ p)
    rw [← hF]
    simpa using this
  let A : ℕ → ZMod (p ^ 4) := fun k => ((k * (p - k) : ℕ) : ZMod (p ^ 4))
  have hA_cop : ∀ k ∈ Ico 1 p, Nat.Coprime (k * (p - k)) (p ^ 4) := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := mem_Ico.1 hk
    refine Nat.Coprime.pow_right 4 (Nat.Coprime.mul_left ?_ ?_)
    · exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
        (Nat.not_dvd_of_pos_of_lt hk1 hkp))
    · exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  have hA_inv : ∀ k ∈ Ico 1 p, A k * (A k)⁻¹ = 1 := fun k hk =>
    ZMod.coe_mul_inv_eq_one (k * (p - k)) (hA_cop k hk)
  have hterm : ∀ k ∈ Ico 1 p,
      ((p + k : ℕ) : ZMod (p ^ 4)) * ((p + (p - k) : ℕ) : ZMod (p ^ 4)) =
      A k * (1 + 2 * (p : ZMod (p ^ 4)) ^ 2 * (A k)⁻¹) := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := mem_Ico.1 hk
    have hnat : (p + k) * (p + (p - k)) = k * (p - k) + 2 * p ^ 2 := by
      zify [hkp.le]
      ring
    have hcast : ((k * (p - k) + 2 * p ^ 2 : ℕ) : ZMod (p ^ 4)) =
        A k + 2 * (p : ZMod (p ^ 4)) ^ 2 := by
      dsimp [A]
      push_cast
      ring
    rw [← Nat.cast_mul, hnat, hcast]
    have hi := hA_inv k hk
    linear_combination (-2 * (p : ZMod (p ^ 4)) ^ 2) * hi
  set S4 : ZMod (p ^ 4) := ∑ k ∈ Ico 1 p, (A k)⁻¹
  have e2 : ∏ k ∈ Ico 1 p, (1 + 2 * (p : ZMod (p ^ 4)) ^ 2 * (A k)⁻¹) =
      1 + 2 * (p : ZMod (p ^ 4)) ^ 2 * S4 :=
    prod_one_add_of_sq_zero (2 * (p : ZMod (p ^ 4)) ^ 2)
      (by linear_combination 4 * hp4z) (Ico 1 p) (fun k => (A k)⁻¹)
  have hprod : ((∏ k ∈ Ico 1 p, (p + k) : ℕ) : ZMod (p ^ 4)) ^ 2 =
      (((p - 1).factorial : ℕ) : ZMod (p ^ 4)) ^ 2 *
        (1 + 2 * (p : ZMod (p ^ 4)) ^ 2 * S4) := by
    have e1 : ((∏ k ∈ Ico 1 p, (p + k) : ℕ) : ZMod (p ^ 4)) ^ 2 =
        ∏ k ∈ Ico 1 p, (((p + k : ℕ) : ZMod (p ^ 4)) * ((p + (p - k) : ℕ) : ZMod (p ^ 4))) := by
      rw [Finset.prod_mul_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hQ', sq]
    rw [e1, Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, e2]
    have hF2 : ∏ k ∈ Ico 1 p, A k = (((p - 1).factorial : ℕ) : ZMod (p ^ 4)) ^ 2 := by
      dsimp [A]
      simp_rw [Nat.cast_mul]
      rw [Finset.prod_mul_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hF, hF', sq]
    rw [hF2]
  have hAR : ((Nat.centralBinom p : ℕ) : ZMod (p ^ 4)) *
      (((p - 1).factorial : ℕ) : ZMod (p ^ 4)) =
      2 * ((∏ k ∈ Ico 1 p, (p + k) : ℕ) : ZMod (p ^ 4)) := by
    have := congrArg (Nat.cast : ℕ → ZMod (p ^ 4)) hA
    push_cast at this ⊢
    exact this
  have hF_cop : Nat.Coprime (p - 1).factorial p :=
    ((Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega)).symm
  have hFunit : IsUnit (((p - 1).factorial : ℕ) : ZMod (p ^ 4)) :=
    (ZMod.isUnit_iff_coprime _ _).2 (hF_cop.pow_right 4)
  have hsq : ((Nat.centralBinom p : ℕ) : ZMod (p ^ 4)) ^ 2 =
      4 + 8 * (p : ZMod (p ^ 4)) ^ 2 * S4 := by
    have h : (((p - 1).factorial : ℕ) : ZMod (p ^ 4)) ^ 2 *
        ((Nat.centralBinom p : ℕ) : ZMod (p ^ 4)) ^ 2 =
        (((p - 1).factorial : ℕ) : ZMod (p ^ 4)) ^ 2 *
          (4 + 8 * (p : ZMod (p ^ 4)) ^ 2 * S4) := by
      linear_combination
        (((Nat.centralBinom p : ℕ) : ZMod (p ^ 4)) * (((p - 1).factorial : ℕ) : ZMod (p ^ 4)) +
          2 * ((∏ k ∈ Ico 1 p, (p + k) : ℕ) : ZMod (p ^ 4))) * hAR + 4 * hprod
    exact (hFunit.pow 2).mul_left_cancel h
  have hcb_mod_p : ((Nat.centralBinom p : ℕ) : ZMod p) = 2 := by
    have hAp := congrArg (Nat.cast : ℕ → ZMod p) hA
    push_cast at hAp
    have hQp : (∏ k ∈ Ico 1 p, ((p : ZMod p) + (k : ZMod p))) = ((p - 1).factorial : ZMod p) := by
      rw [← hF, Nat.cast_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [ZMod.natCast_self, zero_add]
    rw [hQp] at hAp
    have hFunit_p : IsUnit (((p - 1).factorial : ℕ) : ZMod p) :=
      (ZMod.isUnit_iff_coprime _ _).2 hF_cop
    exact hFunit_p.mul_right_cancel hAp
  have hnd : ¬ p ∣ Nat.centralBinom p + 2 := by
    intro h
    have h0 : ((Nat.centralBinom p + 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    push_cast at h0
    rw [hcb_mod_p] at h0
    have h4 : ((4 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination h0
    have hdvd4 := (ZMod.natCast_eq_zero_iff 4 p).1 h4
    have := Nat.le_of_dvd (by norm_num) hdvd4
    omega
  have hunit2 : IsUnit ((Nat.centralBinom p + 2 : ℕ) : ZMod (p ^ 4)) :=
    (ZMod.isUnit_iff_coprime _ _).2 (((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).symm.pow_right 4)
  have h2le : 2 ≤ Nat.centralBinom p := Nat.two_le_centralBinom p hp.pos
  have hdiff : ((Nat.centralBinom p + 2 : ℕ) : ZMod (p ^ 4)) *
      ((Nat.centralBinom p - 2 : ℕ) : ZMod (p ^ 4)) =
      8 * (p : ZMod (p ^ 4)) ^ 2 * S4 := by
    push_cast [Nat.cast_sub h2le]
    linear_combination hsq
  have hunit8 : IsUnit (8 : ZMod (p ^ 4)) := by
    rw [show (8 : ZMod (p ^ 4)) = ((8 : ℕ) : ZMod (p ^ 4)) by rfl, ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right 4 (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_))
    intro h8
    have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h8)
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have hstep1 : p ^ 4 ∣ Nat.centralBinom p - 2 ↔ (p : ZMod (p ^ 4)) ^ 2 * S4 = 0 := by
    rw [← ZMod.natCast_eq_zero_iff]
    constructor
    · intro h0
      have h0' : (8 : ZMod (p ^ 4)) * ((p : ZMod (p ^ 4)) ^ 2 * S4) = (8 : ZMod (p ^ 4)) * 0 := by
        rw [mul_zero, ← mul_assoc, ← hdiff, h0, mul_zero]
      exact hunit8.mul_left_cancel h0'
    · intro h0
      have h0' : ((Nat.centralBinom p + 2 : ℕ) : ZMod (p ^ 4)) *
          ((Nat.centralBinom p - 2 : ℕ) : ZMod (p ^ 4)) =
          ((Nat.centralBinom p + 2 : ℕ) : ZMod (p ^ 4)) * 0 := by
        rw [mul_zero, hdiff, mul_assoc, h0, mul_zero]
      exact hunit2.mul_left_cancel h0'
  rw [hstep1]
  have hdvd24 : p ^ 2 ∣ p ^ 4 := ⟨p ^ 2, by ring⟩
  let φ2 : ZMod (p ^ 4) →+* ZMod (p ^ 2) := ZMod.castHom hdvd24 (ZMod (p ^ 2))
  have ha_cop2 : ∀ k ∈ Ico 1 p, Nat.Coprime (k * (p - k)) (p ^ 2) := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := mem_Ico.1 hk
    refine Nat.Coprime.pow_right 2 (Nat.Coprime.mul_left ?_ ?_)
    · exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
        (Nat.not_dvd_of_pos_of_lt hk1 hkp))
    · exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  have hS4_map : φ2 S4 = ∑ k ∈ Ico 1 p, (((k * (p - k) : ℕ) : ZMod (p ^ 2)))⁻¹ := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h4 := hA_inv k hk
    have h2 : (((k * (p - k) : ℕ) : ZMod (p ^ 2))) *
        (((k * (p - k) : ℕ) : ZMod (p ^ 2)))⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one (k * (p - k)) (ha_cop2 k hk)
    have hm := congrArg φ2 h4
    rw [map_mul, map_one] at hm
    have hAk : φ2 (A k) = ((k * (p - k) : ℕ) : ZMod (p ^ 2)) := by
      dsimp [A]
      rw [map_natCast]
    rw [hAk] at hm
    calc φ2 ((A k)⁻¹) = 1 * φ2 ((A k)⁻¹) := (one_mul _).symm
      _ = ((((k * (p - k) : ℕ) : ZMod (p ^ 2)))⁻¹ *
          ((k * (p - k) : ℕ) : ZMod (p ^ 2))) * φ2 ((A k)⁻¹) := by
          rw [mul_comm (((k * (p - k) : ℕ) : ZMod (p ^ 2)))⁻¹, h2]
      _ = (((k * (p - k) : ℕ) : ZMod (p ^ 2)))⁻¹ *
          (((k * (p - k) : ℕ) : ZMod (p ^ 2)) * φ2 ((A k)⁻¹)) := by ring
      _ = (((k * (p - k) : ℕ) : ZMod (p ^ 2)))⁻¹ := by rw [hm, mul_one]
  have : NeZero (p ^ 4) := ⟨pow_ne_zero 4 hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hS4_val : (p : ZMod (p ^ 4)) ^ 2 * S4 = 0 ↔ p ^ 2 ∣ S4.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val S4, ← Nat.cast_pow p 2, ← Nat.cast_mul]
    rw [ZMod.natCast_eq_zero_iff]
    constructor
    · intro hd
      have hd' : p ^ 2 * p ^ 2 ∣ p ^ 2 * S4.val :=
        calc p ^ 2 * p ^ 2 = p ^ 4 := by ring
          _ ∣ p ^ 2 * S4.val := hd
      exact Nat.dvd_of_mul_dvd_mul_left (by positivity) hd'
    · intro hd
      calc p ^ 4 = p ^ 2 * p ^ 2 := by ring
        _ ∣ p ^ 2 * S4.val := mul_dvd_mul_left (p ^ 2) hd
  have hW_val : φ2 S4 = 0 ↔ p ^ 2 ∣ S4.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val S4, map_natCast]
    exact ZMod.natCast_eq_zero_iff S4.val (p ^ 2)
  rw [hS4_val, ← hW_val, hS4_map]

theorem glaisher_bernoulli :
    ∀ p : ℕ, p.Prime → 5 ≤ p →
      (p ^ 4 ∣ Nat.centralBinom p - 2 ↔ (p : ℤ) ∣ (bernoulli (p - 3)).num) := by
  intro p hp hp5
  rcases eq_or_ne p 5 with rfl | hp_ne5
  · constructor
    · intro h
      exfalso
      revert h
      decide
    · intro h
      exfalso
      have hb2 : bernoulli (5 - 3) = (6⁻¹ : ℚ) := bernoulli_two
      rw [hb2] at h
      have hnum : (6⁻¹ : ℚ).num = 1 := by norm_num
      rw [hnum] at h
      have := Int.le_of_dvd (by norm_num) h
      omega
  have hp7 : 7 ≤ p := by
    by_contra hlt
    have h6 : p = 6 := by omega
    rw [h6] at hp
    exact absurd hp (by decide)
  rw [centralBinom_iff_W_zero p hp hp5]
  set W : ZMod (p ^ 2) := ∑ k ∈ Ico 1 p, (((k * (p - k) : ℕ) : ZMod (p ^ 2)))⁻¹
  have h1 := poly_bridge p hp hp7
  have h2 := faulhaber_mod_sq p hp hp7
  have hcomb : ((bernoulli (p - 3)).den : ZMod (p ^ 2)) * ((p / 2 - 1 : ℕ) : ZMod (p ^ 2)) * W =
      (p : ZMod (p ^ 2)) * ((bernoulli (p - 3)).num : ZMod (p ^ 2)) := by
    rw [mul_assoc, h1, h2]
  have hden_cop : Nat.Coprime (bernoulli (p - 3)).den p :=
    not_dvd_bernoulli_den p hp hp5 (p - 3) (by omega)
  have hhm1_cop : Nat.Coprime (p / 2 - 1) p :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  have hunit_den : IsUnit ((bernoulli (p - 3)).den : ZMod (p ^ 2)) :=
    (ZMod.isUnit_iff_coprime _ _).2 (hden_cop.pow_right 2)
  have hunit_hm1 : IsUnit ((p / 2 - 1 : ℕ) : ZMod (p ^ 2)) :=
    (ZMod.isUnit_iff_coprime _ _).2 (hhm1_cop.pow_right 2)
  have hunit : IsUnit (((bernoulli (p - 3)).den : ZMod (p ^ 2)) *
      ((p / 2 - 1 : ℕ) : ZMod (p ^ 2))) := hunit_den.mul hunit_hm1
  have hW_iff : W = 0 ↔ (p : ZMod (p ^ 2)) * ((bernoulli (p - 3)).num : ZMod (p ^ 2)) = 0 := by
    rw [← hcomb]
    constructor
    · intro h0; rw [h0, mul_zero]
    · intro h0; exact hunit.mul_left_cancel (by rw [mul_zero]; exact h0)
  rw [hW_iff]
  have hcast : (p : ZMod (p ^ 2)) * ((bernoulli (p - 3)).num : ZMod (p ^ 2)) =
      (((p : ℤ) * (bernoulli (p - 3)).num : ℤ) : ZMod (p ^ 2)) := by
    push_cast
    rfl
  rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hd
    have h2' : ((p : ℤ) ^ 2 : ℤ) ∣ (p : ℤ) * (bernoulli (p - 3)).num := by
      push_cast at hd ⊢
      exact hd
    rw [sq] at h2'
    exact Int.dvd_of_mul_dvd_mul_left (by positivity) h2'
  · intro hd
    push_cast
    rw [sq]
    exact Int.mul_dvd_mul_left (p : ℤ) hd

end OMA.GlaisherBernoulli

theorem OMA.solution : OMA.R_oeis_a246133_R1_H1_R1_H2_R1.H1 :=
  OMA.GlaisherBernoulli.glaisher_bernoulli
