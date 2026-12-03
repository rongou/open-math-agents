import OMAStatements.S_oeis_a261862

/-!
Order 54 is a counterexample. The three prime divisors of `2^27 - 1` are
already common-factor indices of lower order. Minimality forces a possible
order-54 term to divide `2^27 + 1`. In characteristic two, a root and its
translate by one cannot both lie in that subgroup unless the root has order
three, which contradicts minimality again.

The two common-factor witnesses of degrees 9 and 27 are certified by modular
squaring in their polynomial quotients. Each step is an explicit polynomial
identity modulo the witness and characteristic two.
-/

namespace A261862Disproof
open OMA.S_oeis_a261862 Polynomial
private abbrev P := Polynomial (ZMod 2)

private theorem plus_self_zero {F : Type*} [Ring F] [CharP F 2] (x : F) : x + x = 0 := by
  rw [← two_mul]
  simpa using congrArg (fun z : F => z * x) (CharP.cast_eq_zero F 2)

private theorem one_add_pow_degree (n : ℕ) : (1 + X ^ n : P).natDegree = n := by
  simpa only [add_comm, map_one] using
    (Polynomial.natDegree_X_pow_add_C (R := ZMod 2) (n := n) (r := 1))

private theorem mersenne_hit (p : ℕ) (hp : 2 ≤ p) : HasCommonFactor (2 ^ p - 1) := by
  let n := 2 ^ p - 1
  have hq : 4 ≤ 2 ^ p := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hp
  have hn : n + 1 = 2 ^ p := by dsimp [n]; omega
  have ho : Odd n := by
    have he : Even (2 ^ p : ℕ) := even_two.pow_of_ne_zero (by omega)
    rw [← hn] at he
    obtain ⟨k, hk⟩ := he
    exact ⟨k - 1, by omega⟩
  let X₀ : P := X
  let u : P := 1 + X₀ ^ n
  let v : P := 1 + (1 + X₀) ^ n
  have hprod : X₀ * u = (1 + X₀) * v := by
    dsimp [u, v]
    rw [mul_add, mul_add, mul_one, mul_one, ← pow_succ', ← pow_succ', hn, add_pow_char_pow]
    simp only [one_pow]
    linear_combination -(plus_self_zero (1 : P))
  have hv : X₀ * (u + v) = v := by
    rw [mul_add, hprod]
    linear_combination (plus_self_zero (X₀ * v))
  have hu : (1 + X₀) * (u + v) = u := by
    calc
      (1 + X₀) * (u + v) = u + v + X₀ * (u + v) := by ring
      _ = u := by rw [hv]; linear_combination plus_self_zero v
  have hdeg : 0 < (u + v).natDegree := by
    by_contra! he
    have h0 : (u + v).natDegree = 0 := by omega
    have hle := Polynomial.natDegree_mul_le (p := 1 + X₀) (q := u + v)
    rw [hu, h0, add_zero] at hle
    have ha : (1 + X₀).natDegree = 1 := by
      simpa [X₀] using one_add_pow_degree 1
    have hb : u.natDegree = n := one_add_pow_degree n
    rw [ha, hb] at hle
    omega
  exact ⟨ho, u + v, hdeg, ⟨1 + X₀, by rw [mul_comm, hu]⟩,
    ⟨X₀, by rw [mul_comm, hv]⟩⟩

private theorem three_dvd_of_unit_circle {n p : ℕ} (hit : HasCommonFactor n)
    (hdvd : n ∣ 2 ^ p + 1) : 3 ∣ n := by
  obtain ⟨_, f, hf, hfu, hfv⟩ := hit
  obtain ⟨g, hg, hgf⟩ := Polynomial.exists_irreducible_of_natDegree_pos hf
  have : Fact (Irreducible g) := ⟨hg⟩
  have : CharP (AdjoinRoot g) 2 := charP_of_injective_ringHom
    (AdjoinRoot.of g).injective 2
  let x := AdjoinRoot.root g
  have hn : x ^ n = 1 := by
    have h := AdjoinRoot.mk_eq_zero.mpr (hgf.trans hfu)
    simp only [map_add, map_one, map_pow, AdjoinRoot.mk_X] at h
    change 1 + x ^ n = 0 at h
    linear_combination h - plus_self_zero (1 : AdjoinRoot g)
  have hm : (1 + x) ^ n = 1 := by
    have h := AdjoinRoot.mk_eq_zero.mpr (hgf.trans hfv)
    simp only [map_add, map_one, map_pow, AdjoinRoot.mk_X] at h
    change 1 + (1 + x) ^ n = 0 at h
    linear_combination h - plus_self_zero (1 : AdjoinRoot g)
  have raise {a : AdjoinRoot g} (ha : a ^ n = 1) : a ^ (2 ^ p + 1) = 1 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, pow_mul, ha, one_pow]
  have hx := raise hn
  have hy := raise hm
  rw [pow_succ] at hx hy
  rw [add_pow_char_pow _ _ 2, one_pow] at hy
  have hs : 1 + x + x ^ (2 ^ p) + x ^ (2 ^ p) * x = 1 := by
    linear_combination hy
  have he : x ^ (2 ^ p) = 1 + x := by
    linear_combination hs - hx - plus_self_zero x - plus_self_zero (1 : AdjoinRoot g)
  have hr : x ^ 2 + x + 1 = 0 := by
    rw [he] at hx
    linear_combination hx + plus_self_zero (1 : AdjoinRoot g)
  have hx3 : x ^ 3 = 1 := by
    linear_combination (x - 1) * hr
  have hxo : orderOf x ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hx3
  have hxne : x ≠ 1 := by
    intro hx1
    rw [hx1, plus_self_zero] at hy
    simp at hy
  have hox : orderOf x = 3 := (Nat.dvd_prime (by decide)).mp hxo |>.resolve_left
    (fun h => hxne (orderOf_eq_one_iff.mp h))
  simpa only [hox] using (orderOf_dvd_iff_pow_eq_one.mpr hn : orderOf x ∣ n)

private theorem dvd_mersenne {n d : ℕ} (h : HasOrder n d) : n ∣ 2 ^ d - 1 := by
  have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  exact (Nat.modEq_iff_dvd' hpow).1 h.1.2.symm

private theorem proper_divisor_forbidden {n d m e : ℕ} (ht : IsTerm n) (ho : HasOrder n d)
    (hm : HasCommonFactor m) (hpos : 0 < e) (he : e < d) (hcong : Nat.ModEq m (2 ^ e) 1) :
    ¬ m ∣ n := by
  intro hdiv
  have hn : 0 < n := ht.1.1.pos
  have hle := Nat.le_of_dvd hn hdiv
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact ht.2 m hlt hdiv hm
  · exact (not_le_of_gt he) (ho.2 ⟨hpos, hcong⟩)

set_option maxHeartbeats 800000 in
private theorem hit_73 : HasCommonFactor 73 := by
  let f : P := 1 + X + X^9
  let x := AdjoinRoot.root f
  have hdeg : 0 < f.natDegree := by
    have h : 9 ≤ f.natDegree := by
      apply Polynomial.le_natDegree_of_ne_zero
      norm_num [f, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    omega
  have hf : 1 + x + x^9 = 0 := by
    simpa only [f, x, map_add, map_one, map_pow, AdjoinRoot.mk_X] using
      (AdjoinRoot.mk_eq_zero.mpr (dvd_refl f))
  have h2 : (2 : AdjoinRoot f) = 0 := by
    rw [← map_ofNat (AdjoinRoot.of f), show (2 : ZMod 2) = 0 by decide, map_zero]
  refine ⟨by decide, f, hdeg, AdjoinRoot.mk_eq_zero.mp ?_, AdjoinRoot.mk_eq_zero.mp ?_⟩
  ·
    have b0 : x ^ (1 : ℕ) = x := by simp
    have b1 : x ^ (2 : ℕ) = x^2 := by
      rfl
    have b2 : x ^ (4 : ℕ) = x^4 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, b1]
    have b3 : x ^ (8 : ℕ) = x^8 := by
      rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, b2]
    have b4 : x ^ (16 : ℕ) = x^7 + x^8 := by
      rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul, b3]
      linear_combination (x^7) * hf + (- x^7 - x^8) * h2
    have b5 : x ^ (32 : ℕ) = x^5 + x^6 + x^7 + x^8 := by
      rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul, b4]
      linear_combination (x^5 + x^7) * hf + (- x^5 - x^6 - x^7 - x^8 + x^15) * h2
    have b6 : x ^ (64 : ℕ) = x + x^2 + x^3 + x^4 + x^5 + x^6 + x^7 + x^8 := by
      rw [show (64 : ℕ) = 32 * 2 by decide, pow_mul, b5]
      linear_combination (x + x^3 + x^5 + x^7) * hf + (- x - x^2 - x^3 - x^4 - x^5 - x^6 - x^7 - x^8 + x^11 + x^12 + 2 * x^13 + x^14 + x^15) * h2
    have hmul : (x + x^2 + x^3 + x^4 + x^5 + x^6 + x^7 + x^8) * (x^8) = 1 + x^8 := by
      linear_combination (1 + x + x^2 + x^3 + x^4 + x^5 + x^6 + x^7) * hf + (- 1 - x - x^2 - x^3 - x^4 - x^5 - x^6 - x^7 - x^8) * h2
    have hlast : x ^ (73 : ℕ) = 1 := by
      rw [show (73 : ℕ) = 64 + 8 + 1 by decide, pow_add, pow_add, b6, b3, hmul, pow_one]
      linear_combination (1) * hf + (- 1) * h2
    simp only [map_add, map_one, map_pow, AdjoinRoot.mk_X]
    change 1 + x ^ (73 : ℕ) = 0
    rw [hlast]
    simpa only [one_add_one_eq_two] using h2

  ·
    have b0 : (1+x) ^ (1 : ℕ) = 1 + x := by simp
    have b1 : (1+x) ^ (2 : ℕ) = 1 + x^2 := by
      linear_combination (0) * hf + (x) * h2
    have b2 : (1+x) ^ (4 : ℕ) = 1 + x^4 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, b1]
      linear_combination (0) * hf + (x^2) * h2
    have b3 : (1+x) ^ (8 : ℕ) = 1 + x^8 := by
      rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, b2]
      linear_combination (0) * hf + (x^4) * h2
    have b4 : (1+x) ^ (16 : ℕ) = 1 + x^7 + x^8 := by
      rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul, b3]
      linear_combination (x^7) * hf + (- x^7) * h2
    have b5 : (1+x) ^ (32 : ℕ) = 1 + x^5 + x^6 + x^7 + x^8 := by
      rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul, b4]
      linear_combination (x^5 + x^7) * hf + (- x^5 - x^6 + x^15) * h2
    have b6 : (1+x) ^ (64 : ℕ) = 1 + x + x^2 + x^3 + x^4 + x^5 + x^6 + x^7 + x^8 := by
      rw [show (64 : ℕ) = 32 * 2 by decide, pow_mul, b5]
      linear_combination (x + x^3 + x^5 + x^7) * hf + (- x - x^2 - x^3 - x^4 + x^11 + x^12 + 2 * x^13 + x^14 + x^15) * h2
    have hmul : (1 + x + x^2 + x^3 + x^4 + x^5 + x^6 + x^7 + x^8) * (1 + x^8) = x + x^2 + x^3 + x^4 + x^5 + x^6 + x^7 + x^8 := by
      linear_combination (1 + x + x^2 + x^3 + x^4 + x^5 + x^6 + x^7) * hf + (- x - x^2 - x^3 - x^4 - x^5 - x^6 - x^7) * h2
    have hlast : (1+x) ^ (73 : ℕ) = 1 := by
      rw [show (73 : ℕ) = 64 + 8 + 1 by decide, pow_add, pow_add, b6, b3, hmul, pow_one]
      linear_combination (1) * hf + (- 1 + x^2 + x^3 + x^4 + x^5 + x^6 + x^7 + x^8) * h2
    simp only [map_add, map_one, map_pow, AdjoinRoot.mk_X]
    change 1 + (1+x) ^ (73 : ℕ) = 0
    rw [hlast]
    simpa only [one_add_one_eq_two] using h2

set_option maxHeartbeats 800000 in
private theorem hit_262657 : HasCommonFactor 262657 := by
  let f : P := 1 + X + X^2 + X^3 + X^4 + X^5 + X^6 + X^11 + X^20 + X^23 + X^27
  let x := AdjoinRoot.root f
  have hdeg : 0 < f.natDegree := by
    have h : 27 ≤ f.natDegree := by
      apply Polynomial.le_natDegree_of_ne_zero
      norm_num [f, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    omega
  have hf : 1 + x + x^2 + x^3 + x^4 + x^5 + x^6 + x^11 + x^20 + x^23 + x^27 = 0 := by
    simpa only [f, x, map_add, map_one, map_pow, AdjoinRoot.mk_X] using
      (AdjoinRoot.mk_eq_zero.mpr (dvd_refl f))
  have h2 : (2 : AdjoinRoot f) = 0 := by
    rw [← map_ofNat (AdjoinRoot.of f), show (2 : ZMod 2) = 0 by decide, map_zero]
  refine ⟨by decide, f, hdeg, AdjoinRoot.mk_eq_zero.mp ?_, AdjoinRoot.mk_eq_zero.mp ?_⟩
  ·
    have b0 : x ^ (1 : ℕ) = x := by simp
    have b1 : x ^ (2 : ℕ) = x^2 := by
      rfl
    have b2 : x ^ (4 : ℕ) = x^4 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, b1]
    have b3 : x ^ (8 : ℕ) = x^8 := by
      rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, b2]
    have b4 : x ^ (16 : ℕ) = x^16 := by
      rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul, b3]
    have b5 : x ^ (32 : ℕ) = x + x^2 + x^3 + x^4 + x^8 + x^9 + x^10 + x^11 + x^12 + x^16 + x^21 + x^24 + x^25 := by
      rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul, b4]
      linear_combination (x + x^5) * hf + (- x - x^2 - x^3 - x^4 - x^5 - x^6 - x^7 - x^8 - x^9 - x^10 - x^11 - x^12 - x^16 - x^21 - x^24 - x^25 - x^28) * h2
    have b6 : x ^ (64 : ℕ) = 1 + x + x^4 + x^8 + x^10 + x^12 + x^13 + x^14 + x^17 + x^18 + x^19 + x^22 + x^24 := by
      rw [show (64 : ℕ) = 32 * 2 by decide, pow_mul, b5]
      linear_combination (1 + x^3 + x^6 + x^13 + x^14 + x^16 + x^17 + x^19 + x^21 + x^23) * hf + (- 1 - x + x^5 - x^8 + x^10 + 2 * x^11 + 3 * x^12 + 3 * x^13 + x^14 + x^15 - x^17 + x^20 - x^23 + x^25 + x^26 + x^27 + 2 * x^28 + x^29 + x^31 + 2 * x^32 + 2 * x^33 + x^34 + 2 * x^35 + x^36 + x^37 - x^39 - x^43 - x^44 + x^45 + x^49) * h2
    have b7 : x ^ (128 : ℕ) = x^2 + x^4 + x^5 + x^10 + x^15 + x^17 + x^19 + x^21 + x^26 := by
      rw [show (128 : ℕ) = 64 * 2 by decide, pow_mul, b6]
      linear_combination (1 + x + x^4 + x^6 + x^7 + x^9 + x^10 + x^11 + x^14 + x^21) * hf + (- x^2 - x^3 - x^4 - x^5 - 2 * x^6 - 2 * x^7 - x^9 - 2 * x^10 - 2 * x^11 - x^12 + x^14 - 2 * x^15 + 3 * x^18 + x^19 + x^20 + 3 * x^22 + 2 * x^23 + x^24 + 2 * x^25 + 2 * x^26 + x^27 + 2 * x^28 + x^29 + 2 * x^30 + 2 * x^31 + 3 * x^32 + x^34 + 2 * x^35 + 3 * x^36 + x^37 + x^38 + x^39 + x^40 + x^41 + x^42 + x^43 + x^46) * h2
    have b8 : x ^ (256 : ℕ) = 1 + x + x^2 + x^7 + x^8 + x^10 + x^11 + x^12 + x^14 + x^15 + x^16 + x^19 + x^20 + x^21 + x^23 + x^25 := by
      rw [show (256 : ℕ) = 128 * 2 by decide, pow_mul, b7]
      linear_combination (1 + x^3 + x^4 + x^5 + x^8 + x^10 + x^11 + x^13 + x^15 + x^17 + x^18 + x^21 + x^25) * hf + (- 1 - x - x^2 - x^3 - x^4 - 2 * x^5 - x^6 - x^7 - 2 * x^8 - x^9 - 2 * x^10 - 3 * x^11 - x^12 - 2 * x^13 - 2 * x^14 - 2 * x^15 - 3 * x^16 - x^17 - 2 * x^18 - x^19 - x^20 - x^21 - x^22 - x^23 - x^24 - x^26 - x^27 - x^28 - x^33 + x^34 - x^35 + 2 * x^36 - x^37 + x^43 - x^44 + x^47 - x^48) * h2
    have b9 : x ^ (512 : ℕ) = x + x^3 + x^5 + x^11 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17 + x^18 + x^19 + x^23 + x^24 + x^25 + x^26 := by
      rw [show (512 : ℕ) = 256 * 2 by decide, pow_mul, b8]
      linear_combination (1 + x^6 + x^7 + x^12 + x^13 + x^15 + x^16 + x^23) * hf + (x^2 - x^5 - x^6 + x^8 + x^9 + x^10 + x^12 + x^14 + x^15 + x^16 + x^19 + 2 * x^20 + 4 * x^21 + 5 * x^22 + 3 * x^23 + 2 * x^24 + 3 * x^25 + 3 * x^26 + 3 * x^27 + 3 * x^28 + 2 * x^29 + 4 * x^30 + 5 * x^31 + 3 * x^32 + 3 * x^33 + 2 * x^34 + 4 * x^35 + 2 * x^36 + 3 * x^37 + x^38 + 2 * x^39 + 2 * x^40 + 2 * x^41 + x^42 + 2 * x^44 + x^45 + x^46 + x^48) * h2
    have b10 : x ^ (1024 : ℕ) = x + x^2 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^12 + x^14 + x^16 + x^18 + x^23 + x^25 := by
      rw [show (1024 : ℕ) = 512 * 2 by decide, pow_mul, b9]
      linear_combination (x + x^2 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^12 + x^14 + x^16 + x^18 + x^23 + x^25) * hf + (- x - x^2 - x^3 - 2 * x^5 - x^6 - 3 * x^7 - 2 * x^8 - 3 * x^9 - 3 * x^10 - 3 * x^11 - 3 * x^12 - 2 * x^13 - x^14 + x^17 + x^19 + x^20 + x^22 + 2 * x^24 + 3 * x^26 + 3 * x^27 + 3 * x^28 + 3 * x^29 + 4 * x^30 + 4 * x^31 + 2 * x^32 + 2 * x^33 + 2 * x^34 + 3 * x^35 + 3 * x^36 + 4 * x^37 + 4 * x^38 + 3 * x^39 + 4 * x^40 + 3 * x^41 + 4 * x^42 + 2 * x^43 + 2 * x^44 + x^47 + x^48 + 2 * x^49 + x^50 + x^51) * h2
    have b11 : x ^ (2048 : ℕ) = x + x^2 + x^3 + x^4 + x^7 + x^8 + x^12 + x^16 + x^23 := by
      rw [show (2048 : ℕ) = 1024 * 2 by decide, pow_mul, b10]
      linear_combination (x + x^2 + x^3 + x^4 + x^7 + x^8 + x^12 + x^16 + x^23) * hf + (- x - x^2 - x^3 - 2 * x^4 - 2 * x^5 - x^6 - x^7 - x^8 + x^10 + 2 * x^11 + x^13 + 2 * x^14 + 3 * x^15 + 2 * x^16 + 3 * x^17 + 2 * x^18 + 3 * x^19 + 3 * x^20 + 2 * x^21 + 2 * x^22 + x^23 + 3 * x^24 + 2 * x^25 + 3 * x^26 + 2 * x^28 + 3 * x^30 + x^31 + 3 * x^32 + 2 * x^33 + x^34 + x^35 + 2 * x^37 + x^39 + 2 * x^41 + x^48) * h2
    have b12 : x ^ (4096 : ℕ) = x^2 + x^5 + x^8 + x^12 + x^13 + x^14 + x^17 + x^18 + x^24 + x^25 + x^26 := by
      rw [show (4096 : ℕ) = 2048 * 2 by decide, pow_mul, b11]
      linear_combination (x^4 + x^7 + x^11 + x^12 + x^15 + x^19) * hf + (x^3 + x^4 + x^5 + x^6 + x^9 + x^10 + x^11 - x^12 - x^13 - x^17 - x^18 + x^19 + x^20 - x^21 - x^22 + x^24 + x^28 - x^34 - x^38 - x^42) * h2
    have b13 : x ^ (8192 : ℕ) = x + x^4 + x^5 + x^7 + x^8 + x^9 + x^10 + x^13 + x^18 + x^23 + x^24 + x^26 := by
      rw [show (8192 : ℕ) = 4096 * 2 by decide, pow_mul, b12]
      linear_combination (x + x^2 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^14 + x^15 + x^16 + x^18 + x^19 + x^23 + x^25) * hf + (- x - x^2 - x^3 - x^4 - 2 * x^5 - 2 * x^6 - 2 * x^7 - 3 * x^8 - 3 * x^9 - 2 * x^10 - 3 * x^11 - 3 * x^12 - 2 * x^13 - x^14 - x^15 - x^16 - x^17 - 2 * x^18 - x^19 - x^20 - 2 * x^21 - x^23 - 2 * x^24 - x^25 + x^26 - x^28 - x^29 + x^30 + 2 * x^31 + x^32 + x^37 + 2 * x^38 + x^39 + x^40 + x^42 + x^43 + x^44 - x^45 - x^46 + x^49 + x^50 + x^51) * h2
    have b14 : x ^ (16384 : ℕ) = 1 + x + x^2 + x^4 + x^6 + x^7 + x^11 + x^15 + x^22 + x^24 + x^25 := by
      rw [show (16384 : ℕ) = 8192 * 2 by decide, pow_mul, b13]
      linear_combination (1 + x^2 + x^4 + x^5 + x^6 + x^7 + x^10 + x^12 + x^14 + x^15 + x^18 + x^19 + x^25) * hf + (- 1 - x - x^2 - x^3 - 2 * x^4 - x^5 - 2 * x^6 - 3 * x^7 - x^8 - x^10 - x^11 + 2 * x^14 - x^15 - x^16 + x^17 - x^20 - x^21 - x^24 - x^25 + x^27 + 2 * x^28 - x^29 + 3 * x^31 + x^32 + 2 * x^33 + x^34 + 2 * x^36 - x^38 + x^44 - x^45 + x^47 + x^49 + x^50) * h2
    have b15 : x ^ (32768 : ℕ) = 1 + x^3 + x^5 + x^7 + x^8 + x^10 + x^12 + x^15 + x^16 + x^17 + x^19 + x^20 + x^21 + x^23 + x^24 + x^25 := by
      rw [show (32768 : ℕ) = 16384 * 2 by decide, pow_mul, b14]
      linear_combination (x^2 + x^6 + x^7 + x^8 + x^9 + x^10 + x^11 + x^14 + x^15 + x^16 + x^19 + x^21 + x^23) * hf + (x + x^2 + x^4 + x^6 - x^9 - 2 * x^10 - x^11 - 2 * x^12 - x^13 - 2 * x^14 - x^15 - 2 * x^16 - x^17 - x^18 - 2 * x^19 - 3 * x^20 - 2 * x^21 - x^23 - x^25 + 2 * x^26 - x^27 + x^28 + x^31 - 2 * x^34 - x^38 + x^40 - x^41 - x^42 - x^43 + x^47 + x^49) * h2
    have b16 : x ^ (65536 : ℕ) = 1 + x^6 + x^7 + x^8 + x^10 + x^12 + x^13 + x^16 + x^17 + x^22 + x^24 + x^25 + x^26 := by
      rw [show (65536 : ℕ) = 32768 * 2 by decide, pow_mul, b15]
      linear_combination (x^7 + x^9 + x^12 + x^14 + x^15 + x^16 + x^17 + x^21 + x^23) * hf + (x^3 + x^5 + x^8 - x^9 + x^10 - x^14 + 2 * x^15 - x^16 - x^18 + x^19 + 2 * x^20 + 2 * x^22 + 2 * x^23 + 4 * x^24 + 2 * x^25 + 2 * x^26 + 3 * x^27 + 4 * x^28 + 3 * x^29 + 3 * x^30 + 5 * x^31 + 3 * x^32 + 4 * x^33 + x^34 + 3 * x^35 + 3 * x^36 + 2 * x^37 + 2 * x^38 + 2 * x^39 + 4 * x^40 + 2 * x^41 + 2 * x^42 + x^43 + 2 * x^44 + 2 * x^45 + x^46 + x^47 + x^48 + x^49) * h2
    have b17 : x ^ (131072 : ℕ) = 1 + x^2 + x^6 + x^8 + x^9 + x^12 + x^13 + x^16 + x^18 + x^21 + x^22 + x^23 + x^24 + x^25 := by
      rw [show (131072 : ℕ) = 65536 * 2 by decide, pow_mul, b16]
      linear_combination (x^2 + x^3 + x^6 + x^7 + x^8 + x^9 + x^13 + x^14 + x^15 + x^16 + x^17 + x^18 + x^19 + x^23 + x^25) * hf + (- x^2 - x^3 - x^4 - x^5 - x^6 - x^7 - 2 * x^8 - 3 * x^9 - x^10 - 2 * x^11 - x^12 - x^13 - x^14 - x^15 - x^17 - 2 * x^18 - 2 * x^19 - x^20 - 2 * x^21 + x^24 - x^27 + x^30 + x^31 + 4 * x^32 + 2 * x^33 + 2 * x^34 + x^35 + x^37 + 2 * x^38 + x^39 + x^41 + x^42 - x^45 + x^47 + x^48 + x^49 + x^50 + x^51) * h2
    have b18 : x ^ (262144 : ℕ) = x + x^2 + x^3 + x^4 + x^5 + x^10 + x^19 + x^22 + x^26 := by
      rw [show (262144 : ℕ) = 131072 * 2 by decide, pow_mul, b17]
      linear_combination (1 + x^4 + x^5 + x^6 + x^7 + x^10 + x^11 + x^12 + x^14 + x^15 + x^16 + x^21 + x^23) * hf + (- x - x^3 - x^4 - 2 * x^5 - x^6 - 2 * x^7 - x^9 - 2 * x^10 - 2 * x^11 - x^12 - x^13 - x^15 - 2 * x^16 - 2 * x^17 + x^18 - x^19 + x^21 + x^22 + 3 * x^24 + 2 * x^25 + x^28 + 2 * x^29 + 3 * x^30 + 3 * x^31 + x^32 + 2 * x^33 + 2 * x^34 + x^35 + 2 * x^36 + 2 * x^37 + x^38 + x^39 + 2 * x^40 + x^41 + x^42 + x^43 + x^44 + 2 * x^45 + 2 * x^46 + 2 * x^47 + x^48 + x^49) * h2
    have hmul : (x + x^2 + x^3 + x^4 + x^5 + x^10 + x^19 + x^22 + x^26) * (x + x^3 + x^5 + x^11 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17 + x^18 + x^19 + x^23 + x^24 + x^25 + x^26) = 1 + x + x^2 + x^3 + x^4 + x^5 + x^10 + x^19 + x^22 + x^26 := by
      linear_combination (1 + x^2 + x^4 + x^10 + x^11 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17 + x^18 + x^22 + x^23 + x^24 + x^25) * hf + (- 1 - x - x^2 - x^3 - x^4 - x^5 - x^10 - x^11 - x^12 - x^13 - x^14 - x^15 - x^16 - x^17 - x^18 - x^19 - x^22 - x^23 - x^24 - x^25 - x^26) * h2
    have hlast : x ^ (262657 : ℕ) = 1 := by
      rw [show (262657 : ℕ) = 262144 + 512 + 1 by decide, pow_add, pow_add, b18, b9, hmul, pow_one]
      linear_combination (1) * hf + (- 1) * h2
    simp only [map_add, map_one, map_pow, AdjoinRoot.mk_X]
    change 1 + x ^ (262657 : ℕ) = 0
    rw [hlast]
    simpa only [one_add_one_eq_two] using h2

  ·
    have b0 : (1+x) ^ (1 : ℕ) = 1 + x := by simp
    have b1 : (1+x) ^ (2 : ℕ) = 1 + x^2 := by
      linear_combination (0) * hf + (x) * h2
    have b2 : (1+x) ^ (4 : ℕ) = 1 + x^4 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, b1]
      linear_combination (0) * hf + (x^2) * h2
    have b3 : (1+x) ^ (8 : ℕ) = 1 + x^8 := by
      rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, b2]
      linear_combination (0) * hf + (x^4) * h2
    have b4 : (1+x) ^ (16 : ℕ) = 1 + x^16 := by
      rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul, b3]
      linear_combination (0) * hf + (x^8) * h2
    have b5 : (1+x) ^ (32 : ℕ) = 1 + x + x^2 + x^3 + x^4 + x^8 + x^9 + x^10 + x^11 + x^12 + x^16 + x^21 + x^24 + x^25 := by
      rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul, b4]
      linear_combination (x + x^5) * hf + (- x - x^2 - x^3 - x^4 - x^5 - x^6 - x^7 - x^8 - x^9 - x^10 - x^11 - x^12 - x^21 - x^24 - x^25 - x^28) * h2
    have b6 : (1+x) ^ (64 : ℕ) = x + x^4 + x^8 + x^10 + x^12 + x^13 + x^14 + x^17 + x^18 + x^19 + x^22 + x^24 := by
      rw [show (64 : ℕ) = 32 * 2 by decide, pow_mul, b5]
      linear_combination (1 + x^3 + x^6 + x^13 + x^14 + x^16 + x^17 + x^19 + x^21 + x^23) * hf + (x^2 + x^3 + x^4 + x^5 + x^9 + 2 * x^10 + 3 * x^11 + 4 * x^12 + 3 * x^13 + x^14 + x^15 + x^16 - x^17 + x^20 + x^21 - x^23 + x^24 + 2 * x^25 + x^26 + x^27 + 2 * x^28 + x^29 + x^31 + 2 * x^32 + 2 * x^33 + x^34 + 2 * x^35 + x^36 + x^37 - x^39 - x^43 - x^44 + x^45 + x^49) * h2
    have b7 : (1+x) ^ (128 : ℕ) = 1 + x^2 + x^4 + x^5 + x^10 + x^15 + x^17 + x^19 + x^21 + x^26 := by
      rw [show (128 : ℕ) = 64 * 2 by decide, pow_mul, b6]
      linear_combination (1 + x + x^4 + x^6 + x^7 + x^9 + x^10 + x^11 + x^14 + x^21) * hf + (- 1 - x - x^2 - x^3 - 2 * x^4 - x^5 - 2 * x^6 - 2 * x^7 - x^8 - x^9 - 3 * x^10 - 2 * x^11 - 2 * x^12 - x^13 - 2 * x^15 - x^17 + 2 * x^18 + x^20 + 2 * x^22 + 2 * x^23 + 2 * x^25 + 2 * x^26 + x^27 + 2 * x^28 + x^29 + 2 * x^30 + 2 * x^31 + 3 * x^32 + x^34 + 2 * x^35 + 3 * x^36 + x^37 + x^38 + x^39 + x^40 + x^41 + x^42 + x^43 + x^46) * h2
    have b8 : (1+x) ^ (256 : ℕ) = x + x^2 + x^7 + x^8 + x^10 + x^11 + x^12 + x^14 + x^15 + x^16 + x^19 + x^20 + x^21 + x^23 + x^25 := by
      rw [show (256 : ℕ) = 128 * 2 by decide, pow_mul, b7]
      linear_combination (1 + x^3 + x^4 + x^5 + x^8 + x^10 + x^11 + x^13 + x^15 + x^17 + x^18 + x^21 + x^25) * hf + (- x - x^3 - x^5 - x^6 - x^7 - 2 * x^8 - x^9 - x^10 - 3 * x^11 - x^12 - 2 * x^13 - 2 * x^14 - x^15 - 3 * x^16 - 2 * x^18 - x^20 - x^22 - x^23 - x^24 - x^27 - x^28 - x^33 + x^34 - x^35 + 2 * x^36 - x^37 + x^43 - x^44 + x^47 - x^48) * h2
    have b9 : (1+x) ^ (512 : ℕ) = 1 + x + x^3 + x^5 + x^11 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17 + x^18 + x^19 + x^23 + x^24 + x^25 + x^26 := by
      rw [show (512 : ℕ) = 256 * 2 by decide, pow_mul, b8]
      linear_combination (1 + x^6 + x^7 + x^12 + x^13 + x^15 + x^16 + x^23) * hf + (- 1 - x - x^5 - x^6 - x^7 + x^9 - x^11 + x^20 + 3 * x^21 + 5 * x^22 + 2 * x^23 + 2 * x^24 + 2 * x^25 + 3 * x^26 + 3 * x^27 + 3 * x^28 + 2 * x^29 + 4 * x^30 + 5 * x^31 + 3 * x^32 + 3 * x^33 + 2 * x^34 + 4 * x^35 + 2 * x^36 + 3 * x^37 + x^38 + 2 * x^39 + 2 * x^40 + 2 * x^41 + x^42 + 2 * x^44 + x^45 + x^46 + x^48) * h2
    have b10 : (1+x) ^ (1024 : ℕ) = 1 + x + x^2 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^12 + x^14 + x^16 + x^18 + x^23 + x^25 := by
      rw [show (1024 : ℕ) = 512 * 2 by decide, pow_mul, b9]
      linear_combination (x + x^2 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^12 + x^14 + x^16 + x^18 + x^23 + x^25) * hf + (- x^2 - x^5 - x^6 - 3 * x^7 - 2 * x^8 - 3 * x^9 - 3 * x^10 - 2 * x^11 - 2 * x^12 - x^13 + x^15 + x^16 + 2 * x^17 + x^18 + 2 * x^19 + x^20 + x^22 + x^23 + 3 * x^24 + x^25 + 4 * x^26 + 3 * x^27 + 3 * x^28 + 3 * x^29 + 4 * x^30 + 4 * x^31 + 2 * x^32 + 2 * x^33 + 2 * x^34 + 3 * x^35 + 3 * x^36 + 4 * x^37 + 4 * x^38 + 3 * x^39 + 4 * x^40 + 3 * x^41 + 4 * x^42 + 2 * x^43 + 2 * x^44 + x^47 + x^48 + 2 * x^49 + x^50 + x^51) * h2
    have b11 : (1+x) ^ (2048 : ℕ) = 1 + x + x^2 + x^3 + x^4 + x^7 + x^8 + x^12 + x^16 + x^23 := by
      rw [show (2048 : ℕ) = 1024 * 2 by decide, pow_mul, b10]
      linear_combination (x + x^2 + x^3 + x^4 + x^7 + x^8 + x^12 + x^16 + x^23) * hf + (- x^3 - 2 * x^4 - x^5 + x^9 + 2 * x^10 + 2 * x^11 + x^12 + x^13 + 3 * x^14 + 3 * x^15 + 3 * x^16 + 3 * x^17 + 3 * x^18 + 3 * x^19 + 3 * x^20 + 2 * x^21 + 2 * x^22 + 2 * x^23 + 3 * x^24 + 3 * x^25 + 3 * x^26 + 2 * x^28 + 3 * x^30 + x^31 + 3 * x^32 + 2 * x^33 + x^34 + x^35 + 2 * x^37 + x^39 + 2 * x^41 + x^48) * h2
    have b12 : (1+x) ^ (4096 : ℕ) = 1 + x^2 + x^5 + x^8 + x^12 + x^13 + x^14 + x^17 + x^18 + x^24 + x^25 + x^26 := by
      rw [show (4096 : ℕ) = 2048 * 2 by decide, pow_mul, b11]
      linear_combination (x^4 + x^7 + x^11 + x^12 + x^15 + x^19) * hf + (x + x^2 + 2 * x^3 + 2 * x^4 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^11 - x^13 + x^16 - x^17 - x^18 + x^19 + x^20 - x^21 - x^22 + x^23 + x^24 + x^28 - x^34 - x^38 - x^42) * h2
    have b13 : (1+x) ^ (8192 : ℕ) = 1 + x + x^4 + x^5 + x^7 + x^8 + x^9 + x^10 + x^13 + x^18 + x^23 + x^24 + x^26 := by
      rw [show (8192 : ℕ) = 4096 * 2 by decide, pow_mul, b12]
      linear_combination (x + x^2 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^14 + x^15 + x^16 + x^18 + x^19 + x^23 + x^25) * hf + (- x - x^3 - x^4 - x^5 - 2 * x^6 - 2 * x^7 - 2 * x^8 - 3 * x^9 - 2 * x^10 - 3 * x^11 - 2 * x^12 - x^13 - x^15 - x^16 - x^18 - x^19 - x^20 - 2 * x^21 - x^23 - x^24 + 2 * x^26 - x^28 - x^29 + x^30 + 2 * x^31 + x^32 + x^37 + 2 * x^38 + x^39 + x^40 + x^42 + x^43 + x^44 - x^45 - x^46 + x^49 + x^50 + x^51) * h2
    have b14 : (1+x) ^ (16384 : ℕ) = x + x^2 + x^4 + x^6 + x^7 + x^11 + x^15 + x^22 + x^24 + x^25 := by
      rw [show (16384 : ℕ) = 8192 * 2 by decide, pow_mul, b13]
      linear_combination (1 + x^2 + x^4 + x^5 + x^6 + x^7 + x^10 + x^12 + x^14 + x^15 + x^18 + x^19 + x^25) * hf + (- x^2 - x^3 - x^4 - 2 * x^6 - 2 * x^7 + x^9 - x^11 + x^13 + 2 * x^14 - x^15 - x^16 + x^17 + x^18 - x^20 - x^21 + x^23 - x^25 + x^26 + x^27 + 2 * x^28 - x^29 + 3 * x^31 + x^32 + 2 * x^33 + x^34 + 2 * x^36 - x^38 + x^44 - x^45 + x^47 + x^49 + x^50) * h2
    have b15 : (1+x) ^ (32768 : ℕ) = x^3 + x^5 + x^7 + x^8 + x^10 + x^12 + x^15 + x^16 + x^17 + x^19 + x^20 + x^21 + x^23 + x^24 + x^25 := by
      rw [show (32768 : ℕ) = 16384 * 2 by decide, pow_mul, b14]
      linear_combination (x^2 + x^6 + x^7 + x^8 + x^9 + x^10 + x^11 + x^14 + x^15 + x^16 + x^19 + x^21 + x^23) * hf + (- x^7 - x^9 - 2 * x^10 - 2 * x^11 - 2 * x^12 - x^13 - 2 * x^14 - 2 * x^15 - 2 * x^16 - x^17 - x^18 - 2 * x^19 - 3 * x^20 - 2 * x^21 - x^22 - x^23 - x^24 - 2 * x^25 + 2 * x^26 - x^27 + x^28 + x^31 - 2 * x^34 - x^38 + x^40 - x^41 - x^42 - x^43 + x^47 + x^49) * h2
    have b16 : (1+x) ^ (65536 : ℕ) = x^6 + x^7 + x^8 + x^10 + x^12 + x^13 + x^16 + x^17 + x^22 + x^24 + x^25 + x^26 := by
      rw [show (65536 : ℕ) = 32768 * 2 by decide, pow_mul, b15]
      linear_combination (x^7 + x^9 + x^12 + x^14 + x^15 + x^16 + x^17 + x^21 + x^23) * hf + (- x^7 - x^9 - x^12 - x^14 + x^15 - 2 * x^16 - x^17 - x^18 + x^20 - x^21 + 2 * x^22 + x^23 + 3 * x^24 + x^25 + 2 * x^26 + 3 * x^27 + 4 * x^28 + 3 * x^29 + 3 * x^30 + 5 * x^31 + 3 * x^32 + 4 * x^33 + x^34 + 3 * x^35 + 3 * x^36 + 2 * x^37 + 2 * x^38 + 2 * x^39 + 4 * x^40 + 2 * x^41 + 2 * x^42 + x^43 + 2 * x^44 + 2 * x^45 + x^46 + x^47 + x^48 + x^49) * h2
    have b17 : (1+x) ^ (131072 : ℕ) = x^2 + x^6 + x^8 + x^9 + x^12 + x^13 + x^16 + x^18 + x^21 + x^22 + x^23 + x^24 + x^25 := by
      rw [show (131072 : ℕ) = 65536 * 2 by decide, pow_mul, b16]
      linear_combination (x^2 + x^3 + x^6 + x^7 + x^8 + x^9 + x^13 + x^14 + x^15 + x^16 + x^17 + x^18 + x^19 + x^23 + x^25) * hf + (- x^2 - x^3 - x^4 - x^5 - 2 * x^6 - 2 * x^7 - 3 * x^8 - 3 * x^9 - 2 * x^10 - 2 * x^11 - 2 * x^12 - 2 * x^13 - x^14 - x^15 - x^16 - 2 * x^17 - 2 * x^18 - 2 * x^19 - x^20 - 2 * x^21 - x^22 - x^25 - x^26 - x^27 + x^30 + x^31 + 4 * x^32 + 2 * x^33 + 2 * x^34 + x^35 + x^37 + 2 * x^38 + x^39 + x^41 + x^42 - x^45 + x^47 + x^48 + x^49 + x^50 + x^51) * h2
    have b18 : (1+x) ^ (262144 : ℕ) = 1 + x + x^2 + x^3 + x^4 + x^5 + x^10 + x^19 + x^22 + x^26 := by
      rw [show (262144 : ℕ) = 131072 * 2 by decide, pow_mul, b17]
      linear_combination (1 + x^4 + x^5 + x^6 + x^7 + x^10 + x^11 + x^12 + x^14 + x^15 + x^16 + x^21 + x^23) * hf + (- 1 - x - x^2 - x^3 - x^4 - 2 * x^5 - 2 * x^6 - 2 * x^7 - x^8 - 2 * x^9 - 2 * x^10 - 2 * x^11 - 2 * x^12 - 2 * x^13 - x^15 - 3 * x^16 - 2 * x^17 - x^19 - x^23 + 2 * x^24 + x^25 + x^28 + 2 * x^29 + 3 * x^30 + 3 * x^31 + x^32 + 2 * x^33 + 2 * x^34 + x^35 + 2 * x^36 + 2 * x^37 + x^38 + x^39 + 2 * x^40 + x^41 + x^42 + x^43 + x^44 + 2 * x^45 + 2 * x^46 + 2 * x^47 + x^48 + x^49) * h2
    have hmul : (1 + x + x^2 + x^3 + x^4 + x^5 + x^10 + x^19 + x^22 + x^26) * (1 + x + x^3 + x^5 + x^11 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17 + x^18 + x^19 + x^23 + x^24 + x^25 + x^26) = x + x^3 + x^5 + x^11 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17 + x^18 + x^19 + x^23 + x^24 + x^25 + x^26 := by
      linear_combination (1 + x^2 + x^4 + x^10 + x^11 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17 + x^18 + x^22 + x^23 + x^24 + x^25) * hf + (- x^11 - x^12 - x^13 - x^14 - x^15 - x^16 - x^17 - x^18 - x^23 - x^24 - x^25) * h2
    have hlast : (1+x) ^ (262657 : ℕ) = 1 := by
      rw [show (262657 : ℕ) = 262144 + 512 + 1 by decide, pow_add, pow_add, b18, b9, hmul, pow_one]
      linear_combination (1) * hf + (- 1 + x^12 + x^13 + x^14 + x^15 + x^16 + x^17 + x^18 + x^19 + x^24 + x^25 + x^26) * h2
    simp only [map_add, map_one, map_pow, AdjoinRoot.mk_X]
    change 1 + (1+x) ^ (262657 : ℕ) = 0
    rw [hlast]
    simpa only [one_add_one_eq_two] using h2

private theorem no_order_fifty_four {n : ℕ} (ht : IsTerm n) (ho : HasOrder n 54) : False := by
  have hp7 : Nat.Prime 7 := by decide
  have hp73 : Nat.Prime 73 := by decide
  have hp262657 : Nat.Prime 262657 := by norm_num
  have h3 : ¬ 3 ∣ n := proper_divisor_forbidden ht ho
    (by simpa using mersenne_hit 2 (by decide)) (e := 2) (by decide) (by decide) (by decide)
  have h7 : ¬ 7 ∣ n := proper_divisor_forbidden ht ho
    (by simpa using mersenne_hit 3 (by decide)) (e := 3) (by decide) (by decide) (by decide)
  have h73 : ¬ 73 ∣ n := proper_divisor_forbidden ht ho
    hit_73 (e := 9) (by decide) (by decide) (by decide)
  have h262657 : ¬ 262657 ∣ n := proper_divisor_forbidden ht ho
    hit_262657 (e := 27) (by decide) (by decide) (by decide)
  have hc7 := ((Nat.coprime_or_dvd_of_prime hp7 n).resolve_right h7).symm
  have hc73 := ((Nat.coprime_or_dvd_of_prime hp73 n).resolve_right h73).symm
  have hc262657 := ((Nat.coprime_or_dvd_of_prime hp262657 n).resolve_right h262657).symm
  have hc : Nat.Coprime n (7 * 73 * 262657) :=
    Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr ⟨hc7, hc73⟩, hc262657⟩
  have hd : n ∣ (7 * 73 * 262657) * (2 ^ 27 + 1) := by
    exact (show (2 : ℕ)^54 - 1 = (7 * 73 * 262657) * (2 ^ 27 + 1) by decide)
      ▸ dvd_mersenne ho
  exact h3 (three_dvd_of_unit_circle (p := 27) ht.1 (hc.dvd_of_dvd_mul_left hd))

end A261862Disproof

open OMA.S_oeis_a261862 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a261862.main) := by
  intro h
  have hm : ∀ p : ℕ, Nat.Prime (2 ^ p - 1) → 54 ≠ 2 * p := by
    intro p hp he
    have heq : p = 27 := by omega
    subst p
    have hc : 7 ∣ (2 : ℕ)^27 - 1 := by decide
    rcases (Nat.dvd_prime hp).mp hc with hf | hf <;> norm_num at hf
  obtain ⟨n, hn, ho⟩ := (h 54 (by decide) (by decide)).mpr ⟨by decide, hm⟩
  exact A261862Disproof.no_order_fifty_four hn ho
