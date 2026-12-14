import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Step oeis-a349500.R1.H2.R1.H2.R1.H3.R1.H3
-- Credit: @chinwas

/-!
# No odd harmonic `p^a q^b r^c` with `2 ≤ a ≤ b ≤ c` and `(4, 7, 24) < (a, b, c)`

Step `H3` of the reduction `oeis-a349500.R1.H2.R1.H2.R1.H3.R1`: no odd `n = p^a q^b r^c`, with
distinct primes `p, q, r` and sorted exponents in the range `(4, 7, 25) ≤ (a, b, c)` (lexicographic order),
is harmonic, that is, `σ(n) ∤ n τ(n)`.

The proof is computer-assisted and checked by the kernel (`decide +kernel`). Parts A to F are shared
by the three steps of the reduction:
* A: with `T = τ(n)` and `H = n T / σ(n)`, `σ(p^a) σ(q^b) σ(r^c) H = n T` (the context `Ctx`), `H < T`,
  and Garcia's lemma;
* B: there is no odd perfect number `p^a q^b r^c` with `a, b, c ≥ 2`, so `D = H / gcd(H, T) > 1`;
* C, C2: the roles: a prime `s ∣ D` with `s < T`, and the other two primes below `3T²` and `41T⁶`;
* D, E2: the size bound (S) and the deficit bound (D);
* E: the ℓ-adic lemmas of part G (LTE, the pin, Hensel uniqueness, root counting);
* F: the walk through the sorted exponent triples of the range in lexicographic order, which kills
  each triple by (S'), (D) or the bucket bound, except the 7953 triples of this step's data file;
* G: each of those triples is killed in every order of the roles by the ℓ-adic pin and the chase,
  with Pratt certificates for the primes it uses.

The walk runs in 20 chunks, each its own `decide +kernel`, checked one after another.
-/

/-!
# Odd harmonic `p^a q^b r^c` with `a, b, c ≥ 2`, part A: the setting

This is part A of the formalization. The lemmas are numbered as in the written proof (Lemmas 1 to 8).

* `gs x k = 1 + x + ⋯ + x ^ k`, which is `σ(x^k)` for a prime `x`, and the facts (F1);
* `harmonic_dvd3`: `IsHarmonic (p^a q^b r^c)` gives `σ_p σ_q σ_r ∣ p^a q^b r^c T`;
* `Ctx`: the setting `p^a q^b r^c T = σ_p σ_q σ_r H`, and (F3): `H < T` and `16 T < 35 H`;
* `Ctx.garcia` (Lemma 1): `H` is odd, and a prime with an odd exponent is `≡ 1 (mod 4)`;
* the reduced fraction `σ(n)/n = A/D` with `D = H / gcd(H, T)` and `A = T / gcd(H, T)`: `σ(n) D = A n`,
  `D ∣ n` and `D < T`; if `D = 1` then `σ(n) = 2n`; otherwise one of `p, q, r` divides `D`.
-/

namespace OreH3

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-! ## Geometric sums -/

/-- `gs x k = 1 + x + ⋯ + x ^ k`, in Horner form. -/
def gs (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => gs x k * x + 1

theorem gs_eq_sum (x : ℕ) : ∀ k, gs x k = ∑ i ∈ range (k + 1), x ^ i
  | 0 => by simp [gs]
  | k + 1 => by
    rw [gs, gs_eq_sum x k, Finset.sum_range_succ' _ (k + 1), Finset.sum_mul]
    simp [pow_succ]

theorem gs_geom (x : ℕ) (hx : 1 ≤ x) : ∀ k, (x - 1) * gs x k + 1 = x ^ (k + 1)
  | 0 => by
    show (x - 1) * 1 + 1 = x ^ (0 + 1)
    rw [mul_one, zero_add, pow_one]
    omega
  | k + 1 => by
    have ih := gs_geom x hx k
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    rw [Nat.add_sub_cancel] at ih ⊢
    rw [gs, pow_succ, ← ih]
    ring

theorem gs_coprime (x : ℕ) : ∀ k, Nat.Coprime (gs x k) x
  | 0 => Nat.coprime_one_left x
  | k + 1 => (Nat.coprime_mul_right_add_left 1 x (gs x k)).2 (Nat.coprime_one_left x)

theorem pow_le_gs (x : ℕ) : ∀ k, x ^ k ≤ gs x k
  | 0 => by simp [gs]
  | k + 1 => by
    have h := Nat.mul_le_mul_right x (pow_le_gs x k)
    rw [gs, pow_succ]
    omega

theorem pow_lt_gs (x k : ℕ) (hk : 1 ≤ k) : x ^ k < gs x k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := Nat.mul_le_mul_right x (pow_le_gs x j)
  rw [gs, pow_succ]
  omega

theorem gs_pos (x k : ℕ) : 0 < gs x k := by
  cases k with
  | zero => simp [gs]
  | succ k => rw [gs]; omega

theorem gs_lt_three_halves (p a : ℕ) (hp : 3 ≤ p) : 2 * gs p a < 3 * p ^ a := by
  have h := gs_geom p (by omega) a
  rw [pow_succ] at h
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 3 := ⟨p - 3, by omega⟩
  rw [show r + 3 - 1 = r + 2 by omega] at h
  by_contra hc
  have hc := not_lt.mp hc
  nlinarith [Nat.mul_le_mul_left (r + 2) hc, Nat.zero_le (r * (r + 3) ^ a)]

/-- `(x - 1) σ(x^k) < x · x^k`. -/
theorem gs_mul_lt (x k : ℕ) (hx : 1 ≤ x) : (x - 1) * gs x k < x * x ^ k := by
  have h := gs_geom x hx k
  rw [pow_succ, mul_comm (x ^ k)] at h
  omega

/-- For odd `x`, `gs x k ≡ k + 1 (mod 2)`. -/
theorem gs_mod_two {x : ℕ} (hx : x % 2 = 1) : ∀ k, gs x k % 2 = (k + 1) % 2
  | 0 => by simp [gs]
  | k + 1 => by
    have ih := gs_mod_two hx k
    have h : gs x k * x % 2 = gs x k % 2 := by rw [Nat.mul_mod, hx, mul_one, Nat.mod_mod]
    rw [gs]
    omega

/-! ## The 2-adic valuation of `σ(ℓ^e)` -/

/-- For odd `x ≥ 3` and odd `k`, `v₂(σ(x^k)) + 1 = v₂(x + 1) + v₂(k + 1)` (LTE). -/
theorem v2_gs_odd {x k : ℕ} (hx3 : 3 ≤ x) (hxo : x % 2 = 1) (hk : k % 2 = 1) :
    padicValNat 2 (gs x k) + 1 = padicValNat 2 (x + 1) + padicValNat 2 (k + 1) := by
  have h1 := padicValNat.pow_two_sub_one (x := x) (n := k + 1) (by omega) (by omega) (by omega)
    (by rw [Nat.even_iff]; omega)
  have h2 : x ^ (k + 1) - 1 = (x - 1) * gs x k := by
    have := gs_geom x (by omega) k
    omega
  rw [h2, padicValNat.mul (by omega) (gs_pos x k).ne'] at h1
  omega

/-- `v₂(e + 1) ≤ v₂(σ(x^e))`, with equality only if `e` is even or `x ≡ 1 (mod 4)`. -/
theorem v2_gs_ge {x k : ℕ} (hx3 : 3 ≤ x) (hxo : x % 2 = 1) :
    padicValNat 2 (k + 1) ≤ padicValNat 2 (gs x k) ∧
      (padicValNat 2 (gs x k) ≤ padicValNat 2 (k + 1) → k % 2 = 1 → x % 4 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have h1 : padicValNat 2 (k + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    exact ⟨by omega, fun _ h => by omega⟩
  · have h := v2_gs_odd hx3 hxo hk
    have h2 : 1 ≤ padicValNat 2 (x + 1) := one_le_padicValNat_of_dvd (by omega) (by omega)
    refine ⟨by omega, fun hle _ => ?_⟩
    by_contra hc
    have h4 : 2 ^ 2 ∣ x + 1 := by norm_num; omega
    have h5 : 2 ≤ padicValNat 2 (x + 1) := (padicValNat_dvd_iff_le (by omega)).1 h4
    omega

/-! ## (F3): the abundancy of three distinct odd primes is at most `35/16` -/

theorem key357 {x y z : ℕ} (hx : 3 ≤ x) (hy : 5 ≤ y) (hz : 7 ≤ z) :
    16 * (x * y * z) ≤ 35 * ((x - 1) * (y - 1) * (z - 1)) := by
  obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
  obtain ⟨z, rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : 2 * (x + 1) ≤ 3 * x := by omega
  have h2 : 4 * (y + 1) ≤ 5 * y := by omega
  have h3 : 6 * (z + 1) ≤ 7 * z := by omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have e1 : 2 * (x + 1) * (4 * (y + 1)) * (6 * (z + 1)) = 48 * ((x + 1) * (y + 1) * (z + 1)) := by
    ring
  have e2 : 3 * x * (5 * y) * (7 * z) = 105 * (x * y * z) := by ring
  omega

theorem key_sorted {x y z : ℕ} (hx : 3 ≤ x) (hxy : x < y) (hyz : y < z) (hxo : x % 2 = 1)
    (hyo : y % 2 = 1) (hzo : z % 2 = 1) : 16 * (x * y * z) ≤ 35 * ((x - 1) * (y - 1) * (z - 1)) :=
  key357 hx (by omega) (by omega)

/-- For three distinct odd numbers `≥ 3`, `16 x y z ≤ 35 (x - 1)(y - 1)(z - 1)`. -/
theorem key_odd3 {x y z : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z) (hxo : x % 2 = 1)
    (hyo : y % 2 = 1) (hzo : z % 2 = 1) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    16 * (x * y * z) ≤ 35 * ((x - 1) * (y - 1) * (z - 1)) := by
  rcases Nat.lt_or_gt_of_ne hxy with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hyz with h3 | h3
  · exact key_sorted hx h1 h3 hxo hyo hzo
  · have h := key_sorted hx h2 h3 hxo hzo hyo
    calc 16 * (x * y * z) = 16 * (x * z * y) := by ac_rfl
      _ ≤ 35 * ((x - 1) * (z - 1) * (y - 1)) := h
      _ = 35 * ((x - 1) * (y - 1) * (z - 1)) := by ac_rfl
  · omega
  · have h := key_sorted hz h2 h1 hzo hxo hyo
    calc 16 * (x * y * z) = 16 * (z * x * y) := by ac_rfl
      _ ≤ 35 * ((z - 1) * (x - 1) * (y - 1)) := h
      _ = 35 * ((x - 1) * (y - 1) * (z - 1)) := by ac_rfl
  · have h := key_sorted hy h1 h2 hyo hxo hzo
    calc 16 * (x * y * z) = 16 * (y * x * z) := by ac_rfl
      _ ≤ 35 * ((y - 1) * (x - 1) * (z - 1)) := h
      _ = 35 * ((x - 1) * (y - 1) * (z - 1)) := by ac_rfl
  · omega
  · have h := key_sorted hy h3 h2 hyo hzo hxo
    calc 16 * (x * y * z) = 16 * (y * z * x) := by ac_rfl
      _ ≤ 35 * ((y - 1) * (z - 1) * (x - 1)) := h
      _ = 35 * ((x - 1) * (y - 1) * (z - 1)) := by ac_rfl
  · have h := key_sorted hz h3 h1 hzo hyo hxo
    calc 16 * (x * y * z) = 16 * (z * y * x) := by ac_rfl
      _ ≤ 35 * ((z - 1) * (y - 1) * (x - 1)) := h
      _ = 35 * ((x - 1) * (y - 1) * (z - 1)) := by ac_rfl

/-- The product step behind (F3), with all quantities abstract. -/
theorem f3_abstract {x y z x' y' z' X Y Z g1 g2 g3 : ℕ} (h1 : x * g1 < x' * X)
    (h2 : y * g2 < y' * Y) (h3 : z * g3 < z' * Z)
    (hk : 16 * (x' * y' * z') ≤ 35 * (x * y * z)) :
    16 * (g1 * g2 * g3) < 35 * (X * Y * Z) := by
  have h123 := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h1 h2) h3
  have e1 : x * g1 * (y * g2) * (z * g3) = (x * y * z) * (g1 * g2 * g3) := by ring
  have e2 : x' * X * (y' * Y) * (z' * Z) = (x' * y' * z') * (X * Y * Z) := by ring
  rw [e1, e2] at h123
  have h4 : (x * y * z) * (16 * (g1 * g2 * g3)) < (x * y * z) * (35 * (X * Y * Z)) := by
    calc (x * y * z) * (16 * (g1 * g2 * g3)) = 16 * ((x * y * z) * (g1 * g2 * g3)) := by ring
      _ < 16 * ((x' * y' * z') * (X * Y * Z)) := by omega
      _ = (16 * (x' * y' * z')) * (X * Y * Z) := by ring
      _ ≤ (35 * (x * y * z)) * (X * Y * Z) := Nat.mul_le_mul_right _ hk
      _ = (x * y * z) * (35 * (X * Y * Z)) := by ring
  exact Nat.lt_of_mul_lt_mul_left h4

/-! ## From `IsHarmonic` to the setting -/

theorem harmonic_dvd3 {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hn : OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r ^ c)) :
    gs p a * gs q b * gs r c ∣ p ^ a * q ^ b * r ^ c * ((a + 1) * (b + 1) * (c + 1)) := by
  have hdvd : σ 1 (p ^ a * q ^ b * r ^ c) ∣ p ^ a * q ^ b * r ^ c * σ 0 (p ^ a * q ^ b * r ^ c) := by
    have h' := hn.2
    rwa [← sigma_one_apply, ← sigma_zero_apply] at h'
  have c1 : Nat.Coprime (p ^ a) (q ^ b) := Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).2 hpq)
  have c2 : Nat.Coprime (p ^ a * q ^ b) (r ^ c) :=
    Nat.Coprime.mul_left (Nat.Coprime.pow a c ((Nat.coprime_primes hp hr).2 hpr))
      (Nat.Coprime.pow b c ((Nat.coprime_primes hq hr).2 hqr))
  rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hr,
    ← gs_eq_sum, ← gs_eq_sum, ← gs_eq_sum, sigma_zero_apply_prime_pow hp,
    sigma_zero_apply_prime_pow hq, sigma_zero_apply_prime_pow hr] at hdvd
  exact hdvd

/-! ## The setting -/

/-- `n = p^a q^b r^c` (odd, distinct primes, `a, b, c ≥ 2`) with `n T = σ_p σ_q σ_r H`. -/
structure Ctx (p q r a b c T H : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  hpq : p ≠ q
  hpr : p ≠ r
  hqr : q ≠ r
  hpo : p % 2 = 1
  hqo : q % 2 = 1
  hro : r % 2 = 1
  ha : 2 ≤ a
  hb : 2 ≤ b
  hc : 2 ≤ c
  hT : T = (a + 1) * (b + 1) * (c + 1)
  hN : p ^ a * q ^ b * r ^ c * T = gs p a * gs q b * gs r c * H

theorem ctx_of_harmonic {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hodd : Odd (p ^ a * q ^ b * r ^ c))
    (hn : OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r ^ c)) :
    ∃ H, Ctx p q r a b c ((a + 1) * (b + 1) * (c + 1)) H := by
  obtain ⟨H, hH⟩ := harmonic_dvd3 hp hq hr hpq hpr hqr hn
  have hpo : p % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat (((dvd_pow_self p (by omega)).mul_right (q ^ b)).mul_right (r ^ c)))
  have hqo : q % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat (((dvd_pow_self q (by omega)).mul_left (p ^ a)).mul_right (r ^ c)))
  have hro : r % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat ((dvd_pow_self r (by omega)).mul_left (p ^ a * q ^ b)))
  exact ⟨H, ⟨hp, hq, hr, hpq, hpr, hqr, hpo, hqo, hro, ha, hb, hc, rfl, hH⟩⟩

namespace Ctx

variable {p q r a b c T H : ℕ} (t : Ctx p q r a b c T H)
include t

theorem p3 : 3 ≤ p := by have := t.hp.two_le; have := t.hpo; omega
theorem q3 : 3 ≤ q := by have := t.hq.two_le; have := t.hqo; omega
theorem r3 : 3 ≤ r := by have := t.hr.two_le; have := t.hro; omega

theorem T27 : 27 ≤ T := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul (show 3 ≤ a + 1 by have := t.ha; omega)
    (show 3 ≤ b + 1 by have := t.hb; omega)) (show 3 ≤ c + 1 by have := t.hc; omega)
  rw [t.hT]
  omega

theorem Tpos : 0 < T := by have := t.T27; omega

theorem npos : 0 < p ^ a * q ^ b * r ^ c :=
  Nat.mul_pos (Nat.mul_pos (pow_pos t.hp.pos a) (pow_pos t.hq.pos b)) (pow_pos t.hr.pos c)

theorem nodd : p ^ a * q ^ b * r ^ c % 2 = 1 :=
  Nat.odd_iff.1 (((Nat.odd_iff.2 t.hpo).pow.mul (Nat.odd_iff.2 t.hqo).pow).mul
    (Nat.odd_iff.2 t.hro).pow)

theorem sig_gt : p ^ a * q ^ b * r ^ c < gs p a * gs q b * gs r c :=
  Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (pow_lt_gs p a (by have := t.ha; omega))
    (pow_lt_gs q b (by have := t.hb; omega))) (pow_lt_gs r c (by have := t.hc; omega))

theorem Hpos : 0 < H := by
  rcases Nat.eq_zero_or_pos H with h0 | h0
  · have h := Nat.mul_pos t.npos t.Tpos
    rw [t.hN, h0, mul_zero] at h
    exact absurd h (lt_irrefl 0)
  · exact h0

theorem HT : H < T := by
  have h1 := t.sig_gt
  by_contra hc
  have h2 : gs p a * gs q b * gs r c * T ≤ gs p a * gs q b * gs r c * H :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : p ^ a * q ^ b * r ^ c * T < gs p a * gs q b * gs r c * T :=
    Nat.mul_lt_mul_of_pos_right h1 t.Tpos
  have := t.hN
  omega

/-- (F3), first half: `16 σ(n) < 35 n`. -/
theorem sig_lt : 16 * (gs p a * gs q b * gs r c) < 35 * (p ^ a * q ^ b * r ^ c) :=
  f3_abstract (gs_mul_lt p a (by have := t.p3; omega)) (gs_mul_lt q b (by have := t.q3; omega))
    (gs_mul_lt r c (by have := t.r3; omega))
    (key_odd3 t.p3 t.q3 t.r3 t.hpo t.hqo t.hro t.hpq t.hpr t.hqr)

/-- (F3): `16 T < 35 H`. -/
theorem H35 : 16 * T < 35 * H := by
  have h := t.sig_lt
  have h2 : (p ^ a * q ^ b * r ^ c) * (16 * T) < (p ^ a * q ^ b * r ^ c) * (35 * H) := by
    calc (p ^ a * q ^ b * r ^ c) * (16 * T) = 16 * (p ^ a * q ^ b * r ^ c * T) := by ring
      _ = 16 * (gs p a * gs q b * gs r c * H) := by rw [t.hN]
      _ = (16 * (gs p a * gs q b * gs r c)) * H := by ring
      _ < (35 * (p ^ a * q ^ b * r ^ c)) * H := Nat.mul_lt_mul_of_pos_right h t.Hpos
      _ = (p ^ a * q ^ b * r ^ c) * (35 * H) := by ring
  exact Nat.lt_of_mul_lt_mul_left h2

/-- Lemma 1 (Garcia): `H` is odd, and an odd exponent sits on a prime `≡ 1 (mod 4)`. -/
theorem garcia : H % 2 = 1 ∧ (a % 2 = 1 → p % 4 = 1) ∧ (b % 2 = 1 → q % 4 = 1) ∧
    (c % 2 = 1 → r % 4 = 1) := by
  have hv1 : padicValNat 2 (p ^ a * q ^ b * r ^ c) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by have := t.nodd; omega)
  have hvT : padicValNat 2 T =
      padicValNat 2 (a + 1) + padicValNat 2 (b + 1) + padicValNat 2 (c + 1) := by
    rw [t.hT, padicValNat.mul (by positivity) (by omega), padicValNat.mul (by omega) (by omega)]
  have hL : padicValNat 2 (p ^ a * q ^ b * r ^ c * T) = padicValNat 2 T := by
    rw [padicValNat.mul t.npos.ne' t.Tpos.ne', hv1, zero_add]
  have hR : padicValNat 2 (gs p a * gs q b * gs r c * H) = padicValNat 2 (gs p a) +
      padicValNat 2 (gs q b) + padicValNat 2 (gs r c) + padicValNat 2 H := by
    rw [padicValNat.mul (Nat.mul_pos (Nat.mul_pos (gs_pos p a) (gs_pos q b)) (gs_pos r c)).ne'
      t.Hpos.ne', padicValNat.mul (Nat.mul_pos (gs_pos p a) (gs_pos q b)).ne' (gs_pos r c).ne',
      padicValNat.mul (gs_pos p a).ne' (gs_pos q b).ne']
  rw [t.hN] at hL
  obtain ⟨p1, p2⟩ := v2_gs_ge (k := a) t.p3 t.hpo
  obtain ⟨q1, q2⟩ := v2_gs_ge (k := b) t.q3 t.hqo
  obtain ⟨r1, r2⟩ := v2_gs_ge (k := c) t.r3 t.hro
  have hH0 : padicValNat 2 H = 0 := by omega
  refine ⟨?_, fun h => p2 (by omega) h, fun h => q2 (by omega) h, fun h => r2 (by omega) h⟩
  rcases padicValNat.eq_zero_iff.1 hH0 with h | h | h
  · omega
  · exact absurd h t.Hpos.ne'
  · omega

/-! ## The reduced fraction `σ(n)/n = A/D` -/

theorem gpos : 0 < Nat.gcd H T := Nat.gcd_pos_of_pos_left T t.Hpos

/-- `σ(n) D = n A`, where `D = H / gcd(H, T)` and `A = T / gcd(H, T)`. -/
theorem DA_eq : gs p a * gs q b * gs r c * (H / Nat.gcd H T) =
    p ^ a * q ^ b * r ^ c * (T / Nat.gcd H T) := by
  have hg := t.gpos
  have h := t.hN
  obtain ⟨D, hD⟩ := Nat.gcd_dvd_left H T
  obtain ⟨A, hA⟩ := Nat.gcd_dvd_right H T
  set g := Nat.gcd H T with hg_def
  have eD : H / g = D := by rw [hD, Nat.mul_div_cancel_left D hg]
  have eA : T / g = A := by rw [hA, Nat.mul_div_cancel_left A hg]
  rw [eD, eA]
  rw [hD, hA] at h
  apply Nat.eq_of_mul_eq_mul_left hg
  calc g * (gs p a * gs q b * gs r c * D) = gs p a * gs q b * gs r c * (g * D) := by ring
    _ = p ^ a * q ^ b * r ^ c * (g * A) := h.symm
    _ = g * (p ^ a * q ^ b * r ^ c * A) := by ring

theorem D_cop_A : Nat.Coprime (H / Nat.gcd H T) (T / Nat.gcd H T) :=
  Nat.coprime_div_gcd_div_gcd t.gpos

theorem D_dvd_n : H / Nat.gcd H T ∣ p ^ a * q ^ b * r ^ c := by
  refine t.D_cop_A.dvd_of_dvd_mul_right ⟨gs p a * gs q b * gs r c, ?_⟩
  rw [← t.DA_eq]
  ring

omit t in
theorem A_dvd_T : T / Nat.gcd H T ∣ T := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right H T)

theorem D_lt_T : H / Nat.gcd H T < T := lt_of_le_of_lt (Nat.div_le_self H _) t.HT

/-- If `D = 1`, then `σ(n) = 2n`: `n` is an odd perfect number. -/
theorem opn_of_D1 (h1 : H / Nat.gcd H T = 1) :
    gs p a * gs q b * gs r c = 2 * (p ^ a * q ^ b * r ^ c) := by
  have h := t.DA_eq
  rw [h1, mul_one] at h
  have hlt := t.sig_lt
  have hgt := t.sig_gt
  have hn := t.npos
  rw [h] at hlt hgt ⊢
  have hA1 : 2 ≤ T / Nat.gcd H T := by
    by_contra hc
    have : p ^ a * q ^ b * r ^ c * (T / Nat.gcd H T) ≤ p ^ a * q ^ b * r ^ c * 1 :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hA2 : T / Nat.gcd H T ≤ 2 := by
    by_contra hc
    have : p ^ a * q ^ b * r ^ c * 3 ≤ p ^ a * q ^ b * r ^ c * (T / Nat.gcd H T) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  rw [show T / Nat.gcd H T = 2 by omega]
  ring

/-- If `D ≠ 1`, one of the primes divides `D`. -/
theorem exists_s (hD : H / Nat.gcd H T ≠ 1) :
    p ∣ H / Nat.gcd H T ∨ q ∣ H / Nat.gcd H T ∨ r ∣ H / Nat.gcd H T := by
  obtain ⟨s, hs, hsD⟩ := Nat.exists_prime_and_dvd hD
  have hsn : s ∣ p ^ a * q ^ b * r ^ c := hsD.trans t.D_dvd_n
  rcases (Nat.Prime.dvd_mul hs).1 hsn with h1 | h1
  · rcases (Nat.Prime.dvd_mul hs).1 h1 with h2 | h2
    · have e := (Nat.prime_dvd_prime_iff_eq hs t.hp).1 (hs.dvd_of_dvd_pow h2)
      left
      rw [← e]
      exact hsD
    · have e := (Nat.prime_dvd_prime_iff_eq hs t.hq).1 (hs.dvd_of_dvd_pow h2)
      right
      left
      rw [← e]
      exact hsD
  · have e := (Nat.prime_dvd_prime_iff_eq hs t.hr).1 (hs.dvd_of_dvd_pow h1)
    right
    right
    rw [← e]
    exact hsD

end Ctx

end OreH3

/-!
# Part B: no odd perfect number `p^a q^b r^c` with `a, b, c ≥ 2` (Lemma 2)

`no_opn3`: if `p, q, r` are distinct odd primes and `a, b, c ≥ 2`, then
`σ(p^a) σ(q^b) σ(r^c) ≠ 2 p^a q^b r^c`. With part A this gives `D ≠ 1` (`Ctx.D_ne_one`), so one of
the three primes divides `D = H / gcd(H, T)` (Lemma 3).

The argument is the direct one (Lemma 2). Sort the primes as `p < q < r`. The abundancy
bound `σ(n)/n < ∏ ℓ/(ℓ - 1)` forces `p = 3`, `q = 5` and `r < 16`, so `r ∈ {7, 11, 13}`. For `r = 7`
the lower bound `σ(ℓ^e)/ℓ^e ≥ 1 + 1/ℓ + 1/ℓ²` already exceeds `2`. For `r = 11` and `r = 13` the
2-adic valuation fixes the parities of the exponents, and multiplicative orders with LTE
(`padicValNat.pow_sub_pow`) finish: `σ(3^a)` is a power of `r`, which forces `a = 4` (resp. `a = 2`).
-/

namespace OreH3

/-! ## Residues of powers -/

theorem pow_mod_period {x P m : ℕ} (h : x ^ P ≡ 1 [MOD m]) (k : ℕ) :
    x ^ k ≡ x ^ (k % P) [MOD m] := by
  have e : x ^ k = (x ^ P) ^ (k / P) * x ^ (k % P) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e]
  calc (x ^ P) ^ (k / P) * x ^ (k % P) ≡ 1 ^ (k / P) * x ^ (k % P) [MOD m] :=
        (h.pow (k / P)).mul_right _
    _ = x ^ (k % P) := by rw [one_pow, one_mul]

theorem pow_succ_modEq_of_dvd_gs {x e m : ℕ} (hx : 1 ≤ x) (h : m ∣ gs x e) :
    x ^ (e + 1) ≡ 1 [MOD m] := by
  rw [← gs_geom x hx e]
  have h0 : (x - 1) * gs x e ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.2 (h.mul_left _)
  calc (x - 1) * gs x e + 1 ≡ 0 + 1 [MOD m] := h0.add_right 1
    _ = 1 := zero_add 1

/-- If `m ∣ σ(x^e)` and `x` has order `P` modulo `m`, then `P ∣ e + 1`. -/
theorem dvd_of_order {x P m e : ℕ} (hx : 1 ≤ x) (hP0 : 0 < P) (hP : x ^ P ≡ 1 [MOD m])
    (hmin : ∀ j < P, x ^ j ≡ 1 [MOD m] → j = 0) (h : m ∣ gs x e) : P ∣ e + 1 := by
  have h1 := pow_succ_modEq_of_dvd_gs hx h
  have h2 := (pow_mod_period hP (e + 1)).symm.trans h1
  exact Nat.dvd_of_mod_eq_zero (hmin _ (Nat.mod_lt _ hP0) h2)

/-! ## Sizes -/

theorem gs_succ' (x k : ℕ) : gs x (k + 1) = x ^ (k + 1) + gs x k := by
  rw [gs_eq_sum x (k + 1), gs_eq_sum x k, Finset.sum_range_succ, add_comm]

/-- `(x² + x + 1) x^e ≤ x² σ(x^e)` for `e ≥ 2`. -/
theorem gs_low3 (x e : ℕ) (he : 2 ≤ e) : (x * x + x + 1) * x ^ e ≤ x * x * gs x e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
  have h1 : gs x (k + 2) = x ^ k * x * x + (x ^ k * x + gs x k) := by
    rw [gs_succ' x (k + 1), gs_succ' x k]
    ring
  have h := Nat.mul_le_mul_left (x * x) (pow_le_gs x k)
  rw [h1, show x ^ (k + 2) = x ^ k * x * x by ring]
  nlinarith [h]

/-- `C k + 1 < (C + 1)^k` for `C ≥ 1` and `k ≥ 2`. -/
theorem lin_lt_pow {C k : ℕ} (hC : 1 ≤ C) (hk : 2 ≤ k) : C * k + 1 < (C + 1) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h := Nat.mul_le_mul hC hC
    nlinarith [h]
  | succ k hk ih =>
    have h1 : C ≤ (C + 1) ^ k * C := Nat.le_mul_of_pos_left C (by positivity)
    calc C * (k + 1) + 1 = C * k + 1 + C := by ring
      _ < (C + 1) ^ k + (C + 1) ^ k * C := by omega
      _ = (C + 1) ^ (k + 1) := by ring

/-- The product step: `(x y z) σ < (x' y' z') n` from the three factor bounds. -/
theorem prod3_lt {x y z x' y' z' X Y Z g1 g2 g3 : ℕ} (h1 : x * g1 < x' * X)
    (h2 : y * g2 < y' * Y) (h3 : z * g3 < z' * Z) :
    (x * y * z) * (g1 * g2 * g3) < (x' * y' * z') * (X * Y * Z) := by
  have h123 := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h1 h2) h3
  have e1 : x * g1 * (y * g2) * (z * g3) = (x * y * z) * (g1 * g2 * g3) := by ring
  have e2 : x' * X * (y' * Y) * (z' * Z) = (x' * y' * z') * (X * Y * Z) := by ring
  rw [e1, e2] at h123
  exact h123

theorem key579 {x y z : ℕ} (hx : 5 ≤ x) (hy : 7 ≤ y) (hz : 9 ≤ z) :
    x * y * z ≤ 2 * ((x - 1) * (y - 1) * (z - 1)) := by
  obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
  obtain ⟨z, rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h := Nat.mul_le_mul (Nat.mul_le_mul (show 4 * (x + 1) ≤ 5 * x by omega)
    (show 6 * (y + 1) ≤ 7 * y by omega)) (show 8 * (z + 1) ≤ 9 * z by omega)
  have e1 : 4 * (x + 1) * (6 * (y + 1)) * (8 * (z + 1)) = 192 * ((x + 1) * (y + 1) * (z + 1)) := by
    ring
  have e2 : 5 * x * (7 * y) * (9 * z) = 315 * (x * y * z) := by ring
  omega

theorem key79 {y z : ℕ} (hy : 7 ≤ y) (hz : 9 ≤ z) : 3 * (y * z) ≤ 4 * ((y - 1) * (z - 1)) := by
  obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
  obtain ⟨z, rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h := Nat.mul_le_mul (show 6 * (y + 1) ≤ 7 * y by omega) (show 8 * (z + 1) ≤ 9 * z by omega)
  have e1 : 6 * (y + 1) * (8 * (z + 1)) = 48 * ((y + 1) * (z + 1)) := by ring
  have e2 : 7 * y * (9 * z) = 63 * (y * z) := by ring
  omega

/-! ## Valuations -/

theorem v2_facts {x e : ℕ} (hx3 : 3 ≤ x) (hxo : x % 2 = 1) :
    (e % 2 = 0 → padicValNat 2 (gs x e) = 0) ∧ (e % 2 = 1 → 1 ≤ padicValNat 2 (gs x e)) ∧
      (e % 2 = 1 → x % 4 = 3 → 2 ≤ padicValNat 2 (gs x e)) := by
  refine ⟨fun he => padicValNat.eq_zero_of_not_dvd (by have := gs_mod_two hxo e; omega),
    fun he => ?_, fun he hx4 => ?_⟩
  · have h := v2_gs_odd hx3 hxo he
    have h1 : 1 ≤ padicValNat 2 (e + 1) := one_le_padicValNat_of_dvd (by omega) (by omega)
    have h2 : 1 ≤ padicValNat 2 (x + 1) := one_le_padicValNat_of_dvd (by omega) (by omega)
    omega
  · have h := v2_gs_odd hx3 hxo he
    have h1 : 1 ≤ padicValNat 2 (e + 1) := one_le_padicValNat_of_dvd (by omega) (by omega)
    have h2 : 2 ≤ padicValNat 2 (x + 1) :=
      (padicValNat_dvd_iff_le (by omega)).1 (show 2 ^ 2 ∣ x + 1 by norm_num; omega)
    omega

theorem v_two_mul_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : ℕ) :
    padicValNat p (2 * p ^ x) = x := by
  have h2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h)
  rw [padicValNat.mul (by norm_num : (2 : ℕ) ≠ 0) (pow_pos (Fact.out : p.Prime).pos x).ne',
    padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd h2, zero_add]

/-- If `σ(3^a) = 11^x` with `a ≥ 1`, then `a = 4`. -/
theorem gs3_eq_pow11 {a x : ℕ} (ha : 1 ≤ a) (h : gs 3 a = 11 ^ x) : a = 4 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hgt := pow_lt_gs 3 a ha
  have hx : 1 ≤ x := by
    by_contra hc
    have : x = 0 := by omega
    rw [this, pow_zero] at h
    have := Nat.one_le_pow a 3 (by norm_num)
    omega
  have h11 : 11 ∣ gs 3 a := by rw [h]; exact dvd_pow_self 11 (by omega)
  obtain ⟨k, hk⟩ := dvd_of_order (x := 3) (P := 5) (m := 11) (by norm_num) (by norm_num)
    (by decide) (by decide) h11
  have hk1 : 1 ≤ k := by omega
  have hg : 2 * gs 3 a + 1 = 3 ^ (a + 1) := gs_geom 3 (by norm_num) a
  have e1 : 3 ^ (a + 1) = 243 ^ k := by rw [hk, pow_mul]; norm_num
  have hl := padicValNat.pow_sub_pow (p := 11) (x := 243) (y := 1) ⟨5, by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) (n := k) (by omega)
  have e2 : 243 ^ k - 1 ^ k = 2 * 11 ^ x := by
    rw [one_pow, ← e1, ← hg, h]
    omega
  have e3 : padicValNat 11 (243 - 1) = 2 := by
    rw [show (243 : ℕ) - 1 = 2 * 11 ^ 2 by norm_num]
    exact v_two_mul_eq (by norm_num) 2
  rw [e2, v_two_mul_eq (p := 11) (by norm_num), e3] at hl
  have h5 : 11 ^ padicValNat 11 k ≤ k := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have h6 : 11 ^ x = 121 * 11 ^ padicValNat 11 k := by rw [hl, pow_add]; norm_num
  rw [one_pow] at e2
  have h243 : 1 ≤ 243 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hk2 : k = 1 := by
    by_contra hne
    have := lin_lt_pow (C := 242) (k := k) (by norm_num) (by omega)
    norm_num at this
    omega
  omega

/-- If `σ(3^a) = 13^x` with `a ≥ 1`, then `a = 2`. -/
theorem gs3_eq_pow13 {a x : ℕ} (ha : 1 ≤ a) (h : gs 3 a = 13 ^ x) : a = 2 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hgt := pow_lt_gs 3 a ha
  have hx : 1 ≤ x := by
    by_contra hc
    have : x = 0 := by omega
    rw [this, pow_zero] at h
    have := Nat.one_le_pow a 3 (by norm_num)
    omega
  have h13 : 13 ∣ gs 3 a := by rw [h]; exact dvd_pow_self 13 (by omega)
  obtain ⟨k, hk⟩ := dvd_of_order (x := 3) (P := 3) (m := 13) (by norm_num) (by norm_num)
    (by decide) (by decide) h13
  have hk1 : 1 ≤ k := by omega
  have hg : 2 * gs 3 a + 1 = 3 ^ (a + 1) := gs_geom 3 (by norm_num) a
  have e1 : 3 ^ (a + 1) = 27 ^ k := by rw [hk, pow_mul]; norm_num
  have hl := padicValNat.pow_sub_pow (p := 13) (x := 27) (y := 1) ⟨6, by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) (n := k) (by omega)
  have e2 : 27 ^ k - 1 ^ k = 2 * 13 ^ x := by
    rw [one_pow, ← e1, ← hg, h]
    omega
  have e3 : padicValNat 13 (27 - 1) = 1 := by
    rw [show (27 : ℕ) - 1 = 2 * 13 ^ 1 by norm_num]
    exact v_two_mul_eq (by norm_num) 1
  rw [e2, v_two_mul_eq (p := 13) (by norm_num), e3] at hl
  have h5 : 13 ^ padicValNat 13 k ≤ k := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have h6 : 13 ^ x = 13 * 13 ^ padicValNat 13 k := by rw [hl, pow_add]; norm_num
  rw [one_pow] at e2
  have h27 : 1 ≤ 27 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hk2 : k = 1 := by
    by_contra hne
    have := lin_lt_pow (C := 26) (k := k) (by norm_num) (by omega)
    norm_num at this
    omega
  omega

/-- `σ(11^c)` is not a power of `5` for `c ≥ 2`. -/
theorem gs11_ne_pow5 {c y : ℕ} (hc : 2 ≤ c) (h : gs 11 c = 5 ^ y) : False := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hg : 10 * gs 11 c + 1 = 11 ^ (c + 1) := gs_geom 11 (by norm_num) c
  have hl := padicValNat.pow_sub_pow (p := 5) (x := 11) (y := 1) ⟨2, by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) (n := c + 1) (by omega)
  have e2 : 11 ^ (c + 1) - 1 ^ (c + 1) = 2 * 5 ^ (y + 1) := by
    rw [one_pow, ← hg, h, pow_succ]
    omega
  have e3 : padicValNat 5 (11 - 1) = 1 := by
    rw [show (11 : ℕ) - 1 = 2 * 5 ^ 1 by norm_num]
    exact v_two_mul_eq (by norm_num) 1
  rw [e2, v_two_mul_eq (p := 5) (by norm_num), e3] at hl
  have h5 : 5 ^ padicValNat 5 (c + 1) ≤ c + 1 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have hy : y = padicValNat 5 (c + 1) := by omega
  have hgt := pow_lt_gs 11 c (by omega)
  have hlin := lin_lt_pow (C := 10) (k := c) (by norm_num) hc
  norm_num at hlin
  rw [h, hy] at hgt
  omega

/-! ## The cases `r = 11` and `r = 13` -/

/-- Rearranging an equation of products. -/
theorem eq_perm {L R L' R' : ℕ} (h : L = R) (hl : L' = L) (hr : R = R') : L' = R' :=
  hl.trans (h.trans hr)

theorem cop_odd_two {x : ℕ} (hx : x % 2 = 1) : Nat.Coprime x 2 :=
  ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)).symm

theorem cop_prime {x l : ℕ} (hl : l.Prime) (h : ¬ l ∣ x) (k : ℕ) : Nat.Coprime x (l ^ k) :=
  ((Nat.Prime.coprime_iff_not_dvd hl).2 h).symm.pow_right k

theorem dvd_of_mul_eq {X Y Z W : ℕ} (h : X * Y = Z * W) (hc : Nat.Coprime X Z) : X ∣ W :=
  hc.dvd_of_dvd_mul_left ⟨Y, h.symm⟩

theorem opn_r11 {a b c : ℕ} (ha : 2 ≤ a) (hc : 2 ≤ c) (hae : a % 2 = 0) (hce : c % 2 = 0)
    (h : gs 3 a * gs 5 b * gs 11 c = 2 * (3 ^ a * 5 ^ b * 11 ^ c)) : False := by
  have h3o : gs 3 a % 2 = 1 := by rw [gs_mod_two (x := 3) (by norm_num) a]; omega
  have hd3 : gs 3 a ∣ 5 ^ b * 11 ^ c :=
    dvd_of_mul_eq (Y := gs 5 b * gs 11 c) (Z := 2 * 3 ^ a) (eq_perm h (by ring) (by ring))
      (Nat.Coprime.mul_right (cop_odd_two h3o) ((gs_coprime 3 a).pow_right a))
  have h5 : ¬ 5 ∣ gs 3 a := fun h5 => by
    have := dvd_of_order (x := 3) (P := 4) (m := 5) (by norm_num) (by norm_num) (by decide)
      (by decide) h5
    omega
  have hd3' : gs 3 a ∣ 11 ^ c := (cop_prime (by norm_num) h5 b).dvd_of_dvd_mul_left hd3
  obtain ⟨x, -, hx⟩ := (Nat.dvd_prime_pow (by norm_num)).1 hd3'
  have ha4 := gs3_eq_pow11 (by omega) hx
  subst ha4
  have e121 : gs 3 4 = 121 := by decide
  have h11o : gs 11 c % 2 = 1 := by rw [gs_mod_two (x := 11) (by norm_num) c]; omega
  have hd11 : gs 11 c ∣ 3 ^ 4 * 5 ^ b :=
    dvd_of_mul_eq (Y := gs 3 4 * gs 5 b) (Z := 2 * 11 ^ c) (eq_perm h (by ring) (by ring))
      (Nat.Coprime.mul_right (cop_odd_two h11o) ((gs_coprime 11 c).pow_right c))
  have h3 : ¬ 3 ∣ gs 11 c := fun h3 => by
    have := dvd_of_order (x := 11) (P := 2) (m := 3) (by norm_num) (by norm_num) (by decide)
      (by decide) h3
    omega
  have hd11' : gs 11 c ∣ 5 ^ b := (cop_prime (by norm_num) h3 4).dvd_of_dvd_mul_left hd11
  obtain ⟨y, -, hy⟩ := (Nat.dvd_prime_pow (by norm_num)).1 hd11'
  exact gs11_ne_pow5 hc hy

theorem opn_r13 {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hae : a % 2 = 0)
    (hbc : (b % 2 = 1 ∧ c % 2 = 0) ∨ (b % 2 = 0 ∧ c % 2 = 1))
    (h : gs 3 a * gs 5 b * gs 13 c = 2 * (3 ^ a * 5 ^ b * 13 ^ c)) : False := by
  have h3o : gs 3 a % 2 = 1 := by rw [gs_mod_two (x := 3) (by norm_num) a]; omega
  have hd3 : gs 3 a ∣ 5 ^ b * 13 ^ c :=
    dvd_of_mul_eq (Y := gs 5 b * gs 13 c) (Z := 2 * 3 ^ a) (eq_perm h (by ring) (by ring))
      (Nat.Coprime.mul_right (cop_odd_two h3o) ((gs_coprime 3 a).pow_right a))
  have h5 : ¬ 5 ∣ gs 3 a := fun h5 => by
    have := dvd_of_order (x := 3) (P := 4) (m := 5) (by norm_num) (by norm_num) (by decide)
      (by decide) h5
    omega
  have hd3' : gs 3 a ∣ 13 ^ c := (cop_prime (by norm_num) h5 b).dvd_of_dvd_mul_left hd3
  obtain ⟨x, -, hx⟩ := (Nat.dvd_prime_pow (by norm_num)).1 hd3'
  have ha2 := gs3_eq_pow13 (by omega) hx
  subst ha2
  have e13 : gs 3 2 = 13 := by decide
  rcases hbc with ⟨hbo, hce⟩ | ⟨hbe, hco⟩
  · -- `5^b ∣ σ(3²) σ(13^c) = 13 σ(13^c)`, but `5 ∤ σ(13^c)` as `c + 1` is odd
    have hd5 : 5 ^ b ∣ 13 * gs 13 c :=
      dvd_of_mul_eq (Y := 2 * (3 ^ 2 * 13 ^ c)) (Z := gs 5 b)
        (eq_perm h.symm (by ring) (by rw [e13]; ring)) ((gs_coprime 5 b).pow_right b).symm
    have hd5' : 5 ∣ gs 13 c := by
      have h1 : 5 ∣ 13 * gs 13 c := (dvd_pow_self 5 (by omega)).trans hd5
      rcases (Nat.Prime.dvd_mul (by norm_num)).1 h1 with h2 | h2
      · norm_num at h2
      · exact h2
    have := dvd_of_order (x := 13) (P := 4) (m := 5) (by norm_num) (by norm_num) (by decide)
      (by decide) hd5'
    omega
  · -- `σ(5^b)` is odd and prime to `5`, `3` and `13`, so it is `1`
    have h5o : gs 5 b % 2 = 1 := by rw [gs_mod_two (x := 5) (by norm_num) b]; omega
    have hd5 : gs 5 b ∣ 3 ^ 2 * 13 ^ c :=
      dvd_of_mul_eq (Y := gs 3 2 * gs 13 c) (Z := 2 * 5 ^ b) (eq_perm h (by ring) (by ring))
        (Nat.Coprime.mul_right (cop_odd_two h5o) ((gs_coprime 5 b).pow_right b))
    have h3 : ¬ 3 ∣ gs 5 b := fun h3 => by
      have := dvd_of_order (x := 5) (P := 2) (m := 3) (by norm_num) (by norm_num) (by decide)
        (by decide) h3
      omega
    have h13 : ¬ 13 ∣ gs 5 b := fun h13 => by
      have := dvd_of_order (x := 5) (P := 4) (m := 13) (by norm_num) (by norm_num) (by decide)
        (by decide) h13
      omega
    have hd5' : gs 5 b ∣ 13 ^ c := (cop_prime (by norm_num) h3 2).dvd_of_dvd_mul_left hd5
    have hone : gs 5 b ∣ 1 := (cop_prime (by norm_num) h13 c).dvd_of_dvd_mul_left
      (by rw [mul_one]; exact hd5')
    have := pow_lt_gs 5 b (by omega)
    have := Nat.le_of_dvd (by norm_num) hone
    have := Nat.one_le_pow b 5 (by norm_num)
    omega

/-! ## Sorted primes -/

theorem opn3_sorted {p q r a b c : ℕ} (hpp : p.Prime) (hqp : q.Prime) (hrp : r.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hpo : p % 2 = 1) (hqo : q % 2 = 1)
    (hro : r % 2 = 1) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : gs p a * gs q b * gs r c = 2 * (p ^ a * q ^ b * r ^ c)) : False := by
  have hN : 0 < p ^ a * q ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hpp.pos a) (pow_pos hqp.pos b)) (pow_pos hrp.pos c)
  have hP := prod3_lt (gs_mul_lt p a (by omega)) (gs_mul_lt q b (by omega))
    (gs_mul_lt r c (by omega))
  rw [h] at hP
  have hlt : 2 * ((p - 1) * (q - 1) * (r - 1)) < p * q * r := by
    have h2 : (p ^ a * q ^ b * r ^ c) * (2 * ((p - 1) * (q - 1) * (r - 1))) <
        (p ^ a * q ^ b * r ^ c) * (p * q * r) := by
      calc (p ^ a * q ^ b * r ^ c) * (2 * ((p - 1) * (q - 1) * (r - 1)))
          = ((p - 1) * (q - 1) * (r - 1)) * (2 * (p ^ a * q ^ b * r ^ c)) := by ring
        _ < (p * q * r) * (p ^ a * q ^ b * r ^ c) := hP
        _ = (p ^ a * q ^ b * r ^ c) * (p * q * r) := by ring
    exact Nat.lt_of_mul_lt_mul_left h2
  have hp : p = 3 := by
    by_contra hne
    have := key579 (x := p) (y := q) (z := r) (by omega) (by omega) (by omega)
    omega
  subst hp
  have hq : q = 5 := by
    by_contra hne
    have := key79 (y := q) (z := r) (by omega) (by omega)
    have e : 2 * ((3 - 1) * (q - 1) * (r - 1)) = 4 * ((q - 1) * (r - 1)) := by
      rw [show (3 : ℕ) - 1 = 2 by norm_num]; ring
    have e2 : 3 * q * r = 3 * (q * r) := by ring
    omega
  subst hq
  have hr16 : r < 16 := by
    have e : 2 * ((3 - 1) * (5 - 1) * (r - 1)) = 16 * (r - 1) := by
      rw [show (3 : ℕ) - 1 = 2 by norm_num, show (5 : ℕ) - 1 = 4 by norm_num]; ring
    have e2 : 3 * 5 * r = 15 * r := by ring
    omega
  -- the 2-adic valuation of `σ(n) = 2n` is `1`
  have hv : padicValNat 2 (gs 3 a) + padicValNat 2 (gs 5 b) + padicValNat 2 (gs r c) = 1 := by
    have h1 : padicValNat 2 (gs 3 a * gs 5 b * gs r c) =
        padicValNat 2 (gs 3 a) + padicValNat 2 (gs 5 b) + padicValNat 2 (gs r c) := by
      rw [padicValNat.mul (Nat.mul_pos (gs_pos 3 a) (gs_pos 5 b)).ne' (gs_pos r c).ne',
        padicValNat.mul (gs_pos 3 a).ne' (gs_pos 5 b).ne']
    have hodd : (3 ^ a * 5 ^ b * r ^ c) % 2 = 1 :=
      Nat.odd_iff.1 (((Nat.odd_iff.2 (by norm_num)).pow.mul (Nat.odd_iff.2 (by norm_num)).pow).mul
        (Nat.odd_iff.2 hro).pow)
    have h2 : padicValNat 2 (2 * (3 ^ a * 5 ^ b * r ^ c)) = 1 := by
      rw [padicValNat.mul (by norm_num : (2 : ℕ) ≠ 0) hN.ne', padicValNat_self,
        padicValNat.eq_zero_of_not_dvd (by omega)]
    rw [← h1, h, h2]
  obtain ⟨a0, a1, a2⟩ := v2_facts (e := a) (x := 3) (by norm_num) (by norm_num)
  obtain ⟨b0, b1, -⟩ := v2_facts (e := b) (x := 5) (by norm_num) (by norm_num)
  obtain ⟨c0, c1, c2⟩ := v2_facts (e := c) (x := r) (by omega) hro
  have hae : a % 2 = 0 := by
    by_contra hne
    have := a2 (by omega) (by norm_num)
    omega
  have hr : r = 7 ∨ r = 11 ∨ r = 13 := by
    interval_cases r <;> first | omega | (norm_num at hrp)
  rcases hr with rfl | rfl | rfl
  · -- `r = 7`: the lower bound `σ(n)/n ≥ (13/9)(31/25)(57/49) > 2`
    have h123 := Nat.mul_le_mul (Nat.mul_le_mul (gs_low3 3 a ha) (gs_low3 5 b hb)) (gs_low3 7 c hc)
    have e1 : (3 * 3 + 3 + 1) * 3 ^ a * ((5 * 5 + 5 + 1) * 5 ^ b) * ((7 * 7 + 7 + 1) * 7 ^ c) =
        22971 * (3 ^ a * 5 ^ b * 7 ^ c) := by ring
    have e2 : 3 * 3 * gs 3 a * (5 * 5 * gs 5 b) * (7 * 7 * gs 7 c) =
        11025 * (gs 3 a * gs 5 b * gs 7 c) := by ring
    rw [e1, e2, h] at h123
    omega
  · have hce : c % 2 = 0 := by
      by_contra hne
      have := c2 (by omega) (by norm_num)
      omega
    exact opn_r11 ha hc hae hce h
  · have hbc : (b % 2 = 1 ∧ c % 2 = 0) ∨ (b % 2 = 0 ∧ c % 2 = 1) := by
      rcases Nat.mod_two_eq_zero_or_one b with hb' | hb' <;>
        rcases Nat.mod_two_eq_zero_or_one c with hc' | hc'
      · have := a0 hae
        have := b0 hb'
        have := c0 hc'
        omega
      · exact Or.inr ⟨hb', hc'⟩
      · exact Or.inl ⟨hb', hc'⟩
      · have := b1 hb'
        have := c1 hc'
        omega
    exact opn_r13 ha hb hae hbc h

/-- Lemma 2: there is no odd perfect number `p^a q^b r^c` with `a, b, c ≥ 2`. -/
theorem no_opn3 {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hpo : p % 2 = 1) (hqo : q % 2 = 1) (hro : r % 2 = 1)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : gs p a * gs q b * gs r c = 2 * (p ^ a * q ^ b * r ^ c)) : False := by
  have p3 : 3 ≤ p := by have := hp.two_le; omega
  have q3 : 3 ≤ q := by have := hq.two_le; omega
  have r3 : 3 ≤ r := by have := hr.two_le; omega
  rcases Nat.lt_or_gt_of_ne hpq with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hpr with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hqr with h3 | h3
  · exact opn3_sorted hp hq hr p3 h1 h3 hpo hqo hro ha hb hc h
  · exact opn3_sorted hp hr hq p3 h2 h3 hpo hro hqo ha hc hb (eq_perm h (by ring) (by ring))
  · omega
  · exact opn3_sorted hr hp hq r3 h2 h1 hro hpo hqo hc ha hb (eq_perm h (by ring) (by ring))
  · exact opn3_sorted hq hp hr q3 h1 h2 hqo hpo hro hb ha hc (eq_perm h (by ring) (by ring))
  · omega
  · exact opn3_sorted hq hr hp q3 h3 h2 hqo hro hpo hb hc ha (eq_perm h (by ring) (by ring))
  · exact opn3_sorted hr hq hp r3 h3 h1 hro hqo hpo hc hb ha (eq_perm h (by ring) (by ring))

namespace Ctx

variable {p q r a b c T H : ℕ} (t : Ctx p q r a b c T H)
include t

/-- With Lemma 2, `D = H / gcd(H, T)` is not `1`. -/
theorem D_ne_one : H / Nat.gcd H T ≠ 1 := fun h1 =>
  no_opn3 t.hp t.hq t.hr t.hpq t.hpr t.hqr t.hpo t.hqo t.hro t.ha t.hb t.hc (t.opn_of_D1 h1)

end Ctx

end OreH3

/-!
# Part C: the roles and Lemma 3

`Ctx` is symmetric in the three prime powers (`Ctx.swap12`, `Ctx.swap23`). By Lemma 2 (part B) some
prime of `n` divides `D = H / gcd(H, T)`. `Ctx.exists_roles` puts that prime `s` first and orders the
other two as `m < w`, giving a context `Ctx s m w α β γ T H` with `s ∣ D` and `m < w`.

For such a context this file proves Lemma 3:
* `s ∣ H`, `s < T` and `s^(v_s(T) + 1) ∣ H`;
* (a) `K = T s^α − H σ_s > 0`, that is, `ρ > 1` for `ρ = σ_m σ_w / (m^β w^γ)`;
* (b) the window `1/m < ρ − 1 < (2m − 1)/(m − 1)²`, in integer form;
* (c) `m ≤ 2Hs + 1` or `m ≤ 3H² + 1`, and so `m < 3T²`.
-/

namespace OreH3

/-! ## Arithmetic lemmas -/

theorem quad_bound {x A : ℕ} (h : x * x < (2 * x + 1) * A) : x ≤ 2 * A := by
  by_contra hc
  have hc' : 2 * A + 1 ≤ x := by omega
  have h1 := Nat.mul_le_mul_left x hc'
  nlinarith

theorem quad_bound2 {x B : ℕ} (h : 2 * (x * x) < (2 * x + 1) * B) : x ≤ B := by
  by_contra hc
  have hc' : B + 1 ≤ x := by omega
  have h1 := Nat.mul_le_mul_left x hc'
  nlinarith

/-- `(x + 1) x^e ≤ x σ(x^e)` for `e ≥ 1`. -/
theorem gs_low2 (x e : ℕ) (he : 1 ≤ e) : (x + 1) * x ^ e ≤ x * gs x e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  rw [gs_succ' x k]
  have h := Nat.mul_le_mul_left x (pow_le_gs x k)
  rw [pow_succ x k]
  nlinarith [h]

/-- From `σ_w / w^γ < w/(w − 1)` and `m < w`: `σ_w / w^γ < m/(m − 1)`. -/
theorem ratio_mono {m w G P : ℕ} (hm : 1 ≤ m) (hmw : m < w) (h : (w - 1) * G < w * P) :
    (m - 1) * G < m * P := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  rcases le_or_gt G P with hGP | hGP
  · have hP : 0 < P := by
      rcases Nat.eq_zero_or_pos P with h0 | h0
      · rw [h0] at h
        simp at h
      · exact h0
    nlinarith [Nat.mul_le_mul_left m' hGP]
  · obtain ⟨d, rfl⟩ : ∃ d, G = P + d := ⟨G - P, by omega⟩
    have h1 : w' * d < P := by nlinarith
    have h2 : m' * d ≤ w' * d := Nat.mul_le_mul_right d (by omega)
    nlinarith

/-- Lemma 3 (c), the arithmetic core. Here `s = s₁ + 1`, `S = s^α`, `σ = σ(s^α)` and `m = x + 1`;
`hJ` says `J = T(s − 1) − Hs ≠ 0`. -/
theorem lemma3c_core {x s₁ S σ T H K : ℕ} (hs₁ : 2 ≤ s₁) (hH : 1 ≤ H) (hK1 : 1 ≤ K)
    (hgeo : s₁ * σ + 1 = (s₁ + 1) * S) (hK : T * S = H * σ + K)
    (hup : x * x * K < (2 * x + 1) * (H * σ)) (hJ : T * s₁ ≠ H * (s₁ + 1)) :
    x ≤ 2 * (H * (s₁ + 1)) ∨ x ≤ 3 * (H * H) := by
  have e1 : s₁ * (T * S) = s₁ * (H * σ + K) := by rw [hK]
  have e2 : H * (s₁ * σ + 1) = H * ((s₁ + 1) * S) := by rw [hgeo]
  rcases Nat.lt_or_gt_of_ne hJ with hJ | hJ
  · -- `J ≤ −1`: then `H > s^α`, so `σ_s < sH/(s − 1)`
    right
    have e3 := Nat.mul_le_mul_left S (show T * s₁ + 1 ≤ H * (s₁ + 1) by omega)
    have h4 : s₁ * K + S ≤ H := by nlinarith [e1, e2, e3]
    have h5 : s₁ * σ < (s₁ + 1) * H := by
      have := Nat.mul_le_mul_left (s₁ + 1) (show S ≤ H by omega)
      omega
    have h7a : x * x < (2 * x + 1) * (H * σ) :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hK1) hup
    have h7 : s₁ * (x * x) < (2 * x + 1) * ((s₁ + 1) * (H * H)) := by
      calc s₁ * (x * x) < s₁ * ((2 * x + 1) * (H * σ)) :=
            Nat.mul_lt_mul_of_pos_left h7a (by omega)
        _ = (2 * x + 1) * H * (s₁ * σ) := by ring
        _ < (2 * x + 1) * H * ((s₁ + 1) * H) :=
            Nat.mul_lt_mul_of_pos_left h5 (Nat.mul_pos (by omega) (by omega))
        _ = (2 * x + 1) * ((s₁ + 1) * (H * H)) := by ring
    have h8 : (s₁ + 1) * (2 * (x * x)) < (s₁ + 1) * ((2 * x + 1) * (3 * (H * H))) := by
      nlinarith [h7, Nat.mul_le_mul_right (x * x) (show 2 * (s₁ + 1) ≤ 3 * s₁ by omega)]
    exact quad_bound2 (Nat.lt_of_mul_lt_mul_left h8)
  · -- `J ≥ 1`: then `σ_s < K s`
    left
    have e3 := Nat.mul_le_mul_left S (show H * (s₁ + 1) + 1 ≤ T * s₁ by omega)
    have h4 : S + H ≤ s₁ * K := by nlinarith [e1, e2, e3]
    have h5 : σ < K * (s₁ + 1) := by
      by_contra hcon
      have h5a := Nat.mul_le_mul_left s₁ (show K * (s₁ + 1) ≤ σ by omega)
      have h5b := Nat.mul_le_mul_right (s₁ + 1) h4
      nlinarith [h5a, h5b, hgeo, Nat.zero_le (H * s₁)]
    have h6 : K * (x * x) < K * ((2 * x + 1) * (H * (s₁ + 1))) := by
      calc K * (x * x) = x * x * K := by ring
        _ < (2 * x + 1) * (H * σ) := hup
        _ = (2 * x + 1) * H * σ := by ring
        _ < (2 * x + 1) * H * (K * (s₁ + 1)) :=
            Nat.mul_lt_mul_of_pos_left h5 (Nat.mul_pos (by omega) (by omega))
        _ = K * ((2 * x + 1) * (H * (s₁ + 1))) := by ring
    exact quad_bound (Nat.lt_of_mul_lt_mul_left h6)

namespace Ctx

/-! ## Symmetry and the roles -/

section Symm

variable {p q r a b c T H : ℕ}

theorem swap12 (t : Ctx p q r a b c T H) : Ctx q p r b a c T H :=
  ⟨t.hq, t.hp, t.hr, t.hpq.symm, t.hqr, t.hpr, t.hqo, t.hpo, t.hro, t.hb, t.ha, t.hc,
    by rw [t.hT]; ring, eq_perm t.hN (by ring) (by ring)⟩

theorem swap23 (t : Ctx p q r a b c T H) : Ctx p r q a c b T H :=
  ⟨t.hp, t.hr, t.hq, t.hpr, t.hpq, t.hqr.symm, t.hpo, t.hro, t.hqo, t.ha, t.hc, t.hb,
    by rw [t.hT]; ring, eq_perm t.hN (by ring) (by ring)⟩

/-- Lemma 3, the roles: a prime `s ∣ D` first, then the other two primes in increasing order. -/
theorem exists_roles (t : Ctx p q r a b c T H) : ∃ s m w α β γ : ℕ,
    Ctx s m w α β γ T H ∧ s ∣ H / Nat.gcd H T ∧ m < w := by
  rcases t.exists_s t.D_ne_one with h | h | h
  · rcases Nat.lt_or_gt_of_ne t.hqr with h' | h'
    · exact ⟨p, q, r, a, b, c, t, h, h'⟩
    · exact ⟨p, r, q, a, c, b, t.swap23, h, h'⟩
  · rcases Nat.lt_or_gt_of_ne t.hpr with h' | h'
    · exact ⟨q, p, r, b, a, c, t.swap12, h, h'⟩
    · exact ⟨q, r, p, b, c, a, t.swap12.swap23, h, h'⟩
  · rcases Nat.lt_or_gt_of_ne t.hpq with h' | h'
    · exact ⟨r, p, q, c, a, b, t.swap23.swap12, h, h'⟩
    · exact ⟨r, q, p, c, b, a, t.swap23.swap12.swap23, h, h'⟩

end Symm

/-! ## Lemma 3 -/

section Roles

variable {s m w α β γ T H : ℕ} (t : Ctx s m w α β γ T H)
include t

omit t in
theorem s_dvd_H (hs : s ∣ H / Nat.gcd H T) : s ∣ H :=
  hs.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left H T))

theorem s_le_H (hs : s ∣ H / Nat.gcd H T) : s ≤ H := Nat.le_of_dvd t.Hpos (s_dvd_H hs)

theorem s_lt_T (hs : s ∣ H / Nat.gcd H T) : s < T := lt_of_le_of_lt (t.s_le_H hs) t.HT

/-- `v_s(H) > v_s(T)`, in the form `s^(v_s(T) + 1) ∣ H`. -/
theorem s_pow_dvd_H (hs : s ∣ H / Nat.gcd H T) : s ^ (padicValNat s T + 1) ∣ H := by
  have : Fact s.Prime := ⟨t.hp⟩
  have hg0 : Nat.gcd H T ≠ 0 := t.gpos.ne'
  have hD0 : H / Nat.gcd H T ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd t.Hpos (Nat.gcd_dvd_left H T)) t.gpos).ne'
  have hA0 : T / Nat.gcd H T ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd t.Tpos (Nat.gcd_dvd_right H T)) t.gpos).ne'
  have hsA : ¬ s ∣ T / Nat.gcd H T :=
    (Nat.Prime.coprime_iff_not_dvd t.hp).1 (Nat.Coprime.coprime_dvd_left hs t.D_cop_A)
  have v1 : padicValNat s T = padicValNat s (Nat.gcd H T) := by
    conv_lhs => rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right H T)]
    rw [padicValNat.mul hg0 hA0, padicValNat.eq_zero_of_not_dvd hsA, add_zero]
  have v2 : padicValNat s (Nat.gcd H T) + 1 ≤ padicValNat s H := by
    have e : padicValNat s H =
        padicValNat s (Nat.gcd H T) + padicValNat s (H / Nat.gcd H T) := by
      conv_lhs => rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left H T)]
      exact padicValNat.mul hg0 hD0
    have := one_le_padicValNat_of_dvd hD0 hs
    omega
  rw [v1]
  exact (padicValNat_dvd_iff_le t.Hpos.ne').2 v2

/-- `(★)` with `s` set apart: `T s^α (m^β w^γ) = H σ_s (σ_m σ_w)`. -/
theorem star_s : T * s ^ α * (m ^ β * w ^ γ) = H * gs s α * (gs m β * gs w γ) :=
  eq_perm t.hN (by ring) (by ring)

/-- Lemma 3 (a): `K = T s^α − H σ_s > 0`. -/
theorem K_pos : H * gs s α < T * s ^ α := by
  have h12 : m ^ β * w ^ γ < gs m β * gs w γ :=
    Nat.mul_lt_mul'' (pow_lt_gs m β (by have := t.hb; omega)) (pow_lt_gs w γ (by have := t.hc; omega))
  have hpos : 0 < H * gs s α := Nat.mul_pos t.Hpos (gs_pos s α)
  have h3 : H * gs s α * (m ^ β * w ^ γ) < T * s ^ α * (m ^ β * w ^ γ) := by
    rw [t.star_s]
    exact Nat.mul_lt_mul_of_pos_left h12 hpos
  exact Nat.lt_of_mul_lt_mul_right h3

/-- Lemma 3 (b), lower end `ρ − 1 > 1/m`: `(m + 1) H σ_s < m T s^α`. -/
theorem window_low : (m + 1) * (H * gs s α) < m * (T * s ^ α) := by
  have h1 := gs_low2 m β (by have := t.hb; omega)
  have h2 := pow_lt_gs w γ (by have := t.hc; omega)
  have h12 : (m + 1) * m ^ β * w ^ γ < m * gs m β * gs w γ :=
    Nat.mul_lt_mul_of_le_of_lt h1 h2 (Nat.mul_pos (by have := t.q3; omega) (gs_pos m β))
  have hpos : 0 < H * gs s α := Nat.mul_pos t.Hpos (gs_pos s α)
  have h3 : (m + 1) * (H * gs s α) * (m ^ β * w ^ γ) < m * (T * s ^ α) * (m ^ β * w ^ γ) := by
    calc (m + 1) * (H * gs s α) * (m ^ β * w ^ γ)
        = H * gs s α * ((m + 1) * m ^ β * w ^ γ) := by ring
      _ < H * gs s α * (m * gs m β * gs w γ) := Nat.mul_lt_mul_of_pos_left h12 hpos
      _ = m * (H * gs s α * (gs m β * gs w γ)) := by ring
      _ = m * (T * s ^ α * (m ^ β * w ^ γ)) := by rw [t.star_s]
      _ = m * (T * s ^ α) * (m ^ β * w ^ γ) := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

/-- Lemma 3 (b), upper end `ρ < (m/(m − 1))²`: `(m − 1)² T s^α < m² H σ_s`. -/
theorem window_up (hmw : m < w) :
    (m - 1) * (m - 1) * (T * s ^ α) < m * m * (H * gs s α) := by
  have h1 := gs_mul_lt m β (by have := t.q3; omega)
  have h2 := ratio_mono (by have := t.q3; omega) hmw (gs_mul_lt w γ (by have := t.r3; omega))
  have h12 : (m - 1) * gs m β * ((m - 1) * gs w γ) < m * m ^ β * (m * w ^ γ) :=
    Nat.mul_lt_mul'' h1 h2
  have hpos : 0 < H * gs s α := Nat.mul_pos t.Hpos (gs_pos s α)
  have h3 : (m - 1) * (m - 1) * (T * s ^ α) * (m ^ β * w ^ γ) <
      m * m * (H * gs s α) * (m ^ β * w ^ γ) := by
    calc (m - 1) * (m - 1) * (T * s ^ α) * (m ^ β * w ^ γ)
        = (m - 1) * (m - 1) * (T * s ^ α * (m ^ β * w ^ γ)) := by ring
      _ = (m - 1) * (m - 1) * (H * gs s α * (gs m β * gs w γ)) := by rw [t.star_s]
      _ = H * gs s α * ((m - 1) * gs m β * ((m - 1) * gs w γ)) := by ring
      _ < H * gs s α * (m * m ^ β * (m * w ^ γ)) := Nat.mul_lt_mul_of_pos_left h12 hpos
      _ = m * m * (H * gs s α) * (m ^ β * w ^ γ) := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

/-- Lemma 3 (c): `m ≤ 2Hs + 1` or `m ≤ 3H² + 1`. -/
theorem m_bound (hmw : m < w) : m ≤ 2 * (H * s) + 1 ∨ m ≤ 3 * (H * H) + 1 := by
  have hH := t.garcia.1
  have hKp := t.K_pos
  obtain ⟨K, hK⟩ : ∃ K, T * s ^ α = H * gs s α + K := ⟨T * s ^ α - H * gs s α, by omega⟩
  have hK1 : 1 ≤ K := by omega
  have hup := t.window_up hmw
  have hgeo : (s - 1) * gs s α + 1 = s * s ^ α := by
    rw [gs_geom s (by have := t.p3; omega) α, pow_succ, mul_comm]
  have hs3 := t.p3
  have hso := t.hpo
  have hm3 := t.q3
  have hH1 : 1 ≤ H := t.Hpos
  -- `J = T(s − 1) − Hs` is odd, so it is not `0`
  have hJ : T * (s - 1) ≠ H * s := by
    intro h
    have h1 : (T * (s - 1)) % 2 = 0 := by
      rw [Nat.mul_mod, show (s - 1) % 2 = 0 by omega, mul_zero, Nat.zero_mod]
    have h2 : (H * s) % 2 = 1 := by rw [Nat.mul_mod, hH, hso]
    omega
  obtain ⟨s₁, rfl⟩ : ∃ s₁, s = s₁ + 1 := ⟨s - 1, by omega⟩
  obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hup hgeo hJ
  rw [hK] at hup
  have hup' : x * x * K < (2 * x + 1) * (H * gs (s₁ + 1) α) := by nlinarith [hup]
  have := lemma3c_core (by omega) hH1 hK1 hgeo hK hup' hJ
  omega

/-- Lemma 3 (c): `m < 3T²`. -/
theorem m_lt (hs : s ∣ H / Nat.gcd H T) (hmw : m < w) : m < 3 * (T * T) := by
  have h1 := t.s_le_H hs
  have h2 := t.HT
  have h3 := Nat.mul_le_mul_left H h1
  have h4 := Nat.mul_le_mul (show H + 1 ≤ T by omega) (show H + 1 ≤ T by omega)
  rcases t.m_bound hmw with h | h <;> nlinarith

end Roles

end Ctx

end OreH3

/-!
# Part C2: Lemma 4, the third prime

For a role context `Ctx s m w α β γ T H` with `s ∣ D` and `m < w` (part C), this file proves
`w ≤ 27 T⁶`, hence `w < 41 T⁶` (Lemma 4 and the remark after it).

Put `K = T s^α m^β − H σ_s σ_m > 0` and `J₂ = T(s − 1)(m − 1) − Hsm`, which is odd.
* `J₂ ≥ 1`: `s^α m^β < (s − 1)(m − 1) K`, and with `K (w − 1) < H σ_s σ_m` this gives `w ≤ Hsm`.
* `J₂ ≤ −1`: `s^α m^β < H (s^(α+1) + m^(β+1))`. If `s^(α+1) ≤ m^(β+1)`, then `σ_s < 3Hm`; either
  `w ≤ max(H, σ_s)`, or `w^γ ∣ σ_m` and `wsub` gives `w − 1 < m H σ_s`. The other order is the same
  with `s` and `m` exchanged.
-/

namespace OreH3

/-- The w-adic step of Lemma 4: if `w^γ ∣ σ(x^e)` and `x^e ∣ M σ(w^γ)`, then `w − 1 < x M`.
Write `σ(x^e) σ(w^γ) / (x^e w^γ) = A/d` with `d = x^e / gcd(x^e, σ(w^γ))`, a divisor of `M`. Then
`0 < A(x − 1) − xd` and `(A(x − 1) − xd)(w − 1) < xd`. -/
theorem wsub {x e w γ M : ℕ} (hx : 3 ≤ x) (hw : 3 ≤ w) (hγ : 1 ≤ γ) (hwx : w ^ γ ∣ gs x e)
    (hxM : x ^ e ∣ M * gs w γ) (hM : 0 < M) : w - 1 < x * M := by
  have hg0 : 0 < Nat.gcd (x ^ e) (gs w γ) := Nat.gcd_pos_of_pos_right _ (gs_pos w γ)
  obtain ⟨g, d, c, hg, hd, hc, hcop⟩ : ∃ g d c, 0 < g ∧ x ^ e = g * d ∧ gs w γ = g * c ∧
      Nat.Coprime d c :=
    ⟨Nat.gcd (x ^ e) (gs w γ), x ^ e / Nat.gcd (x ^ e) (gs w γ),
      gs w γ / Nat.gcd (x ^ e) (gs w γ), hg0,
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm,
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm, Nat.coprime_div_gcd_div_gcd hg0⟩
  have hdM : d ∣ M := by
    have h1 : g * d ∣ g * (M * c) := by
      have e : g * (M * c) = M * gs w γ := by rw [hc]; ring
      rw [e, ← hd]
      exact hxM
    exact hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left hg h1)
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, mul_zero] at hd
      exact absurd hd (pow_pos (by omega) e).ne'
    · exact h
  have hdle : d ≤ M := Nat.le_of_dvd hM hdM
  obtain ⟨a₁, ha₁⟩ := hwx
  have hid : a₁ * c * (x ^ e * w ^ γ) = d * (gs x e * gs w γ) := by
    rw [ha₁, hd, hc]
    ring
  have hgeo : (x - 1) * gs x e + 1 = x * x ^ e := by
    rw [show x * x ^ e = x ^ (e + 1) by ring]
    exact gs_geom x (by omega) e
  have hW0 : 0 < w ^ γ := pow_pos (by omega) γ
  have hW1 : w ^ γ < gs w γ := pow_lt_gs w γ hγ
  have hWle : w ^ γ ≤ gs x e := Nat.le_of_dvd (gs_pos x e) ⟨a₁, ha₁⟩
  have hX : 2 * w ^ γ + 1 ≤ x * x ^ e := by
    have h1 : 2 * gs x e ≤ (x - 1) * gs x e := Nat.mul_le_mul_right _ (by omega)
    omega
  -- `A(x − 1) > xd`, from `x^(e+1) w^γ < (x − 1) σ(x^e) σ(w^γ)`
  have hi_core : x * x ^ e * w ^ γ < (x - 1) * gs x e * gs w γ := by
    obtain ⟨D, hD⟩ : ∃ D, gs w γ = w ^ γ + D := ⟨gs w γ - w ^ γ, by omega⟩
    obtain ⟨X, hXe⟩ : ∃ X, x * x ^ e = X + 1 := ⟨x * x ^ e - 1, by omega⟩
    have e1 : (x - 1) * gs x e = X := by omega
    rw [hXe, e1, hD]
    have hD1 : 1 ≤ D := by omega
    have hX2 : 2 * w ^ γ ≤ X := by omega
    have h3 : X * 1 ≤ X * D := Nat.mul_le_mul_left X hD1
    nlinarith [h3, hX2, hW0]
  have hi : x * d < a₁ * c * (x - 1) := by
    have h : x * d * (x ^ e * w ^ γ) < a₁ * c * (x - 1) * (x ^ e * w ^ γ) := by
      calc x * d * (x ^ e * w ^ γ) = d * (x * x ^ e * w ^ γ) := by ring
        _ < d * ((x - 1) * gs x e * gs w γ) := Nat.mul_lt_mul_of_pos_left hi_core hd0
        _ = (x - 1) * (d * (gs x e * gs w γ)) := by ring
        _ = (x - 1) * (a₁ * c * (x ^ e * w ^ γ)) := by rw [hid]
        _ = a₁ * c * (x - 1) * (x ^ e * w ^ γ) := by ring
    exact Nat.lt_of_mul_lt_mul_right h
  -- `(w − 1) A (x − 1) < w x d`, from the two bounds `(y − 1) σ(y^k) < y^(k+1)`
  have hii : (w - 1) * (a₁ * c * (x - 1)) < w * (x * d) := by
    have h1 := gs_mul_lt x e (by omega)
    have h2 := gs_mul_lt w γ (by omega)
    have h12 : (x - 1) * gs x e * ((w - 1) * gs w γ) < x * x ^ e * (w * w ^ γ) :=
      Nat.mul_lt_mul'' h1 h2
    have h : (w - 1) * (a₁ * c * (x - 1)) * (x ^ e * w ^ γ) < w * (x * d) * (x ^ e * w ^ γ) := by
      calc (w - 1) * (a₁ * c * (x - 1)) * (x ^ e * w ^ γ)
          = (w - 1) * (x - 1) * (a₁ * c * (x ^ e * w ^ γ)) := by ring
        _ = (w - 1) * (x - 1) * (d * (gs x e * gs w γ)) := by rw [hid]
        _ = d * ((x - 1) * gs x e * ((w - 1) * gs w γ)) := by ring
        _ < d * (x * x ^ e * (w * w ^ γ)) := Nat.mul_lt_mul_of_pos_left h12 hd0
        _ = w * (x * d) * (x ^ e * w ^ γ) := by ring
    exact Nat.lt_of_mul_lt_mul_right h
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hii ⊢
  have h3 : w' * (x * d + 1) ≤ w' * (a₁ * c * (x - 1)) :=
    Nat.mul_le_mul_left w' (Nat.succ_le_of_lt hi)
  have e2 : w' * (x * d + 1) = w' * (x * d) + w' := by ring
  have e3 : (w' + 1) * (x * d) = w' * (x * d) + x * d := by ring
  have h4 : w' < x * d := by omega
  exact lt_of_lt_of_le h4 (Nat.mul_le_mul_left x hdle)

/-- Step 1 of Lemma 4 (with `s = s₁ + 1`, `m = m₁ + 1`, `S = s^α`, `M = m^β`):
`(s−1)(m−1) K + Hsm·SM + H = T(s−1)(m−1)·SM + H(sS + mM)`. -/
theorem l4_ident {s₁ m₁ S M σ1 σ2 T H K : ℕ} (h1 : s₁ * σ1 + 1 = (s₁ + 1) * S)
    (h2 : m₁ * σ2 + 1 = (m₁ + 1) * M) (hK : T * S * M = H * σ1 * σ2 + K) :
    s₁ * m₁ * K + H * (s₁ + 1) * (m₁ + 1) * (S * M) + H =
      T * s₁ * m₁ * (S * M) + H * ((s₁ + 1) * S + (m₁ + 1) * M) := by
  zify at h1 h2 hK ⊢
  linear_combination (-((s₁ : ℤ) * m₁)) * hK - (H : ℤ) * (((s₁ : ℤ) + 1) * S - 1) * h2 -
    (H : ℤ) * ((m₁ : ℤ) * σ2) * h1

/-- The final size bounds of Lemma 4, from `H < T`, `s < T` and `m < 3T²`. -/
theorem l4_bounds {H s m T : ℕ} (hH : H < T) (hs : s < T) (hm : m < 3 * (T * T)) :
    H * s * m ≤ 27 * T ^ 6 ∧ 3 * (H * m * (H * m)) ≤ 27 * T ^ 6 ∧
      3 * (H * s * (H * s)) ≤ 27 * T ^ 6 ∧ 3 * (H * m) ≤ 27 * T ^ 6 ∧
      3 * (H * s) ≤ 27 * T ^ 6 ∧ T ≤ 27 * T ^ 6 := by
  have hT : 1 ≤ T := by omega
  have a1 : H * m ≤ T * (3 * (T * T)) := Nat.mul_le_mul hH.le hm.le
  have a2 : H * s ≤ T * T := Nat.mul_le_mul hH.le hs.le
  have b1 := Nat.mul_le_mul a1 a1
  have b2 := Nat.mul_le_mul a2 a2
  have c1 : H * s * m ≤ T * T * (3 * (T * T)) := Nat.mul_le_mul a2 hm.le
  have t1 : T ^ 1 ≤ T ^ 6 := Nat.pow_le_pow_right hT (by norm_num)
  have t2 : T ^ 2 ≤ T ^ 6 := Nat.pow_le_pow_right hT (by norm_num)
  have t3 : T ^ 3 ≤ T ^ 6 := Nat.pow_le_pow_right hT (by norm_num)
  have t4 : T ^ 4 ≤ T ^ 6 := Nat.pow_le_pow_right hT (by norm_num)
  rw [show T * (3 * (T * T)) * (T * (3 * (T * T))) = 9 * T ^ 6 by ring] at b1
  rw [show T * T * (T * T) = T ^ 4 by ring] at b2
  rw [show T * (3 * (T * T)) = 3 * T ^ 3 by ring] at a1
  rw [show T * T = T ^ 2 by ring] at a2
  rw [show T * T * (3 * (T * T)) = 3 * T ^ 4 by ring] at c1
  rw [pow_one] at t1
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

namespace Ctx

section Lemma4

variable {s m w α β γ T H : ℕ} (t : Ctx s m w α β γ T H)
include t

/-- `(★)` grouped for Lemma 4: `T s^α m^β w^γ = H σ_s σ_m σ_w`. -/
theorem star4 : T * s ^ α * m ^ β * w ^ γ = H * gs s α * gs m β * gs w γ :=
  eq_perm t.hN (by ring) (by ring)

/-- Lemma 4 (with the constant of the remark): `w ≤ 27 T⁶`. -/
theorem w_le (hs : s ∣ H / Nat.gcd H T) (hmw : m < w) : w ≤ 27 * T ^ 6 := by
  have hs3 := t.p3
  have hm3 := t.q3
  have hw3 := t.r3
  have hγ : 1 ≤ γ := by have := t.hc; omega
  have hwp := t.hr
  have hsT := t.s_lt_T hs
  have hmT := t.m_lt hs hmw
  have hHT := t.HT
  have hH1 := t.Hpos
  have hHo := t.garcia.1
  have hso := t.hpo
  have hmo := t.hqo
  have e0 := t.star4
  have bnd := l4_bounds hHT hsT hmT
  -- Step 0: `K = T s^α m^β − H σ_s σ_m > 0` and `K (w − 1) < H σ_s σ_m`
  have hP : H * gs s α * gs m β < T * s ^ α * m ^ β := by
    have h1 : H * gs s α * gs m β * w ^ γ < H * gs s α * gs m β * gs w γ :=
      Nat.mul_lt_mul_of_pos_left (pow_lt_gs w γ hγ)
        (Nat.mul_pos (Nat.mul_pos hH1 (gs_pos s α)) (gs_pos m β))
    rw [← e0] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  obtain ⟨K, hK⟩ : ∃ K, T * s ^ α * m ^ β = H * gs s α * gs m β + K :=
    ⟨T * s ^ α * m ^ β - H * gs s α * gs m β, by omega⟩
  have hKw : K * (w - 1) < H * gs s α * gs m β := by
    have h2 := gs_mul_lt w γ (by omega)
    have h3 : (w - 1) * (T * s ^ α * m ^ β) * w ^ γ < w * (H * gs s α * gs m β) * w ^ γ := by
      calc (w - 1) * (T * s ^ α * m ^ β) * w ^ γ
          = (w - 1) * (T * s ^ α * m ^ β * w ^ γ) := by ring
        _ = (w - 1) * (H * gs s α * gs m β * gs w γ) := by rw [e0]
        _ = H * gs s α * gs m β * ((w - 1) * gs w γ) := by ring
        _ < H * gs s α * gs m β * (w * w ^ γ) :=
            Nat.mul_lt_mul_of_pos_left h2
              (Nat.mul_pos (Nat.mul_pos hH1 (gs_pos s α)) (gs_pos m β))
        _ = w * (H * gs s α * gs m β) * w ^ γ := by ring
    have h4 := Nat.lt_of_mul_lt_mul_right h3
    rw [hK] at h4
    obtain ⟨w', hw'⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
    rw [hw', Nat.add_sub_cancel] at h4 ⊢
    have e1 : w' * (H * gs s α * gs m β + K) = w' * (H * gs s α * gs m β) + K * w' := by ring
    have e2 : (w' + 1) * (H * gs s α * gs m β) =
        w' * (H * gs s α * gs m β) + H * gs s α * gs m β := by ring
    omega
  -- Step 2: `J₂ = T(s − 1)(m − 1) − Hsm` is odd, so it is not `0`
  have hJ : T * (s - 1) * (m - 1) ≠ H * s * m := by
    intro h
    have h1 : 2 ∣ T * (s - 1) * (m - 1) :=
      Dvd.dvd.mul_right (Dvd.dvd.mul_left (by omega : 2 ∣ s - 1) T) (m - 1)
    have h2 : (H * s * m) % 2 = 1 :=
      Nat.odd_iff.1 (((Nat.odd_iff.2 hHo).mul (Nat.odd_iff.2 hso)).mul (Nat.odd_iff.2 hmo))
    omega
  obtain ⟨s₁, rfl⟩ : ∃ s₁, s = s₁ + 1 := ⟨s - 1, by omega⟩
  obtain ⟨m₁, rfl⟩ : ∃ m₁, m = m₁ + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hJ
  have hg1 : s₁ * gs (s₁ + 1) α + 1 = (s₁ + 1) * (s₁ + 1) ^ α := by
    have h := gs_geom (s₁ + 1) (by omega) α
    rw [Nat.add_sub_cancel] at h
    rw [h]
    ring
  have hg2 : m₁ * gs (m₁ + 1) β + 1 = (m₁ + 1) * (m₁ + 1) ^ β := by
    have h := gs_geom (m₁ + 1) (by omega) β
    rw [Nat.add_sub_cancel] at h
    rw [h]
    ring
  -- Step 1
  have hid := l4_ident hg1 hg2 hK
  have hS0 : 0 < (s₁ + 1) ^ α := pow_pos (by omega) α
  have hM0 : 0 < (m₁ + 1) ^ β := pow_pos (by omega) β
  rcases Nat.lt_or_gt_of_ne hJ with hJ' | hJ'
  · -- `J₂ ≤ −1`: `s^α m^β < H (s^(α+1) + m^(β+1))`
    have e3 : T * s₁ * m₁ * ((s₁ + 1) ^ α * (m₁ + 1) ^ β) + (s₁ + 1) ^ α * (m₁ + 1) ^ β ≤
        H * (s₁ + 1) * (m₁ + 1) * ((s₁ + 1) ^ α * (m₁ + 1) ^ β) := by
      have h := Nat.mul_le_mul_right ((s₁ + 1) ^ α * (m₁ + 1) ^ β)
        (show T * s₁ * m₁ + 1 ≤ H * (s₁ + 1) * (m₁ + 1) by omega)
      rwa [add_mul, one_mul] at h
    have hdag : (s₁ + 1) ^ α * (m₁ + 1) ^ β <
        H * ((s₁ + 1) * (s₁ + 1) ^ α + (m₁ + 1) * (m₁ + 1) ^ β) := by omega
    rcases le_or_gt ((s₁ + 1) * (s₁ + 1) ^ α) ((m₁ + 1) * (m₁ + 1) ^ β) with hXX | hXX
    · -- `s^(α+1) ≤ m^(β+1)`: `s^α < 2Hm`, so `σ_s < 3Hm`
      have hS2 : (s₁ + 1) ^ α < 2 * (H * (m₁ + 1)) := by
        have h5 : (s₁ + 1) ^ α * (m₁ + 1) ^ β < 2 * (H * (m₁ + 1)) * (m₁ + 1) ^ β := by
          calc (s₁ + 1) ^ α * (m₁ + 1) ^ β
              < H * ((s₁ + 1) * (s₁ + 1) ^ α + (m₁ + 1) * (m₁ + 1) ^ β) := hdag
            _ ≤ H * ((m₁ + 1) * (m₁ + 1) ^ β + (m₁ + 1) * (m₁ + 1) ^ β) :=
                Nat.mul_le_mul_left H (by omega)
            _ = 2 * (H * (m₁ + 1)) * (m₁ + 1) ^ β := by ring
        exact Nat.lt_of_mul_lt_mul_right h5
      have hσ1 : gs (s₁ + 1) α < 3 * (H * (m₁ + 1)) := by
        have := gs_lt_three_halves (s₁ + 1) α (by omega)
        omega
      by_cases hc : H < w ∧ gs (s₁ + 1) α < w
      · obtain ⟨hcH, hcσ⟩ := hc
        -- `w^γ ∣ σ_m`: `w` divides none of `H`, `σ_s`, `σ_w`
        have hWσ : w ^ γ ∣ gs (m₁ + 1) β := by
          have hdiv : w ^ γ ∣ H * gs (s₁ + 1) α * gs w γ * gs (m₁ + 1) β := by
            have h := dvd_mul_left (w ^ γ) (T * (s₁ + 1) ^ α * (m₁ + 1) ^ β)
            rw [e0] at h
            rwa [show H * gs (s₁ + 1) α * gs (m₁ + 1) β * gs w γ =
              H * gs (s₁ + 1) α * gs w γ * gs (m₁ + 1) β by ring] at h
          have hcop : Nat.Coprime (w ^ γ) (H * gs (s₁ + 1) α * gs w γ) := by
            apply Nat.Coprime.pow_left
            refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_
            · exact (Nat.Prime.coprime_iff_not_dvd hwp).2
                (fun h => absurd (Nat.le_of_dvd hH1 h) (by omega))
            · exact (Nat.Prime.coprime_iff_not_dvd hwp).2
                (fun h => absurd (Nat.le_of_dvd (gs_pos _ _) h) (by omega))
            · exact (gs_coprime w γ).symm
          exact hcop.dvd_of_dvd_mul_left hdiv
        -- `m^β ∣ H σ_s σ_w`
        have hMd : (m₁ + 1) ^ β ∣ H * gs (s₁ + 1) α * gs w γ := by
          have h : (m₁ + 1) ^ β ∣ T * (s₁ + 1) ^ α * (m₁ + 1) ^ β * w ^ γ :=
            ⟨T * (s₁ + 1) ^ α * w ^ γ, by ring⟩
          rw [e0] at h
          have h' : (m₁ + 1) ^ β ∣ gs (m₁ + 1) β * (H * gs (s₁ + 1) α * gs w γ) := by
            rwa [show H * gs (s₁ + 1) α * gs (m₁ + 1) β * gs w γ =
              gs (m₁ + 1) β * (H * gs (s₁ + 1) α * gs w γ) by ring] at h
          exact (Nat.Coprime.pow_left β (gs_coprime (m₁ + 1) β).symm).dvd_of_dvd_mul_left h'
        have h6 := wsub (by omega) hw3 hγ hWσ hMd (Nat.mul_pos hH1 (gs_pos _ _))
        have h7 : (m₁ + 1) * (H * gs (s₁ + 1) α) ≤ 3 * (H * (m₁ + 1) * (H * (m₁ + 1))) := by
          calc (m₁ + 1) * (H * gs (s₁ + 1) α) = (m₁ + 1) * H * gs (s₁ + 1) α := by ring
            _ ≤ (m₁ + 1) * H * (3 * (H * (m₁ + 1))) := Nat.mul_le_mul_left _ hσ1.le
            _ = 3 * (H * (m₁ + 1) * (H * (m₁ + 1))) := by ring
        have := bnd.2.1
        omega
      · have h8 : w ≤ 3 * (H * (m₁ + 1)) := by
          rcases not_and_or.mp hc with h | h
          · have : H ≤ H * (m₁ + 1) := Nat.le_mul_of_pos_right H (by omega)
            omega
          · omega
        have := bnd.2.2.2.1
        omega
    · -- `m^(β+1) < s^(α+1)`: `m^β < 2Hs`, so `σ_m < 3Hs`
      have hM2 : (m₁ + 1) ^ β < 2 * (H * (s₁ + 1)) := by
        have h5 : (m₁ + 1) ^ β * (s₁ + 1) ^ α < 2 * (H * (s₁ + 1)) * (s₁ + 1) ^ α := by
          calc (m₁ + 1) ^ β * (s₁ + 1) ^ α = (s₁ + 1) ^ α * (m₁ + 1) ^ β := by ring
            _ < H * ((s₁ + 1) * (s₁ + 1) ^ α + (m₁ + 1) * (m₁ + 1) ^ β) := hdag
            _ ≤ H * ((s₁ + 1) * (s₁ + 1) ^ α + (s₁ + 1) * (s₁ + 1) ^ α) :=
                Nat.mul_le_mul_left H (by omega)
            _ = 2 * (H * (s₁ + 1)) * (s₁ + 1) ^ α := by ring
        exact Nat.lt_of_mul_lt_mul_right h5
      have hσ2 : gs (m₁ + 1) β < 3 * (H * (s₁ + 1)) := by
        have := gs_lt_three_halves (m₁ + 1) β (by omega)
        omega
      by_cases hc : H < w ∧ gs (m₁ + 1) β < w
      · obtain ⟨hcH, hcσ⟩ := hc
        have hWσ : w ^ γ ∣ gs (s₁ + 1) α := by
          have hdiv : w ^ γ ∣ H * gs (m₁ + 1) β * gs w γ * gs (s₁ + 1) α := by
            have h := dvd_mul_left (w ^ γ) (T * (s₁ + 1) ^ α * (m₁ + 1) ^ β)
            rw [e0] at h
            rwa [show H * gs (s₁ + 1) α * gs (m₁ + 1) β * gs w γ =
              H * gs (m₁ + 1) β * gs w γ * gs (s₁ + 1) α by ring] at h
          have hcop : Nat.Coprime (w ^ γ) (H * gs (m₁ + 1) β * gs w γ) := by
            apply Nat.Coprime.pow_left
            refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_
            · exact (Nat.Prime.coprime_iff_not_dvd hwp).2
                (fun h => absurd (Nat.le_of_dvd hH1 h) (by omega))
            · exact (Nat.Prime.coprime_iff_not_dvd hwp).2
                (fun h => absurd (Nat.le_of_dvd (gs_pos _ _) h) (by omega))
            · exact (gs_coprime w γ).symm
          exact hcop.dvd_of_dvd_mul_left hdiv
        have hSd : (s₁ + 1) ^ α ∣ H * gs (m₁ + 1) β * gs w γ := by
          have h : (s₁ + 1) ^ α ∣ T * (s₁ + 1) ^ α * (m₁ + 1) ^ β * w ^ γ :=
            ⟨T * (m₁ + 1) ^ β * w ^ γ, by ring⟩
          rw [e0] at h
          have h' : (s₁ + 1) ^ α ∣ gs (s₁ + 1) α * (H * gs (m₁ + 1) β * gs w γ) := by
            rwa [show H * gs (s₁ + 1) α * gs (m₁ + 1) β * gs w γ =
              gs (s₁ + 1) α * (H * gs (m₁ + 1) β * gs w γ) by ring] at h
          exact (Nat.Coprime.pow_left α (gs_coprime (s₁ + 1) α).symm).dvd_of_dvd_mul_left h'
        have h6 := wsub (by omega) hw3 hγ hWσ hSd (Nat.mul_pos hH1 (gs_pos _ _))
        have h7 : (s₁ + 1) * (H * gs (m₁ + 1) β) ≤ 3 * (H * (s₁ + 1) * (H * (s₁ + 1))) := by
          calc (s₁ + 1) * (H * gs (m₁ + 1) β) = (s₁ + 1) * H * gs (m₁ + 1) β := by ring
            _ ≤ (s₁ + 1) * H * (3 * (H * (s₁ + 1))) := Nat.mul_le_mul_left _ hσ2.le
            _ = 3 * (H * (s₁ + 1) * (H * (s₁ + 1))) := by ring
        have := bnd.2.2.1
        omega
      · have h8 : w ≤ 3 * (H * (s₁ + 1)) := by
          rcases not_and_or.mp hc with h | h
          · have : H ≤ H * (s₁ + 1) := Nat.le_mul_of_pos_right H (by omega)
            omega
          · omega
        have := bnd.2.2.2.2.1
        omega
  · -- `J₂ ≥ 1`: `s^α m^β < (s − 1)(m − 1) K`, so `w − 1 < Hsm`
    have e3 : H * (s₁ + 1) * (m₁ + 1) * ((s₁ + 1) ^ α * (m₁ + 1) ^ β) +
        (s₁ + 1) ^ α * (m₁ + 1) ^ β ≤ T * s₁ * m₁ * ((s₁ + 1) ^ α * (m₁ + 1) ^ β) := by
      have h := Nat.mul_le_mul_right ((s₁ + 1) ^ α * (m₁ + 1) ^ β)
        (show H * (s₁ + 1) * (m₁ + 1) + 1 ≤ T * s₁ * m₁ by omega)
      rwa [add_mul, one_mul] at h
    have e4 : 2 * H ≤ H * ((s₁ + 1) * (s₁ + 1) ^ α + (m₁ + 1) * (m₁ + 1) ^ β) := by
      have h1 : 1 ≤ (s₁ + 1) * (s₁ + 1) ^ α := Nat.mul_pos (by omega) hS0
      have h2 : 1 ≤ (m₁ + 1) * (m₁ + 1) ^ β := Nat.mul_pos (by omega) hM0
      calc 2 * H = H * 2 := by ring
        _ ≤ H * ((s₁ + 1) * (s₁ + 1) ^ α + (m₁ + 1) * (m₁ + 1) ^ β) :=
            Nat.mul_le_mul_left H (by omega)
    have hSMK : (s₁ + 1) ^ α * (m₁ + 1) ^ β < s₁ * m₁ * K := by omega
    have hs1 : 0 < s₁ := by omega
    have hm1 : 0 < m₁ := by omega
    have h5 : s₁ * m₁ * (K * (w - 1)) < s₁ * m₁ * (H * gs (s₁ + 1) α * gs (m₁ + 1) β) :=
      Nat.mul_lt_mul_of_pos_left hKw (Nat.mul_pos hs1 hm1)
    have h6 : s₁ * gs (s₁ + 1) α * (m₁ * gs (m₁ + 1) β) <
        (s₁ + 1) * (s₁ + 1) ^ α * ((m₁ + 1) * (m₁ + 1) ^ β) :=
      Nat.mul_lt_mul'' (by omega) (by omega)
    have h7 : (w - 1) * ((s₁ + 1) ^ α * (m₁ + 1) ^ β) <
        H * (s₁ + 1) * (m₁ + 1) * ((s₁ + 1) ^ α * (m₁ + 1) ^ β) := by
      calc (w - 1) * ((s₁ + 1) ^ α * (m₁ + 1) ^ β)
          ≤ (w - 1) * (s₁ * m₁ * K) := Nat.mul_le_mul_left _ hSMK.le
        _ = s₁ * m₁ * (K * (w - 1)) := by ring
        _ < s₁ * m₁ * (H * gs (s₁ + 1) α * gs (m₁ + 1) β) := h5
        _ = H * (s₁ * gs (s₁ + 1) α * (m₁ * gs (m₁ + 1) β)) := by ring
        _ < H * ((s₁ + 1) * (s₁ + 1) ^ α * ((m₁ + 1) * (m₁ + 1) ^ β)) :=
            Nat.mul_lt_mul_of_pos_left h6 hH1
        _ = H * (s₁ + 1) * (m₁ + 1) * ((s₁ + 1) ^ α * (m₁ + 1) ^ β) := by ring
    have h8 := Nat.lt_of_mul_lt_mul_right h7
    have := bnd.1
    omega

/-- Lemma 4: `w < 41 T⁶`. -/
theorem w_lt (hs : s ∣ H / Nat.gcd H T) (hmw : m < w) : w < 41 * T ^ 6 := by
  have h := t.w_le hs hmw
  have : 1 ≤ T ^ 6 := Nat.one_le_pow _ _ t.Tpos
  omega

end Lemma4

end Ctx

end OreH3

/-!
# Part D: the size inequality (S), and the bound of a job

Lemma 6. Put `X = p^(a+1)`, `Y = q^(b+1)`, `Z = r^(c+1)`, `P = pqr·H` and
`Q = (p − 1)(q − 1)(r − 1)·T`. Multiplying the setting by `pqr (p − 1)(q − 1)(r − 1)` gives
`P (X − 1)(Y − 1)(Z − 1) = Q·XYZ`. For `X ≤ Y ≤ Z`, `E = P − Q` is at least 1, and
* `E·XYZ = P (XY + YZ + ZX − X − Y − Z + 1) < 3P·YZ`, so `X < 3P`;
* `(XE − P)·YZ = P (X − 1)(Y + Z − 1)`, so `Y < 2PX`;
* `(XYE − P (X + Y − 1))·Z = P (X − 1)(Y − 1)`, so `Z < PXY`.

Hence `XYZ < P X² Y² < 4 P³ X⁴ < 324 P⁷`, that is

  `p^(a+1) q^(b+1) r^(c+1) < 324 (pqrH)^7`.          (S)

The bound `x` of a job (G2_pinK.lean) comes either from the role bound of the prime itself, or from (S) with
`H < T`, the role bounds of the other two primes and their least values (`3`, or `5` for an odd exponent,
since such a prime is `1 mod 4`). `sizeOK` is the kernel's check and `sizeOK_sound` its soundness.
-/

namespace OreH3

/-- (S) for sorted numbers, over `ℤ`. -/
theorem size_sorted {X Y Z P Q : ℤ} (hX : 2 ≤ X) (hXY : X ≤ Y) (hYZ : Y ≤ Z) (hP : 0 < P)
    (h : P * ((X - 1) * (Y - 1) * (Z - 1)) = Q * (X * Y * Z)) : X * Y * Z < 324 * P ^ 7 := by
  have hY : 2 ≤ Y := le_trans hX hXY
  have hZ : 2 ≤ Z := le_trans hY hYZ
  have hA : (P - Q) * (X * Y * Z) = P * (X * Y + Y * Z + Z * X - X - Y - Z + 1) := by
    linear_combination h
  have hS : 0 < X * Y + Y * Z + Z * X - X - Y - Z + 1 := by nlinarith
  have hYZ0 : 0 < Y * Z := mul_pos (by linarith) (by linarith)
  have hXYZ : 0 < X * Y * Z := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hE : 1 ≤ P - Q := by
    by_contra hc
    replace hc := not_le.mp hc
    nlinarith [mul_pos hP hS, mul_nonneg (show (0 : ℤ) ≤ Q - P by linarith) hXYZ.le]
  -- `X < 3P`
  have h3S : X * Y + Y * Z + Z * X - X - Y - Z + 1 < 3 * (Y * Z) := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ Y by linarith) (show (0 : ℤ) ≤ Z - X by linarith),
      mul_nonneg (show (0 : ℤ) ≤ Z by linarith) (show (0 : ℤ) ≤ Y - X by linarith)]
  have h3 : X * (P - Q) < 3 * P := by
    have hlt : (X * (P - Q)) * (Y * Z) < (3 * P) * (Y * Z) := by
      nlinarith [mul_lt_mul_of_pos_left h3S hP]
    exact lt_of_mul_lt_mul_right hlt hYZ0.le
  have hX3 : X < 3 * P := by
    nlinarith [mul_le_mul_of_nonneg_left hE (show (0 : ℤ) ≤ X by linarith)]
  -- `Y < 2PX`
  have hF : (X * (P - Q) - P) * (Y * Z) = P * ((X - 1) * (Y + Z - 1)) := by
    linear_combination hA
  have hF1 : 1 ≤ X * (P - Q) - P := by
    by_contra hc
    replace hc := not_le.mp hc
    nlinarith [mul_pos hP (mul_pos (show (0 : ℤ) < X - 1 by linarith)
      (show (0 : ℤ) < Y + Z - 1 by linarith)),
      mul_nonneg (show (0 : ℤ) ≤ -(X * (P - Q) - P) by linarith) hYZ0.le]
  have hY2 : Y < 2 * P * X := by
    have i1 : (X - 1) * (Y + Z - 1) < X * (2 * Z) := by nlinarith
    have h1 : (X * (P - Q) - P) * Y * Z < (2 * P * X) * Z := by
      rw [mul_assoc, hF]
      nlinarith [mul_lt_mul_of_pos_left i1 hP]
    have h2 : (X * (P - Q) - P) * Y < 2 * P * X := lt_of_mul_lt_mul_right h1 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hF1 (show (0 : ℤ) ≤ Y by linarith)]
  -- `Z < PXY`
  have hG : (X * Y * (P - Q) - P * (X + Y - 1)) * Z = P * ((X - 1) * (Y - 1)) := by
    linear_combination hA
  have hG1 : 1 ≤ X * Y * (P - Q) - P * (X + Y - 1) := by
    by_contra hc
    replace hc := not_le.mp hc
    nlinarith [mul_pos hP (mul_pos (show (0 : ℤ) < X - 1 by linarith)
      (show (0 : ℤ) < Y - 1 by linarith)),
      mul_nonneg (show (0 : ℤ) ≤ -(X * Y * (P - Q) - P * (X + Y - 1)) by linarith)
        (show (0 : ℤ) ≤ Z by linarith)]
  have hZ3 : Z < P * X * Y := by
    have h1 : Z ≤ (X * Y * (P - Q) - P * (X + Y - 1)) * Z := by
      nlinarith [mul_le_mul_of_nonneg_right hG1 (show (0 : ℤ) ≤ Z by linarith)]
    have h2 : P * ((X - 1) * (Y - 1)) < P * X * Y := by
      nlinarith [mul_pos hP (show (0 : ℤ) < X + Y - 1 by linarith)]
    linarith
  -- the product
  have hXY0 : 0 < X * Y := mul_pos (by linarith) (by linarith)
  calc X * Y * Z < X * Y * (P * X * Y) := mul_lt_mul_of_pos_left hZ3 hXY0
    _ = P * (X * X) * (Y * Y) := by ring
    _ < P * (X * X) * ((2 * P * X) * (2 * P * X)) :=
        mul_lt_mul_of_pos_left (mul_self_lt_mul_self (by linarith) hY2)
          (mul_pos hP (mul_pos (by linarith) (by linarith)))
    _ = 4 * P ^ 3 * ((X * X) * (X * X)) := by ring
    _ < 4 * P ^ 3 * ((3 * P * (3 * P)) * (3 * P * (3 * P))) :=
        mul_lt_mul_of_pos_left
          (mul_self_lt_mul_self (mul_nonneg (by linarith) (by linarith))
            (mul_self_lt_mul_self (by linarith) hX3))
          (mul_pos (by norm_num) (pow_pos hP 3))
    _ = 324 * P ^ 7 := by ring

/-- (S) in any order, over `ℤ`. -/
theorem size_int {X Y Z P Q : ℤ} (hX : 2 ≤ X) (hY : 2 ≤ Y) (hZ : 2 ≤ Z) (hP : 0 < P)
    (h : P * ((X - 1) * (Y - 1) * (Z - 1)) = Q * (X * Y * Z)) : X * Y * Z < 324 * P ^ 7 := by
  rcases le_total X Y with hxy | hxy <;> rcases le_total Y Z with hyz | hyz <;>
    rcases le_total X Z with hxz | hxz
  · exact size_sorted hX hxy hyz hP h
  · exact size_sorted hX hxy hyz hP h
  · have := size_sorted (X := X) (Y := Z) (Z := Y) hX hxz hyz hP (Q := Q) (by linear_combination h)
    linarith
  · have := size_sorted (X := Z) (Y := X) (Z := Y) hZ hxz hxy hP (Q := Q) (by linear_combination h)
    linarith
  · have := size_sorted (X := Y) (Y := X) (Z := Z) hY hxy hxz hP (Q := Q) (by linear_combination h)
    linarith
  · have := size_sorted (X := Y) (Y := Z) (Z := X) hY hyz hxz hP (Q := Q) (by linear_combination h)
    linarith
  · have := size_sorted (X := Z) (Y := Y) (Z := X) hZ hyz hxy hP (Q := Q) (by linear_combination h)
    linarith
  · have := size_sorted (X := Z) (Y := Y) (Z := X) hZ hyz hxy hP (Q := Q) (by linear_combination h)
    linarith

/-- (S) over `ℕ`, with `X + 1`, `Y + 1`, `Z + 1` in place of `X`, `Y`, `Z`. -/
theorem size_nat {X Y Z P Q : ℕ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hP : 0 < P)
    (h : P * (X * Y * Z) = Q * ((X + 1) * (Y + 1) * (Z + 1))) :
    (X + 1) * (Y + 1) * (Z + 1) < 324 * P ^ 7 := by
  have h' : (P : ℤ) * ((X : ℤ) * Y * Z) = (Q : ℤ) * (((X : ℤ) + 1) * ((Y : ℤ) + 1) * ((Z : ℤ) + 1)) := by
    exact_mod_cast h
  have := size_int (X := (X : ℤ) + 1) (Y := (Y : ℤ) + 1) (Z := (Z : ℤ) + 1) (P := P) (Q := Q)
    (by omega) (by omega) (by omega) (by exact_mod_cast hP) (by linear_combination h')
  exact_mod_cast this

/-- Lemma 6, inequality (S): `p^(a+1) q^(b+1) r^(c+1) < 324 (pqrH)^7`. -/
theorem Ctx.sizeS {p q r a b c T H : ℕ} (t : Ctx p q r a b c T H) :
    p ^ (a + 1) * q ^ (b + 1) * r ^ (c + 1) < 324 * (p * q * r * H) ^ 7 := by
  have hp := t.p3
  have hq := t.q3
  have hr := t.r3
  have e1 := gs_geom p (by omega) a
  have e2 := gs_geom q (by omega) b
  have e3 := gs_geom r (by omega) c
  have h := size_nat (X := (p - 1) * gs p a) (Y := (q - 1) * gs q b) (Z := (r - 1) * gs r c)
    (P := p * q * r * H) (Q := (p - 1) * (q - 1) * (r - 1) * T)
    (Nat.mul_pos (by omega) (gs_pos p a)) (Nat.mul_pos (by omega) (gs_pos q b))
    (Nat.mul_pos (by omega) (gs_pos r c))
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) t.Hpos) (by
      rw [e1, e2, e3]
      calc p * q * r * H * ((p - 1) * gs p a * ((q - 1) * gs q b) * ((r - 1) * gs r c))
          = (p - 1) * (q - 1) * (r - 1) * (p * q * r) * (gs p a * gs q b * gs r c * H) := by ring
        _ = (p - 1) * (q - 1) * (r - 1) * (p * q * r) * (p ^ a * q ^ b * r ^ c * T) := by
          rw [t.hN]
        _ = (p - 1) * (q - 1) * (r - 1) * T * (p ^ (a + 1) * q ^ (b + 1) * r ^ (c + 1)) := by ring)
  rwa [e1, e2, e3] at h

/-! ## The bound of a job -/

/-- The least value of a prime with exponent `f`: `3`, or `5` for odd `f` (such a prime is `1 mod 4`). -/
def lmin (f : ℕ) : ℕ := 3 + 2 * (f % 2)

theorem lmin_le {u f : ℕ} (hu : 3 ≤ u) (h4 : f % 2 = 1 → u % 4 = 1) : lmin f ≤ u := by
  unfold lmin
  rcases Nat.mod_two_eq_zero_or_one f with h | h
  · rw [h]
    omega
  · have := h4 h
    rw [h]
    omega

/-- The kernel's check of a job's bound `x` for the prime `ℓ` with exponent `e`: its own role bound `Bl`,
or (S) with `H < T`, the role bounds `Bu`, `Bv` and the least values of the other two primes. -/
def sizeOK (e f g T Bl Bu Bv x : ℕ) : Bool :=
  Nat.ble Bl (x + 1) ||
    (Nat.ble 7 e && Nat.ble (324 * T ^ 7 * Bu ^ (6 - f) * Bv ^ (6 - g))
      ((x + 1) ^ (e - 6) * lmin f ^ (f - 6) * lmin g ^ (g - 6)))

/-- The bound from (S), for a prime `ℓ` with exponent `e ≥ 7`. -/
theorem size_bound {ℓ u v e f g H T x Bu Bv : ℕ} (hu0 : 0 < u) (hv0 : 0 < v)
    (hS : ℓ ^ (e + 1) * u ^ (f + 1) * v ^ (g + 1) < 324 * (ℓ * u * v * H) ^ 7)
    (he : 7 ≤ e) (hu : u < Bu) (hv : v < Bv) (hlu : lmin f ≤ u) (hlv : lmin g ≤ v) (hH : H < T)
    (hk : 324 * T ^ 7 * Bu ^ (6 - f) * Bv ^ (6 - g) ≤
      (x + 1) ^ (e - 6) * lmin f ^ (f - 6) * lmin g ^ (g - 6)) : ℓ ≤ x := by
  by_contra hlx
  replace hlx := not_le.mp hlx
  have hl7 : ℓ ^ (e + 1) = ℓ ^ 7 * ℓ ^ (e - 6) := by
    rw [← pow_add]
    congr 1
    omega
  have hu7 : u ^ (f + 1) * u ^ (6 - f) = u ^ 7 * u ^ (f - 6) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hv7 : v ^ (g + 1) * v ^ (6 - g) = v ^ 7 * v ^ (g - 6) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have h1 : (ℓ ^ (e - 6) * u ^ (f - 6) * v ^ (g - 6)) * (ℓ ^ 7 * u ^ 7 * v ^ 7) <
      (324 * H ^ 7 * u ^ (6 - f) * v ^ (6 - g)) * (ℓ ^ 7 * u ^ 7 * v ^ 7) := by
    calc (ℓ ^ (e - 6) * u ^ (f - 6) * v ^ (g - 6)) * (ℓ ^ 7 * u ^ 7 * v ^ 7)
        = (ℓ ^ 7 * ℓ ^ (e - 6)) * (u ^ 7 * u ^ (f - 6)) * (v ^ 7 * v ^ (g - 6)) := by ring
      _ = ℓ ^ (e + 1) * (u ^ (f + 1) * u ^ (6 - f)) * (v ^ (g + 1) * v ^ (6 - g)) := by
        rw [hl7, hu7, hv7]
      _ = (ℓ ^ (e + 1) * u ^ (f + 1) * v ^ (g + 1)) * (u ^ (6 - f) * v ^ (6 - g)) := by ring
      _ < (324 * (ℓ * u * v * H) ^ 7) * (u ^ (6 - f) * v ^ (6 - g)) :=
        Nat.mul_lt_mul_of_pos_right hS (Nat.mul_pos (pow_pos hu0 _) (pow_pos hv0 _))
      _ = (324 * H ^ 7 * u ^ (6 - f) * v ^ (6 - g)) * (ℓ ^ 7 * u ^ 7 * v ^ 7) := by ring
  have h2 := Nat.lt_of_mul_lt_mul_right h1
  have h3 : (x + 1) ^ (e - 6) * lmin f ^ (f - 6) * lmin g ^ (g - 6) ≤
      ℓ ^ (e - 6) * u ^ (f - 6) * v ^ (g - 6) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hlx _) (Nat.pow_le_pow_left hlu _))
      (Nat.pow_le_pow_left hlv _)
  have h4 : 324 * H ^ 7 * u ^ (6 - f) * v ^ (6 - g) ≤ 324 * T ^ 7 * Bu ^ (6 - f) * Bv ^ (6 - g) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH.le _))
      (Nat.pow_le_pow_left hu.le _)) (Nat.pow_le_pow_left hv.le _)
  exact lt_irrefl _ (lt_of_le_of_lt h3 (lt_of_lt_of_le h2 (le_trans h4 hk)))

/-- Soundness of `sizeOK`: the prime `ℓ` of `Ctx ℓ u v e f g T H` is at most `x`. -/
theorem sizeOK_sound {ℓ u v e f g T H Bl Bu Bv x : ℕ} (t : Ctx ℓ u v e f g T H) (hl : ℓ < Bl)
    (hu : u < Bu) (hv : v < Bv) (hk : sizeOK e f g T Bl Bu Bv x = true) : ℓ ≤ x := by
  simp only [sizeOK, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hk
  rcases hk with h | ⟨he, hb⟩
  · omega
  · obtain ⟨-, -, h4u, h4v⟩ := t.garcia
    have hq := t.q3
    have hr := t.r3
    exact size_bound (by omega) (by omega) t.sizeS he hu hv (lmin_le hq h4u) (lmin_le hr h4v) t.HT hb

end OreH3

/-!
# Part E: the ℓ-adic lemmas

Let `ℓ` be one of the three primes, with exponent `e`, and `u, v` the other two, with exponents
`f, g`. Put `G_u = gcd(ℓ − 1, f + 1)`. Say `u` is *pinned* by `ℓ` to depth `L` when `u ≢ 1 (mod ℓ)`
and `u^(G_u) ≡ 1 (mod ℓ^L)`.

* `lte_pin` (LTE): if `v_ℓ(σ(u^f)) ≥ v_ℓ(f + 1) + k` with `k ≥ 1`, then `u` is pinned to depth `k`.
* `Ctx.balance`: `v_ℓ(σ_u) + v_ℓ(σ_v) + v_ℓ(H) = e + v_ℓ(T)`; `Ctx.vH_le`: `v_ℓ(H) ≤ h` when
  `T ≤ ℓ^(h+1)`.
* `Ctx.kappa`: a divisor `Q` of `σ(ℓ^e)` coprime to `T` is `u^x v^y`, so `Q^(ℓ−1) ≡ 1 (mod ℓ^k)`
  when `u^(ℓ−1)` and `v^(ℓ−1)` are.
* `Ctx.pin`: one of `u, v` is pinned to depth `L`, where `L ≤ E'` if one `G` is `1`, `L ≤ ⌈E'/2⌉`,
  or `L ≤ E' − κ`, with `E' = e + v_ℓ(T) − h − v_ℓ(f+1) − v_ℓ(g+1)`. `Ctx.noroot`: if both `G` are
  `1`, then `E' ≤ 0`.
* The tiers: `pinned_two` (`G = 2`: `ℓ^L ∣ u + 1`), `size_of_modEq`, `pinned_order` and
  `pinned_lift` (from `hensel_unique`), `lift_kill`, and `roots_complete` (at most `G` roots of
  `ρ^G = 1` in `ZMod ℓ`).
-/

namespace OreH3

/-- `u` is pinned by `ℓ` to depth `L` with exponent `G`: `u ≢ 1 (mod ℓ)` and `u^G ≡ 1 (mod ℓ^L)`. -/
def Pinned (ℓ G L u : ℕ) : Prop := u % ℓ ≠ 1 ∧ u ^ G ≡ 1 [MOD ℓ ^ L]

theorem Pinned.mono {ℓ G L L' u : ℕ} (h : Pinned ℓ G L u) (hL : L' ≤ L) : Pinned ℓ G L' u :=
  ⟨h.1, Nat.ModEq.of_dvd (pow_dvd_pow ℓ hL) h.2⟩

/-- With `G = 1` nothing is pinned. -/
theorem not_pinned_one {ℓ L u : ℕ} (hℓ : 2 ≤ ℓ) (hL : 1 ≤ L) (h : Pinned ℓ 1 L u) : False := by
  obtain ⟨h1, h2⟩ := h
  rw [pow_one] at h2
  have h3 : u % ℓ = 1 % ℓ := Nat.ModEq.of_dvd (dvd_pow_self ℓ (by omega)) h2
  rw [Nat.mod_eq_of_lt (by omega : 1 < ℓ)] at h3
  exact h1 h3

theorem modEq_pow_of_dvd {u G N n : ℕ} (h : u ^ G ≡ 1 [MOD n]) (hd : G ∣ N) :
    u ^ N ≡ 1 [MOD n] := by
  obtain ⟨m, rfl⟩ := hd
  have h1 := h.pow m
  rwa [one_pow, ← pow_mul] at h1

/-- The size tier: `u^o ≡ 1 (mod ℓ^L)` with `u ≥ 2` gives `ℓ^L < u^o`. -/
theorem size_of_modEq {ℓ L u o : ℕ} (hu : 2 ≤ u) (ho : 1 ≤ o) (h : u ^ o ≡ 1 [MOD ℓ ^ L]) :
    ℓ ^ L < u ^ o := by
  have h1 : 2 ≤ u ^ o :=
    calc 2 ≤ u := hu
      _ = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ o := Nat.pow_le_pow_right (by omega) ho
  have h2 : ℓ ^ L ∣ u ^ o - 1 := (Nat.modEq_iff_dvd' (by omega)).1 h.symm
  have h3 := Nat.le_of_dvd (by omega) h2
  omega

/-- The `G = 2` tier: a pinned `u` is `≡ −1 (mod ℓ^L)`. -/
theorem pinned_two {ℓ L u : ℕ} (hℓ : ℓ.Prime) (hu : 1 ≤ u) (h : Pinned ℓ 2 L u) :
    ℓ ^ L ∣ u + 1 := by
  obtain ⟨h1, h2⟩ := h
  have e : u ^ 2 - 1 = (u - 1) * (u + 1) := by
    obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    have e2 : (v + 1) ^ 2 = v * (v + 1 + 1) + 1 := by ring
    rw [e2]
    simp only [Nat.add_sub_cancel]
  have hd : ℓ ^ L ∣ (u - 1) * (u + 1) := by
    rw [← e]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).1 h2.symm
  have hcop : Nat.Coprime (ℓ ^ L) (u - 1) := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd hℓ]
    intro hd'
    apply h1
    have h3 : 1 % ℓ = u % ℓ := (Nat.modEq_iff_dvd' hu).2 hd'
    rw [Nat.mod_eq_of_lt hℓ.one_lt] at h3
    exact h3.symm
  exact hcop.dvd_of_dvd_mul_left hd

/-- The lift tier's kill: `u ≡ ζ (mod M)` and `u < B ≤ ζ mod M` cannot both hold. -/
theorem lift_kill {M u ζ B : ℕ} (h : u ≡ ζ [MOD M]) (hu : u < B) (hB : B ≤ ζ % M) : False := by
  have h1 : u % M ≤ u := Nat.mod_le u M
  have h2 : u % M = ζ % M := h
  omega

section Hensel

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- Hensel uniqueness, the case `y < x`, from the lifting-the-exponent lemma. -/
theorem hensel_lt (hodd : Odd ℓ) {n x y L : ℕ} (hn : ¬ℓ ∣ n) (hn0 : n ≠ 0) (hx : ¬ℓ ∣ x)
    (hyx : y < x) (hxy : ℓ ∣ x - y) (hpow : ℓ ^ L ∣ x ^ n - y ^ n) : ℓ ^ L ∣ x - y := by
  have hv := padicValNat.pow_sub_pow hodd hyx hxy hx hn0
  rw [padicValNat.eq_zero_of_not_dvd hn, add_zero] at hv
  rw [padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hyx)]
  rw [padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left hyx hn0)), hv] at hpow
  exact hpow

/-- Hensel uniqueness: if `ℓ ∤ n`, `ℓ ∤ x`, `x ≡ y (mod ℓ)` and `x^n ≡ y^n (mod ℓ^L)`, then
`x ≡ y (mod ℓ^L)`. -/
theorem hensel_unique (hodd : Odd ℓ) {n x y L : ℕ} (hn : ¬ℓ ∣ n) (hn0 : n ≠ 0) (hx : ¬ℓ ∣ x)
    (hxy : x ≡ y [MOD ℓ]) (hpow : x ^ n ≡ y ^ n [MOD ℓ ^ L]) : x ≡ y [MOD ℓ ^ L] := by
  rcases lt_trichotomy x y with h | rfl | h
  · have hd : ℓ ∣ y - x := (Nat.modEq_iff_dvd' h.le).1 hxy
    have hy : ¬ℓ ∣ y := fun hd' =>
      hx (Nat.dvd_of_mod_eq_zero ((show x % ℓ = y % ℓ from hxy).trans (Nat.mod_eq_zero_of_dvd hd')))
    exact (Nat.modEq_iff_dvd' h.le).2 (hensel_lt hodd hn hn0 hy h hd
      ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left h.le n)).1 hpow))
  · exact Nat.ModEq.refl _
  · have hd : ℓ ∣ x - y := (Nat.modEq_iff_dvd' h.le).1 hxy.symm
    exact ((Nat.modEq_iff_dvd' h.le).2 (hensel_lt hodd hn hn0 hx h hd
      ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left h.le n)).1 hpow.symm))).symm

/-- If `ℓ − 1 = o m`, then `m ≠ 0` and `ℓ ∤ m`. -/
theorem not_dvd_cofactor {o m : ℕ} (hm : ℓ - 1 = o * m) : m ≠ 0 ∧ ¬ℓ ∣ m := by
  have hℓ2 := hℓ.out.two_le
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hm
    omega
  have ho0 : o ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hm
    omega
  have hml : m < ℓ := by
    have : m ≤ o * m := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero ho0)
    omega
  exact ⟨hm0, fun hd => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd) (by omega)⟩

/-- The order step: if `u ≡ ρ (mod ℓ)`, `ρ^o ≡ 1 (mod ℓ)` and `o ∣ ℓ − 1`, then `u^G ≡ 1 (mod ℓ^L)`
with `G ∣ ℓ − 1` gives `u^o ≡ 1 (mod ℓ^L)`. -/
theorem pinned_order (hodd : Odd ℓ) {G L u ρ o : ℕ} (hG : G ∣ ℓ - 1) (ho : o ∣ ℓ - 1)
    (hu : ¬ℓ ∣ u) (hρ : u ≡ ρ [MOD ℓ]) (hρo : ρ ^ o ≡ 1 [MOD ℓ]) (h : u ^ G ≡ 1 [MOD ℓ ^ L]) :
    u ^ o ≡ 1 [MOD ℓ ^ L] := by
  obtain ⟨m, hm⟩ := ho
  obtain ⟨hm0, hmd⟩ := not_dvd_cofactor hm
  have h1 : (u ^ o) ^ m ≡ 1 ^ m [MOD ℓ ^ L] := by
    rw [one_pow, ← pow_mul, ← hm]
    exact modEq_pow_of_dvd h hG
  exact hensel_unique hodd hmd hm0 (fun hd => hu (hℓ.out.dvd_of_dvd_pow hd)) ((hρ.pow o).trans hρo) h1

/-- The lift step: if `ζ ≡ u (mod ℓ)` and `ζ^(ℓ−1) ≡ 1 (mod ℓ^L)`, then `u^G ≡ 1 (mod ℓ^L)` with
`G ∣ ℓ − 1` gives `u ≡ ζ (mod ℓ^L)`. -/
theorem pinned_lift (hodd : Odd ℓ) {G L u ζ : ℕ} (hG : G ∣ ℓ - 1) (hu : ¬ℓ ∣ u)
    (hζ : u ≡ ζ [MOD ℓ]) (hζL : ζ ^ (ℓ - 1) ≡ 1 [MOD ℓ ^ L]) (h : u ^ G ≡ 1 [MOD ℓ ^ L]) :
    u ≡ ζ [MOD ℓ ^ L] := by
  obtain ⟨hm0, hmd⟩ := not_dvd_cofactor (o := 1) (m := ℓ - 1) (one_mul _).symm
  exact hensel_unique hodd hmd hm0 hu hζ ((modEq_pow_of_dvd h hG).trans hζL.symm)

/-- The LTE bound: if `v_ℓ(σ(u^f)) ≥ v_ℓ(f + 1) + k` with `k ≥ 1`, then `u` is pinned to depth `k`. -/
theorem lte_pin (hodd : Odd ℓ) {u f k : ℕ} (hu : 2 ≤ u) (hlu : ¬ℓ ∣ u) (hk : 1 ≤ k)
    (hv : padicValNat ℓ (f + 1) + k ≤ padicValNat ℓ (gs u f)) :
    Pinned ℓ (Nat.gcd (ℓ - 1) (f + 1)) k u := by
  have hℓ2 := hℓ.out.two_le
  have hgeo := gs_geom u (by omega) f
  have hσ0 : gs u f ≠ 0 := (gs_pos u f).ne'
  have hU : u ^ (f + 1) - 1 = (u - 1) * gs u f := by omega
  have hvU : padicValNat ℓ (u ^ (f + 1) - 1) =
      padicValNat ℓ (u - 1) + padicValNat ℓ (gs u f) := by
    rw [hU, padicValNat.mul (by omega) hσ0]
  have h1u : 1 < u := by omega
  by_cases h1 : u % ℓ = 1
  · exfalso
    have hd : ℓ ∣ u - 1 := by
      have h2 := Nat.dvd_sub_mod (n := ℓ) u
      rwa [h1] at h2
    have h2 := padicValNat.pow_sub_pow hodd h1u hd hlu (n := f + 1) (by omega)
    rw [one_pow] at h2
    omega
  · refine ⟨h1, ?_⟩
    have hnd : ¬ℓ ∣ u - 1 := by
      intro hd
      apply h1
      have h3 : 1 % ℓ = u % ℓ := (Nat.modEq_iff_dvd' (by omega)).2 hd
      rw [Nat.mod_eq_of_lt (by omega : 1 < ℓ)] at h3
      exact h3.symm
    have hσd : ℓ ∣ gs u f := dvd_of_one_le_padicValNat (by omega)
    have hUd : ℓ ∣ u ^ (f + 1) - 1 := by
      rw [hU]
      exact Dvd.dvd.mul_left hσd _
    have hcop : Nat.Coprime u ℓ :=
      Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hℓ.out).2 hlu)
    have hF : u ^ (ℓ - 1) ≡ 1 [MOD ℓ] := Nat.ModEq.pow_card_sub_one_eq_one hℓ.out hcop
    have hE : u ^ (f + 1) ≡ 1 [MOD ℓ] :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).2 hUd).symm
    have hG1 : u ^ Nat.gcd (ℓ - 1) (f + 1) ≡ 1 [MOD ℓ] := by
      have hF' : (u : ZMod ℓ) ^ (ℓ - 1) = 1 := by
        have h3 := (ZMod.natCast_eq_natCast_iff _ _ _).2 hF
        exact_mod_cast h3
      have hE' : (u : ZMod ℓ) ^ (f + 1) = 1 := by
        have h3 := (ZMod.natCast_eq_natCast_iff _ _ _).2 hE
        exact_mod_cast h3
      have hz : (u : ZMod ℓ) ^ Nat.gcd (ℓ - 1) (f + 1) = 1 := pow_gcd_eq_one.2 ⟨hF', hE'⟩
      have hz' : ((u ^ Nat.gcd (ℓ - 1) (f + 1) : ℕ) : ZMod ℓ) = ((1 : ℕ) : ZMod ℓ) := by
        exact_mod_cast hz
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 hz'
    set G := Nat.gcd (ℓ - 1) (f + 1) with hGdef
    have hG0 : 0 < G := Nat.gcd_pos_of_pos_right _ (by omega)
    have hGl : G ≤ ℓ - 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
    have hGn : ¬ℓ ∣ G := fun hd => absurd (Nat.le_of_dvd hG0 hd) (by omega)
    obtain ⟨n', hn'⟩ : G ∣ f + 1 := Nat.gcd_dvd_right _ _
    have hn'0 : n' ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hn'
      omega
    have hx1 : 1 < u ^ G :=
      calc 1 < u := h1u
        _ = u ^ 1 := (pow_one u).symm
        _ ≤ u ^ G := Nat.pow_le_pow_right (by omega) hG0
    have hxd : ℓ ∣ u ^ G - 1 := (Nat.modEq_iff_dvd' hx1.le).1 hG1.symm
    have hxn : ¬ℓ ∣ u ^ G := fun hd => hlu (hℓ.out.dvd_of_dvd_pow hd)
    have h5 := padicValNat.pow_sub_pow hodd hx1 hxd hxn hn'0
    rw [one_pow, ← pow_mul, ← hn'] at h5
    have h6 : padicValNat ℓ (f + 1) = padicValNat ℓ n' := by
      rw [hn', padicValNat.mul hG0.ne' hn'0, padicValNat.eq_zero_of_not_dvd hGn, zero_add]
    have h7 : padicValNat ℓ (u - 1) = 0 := padicValNat.eq_zero_of_not_dvd hnd
    have h8 : k ≤ padicValNat ℓ (u ^ G - 1) := by omega
    have h9 : ℓ ^ k ∣ u ^ G - 1 := (padicValNat_dvd_iff_le (by omega)).2 h8
    exact ((Nat.modEq_iff_dvd' hx1.le).2 h9).symm

/-- At most `G` residues mod `ℓ` satisfy `ρ^G ≡ 1`: a list of `G` distinct ones below `ℓ` holds
every root. -/
theorem roots_complete {G : ℕ} (hG : 0 < G) (rs : List ℕ) (hnd : rs.Nodup)
    (hlt : ∀ ρ ∈ rs, ρ < ℓ) (hroot : ∀ ρ ∈ rs, ρ ^ G % ℓ = 1) (hlen : G ≤ rs.length)
    {u : ℕ} (hu : u ^ G % ℓ = 1) : u % ℓ ∈ rs := by
  by_contra hnot
  have hℓ1 : 1 < ℓ := hℓ.out.one_lt
  have hLnd : ((u % ℓ) :: rs).Nodup := List.nodup_cons.2 ⟨hnot, hnd⟩
  have hLlt : ∀ ρ ∈ (u % ℓ) :: rs, ρ < ℓ := by
    intro ρ hρ
    rcases List.mem_cons.1 hρ with rfl | h
    · exact Nat.mod_lt _ (by omega)
    · exact hlt ρ h
  have hLroot : ∀ ρ ∈ (u % ℓ) :: rs, ρ ^ G % ℓ = 1 := by
    intro ρ hρ
    rcases List.mem_cons.1 hρ with rfl | h
    · rw [← Nat.pow_mod]
      exact hu
    · exact hroot ρ h
  have hmap : (((u % ℓ) :: rs).map (fun ρ : ℕ => (ρ : ZMod ℓ))).Nodup := by
    refine List.Nodup.map_on ?_ hLnd
    intro x hx y hy hxy
    have h1 := (ZMod.natCast_eq_natCast_iff' x y ℓ).1 hxy
    rwa [Nat.mod_eq_of_lt (hLlt x hx), Nat.mod_eq_of_lt (hLlt y hy)] at h1
  have hsub : ((((u % ℓ) :: rs).map (fun ρ : ℕ => (ρ : ZMod ℓ)) : List (ZMod ℓ)) :
      Multiset (ZMod ℓ)) ≤ Polynomial.nthRoots G (1 : ZMod ℓ) := by
    rw [Multiset.le_iff_subset (Multiset.coe_nodup.2 hmap)]
    intro z hz
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hz)
    refine (Polynomial.mem_nthRoots hG).2 ?_
    show ((ρ : ℕ) : ZMod ℓ) ^ G = 1
    have h2 : ((ρ ^ G : ℕ) : ZMod ℓ) = ((1 : ℕ) : ZMod ℓ) := by
      rw [ZMod.natCast_eq_natCast_iff', hLroot ρ hρ, Nat.mod_eq_of_lt hℓ1]
    exact_mod_cast h2
  have h1 := (Multiset.card_le_card hsub).trans (Polynomial.card_nthRoots G (1 : ZMod ℓ))
  rw [Multiset.coe_card, List.length_map, List.length_cons] at h1
  omega

end Hensel

namespace Ctx

variable {p q r a b c T H : ℕ}

/-- The balance at `p`: `v_p(σ_q) + v_p(σ_r) + v_p(H) = a + v_p(T)`. -/
theorem balance (t : Ctx p q r a b c T H) :
    padicValNat p (gs q b) + padicValNat p (gs r c) + padicValNat p H = a + padicValNat p T := by
  have := Fact.mk t.hp
  have hpa : p ^ a ≠ 0 := (pow_pos t.hp.pos a).ne'
  have hqb : q ^ b ≠ 0 := (pow_pos t.hq.pos b).ne'
  have hrc : r ^ c ≠ 0 := (pow_pos t.hr.pos c).ne'
  have hT0 : T ≠ 0 := t.Tpos.ne'
  have hs1 : gs p a ≠ 0 := (gs_pos p a).ne'
  have hs2 : gs q b ≠ 0 := (gs_pos q b).ne'
  have hs3 : gs r c ≠ 0 := (gs_pos r c).ne'
  have hH0 : H ≠ 0 := t.Hpos.ne'
  have e1 : padicValNat p (p ^ a * q ^ b * r ^ c * T) =
      padicValNat p (p ^ a) + padicValNat p (q ^ b) + padicValNat p (r ^ c) + padicValNat p T := by
    rw [padicValNat.mul (mul_ne_zero (mul_ne_zero hpa hqb) hrc) hT0,
      padicValNat.mul (mul_ne_zero hpa hqb) hrc, padicValNat.mul hpa hqb]
  have e2 : padicValNat p (gs p a * gs q b * gs r c * H) =
      padicValNat p (gs p a) + padicValNat p (gs q b) + padicValNat p (gs r c) +
        padicValNat p H := by
    rw [padicValNat.mul (mul_ne_zero (mul_ne_zero hs1 hs2) hs3) hH0,
      padicValNat.mul (mul_ne_zero hs1 hs2) hs3, padicValNat.mul hs1 hs2]
  have hq' : ¬p ∣ q ^ b := fun h =>
    t.hpq ((Nat.prime_dvd_prime_iff_eq t.hp t.hq).1 (t.hp.dvd_of_dvd_pow h))
  have hr' : ¬p ∣ r ^ c := fun h =>
    t.hpr ((Nat.prime_dvd_prime_iff_eq t.hp t.hr).1 (t.hp.dvd_of_dvd_pow h))
  have hσ : ¬p ∣ gs p a := (Nat.Prime.coprime_iff_not_dvd t.hp).1 (gs_coprime p a).symm
  rw [t.hN, e2, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hq',
    padicValNat.eq_zero_of_not_dvd hr', padicValNat.eq_zero_of_not_dvd hσ] at e1
  omega

/-- `v_p(H) ≤ h` when `T ≤ p^(h+1)`, since `H < T`. -/
theorem vH_le (t : Ctx p q r a b c T H) {h : ℕ} (hT : T ≤ p ^ (h + 1)) : padicValNat p H ≤ h := by
  have := Fact.mk t.hp
  have h1 : p ^ padicValNat p H ≤ H := Nat.le_of_dvd t.Hpos pow_padicValNat_dvd
  have h2 := t.HT
  by_contra hc
  have h4 : p ^ (h + 1) ≤ p ^ padicValNat p H := Nat.pow_le_pow_right t.hp.pos (by omega)
  omega

/-- The κ lemma: a divisor `Q` of `σ(p^a)` coprime to `T` is `q^i r^j`. -/
theorem kappa (t : Ctx p q r a b c T H) {Q k : ℕ} (hQ : Q ∣ gs p a) (hQT : Nat.Coprime Q T)
    (hq : q ^ (p - 1) ≡ 1 [MOD p ^ k]) (hr : r ^ (p - 1) ≡ 1 [MOD p ^ k]) :
    Q ^ (p - 1) ≡ 1 [MOD p ^ k] := by
  have hd : gs p a ∣ p ^ a * (q ^ b * r ^ c) * T := by
    refine ⟨gs q b * gs r c * H, ?_⟩
    rw [show p ^ a * (q ^ b * r ^ c) * T = p ^ a * q ^ b * r ^ c * T by ring, t.hN]
    ring
  have h1 : Q ∣ p ^ a * (q ^ b * r ^ c) := hQT.dvd_of_dvd_mul_right (hQ.trans hd)
  have hQp : Nat.Coprime Q (p ^ a) :=
    Nat.Coprime.coprime_dvd_left hQ (Nat.Coprime.pow_right a (gs_coprime p a))
  have h2 : Q ∣ q ^ b * r ^ c := hQp.dvd_of_dvd_mul_left h1
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.1 h2
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow t.hq).1 hy
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow t.hr).1 hz
  have e : (q ^ i * r ^ j) ^ (p - 1) = (q ^ (p - 1)) ^ i * (r ^ (p - 1)) ^ j := by ring
  rw [e]
  have h3 := (hq.pow i).mul (hr.pow j)
  rwa [one_pow, one_pow, one_mul] at h3

/-- The ℓ-adic pin at `p`: one of `q, r` is pinned by `p` to depth `L`. -/
theorem pin (t : Ctx p q r a b c T H) {h L : ℕ} (hT : T ≤ p ^ (h + 1)) (hL : 1 ≤ L)
    (hc : (L + padicValNat p (b + 1) + padicValNat p (c + 1) + h ≤ a + padicValNat p T ∧
        (Nat.gcd (p - 1) (b + 1) = 1 ∨ Nat.gcd (p - 1) (c + 1) = 1)) ∨
      2 * L + padicValNat p (b + 1) + padicValNat p (c + 1) + h ≤ a + padicValNat p T + 1 ∨
      ∃ Q κ, Q ∣ gs p a ∧ Nat.Coprime Q T ∧ ¬Q ^ (p - 1) ≡ 1 [MOD p ^ (κ + 1)] ∧
        L + κ + padicValNat p (b + 1) + padicValNat p (c + 1) + h ≤ a + padicValNat p T) :
    Pinned p (Nat.gcd (p - 1) (b + 1)) L q ∨ Pinned p (Nat.gcd (p - 1) (c + 1)) L r := by
  have := Fact.mk t.hp
  have hodd : Odd p := Nat.odd_iff.2 t.hpo
  have hbal := t.balance
  have hvH := t.vH_le hT
  have hp2 := t.hp.two_le
  have hpq : ¬p ∣ q := fun hd => t.hpq ((Nat.prime_dvd_prime_iff_eq t.hp t.hq).1 hd)
  have hpr : ¬p ∣ r := fun hd => t.hpr ((Nat.prime_dvd_prime_iff_eq t.hp t.hr).1 hd)
  have hq3 := t.q3
  have hr3 := t.r3
  have Pq : ∀ k, 1 ≤ k → padicValNat p (b + 1) + k ≤ padicValNat p (gs q b) →
      Pinned p (Nat.gcd (p - 1) (b + 1)) k q := fun k hk hv => lte_pin hodd (by omega) hpq hk hv
  have Pr : ∀ k, 1 ≤ k → padicValNat p (c + 1) + k ≤ padicValNat p (gs r c) →
      Pinned p (Nat.gcd (p - 1) (c + 1)) k r := fun k hk hv => lte_pin hodd (by omega) hpr hk hv
  rcases hc with ⟨hc1, hG | hG⟩ | hc2 | ⟨Q, κ, hQ, hQT, hQκ, hc3⟩
  · have hq0 : padicValNat p (gs q b) ≤ padicValNat p (b + 1) := by
      by_contra hcon
      have h1 := Pq 1 le_rfl (by omega)
      rw [hG] at h1
      exact not_pinned_one hp2 le_rfl h1
    exact Or.inr (Pr L hL (by omega))
  · have hr0 : padicValNat p (gs r c) ≤ padicValNat p (c + 1) := by
      by_contra hcon
      have h1 := Pr 1 le_rfl (by omega)
      rw [hG] at h1
      exact not_pinned_one hp2 le_rfl h1
    exact Or.inl (Pq L hL (by omega))
  · by_cases hq : padicValNat p (b + 1) + L ≤ padicValNat p (gs q b)
    · exact Or.inl (Pq L hL hq)
    · exact Or.inr (Pr L hL (by omega))
  · have hk : padicValNat p (gs q b) ≤ padicValNat p (b + 1) + κ ∨
        padicValNat p (gs r c) ≤ padicValNat p (c + 1) + κ := by
      by_cases h1 : padicValNat p (gs q b) ≤ padicValNat p (b + 1) + κ
      · exact Or.inl h1
      by_cases h2 : padicValNat p (gs r c) ≤ padicValNat p (c + 1) + κ
      · exact Or.inr h2
      exfalso
      have P1 := Pq (κ + 1) (by omega) (by omega)
      have P2 := Pr (κ + 1) (by omega) (by omega)
      exact hQκ (t.kappa hQ hQT (modEq_pow_of_dvd P1.2 (Nat.gcd_dvd_left _ _))
        (modEq_pow_of_dvd P2.2 (Nat.gcd_dvd_left _ _)))
    rcases hk with hk | hk
    · exact Or.inr (Pr L hL (by omega))
    · exact Or.inl (Pq L hL (by omega))

/-- The no-root tier: if both `G` are `1`, then `E' ≤ 0`. -/
theorem noroot (t : Ctx p q r a b c T H) {h : ℕ} (hT : T ≤ p ^ (h + 1))
    (hGq : Nat.gcd (p - 1) (b + 1) = 1) (hGr : Nat.gcd (p - 1) (c + 1) = 1)
    (hE : 1 + padicValNat p (b + 1) + padicValNat p (c + 1) + h ≤ a + padicValNat p T) : False := by
  have hp2 := t.hp.two_le
  rcases t.pin hT le_rfl (Or.inl ⟨hE, Or.inl hGq⟩) with h1 | h1
  · rw [hGq] at h1
    exact not_pinned_one hp2 le_rfl h1
  · rw [hGr] at h1
    exact not_pinned_one hp2 le_rfl h1

end Ctx

end OreH3

/-!
# Part G2: the pin, computed in the kernel

This replaces per-candidate certificates by computation. The data per job is only the exponents, the roles
of the other two primes, the bound `x` and the `s` flag. The primes the pin leaves go to a chase `K`, a
parameter here (G4's `chaseT`).

* `jobOK` scans `n = 3, 5, 7, …` (or `5, 9, 13, …` when `e` is odd) up to `x`. It skips `n` with a factor
  below it (`compW`: `1 < gcd(n, Y!)` with `Y < n`), and otherwise needs the `s` filter, the pin `pinK`, or
  the chase `K`.
* `pinK` computes the valuations, `E'` and the depth (`⌈E'/2⌉` first, then `E' − κ` with `κ` computed), and
  checks each side by the tiers (`sideK`). For the roots (`rootsK`) it finds `b` of order exactly `G` mod `ℓ`,
  lifts it by Newton's method to `z` with `z ≡ b (mod ℓ)` and `z^G ≡ 1 (mod ℓ^L)` (both checked), and
  checks each `z^k mod ℓ^L` (`0 < k < G`) by size (`B ≤ z^k mod ℓ^L`) or by order (`B^o ≤ ℓ^L`).
* `withLit` puts `n`, `ℓ`, `G` and `L` in a canonical form, so that the kernel's cache shares the prime
  filter, `b`, `z` and the powers of `z` between candidates and jobs.
* The loops are `Nat.rec` and use `Nat.add`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.pow`, `Nat.ble` and
  `Nat.beq` directly: the kernel evaluates these about three times faster than functions compiled from
  pattern matching and the operators `+`, `*`, `/`, `%`, `^` (through their instances).

Soundness: `jobOK_sound`.
-/

namespace OreH3

noncomputable section

/-! ### Arithmetic helpers -/

theorem ndiv_eq (a b : ℕ) : Nat.div a b = a / b := rfl

theorem nmod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

/-- `σ(ℓ^e)` as a quotient. -/
theorem sigma_eq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (e : ℕ) : (ℓ ^ (e + 1) - 1) / (ℓ - 1) = gs ℓ e := by
  rw [← gs_geom ℓ (by omega) e, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]

/-- `b^e mod m`, by 4-bit chunks of the exponent (`k` levels); exact for any `k`. -/
def pm (m k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b e => Nat.mod (Nat.pow (Nat.mod b m) e) m)
    (fun _ ih b e => cond (Nat.ble 16 e)
      (Nat.mod (Nat.mul (Nat.pow (ih b (Nat.div e 16)) 16) (Nat.pow (Nat.mod b m) (Nat.mod e 16))) m)
      (Nat.mod (Nat.pow (Nat.mod b m) e) m)) k

theorem pm_eq (m : ℕ) : ∀ k b e, pm m k b e = b ^ e % m := by
  intro k
  induction k with
  | zero =>
    intro b e
    show (b % m) ^ e % m = b ^ e % m
    exact (Nat.pow_mod b e m).symm
  | succ k ih =>
    intro b e
    show cond (Nat.ble 16 e) ((pm m k b (e / 16)) ^ 16 * (b % m) ^ (e % 16) % m) ((b % m) ^ e % m) =
      b ^ e % m
    cases Nat.ble 16 e
    · exact (Nat.pow_mod b e m).symm
    · show (pm m k b (e / 16)) ^ 16 * (b % m) ^ (e % 16) % m = b ^ e % m
      rw [ih]
      have he : b ^ e = (b ^ (e / 16)) ^ 16 * b ^ (e % 16) := by
        conv_lhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
      rw [he]
      exact Nat.ModEq.mul (Nat.ModEq.pow 16 (Nat.mod_modEq _ _)) (Nat.ModEq.pow _ (Nat.mod_modEq _ _))

/-- Continue with `n` in a canonical form (`0` or `Nat.succ` of a literal), so that the kernel's cache
shares work keyed by `n`. -/
def withLit (n : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.casesOn (motive := fun _ => Bool) n (k 0) (fun m => k (Nat.succ m))

theorem withLit_eq (n : ℕ) (k : ℕ → Bool) : withLit n k = k n := by
  cases n <;> rfl

theorem nbeq_true {a b : ℕ} (h : (!Nat.beq a b) = true) : a ≠ b := by
  intro hab
  subst hab
  simp [Nat.beq_refl] at h

/-! ### The prime filter and the scan -/

/-- `n` has a factor below it: `1 < gcd(n, Y!)` with `Y < n`, for `Y = 316`, `128`, `11` or `3` by the size of
`n` (one test suffices, as `3! ∣ 11! ∣ 128! ∣ 316!`). Every composite below `317²` is caught. -/
def compW (n : ℕ) : Bool :=
  cond (Nat.ble 17161 n) (Nat.ble 2 (Nat.gcd n (Nat.factorial 316)))
    (cond (Nat.ble 129 n) (Nat.ble 2 (Nat.gcd n (Nat.factorial 128)))
      (cond (Nat.ble 12 n) (Nat.ble 2 (Nat.gcd n (Nat.factorial 11)))
        (cond (Nat.ble 4 n) (Nat.ble 2 (Nat.gcd n (Nat.factorial 3))) false)))

theorem not_prime_of_fact {n Y : ℕ} (hY : Y < n) (hg : 1 < Nat.gcd n (Nat.factorial Y)) :
    ¬n.Prime := by
  intro hp
  have h1 : Nat.Coprime n (Nat.factorial Y) :=
    (Nat.Prime.coprime_iff_not_dvd hp).2 (fun hd => by
      have := (Nat.Prime.dvd_factorial hp).1 hd
      omega)
  have h2 : Nat.gcd n (Nat.factorial Y) = 1 := h1
  omega

theorem compW_sound {n : ℕ} (h : compW n = true) : ¬n.Prime := by
  unfold compW at h
  cases h0 : Nat.ble 17161 n
  · rw [h0, cond_false] at h
    cases h1 : Nat.ble 129 n
    · rw [h1, cond_false] at h
      cases h2 : Nat.ble 12 n
      · rw [h2, cond_false] at h
        cases h3 : Nat.ble 4 n
        · rw [h3, cond_false] at h
          exact absurd h Bool.false_ne_true
        · rw [h3, cond_true] at h
          exact not_prime_of_fact (Y := 3) (Nat.le_of_ble_eq_true h3) (Nat.le_of_ble_eq_true h)
      · rw [h2, cond_true] at h
        exact not_prime_of_fact (Y := 11) (Nat.le_of_ble_eq_true h2) (Nat.le_of_ble_eq_true h)
    · rw [h1, cond_true] at h
      exact not_prime_of_fact (Y := 128) (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h)
  · rw [h0, cond_true] at h
    have h0' := Nat.le_of_ble_eq_true h0
    exact not_prime_of_fact (Y := 316) (by omega) (Nat.le_of_ble_eq_true h)

/-- Scan `n, n + d, n + 2d, …` up to `x` (`k` steps of fuel): each `n` has a small factor or passes `ok`
(which gets `n` in canonical form). -/
def scanUp (x d : ℕ) (ok : ℕ → Bool) (k : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih n => withLit n (fun n' => cond (Nat.ble (Nat.succ x) n') true
      (cond (compW n' || ok n') (ih (Nat.add n' d)) false))) k

theorem scanUp_succ (x d : ℕ) (ok : ℕ → Bool) (k n : ℕ) : scanUp x d ok (k + 1) n =
    cond (Nat.ble (x + 1) n) true (cond (compW n || ok n) (scanUp x d ok k (n + d)) false) := by
  show withLit n (fun n' => cond (Nat.ble (Nat.succ x) n') true
    (cond (compW n' || ok n') (scanUp x d ok k (Nat.add n' d)) false)) = _
  rw [withLit_eq]
  rfl

theorem scanUp_sound {x d : ℕ} {ok : ℕ → Bool} :
    ∀ k n, scanUp x d ok k n = true →
      ∀ ℓ, ℓ.Prime → n ≤ ℓ → ℓ ≤ x → d ∣ ℓ - n → ok ℓ = true := by
  intro k
  induction k with
  | zero =>
    intro n h
    exact absurd h Bool.false_ne_true
  | succ k ih =>
    intro n h ℓ hp hnl hlx hdl
    rw [scanUp_succ] at h
    cases h1 : Nat.ble (x + 1) n
    · rw [h1, cond_false] at h
      cases h2 : (compW n || ok n)
      · rw [h2, cond_false] at h
        exact absurd h Bool.false_ne_true
      · rw [h2, cond_true] at h
        rcases Nat.eq_or_lt_of_le hnl with rfl | hlt
        · simp only [Bool.or_eq_true] at h2
          rcases h2 with h2 | h2
          · exact absurd hp (compW_sound h2)
          · exact h2
        · have hle : d ≤ ℓ - n := Nat.le_of_dvd (by omega) hdl
          refine ih (n + d) h ℓ hp (by omega) hlx ?_
          have h3 : d ∣ ℓ - n - d := Nat.dvd_sub hdl (dvd_refl d)
          rwa [Nat.sub_sub] at h3
    · have := Nat.le_of_ble_eq_true h1
      omega

/-! ### Valuations, `E'` and `κ`, computed -/

/-- `v_ℓ(n)` by trial division with fuel: a lower bound, exact when the fuel suffices. -/
def vg (ℓ k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih n => cond (Nat.ble 1 n && Nat.beq (Nat.mod n ℓ) 0) (Nat.succ (ih (Nat.div n ℓ))) 0) k

theorem vg_dvd (ℓ : ℕ) : ∀ k n, ℓ ^ vg ℓ k n ∣ n := by
  intro k
  induction k with
  | zero =>
    intro n
    show ℓ ^ 0 ∣ n
    rw [pow_zero]
    exact one_dvd n
  | succ k ih =>
    intro n
    show ℓ ^ cond (Nat.ble 1 n && Nat.beq (n % ℓ) 0) (vg ℓ k (n / ℓ) + 1) 0 ∣ n
    cases h : (Nat.ble 1 n && Nat.beq (n % ℓ) 0)
    · rw [cond_false, pow_zero]
      exact one_dvd n
    · rw [cond_true]
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
      calc ℓ ^ (vg ℓ k (n / ℓ) + 1) = ℓ ^ vg ℓ k (n / ℓ) * ℓ := pow_succ _ _
        _ ∣ n / ℓ * ℓ := Nat.mul_dvd_mul_right (ih (n / ℓ)) ℓ
        _ = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2)

/-- The least `h ≥ h₀` with `T ≤ ℓ^(h+1)`, searched with fuel (a guess, checked by `valsK`). -/
def hgK (ℓ T k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => h)
    (fun _ ih h => cond (Nat.ble T (Nat.pow ℓ (Nat.succ h))) h (ih (Nat.succ h))) k

/-- `E' = e + v_ℓ(T) − h − v_ℓ(f+1) − v_ℓ(g+1)`, from the computed values. -/
def candEK (ℓ e f g T : ℕ) : ℕ :=
  e + vg ℓ 64 T - (hgK ℓ T 64 0 + vg ℓ 64 (f + 1) + vg ℓ 64 (g + 1))

/-- The computed `v_ℓ(f+1)`, `v_ℓ(g+1)` are not too small, `T ≤ ℓ^(h+1)`, and `E' ≥ 1`. -/
def valsK (ℓ e f g T : ℕ) : Bool :=
  Nat.ble 1 ((f + 1) % Nat.pow ℓ (vg ℓ 64 (f + 1) + 1)) &&
    Nat.ble 1 ((g + 1) % Nat.pow ℓ (vg ℓ 64 (g + 1) + 1)) &&
    Nat.ble T (Nat.pow ℓ (hgK ℓ T 64 0 + 1)) && Nat.ble 1 (candEK ℓ e f g T)

theorem valsK_sound {ℓ e f g T : ℕ} [Fact ℓ.Prime] (hT0 : T ≠ 0) (hk : valsK ℓ e f g T = true) :
    T ≤ ℓ ^ (hgK ℓ T 64 0 + 1) ∧ 1 ≤ candEK ℓ e f g T ∧
      candEK ℓ e f g T + padicValNat ℓ (f + 1) + padicValNat ℓ (g + 1) + hgK ℓ T 64 0 ≤
        e + padicValNat ℓ T := by
  simp only [valsK, Bool.and_eq_true, Nat.ble_eq, Nat.pow_eq] at hk
  obtain ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩ := hk
  have a1 : vg ℓ 64 T ≤ padicValNat ℓ T := (padicValNat_dvd_iff_le hT0).1 (vg_dvd ℓ 64 T)
  have a2 : padicValNat ℓ (f + 1) ≤ vg ℓ 64 (f + 1) := by
    by_contra hc
    have hd : ℓ ^ (vg ℓ 64 (f + 1) + 1) ∣ f + 1 := (padicValNat_dvd_iff_le (by omega)).2 (by omega)
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    omega
  have a3 : padicValNat ℓ (g + 1) ≤ vg ℓ 64 (g + 1) := by
    by_contra hc
    have hd : ℓ ^ (vg ℓ 64 (g + 1) + 1) ∣ g + 1 := (padicValNat_dvd_iff_le (by omega)).2 (by omega)
    rw [Nat.mod_eq_zero_of_dvd hd] at h3
    omega
  refine ⟨h4, h5, ?_⟩
  unfold candEK at h5 ⊢
  omega

/-- `σ(ℓ^e)` by the geometric formula. -/
def sigK (ℓ e : ℕ) : ℕ := (Nat.pow ℓ (e + 1) - 1) / (ℓ - 1)

/-- The part of `y` coprime to `T`, by repeated gcds with fuel (a guess, checked by `kapK`). -/
def tfK (T k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun y => y)
    (fun _ ih y => cond (Nat.beq (Nat.gcd y T) 1) y (ih (Nat.div y (Nat.gcd y T)))) k

/-- `Q^(ℓ−1) mod ℓ^(E+1)` for the `T`-free part `Q` of `σ(ℓ^e)`. -/
def kapX (ℓ e T E : ℕ) : ℕ := pm (Nat.pow ℓ (E + 1)) 16 (tfK T 64 (sigK ℓ e)) (ℓ - 1)

/-- A guess for `κ = v_ℓ(Q^(ℓ−1) − 1)`. -/
def kapG (ℓ e T E : ℕ) : ℕ := vg ℓ 64 (kapX ℓ e T E + Nat.pow ℓ (E + 1) - 1)

/-- The depth `E' − κ` from the computed `κ`, or `0` if its certificate fails. -/
def kapK (ℓ e T E : ℕ) : ℕ :=
  cond (Nat.beq (sigK ℓ e % tfK T 64 (sigK ℓ e)) 0 && Nat.beq (Nat.gcd (tfK T 64 (sigK ℓ e)) T) 1 &&
      Nat.ble (kapG ℓ e T E) E && !Nat.beq (kapX ℓ e T E % Nat.pow ℓ (kapG ℓ e T E + 1)) 1)
    (E - kapG ℓ e T E) 0

theorem kapK_sound {ℓ e T E : ℕ} (hℓ : 2 ≤ ℓ) (hK : 1 ≤ kapK ℓ e T E) :
    ∃ Q κ, Q ∣ gs ℓ e ∧ Nat.Coprime Q T ∧ ¬Q ^ (ℓ - 1) ≡ 1 [MOD ℓ ^ (κ + 1)] ∧
      kapK ℓ e T E + κ ≤ E := by
  unfold kapK at hK ⊢
  cases hc : (Nat.beq (sigK ℓ e % tfK T 64 (sigK ℓ e)) 0 && Nat.beq (Nat.gcd (tfK T 64 (sigK ℓ e)) T) 1 &&
      Nat.ble (kapG ℓ e T E) E && !Nat.beq (kapX ℓ e T E % Nat.pow ℓ (kapG ℓ e T E + 1)) 1)
  · rw [hc, cond_false] at hK
    omega
  · rw [hc, cond_true] at hK
    rw [cond_true]
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hQ, hg⟩, hκ⟩, hx⟩ := hc
    have hQ' := Nat.eq_of_beq_eq_true hQ
    have hg' := Nat.eq_of_beq_eq_true hg
    have hκ' := Nat.le_of_ble_eq_true hκ
    have hx' := nbeq_true hx
    refine ⟨tfK T 64 (sigK ℓ e), kapG ℓ e T E, ?_, hg', ?_, by omega⟩
    · have hs : sigK ℓ e = gs ℓ e := by rw [sigK, Nat.pow_eq, sigma_eq hℓ]
      exact hs ▸ Nat.dvd_of_mod_eq_zero hQ'
    · intro hmod
      apply hx'
      unfold kapX
      rw [pm_eq, Nat.pow_eq, Nat.pow_eq,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow ℓ (by omega : kapG ℓ e T E + 1 ≤ E + 1))]
      have hone : 1 % ℓ ^ (kapG ℓ e T E + 1) = 1 := Nat.mod_eq_of_lt
        (calc 1 < ℓ := by omega
          _ = ℓ ^ 1 := (pow_one ℓ).symm
          _ ≤ ℓ ^ (kapG ℓ e T E + 1) := Nat.pow_le_pow_right (by omega) (by omega))
      exact (show tfK T 64 (sigK ℓ e) ^ (ℓ - 1) % ℓ ^ (kapG ℓ e T E + 1) =
        1 % ℓ ^ (kapG ℓ e T E + 1) from hmod).trans hone

/-! ### The roots: an element of order `G`, its lift, and the powers of the lift -/

/-- `w = b^j mod ℓ` walks `j = 1 … k`; true if no power is `1`. -/
def ordWalk (ℓ b k : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih w => cond (Nat.beq w 1) false (ih (Nat.mod (Nat.mul w b) ℓ))) k

/-- `b` has order exactly `G` mod `ℓ`. -/
def ordOK (ℓ G b : ℕ) : Bool := Nat.beq (pm ℓ 16 b G) 1 && ordWalk ℓ b (Nat.sub G 1) (Nat.mod b ℓ)

/-- Search `a = a₀, a₀ + 1, …` (fuel `k`) for `b = a^((ℓ−1)/G) mod ℓ` of order exactly `G`; `0` if none. -/
def findB (ℓ G k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih a => cond (ordOK ℓ G (pm ℓ 16 a (Nat.div (Nat.sub ℓ 1) G)))
      (pm ℓ 16 a (Nat.div (Nat.sub ℓ 1) G)) (ih (Nat.succ a))) k

/-- Newton's method for `x^G = 1` mod `M`, with `y ≈ G⁻¹`; the result is checked by `rootsK`. -/
def newtK (M G k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun x _ => x)
    (fun _ ih x y => ih
      (Nat.mod (Nat.mul x (Nat.sub (Nat.succ M)
        (Nat.mod (Nat.mul (Nat.sub (Nat.add (pm M 16 x G) M) 1) y) M))) M)
      (Nat.mod (Nat.mul y (Nat.sub (Nat.add (Nat.mul 2 M) 2) (Nat.mod (Nat.mul G y) M))) M)) k

/-- Enough Newton steps for depth `L ≤ 256` (each step doubles the precision). -/
def nIter (L : ℕ) : ℕ := cond (Nat.ble L 4) 2 (cond (Nat.ble L 16) 4 (cond (Nat.ble L 64) 6 8))

/-- The lift of `findB` to `ℓ^L`. -/
def liftK (ℓ G L : ℕ) : ℕ :=
  newtK (Nat.pow ℓ L) G (nIter L) (findB ℓ G 32 2) (pm ℓ 16 G (Nat.sub ℓ 2))

/-- `w = z^j mod M` for `j = j₀ … j₀ + c − 1`: each is at least `B`, or its order `o = G / gcd(j, G)` has
`B^o ≤ M`. -/
def rootChk (M G z B c : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih j w => cond (Nat.ble B w || Nat.ble (Nat.pow B (Nat.div G (Nat.gcd j G))) M)
      (ih (Nat.succ j) (Nat.mod (Nat.mul w z) M)) false) c

/-- Every nontrivial root mod `ℓ^L` is at least `B`, or its order `o` has `B^o ≤ ℓ^L`. -/
def rootsK (ℓ G L B : ℕ) : Bool :=
  !Nat.beq (findB ℓ G 32 2) 0 && Nat.beq (Nat.mod (liftK ℓ G L) ℓ) (findB ℓ G 32 2) &&
    Nat.beq (pm (Nat.pow ℓ L) 16 (liftK ℓ G L) G) 1 &&
    rootChk (Nat.pow ℓ L) G (liftK ℓ G L) B (Nat.sub G 1) 1 (Nat.mod (liftK ℓ G L) (Nat.pow ℓ L))

/-- No `u < B` is pinned by `ℓ` to depth `L` with exponent `G`. -/
def sideK (ℓ G L B : ℕ) : Bool :=
  Nat.beq G 1 || Nat.ble (Nat.pow B G) (Nat.pow ℓ L) || (Nat.beq G 2 && Nat.ble (B + 1) (Nat.pow ℓ L)) ||
    withLit ℓ (fun ℓ' => withLit G (fun G' => withLit L (fun L' => rootsK ℓ' G' L' B)))

/-- The pin kills the candidate `ℓ` (exponent `e`; the others `f, g` with bounds `Bu, Bv`). -/
def pinK (ℓ e f g T Bu Bv : ℕ) : Bool :=
  valsK ℓ e f g T &&
    cond (Nat.beq (Nat.gcd (ℓ - 1) (f + 1)) 1)
      (sideK ℓ (Nat.gcd (ℓ - 1) (g + 1)) (candEK ℓ e f g T) Bv)
      (cond (Nat.beq (Nat.gcd (ℓ - 1) (g + 1)) 1)
        (sideK ℓ (Nat.gcd (ℓ - 1) (f + 1)) (candEK ℓ e f g T) Bu)
        ((sideK ℓ (Nat.gcd (ℓ - 1) (f + 1)) ((candEK ℓ e f g T + 1) / 2) Bu &&
            sideK ℓ (Nat.gcd (ℓ - 1) (g + 1)) ((candEK ℓ e f g T + 1) / 2) Bv) ||
          (Nat.ble ((candEK ℓ e f g T + 1) / 2 + 1) (kapK ℓ e T (candEK ℓ e f g T)) &&
            sideK ℓ (Nat.gcd (ℓ - 1) (f + 1)) (kapK ℓ e T (candEK ℓ e f g T)) Bu &&
            sideK ℓ (Nat.gcd (ℓ - 1) (g + 1)) (kapK ℓ e T (candEK ℓ e f g T)) Bv)))

/-- The role bounds: `s < T`, `m < 3T²`, `w < 41T⁶`. -/
def roleB (T r : ℕ) : ℕ := cond (Nat.beq r 0) T (cond (Nat.beq r 1) (3 * T * T) (41 * Nat.pow T 6))

/-- `ℓ ∈ cs`, by `Nat.beq`. -/
def memL (ℓ : ℕ) (cs : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a _ ih => cond (Nat.beq a ℓ) true ih) cs

/-- A chase for the primes the pin leaves, called as `K e f g T Bu Bv sf ℓ` (G4's `chaseT`). -/
abbrev Kill := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

/-- One candidate `ℓ`: the `s` filter (`T ≤ ℓ^(v_ℓ(T)+1)` when the position is `s`), the pin, or the
chase `K`. -/
def candOK (K : Kill) (e f g T Bu Bv sf : ℕ) (ℓ : ℕ) : Bool :=
  (Nat.beq sf 1 && Nat.ble T (Nat.pow ℓ (vg ℓ 64 T + 1))) || pinK ℓ e f g T Bu Bv ||
    K e f g T Bu Bv sf ℓ

/-- One job with `T` given: every prime `ℓ ≤ x` at the position is filtered, pinned, or closed by the
chase. -/
def jobT (K : Kill) (e f g T Bu Bv x sf : ℕ) : Bool :=
  scanUp x (cond (Nat.beq (e % 2) 1) 4 2) (candOK K e f g T Bu Bv sf) (x + 1)
    (cond (Nat.beq (e % 2) 1) 5 3)

/-- One job: exponents `e, f, g`, roles `ru, rv` of the other two primes, bound `x`, `s` flag. -/
def jobOK (K : Kill) (e f g ru rv x sf : ℕ) : Bool :=
  jobT K e f g ((e + 1) * (f + 1) * (g + 1)) (roleB ((e + 1) * (f + 1) * (g + 1)) ru)
    (roleB ((e + 1) * (f + 1) * (g + 1)) rv) x sf

/-- A list of jobs. -/
def jobsOK (K : Kill) (js : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  js.all (fun j => jobOK K j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2.1 j.2.2.2.2.2.1 j.2.2.2.2.2.2)

/-! ### Soundness -/

theorem ordWalk_sound {ℓ b : ℕ} : ∀ k w j, w = b ^ j % ℓ → ordWalk ℓ b k w = true →
    ∀ i < k, b ^ (j + i) % ℓ ≠ 1 := by
  intro k
  induction k with
  | zero => intro w j _ _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    intro w j hw h i hi
    have h' : cond (Nat.beq w 1) false (ordWalk ℓ b k (w * b % ℓ)) = true := h
    cases h1 : Nat.beq w 1
    · rw [h1, cond_false] at h'
      rcases i with _ | i
      · rw [Nat.add_zero, ← hw]
        intro hw1
        rw [hw1] at h1
        exact absurd h1 (by decide)
      · have := ih (w * b % ℓ) (j + 1) (by rw [hw, Nat.mod_mul_mod, pow_succ]) h' i (by omega)
        rwa [show j + 1 + i = j + (i + 1) by omega] at this
    · rw [h1, cond_true] at h'
      exact absurd h' Bool.false_ne_true

/-- `findB` returns `0` or an element of order exactly `G` (so `rootsK` need not check the order again). -/
theorem findB_spec (ℓ G : ℕ) : ∀ k a, findB ℓ G k a = 0 ∨ ordOK ℓ G (findB ℓ G k a) = true := by
  intro k
  induction k with
  | zero => intro a; exact Or.inl rfl
  | succ k ih =>
    intro a
    show cond (ordOK ℓ G (pm ℓ 16 a ((ℓ - 1) / G))) (pm ℓ 16 a ((ℓ - 1) / G)) (findB ℓ G k (a + 1)) = 0 ∨
      ordOK ℓ G (cond (ordOK ℓ G (pm ℓ 16 a ((ℓ - 1) / G))) (pm ℓ 16 a ((ℓ - 1) / G))
        (findB ℓ G k (a + 1))) = true
    cases h : ordOK ℓ G (pm ℓ 16 a ((ℓ - 1) / G))
    · exact ih (a + 1)
    · exact Or.inr h

theorem rootChk_sound {M G z B : ℕ} : ∀ c j w, w = z ^ j % M → rootChk M G z B c j w = true →
    ∀ i < c, B ≤ z ^ (j + i) % M ∨ B ^ (G / Nat.gcd (j + i) G) ≤ M := by
  intro c
  induction c with
  | zero => intro j w _ _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ c ih =>
    intro j w hw h i hi
    have h' : cond (Nat.ble B w || Nat.ble (B ^ (G / Nat.gcd j G)) M)
        (rootChk M G z B c (j + 1) (w * z % M)) false = true := h
    cases h1 : (Nat.ble B w || Nat.ble (B ^ (G / Nat.gcd j G)) M)
    · rw [h1, cond_false] at h'
      exact absurd h' Bool.false_ne_true
    · rw [h1, cond_true] at h'
      rcases i with _ | i
      · simp only [Bool.or_eq_true, Nat.ble_eq] at h1
        rw [Nat.add_zero, ← hw]
        exact h1
      · have := ih (j + 1) (w * z % M) (by rw [hw, Nat.mod_mul_mod, pow_succ]) h' i (by omega)
        rwa [show j + 1 + i = j + (i + 1) by omega] at this

theorem memL_sound {ℓ : ℕ} : ∀ cs, memL ℓ cs = true → ℓ ∈ cs := by
  intro cs
  induction cs with
  | nil => intro h; exact absurd h Bool.false_ne_true
  | cons a as ih =>
    intro h
    have h' : cond (Nat.beq a ℓ) true (memL ℓ as) = true := h
    cases h1 : Nat.beq a ℓ
    · rw [h1, cond_false] at h'
      exact List.mem_cons.2 (Or.inr (ih h'))
    · rw [Nat.eq_of_beq_eq_true h1]
      exact List.mem_cons.2 (Or.inl rfl)

theorem mul_div_gcd_eq (k G : ℕ) : k * (G / Nat.gcd k G) = G * (k / Nat.gcd k G) :=
  calc k * (G / Nat.gcd k G) = k * G / Nat.gcd k G :=
        (Nat.mul_div_assoc k (Nat.gcd_dvd_right k G)).symm
    _ = G * k / Nat.gcd k G := by rw [mul_comm]
    _ = G * (k / Nat.gcd k G) := Nat.mul_div_assoc G (Nat.gcd_dvd_left k G)

section Sound

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- The roots check is sound. -/
theorem rootsK_sound (hodd : Odd ℓ) {G L B u : ℕ} (hk : rootsK ℓ G L B = true) (hL : 1 ≤ L)
    (hG : G ∣ ℓ - 1) (hu : u < B) (hu2 : 2 ≤ u) (hlu : ¬ℓ ∣ u) (hp : Pinned ℓ G L u) : False := by
  have hℓ2 := hℓ.out.two_le
  have hG0 : G ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hG
    omega
  have hGl : ¬ℓ ∣ G := fun hd => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hG0) hd)
    (by have := Nat.le_of_dvd (by omega) hG; omega)
  have hℓL : ℓ ≤ ℓ ^ L :=
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ L := Nat.pow_le_pow_right (by omega) hL
  have hone' : 1 % ℓ = 1 := Nat.mod_eq_of_lt (by omega)
  have hk' : ((!Nat.beq (findB ℓ G 32 2) 0) && Nat.beq (liftK ℓ G L % ℓ) (findB ℓ G 32 2) &&
      Nat.beq (pm (ℓ ^ L) 16 (liftK ℓ G L) G) 1 &&
      rootChk (ℓ ^ L) G (liftK ℓ G L) B (G - 1) 1 (liftK ℓ G L % ℓ ^ L)) = true := hk
  simp only [Bool.and_eq_true] at hk'
  obtain ⟨⟨⟨hb0, hzb⟩, hzG⟩, hall⟩ := hk'
  have hord := (findB_spec ℓ G 32 2).resolve_left (nbeq_true hb0)
  have hord' : (Nat.beq (pm ℓ 16 (findB ℓ G 32 2) G) 1 &&
      ordWalk ℓ (findB ℓ G 32 2) (G - 1) (findB ℓ G 32 2 % ℓ)) = true := hord
  simp only [Bool.and_eq_true] at hord'
  obtain ⟨hbG, hwalk⟩ := hord'
  have hbG' := Nat.eq_of_beq_eq_true hbG
  have hzb' := Nat.eq_of_beq_eq_true hzb
  have hzG' := Nat.eq_of_beq_eq_true hzG
  rw [pm_eq] at hbG' hzG'
  -- names
  generalize findB ℓ G 32 2 = b at hbG' hwalk hzb'
  generalize liftK ℓ G L = z at hzb' hzG' hall
  -- `b` has order exactly `G`
  have hbne : ∀ m, 1 ≤ m → m < G → b ^ m % ℓ ≠ 1 := by
    intro m hm1 hmG
    have := ordWalk_sound (G - 1) (b % ℓ) 1 (by rw [pow_one]) hwalk (m - 1) (by omega)
    rwa [show 1 + (m - 1) = m by omega] at this
  have hbl : ¬ℓ ∣ b := by
    intro hd
    have h1 : ℓ ∣ b ^ G := dvd_pow hd hG0
    rw [Nat.mod_eq_zero_of_dvd h1] at hbG'
    omega
  have hcop : Nat.Coprime ℓ b := (Nat.Prime.coprime_iff_not_dvd hℓ.out).2 hbl
  -- the `G` powers of `b` are distinct roots
  have hnd : ((List.range G).map (fun k => b ^ k % ℓ)).Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    by_contra hne
    have key : ∀ i j, i < j → j < G → b ^ i % ℓ = b ^ j % ℓ → False := by
      intro i j hij' hj' he
      have h1 : b ^ i * b ^ (j - i) ≡ b ^ i * 1 [MOD ℓ] := by
        rw [← pow_add, mul_one, show i + (j - i) = j by omega]
        exact he.symm
      have h2 : b ^ (j - i) ≡ 1 [MOD ℓ] :=
        Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow_right i hcop) h1
      have h3 : b ^ (j - i) % ℓ = 1 % ℓ := h2
      rw [hone'] at h3
      exact hbne (j - i) (by omega) (by omega) h3
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i j h hj hij
    · exact key j i h hi hij.symm
  have hroot : ∀ ρ ∈ (List.range G).map (fun k => b ^ k % ℓ), ρ ^ G % ℓ = 1 := by
    intro ρ hρ
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hρ
    rw [← Nat.pow_mod, ← pow_mul, mul_comm, pow_mul, Nat.pow_mod, hbG', one_pow, hone']
  have hlt : ∀ ρ ∈ (List.range G).map (fun k => b ^ k % ℓ), ρ < ℓ := by
    intro ρ hρ
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hρ
    exact Nat.mod_lt _ (by omega)
  have huG : u ^ G % ℓ = 1 := by
    have h1 : u ^ G ≡ 1 [MOD ℓ] := Nat.ModEq.of_dvd (dvd_pow_self ℓ (by omega)) hp.2
    have h2 : u ^ G % ℓ = 1 % ℓ := h1
    rwa [hone'] at h2
  have hmem := roots_complete (Nat.pos_of_ne_zero hG0) _ hnd hlt hroot (by simp) huG
  obtain ⟨k, hkG, hk⟩ := List.mem_map.1 hmem
  rw [List.mem_range] at hkG
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, hone'] at hk
    exact hp.1 hk.symm
  -- the lift `z^k` of the root `b^k`
  have hux : u ≡ z ^ k [MOD ℓ] := by
    show u % ℓ = z ^ k % ℓ
    rw [← hk, Nat.pow_mod z, hzb']
  have hzk : (z ^ k) ^ G ≡ 1 [MOD ℓ ^ L] := by
    show (z ^ k) ^ G % ℓ ^ L = 1 % ℓ ^ L
    rw [← pow_mul, mul_comm, pow_mul, Nat.pow_mod, hzG', one_pow]
  have hlift := hensel_unique hodd hGl hG0 hlu hux (hp.2.trans hzk.symm)
  have hin := rootChk_sound (G - 1) 1 (z % ℓ ^ L) (by rw [pow_one]) hall (k - 1) (by omega)
  rw [show 1 + (k - 1) = k by omega] at hin
  rcases hin with hB | hB
  · exact lift_kill hlift hu hB
  · -- the order of the root kills it by size
    have ho1 : 1 ≤ G / Nat.gcd k G :=
      Nat.div_pos (Nat.gcd_le_right _ (Nat.pos_of_ne_zero hG0)) (Nat.gcd_pos_of_pos_right _
        (Nat.pos_of_ne_zero hG0))
    have hoG : G / Nat.gcd k G ∣ ℓ - 1 := dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k G)) hG
    have hρo : (b ^ k) ^ (G / Nat.gcd k G) ≡ 1 [MOD ℓ] := by
      show (b ^ k) ^ (G / Nat.gcd k G) % ℓ = 1 % ℓ
      rw [← pow_mul, mul_div_gcd_eq, pow_mul, Nat.pow_mod, hbG', one_pow]
    have hρ : u ≡ b ^ k [MOD ℓ] := hk.symm
    have h1 := size_of_modEq hu2 ho1 (pinned_order hodd hG hoG hlu hρ hρo hp.2)
    have h2 : u ^ (G / Nat.gcd k G) < B ^ (G / Nat.gcd k G) := Nat.pow_lt_pow_left hu (by omega)
    omega

/-- A dead side has no pinned `u < B`. -/
theorem sideK_sound (hodd : Odd ℓ) {G L B u : ℕ} (hk : sideK ℓ G L B = true) (hL : 1 ≤ L)
    (hG : G ∣ ℓ - 1) (hu : u < B) (hu2 : 2 ≤ u) (hlu : ¬ℓ ∣ u) (hp : Pinned ℓ G L u) : False := by
  have hℓ2 := hℓ.out.two_le
  have hG0 : G ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hG
    omega
  simp only [sideK, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.pow_eq,
    withLit_eq] at hk
  rcases hk with ((hG1 | hsize) | ⟨hG2, hB⟩) | hroots
  · subst hG1
    exact not_pinned_one hℓ2 hL hp
  · have h1 := size_of_modEq hu2 (Nat.one_le_iff_ne_zero.2 hG0) hp.2
    have h2 : u ^ G < B ^ G := Nat.pow_lt_pow_left hu hG0
    omega
  · subst hG2
    have h1 := Nat.le_of_dvd (by omega) (pinned_two hℓ.out (by omega) hp)
    omega
  · exact rootsK_sound hodd hroots hL hG hu hu2 hlu hp

end Sound

/-- The pin is sound for one candidate. -/
theorem pinK_sound {ℓ u v e f g T H Bu Bv : ℕ} (t : Ctx ℓ u v e f g T H) (hu : u < Bu) (hv : v < Bv)
    (hk : pinK ℓ e f g T Bu Bv = true) : False := by
  have := Fact.mk t.hp
  have hodd : Odd ℓ := Nat.odd_iff.2 t.hpo
  have hℓ2 := t.hp.two_le
  have hu2 : 2 ≤ u := by have := t.q3; omega
  have hv2 : 2 ≤ v := by have := t.r3; omega
  have hlu : ¬ℓ ∣ u := fun hd => t.hpq ((Nat.prime_dvd_prime_iff_eq t.hp t.hq).1 hd)
  have hlv : ¬ℓ ∣ v := fun hd => t.hpr ((Nat.prime_dvd_prime_iff_eq t.hp t.hr).1 hd)
  simp only [pinK, Bool.and_eq_true] at hk
  obtain ⟨hvals, hrest⟩ := hk
  obtain ⟨hT, hE1, hEv⟩ := valsK_sound t.Tpos.ne' hvals
  cases hGu : Nat.beq (Nat.gcd (ℓ - 1) (f + 1)) 1
  · rw [hGu, cond_false] at hrest
    cases hGv : Nat.beq (Nat.gcd (ℓ - 1) (g + 1)) 1
    · rw [hGv, cond_false] at hrest
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hrest
      rcases hrest with ⟨hsu, hsv⟩ | ⟨⟨hK, hsu⟩, hsv⟩
      · rcases t.pin hT (L := (candEK ℓ e f g T + 1) / 2) (by omega) (Or.inr (Or.inl (by omega)))
          with hp | hp
        · exact sideK_sound hodd hsu (by omega) (Nat.gcd_dvd_left _ _) hu hu2 hlu hp
        · exact sideK_sound hodd hsv (by omega) (Nat.gcd_dvd_left _ _) hv hv2 hlv hp
      · have hK1 : 1 ≤ kapK ℓ e T (candEK ℓ e f g T) := by omega
        obtain ⟨Q, κ, hQ, hQT, hQκ, hκ⟩ := kapK_sound hℓ2 hK1
        rcases t.pin hT (L := kapK ℓ e T (candEK ℓ e f g T)) hK1
            (Or.inr (Or.inr ⟨Q, κ, hQ, hQT, hQκ, by omega⟩)) with hp | hp
        · exact sideK_sound hodd hsu hK1 (Nat.gcd_dvd_left _ _) hu hu2 hlu hp
        · exact sideK_sound hodd hsv hK1 (Nat.gcd_dvd_left _ _) hv hv2 hlv hp
    · rw [hGv, cond_true] at hrest
      have hGv1 : Nat.gcd (ℓ - 1) (g + 1) = 1 := Nat.eq_of_beq_eq_true hGv
      rcases t.pin hT (L := candEK ℓ e f g T) hE1 (Or.inl ⟨by omega, Or.inr hGv1⟩) with hp | hp
      · exact sideK_sound hodd hrest hE1 (Nat.gcd_dvd_left _ _) hu hu2 hlu hp
      · rw [hGv1] at hp
        exact not_pinned_one hℓ2 hE1 hp
  · rw [hGu, cond_true] at hrest
    have hGu1 : Nat.gcd (ℓ - 1) (f + 1) = 1 := Nat.eq_of_beq_eq_true hGu
    rcases t.pin hT (L := candEK ℓ e f g T) hE1 (Or.inl ⟨by omega, Or.inl hGu1⟩) with hp | hp
    · rw [hGu1] at hp
      exact not_pinned_one hℓ2 hE1 hp
    · exact sideK_sound hodd hrest hE1 (Nat.gcd_dvd_left _ _) hv hv2 hlv hp

/-- A job is sound: the prime at the position, if at most `x`, is closed by the chase `K`. -/
theorem jobT_sound {K : Kill} {e f g T Bu Bv x sf : ℕ} (hk : jobT K e f g T Bu Bv x sf = true)
    {ℓ u v H : ℕ} (t : Ctx ℓ u v e f g T H) (hu : u < Bu) (hv : v < Bv) (hx : ℓ ≤ x)
    (h4 : e % 2 = 1 → ℓ % 4 = 1) (hs : sf = 1 → ℓ ^ (padicValNat ℓ T + 1) < T) :
    K e f g T Bu Bv sf ℓ = true := by
  have := Fact.mk t.hp
  have hℓ3 := t.p3
  have hℓo := t.hpo
  unfold jobT at hk
  have hok : candOK K e f g T Bu Bv sf ℓ = true := by
    cases he : Nat.beq (e % 2) 1
    · rw [he, cond_false, cond_false] at hk
      have he' : e % 2 ≠ 1 := fun h => by rw [h] at he; simp at he
      exact scanUp_sound _ _ hk ℓ t.hp (by omega) hx (by omega)
    · rw [he, cond_true, cond_true] at hk
      have he' : e % 2 = 1 := Nat.eq_of_beq_eq_true he
      have h41 := h4 he'
      exact scanUp_sound _ _ hk ℓ t.hp (by omega) hx (by omega)
  simp only [candOK, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.pow_eq] at hok
  rcases hok with (⟨hsf, hTle⟩ | hpin) | hcs
  · have h1 := hs hsf
    have h2 : vg ℓ 64 T ≤ padicValNat ℓ T := (padicValNat_dvd_iff_le t.Tpos.ne').1 (vg_dvd ℓ 64 T)
    have h3 : ℓ ^ (vg ℓ 64 T + 1) ≤ ℓ ^ (padicValNat ℓ T + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · exact (pinK_sound t hu hv hpin).elim
  · exact hcs

/-- `jobOK` is sound, with `T = (e+1)(f+1)(g+1)` and the role bounds. -/
theorem jobOK_sound {K : Kill} {e f g ru rv x sf : ℕ} (hk : jobOK K e f g ru rv x sf = true)
    {ℓ u v T H : ℕ} (t : Ctx ℓ u v e f g T H) (hu : u < roleB T ru) (hv : v < roleB T rv)
    (hx : ℓ ≤ x) (h4 : e % 2 = 1 → ℓ % 4 = 1) (hs : sf = 1 → ℓ ^ (padicValNat ℓ T + 1) < T) :
    K e f g T (roleB T ru) (roleB T rv) sf ℓ = true := by
  unfold jobOK at hk
  rw [← t.hT] at hk
  exact jobT_sound hk t hu hv hx h4 hs

end

end OreH3

/-!
# Part G3: from a triple of exponents to the cases its jobs leave

A triple `t` of exponents comes with its jobs `js` (G2_pinK.lean). `tripleOK K t js` checks in the kernel that
* every job passes the pin, with the chase `K` for the primes the pin leaves (`jobsOK`), and
* the jobs cover every way the exponents can sit on the roles (`coverOK`). For each order `(α, β, γ)` of `t`
  (the exponents of `s`, `m`, `w`), some job applies under some order `σ = (rl, ru, rv)` of the roles of its
  three primes. Applying means: the exponents agree; the job's role bounds are at least those of `σ`; the `s`
  flag is set only on `s` (`rl = 0`); and `sizeOK` (D_size.lean) gives the job's bound `x`.

`tripleOK_sound`: from `Ctx p q r a b c T H` with `(a, b, c)` an order of `t`, some job `j` of `js` leaves a
case `JobCase K j T H`: the chase `K` holds at the prime of the job's position, with the role context of its
three primes (`RoleCtx`). The soundness of the chase (G4) closes these cases.
-/

namespace OreH3

noncomputable section

/-- A job `(e, f, g, ru, rv, x, sf)` of G2_pinK.lean. -/
abbrev Job := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The six orders of a triple. -/
def perms3 (t : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  [(t.1, t.2.1, t.2.2), (t.1, t.2.2, t.2.1), (t.2.1, t.1, t.2.2), (t.2.1, t.2.2, t.1),
    (t.2.2, t.1, t.2.1), (t.2.2, t.2.1, t.1)]

/-- The six orders of the roles `0, 1, 2` (`s`, `m`, `w`). -/
def sigmas : List (ℕ × ℕ × ℕ) := perms3 (0, 1, 2)

/-- The exponent of the prime with role `r`, when `s`, `m`, `w` have exponents `α`, `β`, `γ`. -/
def expOf (α β γ r : ℕ) : ℕ := cond (Nat.beq r 0) α (cond (Nat.beq r 1) β γ)

/-- Three primes in the order of the roles `(rl, ru, rv)`: their context, their role bounds, and `s ∣ D` for
the prime with role `0`. -/
structure RoleCtx (ℓ u v e f g T H rl ru rv : ℕ) : Prop where
  ctx : Ctx ℓ u v e f g T H
  bl : ℓ < roleB T rl
  bu : u < roleB T ru
  bv : v < roleB T rv
  sl : rl = 0 → ℓ ∣ H / Nat.gcd H T
  su : ru = 0 → u ∣ H / Nat.gcd H T
  sv : rv = 0 → v ∣ H / Nat.gcd H T
  perm : (rl, ru, rv) ∈ sigmas

/-- The job `(e, f, g, ru, rv, x, sf, ·)` applies to primes with exponents `e', f', g'` and roles
`rl, ru', rv'`. -/
def appK (T e f g ru rv x sf e' f' g' rl ru' rv' : ℕ) : Bool :=
  Nat.beq e' e && Nat.beq f' f && Nat.beq g' g && Nat.ble (roleB T ru') (roleB T ru) &&
    Nat.ble (roleB T rv') (roleB T rv) && (Nat.beq sf 0 || Nat.beq rl 0) &&
    sizeOK e f g T (roleB T rl) (roleB T ru') (roleB T rv') x

/-- The job `j` applies under some order of the roles, when `s`, `m`, `w` have exponents `α`, `β`, `γ`. -/
def jobApp (α β γ : ℕ) (j : Job) : Bool :=
  sigmas.any (fun σ => appK ((j.1 + 1) * (j.2.1 + 1) * (j.2.2.1 + 1)) j.1 j.2.1 j.2.2.1 j.2.2.2.1
    j.2.2.2.2.1 j.2.2.2.2.2.1 j.2.2.2.2.2.2 (expOf α β γ σ.1) (expOf α β γ σ.2.1) (expOf α β γ σ.2.2)
    σ.1 σ.2.1 σ.2.2)

/-- Every order of `t` over `s`, `m`, `w` has a job that applies. -/
def coverOK (t : ℕ × ℕ × ℕ) (js : List Job) : Bool :=
  (perms3 t).all (fun a => js.any (jobApp a.1 a.2.1 a.2.2))

/-- The kernel's check for a triple: the pin of every job (with the chase `K`), and the cover. -/
def tripleOK (K : Kill) (t : ℕ × ℕ × ℕ) (js : List Job) : Bool := jobsOK K js && coverOK t js

/-- The check for a group of triples. -/
def groupOK (K : Kill) (g : List ((ℕ × ℕ × ℕ) × List Job)) : Bool := g.all (fun e => tripleOK K e.1 e.2)

/-- The case a job leaves: the chase `K` holds at the job's prime `ℓ`, `ℓ ≤ x`, and the other two primes are
below the job's role bounds, all within the role context of the three primes; if the job's `s` flag is set,
`ℓ` has role `0`. -/
def JobCase (K : Kill) (j : Job) (T H : ℕ) : Prop :=
  ∃ ℓ u v rl ru rv, RoleCtx ℓ u v j.1 j.2.1 j.2.2.1 T H rl ru rv ∧ u < roleB T j.2.2.2.1 ∧
    v < roleB T j.2.2.2.2.1 ∧ ℓ ≤ j.2.2.2.2.2.1 ∧
    K j.1 j.2.1 j.2.2.1 T (roleB T j.2.2.2.1) (roleB T j.2.2.2.2.1) j.2.2.2.2.2.2 ℓ = true ∧
    (j.2.2.2.2.2.2 = 0 ∨ rl = 0)

/-! ### Orders -/

theorem perms3_self (a b c : ℕ) : (a, b, c) ∈ perms3 (a, b, c) := by
  simp [perms3]

theorem perms3_trans {x y t : ℕ × ℕ × ℕ} (h1 : x ∈ perms3 y) (h2 : y ∈ perms3 t) : x ∈ perms3 t := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  obtain ⟨t1, t2, t3⟩ := t
  simp only [perms3, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1 h2 ⊢
  rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;>
    rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;>
    simp

/-- The roles (`exists_roles`), with the exponents of `s`, `m`, `w` an order of `(a, b, c)`. -/
theorem Ctx.exists_roles_perm {p q r a b c T H : ℕ} (t : Ctx p q r a b c T H) :
    ∃ s m w α β γ : ℕ, Ctx s m w α β γ T H ∧ s ∣ H / Nat.gcd H T ∧ m < w ∧
      (α, β, γ) ∈ perms3 (a, b, c) := by
  rcases t.exists_s t.D_ne_one with h | h | h
  · rcases Nat.lt_or_gt_of_ne t.hqr with h' | h'
    · exact ⟨p, q, r, a, b, c, t, h, h', by simp [perms3]⟩
    · exact ⟨p, r, q, a, c, b, t.swap23, h, h', by simp [perms3]⟩
  · rcases Nat.lt_or_gt_of_ne t.hpr with h' | h'
    · exact ⟨q, p, r, b, a, c, t.swap12, h, h', by simp [perms3]⟩
    · exact ⟨q, r, p, b, c, a, t.swap12.swap23, h, h', by simp [perms3]⟩
  · rcases Nat.lt_or_gt_of_ne t.hpq with h' | h'
    · exact ⟨r, p, q, c, a, b, t.swap23.swap12, h, h', by simp [perms3]⟩
    · exact ⟨r, q, p, c, b, a, t.swap23.swap12.swap23, h, h', by simp [perms3]⟩

/-! ### Soundness -/

/-- The role context of the three primes in any order of the roles. -/
theorem roleCtx_of {s m w α β γ T H : ℕ} (c : Ctx s m w α β γ T H) (hs : s ∣ H / Nat.gcd H T)
    (hmw : m < w) {σ : ℕ × ℕ × ℕ} (hσ : σ ∈ sigmas) :
    ∃ ℓ u v, RoleCtx ℓ u v (expOf α β γ σ.1) (expOf α β γ σ.2.1) (expOf α β γ σ.2.2) T H σ.1 σ.2.1
      σ.2.2 := by
  have b0 : s < roleB T 0 := c.s_lt_T hs
  have b1 : m < roleB T 1 := lt_of_lt_of_eq (c.m_lt hs hmw) (Nat.mul_assoc 3 T T).symm
  have b2 : w < roleB T 2 := c.w_lt hs hmw
  have n1 : (1 : ℕ) ≠ 0 := by decide
  have n2 : (2 : ℕ) ≠ 0 := by decide
  simp only [sigmas, perms3, List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨s, m, w, c, b0, b1, b2, fun _ => hs, fun h => absurd h n1, fun h => absurd h n2,
      by decide⟩
  · exact ⟨s, w, m, c.swap23, b0, b2, b1, fun _ => hs, fun h => absurd h n2, fun h => absurd h n1,
      by decide⟩
  · exact ⟨m, s, w, c.swap12, b1, b0, b2, fun h => absurd h n1, fun _ => hs, fun h => absurd h n2,
      by decide⟩
  · exact ⟨m, w, s, c.swap12.swap23, b1, b2, b0, fun h => absurd h n1, fun h => absurd h n2,
      fun _ => hs, by decide⟩
  · exact ⟨w, s, m, c.swap23.swap12, b2, b0, b1, fun h => absurd h n2, fun _ => hs,
      fun h => absurd h n1, by decide⟩
  · exact ⟨w, m, s, c.swap23.swap12.swap23, b2, b1, b0, fun h => absurd h n2, fun h => absurd h n1,
      fun _ => hs, by decide⟩

/-- A job that applies to a role context leaves a `JobCase`. -/
theorem job_of_role {K : Kill} {ℓ u v e' f' g' T H rl ru' rv' : ℕ}
    (r : RoleCtx ℓ u v e' f' g' T H rl ru' rv')
    {j : Job} (hk : jobOK K j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2.1 j.2.2.2.2.2.1 j.2.2.2.2.2.2 = true)
    (ha : appK ((j.1 + 1) * (j.2.1 + 1) * (j.2.2.1 + 1)) j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2.1
      j.2.2.2.2.2.1 j.2.2.2.2.2.2 e' f' g' rl ru' rv' = true) :
    JobCase K j T H := by
  obtain ⟨e, f, g, ru, rv, x, sf⟩ := j
  simp only [appK, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at ha
  obtain ⟨⟨⟨⟨⟨⟨he, hf⟩, hg⟩, hu⟩, hv⟩, hsf⟩, hsz⟩ := ha
  subst he hf hg
  have hT : T = (e' + 1) * (f' + 1) * (g' + 1) := r.ctx.hT
  rw [← hT] at hu hv hsz
  have hx := sizeOK_sound r.ctx r.bl r.bu r.bv hsz
  have hs : sf = 1 → ℓ ^ (padicValNat ℓ T + 1) < T := by
    intro h1
    rcases hsf with h0 | h0
    · omega
    · exact lt_of_le_of_lt (Nat.le_of_dvd r.ctx.Hpos (r.ctx.s_pow_dvd_H (r.sl h0))) r.ctx.HT
  exact ⟨ℓ, u, v, rl, ru', rv', r, lt_of_lt_of_le r.bu hu, lt_of_lt_of_le r.bv hv, hx,
    jobOK_sound hk r.ctx (lt_of_lt_of_le r.bu hu) (lt_of_lt_of_le r.bv hv) hx r.ctx.garcia.2.1 hs, hsf⟩

/-- Soundness of the cover, for the role context of `exists_roles`. -/
theorem coverOK_sound {K : Kill} {t : ℕ × ℕ × ℕ} {js : List Job} (hc : coverOK t js = true)
    (hj : jobsOK K js = true)
    {s m w α β γ T H : ℕ} (c : Ctx s m w α β γ T H) (hs : s ∣ H / Nat.gcd H T) (hmw : m < w)
    (hp : (α, β, γ) ∈ perms3 t) : ∃ j ∈ js, JobCase K j T H := by
  have h1 := List.all_eq_true.1 hc _ hp
  obtain ⟨j, hjm, hja⟩ := List.any_eq_true.1 h1
  obtain ⟨σ, hσ, hap⟩ := List.any_eq_true.1 hja
  obtain ⟨ℓ, u, v, r⟩ := roleCtx_of c hs hmw hσ
  exact ⟨j, hjm, job_of_role r (List.all_eq_true.1 hj j hjm) hap⟩

/-- **The assembly.** If `tripleOK K t js` holds and `(a, b, c)` is an order of `t`, every context
`Ctx p q r a b c T H` leaves a case of one of the jobs. -/
theorem tripleOK_sound {K : Kill} {t : ℕ × ℕ × ℕ} {js : List Job} (hk : tripleOK K t js = true)
    {p q r a b c T H : ℕ} (ctx : Ctx p q r a b c T H) (hp : (a, b, c) ∈ perms3 t) :
    ∃ j ∈ js, JobCase K j T H := by
  simp only [tripleOK, Bool.and_eq_true] at hk
  obtain ⟨s, m, w, α, β, γ, c', hs, hmw, hperm⟩ := ctx.exists_roles_perm
  exact coverOK_sound hk.2 hk.1 c' hs hmw (perms3_trans hperm hp)

theorem groupOK_sound {K : Kill} {g : List ((ℕ × ℕ × ℕ) × List Job)} (hk : groupOK K g = true) :
    ∀ e ∈ g, tripleOK K e.1 e.2 = true :=
  List.all_eq_true.1 hk

end

end OreH3

/-!
# Part G4: the chase, computed in the kernel

G2's scan leaves some primes `ℓ` at the position of a job `(e, f, g, ru, rv, x, sf)`. For each, `chaseK`
shows that no `Ctx ℓ u v e f g T H` exists with `u, v` below the job's role bounds.

* **Objects.** `S = σ(ℓ^e)` is split into the values `C_d` (`d ∣ e + 1`, built by `cycAcc`) and the `T`-part of
  `S`; each piece `G` is checked to divide `S`, and its object is `X = G / gcd(G, T)`. Every object divides
  `u^f v^g` (`obj_dvd`). The objects `X ≥ 2` must be pairwise coprime (checked). Three of them are impossible.
* **Two objects** are a power of `u` and a power of `v`, in some order (`two_ident`): `identAll` identifies the
  prime of each, then `fullK` checks `σ(n) ∤ T n`.
* **One object** (`oneK`): its part `X1` with primes below `2^16` and the rest `X2`. A prime power is identified
  directly; a product of two primes is split by the tables `SP` (small primes) or `FA` (a factor); a prime
  `X ≥ 2^32` is certified by Pratt (`PR`). With a known prime `Y` at `u` or `v`, `tkK` finds the third.
* **No object** (only for `s`): the window of Lemma 3 bounds `m = min(u, v)` for each `H`.

`P16` is the product of the primes below `2^16`, checked once (`p16_ok`): each prime `q < 2^16` divides it,
`q² ∤ P16`, and its prime factors are below `2^16`. So `gcd(X, P16) = 1` puts the primes of `X` above `2^16`.

The loops are `Nat.rec` with `Nat.*` operations, as in G2. `wl` passes a value on in canonical form, so that
the kernel evaluates it once.
-/

namespace OreH3

noncomputable section

/-! ### Helpers -/

/-- Continue with `n` in a canonical form (`0` or `Nat.succ` of a literal). -/
def wl {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ => α) n (k 0) (fun m => k (Nat.succ m))

theorem wl_eq {α : Type} (n : ℕ) (k : ℕ → α) : wl n k = k n := by
  cases n <;> rfl

/-- `p` holds on every element. -/
def allL {α : Type} (p : α → Bool) (xs : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => p x && ih) xs

/-! ### The product of the primes below `2^16` -/

/-- The product of the primes below `2^16` (checked by `p16_ok`). -/
def P16 : ℕ := 0x5ffa2bad4ea35a04327da80510a0f881646a47a75969c3b945c8e9522b2061dcb451dabd24fb2d6801e6381c36dee9569c3c504b10f2cee045ed71e339ac972cee688c7307d728eaa30064c689f6b4a3cbf86fc15ac3e9c53d4979b510a203d9fbd16e8e95521adc2e769d5b2521197dec038475f99bdd51384f1c798857164d2d96e98ae22acfb7d265015663c7c0a18985ee0b572d79f33b0362174aa177b393418b3f4de82b84c0c862bbc615c8e9119274f91b691dd411094a8f7f28eadd7a631c5630c99e37e72e68304239d68512e36938ce9d194a2aec74f303e055c66929c91d841f20223ecf61ef37e01ce18c55f91f4b8c0b9e747eeae9e62ea636bcfe7c5ef9963bf0029efbf1db10abe8412756595847eacce0ce6a2faaa4e91a364e78637781afc8c8936be524556fddd3800d88d2841e320fb0042bdf29dc74e95463c3c1d0409ae7c68c0bd7b76087923391071ee5a3fe90cf9e60e3dcaa1922c92811bd14d2ce1439f61f6dd19cc1c75c179cac2bae6d94cff694c53a87b8e1c972051c2cd0b15f1cc5018aad164720b7810aef0930819e79512e9d6dd97b9a04ac147b6ac8001e66d0a09838d8ad25b88de1cc8339069d743a49f847ebed2e26c041c4d1036761cbf38855e21ed804219845fafb068554c80e092a5862869c6d70ca7ed81922e936de433cb874b6d21a99fcd595e4fc4c9cc31fc24e78483bc712bd9fb5a456fe307fe5001f2f5920d54a5f91f528e69cd2e4e5f10d06eb23495a346e32a8f068fab67a59848b66f93657aa838bb43771d61a4ec66e3d33d364dc162db635e4e2d41ba4d0676acdf88406e29fc62c554e690aedf5712335e26f0445368e1e20fcc78b7e688bab4e08c312c4224e649ac809d14293a8d507e0b7eb3d6e2feaa4c2787f110b2d7b2f30c840738d2a5036b77cecf75a42b64ac92ee46032eca3bd8f818eec4579a6513efbd0aff4f9039894265fb344ffe3fce1ed7546cd371e125eab19558ea7b407ca3ed23b7c7e620f9a58d08ae5210e2bd66cc08967d418755fa0d0905377a313614fdd0f65e775b6f2920dd675b2b3e528fd47d7397721a5abdd78b96b7f3333c2fd7ef960ef2d9608c4e12f6d108a8e21435e8e9625c7d9f1523e15aae6b12118bd2769433c3859cdbf3914305defbc0b697f6d7544fc8285a6c73ccd01dcf50d1d2abdb895dc43501aafd7aa956dc86beaaaf7c1c2620fb898f8e3daa4999296a2ad9d156c6658123ee9c1e176334d51bfb324a56cf96d04fd98551f73ab8ed58bdcd7302ea7faa2db3a59264e4ef95b5fc19bc52f9bf3e301d5e7495676f21ac1a6c4d559736aea364aeae585d06173a0ec39401542615cb2dccf72f6f28190d829567ee10aa2857cea784476652dc97664a0113041d3c2db3e59304443bb7ff6187bb74da965b77630962b1e15f52733f339edeb79a720e78e85472be4794d547750f86b32d635b8afd594ef36ccb7b824ada73883ea2fe4f699a5ddcc79c6d2ba5aed22736bd9e76470871f08d54856cdda78c9c2e949a18f2b9763036551f010fc7c8aca95d23e3a20ae7e8137910f5398dee1fbbf5b0dca316cf5c1b8d389fe168f5165872a32830f8fbef3467e35eb120f78a7a1dc75fe55cdd420889240bfc188e9d01e9574f69a7e5b6e5ffddc010787f178dc7bd6f9c9284367b14fcaae69bb178a0f55115c596aafae28c1109fbd8929ea4ecf101b41c0c2bca6d0a0cdec36f32c63e478eff00d6a0a9b72c2d475a04fd6bb09941093c9ed57c2850e76a8c127dbcc7f095306c4ebeb82ab2418548ca5b581579f550fda7488ec8446a68b99ae0a7bd97618dff22e84133e839a3854b34a4bf609561f31cc02747d6a8a5e7832132480fd9f770cc079aa73659267b076245b03c08de616b53ea0a26a1945f93213d4026efc487aedfa75e8322d9a3027c7ea36506e309d36a426b5d33720004c4f491100ad6dcb99ea121687a32667b11077322435660d7467979e455b0382e963d769def4c4976f47fb62c24cbb8b2365104a77b2ddd24be97ed2c476b294282485fe7278b80042d5ddc6fb7921aad40c234b73784db7113ae81b7077a7fa5c2d6e0e7ffcb87d18454fd37aea2420102900ce305c67785cdd843fc6d464c679dc429aabb90b0fc5a001e1a6e2c02862c849c8e0ab975d7ad281f41e7582de111d5aa8e20606cd1ce35faa4c9bcd73d7488619282b110e7b32686bfd9d1da022eae02f25140770c2119da55f309cd49c365c56a263d633b1c2db127f2bd5a0f724875cb4d50112554b8cff93200ee28c726cf421f25c3e5c255b1ab41ee41063bc27a10380b6deef8724c830e6e1d127f25d4b90714fb22f0318e9ba60be9baff96575a1782019572601a4c9a9de182e66987e9ab127fdb56d60070873035ded72ab02adcd871206159b55a8339ab2e18c3217a4efd476c84ca83e77faea6fcd2dfb531b97b106d4be290422d031ce4cf41bff81e32514a3499e117315865c590ec7532ce2f01032e9074775432df7a54a8ca43c653f09859c1525a482f789dd535ab417003ddd2078b9ef5f792d21d9b121e07a126594777635e3adcbe098566caf81283243843564a0c75d3db5a21218e760e90e7430d882b27d056eb5b40a9e95d5af602c221eb263c0e2f4d92403b0686c61c4dc781286ed0aeef8e3e8d316a7193d3b9dd14e700778a56dcf11409750d1d1c7dec4b1206c6cfb699fd9798dc76008a54b10d1058580084b521bef07949657efe929bc02210ab52278f8738a3c77f6a9ce2fb5b0413e6a39683481befeab322a1023f31d1c00369363d6442966fecdb215426d47b2fac28ec73d273a6af7b3e29fffc329e48b9925f0de9a378f2dc19cd687daaef751c0d97675119f493492f232e802187e965112062773b64a44c99e61e66cbcbdd9f6f7fa57f7370b7eb82346ba4dcd0c13950267632539b567078d488d1a96562d094f58bea92da8157959fee309602208aa411fd8b9f38aad362ce27a613a02939fd9a5dd77719d06b0fddc6975404c1c7b34a17fe98c4ca22393d6b0148f3a1ddb48e63ade13c3efb778229b6aeb7675c819d50f8a0a2f4e76fe0d48cf4f9bb7aea2e6e8cefa08fec4f2615eca86370c4acb8ca17c1d43afcb5f9b84aab024be7b1cfc4ab2c97d646e6b9a15967cca92a40d19437677669e8ec11e7690cbc965480635c419b64414eb4a4434deac0e0f6c9689eee5af6ca6959a67fb6dfc45f9de06dcc2a38e01e7b880ce151c8885aeb9e5b513fac57aa5dbb2ec8f92110b96347e5debd710929b15973f41e5cd33e59297fea93a0b45f173c9753fcdc33828271c2f9dd7e142ee045f09fe3e185ef0ecd7192239e683a57c5cfb9e25f5dc3bd9b8f6fc066d006f6abe78bbaa44dd140cfe03b6dc1b5e23ee8ce667f65be32928b5d9fa4492d308d570877efb55fe16ce00503e1bf6956629e5e0e328a9fb37950f72953b97fcd8a8bfcd51ef53786b0e9df1b82b51afde944e315fd1d3cc11c9742a7d7734ec8ad702561c51c7ae39d55218c3b23a5c0af2ac36f4275e6b1f3cde75290940e163c428cd66f1111ea6b0a82e733284829bb3fae1a7d6a75eae04d9b17b8d749d33cf113fb4db1e61178ee54029d620a268b3f008771cbc51da3016c7786ad811f2fb030578e126271d94a712a4ec0f6ad16bd1445dc5bd699f539abb661f9de42abf84370bfa39553f013c5cfad64b6605deb76f80960f5062248ab189f8eb1c6f7d01ac77ea88c2bc9218e45070f66aec323020e1cf916510049304c953e63dff6474a58f2d3fb4c9c373df453522cfa09eff6f2b9ab174d803694bcd1869b5c67a701078e6fe487b2bce0bd6b7f96bdfb1d9d7d22b2884220eddbf3fc5142788c7b2f54b7a636cbf417939ac3799186bf08c8cde9f7cf6161c7ea11460bbc72c979b654a485f29cb4ae63838b1a0bf624dc50791a8152e0dfbb7fd86fa7909e025ef1dacac38a6c3e4d2a3fa6816c4911c4086e9cb0f624c4aa278103c93d27fe69c2f1f11766b6995d443bed969bd049f0e3c7a1e82cee5e70414701984490c95631b5231eac7133637065dfaf508bee710869d51586fb32739257bb90b9223d7a561d43f72a0b74ec9ea5d12bd0fd763c84a17a3c9faf1b445c777123c03a1681822348b95f0e8c52f6b1227ec85297aca38fb55641b5f22059c383dab220e3dcb69db51670ff6aef897a5965e82b6834c0038f7ab4c6cfa3aa7e373ca49cc5087314768be5b8d5858216c959d67f0037792f06ec8293e77411782ea6f087c6c17f9b577ec89ceda7cb88efcc6f7513909f458c1c6a2cf010b1800e69daa1a6586e7c6d47ca4e8f53a933313bbcfa7b2a8f641902204fa98fd29f61f4093bc51082857197c40daa6346d5869c3a8065fda21cfbddb16ed1087d1d2b8efb07bd2fa8f748eca86a2b2e5dc1b20f902b240892520ff335ef2664239b349a92741d273641e640b77a1ed2bb81aef87c69d453543408dd783ff72e809a68288dbf1fa0d99de6d98f913aab9db760b10bf739b49bf703c417bce3c63a522f5c0305e84ce4c755b1f9755c513f7f99b1e1ff00de2d19361a58d42e96b41c40dcf0a3a876f20780047afd000bbf1e61574568730692829b58f180089a4de0ea339c4840aad6c517e269ecb3036eebffaa19ebf039b990b924299310edf4be97c58b150596bf30c84b8bb6a27a21a22b1b901f45c4107af5a1620094443d404a93cdf142ebe32ecfff812a6020fd1db4124a2a2784a1893ba98f715dbbe3a3724a0cb9aa912212ee6511ce527c7050b350f1f8e41670c3fd6a1627a64dc0ead5eb4cbdc68ec613ae2a3cf647e91ae16698e2e07547e4a3288f64aa9ae8e33ece554d6087c25f52f7ca4588aaeefd92ee2d48ca6a3c0b44755a80a8659aebf4930d94638556e399ce516f4eb934d894d08faecb9bb22cdfca0428e941d962736abdd0ef300b1de958196f25b7fbde635e4db0cf4c26ceeb0348b928ca8b6e4c0e9b7e7e7a2a88760e7ffd532439da9900be1a2182b198a07aa55593637901fbdbad4dbe549bca9dda9347dc9ad533b5c9bd4b40d774b5bbde0057d9521748fd8387c2c6078143f7311a8ae37c8477154ae71e1464b330320c4d00356658d317f3e7264260d423b33256128a57a63007413cdc5361262d246a2a4662aaa43b779f342e5b0ae849f948a79e88e216d501727a5da7b407bba7136c396c34990a465566816d637fa9deaa176beda8fc41335a6072e9ab887b174bdc1927ea65dea778bdc14d9be61994bb75fb0eebd1c8d7d1efc1888d2d43b575928c784cb39ffdf98d0ca1aeea66a77508d165c41281affd39b78053affc8059e7d3545e211460562637ed263195b647f256701c23042acfa77984a485204c5c03ff6beb44ddfcaa3052809d3c0f6bb3458aae2633789d69e04b5d8bef0fd3e33aa4f5e4bf42b9c259572295bd17dee69a5dcfd95111fcd2a22b35aa6e0e97090f01c87becaa0b2050f9a1b23c3b8890a8264226bcf69c46d57d6dfc56285fe798892a9346ecf53efe533616e90d980a43dc5d3248b9b2e5250941f7a45050c0090bade2a8748fa53eab924939ef966c434c3e289d56cea316612c6a93916957b79cba71491f44b88327148a278aac64668e37bfe8e84dc21c55898488098b2aaab605ec863784c696cf7c15efbbcae986983c35113a5ebdeed43424a5bca08edc9aa2d7ea288713c1d2ffd696062f7e26889de7739e05fec3a2d90e14f42831fff082bf575c96247871cda3dc64dbff6710220ab45eb4f326d5212f97a61be38b872fda7259ed6040c82c1e8a4cd11ce78862eedb37df0a478680458fbcc9525ddd9e10fa0c59f64b52c163a295c45fd8d793e3a10fcc86d90357471b2ca1555fc819debf0731c2adaf823df232b937eb301459c31f95383c67fbe3b5ccff9982c02799e97dda63630eb11c0f568197d4f61d6cc7705c0339aba7f4e1fd97ef30b078de3c99fcce317b0d29e355feb4353b604e7b6f4ca2ec265786b137c8a2eb232352df43b257ea9120b18875298146449283685bd406b1682d802bdf31543deeee24e25534ba5af1a82e231e08408ba92baecfa90ab87bd92b25d048ccd9637620d55e12aaa17aebacc8054532b05a26fc2ac57c591b5697e6b2c984acb22742132f84615c74d5e2f85fe3243b979b9cfeb7816db8f284d67ebb8169a1641588590e9c39c2a70d47ebb643fe520d88ddbdcee75341cfd6cf9d7d7ace664d55b51d0ff65de714ba802744180dc106989adc71165b1bb53e99e4498a301fed19a1819c9f84d4a4c25273e9e5411822f51315e20a751d072cace5936ffb280aac42cd97f0bbbc678597d64e460e01ca0a18eda94bab35941dc4c1f5c1afa7d6c583fcc02887f820b9b1b0efa682cab79d4c01749fe1cc2021fd1b903656a89946c1f041cfcc6e90b3c64cc4d4e8406fdff1283824fbf085136e3c74f1a11c98fa1c4f0d2eef4ff370f28fd99900c2eb1ab4a00cb26c606cc263d90442ac64566d56e28c48d88d54182890d8a7cc31346ee14457d9bf593904945f6c2b98e9a09da8b9fe5431bb4280f0956afafc9a68a18e6282d54716f27802000bb3ce9902df771f263b0745c0795d5570ba830b8b61b9d9a0e3ec5fb4ddc886672d2a4bb917e9f7eb8865ffee133fa09997189f423f11df0e962b780f38d7eeaf9c140e1a6afa77bf61155a643392a1e6832c220e21ea4b6f53f524e9e18dcfa10504b3e3efbe3f6108207178750e3ce66edd660e23ad15eb1e0b0d75bbb9a6971d181ce6cbe1e2bff84693ad55864d303890a756e7481f90f01846e692a92a940c3fa54a499be34086a46dd332de054b7234e581c48c1b8c47ed1ef040dce1d8f05ee79c5494b7508df4179c4069979c705b96021825f1e4a9ccd2cbea8e660befaaf595d17dca0051c56ed96259f0c34f0f7edd748e2eebeb78af4c2425cadbc55e774f1a7f5565288c0953bd6f40c57aeafaa0e952ca6948a58abcee25330a69fef2d4e190a29bdba6ae7be26abb2c63f6decb80f357dfb943ed124fd42cc716a1164457ea6af845de0bf7452cfbaeba802045ec40914827d8e5fc621b183e2528dbdaf132a7dfd35948c0ae9f453b17e66141ff047f74b9a83e6101406b9c55594293c4b847e587c51d01308f0251d31f325f350a9367850d6e4633a47017979601e1cce155d9dd358e00a3d134d1a3aab6f8d807ff6cf4461bcd1632ef3ead0964dd39afd9f984c53dc30fd8121e0271f907108c192fb99c33c2c44509272479feae46630eb76dcc63e80aae7e9557892b3fcd2c7bb22c7c238a631a65bde3ceb07f9f011222608bf39a37b0fc310050710bcd549ef767f25152dde712c3d4f82fed65a2098ddbf7277b00bbadc81280f5c49a4d6256509a076c53482648cce25aa2c191c9e98497f253a23ff1579b6c150d0b800bb4048f31673a3f636bc17689bf22c5bbcef2cd4f27779c3d27e9926666c3df354811f6baea1932c73d89d2b755e474c72a561a841028cf4d4e2dcdc8271e28045cf7030a4f6ea382032c7d1312a6f9a4931e1e61637d4227c9d3916b010888d7218978bc251ea1debf96701b274337001105c1605c6c34ad4f3d83328ac4db18ba0d62a73cf8b0b461f153a5bf1e1dc6fdd33efae820d5ada69c194a73bcc809d28f202db46e78fc23aec9f871f068c89485373c2376808ee45082c326f4d87a4c4b6ef0ffba3aa0105c6b03998dd5c207185f48c4e6e63c3be86cbb6d6e28ffcfd1f09fcd18493bf6678de7601be77a5d37390a78bc890eb39cb4b6f0c47ff021d3a308f1bb470161ed540f375655e89e4ba5a5eab57dbd9072c0ca2c7b231ecb5cd0cf07a1231b98de57b7f258215ae7fcd8db04ca4fa9acfa7b49dd2dd1eee953a9f119c847e229e3eecb1d825ee7ef66ada2e6618bd758ecd093f03949ae207dfa8ab7de1dbb7195772a35b6788a9a77dc8cfd252d3c7b40f58601de184fe4e33bd1be23139deddd851fb0b709899c557ce08be9d4afacde5e5f8508acba619df8e6ed138a253c571c0e9d9c71c4b7f99d1ee9a705b606596dde932b31d79b7521ed6ce12a20fca304b8a652014e3a5452d1d70de95d1eba154365fff6fc1011ef7ca8e5fe6a109e20a4173f9918c3a68626416bf9c5b0a94a37908f3ba810c8e4e968f0778fd98258b8b8f346700c89001d726d56fb73dc9d3cbba4d1208c01f73ec2065ce539bd6ff996759d4a35bd51767a9373745fa06387a12ea6fb859cb2c601c2cd8615f08a82aec3addd0110d581a96db0b3cb39808bba18f1ab61568be2960c4641d245dc1568ac6348dcf3843c7b3665556847c8fe0ffaec3002c493d9495c380199b13aa7bf900d11f0305f6b9c6a45b371bf8437edc73aa16d29379c2691dd1109d5255c024e2d8da3932334e85754169ac4927cc8af1f80efaa04ebb7b1efce49fca2c5c64dc3ef9120c6df5a7cd70737c7d223f6977ea127a3e5f31d0445232e310642772ce18f622c4d846b85cce11d211b0ed19cbf2deebb1acc4c9c48672a3792fa35e7dd6d2b5f3b30445a475603dcdda179c093deacd8f71d36a48ba43e08036cc6b0f4aaf6a237e68bed05d94b90b59a8b2e16700d8a01649c83e2762ae132fe435fbada501a19c38fe22a78c68c42e5540092e5b9f68fd0309ccf1aef2d4fdbf1e407a1f13f5468c9c0cfc8c62f0adb18484dbb5d91d150b6ccf3c57d6fe416feddd440503b4b9a1447b938e6990e4d217d498ccb4064c637bcb18595b9ab8246712d2bb9069ea2b02f1b8c43211b637cee2127799e9d51ccc4ccb3c6f87ab50559be364346c49a72c3c598f9c1cd79afa812bde64123248ae2e444223ef29eba3bf96578f57e02fa3d72516fc9b2bf5280debc1b5e0af763f63459d93e061d78aaaf3bf78a0714e0bcfb1a03063a65c9a20ed1daa0f18f89d0494e4c75c7d520d39407608f475ab468f8116110e1f9a77b27145ab71ae06ce7689485a01577a38be07dbcad44fe121705f4921fd49e404bb24e62d6ef068ad91ae16eb5f8f55f282062d50dccea18984554f4141bd295454b298a468e2f92cc82e9d62bce8be68975d74ec198a7a2844ffa4f94de1849a14752911c85412d1d506d6e6ed28525ab641a4996ecaafe26190486581bcb1bcf3cb136060d1cf649c121e3041d84257c90af17cb514276aeb0e39339c746a739bf4a769bc5a7e27165d6f39b142745274e9c672453cddb3b613cf227f66c20316e45ee72beb7e5ac8bd69c19591e9d1a669837533f3852bbd841dec4c8e41cc32fe17acefb26fe57fa91321ad113872406db3eb72697544c7df709b9129944b9d99f6afe904181d5ec61d05e73eef170db7e46d264b1380c4189a0ca5e76a0b5b8712964064fd41bf706d9c834905d23a31ab5a039385d38e370fec63df0b86d876ebe3aaf011d3fdf93d7c663519737d32d71f7b5af4044a91d2c5c7eb0625886edca8a0295f4d2e8ead2b0d290b3b855d3e49880286cf720e5076299a10a7dc43cc6bd236fb47d28e5d249171be047fd000e89d08e065521e65955aacb118e071ca3193352072047c6ad97e92f7cf9d1a00384573de2440e946288cb2e8274539139d594a2116f747ccb03274763151adeeb946fefb4ee0ee85a4099f7152be87640163fcdb9a5769aa0cd19c16d8ea5ab883787ecdcd4531363c7f853b9206eeec6a5dad41afe757bccfc7b3c8a4f94b4218c9091ac1b2114aca5a45ee1d8feb57c66db2d467aed04c9310b5a1720d737ea1cc136bbbf6c8e629fd440f8457ba1ee728e72d8fcfa674b6a502d04b38175386a87cc0ad07ad08254be0108873dac1f80fdb92c69db8f9a80caec42c07145635efdf670dcaa89029a48e81cb3072ddc031307d743127ca6d484ee4bbbb657a00381de992c3d8ce01f68fb6ae1957190717e37b9bea454092e69ea72c8c13f2840d4a41d2b70e039b85f8d9219cefdc7dc90d2a516e8008a27ddb2f06c11614b70371fee3ddc84c9aab34d681f63b34a0dc81e82fad464cf2a0a734504d4f0263cd8c5d4c621363e3426b7af3ec4dc0a04ddc3d98ede9c6deec4d1afcd2a7e7861bcba72019f0b84d97b37154b1c7a7f456a6ac499098771214675670ee34af1171384552842583461ad35c0afcd1421a42059b9ed0786b99288dd516d132e8bcf6793908487ed8f15c8446cc35030749312b14445ed1dc6fc94f4e52eaee65d4c63155761c90d4e81c70d1f92d0339637eb3cf0d15d9c8464df9c87777f38a80aca3ba790f4d08da4390997ed24bbae43ae989d6758ac0cc3234dcac8443e80f0c512899f6ec2ecf425cc29107a3a2f1099feac2204aa9c11317e127d80255943855167bbbb4bbfee78b559d1eeb4611ec6cf7432c2505b396f5cc3788b78cb2003a1f2686834c3f791d6ef37d7a875575e09eb77ae4a0adfdea7a6efbad193079a7f8366b1566be8ab2f1f2aa63b8ba9a4db0b3b1b099a4947562e342d77498f17e4c1b7550c20b47e05cc851e31d5aeb576249787e8ed07f62f4dcef0fe457bb9fd85d6697f98e5ba5d4d9e221b06f6594ef7d83b7b34a3a310151e436f2ab06fe3b47ffa750d0c5e0f456db3de45a064af194eae3e37fc01e4d00da7157a89bac83da0d6547cc569da6f3ce41be8f48c546daf2d6b060ae0e1ac66e9ee2e1eaf767577242fbc7bfd0d4a0fcea6bb5e0f816e84ddda33f7c54f714f0c389877c8f91485e7bed31701a1a1bef244bdd508b48ed7bc3292f0f45948a0edbe8573a9269d1c79f662caf407f02ee57374a76b2e719a43e51f3e409d5c7d944e1e9598b488499c065159bd11f3754acfe44d913b25f40a8f35e1740d6e5badfecaf067c0e7396f19ae0559cf5db3ab5c24082268e2f274b1d514489b4de0aa446d48aed8dc94051e4c520c6cb49b3123a6a6fe47f1d540c0e654b3eb951874b7ad7f70ed85e27140e5900477de94222517f9632127f567e1af1412b6a897f8252ccceeba8736b2b7681a25f953488bdc5622b843f02711c5f5c6861488ea927ac20d6ede2379f97250840262f9f42dd7402bc99e7d61879d8ea2882d60da8c3c38c556c8be30ac86d396b71b16bd07480f60ab462a7a9e6008438bf4d8602e474b6e62698169243159ae0a717f309878119fed2f8db42f4d345fa1d861e12585ee2f731083db9f378e2ed0e5fa84a42981dc87c5761d4919d7fc43c667974700a2b82a5306dddf637e207c5b2c539de8c9f7af4b34ecfc1bdd1b697d24e85d3161951d728f773b1c84355c7811013fbcbec1f9329b6c72797b751e0c27026d9e434e51733eb0593231d259a4ab6aa41db3b64f9c91b6ef40a8d76c7ba514d5f76fac515962098494dd56d43a0af0d9f646650b4adac58f84577f68aaa95cb7fa88086dd5c0d8332914540b022ae16fb55c4bd65b10abf012d9dd9e362a2f33fe071af582c27cf6ac35bc9bb4ce5cfd3c9543560635857fd8e9ab02089b535fb9a2e2223131755e4aa139cd964a6bdd430d8ff1bb2ca504fcda20d47bbfe1c710204bc0d8c36094a55e4194f41dce95652f26b25fa25fe5c03e0b68158a39d20a04f8c0bf8497d4ab20157a7536f56e07620fdfaacd310a6b4a8e4fb3276eaf487a43e463bdd2dcf8e04838d0374ec52d81933b477a083e26ce37349090be0a3a862193744955857d0bdab339d87b185b9af67742cbc313828b1e8831f7f30522f668a3bb56c3cc45f5e7d48885e56a13b14bebbd82e1fa500aea45aa3584e2c740821ba4e9c45c655f9c5e6c71ae910f725efd9d7166306e1fc103767696c10cf8bb78ef69cbd294c45d87b03457e66716208ca251241e4277dff8c17f6af7c2ee19eda81b4e9bfc21ec7b68a2d1dcdba5a0e69e6be76ee51e5449c39e083666111640781a348d4e512104e488a3a9e85e1f58fe25e65eff4e42545f71d69c92d2b71ea3948f4af7e5bd5a1f3cd87f0bb474896b623f48b6328e2430df70a4eed5d6d36d0a922f8400d5ca70cf7edbf46802a05121b5ebb4f80ea9056f4bbd6cfe621839eafc9773ae3b66899edb16b7ed7ff3063bcceb868bcb4643afdf1e880de5be407f84b779cc85a3237fdc48819a20aa9b4cb6c8c9b75667bc0584f134beaef3e96a9403040132e505aca4a04b7dc294fb31aff3e0a23eaca698f111022ef05257776d52ff949730e4bd8fa5807d1e976468380bf090a52200cb28c821698ecb99e5badd6648c4887eaadbfa42bd927c1d014fb4ad0b5b2a6ce423a7253f9b5664cdb4e0e5108f51cb5544d75be698ce676313193113f22af8b3fdf9f7c689f4ad492ad508518c345709834e3def26fad6ad474cdceb194360ba7a87a6595d80a7f09d2e75dfdb2f9ad89569462b3e8162912d3aaf8ef65cb641b6efec746405420d3228d2d7d090701b55e76c87eebc70579a83e429524be664c10411d4e76497d13afda0a2299ba17e6da685aeeb1607a0bc6fd6820d663635e58d2789ada460562e1a314f03bc4d7e842de1c1518cdc73f70115e669988cb5e0e55b9449ebeb9afbf762cc82e4ac84fe6272564e9eb62f1a1eff3989200b4ed2eae16853e14d7cac2cb9e8af564e705c899a499b452ebfc419980100c708bd00cd0f633c773abeabf35a5d70186c63c7e43b9a4cdbcba1be99f047fa2e53e7194af3247bd2f9f0556a06346f296717812f635203e24408a4525cfaacbfadf3d30f38384d95e301b287f62f0a593210f673f78df0d44a9e6d09e3791c4e42dcc562aeaca2aa77fb0a491aa87f47f947aa83be3a46cf7d09ad14f6c8b50cecb5a4f03d027f10e1e1c9356133e963d65777954e26dc3d58be0652a42a6b8381c01ce55f7435e6957fe9b1951e2c01539292497f59fb074bbcc98e82375e4d40ce89ae9a0dd12f4799e343f73444c8ccb0680706c95628a086bcf01aea3265f17ade8a07c1905040316753b2661465ca91485d2d14a8480fd2add5b7d0be99f5d3105d8473f432b87543790083a7da9b6d5d084938c926d61703c722f3eeb6a279f148e762ed9c88c3c18d382515b0b5a63fa01c2d607eb06aafd35c8aef247bab1a6082bfe329ef8a94b636cd8660499fec8e09cf14250c964f80d497182a3e1989f6d5b78389e96ea85d7b67842680ebfde46d978dd8ba33fe97652396c14b532c9c387fb3630fc5e5678b5ed7c7bfed5c237170fea0f758670280d371d67b47ff6c50f1289dc736f801c4b8819531600c41726e0a40810db7e86ee49b3d6c4daf2a063ee207934cad84db0e010a78152feb8f1c9e9eb48ced9c4323aa960a32eb01b5b1c4db2b7d5abbacba7f46241a3023c08bd70bf283b7e3027ed6c2d3e06388ce14992eedd21cc5943a5c795c890b677b71597deeee39957e8362b47e8c74e58039b4e0e175a54a853bbd049ac964ebc6c458e4c5dfd65c68d36a0987d913d406d59a6db74d437fd5290a6c7acb8382b835a730684a58bd3c4809b6ec21de46ac5da55ee4612c16364fd89a85f8a06aea34eca714489d44eeda6239b6b8d8c85900d2575c9140503ef21f897eaf5e80e3ee40ddce6f1d1f35934dc2b542cc28253e6dc9d971b6460ce85b8cea1a833baa3ce78c6f78ce290f88d7d37a053e1d51419a3ea3b1687cd818de85e2f3ed21478d687f609009061ce21b768cff47ed9647c60ef12cfd28b82e7f1aaefeeb29e126845d2369e4f01a6a21be63f7d3e07d18096be3e26ba8a06defdc28ce90b0576f57984d6db477d3bec4d697eff34e9fb36a378a0d9ab2796eb4a036fb35624112388ffd6252adf53942d3bba3ed321d65d3d8205fd45263102fede7b00950516228a8b5318ee29c51c2fbe2d624016c296d3cb42adf941ef555ac38e8d6feaa55def4b89b7d1b10e303298e24743275c58fd6c7b472e5d6b74787cd826f18125f8bfe5268872732cf77f7e99862d7d4564805fd28235890ae2f70d4ce1d3d88ba74e03c717de6f513f5c7e2c3fd41c76ae63a1091924cb17727c194a30fdf5056c9f3ac939129c3770400479b158d7403721c7a12ee81ca453affe24fc1b42fe3e5de0b6240d0eadb2d04ad34ab86c33ba8b6e1b1f9125ae8c1456ba0950b716c12a33900c8fbcfffc4eec6b4ca0c4a2fdc33e0ca0deeff01cb5e7f5291eb6185aee662027e4ad95ef3f2b329aaa3719d6eff1b01c6294c5721d57ae41fc0f604bd5a98b8ebaa4b7c751600aeaf097146938e8b901f6bbf88af531c7db6da7e7c9d26f95b53c57006a53d940c3e94a8f9638ace9ba7769569add350952cf6a3c8974a47104439be8a9cd7789a456aad434a5ba4aad4667093b914c954f0b5260222c7d1e48b7d4ad7ea09016666c11499e4083dcb31e16fd98af93f7987e7735119e73c0082d88c63ed0613f3baa6efca9cc1369d6a8e262c30b580aff74296d5d386697c8d1398b1f3b8d1eb025cb4cacefa83b7cb9cfc5d2f3a9bead719d03c4742930a773d0556e9533e11dc6688cea408114ecad5cbc87430ae4913bdd0680399c643a54d5e117d796bc5b860c33a6d558ffae0ff7a98f87d04f3544d6b472bd33bd10a0ae5800f24cc14e73573f2163ef753d6c3e9f361cb02e3153f0d652eada6ad61e776166a7dd1d43bce16179efb3a29ccfd8f1e842818c1788915aaeae0635c8dec3aecbb0bdec7d9ba08045ca0f3b91224093ab06dd6390d42f2213079760afd19ad1c18e4101e432e5d19def57c791865dcb02e6050671ac11bdbd4c52cdc7d4e0f5d4f87ff4e7a734cb3ed0f0fbf4dec2d69f553a2316f75c763327695ee1c87d8ef13900be669dcb36bc400fbb57fcad39f5f3152b0e8cf519c7f63d3694e7050c6b8b564269aa42964d89c4a71dd3b9412c5a344846bebc1dedbe7e17801c8d2f2129c9b4185b26b120b579fd0612051adcc8937fd016f1dc6c9d89a483bf045436f32300f12ef53e981bb07c50453cbc1f4352c9ebe1a7f05a555614adc6d47d85e51df5acebeb66c4d6b26f8d01f1bde67486592d8eb646ac81d67f6cc2fcbacbd2034e3090ca0709f0defba2d8e94c81c99362ebe0aaaaf4d7cbca108cfd75d7029a113095c3a17a05490ab5cb0dadec734e2ffacc5fbb743b98a704060b628458fe930a6073b0f7a9b056312ccc3d6c919571e596c6a7df8c4b4fee8dd6cf4e40d5d48ef9e100e6f5a6f8b2280e5f7a4d48f6ac7260567183248d027a672db86cb695a9b92c5a0b6a9482c4a9961456c4b7de6ddbf5cbb897bf9411739edc4f5ec8a1faa424bd09310ef27e86a1bc3642efe1f5a121be175d6b68d4c2e1c56a51a63972543aa32aa967715b26e39b72b8d9b4f60a91ceaa3da5fdae47b8dbf6e56a6eda40e1943ae5e8d71346f278b7a5e5dcdeb7220ca27388fa608ebf5644ad1bdc5d445e1ba1d32d83902837c6e900fbe932bf2ba71b84753f5149b03b735c1a8cc37c9b79c7f4881d28c319e25edea46f2ac6986ae907a7e595d4fe151609e19069211c9c0a88ae4c65b32f71b183c391f83f781d869568b67774927c72de71c98157cbdf2d3b56de569418d23b0004d8f09ace0b7684d6f9ad4433cc7ca471a8bdbd4b4b396fabd9db448e983e8a699949e10e6f18118c5f04fc90b150309dfe40fbb7cfae057e99a9d6e508c9449c59c5e6d133620934577a470e006bf7454b79a11d6fe232ab7dbc83296d7d31414a85ef055fd79f665dfd9001f68acf97920d0c7ec01f12ad24af68ba7988f4305b82925e68442dbb69ac7e07a5c295121537ad12ce64949ca350873a0ddae726610f46a6ccaaee0d89514c3c7d964d642359323bafa732fd39861d0eb1792cb5d29e9e67379ab2631571661028a6b32ab7b7d2fb3d5162a5061eede9ad2ab2dc8e75fd7d3cff6cb209f86ee322af01c03c19d03647cf1718e0235d0c08d1f74437b0147672b4feeef311e62b36896284066c4913c9ed12b956bd0e3b486025c292f26d6f706d211e64f3648c91ea63cff91046ed3a7257dd3d2c6873fb6614dda46ca626c88faa5ea793a7ce0712bd77a7445bd51c6dbcbe3b736bcd969d4bcad019007cf738549e1c6f90c535800790e11eee6215bf8052a61fa4db261f3b36bb0f6f44ff84a683eefdb679bbc6af3c4ff74d491b9b814c8e7f37690fdbf01fbadd989e6019ad978e5121e26b1d4bdc4c1f5faf1c533656b9c17ac5c31f5dfed3785a71b14c2f29245951b253afa2cdb6866f51245ad6fe690393515f129558b049272cacd52f412ea20600a51100e6d528fd7d37f683377a2e69dd36ec3ebd87ffd278bb948075eff51477404104643c1736a28839f8369b185349d5a8e10d9f9688c74ed10848442f5155d128f36b8b1e5088dd7c74fd63ec6e66d2de68956234e899b1136d1d9ddabb35a70690b71fe5d362e89f09f8c0e5f1337ea83369888b726806add4c2bd94e81b7baf9f4dc348d70db03998bc14b59daa253693293a11d1fec6b242000da70dfaec80aafa0154ce2ea8d922bfd94cdd67796c5a24bc7ac91f11e00f639ef1d034a0409e285823e7893bf9ba5f9e14adcb84611c7a08d9aec66ecf48d15cf65f008f32c0c3b0cb9e40db87cba1517256cc1d2

/-- Scan `q = q₀, q₀ + 1, …` (`k` steps): each `q` is caught by `compW`, or has `q² ∤ P16` and joins the
product `acc`; at the end the product is `P16`. -/
def p16scan (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ acc => Nat.beq acc P16)
    (fun _ ih q acc => wl q (fun q => cond (compW q) (ih (Nat.succ q) acc)
      (cond (Nat.beq (Nat.mod P16 (Nat.mul q q)) 0) false
        (wl (Nat.mul acc q) (fun a => ih (Nat.succ q) a))))) k

/-- `n` is a prime at most `100488` (`compW` catches every composite below `317²`). -/
def primeS (n : ℕ) : Bool := Nat.ble 2 n && Nat.ble n 100488 && !compW n

/-! ### Roots -/

/-- The bit length of `X < 2^16384`, by binary search (`k` steps), as a guess. -/
def blen (X : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ hi => hi)
    (fun _ ih lo hi => cond (Nat.ble hi (Nat.succ lo)) hi
      (wl (Nat.div (Nat.add lo hi) 2) (fun mid =>
        cond (Nat.beq (Nat.shiftRight X mid) 0) (ih lo mid) (ih mid hi))))

/-- Newton's method for the `k`-th root of `X`, from `x` above (`n` steps), as a guess. -/
def nwt (X k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
    (fun _ ih x => wl (Nat.div (Nat.add (Nat.mul (Nat.sub k 1) x) (Nat.div X (Nat.pow x (Nat.sub k 1)))) k)
      (fun y => cond (Nat.ble x y) x (ih y)))

/-- A guess for `⌊X^(1/k)⌋`, checked by `brk`. -/
def iroot (X k : ℕ) : ℕ := nwt X k 200 (Nat.pow 2 (Nat.succ (Nat.div (blen X 16 0 16384) k)))

/-- `r^k ≤ X < (r + 1)^k`. -/
def brk (X k r : ℕ) : Bool := Nat.ble (Nat.pow r k) X && Nat.ble (Nat.succ X) (Nat.pow (Nat.succ r) k)

/-- For `a = a₀, …, a₀ + c − 1`: if `q^a = X` with `q < B`, then `p q`. -/
def rootsAll (X B : ℕ) (p : ℕ → Bool) (c : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih a => (Nat.ble (Nat.pow B a) X ||
      wl (iroot X a) (fun r => brk X a r && (!Nat.beq (Nat.pow r a) X || Nat.ble B r || p r))) &&
      ih (Nat.succ a)) c

/-- If `X = q^a` with `q` prime, `1 ≤ a ≤ K` and `q < B`, then `p q`. -/
def identAll (X K B : ℕ) (p : ℕ → Bool) : Bool :=
  wl (Nat.gcd X P16) (fun g => cond (Nat.beq g 1)
    (Nat.ble B 65536 || cond (Nat.ble X 4294967295) (Nat.ble B X || p X)
      (wl (blen X 16 0 16384) (fun h => Nat.beq (Nat.shiftRight X h) 0 &&
        rootsAll X B p (cond (Nat.ble K (Nat.div h 16)) K (Nat.div h 16)) 1)))
    (wl (tfK g 64 X) (fun X2 => Nat.beq (Nat.gcd X2 g) 1 &&
      (!Nat.beq X2 1 || !primeS g || Nat.ble B g || p g))))

/-! ### Known primes -/

/-- `σ(ℓ^e)`, by the geometric formula. -/
def sgK (l e : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow l (Nat.succ e)) 1) (Nat.sub l 1)

/-- All three primes known: `σ_ℓ σ_u σ_v ∤ ℓ^e u^f v^g T`, or the quotient `H` is at least `T`. -/
def fullK (l e u f v g T : ℕ) : Bool :=
  wl (Nat.mul (Nat.mul (sgK l e) (sgK u f)) (sgK v g)) (fun S =>
    wl (Nat.mul (Nat.mul (Nat.mul (Nat.pow l e) (Nat.pow u f)) (Nat.pow v g)) T) (fun N =>
      !Nat.beq (Nat.mod N S) 0 || Nat.ble T (Nat.div N S)))

/-- `p v` for `v = v₀, v₀ + 2, …` while `v^g < T` (fuel `c`). -/
def smallAll (T g : ℕ) (p : ℕ → Bool) (c : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun v => Nat.ble T (Nat.pow v g))
    (fun _ ih v => wl v (fun v => Nat.ble T (Nat.pow v g) || (p v && ih (Nat.add v 2)))) c

/-- `A1 = v^i` (`1 ≤ i ≤ g`) for the unknown `v < Bv`: identify `v`. Without a prime below `2^16`, `v ≥ 2^16 > T`
forces `A1 = v^g`. -/
def tkC (A1 g T Bv : ℕ) (p : ℕ → Bool) : Bool :=
  cond (Nat.beq (Nat.gcd A1 P16) 1)
    (Nat.ble T 65535 && wl (iroot A1 g) (fun r =>
      brk A1 g r && (!Nat.beq (Nat.pow r g) A1 || Nat.ble Bv r || p r)))
    (identAll A1 g Bv p)

/-- Two known primes `ℓ` (exponent `e`) and `Y` (exponent `f`); the third, `v < Bv` with exponent `g`, is found
from `A1 = σ_ℓ σ_Y / gcd(σ_ℓ σ_Y, ℓ^e Y^f T)`, which divides `v^g`. -/
def tkK (l e Y f g T Bv : ℕ) : Bool :=
  wl (Nat.mul (sgK l e) (sgK Y f)) (fun A =>
    wl (Nat.mul (Nat.mul (Nat.pow l e) (Nat.pow Y f)) T) (fun Bn =>
      wl (Nat.gcd A Bn) (fun d => wl (Nat.div A d) (fun A1 =>
        cond (Nat.beq A1 1) (smallAll T g (fun v => fullK l e Y f v g T) T 3)
          (Nat.ble (Nat.pow Bv g) A1 || Nat.ble (Nat.div Bn d) A1 ||
            tkC A1 g T Bv (fun v => fullK l e Y f v g T))))))

/-- A known prime `Y` is `u` or `v`. -/
def singleK (l e f g T Bu Bv Y : ℕ) : Bool := tkK l e Y f g T Bv && tkK l e Y g f T Bu

/-- Two coprime objects `X1, X2`: one is a power of `u`, the other a power of `v`. -/
def twoK (l e f g T Bu Bv X1 X2 : ℕ) : Bool :=
  identAll X1 f Bu (fun u => identAll X2 g Bv (fun v => fullK l e u f v g T)) &&
    identAll X2 f Bu (fun u => identAll X1 g Bv (fun v => fullK l e u f v g T))

/-! ### One object -/

/-- `q1, q2` (and `q3` unless `0`) are distinct primes dividing `g`. -/
def splitOK (g q1 q2 q3 : ℕ) : Bool :=
  primeS q1 && primeS q2 && !Nat.beq q1 q2 && Nat.beq (Nat.mod g q1) 0 && Nat.beq (Nat.mod g q2) 0 &&
    (Nat.beq q3 0 || (primeS q3 && !Nat.beq q3 q1 && !Nat.beq q3 q2 && Nat.beq (Nat.mod g q3) 0))

/-- `X` is the product of two coprime factors `D1, D2 ≥ 2`, from the factor `FA X`. -/
def factorTwo (l e f g T Bu Bv : ℕ) (FA : ℕ → ℕ) (X : ℕ) : Bool :=
  wl (tfK (FA X) 64 X) (fun D2 => wl (Nat.div X D2) (fun D1 =>
    Nat.ble 1 D2 && Nat.beq (Nat.mod X D2) 0 && Nat.ble 2 D1 && Nat.ble 2 D2 && Nat.beq (Nat.gcd D1 D2) 1 &&
      twoK l e f g T Bu Bv D1 D2))

/-- `X` is in the list of the Pratt certificates. -/
def memC (X : ℕ) (cs : List (ℕ × ℕ × List ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun c _ ih => Nat.beq c.1 X || ih) cs

/-- One object `X`: split into its part `X1` with primes below `2^16` and the rest `X2`. -/
def oneK (l e f g T Bu Bv : ℕ) (SP : ℕ → ℕ × ℕ × ℕ) (FA : ℕ → ℕ) (PR : List (ℕ × ℕ × List ℕ))
    (X : ℕ) : Bool :=
  wl (Nat.gcd X P16) (fun g0 => wl (tfK g0 64 X) (fun X2 => wl (Nat.div X X2) (fun X1 =>
    Nat.beq (Nat.gcd X2 g0) 1 && Nat.ble 1 X2 && Nat.beq (Nat.mod X X2) 0 &&
    cond (Nat.ble 2 X1 && Nat.ble 2 X2)
      (!primeS g0 || (Nat.beq (Nat.gcd X1 X2) 1 && twoK l e f g T Bu Bv X1 X2))
      (cond (Nat.ble X1 1)
        (cond (Nat.ble X 4294967295 || memC X PR) (singleK l e f g T Bu Bv X)
          (factorTwo l e f g T Bu Bv FA X))
        (cond (primeS g0) (singleK l e f g T Bu Bv g0)
          ((fun t => splitOK g0 t.1 t.2.1 t.2.2 &&
            (!Nat.beq t.2.2 0 || (fullK l e t.1 f t.2.1 g T && fullK l e t.2.1 f t.1 g T)))
            (SP g0)))))))

/-! ### The objects of `σ(ℓ^e)` -/

/-- The product of the values `c` in `acc` whose index divides `d`. -/
def denK (d : ℕ) (acc : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 1 (fun kc _ ih => cond (Nat.beq (Nat.mod d kc.1) 0) (Nat.mul kc.2 ih) ih) acc

/-- `(d, C_d)` for the divisors `d` of `n` (from `d₀`, fuel `c`), the largest first: `C_d = (ℓ^d − 1) / ∏ C_k`
over the earlier `k ∣ d`. -/
def cycAcc (l n c : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)) (fun _ acc => acc)
    (fun _ ih d acc => wl d (fun d => cond (Nat.beq (Nat.mod n d) 0)
      (wl (Nat.div (Nat.sub (Nat.pow l d) 1) (denK d acc)) (fun cd => ih (Nat.succ d) ((d, cd) :: acc)))
      (ih (Nat.succ d) acc))) c

/-- The pieces of `S = σ(ℓ^e)`: the `T`-free parts of the `C_d` (`d ≥ 2`), then the `T`-part of `S`. -/
def objGs (l e T S : ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [Nat.div S (tfK T 64 S)]
    (fun dc _ ih => cond (Nat.ble 2 dc.1) (tfK T 64 dc.2 :: ih) ih) (cycAcc l (e + 1) (e + 1) 1 [])

/-- The objects `G / gcd(G, T) ≥ 2`. -/
def objXs (T : ℕ) (Gs : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) []
    (fun G _ ih => wl (Nat.div G (Nat.gcd G T)) (fun X => cond (Nat.ble 2 X) (X :: ih) ih)) Gs

/-- The list is pairwise coprime. -/
def pwC (xs : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x r ih => allL (fun y => Nat.beq (Nat.gcd x y) 1) r && ih) xs

/-! ### No object: the window -/

/-- `p k` for `k < n`. -/
def hAll (p : ℕ → Bool) (n : ℕ) : Bool := Nat.rec (motive := fun _ => Bool) true (fun k ih => p k && ih) n

/-- The upper end of the window: `(m − 1)² T P < m² H S`. -/
def wcond (HS TP m : ℕ) : Bool :=
  Nat.ble (Nat.succ (Nat.mul (Nat.mul (Nat.sub m 1) (Nat.sub m 1)) TP)) (Nat.mul (Nat.mul m m) HS)

/-- `p m` for `m = m₀, m₀ + 1, …` while the window holds (fuel `c`). -/
def mLoop (HS TP : ℕ) (p : ℕ → Bool) (c : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun m => !wcond HS TP m)
    (fun _ ih m => wl m (fun m => cond (wcond HS TP m) (p m && ih (Nat.succ m)) true)) c

/-- `ℓ = s`: for every odd `H < T` with `ℓ^(v_ℓ(T)+1) ∣ H` and `H σ_ℓ < T ℓ^e`, every `m` in the window
of Lemma 3 is checked with `m` at `u` and at `v`. -/
def windowK (l e f g T Bu Bv : ℕ) : Bool :=
  wl (sgK l e) (fun S => wl (Nat.pow l e) (fun P => wl (Nat.pow l (Nat.succ (vg l 64 T))) (fun Q =>
    hAll (fun H => !(Nat.beq (Nat.mod H 2) 1 && Nat.beq (Nat.mod H Q) 0 &&
        Nat.ble (Nat.succ (Nat.mul H S)) (Nat.mul T P)) ||
      wl (Nat.mul H S) (fun HS => wl (Nat.mul T P) (fun TP =>
        mLoop HS TP (fun m => Nat.beq (Nat.mod m 2) 0 || Nat.ble m 2 ||
          (tkK l e m f g T Bv && tkK l e m g f T Bu)) 4096 (Nat.succ (Nat.div HS (Nat.sub TP HS)))))) T)))

/-! ### The chase -/

/-- By the number of objects. -/
def chaseX (l e f g T Bu Bv sf : ℕ) (SP : ℕ → ℕ × ℕ × ℕ) (FA : ℕ → ℕ) (PR : List (ℕ × ℕ × List ℕ))
    (Xs : List ℕ) : Bool :=
  List.casesOn (motive := fun _ => Bool) Xs (Nat.beq sf 1 && windowK l e f g T Bu Bv)
    (fun X1 r1 => List.casesOn (motive := fun _ => Bool) r1 (oneK l e f g T Bu Bv SP FA PR X1)
      (fun X2 r2 => List.casesOn (motive := fun _ => Bool) r2 (twoK l e f g T Bu Bv X1 X2)
        (fun _ _ => true)))

/-- The chase for the prime `ℓ` at a position with exponent `e`; the other two exponents `f, g`, their bounds
`Bu, Bv`, and the `s` flag. -/
def chaseK (e f g T Bu Bv sf : ℕ) (SP : ℕ → ℕ × ℕ × ℕ) (FA : ℕ → ℕ) (PR : List (ℕ × ℕ × List ℕ))
    (l : ℕ) : Bool :=
  wl l (fun l => wl (sgK l e) (fun S => (fun Gs => allL (fun G => Nat.beq (Nat.mod S G) 0) Gs &&
    (fun Xs => pwC Xs && chaseX l e f g T Bu Bv sf SP FA PR Xs) (objXs T Gs)) (objGs l e T S)))

/-! ### Pratt certificates -/

/-- The product of a list. -/
def prodL (qs : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 1 (fun q _ ih => Nat.mul q ih) qs

/-- `q` is prime: small, or below `2^32` with no prime factor below `2^16`, or certified earlier. -/
def qOK (done : List ℕ) (q : ℕ) : Bool :=
  primeS q || (Nat.ble 2 q && Nat.ble q 4294967295 && Nat.beq (Nat.gcd q P16) 1) || memL q done

/-- Lucas: `a^(p−1) ≡ 1`, and `a^((p−1)/q) ≢ 1 (mod p)` for the primes `q` of `p − 1`, which are `qs`. -/
def lucasOK (p a : ℕ) (qs : List ℕ) : Bool :=
  Nat.ble 3 p && Nat.beq (tfK (prodL qs) 64 (Nat.sub p 1)) 1 && Nat.beq (pm p 32 a (Nat.sub p 1)) 1 &&
    allL (fun q => !Nat.beq (pm p 32 a (Nat.div (Nat.sub p 1) q)) 1) qs

/-- A list of certificates `(p, a, qs)`, each using only the primes certified before it. -/
def prattOK (cs : List (ℕ × ℕ × List ℕ)) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun _ => true)
    (fun c _ ih done => allL (qOK done) c.2.2 && lucasOK c.1 c.2.1 c.2.2 && ih (c.1 :: done)) cs

end

end OreH3

/-!
# Part G4: the tables of the chase

* `spT g`: two or three distinct primes dividing `g` (a product of primes below `2^16`), checked by
  `splitOK` where used;
* `faT X`: a factor of `X` with two coprime parts, checked by `factorTwo` where used;
* `prC`: Pratt certificates `(p, a, qs)`, checked once by `prC_ok`.
The trees are binary searches on the key; a key that is not in the table gets some entry, which fails
the check.
-/

namespace OreH3

noncomputable section

/-- The SPLIT table, as a binary search tree. -/
def spT (g : ℕ) : ℕ × ℕ × ℕ :=
  cond (Nat.ble 111169 g)
    (cond (Nat.ble 1120571 g)
      (cond (Nat.ble 710269241 g)
        (cond (Nat.ble 29892684391 g)
          (cond (Nat.ble 246203961361 g)
            (cond (Nat.ble 825710020021 g)
              (cond (Nat.ble 380304238786291 g)
                (cond (Nat.ble 2146733400397321 g)
                  ((211, 449, 1303))
                  ((43, 211, 631)))
                ((41, 1601, 2161)))
              (cond (Nat.ble 328819528301 g)
                (cond (Nat.ble 619704111121 g)
                  ((2851, 6011, 36161))
                  ((11, 191, 2521)))
                ((281, 337, 1289))))
            (cond (Nat.ble 105005729461 g)
              (cond (Nat.ble 141433064141 g)
                (cond (Nat.ble 149346699503 g)
                  ((23, 419, 859))
                  ((131, 20161, 53551)))
                ((61, 241, 751)))
              (cond (Nat.ble 31756764061 g)
                (cond (Nat.ble 42907784221 g)
                  ((43, 281, 757))
                  ((11, 41, 1511)))
                ((191, 2521, 62081)))))
          (cond (Nat.ble 2886978551 g)
            (cond (Nat.ble 8911903001 g)
              (cond (Nat.ble 9052672121 g)
                (cond (Nat.ble 28051518581 g)
                  ((71, 8971, 44041))
                  ((41, 61, 151)))
                ((1051, 1621, 5231)))
              (cond (Nat.ble 6297833641 g)
                (cond (Nat.ble 6493334761 g)
                  ((419, 859, 18041))
                  ((11, 181, 191)))
                ((41, 1511, 46601))))
            (cond (Nat.ble 1513822861 g)
              (cond (Nat.ble 2407997461 g)
                (cond (Nat.ble 2484112961 g)
                  ((11, 41, 181))
                  ((37861, 63601, 0)))
                ((661, 991, 2311)))
              (cond (Nat.ble 782481841 g)
                ((71, 571, 19301))
                ((11, 31, 1301))))))
        (cond (Nat.ble 21020201 g)
          (cond (Nat.ble 142465181 g)
            (cond (Nat.ble 267573581 g)
              (cond (Nat.ble 496214701 g)
                (cond (Nat.ble 572530331 g)
                  ((181, 191, 16561))
                  ((251, 691, 2861)))
                ((11, 1871, 13001)))
              (cond (Nat.ble 164503141 g)
                (cond (Nat.ble 225828451 g)
                  ((41, 181, 30431))
                  ((11, 251, 59581)))
                ((31, 191, 24061))))
            (cond (Nat.ble 63455221 g)
              (cond (Nat.ble 64569931 g)
                (cond (Nat.ble 64570081 g)
                  ((1871, 34511, 0))
                  ((31, 1301, 1601)))
                ((131, 691, 701)))
              (cond (Nat.ble 22911911 g)
                (cond (Nat.ble 24324871 g)
                  ((1871, 13001, 0))
                  ((11, 1301, 1601)))
                ((31, 491, 1381)))))
          (cond (Nat.ble 4985761 g)
            (cond (Nat.ble 12326281 g)
              (cond (Nat.ble 14954831 g)
                (cond (Nat.ble 20456441 g)
                  ((761, 26881, 0))
                  ((251, 59581, 0)))
                ((11, 41, 151)))
              (cond (Nat.ble 5154941 g)
                (cond (Nat.ble 8042221 g)
                  ((11, 131, 5581))
                  ((11, 211, 2221)))
                ((11, 31, 14621))))
            (cond (Nat.ble 1948717 g)
              (cond (Nat.ble 2815321 g)
                (cond (Nat.ble 4595651 g)
                  ((191, 24061, 0))
                  ((131, 21491, 0)))
                ((43, 45319, 0)))
              (cond (Nat.ble 1926221 g)
                ((11, 41, 4271))
                ((41, 151, 181)))))))
      (cond (Nat.ble 190861 g)
        (cond (Nat.ble 345157 g)
          (cond (Nat.ble 434941 g)
            (cond (Nat.ble 517681 g)
              (cond (Nat.ble 678071 g)
                (cond (Nat.ble 731111 g)
                  ((131, 5581, 0))
                  ((491, 1381, 0)))
                ((487, 1063, 0)))
              (cond (Nat.ble 453251 g)
                (cond (Nat.ble 468631 g)
                  ((211, 2221, 0))
                  ((31, 14621, 0)))
                ((13, 33457, 0))))
            (cond (Nat.ble 381307 g)
              (cond (Nat.ble 411523 g)
                (cond (Nat.ble 419257 g)
                  ((211, 1987, 0))
                  ((7, 58789, 0)))
                ((97, 3931, 0)))
              (cond (Nat.ble 352243 g)
                (cond (Nat.ble 359401 g)
                  ((7, 51343, 0))
                  ((163, 2161, 0)))
                ((547, 631, 0)))))
          (cond (Nat.ble 218557 g)
            (cond (Nat.ble 253513 g)
              (cond (Nat.ble 259591 g)
                (cond (Nat.ble 317533 g)
                  ((31, 10243, 0))
                  ((43, 6037, 0)))
                ((13, 19501, 0)))
              (cond (Nat.ble 229921 g)
                (cond (Nat.ble 241573 g)
                  ((37, 6529, 0))
                  ((43, 5347, 0)))
                ((19, 11503, 0))))
            (cond (Nat.ble 196693 g)
              (cond (Nat.ble 202051 g)
                (cond (Nat.ble 212983 g)
                  ((373, 571, 0))
                  ((97, 2083, 0)))
                ((7, 28099, 0)))
              (cond (Nat.ble 191269 g)
                ((13, 14713, 0))
                ((11, 17351, 0))))))
        (cond (Nat.ble 138031 g)
          (cond (Nat.ble 175111 g)
            (cond (Nat.ble 182287 g)
              (cond (Nat.ble 186193 g)
                (cond (Nat.ble 188251 g)
                  ((7, 26893, 0))
                  ((7, 67, 397)))
                ((7, 26041, 0)))
              (cond (Nat.ble 175981 g)
                (cond (Nat.ble 179341 g)
                  ((19, 9439, 0))
                  ((13, 13537, 0)))
                ((41, 4271, 0))))
            (cond (Nat.ble 160831 g)
              (cond (Nat.ble 161203 g)
                (cond (Nat.ble 167797 g)
                  ((7, 23971, 0))
                  ((7, 23029, 0)))
                ((11, 14621, 0)))
              (cond (Nat.ble 151711 g)
                (cond (Nat.ble 159391 g)
                  ((19, 8389, 0))
                  ((7, 21673, 0)))
                ((97, 1423, 0)))))
          (cond (Nat.ble 125461 g)
            (cond (Nat.ble 132931 g)
              (cond (Nat.ble 137257 g)
                (cond (Nat.ble 137561 g)
                  ((151, 911, 0))
                  ((29, 4733, 0)))
                ((307, 433, 0)))
              (cond (Nat.ble 127927 g)
                (cond (Nat.ble 129241 g)
                  ((7, 37, 499))
                  ((19, 6733, 0)))
                ((7, 17923, 0))))
            (cond (Nat.ble 120757 g)
              (cond (Nat.ble 123019 g)
                (cond (Nat.ble 124963 g)
                  ((19, 6577, 0))
                  ((13, 9463, 0)))
                ((7, 13, 1327)))
              (cond (Nat.ble 120601 g)
                ((13, 9277, 0))
                ((19, 5851, 0))))))))
    (cond (Nat.ble 10981 g)
      (cond (Nat.ble 44401 g)
        (cond (Nat.ble 69769 g)
          (cond (Nat.ble 91351 g)
            (cond (Nat.ble 99919 g)
              (cond (Nat.ble 100807 g)
                (cond (Nat.ble 108871 g)
                  ((7, 103, 151))
                  ((7, 14401, 0)))
                ((163, 613, 0)))
              (cond (Nat.ble 97033 g)
                (cond (Nat.ble 97741 g)
                  ((7, 13963, 0))
                  ((19, 5107, 0)))
                ((13, 7027, 0))))
            (cond (Nat.ble 79219 g)
              (cond (Nat.ble 79243 g)
                (cond (Nat.ble 88573 g)
                  ((23, 3851, 0))
                  ((109, 727, 0)))
                ((7, 11317, 0)))
              (cond (Nat.ble 71611 g)
                (cond (Nat.ble 72631 g)
                  ((13, 37, 151))
                  ((19, 3769, 0)))
                ((7, 9967, 0)))))
          (cond (Nat.ble 52669 g)
            (cond (Nat.ble 62641 g)
              (cond (Nat.ble 63253 g)
                (cond (Nat.ble 66307 g)
                  ((61, 1087, 0))
                  ((43, 1471, 0)))
                ((37, 1693, 0)))
              (cond (Nat.ble 54523 g)
                (cond (Nat.ble 57361 g)
                  ((19, 3019, 0))
                  ((7, 7789, 0)))
                ((31, 1699, 0))))
            (cond (Nat.ble 46333 g)
              (cond (Nat.ble 48007 g)
                (cond (Nat.ble 51757 g)
                  ((73, 709, 0))
                  ((61, 787, 0)))
                ((7, 6619, 0)))
              (cond (Nat.ble 45019 g)
                ((13, 3463, 0))
                ((7, 6343, 0))))))
        (cond (Nat.ble 18907 g)
          (cond (Nat.ble 32221 g)
            (cond (Nat.ble 39007 g)
              (cond (Nat.ble 39331 g)
                (cond (Nat.ble 40717 g)
                  ((19, 2143, 0))
                  ((37, 1063, 0)))
                ((19, 2053, 0)))
              (cond (Nat.ble 36631 g)
                (cond (Nat.ble 37969 g)
                  ((43, 883, 0))
                  ((7, 5233, 0)))
                ((7, 4603, 0))))
            (cond (Nat.ble 26599 g)
              (cond (Nat.ble 26791 g)
                (cond (Nat.ble 31519 g)
                  ((43, 733, 0))
                  ((73, 367, 0)))
                ((67, 397, 0)))
              (cond (Nat.ble 22351 g)
                (cond (Nat.ble 25669 g)
                  ((7, 19, 193))
                  ((7, 31, 103)))
                ((7, 37, 73)))))
          (cond (Nat.ble 14911 g)
            (cond (Nat.ble 17251 g)
              (cond (Nat.ble 17557 g)
                (cond (Nat.ble 18463 g)
                  ((37, 499, 0))
                  ((97, 181, 0)))
                ((13, 1327, 0)))
              (cond (Nat.ble 15553 g)
                (cond (Nat.ble 15751 g)
                  ((19, 829, 0))
                  ((103, 151, 0)))
                ((13, 31, 37))))
            (cond (Nat.ble 11557 g)
              (cond (Nat.ble 12481 g)
                (cond (Nat.ble 12883 g)
                  ((13, 991, 0))
                  ((7, 1783, 0)))
                ((7, 13, 127)))
              (cond (Nat.ble 11101 g)
                ((17, 653, 0))
                ((79, 139, 0)))))))
      (cond (Nat.ble 1729 g)
        (cond (Nat.ble 5587 g)
          (cond (Nat.ble 7651 g)
            (cond (Nat.ble 9289 g)
              (cond (Nat.ble 9385 g)
                (cond (Nat.ble 9919 g)
                  ((7, 13, 109))
                  ((5, 1877, 0)))
                ((7, 1327, 0)))
              (cond (Nat.ble 8773 g)
                (cond (Nat.ble 8911 g)
                  ((7, 19, 67))
                  ((31, 283, 0)))
                ((7, 1093, 0))))
            (cond (Nat.ble 6487 g)
              (cond (Nat.ble 6643 g)
                (cond (Nat.ble 6973 g)
                  ((19, 367, 0))
                  ((7, 13, 73)))
                ((13, 499, 0)))
              (cond (Nat.ble 5941 g)
                (cond (Nat.ble 6385 g)
                  ((5, 1277, 0))
                  ((13, 457, 0)))
                ((37, 151, 0)))))
          (cond (Nat.ble 2863 g)
            (cond (Nat.ble 3961 g)
              (cond (Nat.ble 3997 g)
                (cond (Nat.ble 4705 g)
                  ((5, 941, 0))
                  ((7, 571, 0)))
                ((17, 233, 0)))
              (cond (Nat.ble 3193 g)
                (cond (Nat.ble 3667 g)
                  ((19, 193, 0))
                  ((31, 103, 0)))
                ((7, 409, 0))))
            (cond (Nat.ble 2257 g)
              (cond (Nat.ble 2701 g)
                (cond (Nat.ble 2821 g)
                  ((7, 13, 31))
                  ((37, 73, 0)))
                ((37, 61, 0)))
              (cond (Nat.ble 2077 g)
                ((31, 67, 0))
                ((7, 13, 19))))))
        (cond (Nat.ble 763 g)
          (cond (Nat.ble 1261 g)
            (cond (Nat.ble 1405 g)
              (cond (Nat.ble 1417 g)
                (cond (Nat.ble 1651 g)
                  ((13, 127, 0))
                  ((13, 109, 0)))
                ((5, 281, 0)))
              (cond (Nat.ble 1273 g)
                (cond (Nat.ble 1351 g)
                  ((7, 193, 0))
                  ((19, 67, 0)))
                ((13, 97, 0))))
            (cond (Nat.ble 889 g)
              (cond (Nat.ble 949 g)
                (cond (Nat.ble 1147 g)
                  ((31, 37, 0))
                  ((13, 73, 0)))
                ((7, 127, 0)))
              (cond (Nat.ble 781 g)
                (cond (Nat.ble 871 g)
                  ((13, 67, 0))
                  ((11, 71, 0)))
                ((7, 109, 0)))))
          (cond (Nat.ble 301 g)
            (cond (Nat.ble 511 g)
              (cond (Nat.ble 553 g)
                (cond (Nat.ble 685 g)
                  ((5, 137, 0))
                  ((7, 79, 0)))
                ((7, 73, 0)))
              (cond (Nat.ble 403 g)
                (cond (Nat.ble 469 g)
                  ((7, 67, 0))
                  ((13, 31, 0)))
                ((7, 43, 0))))
            (cond (Nat.ble 145 g)
              (cond (Nat.ble 217 g)
                (cond (Nat.ble 247 g)
                  ((13, 19, 0))
                  ((7, 31, 0)))
                ((5, 29, 0)))
              (cond (Nat.ble 133 g)
                ((7, 19, 0))
                ((5, 17, 0))))))))

/-- The FACTOR table, as a binary search tree. -/
def faT (X : ℕ) : ℕ :=
  cond (Nat.ble 983120539989861547 X)
    (cond (Nat.ble 17363110560953191417787977 X)
      (cond (Nat.ble 221708077559240312415062161 X)
        (cond (Nat.ble 11368683772161602973937988281 X)
          (cond (Nat.ble 63586737412824305271441649801 X)
            (cond (Nat.ble 284217094304040074348449707031 X)
              (cond (Nat.ble 46354731573948918542880962705293 X)
                (221101)
                (1644512641))
              (603901))
            (cond (Nat.ble 17359221971967836881896586927 X)
              (4413131)
              (2238236249)))
          (cond (Nat.ble 3876366244480481751001438801 X)
            (cond (Nat.ble 7065193045869367252382405533 X)
              (14425532687)
              (3581839))
            (cond (Nat.ble 1243222805588133145313080453 X)
              (301159)
              (87653303))))
        (cond (Nat.ble 61311156725554872362568101 X)
          (cond (Nat.ble 175329003232435390152089111 X)
            (cond (Nat.ble 217973615949642553199244631 X)
              (1386659)
              (2068639))
            (cond (Nat.ble 65353006687519380705093457 X)
              (201815909)
              (1129019)))
          (cond (Nat.ble 44038088983707871820318461 X)
            (cond (Nat.ble 52270205799255071688506183 X)
              (7734564311)
              (864319))
            (cond (Nat.ble 17745074512381246528093441 X)
              (12346432697)
              (245753)))))
      (cond (Nat.ble 4603776500495323586917 X)
        (cond (Nat.ble 23220132047135956749181 X)
          (cond (Nat.ble 996485371546731729076261 X)
            (cond (Nat.ble 2838707974206810175409941 X)
              (cond (Nat.ble 3080431016586387089431411 X)
                (201637702531)
                (292631))
              (309277))
            (cond (Nat.ble 64955127378814706256961 X)
              (34179328063)
              (147083)))
          (cond (Nat.ble 16644106779792822721873 X)
            (cond (Nat.ble 20592037022359530080981 X)
              (4494621011)
              (3202878953))
            (cond (Nat.ble 8898687692644312818091 X)
              (117942356533)
              (8346157))))
        (cond (Nat.ble 121826690864620509223 X)
          (cond (Nat.ble 304465936543600121441 X)
            (cond (Nat.ble 2698588123869212594293 X)
              (187123)
              (3044803))
            (cond (Nat.ble 269728803043723042207 X)
              (14864609)
              (12865927)))
          (cond (Nat.ble 4850731942023115457 X)
            (cond (Nat.ble 38515860836695985497 X)
              (3297113)
              (1876403))
            (cond (Nat.ble 1427913245040268267 X)
              (5529091)
              (176281309))))))
    (cond (Nat.ble 1750774549374397 X)
      (cond (Nat.ble 22910743724384881 X)
        (cond (Nat.ble 53742591632261137 X)
          (cond (Nat.ble 179646307754078257 X)
            (cond (Nat.ble 225141952945498681 X)
              (cond (Nat.ble 948157286261299297 X)
                (85581973)
                (13097927))
              (1930783))
            (cond (Nat.ble 96421522527672427 X)
              (33851273)
              (134707)))
          (cond (Nat.ble 26918528839051501 X)
            (cond (Nat.ble 45757309418894011 X)
              (112771)
              (878837))
            (cond (Nat.ble 25118117976017347 X)
              (46574123)
              (47691619))))
        (cond (Nat.ble 13293463164615649 X)
          (cond (Nat.ble 20038292856514927 X)
            (cond (Nat.ble 22126041415981493 X)
              (6038099)
              (70981))
            (cond (Nat.ble 16228268263253593 X)
              (127037)
              (88709167)))
          (cond (Nat.ble 7894368521026681 X)
            (cond (Nat.ble 9031646382351391 X)
              (6032531)
              (29387639))
            (cond (Nat.ble 7575369380641693 X)
              (34770289)
              (39577763)))))
      (cond (Nat.ble 12666594056131 X)
        (cond (Nat.ble 460965540969053 X)
          (cond (Nat.ble 619036127056621 X)
            (cond (Nat.ble 1319113049123437 X)
              (2180921)
              (212057))
            (cond (Nat.ble 598183730126357 X)
              (132947)
              (156941)))
          (cond (Nat.ble 26964618177043 X)
            (cond (Nat.ble 397577017972177 X)
              (9170197)
              (3144079))
            (cond (Nat.ble 15633323091863 X)
              (119981)
              (307189))))
        (cond (Nat.ble 289408627649 X)
          (cond (Nat.ble 921960493427 X)
            (cond (Nat.ble 6471681049901 X)
              (104281)
              (245561))
            (cond (Nat.ble 384106021721 X)
              (672901)
              (97847)))
          (cond (Nat.ble 91828963717 X)
            (cond (Nat.ble 120622094561 X)
              (146521)
              (175897))
            (cond (Nat.ble 38237840521 X)
              (230611)
              (103231))))))

/-- The Pratt certificates, each using only the primes before it. -/
def prC : List (ℕ × ℕ × List ℕ) :=
  [(4802611441, 29, [2, 3, 5, 11, 263, 6917]),
    (5908670381, 2, [2, 5, 139, 277, 7673]),
    (6114099671, 7, [2, 5, 7, 73, 157, 7621]),
    (11411291417, 3, [2, 7, 203773061]),
    (12936304421, 2, [2, 5, 13, 41, 277, 337]),
    (15954977651, 6, [2, 5, 59, 5408467]),
    (16148168401, 22, [2, 3, 5, 7, 13, 19, 43, 181]),
    (16656709681, 14, [2, 3, 5, 13, 359, 4957]),
    (19408913261, 2, [2, 5, 11, 17, 373, 13913]),
    (24903325661, 2, [2, 5, 199, 397, 15761]),
    (26136721201, 13, [2, 3, 5, 1193, 18257]),
    (37226181521, 15, [2, 5, 11, 173, 439, 557]),
    (43713558101, 2, [2, 5, 229, 457, 4177]),
    (52379047267, 2, [2, 3, 7, 13, 31, 61, 97, 523]),
    (52753304641, 19, [2, 3, 5, 89, 479, 1289]),
    (64141071121, 17, [2, 3, 5, 7, 503, 25301]),
    (67164484721, 7, [2, 5, 19, 673, 65657]),
    (96427561501, 2, [2, 3, 5, 17, 31, 73, 557]),
    (100648118041, 17, [2, 3, 5, 29, 47, 563, 1093]),
    (145159381141, 2, [2, 3, 5, 103, 617, 38069]),
    (153436090543, 3, [2, 3, 7, 37, 73, 751, 1801]),
    (156982145081, 7, [2, 5, 43, 47, 907, 2141]),
    (193091463181, 10, [2, 3, 5, 7, 11, 13931563]),
    (502628805631, 3, [2, 3, 5, 7, 89, 373, 8011]),
    (714060279761, 7, [2, 5, 23, 37, 101, 113, 919]),
    (875296605041, 3, [2, 5, 11, 13, 967, 7193]),
    (1037517185381, 11, [2, 5, 13, 101, 1009, 39157]),
    (2141993519227, 2, [2, 3, 11, 17, 71, 101, 88741]),
    (3937230404603, 5, [2, 11, 17, 619256119]),
    (11016462577051, 2, [2, 3, 5, 7, 31, 103, 149, 7351]),
    (18871143464293, 2, [2, 3, 7, 19, 41, 67, 163, 26407]),
    (18944890940537, 3, [2, 11, 109, 149, 1205047]),
    (32528030679467, 2, [2, 7, 853, 2723834423]),
    (93115265278967, 5, [2, 7, 499, 1187, 11229013]),
    (10077550361, 3, [2, 5, 17, 14819927]),
    (132197305635599, 7, [2, 7, 937, 10077550361]),
    (251059142817757, 14, [2, 3, 7, 13, 43, 251, 1471, 1609]),
    (797310237403261, 11, [2, 3, 5, 7, 73, 127, 271, 251861]),
    (1413094138071953, 3, [2, 7, 67, 479, 7669, 51263]),
    (1812169199976451, 19, [2, 3, 5, 7, 19, 349, 2143, 121453]),
    (1940350890330343, 3, [2, 3, 7, 19, 59, 61, 97, 353, 6577]),
    (9619414659135667, 7, [2, 3, 7, 11, 373, 461, 571, 70687]),
    (16975792017452101, 14, [2, 3, 5, 7, 167, 6359, 7612117]),
    (20504128695797293, 6, [2, 3, 7, 13, 43, 131, 523, 907, 7027]),
    (46268622795238201, 13, [2, 3, 5, 7, 139, 599, 859, 51343]),
    (50544702849929377, 5, [2, 3, 11, 17, 61, 7321, 6304673]),
    (73467869634582697, 10, [2, 3, 7, 13, 211, 647, 1531, 1987]),
    (7462037027, 2, [2, 173, 283, 76207]),
    (81750272028928231, 7, [2, 3, 5, 7, 13, 4013, 7462037027]),
    (143554218709131407, 5, [2, 11, 2557, 23549, 108365261]),
    (178250690949465223, 5, [2, 3, 11, 53, 131, 2011, 3851, 5581]),
    (413588356833933793, 10, [2, 3, 7, 19, 31, 421, 863, 15217]),
    (695023534042345747, 2, [2, 3, 7, 73, 157, 577, 811, 941, 1093]),
    (722035775587170997, 5, [2, 3, 7, 79, 277, 463, 947, 298621]),
    (1651113709150307137, 5, [2, 3, 7, 17, 73, 103, 157, 199, 283, 1087]),
    (6115909044841454629, 14, [2, 3, 7, 11, 19, 37, 590077, 1772893]),
    (6765811783780036261, 10, [2, 3, 5, 7, 13, 19, 31, 37, 43, 67, 137, 144061]),
    (40911050578149780601, 7, [2, 3, 5, 11, 13, 37, 43, 139, 631, 3416953]),
    (47834644354838156839, 3, [2, 3, 11, 739, 8527, 98519, 1167449]),
    (1809873235795386729241, 23, [2, 3, 5, 7, 13, 59, 163, 1741, 3541, 931837]),
    (2346320474383711003267, 2, [2, 3, 11, 23, 71, 101, 137, 881, 5591, 319411]),
    (109912203092239643840221, 10, [2, 3, 5, 7, 19, 127, 199, 523, 29989, 236377]),
    (398341412240537151131351, 11, [2, 5, 11, 23, 229, 251101831, 547620341]),
    (25085030513, 3, [2, 1229, 1275683]),
    (751670559138758105956097, 3, [2, 13, 17, 31, 37, 409, 1129, 25085030513]),
    (79545183674814239059370551, 6, [2, 3, 5, 11, 13, 151, 191, 251, 389, 631, 16481, 126631]),
    (141451988078598368963321713, 10, [2, 3, 7, 13, 19, 61, 151, 877, 1093, 22651, 8522341])]

theorem prC_ok : prattOK prC [] = true := by decide +kernel

end

end OreH3

/-!
# Part G4: soundness of the chase

`chaseK_sound`: if every certificate of `PR` is for a prime, `chaseK e f g T Bu Bv sf SP FA PR ℓ` fails on
every context `Ctx ℓ u v e f g T H` with `u < Bu`, `v < Bv` (and `ℓ ∣ H / gcd(H, T)` when `sf = 1`). The tables
`SP` (small primes of a product) and `FA` (a factor) are only guesses, whose results the checker verifies.
`prattOK_sound` gives the primes of `PR`.

With the tables of G4_tables.lean the chase is `chaseT`, the `K` of G2 and G3. `jobCase_dead` closes every
case a job leaves; `triple_dead` gives `DeadT t` (no context has its exponents in an order of `t`) from
`tripleOK chaseT t js`; `deadH_map`, `deadP_map` and `dead_app` collect the triples of a data file.

The steps:
* `P16`: `p16_dvd` (each prime below `2^16` divides it), `p16_sq` (no square of a prime divides it) and
  `p16_lt` (its primes are below `2^16`), from the kernel's scan `p16_ok`. So a prime power `q^a` meets `P16`
  in `q` or in `1` (`gcd_p16_pow`).
* `identAll_sound`: a prime power `X = q^a` (`q < B`, `a ≤ K`) is identified: `p q` holds.
* `fullK_sound`: with all three primes known, `fullK` fails. `tkK_sound`: with two known, the third is found.
* `twoK_sound`, `oneK_sound`: two coprime objects, or one object, dividing `u^f v^g`.
* `windowK_sound`: the window of Lemma 3, when `ℓ` is `s`.
* `chaseK_sound` puts these together by the number of objects.
-/

namespace OreH3

noncomputable section

/-! ### Helpers -/

theorem ble_true {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h

theorem lt_of_ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  have := Nat.not_le_of_not_ble_eq_true (by rw [h]; exact Bool.false_ne_true)
  omega

theorem ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  cases hc : Nat.ble a b
  · rfl
  · have := Nat.le_of_ble_eq_true hc
    omega

theorem beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  subst h
  exact Nat.beq_refl a

theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hc) h

theorem le_mul_pos {a b : ℕ} (hb : 0 < b) : a ≤ a * b :=
  calc a = a * 1 := (Nat.mul_one a).symm
    _ ≤ a * b := Nat.mul_le_mul_left a hb

theorem sq_le {m n K : ℕ} (h : m ^ 2 ≤ n) (hn : n < (K + 1) * (K + 1)) : m ≤ K := by
  by_contra hc
  have h1 := Nat.mul_le_mul (show K + 1 ≤ m by omega) (show K + 1 ≤ m by omega)
  rw [pow_two] at h
  omega

theorem allL_sound {α : Type} {p : α → Bool} (xs : List α) (h : allL p xs = true) :
    ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    have h' : (p y && allL p ys) = true := h
    rw [Bool.and_eq_true] at h'
    intro x hx
    rcases List.mem_cons.1 hx with hx | hx
    · rw [hx]; exact h'.1
    · exact ih h'.2 x hx

theorem memC_sound {X : ℕ} (cs : List (ℕ × ℕ × List ℕ)) (h : memC X cs = true) : ∃ c ∈ cs, c.1 = X := by
  induction cs with
  | nil => exact absurd h Bool.false_ne_true
  | cons c cs ih =>
    have h' : (Nat.beq c.1 X || memC X cs) = true := h
    rw [Bool.or_eq_true] at h'
    rcases h' with h1 | h1
    · exact ⟨c, List.mem_cons.2 (Or.inl rfl), Nat.eq_of_beq_eq_true h1⟩
    · obtain ⟨c', hc', he⟩ := ih h1
      exact ⟨c', List.mem_cons.2 (Or.inr hc'), he⟩

theorem pwC_sound (xs : List ℕ) (h : pwC xs = true) : xs.Pairwise (fun x y => Nat.gcd x y = 1) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x r ih =>
    have h' : (allL (fun y => Nat.beq (Nat.gcd x y) 1) r && pwC r) = true := h
    rw [Bool.and_eq_true] at h'
    refine List.Pairwise.cons ?_ (ih h'.2)
    intro y hy
    exact Nat.eq_of_beq_eq_true (allL_sound r h'.1 y hy)

theorem objXs_cons (T G : ℕ) (Gs : List ℕ) : objXs T (G :: Gs) =
    wl (G / Nat.gcd G T) (fun X => cond (Nat.ble 2 X) (X :: objXs T Gs) (objXs T Gs)) := rfl

theorem objXs_sound (T : ℕ) (Gs : List ℕ) : ∀ X ∈ objXs T Gs, 2 ≤ X ∧ ∃ G ∈ Gs, X = G / Nat.gcd G T := by
  induction Gs with
  | nil => intro X hX; exact absurd (show X ∈ ([] : List ℕ) from hX) (by simp)
  | cons G Gs ih =>
    intro X hX
    simp only [objXs_cons, wl_eq] at hX
    cases hc : Nat.ble 2 (G / Nat.gcd G T)
    · rw [hc, cond_false] at hX
      obtain ⟨h1, G', hG', he⟩ := ih X hX
      exact ⟨h1, G', List.mem_cons.2 (Or.inr hG'), he⟩
    · rw [hc, cond_true] at hX
      rcases List.mem_cons.1 hX with hX | hX
      · exact ⟨by rw [hX]; exact Nat.le_of_ble_eq_true hc, G, List.mem_cons.2 (Or.inl rfl), hX⟩
      · obtain ⟨h1, G', hG', he⟩ := ih X hX
        exact ⟨h1, G', List.mem_cons.2 (Or.inr hG'), he⟩

/-! ### `P16` -/

theorem p16scan_succ (k q acc : ℕ) : p16scan (k + 1) q acc =
    wl q (fun q => cond (compW q) (p16scan k (q + 1) acc)
      (cond (Nat.beq (P16 % (q * q)) 0) false (wl (acc * q) (fun a => p16scan k (q + 1) a)))) := rfl

theorem p16scan_sound : ∀ k q acc, p16scan k q acc = true →
    (∀ r, q ≤ r → r < q + k → compW r = false → ¬r * r ∣ P16) ∧
    ∃ c, P16 = acc * c ∧ (∀ r, q ≤ r → r < q + k → compW r = false → r ∣ c) ∧
      ∀ p, p.Prime → p ∣ c → ∃ r, q ≤ r ∧ r < q + k ∧ p ∣ r := by
  intro k
  induction k with
  | zero =>
    intro q acc h
    have h' : Nat.beq acc P16 = true := h
    refine ⟨fun r h1 h2 => absurd h2 (by omega), 1, ?_, fun r h1 h2 => absurd h2 (by omega),
      fun p hp hd => absurd (Nat.dvd_one.1 hd) hp.ne_one⟩
    rw [Nat.eq_of_beq_eq_true h', Nat.mul_one]
  | succ k ih =>
    intro q acc h
    simp only [p16scan_succ, wl_eq] at h
    cases hc : compW q
    · rw [hc, cond_false] at h
      cases hm : Nat.beq (P16 % (q * q)) 0
      · rw [hm, cond_false] at h
        obtain ⟨h1, c, hc1, hc2, hc3⟩ := ih (q + 1) (acc * q) h
        have hq2 : ¬q * q ∣ P16 := fun hd => by
          rw [Nat.mod_eq_zero_of_dvd hd] at hm
          exact absurd hm (by decide)
        refine ⟨fun r hr1 hr2 hr3 => ?_, q * c, ?_, fun r hr1 hr2 hr3 => ?_, fun p hp hd => ?_⟩
        · rcases Nat.eq_or_lt_of_le hr1 with he | hlt
          · rw [← he]; exact hq2
          · exact h1 r (by omega) (by omega) hr3
        · rw [hc1]; ring
        · rcases Nat.eq_or_lt_of_le hr1 with he | hlt
          · rw [← he]; exact Nat.dvd_mul_right q c
          · exact (hc2 r (by omega) (by omega) hr3).mul_left q
        · rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
          · exact ⟨q, le_refl q, by omega, hd⟩
          · obtain ⟨r, hr1, hr2, hr3⟩ := hc3 p hp hd
            exact ⟨r, by omega, by omega, hr3⟩
      · rw [hm, cond_true] at h
        exact absurd h Bool.false_ne_true
    · rw [hc, cond_true] at h
      obtain ⟨h1, c, hc1, hc2, hc3⟩ := ih (q + 1) acc h
      refine ⟨fun r hr1 hr2 hr3 => ?_, c, hc1, fun r hr1 hr2 hr3 => ?_, fun p hp hd => ?_⟩
      · rcases Nat.eq_or_lt_of_le hr1 with he | hlt
        · rw [← he, hc] at hr3; exact absurd hr3 (by decide)
        · exact h1 r (by omega) (by omega) hr3
      · rcases Nat.eq_or_lt_of_le hr1 with he | hlt
        · rw [← he, hc] at hr3; exact absurd hr3 (by decide)
        · exact hc2 r (by omega) (by omega) hr3
      · obtain ⟨r, hr1, hr2, hr3⟩ := hc3 p hp hd
        exact ⟨r, by omega, by omega, hr3⟩

/-- The scan of `P16`, in the kernel. -/
theorem p16_ok : p16scan 65534 2 1 = true := by decide +kernel

theorem p16_all : (∀ r, 2 ≤ r → r < 2 + 65534 → compW r = false → ¬r * r ∣ P16) ∧
    ∃ c, P16 = 1 * c ∧ (∀ r, 2 ≤ r → r < 2 + 65534 → compW r = false → r ∣ c) ∧
      ∀ p, p.Prime → p ∣ c → ∃ r, 2 ≤ r ∧ r < 2 + 65534 ∧ p ∣ r :=
  p16scan_sound 65534 2 1 p16_ok

theorem compW_prime {r : ℕ} (hr : r.Prime) : compW r = false := by
  cases h : compW r
  · rfl
  · exact absurd hr (compW_sound h)

/-- Each prime below `2^16` divides `P16`. -/
theorem p16_dvd {r : ℕ} (hr : r.Prime) (h : r < 65536) : r ∣ P16 := by
  obtain ⟨_, c, hc, hd, _⟩ := p16_all
  rw [hc, Nat.one_mul]
  exact hd r hr.two_le (by omega) (compW_prime hr)

/-- The primes of `P16` are below `2^16`. -/
theorem p16_lt {r : ℕ} (hr : r.Prime) (h : r ∣ P16) : r < 65536 := by
  obtain ⟨_, c, hc, _, hp⟩ := p16_all
  rw [hc, Nat.one_mul] at h
  obtain ⟨s, hs1, hs2, hs3⟩ := hp r hr h
  have := Nat.le_of_dvd (by omega) hs3
  omega

/-- No square of a prime divides `P16`. -/
theorem p16_sq {r : ℕ} (hr : r.Prime) (h : r ∣ P16) : ¬r * r ∣ P16 :=
  p16_all.1 r hr.two_le (by have := p16_lt hr h; omega) (compW_prime hr)

/-- A prime power meets `P16` in its prime, or in `1`. -/
theorem gcd_p16_pow {q a : ℕ} (hq : q.Prime) (ha : 1 ≤ a) :
    (q ∣ P16 ∧ Nat.gcd (q ^ a) P16 = q) ∨ (¬q ∣ P16 ∧ Nat.gcd (q ^ a) P16 = 1) := by
  by_cases hd : q ∣ P16
  · left
    refine ⟨hd, ?_⟩
    obtain ⟨j, _, he⟩ := (Nat.dvd_prime_pow hq).1 (Nat.gcd_dvd_left (q ^ a) P16)
    have h1 : q ∣ Nat.gcd (q ^ a) P16 := Nat.dvd_gcd (dvd_pow_self q (by omega)) hd
    have h2 : q ^ j ∣ P16 := by rw [← he]; exact Nat.gcd_dvd_right _ _
    rw [he] at h1 ⊢
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · rcases Nat.lt_or_ge j 1 with hj1 | hj1
      · have hj0 : j = 0 := by omega
        rw [hj0, pow_zero] at h1
        exact absurd (Nat.dvd_one.1 h1) hq.ne_one
      · have hj : j = 1 := by omega
        rw [hj, pow_one]
    · exfalso
      have h3 : q * q ∣ q ^ j := by
        rw [← pow_two]
        exact pow_dvd_pow q hj2
      exact p16_sq hq hd (h3.trans h2)
  · right
    exact ⟨hd, Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hq).2 hd)⟩

/-! ### Small primes -/

theorem primeS_of_prime {n : ℕ} (hp : n.Prime) (hn : n ≤ 100488) : primeS n = true := by
  have e : primeS n = (Nat.ble 2 n && Nat.ble n 100488 && !compW n) := rfl
  rw [e, ble_true hp.two_le, ble_true hn, compW_prime hp]
  try rfl

/-- `primeS` is sound: `compW` catches every composite below `317²`. -/
theorem primeS_sound {n : ℕ} (h : primeS n = true) : n.Prime := by
  have e : primeS n = (Nat.ble 2 n && Nat.ble n 100488 && !compW n) := rfl
  rw [e, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1' := Nat.le_of_ble_eq_true h1
  have h2' := Nat.le_of_ble_eq_true h2
  by_contra hp
  have hm := Nat.minFac_prime (show n ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hp
  have key : ∀ Y, n.minFac ≤ Y → Y < n → Nat.ble 2 (Nat.gcd n (Nat.factorial Y)) = true := by
    intro Y hY hYn
    apply ble_true
    exact le_trans hm.two_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
      (Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hm.pos hY)))
  have hc : compW n = true := by
    have ec : compW n = cond (Nat.ble 17161 n) (Nat.ble 2 (Nat.gcd n (Nat.factorial 316)))
        (cond (Nat.ble 129 n) (Nat.ble 2 (Nat.gcd n (Nat.factorial 128)))
          (cond (Nat.ble 12 n) (Nat.ble 2 (Nat.gcd n (Nat.factorial 11)))
            (cond (Nat.ble 4 n) (Nat.ble 2 (Nat.gcd n (Nat.factorial 3))) false))) := rfl
    rw [ec]
    rcases Nat.lt_or_ge n 17161 with r1 | r1
    · rw [ble_false r1, cond_false]
      rcases Nat.lt_or_ge n 129 with r2 | r2
      · rw [ble_false r2, cond_false]
        rcases Nat.lt_or_ge n 12 with r3 | r3
        · rw [ble_false r3, cond_false]
          rcases Nat.lt_or_ge n 4 with r4 | r4
          · exfalso
            interval_cases n
            · exact hp Nat.prime_two
            · exact hp Nat.prime_three
          · rw [ble_true r4, cond_true]
            exact key 3 (sq_le hsq (by omega)) (by omega)
        · rw [ble_true r3, cond_true]
          exact key 11 (sq_le hsq (by omega)) (by omega)
      · rw [ble_true r2, cond_true]
        have h130 := sq_le hsq (show n < (130 + 1) * (130 + 1) by omega)
        have n129 : n.minFac ≠ 129 := fun he => by rw [he] at hm; norm_num at hm
        have n130 : n.minFac ≠ 130 := fun he => by rw [he] at hm; norm_num at hm
        exact key 128 (by omega) (by omega)
    · rw [ble_true r1, cond_true]
      exact key 316 (sq_le hsq (by omega)) (by omega)
  rw [hc] at h3
  exact absurd h3 (by decide)

/-- No prime factor below `2^16` and below `2^32`: prime. -/
theorem prime_of_cop {q : ℕ} (h2 : 2 ≤ q) (hq : q ≤ 4294967295) (hc : Nat.gcd q P16 = 1) : q.Prime := by
  by_contra hp
  have hm := Nat.minFac_prime (show q ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < q by omega) hp
  have hlt : q.minFac < 65536 := by
    have := sq_le hsq (show q < (65535 + 1) * (65535 + 1) by omega)
    omega
  have h3 := Nat.dvd_gcd (Nat.minFac_dvd q) (p16_dvd hm hlt)
  rw [hc] at h3
  exact hm.ne_one (Nat.dvd_one.1 h3)

/-! ### The `T`-free part -/

theorem tfK_succ (T k y : ℕ) : tfK T (k + 1) y =
    cond (Nat.beq (Nat.gcd y T) 1) y (tfK T k (y / Nat.gcd y T)) := rfl

/-- `y = tfK T k y * R` with every prime of `R` dividing `T`. -/
theorem tfK_split (T : ℕ) : ∀ k y, ∃ R, y = tfK T k y * R ∧ ∀ p, p.Prime → p ∣ R → p ∣ T := by
  intro k
  induction k with
  | zero =>
    intro y
    exact ⟨1, (Nat.mul_one y).symm, fun p hp hd => absurd (Nat.dvd_one.1 hd) hp.ne_one⟩
  | succ k ih =>
    intro y
    rw [tfK_succ]
    cases hc : Nat.beq (Nat.gcd y T) 1
    · rw [cond_false]
      obtain ⟨R, hR, hp⟩ := ih (y / Nat.gcd y T)
      refine ⟨Nat.gcd y T * R, ?_, fun p hpp hd => ?_⟩
      · calc y = Nat.gcd y T * (y / Nat.gcd y T) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left y T)).symm
          _ = Nat.gcd y T * (tfK T k (y / Nat.gcd y T) * R) := by rw [← hR]
          _ = tfK T k (y / Nat.gcd y T) * (Nat.gcd y T * R) := by ring
      · rcases (Nat.Prime.dvd_mul hpp).1 hd with h | h
        · exact h.trans (Nat.gcd_dvd_right y T)
        · exact hp p hpp h
    · rw [cond_true]
      exact ⟨1, (Nat.mul_one y).symm, fun p hp hd => absurd (Nat.dvd_one.1 hd) hp.ne_one⟩

theorem tfK_dvd (T k y : ℕ) : tfK T k y ∣ y := by
  obtain ⟨R, hR, _⟩ := tfK_split T k y
  exact ⟨R, hR⟩

/-! ### Identifying a prime power -/

theorem brk_root {X k r v : ℕ} (hk : k ≠ 0) (h : brk X k r = true) (hX : X = v ^ k) : r = v := by
  have e : brk X k r = (Nat.ble (r ^ k) X && Nat.ble (X + 1) ((r + 1) ^ k)) := rfl
  rw [e, Bool.and_eq_true] at h
  have h1 : r ^ k ≤ X := Nat.le_of_ble_eq_true h.1
  have h2 : X + 1 ≤ (r + 1) ^ k := Nat.le_of_ble_eq_true h.2
  subst hX
  rcases Nat.lt_trichotomy r v with hl | hl | hl
  · have := Nat.pow_le_pow_left (show r + 1 ≤ v by omega) k
    omega
  · exact hl
  · have := Nat.pow_lt_pow_left hl hk
    omega

theorem rootsAll_succ (X B : ℕ) (p : ℕ → Bool) (c a : ℕ) : rootsAll X B p (c + 1) a =
    ((Nat.ble (B ^ a) X || wl (iroot X a) (fun r => brk X a r && (!Nat.beq (r ^ a) X || Nat.ble B r || p r))) &&
      rootsAll X B p c (a + 1)) := rfl

theorem rootsAll_sound {X B : ℕ} {p : ℕ → Bool} : ∀ c a0, rootsAll X B p c a0 = true →
    ∀ a q, a0 ≤ a → a < a0 + c → a ≠ 0 → X = q ^ a → q < B → p q = true := by
  intro c
  induction c with
  | zero => intro a0 _ a q h1 h2; omega
  | succ c ih =>
    intro a0 h a q h1 h2 ha hX hqB
    rw [rootsAll_succ, Bool.and_eq_true] at h
    obtain ⟨h3, h4⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with he | hlt
    · rw [he] at h3
      simp only [wl_eq, Bool.and_eq_true, Bool.or_eq_true] at h3
      generalize iroot X a = r at h3
      rcases h3 with h3 | ⟨hb, (hr | hr) | hr⟩
      · have h5 : B ^ a ≤ X := Nat.le_of_ble_eq_true h3
        rw [hX] at h5
        have h6 := Nat.pow_lt_pow_left hqB ha
        omega
      · have hrq := brk_root ha hb hX
        rw [hrq] at hr
        exact absurd hX.symm (nbeq_true hr)
      · have hrq := brk_root ha hb hX
        have := Nat.le_of_ble_eq_true hr
        omega
      · have hrq := brk_root ha hb hX
        rw [hrq] at hr
        exact hr
    · exact ih (a0 + 1) h4 a q (by omega) (by omega) ha hX hqB

/-- `identAll` is sound: if `X = q^a` with `q` prime, `1 ≤ a ≤ K` and `q < B`, then `p q`. -/
theorem identAll_sound {X K B : ℕ} {p : ℕ → Bool} (h : identAll X K B p = true) {q a : ℕ}
    (hq : q.Prime) (ha : 1 ≤ a) (haK : a ≤ K) (hX : X = q ^ a) (hqB : q < B) : p q = true := by
  simp only [identAll, wl_eq] at h
  rcases gcd_p16_pow hq ha with ⟨hd, hg⟩ | ⟨hd, hg⟩
  · rw [← hX] at hg
    rw [hg, beq_false hq.ne_one, cond_false, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hdv : tfK q 64 X ∣ q ^ a := (tfK_dvd q 64 X).trans (dvd_of_eq hX)
    obtain ⟨i, _, hXi⟩ := (Nat.dvd_prime_pow hq).1 hdv
    rw [hXi] at h1 h2
    have hi0 : i = 0 := by
      by_contra hne
      have h5 : q ∣ Nat.gcd (q ^ i) q := Nat.dvd_gcd (dvd_pow_self q hne) (dvd_refl q)
      rw [Nat.eq_of_beq_eq_true h1] at h5
      exact hq.ne_one (Nat.dvd_one.1 h5)
    rw [hi0, pow_zero, primeS_of_prime hq (by have := p16_lt hq hd; omega), ble_false hqB,
      Nat.beq_refl 1] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact h2
  · have hbig : 65536 ≤ q := by
      by_contra hc
      exact hd (p16_dvd hq (by omega))
    rw [← hX] at hg
    rw [hg, Nat.beq_refl 1, cond_true, Bool.or_eq_true] at h
    rcases h with h | h
    · have := Nat.le_of_ble_eq_true h
      omega
    · cases hc : Nat.ble X 4294967295
      · rw [hc, cond_false, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        generalize blen X 16 0 16384 = hb at h1 h2
        have hsh : X >>> hb = 0 := Nat.eq_of_beq_eq_true h1
        rw [Nat.shiftRight_eq_div_pow] at hsh
        have hXlt : X < 2 ^ hb := by
          by_contra hc'
          have := Nat.div_pos (show 2 ^ hb ≤ X by omega) (pow_pos (by norm_num : (0 : ℕ) < 2) hb)
          omega
        have h16 : 16 * a < hb := by
          by_contra hc'
          have h7 : 2 ^ hb ≤ 2 ^ (16 * a) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h8 : 2 ^ (16 * a) ≤ X := by
            rw [hX, pow_mul]
            exact Nat.pow_le_pow_left (le_trans (by norm_num) hbig) a
          omega
        have hlt : a < 1 + cond (Nat.ble K (hb / 16)) K (hb / 16) := by
          cases hk : Nat.ble K (hb / 16)
          · show a < 1 + hb / 16
            omega
          · show a < 1 + K
            omega
        exact rootsAll_sound _ 1 h2 a q ha hlt (by omega) hX hqB
      · rw [hc, cond_true, Bool.or_eq_true] at h
        have hXle := Nat.le_of_ble_eq_true hc
        have ha1 : a = 1 := by
          by_contra hne
          have h9 : q ^ 2 ≤ q ^ a := Nat.pow_le_pow_right (by omega) (by omega)
          rw [pow_two] at h9
          have := Nat.mul_le_mul hbig hbig
          omega
        rw [ha1, pow_one] at hX
        rw [hX] at h
        rcases h with h | h
        · have := Nat.le_of_ble_eq_true h
          omega
        · exact h

/-! ### Known primes -/

theorem sgK_eq {l : ℕ} (hl : 2 ≤ l) (e : ℕ) : sgK l e = gs l e := sigma_eq hl e

/-- With all three primes known, `fullK` fails. -/
theorem fullK_sound {l u v e f g T H : ℕ} (t : Ctx l u v e f g T H) : fullK l e u f v g T = false := by
  have hS : sgK l e * sgK u f * sgK v g = gs l e * gs u f * gs v g := by
    rw [sgK_eq (by have := t.p3; omega), sgK_eq (by have := t.q3; omega),
      sgK_eq (by have := t.r3; omega)]
  have hpos : 0 < gs l e * gs u f * gs v g :=
    Nat.mul_pos (Nat.mul_pos (gs_pos _ _) (gs_pos _ _)) (gs_pos _ _)
  have hm : l ^ e * u ^ f * v ^ g * T % (gs l e * gs u f * gs v g) = 0 := by
    rw [t.hN]; exact Nat.mul_mod_right _ _
  have hd : l ^ e * u ^ f * v ^ g * T / (gs l e * gs u f * gs v g) = H := by
    rw [t.hN]; exact Nat.mul_div_cancel_left H hpos
  have e1 : fullK l e u f v g T =
      (!Nat.beq (l ^ e * u ^ f * v ^ g * T % (sgK l e * sgK u f * sgK v g)) 0 ||
        Nat.ble T (l ^ e * u ^ f * v ^ g * T / (sgK l e * sgK u f * sgK v g))) := by
    simp only [fullK, wl_eq]
    try rfl
  rw [e1, hS, hm, hd, Nat.beq_refl 0, ble_false t.HT]
  try rfl

theorem smallAll_succ (T g : ℕ) (p : ℕ → Bool) (c v : ℕ) : smallAll T g p (c + 1) v =
    wl v (fun v => Nat.ble T (v ^ g) || (p v && smallAll T g p c (v + 2))) := rfl

theorem smallAll_sound {T g : ℕ} {p : ℕ → Bool} : ∀ c v0, smallAll T g p c v0 = true →
    ∀ v, v0 ≤ v → v % 2 = v0 % 2 → v ^ g < T → p v = true := by
  intro c
  induction c with
  | zero =>
    intro v0 h v hv _ hT
    have h0 : Nat.ble T (v0 ^ g) = true := h
    have h' : T ≤ v0 ^ g := Nat.le_of_ble_eq_true h0
    have := Nat.pow_le_pow_left hv g
    omega
  | succ c ih =>
    intro v0 h v hv hm hT
    simp only [smallAll_succ, wl_eq, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · have h' : T ≤ v0 ^ g := Nat.le_of_ble_eq_true h
      have := Nat.pow_le_pow_left hv g
      omega
    · rcases Nat.eq_or_lt_of_le hv with he | hlt
      · rw [← he]; exact h1
      · exact ih (v0 + 2) h2 v (by omega) (by omega) hT

/-- `tkC` is sound for `A1 = v^i` (`1 ≤ i ≤ g`), when a prime `v ≥ 2^16` forces `i = g` (given `T < 2^16`). -/
theorem tkC_sound {A1 g T Bv : ℕ} {p : ℕ → Bool} (h : tkC A1 g T Bv p = true) {v i : ℕ}
    (hv : v.Prime) (hi : 1 ≤ i) (hig : i ≤ g) (hA : A1 = v ^ i) (hvB : v < Bv)
    (hfull : 65536 ≤ v → T ≤ 65535 → i = g) : p v = true := by
  have e : tkC A1 g T Bv p = cond (Nat.beq (Nat.gcd A1 P16) 1)
      (Nat.ble T 65535 && wl (iroot A1 g) (fun r =>
        brk A1 g r && (!Nat.beq (r ^ g) A1 || Nat.ble Bv r || p r)))
      (identAll A1 g Bv p) := rfl
  rw [e] at h
  cases hc : Nat.beq (Nat.gcd A1 P16) 1
  · rw [hc, cond_false] at h
    exact identAll_sound h hv hi hig hA hvB
  · rw [hc, cond_true] at h
    simp only [wl_eq, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hT, hb, hr⟩ := h
    have hg1 := Nat.eq_of_beq_eq_true hc
    have hbig : 65536 ≤ v := by
      by_contra hlt
      rcases gcd_p16_pow hv hi with ⟨_, hg⟩ | ⟨hd, _⟩
      · rw [← hA, hg1] at hg
        exact hv.ne_one hg.symm
      · exact hd (p16_dvd hv (by omega))
    have hig' := hfull hbig (Nat.le_of_ble_eq_true hT)
    have hA' : A1 = v ^ g := by rw [← hig']; exact hA
    generalize iroot A1 g = r at hb hr
    have hrv := brk_root (by omega) hb hA'
    rw [hrv] at hr
    rcases hr with (hr | hr) | hr
    · exact absurd hA'.symm (nbeq_true hr)
    · have := Nat.le_of_ble_eq_true hr
      omega
    · exact hr

/-- `A1 = A / gcd(A, B)` and `B1 = B / gcd(A, B)` keep `A M = B V`, and are coprime. -/
theorem red_eq {A Bn M V : ℕ} (hA : 0 < A) (key : A * M = Bn * V) :
    A / Nat.gcd A Bn * M = Bn / Nat.gcd A Bn * V ∧ Nat.Coprime (A / Nat.gcd A Bn) (Bn / Nat.gcd A Bn) := by
  have hd0 : 0 < Nat.gcd A Bn := Nat.gcd_pos_of_pos_left _ hA
  refine ⟨?_, Nat.coprime_div_gcd_div_gcd hd0⟩
  apply Nat.eq_of_mul_eq_mul_left hd0
  calc Nat.gcd A Bn * (A / Nat.gcd A Bn * M) = Nat.gcd A Bn * (A / Nat.gcd A Bn) * M := by ring
    _ = A * M := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left A Bn)]
    _ = Bn * V := key
    _ = Nat.gcd A Bn * (Bn / Nat.gcd A Bn) * V := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right A Bn)]
    _ = Nat.gcd A Bn * (Bn / Nat.gcd A Bn * V) := by ring

/-- With `ℓ` and `u` known, `tkK` finds `v` and fails. -/
theorem tkK_sound {l u v e f g T H Bv : ℕ} (t : Ctx l u v e f g T H) (hv : v < Bv) :
    tkK l e u f g T Bv = false := by
  have hl2 : 2 ≤ l := by have := t.p3; omega
  have hu2 : 2 ≤ u := by have := t.q3; omega
  have hv3 : 3 ≤ v := t.r3
  have hg2 : 2 ≤ g := t.hc
  have e1 : tkK l e u f g T Bv =
      cond (Nat.beq (sgK l e * sgK u f / Nat.gcd (sgK l e * sgK u f) (l ^ e * u ^ f * T)) 1)
        (smallAll T g (fun v => fullK l e u f v g T) T 3)
        (Nat.ble (Bv ^ g) (sgK l e * sgK u f / Nat.gcd (sgK l e * sgK u f) (l ^ e * u ^ f * T)) ||
          Nat.ble (l ^ e * u ^ f * T / Nat.gcd (sgK l e * sgK u f) (l ^ e * u ^ f * T))
            (sgK l e * sgK u f / Nat.gcd (sgK l e * sgK u f) (l ^ e * u ^ f * T)) ||
          tkC (sgK l e * sgK u f / Nat.gcd (sgK l e * sgK u f) (l ^ e * u ^ f * T)) g T Bv
            (fun v => fullK l e u f v g T)) := by
    simp only [tkK, wl_eq]
    try rfl
  rw [e1, sgK_eq hl2, sgK_eq hu2]
  have key : gs l e * gs u f * (gs v g * H) = l ^ e * u ^ f * T * v ^ g := by
    calc gs l e * gs u f * (gs v g * H) = gs l e * gs u f * gs v g * H := by ring
      _ = l ^ e * u ^ f * v ^ g * T := t.hN.symm
      _ = l ^ e * u ^ f * T * v ^ g := by ring
  have hA0 : 0 < gs l e * gs u f := Nat.mul_pos (gs_pos _ _) (gs_pos _ _)
  obtain ⟨heq, hcop⟩ := red_eq hA0 key
  have hd0 : 0 < Nat.gcd (gs l e * gs u f) (l ^ e * u ^ f * T) := Nat.gcd_pos_of_pos_left _ hA0
  have hA1pos : 0 < gs l e * gs u f / Nat.gcd (gs l e * gs u f) (l ^ e * u ^ f * T) :=
    Nat.div_pos (Nat.gcd_le_left _ hA0) hd0
  generalize gs l e * gs u f / Nat.gcd (gs l e * gs u f) (l ^ e * u ^ f * T) = A1 at heq hcop hA1pos ⊢
  generalize l ^ e * u ^ f * T / Nat.gcd (gs l e * gs u f) (l ^ e * u ^ f * T) = B1 at heq hcop ⊢
  have hdvd : A1 ∣ v ^ g := hcop.dvd_of_dvd_mul_left ⟨gs v g * H, heq.symm⟩
  obtain ⟨i, hi, hAi⟩ := (Nat.dvd_prime_pow t.hr).1 hdvd
  subst hAi
  cases h1 : Nat.beq (v ^ i) 1
  · rw [cond_false]
    have hi1 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0, pow_zero] at h1
        exact absurd h1 (by decide)
      · exact h0
    have c1 : Nat.ble (Bv ^ g) (v ^ i) = false :=
      ble_false (lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hi) (Nat.pow_lt_pow_left hv (by omega)))
    have hMV : v ^ g < gs v g * H := lt_of_lt_of_le (pow_lt_gs v g (by omega)) (le_mul_pos t.Hpos)
    have c2 : Nat.ble B1 (v ^ i) = false := by
      apply ble_false
      have h5 : v ^ i * v ^ g < B1 * v ^ g := by
        rw [← heq]
        exact Nat.mul_lt_mul_of_pos_left hMV hA1pos
      exact Nat.lt_of_mul_lt_mul_right h5
    have c3 : tkC (v ^ i) g T Bv (fun v => fullK l e u f v g T) = false := by
      cases hc : tkC (v ^ i) g T Bv (fun v => fullK l e u f v g T)
      · rfl
      · exfalso
        have hfull : 65536 ≤ v → T ≤ 65535 → i = g := by
          intro hbig hT
          by_contra hne
          have hig : i < g := lt_of_le_of_ne hi hne
          have e2 : v ^ g = v ^ i * v ^ (g - i) := by
            rw [← pow_add]
            congr 1
            omega
          have e3 : gs v g * H = B1 * v ^ (g - i) := by
            apply Nat.eq_of_mul_eq_mul_left hA1pos
            rw [heq, e2]
            ring
          have h4 : v ∣ gs v g * H := by
            rw [e3]
            exact Dvd.dvd.mul_left (dvd_pow_self v (by omega)) B1
          have h5 : v ∣ H := (Nat.Coprime.symm (gs_coprime v g)).dvd_of_dvd_mul_left h4
          have := Nat.le_of_dvd t.Hpos h5
          have := t.HT
          omega
        have h6 : fullK l e u f v g T = true := tkC_sound hc t.hr hi1 hi rfl hv hfull
        rw [fullK_sound t] at h6
        exact absurd h6 Bool.false_ne_true
    rw [c1, c2, c3]
    try rfl
  · rw [cond_true]
    have hA1 : v ^ i = 1 := Nat.eq_of_beq_eq_true h1
    rw [hA1, Nat.one_mul] at heq
    have hvH : v ^ g ∣ H := by
      have hc2 : Nat.Coprime (v ^ g) (gs v g) := Nat.Coprime.pow_left g (Nat.Coprime.symm (gs_coprime v g))
      exact hc2.dvd_of_dvd_mul_left ⟨B1, by rw [heq]; ring⟩
    have hvT : v ^ g < T := lt_of_le_of_lt (Nat.le_of_dvd t.Hpos hvH) t.HT
    cases hs : smallAll T g (fun v => fullK l e u f v g T) T 3
    · rfl
    · exfalso
      have h6 : fullK l e u f v g T = true :=
        smallAll_sound T 3 hs v hv3 (by have := t.hro; omega) hvT
      rw [fullK_sound t] at h6
      exact absurd h6 Bool.false_ne_true

/-- A known prime `Y`, which is `u` or `v`. -/
theorem singleK_sound {l u v e f g T H Bu Bv Y : ℕ} (t : Ctx l u v e f g T H) (hu : u < Bu)
    (hv : v < Bv) (hY : Y = u ∨ Y = v) : singleK l e f g T Bu Bv Y = false := by
  have e1 : singleK l e f g T Bu Bv Y = (tkK l e Y f g T Bv && tkK l e Y g f T Bu) := rfl
  rw [e1]
  rcases hY with hY | hY
  · rw [hY, tkK_sound t hv, Bool.false_and]
  · rw [hY, tkK_sound t.swap23 hu, Bool.and_false]

/-! ### Divisors of `u^f v^g` -/

theorem share {p a b : ℕ} (hp : p.Prime) (ha : p ∣ a) (hb : p ∣ b) (hc : Nat.gcd a b = 1) : False := by
  have h := Nat.dvd_gcd ha hb
  rw [hc] at h
  exact hp.ne_one (Nat.dvd_one.1 h)

theorem prime_dvd_uv {u v f g X p : ℕ} (hu : u.Prime) (hv : v.Prime) (hX : X ∣ u ^ f * v ^ g)
    (hp : p.Prime) (hpX : p ∣ X) : p = u ∨ p = v := by
  rcases (Nat.Prime.dvd_mul hp).1 (hpX.trans hX) with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hu).1 (hp.dvd_of_dvd_pow h))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hv).1 (hp.dvd_of_dvd_pow h))

theorem dvd_uv_or {u v f g X : ℕ} (hu : u.Prime) (hv : v.Prime) (hX : X ∣ u ^ f * v ^ g)
    (h2 : 2 ≤ X) : u ∣ X ∨ v ∣ X := by
  obtain ⟨p, hp, hpX⟩ := Nat.exists_prime_and_dvd (show X ≠ 1 by omega)
  rcases prime_dvd_uv hu hv hX hp hpX with he | he
  · rw [he] at hpX; exact Or.inl hpX
  · rw [he] at hpX; exact Or.inr hpX

theorem pow_of_cop {u v f g X : ℕ} (hu : u.Prime) (hv : v.Prime) (hX : X ∣ u ^ f * v ^ g)
    (hn : ¬v ∣ X) (h2 : 2 ≤ X) : ∃ i, 1 ≤ i ∧ i ≤ f ∧ X = u ^ i := by
  have hc : Nat.Coprime X (v ^ g) := (((Nat.Prime.coprime_iff_not_dvd hv).2 hn).symm).pow_right g
  obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow hu).1 (hc.dvd_of_dvd_mul_right hX)
  refine ⟨i, ?_, hi, he⟩
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · rw [h0, pow_zero] at he
    omega
  · exact h0

theorem pow_of_cop2 {u v f g X : ℕ} (hu : u.Prime) (hv : v.Prime) (hX : X ∣ u ^ f * v ^ g)
    (hn : ¬u ∣ X) (h2 : 2 ≤ X) : ∃ j, 1 ≤ j ∧ j ≤ g ∧ X = v ^ j := by
  have hc : Nat.Coprime X (u ^ f) := (((Nat.Prime.coprime_iff_not_dvd hu).2 hn).symm).pow_right f
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow hv).1 (hc.dvd_of_dvd_mul_left hX)
  refine ⟨j, ?_, hj, he⟩
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · rw [h0, pow_zero] at he
    omega
  · exact h0

/-- Two coprime divisors `≥ 2` of `u^f v^g` are a power of `u` and a power of `v`, in some order. -/
theorem two_ident {u v f g X1 X2 : ℕ} (hu : u.Prime) (hv : v.Prime)
    (h1 : X1 ∣ u ^ f * v ^ g) (h2 : X2 ∣ u ^ f * v ^ g) (hX1 : 2 ≤ X1) (hX2 : 2 ≤ X2)
    (hc : Nat.gcd X1 X2 = 1) :
    (∃ i j, 1 ≤ i ∧ i ≤ f ∧ 1 ≤ j ∧ j ≤ g ∧ X1 = u ^ i ∧ X2 = v ^ j) ∨
    (∃ i j, 1 ≤ i ∧ i ≤ f ∧ 1 ≤ j ∧ j ≤ g ∧ X1 = v ^ j ∧ X2 = u ^ i) := by
  rcases dvd_uv_or hu hv h1 hX1 with a1 | a1
  · have nu2 : ¬u ∣ X2 := fun a2 => share hu a1 a2 hc
    rcases dvd_uv_or hu hv h2 hX2 with a2 | a2
    · exact absurd a2 nu2
    · have nv1 : ¬v ∣ X1 := fun b1 => share hv b1 a2 hc
      obtain ⟨i, hi1, hi2, e1⟩ := pow_of_cop hu hv h1 nv1 hX1
      obtain ⟨j, hj1, hj2, e2⟩ := pow_of_cop2 hu hv h2 nu2 hX2
      exact Or.inl ⟨i, j, hi1, hi2, hj1, hj2, e1, e2⟩
  · have nv2 : ¬v ∣ X2 := fun a2 => share hv a1 a2 hc
    rcases dvd_uv_or hu hv h2 hX2 with a2 | a2
    · have nu1 : ¬u ∣ X1 := fun b1 => share hu b1 a2 hc
      obtain ⟨j, hj1, hj2, e1⟩ := pow_of_cop2 hu hv h1 nu1 hX1
      obtain ⟨i, hi1, hi2, e2⟩ := pow_of_cop hu hv h2 nv2 hX2
      exact Or.inr ⟨i, j, hi1, hi2, hj1, hj2, e1, e2⟩
    · exact absurd a2 nv2

/-- Three pairwise coprime divisors `≥ 2` of `u^f v^g` do not exist. -/
theorem three_dead {u v f g X1 X2 X3 : ℕ} (hu : u.Prime) (hv : v.Prime) (h1 : X1 ∣ u ^ f * v ^ g)
    (h2 : X2 ∣ u ^ f * v ^ g) (h3 : X3 ∣ u ^ f * v ^ g) (hX1 : 2 ≤ X1) (hX2 : 2 ≤ X2) (hX3 : 2 ≤ X3)
    (c12 : Nat.gcd X1 X2 = 1) (c13 : Nat.gcd X1 X3 = 1) (c23 : Nat.gcd X2 X3 = 1) : False := by
  rcases dvd_uv_or hu hv h1 hX1 with a1 | a1 <;> rcases dvd_uv_or hu hv h2 hX2 with a2 | a2 <;>
    rcases dvd_uv_or hu hv h3 hX3 with a3 | a3 <;>
    first
    | exact share hu a1 a2 c12 | exact share hu a1 a3 c13 | exact share hu a2 a3 c23
    | exact share hv a1 a2 c12 | exact share hv a1 a3 c13 | exact share hv a2 a3 c23

/-- Three distinct primes do not divide a divisor of `u^f v^g`. -/
theorem three_primes {u v f g X p1 p2 p3 : ℕ} (hu : u.Prime) (hv : v.Prime) (hX : X ∣ u ^ f * v ^ g)
    (h1 : p1.Prime) (h2 : p2.Prime) (h3 : p3.Prime) (d1 : p1 ∣ X) (d2 : p2 ∣ X) (d3 : p3 ∣ X)
    (n12 : p1 ≠ p2) (n13 : p1 ≠ p3) (n23 : p2 ≠ p3) : False := by
  rcases prime_dvd_uv hu hv hX h1 d1 with e1 | e1 <;> rcases prime_dvd_uv hu hv hX h2 d2 with e2 | e2 <;>
    rcases prime_dvd_uv hu hv hX h3 d3 with e3 | e3 <;> omega

/-- A divisor of `P16` that is neither `1` nor prime has two distinct prime factors. -/
theorem two_primes_of_np {g0 : ℕ} (hg : g0 ∣ P16) (h2 : 2 ≤ g0) (hnp : ¬g0.Prime) :
    ∃ p1 p3, p1.Prime ∧ p3.Prime ∧ p1 ≠ p3 ∧ p1 ∣ g0 ∧ p3 ∣ g0 := by
  have hm := Nat.minFac_prime (show g0 ≠ 1 by omega)
  have hmd := Nat.minFac_dvd g0
  generalize g0.minFac = m at hm hmd
  obtain ⟨k, hk⟩ := hmd
  have hk2 : k ≠ 1 := by
    intro h1
    rw [h1, Nat.mul_one] at hk
    exact hnp (hk ▸ hm)
  obtain ⟨p3, hp3, hp3k⟩ := Nat.exists_prime_and_dvd hk2
  subst hk
  refine ⟨m, p3, hm, hp3, ?_, Nat.dvd_mul_right m k, Dvd.dvd.mul_left hp3k m⟩
  intro he
  rw [← he] at hp3k
  exact p16_sq hm ((Nat.dvd_mul_right m k).trans hg) ((Nat.mul_dvd_mul_left m hp3k).trans hg)

/-! ### Two objects, one object -/

/-- Two coprime objects. -/
theorem twoK_sound {l u v e f g T H Bu Bv X1 X2 : ℕ} (t : Ctx l u v e f g T H) (hu : u < Bu)
    (hv : v < Bv) (h1 : X1 ∣ u ^ f * v ^ g) (h2 : X2 ∣ u ^ f * v ^ g) (hX1 : 2 ≤ X1) (hX2 : 2 ≤ X2)
    (hc : Nat.gcd X1 X2 = 1) : twoK l e f g T Bu Bv X1 X2 = false := by
  cases hk : twoK l e f g T Bu Bv X1 X2
  · rfl
  exfalso
  have hk' : (identAll X1 f Bu (fun u => identAll X2 g Bv (fun v => fullK l e u f v g T)) &&
      identAll X2 f Bu (fun u => identAll X1 g Bv (fun v => fullK l e u f v g T))) = true := hk
  rw [Bool.and_eq_true] at hk'
  rcases two_ident t.hq t.hr h1 h2 hX1 hX2 hc with ⟨i, j, hi, hif, hj, hjg, e1, e2⟩ |
      ⟨i, j, hi, hif, hj, hjg, e1, e2⟩
  · have h3 : identAll X2 g Bv (fun v => fullK l e u f v g T) = true :=
      identAll_sound hk'.1 t.hq hi hif e1 hu
    have h4 : fullK l e u f v g T = true := identAll_sound h3 t.hr hj hjg e2 hv
    rw [fullK_sound t] at h4
    exact absurd h4 Bool.false_ne_true
  · have h3 : identAll X1 g Bv (fun v => fullK l e u f v g T) = true :=
      identAll_sound hk'.2 t.hq hi hif e2 hu
    have h4 : fullK l e u f v g T = true := identAll_sound h3 t.hr hj hjg e1 hv
    rw [fullK_sound t] at h4
    exact absurd h4 Bool.false_ne_true

theorem splitOK_sound {g q1 q2 q3 : ℕ} (h : splitOK g q1 q2 q3 = true) :
    q1.Prime ∧ q2.Prime ∧ q1 ≠ q2 ∧ q1 ∣ g ∧ q2 ∣ g ∧
      (q3 = 0 ∨ (q3.Prime ∧ q3 ≠ q1 ∧ q3 ≠ q2 ∧ q3 ∣ g)) := by
  have e : splitOK g q1 q2 q3 = (primeS q1 && primeS q2 && !Nat.beq q1 q2 && Nat.beq (g % q1) 0 &&
      Nat.beq (g % q2) 0 && (Nat.beq q3 0 || (primeS q3 && !Nat.beq q3 q1 && !Nat.beq q3 q2 &&
        Nat.beq (g % q3) 0))) := rfl
  rw [e] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h
  refine ⟨primeS_sound a1, primeS_sound a2, nbeq_true a3, Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true a4),
    Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true a5), ?_⟩
  rcases a6 with a6 | ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩
  · exact Or.inl (Nat.eq_of_beq_eq_true a6)
  · exact Or.inr ⟨primeS_sound b1, nbeq_true b2, nbeq_true b3,
      Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true b4)⟩

theorem factorTwo_sound {l u v e f g T H Bu Bv X : ℕ} {FA : ℕ → ℕ} (t : Ctx l u v e f g T H)
    (hu : u < Bu) (hv : v < Bv) (hX : X ∣ u ^ f * v ^ g) : factorTwo l e f g T Bu Bv FA X = false := by
  cases hk : factorTwo l e f g T Bu Bv FA X
  · rfl
  exfalso
  simp only [factorTwo, wl_eq] at hk
  generalize tfK (FA X) 64 X = D2 at hk
  generalize hD1 : Nat.div X D2 = D1 at hk
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hk
  obtain ⟨⟨⟨⟨⟨_, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hk
  have hd2 : D2 ∣ X := Nat.dvd_of_mod_eq_zero h2
  have hd1 : D1 ∣ X := ⟨D2, by rw [← hD1]; exact (Nat.div_mul_cancel hd2).symm⟩
  rw [twoK_sound t hu hv (hd1.trans hX) (hd2.trans hX) h3 h4 h5] at h6
  exact absurd h6 Bool.false_ne_true

/-- One object `X ≥ 2` dividing `u^f v^g`. -/
theorem oneK_sound {l u v e f g T H Bu Bv X : ℕ} {SP : ℕ → ℕ × ℕ × ℕ} {FA : ℕ → ℕ}
    {PR : List (ℕ × ℕ × List ℕ)} (hPR : ∀ c ∈ PR, c.1.Prime) (t : Ctx l u v e f g T H)
    (hu : u < Bu) (hv : v < Bv) (hX : X ∣ u ^ f * v ^ g) (hX2 : 2 ≤ X) :
    oneK l e f g T Bu Bv SP FA PR X = false := by
  cases hk : oneK l e f g T Bu Bv SP FA PR X
  · rfl
  exfalso
  simp only [oneK, wl_eq] at hk
  have hsplit := tfK_split (Nat.gcd X P16) 64 X
  have hg0X : Nat.gcd X P16 ∣ X := Nat.gcd_dvd_left X P16
  have hg0P : Nat.gcd X P16 ∣ P16 := Nat.gcd_dvd_right X P16
  have hg0s : ∀ p, p.Prime → p ∣ X → p < 65536 → p ∣ Nat.gcd X P16 :=
    fun p hp hpX hlt => Nat.dvd_gcd hpX (p16_dvd hp hlt)
  generalize hg0e : Nat.gcd X P16 = g0 at hk hsplit hg0X hg0P hg0s
  generalize tfK g0 64 X = X2 at hk hsplit
  generalize hX1 : Nat.div X X2 = X1 at hk
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hk
  obtain ⟨⟨⟨hc, h1⟩, hm⟩, hb⟩ := hk
  have hX2d : X2 ∣ X := Nat.dvd_of_mod_eq_zero hm
  obtain ⟨R, hXR, hRp⟩ := hsplit
  have hR : R = X1 := by
    rw [← hX1]
    show R = X / X2
    rw [hXR, Nat.mul_div_cancel_left R (by omega : 0 < X2)]
  have hXeq : X = X1 * X2 := by rw [hXR, hR, Nat.mul_comm]
  have hX1d : X1 ∣ X := ⟨X2, hXeq⟩
  have hX1p : ∀ p, p.Prime → p ∣ X1 → p ∣ g0 := fun p hp hd => hRp p hp (by rw [hR]; exact hd)
  have hbig : ∀ p, p.Prime → p ∣ X2 → 65536 ≤ p := by
    intro p hp hd
    by_contra hlt
    exact share hp hd (hg0s p hp (hd.trans hX2d) (by omega)) hc
  cases hcc : (Nat.ble 2 X1 && Nat.ble 2 X2)
  · rw [hcc, cond_false] at hb
    cases hx1 : Nat.ble X1 1
    · rw [hx1, cond_false] at hb
      cases hps : primeS g0
      · rw [hps, cond_false] at hb
        generalize SP g0 = sp at hb
        obtain ⟨q1, q2, q3⟩ := sp
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hb
        obtain ⟨hsp, hq⟩ := hb
        obtain ⟨hq1, hq2, hne, hq1g, hq2g, hq3⟩ := splitOK_sound hsp
        have hq1X := hq1g.trans hg0X
        have hq2X := hq2g.trans hg0X
        rcases hq with hq | ⟨hf1, hf2⟩
        · have hq30 : q3 ≠ 0 := nbeq_true hq
          rcases hq3 with h30 | ⟨hq3p, hn31, hn32, hq3g⟩
          · exact hq30 h30
          · exact three_primes t.hq t.hr hX hq1 hq2 hq3p hq1X hq2X (hq3g.trans hg0X) hne
              (Ne.symm hn31) (Ne.symm hn32)
        · rcases prime_dvd_uv t.hq t.hr hX hq1 hq1X with e1 | e1 <;>
            rcases prime_dvd_uv t.hq t.hr hX hq2 hq2X with e2 | e2
          · exact hne (e1.trans e2.symm)
          · rw [e1, e2, fullK_sound t] at hf1
            exact absurd hf1 Bool.false_ne_true
          · rw [e1, e2, fullK_sound t] at hf2
            exact absurd hf2 Bool.false_ne_true
          · exact hne (e1.trans e2.symm)
      · rw [hps, cond_true] at hb
        have hg0p := primeS_sound hps
        rw [singleK_sound t hu hv (prime_dvd_uv t.hq t.hr hX hg0p hg0X)] at hb
        exact absurd hb Bool.false_ne_true
    · rw [hx1, cond_true] at hb
      have hX1one : X1 = 1 := by
        have h1' := Nat.le_of_ble_eq_true hx1
        rcases Nat.eq_zero_or_pos X1 with h0 | h0
        · rw [h0, Nat.zero_mul] at hXeq
          omega
        · omega
      have hXX2 : X = X2 := by rw [hXeq, hX1one, Nat.one_mul]
      have hg01 : g0 = 1 := by
        have h3 := Nat.dvd_gcd (show g0 ∣ X2 by rw [← hXX2]; exact hg0X) (dvd_refl g0)
        rw [hc] at h3
        exact Nat.dvd_one.1 h3
      cases hpc : (Nat.ble X 4294967295 || memC X PR)
      · rw [hpc, cond_false, factorTwo_sound t hu hv hX] at hb
        exact absurd hb Bool.false_ne_true
      · rw [hpc, cond_true] at hb
        have hXp : X.Prime := by
          rw [Bool.or_eq_true] at hpc
          rcases hpc with hpc | hpc
          · exact prime_of_cop hX2 (Nat.le_of_ble_eq_true hpc) (by rw [hg0e, hg01])
          · obtain ⟨c, hcm, hce⟩ := memC_sound PR hpc
            exact hce ▸ hPR c hcm
        rw [singleK_sound t hu hv (prime_dvd_uv t.hq t.hr hX hXp (dvd_refl X))] at hb
        exact absurd hb Bool.false_ne_true
  · rw [hcc, cond_true] at hb
    rw [Bool.and_eq_true] at hcc
    have hX1ge : 2 ≤ X1 := Nat.le_of_ble_eq_true hcc.1
    have hX2ge : 2 ≤ X2 := Nat.le_of_ble_eq_true hcc.2
    have hps : primeS g0 = true := by
      cases hps : primeS g0
      · exfalso
        have hnp : ¬g0.Prime := fun hpr => by
          rw [primeS_of_prime hpr (by have := p16_lt hpr hg0P; omega)] at hps
          exact absurd hps (by decide)
        obtain ⟨p1, hp1, hp1X1⟩ := Nat.exists_prime_and_dvd (show X1 ≠ 1 by omega)
        have hg0pos : 0 < g0 := by
          rw [← hg0e]
          exact Nat.gcd_pos_of_pos_left _ (by omega)
        have hg02 : 2 ≤ g0 := le_trans hp1.two_le (Nat.le_of_dvd hg0pos (hX1p p1 hp1 hp1X1))
        obtain ⟨q1, q3, hq1, hq3, hne, hq1g, hq3g⟩ := two_primes_of_np hg0P hg02 hnp
        obtain ⟨p2, hp2, hp2X2⟩ := Nat.exists_prime_and_dvd (show X2 ≠ 1 by omega)
        have hp2b := hbig p2 hp2 hp2X2
        have hq1s := p16_lt hq1 (hq1g.trans hg0P)
        have hq3s := p16_lt hq3 (hq3g.trans hg0P)
        exact three_primes t.hq t.hr hX hq1 hq3 hp2 (hq1g.trans hg0X) (hq3g.trans hg0X)
          (hp2X2.trans hX2d) hne (by omega) (by omega)
      · rfl
    rw [hps] at hb
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.beq_eq] at hb
    rw [twoK_sound t hu hv (hX1d.trans hX) (hX2d.trans hX) hX1ge hX2ge hb.1] at hb
    exact absurd hb.2 Bool.false_ne_true

/-! ### The objects -/

/-- An object `G / gcd(G, T)` with `G ∣ σ(ℓ^e)` divides `u^f v^g`. -/
theorem obj_dvd {l u v e f g T H G : ℕ} (t : Ctx l u v e f g T H) (hG : G ∣ gs l e) :
    G / Nat.gcd G T ∣ u ^ f * v ^ g := by
  have h1 : G ∣ l ^ e * (u ^ f * v ^ g * T) :=
    hG.trans ⟨gs u f * gs v g * H, by
      rw [show l ^ e * (u ^ f * v ^ g * T) = l ^ e * u ^ f * v ^ g * T by ring, t.hN]
      ring⟩
  have hc : Nat.Coprime G (l ^ e) :=
    Nat.Coprime.pow_right e (Nat.Coprime.coprime_dvd_left hG (gs_coprime l e))
  have h2 : G ∣ u ^ f * v ^ g * T := hc.dvd_of_dvd_mul_left h1
  have hg0 : 0 < Nat.gcd G T := Nat.gcd_pos_of_pos_right G t.Tpos
  have h3 : G / Nat.gcd G T ∣ u ^ f * v ^ g * (T / Nat.gcd G T) := by
    obtain ⟨k, hk⟩ := h2
    refine ⟨k, Nat.eq_of_mul_eq_mul_left hg0 ?_⟩
    calc Nat.gcd G T * (u ^ f * v ^ g * (T / Nat.gcd G T))
        = u ^ f * v ^ g * (Nat.gcd G T * (T / Nat.gcd G T)) := by ring
      _ = u ^ f * v ^ g * T := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right G T)]
      _ = G * k := hk
      _ = Nat.gcd G T * (G / Nat.gcd G T) * k := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left G T)]
      _ = Nat.gcd G T * (G / Nat.gcd G T * k) := by ring
  exact (Nat.coprime_div_gcd_div_gcd hg0).dvd_of_dvd_mul_right h3

/-! ### The window -/

theorem hAll_sound {p : ℕ → Bool} (n : ℕ) (h : hAll p n = true) : ∀ k, k < n → p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have h' : (p n && hAll p n) = true := h
    rw [Bool.and_eq_true] at h'
    intro k hk
    rcases Nat.lt_or_ge k n with hk' | hk'
    · exact ih h'.2 k hk'
    · have hkn : k = n := by omega
      rw [hkn]
      exact h'.1

theorem wcond_iff (HS TP m : ℕ) : wcond HS TP m = true ↔ (m - 1) * (m - 1) * TP < m * m * HS :=
  ⟨fun h => Nat.le_of_ble_eq_true h, fun h => Nat.ble_eq_true_of_le h⟩

/-- The upper end of the window gets harder as `m` grows. -/
theorem wcond_mono {HS TP m m' : ℕ} (h1 : 1 ≤ m') (h2 : m' ≤ m) (h : wcond HS TP m = true) :
    wcond HS TP m' = true := by
  rw [wcond_iff] at h ⊢
  obtain ⟨a, rfl⟩ : ∃ a, m' = a + 1 := ⟨m' - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  have hab : a ≤ b := by omega
  have k1 : a * (b + 1) ≤ b * (a + 1) := by nlinarith
  have k2 : a * (b + 1) * (a * (b + 1)) ≤ b * (a + 1) * (b * (a + 1)) := Nat.mul_le_mul k1 k1
  have k3 : b * b * TP * ((a + 1) * (a + 1)) < (b + 1) * (b + 1) * HS * ((a + 1) * (a + 1)) :=
    Nat.mul_lt_mul_of_pos_right h (by positivity)
  have k4 : a * a * TP * ((b + 1) * (b + 1)) < (a + 1) * (a + 1) * HS * ((b + 1) * (b + 1)) := by
    calc a * a * TP * ((b + 1) * (b + 1)) = a * (b + 1) * (a * (b + 1)) * TP := by ring
      _ ≤ b * (a + 1) * (b * (a + 1)) * TP := Nat.mul_le_mul_right TP k2
      _ = b * b * TP * ((a + 1) * (a + 1)) := by ring
      _ < (b + 1) * (b + 1) * HS * ((a + 1) * (a + 1)) := k3
      _ = (a + 1) * (a + 1) * HS * ((b + 1) * (b + 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right k4

theorem mLoop_succ (HS TP : ℕ) (p : ℕ → Bool) (c m : ℕ) : mLoop HS TP p (c + 1) m =
    wl m (fun m => cond (wcond HS TP m) (p m && mLoop HS TP p c (m + 1)) true) := rfl

theorem mLoop_sound {HS TP : ℕ} {p : ℕ → Bool} : ∀ c m0, mLoop HS TP p c m0 = true → 1 ≤ m0 →
    ∀ m, m0 ≤ m → wcond HS TP m = true → p m = true := by
  intro c
  induction c with
  | zero =>
    intro m0 h hm0 m hm hw
    have h' : (!wcond HS TP m0) = true := h
    rw [wcond_mono hm0 hm hw] at h'
    exact absurd h' (by decide)
  | succ c ih =>
    intro m0 h hm0 m hm hw
    simp only [mLoop_succ, wl_eq] at h
    rw [wcond_mono hm0 hm hw, cond_true, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hm with he | hlt
    · rw [← he]
      exact h.1
    · exact ih (m0 + 1) h.2 (by omega) m (by omega) hw

theorem window_m {HS TP m : ℕ} (hlt : HS < TP) (h : (m + 1) * HS < m * TP) : HS / (TP - HS) + 1 ≤ m := by
  obtain ⟨D, rfl⟩ : ∃ D, TP = HS + D := ⟨TP - HS, by omega⟩
  have hD : 0 < D := by omega
  rw [Nat.add_sub_cancel_left]
  have h2 : HS < m * D := by
    have e1 : (m + 1) * HS = m * HS + HS := by ring
    have e2 : m * (HS + D) = m * HS + m * D := by ring
    omega
  have := (Nat.div_lt_iff_lt_mul hD).2 h2
  omega

/-- The smaller of the two other primes is in the window, so the loop reaches it. -/
theorem window_pm {l w1 w2 e f1 f2 T H HS TP : ℕ} (t : Ctx l w1 w2 e f1 f2 T H) (h12 : w1 < w2)
    (hHS : H * gs l e = HS) (hTP : T * l ^ e = TP) {p : ℕ → Bool}
    (hm : mLoop HS TP p 4096 (HS / (TP - HS) + 1) = true) : p w1 = true := by
  have hlow := t.window_low
  have hup := t.window_up h12
  have hK := t.K_pos
  rw [hHS, hTP] at hlow hup hK
  exact mLoop_sound 4096 _ hm (Nat.le_add_left 1 _) w1 (window_m hK hlow) ((wcond_iff HS TP w1).2 hup)

/-- No object: `ℓ` is `s`, and the window of Lemma 3 closes the case. -/
theorem windowK_sound {l u v e f g T H Bu Bv : ℕ} (t : Ctx l u v e f g T H) (hu : u < Bu) (hv : v < Bv)
    (hs : l ∣ H / Nat.gcd H T) : windowK l e f g T Bu Bv = false := by
  cases hk : windowK l e f g T Bu Bv
  · rfl
  exfalso
  have hl2 : 2 ≤ l := by have := t.p3; omega
  simp only [windowK, wl_eq] at hk
  have hH := hAll_sound T hk H t.HT
  simp only [Bool.or_eq_true] at hH
  have hA : Nat.beq (Nat.mod H 2) 1 = true := beq_true t.garcia.1
  have hB : Nat.beq (Nat.mod H (Nat.pow l (Nat.succ (vg l 64 T)))) 0 = true := by
    apply beq_true
    apply Nat.mod_eq_zero_of_dvd
    have : Fact l.Prime := ⟨t.hp⟩
    have h1 : vg l 64 T ≤ padicValNat l T := (padicValNat_dvd_iff_le t.Tpos.ne').1 (vg_dvd l 64 T)
    exact (pow_dvd_pow l (by omega)).trans (t.s_pow_dvd_H hs)
  have hC : Nat.ble (Nat.succ (Nat.mul H (sgK l e))) (Nat.mul T (Nat.pow l e)) = true := by
    apply ble_true
    rw [sgK_eq hl2]
    exact t.K_pos
  rcases hH with h1 | h1
  · rw [hA, hB, hC] at h1
    exact absurd h1 (by decide)
  · rw [sgK_eq hl2] at h1
    generalize hHS : Nat.mul H (gs l e) = HS at h1
    generalize hTP : Nat.mul T (Nat.pow l e) = TP at h1
    rcases Nat.lt_or_gt_of_ne t.hqr with huv | huv
    · have hp := window_pm t huv hHS hTP h1
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hp
      rcases hp with (hp | hp) | ⟨hp, _⟩
      · have h2 : u % 2 = 0 := Nat.eq_of_beq_eq_true hp
        have := t.hqo
        omega
      · have := Nat.le_of_ble_eq_true hp
        have := t.q3
        omega
      · rw [tkK_sound t hv] at hp
        exact absurd hp Bool.false_ne_true
    · have hp := window_pm t.swap23 huv hHS hTP h1
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hp
      rcases hp with (hp | hp) | ⟨_, hp⟩
      · have h2 : v % 2 = 0 := Nat.eq_of_beq_eq_true hp
        have := t.hro
        omega
      · have := Nat.le_of_ble_eq_true hp
        have := t.r3
        omega
      · rw [tkK_sound t.swap23 hu] at hp
        exact absurd hp Bool.false_ne_true

/-! ### The chase -/

/-- The chase for `ℓ` fails on every context. -/
theorem chaseK_sound {l u v e f g T H Bu Bv sf : ℕ} {SP : ℕ → ℕ × ℕ × ℕ} {FA : ℕ → ℕ}
    {PR : List (ℕ × ℕ × List ℕ)} (hPR : ∀ c ∈ PR, c.1.Prime) (t : Ctx l u v e f g T H)
    (hu : u < Bu) (hv : v < Bv) (hs : sf = 1 → l ∣ H / Nat.gcd H T) :
    chaseK e f g T Bu Bv sf SP FA PR l = false := by
  cases hk : chaseK e f g T Bu Bv sf SP FA PR l
  · rfl
  exfalso
  have hl2 : 2 ≤ l := by have := t.p3; omega
  simp only [chaseK, wl_eq, Bool.and_eq_true] at hk
  obtain ⟨hG, hP, hC⟩ := hk
  generalize objGs l e T (sgK l e) = Gs at hG hP hC
  have hXs := objXs_sound T Gs
  generalize objXs T Gs = Xs at hP hC hXs
  have hGd : ∀ G ∈ Gs, G ∣ gs l e := fun G hG' => by
    have h1 : Nat.mod (sgK l e) G = 0 := Nat.eq_of_beq_eq_true (allL_sound Gs hG G hG')
    rw [sgK_eq hl2] at h1
    exact Nat.dvd_of_mod_eq_zero h1
  have hXd : ∀ X ∈ Xs, 2 ≤ X ∧ X ∣ u ^ f * v ^ g := fun X hX => by
    obtain ⟨h2, G, hG', hXG⟩ := hXs X hX
    subst hXG
    exact ⟨h2, obj_dvd t (hGd G hG')⟩
  have hpw := pwC_sound Xs hP
  rcases Xs with _ | ⟨X1, _ | ⟨X2, _ | ⟨X3, rest⟩⟩⟩
  · have h' : (Nat.beq sf 1 && windowK l e f g T Bu Bv) = true := hC
    rw [Bool.and_eq_true] at h'
    rw [windowK_sound t hu hv (hs (Nat.eq_of_beq_eq_true h'.1))] at h'
    exact absurd h'.2 Bool.false_ne_true
  · have h' : oneK l e f g T Bu Bv SP FA PR X1 = true := hC
    obtain ⟨h2, hd⟩ := hXd X1 (by simp)
    rw [oneK_sound hPR t hu hv hd h2] at h'
    exact absurd h' Bool.false_ne_true
  · have h' : twoK l e f g T Bu Bv X1 X2 = true := hC
    obtain ⟨h21, hd1⟩ := hXd X1 (by simp)
    obtain ⟨h22, hd2⟩ := hXd X2 (by simp)
    have c12 : Nat.gcd X1 X2 = 1 := (List.pairwise_cons.1 hpw).1 X2 (by simp)
    rw [twoK_sound t hu hv hd1 hd2 h21 h22 c12] at h'
    exact absurd h' Bool.false_ne_true
  · obtain ⟨h21, hd1⟩ := hXd X1 (by simp)
    obtain ⟨h22, hd2⟩ := hXd X2 (by simp)
    obtain ⟨h23, hd3⟩ := hXd X3 (by simp)
    have c12 : Nat.gcd X1 X2 = 1 := (List.pairwise_cons.1 hpw).1 X2 (by simp)
    have c13 : Nat.gcd X1 X3 = 1 := (List.pairwise_cons.1 hpw).1 X3 (by simp)
    have c23 : Nat.gcd X2 X3 = 1 := (List.pairwise_cons.1 (List.pairwise_cons.1 hpw).2).1 X3 (by simp)
    exact three_dead t.hq t.hr hd1 hd2 hd3 h21 h22 h23 c12 c13 c23

/-! ### Pratt certificates -/

theorem prodL_mem {q : ℕ} (hq : q.Prime) (qs : List ℕ) (hp : ∀ x ∈ qs, x.Prime) (h : q ∣ prodL qs) :
    q ∈ qs := by
  induction qs with
  | nil => exact absurd (Nat.dvd_one.1 h) hq.ne_one
  | cons x xs ih =>
    have h' : q ∣ x * prodL xs := h
    rcases (Nat.Prime.dvd_mul hq).1 h' with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hq (hp x (List.mem_cons.2 (Or.inl rfl)))).1 h1
      exact List.mem_cons.2 (Or.inl this)
    · exact List.mem_cons.2 (Or.inr (ih (fun y hy => hp y (List.mem_cons.2 (Or.inr hy))) h1))

theorem qOK_sound {done : List ℕ} (hd : ∀ x ∈ done, x.Prime) {q : ℕ} (h : qOK done q = true) : q.Prime := by
  have e : qOK done q = (primeS q || (Nat.ble 2 q && Nat.ble q 4294967295 && Nat.beq (Nat.gcd q P16) 1) ||
      memL q done) := rfl
  rw [e, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact primeS_sound h
  · rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact prime_of_cop (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) (Nat.eq_of_beq_eq_true h3)
  · exact hd q (memL_sound done h)

/-- Lucas's test, with the primes of `p − 1` listed in `qs`. -/
theorem lucasOK_sound {p a : ℕ} {qs : List ℕ} (hq : ∀ x ∈ qs, x.Prime) (h : lucasOK p a qs = true) :
    p.Prime := by
  have e : lucasOK p a qs = (Nat.ble 3 p && Nat.beq (tfK (prodL qs) 64 (p - 1)) 1 &&
      Nat.beq (pm p 32 a (p - 1)) 1 && allL (fun q => !Nat.beq (pm p 32 a ((p - 1) / q)) 1) qs) := rfl
  rw [e] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hp3 := Nat.le_of_ble_eq_true h1
  obtain ⟨R, hR, hRp⟩ := tfK_split (prodL qs) 64 (p - 1)
  rw [Nat.eq_of_beq_eq_true h2, Nat.one_mul] at hR
  have hfac : ∀ q, q.Prime → q ∣ p - 1 → q ∈ qs := fun q hqp hqd =>
    prodL_mem hqp qs hq (hRp q hqp (by rw [← hR]; exact hqd))
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · have h3' : a ^ (p - 1) % p = 1 := by
      rw [← pm_eq p 32]
      exact Nat.eq_of_beq_eq_true h3
    have h5 : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', h3', Nat.mod_eq_of_lt (by omega : 1 < p)]
    rw [Nat.cast_pow, Nat.cast_one] at h5
    exact h5
  · intro q hqp hqd heq
    have h4' := allL_sound qs h4 q (hfac q hqp hqd)
    have h5 : a ^ ((p - 1) / q) % p ≠ 1 := by
      rw [← pm_eq p 32]
      exact nbeq_true h4'
    apply h5
    have h6 : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [Nat.cast_pow, Nat.cast_one]
      exact heq
    rw [ZMod.natCast_eq_natCast_iff'] at h6
    rw [h6]
    exact Nat.mod_eq_of_lt (by omega)

/-- A list of Pratt certificates, each using only primes certified before it. -/
theorem prattOK_sound : ∀ (cs : List (ℕ × ℕ × List ℕ)) (done : List ℕ), (∀ x ∈ done, x.Prime) →
    prattOK cs done = true → ∀ c ∈ cs, c.1.Prime := by
  intro cs
  induction cs with
  | nil => intro done _ _ c hc; simp at hc
  | cons c cs ih =>
    intro done hd h
    have h' : (allL (qOK done) c.2.2 && lucasOK c.1 c.2.1 c.2.2 && prattOK cs (c.1 :: done)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    have hc1 : c.1.Prime := lucasOK_sound (fun x hx => qOK_sound hd (allL_sound c.2.2 h1 x hx)) h2
    intro c' hc'
    rcases List.mem_cons.1 hc' with hc' | hc'
    · rw [hc']
      exact hc1
    · refine ih (c.1 :: done) (fun x hx => ?_) h3 c' hc'
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]
        exact hc1
      · exact hd x hx

/-! ### The chase with the tables of G4_tables.lean -/

/-- The certificates of `prC` are for primes. -/
theorem prC_prime : ∀ c ∈ prC, c.1.Prime :=
  prattOK_sound prC [] (fun x hx => by simp at hx) prC_ok

/-- The chase with the tables, as G2's scan calls it. -/
def chaseT (e f g T Bu Bv sf l : ℕ) : Bool := chaseK e f g T Bu Bv sf spT faT prC l

/-- **The chase.** A case that a job leaves to `chaseT` is impossible. -/
theorem jobCase_dead {j : Job} {T H : ℕ} (hc : JobCase chaseT j T H) : False := by
  obtain ⟨e, f, g, ru, rv, x, sf⟩ := j
  obtain ⟨l, u, v, rl, ru', rv', r, hu, hv, _, hk, hsf⟩ := hc
  have t : Ctx l u v e f g T H := r.ctx
  have hu' : u < roleB T ru := hu
  have hv' : v < roleB T rv := hv
  have hk' : chaseK e f g T (roleB T ru) (roleB T rv) sf spT faT prC l = true := hk
  have hsf' : sf = 0 ∨ rl = 0 := hsf
  have hsl : rl = 0 → l ∣ H / Nat.gcd H T := r.sl
  have hs : sf = 1 → l ∣ H / Nat.gcd H T := fun h1 => hsl (by rcases hsf' with h0 | h0 <;> omega)
  rw [chaseK_sound prC_prime t hu' hv' hs] at hk'
  exact absurd hk' Bool.false_ne_true

/-! ### Dead triples -/

/-- No context has its exponents in an order of `t`. -/
def DeadT (t : ℕ × ℕ × ℕ) : Prop :=
  ∀ p q r a b c T H : ℕ, Ctx p q r a b c T H → (a, b, c) ∈ perms3 t → False

/-- A triple whose jobs pass the pin, the cover and the chase is dead. -/
theorem triple_dead {t : ℕ × ℕ × ℕ} {js : List Job} (hk : tripleOK chaseT t js = true) : DeadT t := by
  intro p q r a b c T H ctx hp
  obtain ⟨j, _, hjc⟩ := tripleOK_sound hk ctx hp
  exact jobCase_dead hjc

/-- `DeadT` depends only on the triple up to order. -/
theorem deadT_perm {t t' : ℕ × ℕ × ℕ} (h : DeadT t) (ht : t' ∈ perms3 t) : DeadT t' := by
  intro p q r a b c T H ctx hp
  exact h p q r a b c T H ctx (perms3_trans hp ht)

/-- The triple of a hard entry: the exponents of its first job. -/
def hardTri (js : List Job) : ℕ × ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ × ℕ) (0, 0, 0) (fun j _ _ => (j.1, j.2.1, j.2.2.1)) js

/-- Hard entries: each is the list of jobs of a triple. -/
abbrev HL := List (List Job)

/-- The check for a list of hard entries. -/
def deadH (g : HL) : Bool := allL (fun js => tripleOK chaseT (hardTri js) js) g

/-- A pin or sdead entry `(e, f, g, x)`: one job, at `e`, with roles `(2, 2)` and no `s` flag. -/
def pinJob (d : ℕ × ℕ × ℕ × ℕ) : Job := (d.1, d.2.1, d.2.2.1, 2, 2, d.2.2.2, 0)

/-- The triple of a pin or sdead entry. -/
def pinTri (d : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (d.1, d.2.1, d.2.2.1)

/-- Pin and sdead entries `(e, f, g, x)`. -/
abbrev PL := List (ℕ × ℕ × ℕ × ℕ)

/-- The check for a list of pin or sdead entries. -/
def deadP (g : PL) : Bool := allL (fun d => tripleOK chaseT (pinTri d) [pinJob d]) g

theorem deadH_map {g : HL} (h : deadH g = true) : ∀ t ∈ g.map hardTri, DeadT t := by
  intro t ht
  obtain ⟨js, hjs, rfl⟩ := List.mem_map.1 ht
  exact triple_dead (allL_sound g h js hjs)

theorem deadP_map {g : PL} (h : deadP g = true) : ∀ t ∈ g.map pinTri, DeadT t := by
  intro t ht
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
  exact triple_dead (allL_sound g h d hd)

theorem dead_app {L1 L2 : List (ℕ × ℕ × ℕ)} (h1 : ∀ t ∈ L1, DeadT t) (h2 : ∀ t ∈ L2, DeadT t) :
    ∀ t ∈ L1 ++ L2, DeadT t :=
  fun t ht => (List.mem_append.1 ht).elim (h1 t) (h2 t)

end

end OreH3

/-!
# Odd harmonic `p^a q^b r^c` with `a, b, c ≥ 2`, part E2: the deficit inequality (D)

This is Lemma 7, with the constant `893/500 = 1.786` (so `(893/500)² = 3.189796`).

* `cyc_le`: `Φ_n(x) ≤ 1.786 · x^φ(n)` for real `x ≥ 3`, from the Möbius form of `Φ_n` and
  `∏_{b ≥ 1} (1 - 3^(-b))⁻¹ < 1.786`;
* `cyc_split`: `ℓ^f - 1 = Φ_f(ℓ) · R`, where `R` divides `∏ (ℓ^d - 1)` over the proper divisors `d` of `f`;
* `upart`: the `u`-part `u^x` of `σ(ℓ^e)`, by LTE: either `u^x ∣ e + 1`, or `x = i + j` with
  `u^i ∣ Φ_f(ℓ)` and `u^j ∣ (e + 1) / f`, where `f > 1` is the order of `ℓ` mod `u`;
* `cmax N`: the largest `φ d` or `φ d₁ + φ d₂` over divisors `d`, `d₁ ≠ d₂` of `N` above 1;
* `Ctx.defD3`: `10^6 · lmin(e)^(e - cmax(e + 1)) < 3189796 · (e + 1)² · T` for each exponent `e`.
-/

namespace OreH3

open Polynomial Finset

/-! ## The cyclotomic bound -/

theorem q8 : ∀ n, 8 ≤ n →
    (500 / 893 : ℝ) * (1 + (1 / 3 : ℝ) ^ n) ≤ ∏ b ∈ range n, (1 - (1 / 3 : ℝ) ^ (b + 1)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.prod_range_succ]
  | succ n _ ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have hy0 : (0 : ℝ) ≤ (1 / 3) ^ n := by positivity
    have hy1 : ((1 : ℝ) / 3) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hP : (0 : ℝ) ≤ 1 - (1 / 3) ^ n * (1 / 3) := by nlinarith
    calc (500 / 893 : ℝ) * (1 + (1 / 3) ^ n * (1 / 3))
        ≤ (500 / 893) * (1 + (1 / 3) ^ n) * (1 - (1 / 3) ^ n * (1 / 3)) := by
          nlinarith [mul_nonneg hy0 (sub_nonneg.2 hy1)]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih hP

theorem qall (n : ℕ) : (500 / 893 : ℝ) ≤ ∏ b ∈ range n, (1 - (1 / 3 : ℝ) ^ (b + 1)) := by
  rcases le_or_gt 8 n with h | h
  · have h1 := q8 n h
    have hy : (0 : ℝ) ≤ (1 / 3) ^ n := by positivity
    nlinarith
  · interval_cases n <;> norm_num [Finset.prod_range_succ]

theorem fac_pos (b : ℕ) : (0 : ℝ) < 1 - (1 / 3 : ℝ) ^ (b + 1) := by
  have h1 : ((1 : ℝ) / 3) ^ b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : ((1 : ℝ) / 3) ^ (b + 1) ≤ 1 / 3 := by
    rw [pow_succ]
    nlinarith
  linarith

/-- The factor `(1 - 3^(-b))⁻¹` is at least 1, for `b ≥ 1`. -/
theorem one_le_finv {b : ℕ} (hb : 1 ≤ b) : (1 : ℝ) ≤ (1 - (1 / 3 : ℝ) ^ b)⁻¹ := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have h0 := fac_pos c
  have h1 : (1 : ℝ) - (1 / 3) ^ (c + 1) ≤ 1 := by
    have : (0 : ℝ) ≤ (1 / 3) ^ (c + 1) := by positivity
    linarith
  exact (one_le_inv₀ h0).2 h1

/-- Over the divisors of `n`, the product of `(1 - 3^(-b))⁻¹` is at most `1.786`. -/
theorem divprod_le (n : ℕ) :
    ∏ b ∈ n.divisors, (1 - (1 / 3 : ℝ) ^ b)⁻¹ ≤ 893 / 500 := by
  have hsub : ∏ b ∈ n.divisors, (1 - (1 / 3 : ℝ) ^ b)⁻¹ ≤
      ∏ b ∈ Ico 1 (n + 1), (1 - (1 / 3 : ℝ) ^ b)⁻¹ := by
    rw [Nat.divisors, Finset.prod_filter]
    refine Finset.prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
    · have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
      split_ifs
      · exact le_trans zero_le_one (one_le_finv hi1)
      · exact zero_le_one
    · have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
      split_ifs
      · exact le_rfl
      · exact one_le_finv hi1
  have hIco : ∏ b ∈ Ico 1 (n + 1), (1 - (1 / 3 : ℝ) ^ b)⁻¹ =
      (∏ b ∈ range n, (1 - (1 / 3 : ℝ) ^ (b + 1)))⁻¹ := by
    rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [add_comm 1 b]
  have hq := qall n
  have hpos : (0 : ℝ) < 500 / 893 := by norm_num
  have hinv : (∏ b ∈ range n, (1 - (1 / 3 : ℝ) ^ (b + 1)))⁻¹ ≤ (500 / 893 : ℝ)⁻¹ :=
    inv_anti₀ hpos hq
  rw [hIco] at hsub
  calc _ ≤ _ := hsub
    _ ≤ (500 / 893 : ℝ)⁻¹ := hinv
    _ = 893 / 500 := by norm_num

/-- The Möbius form: `Φ_n(x) / x^φ(n) = ∏_{(d, e) ∈ antidiagonal} (1 - x^(-e))^μ(d)`. -/
theorem moebius_form {x : ℝ} (hx : 1 < x) (n : ℕ) (hn : 0 < n) :
    ∏ p ∈ n.divisorsAntidiagonal, (1 - (x ^ p.2)⁻¹) ^ (ArithmeticFunction.moebius p.1) =
      (cyclotomic n ℝ).eval x / x ^ Nat.totient n := by
  have hx0 : (0 : ℝ) < x := by linarith
  refine (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_nonzero
    (f := fun d => (cyclotomic d ℝ).eval x / x ^ Nat.totient d) (g := fun m => 1 - (x ^ m)⁻¹)
    (fun d _ => (div_pos (cyclotomic_pos' d hx) (pow_pos hx0 _)).ne')
    (fun m hm => ?_)).1 (fun m hm => ?_) n hn
  · have h1 : 1 < x ^ m := one_lt_pow₀ hx hm.ne'
    have h2 : (x ^ m)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    exact (sub_pos.2 h2).ne'
  · show ∏ i ∈ m.divisors, (cyclotomic i ℝ).eval x / x ^ Nat.totient i = 1 - (x ^ m)⁻¹
    rw [Finset.prod_div_distrib, ← Polynomial.eval_prod, prod_cyclotomic_eq_X_pow_sub_one hm,
      Finset.prod_pow_eq_pow_sum, Nat.sum_totient]
    have hxm : x ^ m ≠ 0 := (pow_pos hx0 m).ne'
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    rw [sub_div, div_self hxm, one_div]

/-- One factor of the Möbius form is at most `(1 - 3^(-e))⁻¹`. -/
theorem mfac_le {x : ℝ} (hx : 3 ≤ x) {e : ℕ} (he : 1 ≤ e) (m : ℤ) (hm : m = 0 ∨ m = 1 ∨ m = -1) :
    (1 - (x ^ e)⁻¹) ^ m ≤ (1 - (1 / 3 : ℝ) ^ e)⁻¹ := by
  have h3e : (3 : ℝ) ^ e ≤ x ^ e := pow_le_pow_left₀ (by norm_num) hx e
  have h3pos : (0 : ℝ) < 3 ^ e := by positivity
  have hxe : (x ^ e)⁻¹ ≤ (1 / 3 : ℝ) ^ e := by
    rw [one_div, inv_pow]
    exact inv_anti₀ h3pos h3e
  have hxe0 : (0 : ℝ) ≤ (x ^ e)⁻¹ := by
    have : (0 : ℝ) < x ^ e := lt_of_lt_of_le h3pos h3e
    positivity
  have hb0 := fac_pos (e - 1)
  rw [Nat.sub_add_cancel he] at hb0
  have h1 := one_le_finv he
  rcases hm with rfl | rfl | rfl
  · rw [zpow_zero]
    exact h1
  · rw [zpow_one]
    linarith
  · rw [zpow_neg, zpow_one]
    exact inv_anti₀ hb0 (by linarith)

theorem mfac_pos {x : ℝ} (hx : 3 ≤ x) {e : ℕ} (he : 1 ≤ e) (m : ℤ) :
    (0 : ℝ) < (1 - (x ^ e)⁻¹) ^ m := by
  have h1 : (1 : ℝ) < x ^ e := one_lt_pow₀ (by linarith) (by omega)
  have h2 : (x ^ e)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  exact zpow_pos (sub_pos.2 h2) m

/-- **The cyclotomic bound.** `Φ_n(x) ≤ 1.786 · x^φ(n)` for `n > 0` and real `x ≥ 3`. -/
theorem cyc_le {x : ℝ} (hx : 3 ≤ x) (n : ℕ) (hn : 0 < n) :
    (cyclotomic n ℝ).eval x ≤ 893 / 500 * x ^ Nat.totient n := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hxp : (0 : ℝ) < x ^ Nat.totient n := pow_pos hx0 _
  have hform := moebius_form (by linarith : (1 : ℝ) < x) n hn
  have hle : ∏ p ∈ n.divisorsAntidiagonal, (1 - (x ^ p.2)⁻¹) ^ (ArithmeticFunction.moebius p.1) ≤
      ∏ p ∈ n.divisorsAntidiagonal, (1 - (1 / 3 : ℝ) ^ p.2)⁻¹ := by
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have he : 1 ≤ p.2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp)
      exact (mfac_pos hx he _).le
    · have he : 1 ≤ p.2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp)
      exact mfac_le hx he _ (ArithmeticFunction.moebius_eq_or _)
  have hanti : ∏ p ∈ n.divisorsAntidiagonal, (1 - (1 / 3 : ℝ) ^ p.2)⁻¹ =
      ∏ b ∈ n.divisors, (1 - (1 / 3 : ℝ) ^ b)⁻¹ :=
    Nat.prod_divisorsAntidiagonal' (fun _ b => (1 - (1 / 3 : ℝ) ^ b)⁻¹)
  rw [hform, hanti] at hle
  have h2 := le_trans hle (divprod_le n)
  rwa [div_le_iff₀ hxp] at h2

/-- The same bound for the integer value `Φ_n(ℓ)`, cast to `ℝ`. -/
theorem cyc_le_int {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (n : ℕ) (hn : 0 < n) :
    (((cyclotomic n ℤ).eval (ℓ : ℤ) : ℤ) : ℝ) ≤ 893 / 500 * (ℓ : ℝ) ^ Nat.totient n := by
  have h := cyc_le (by exact_mod_cast hℓ : (3 : ℝ) ≤ ℓ) n hn
  have hc := cyclotomic.eval_apply (ℓ : ℤ) n (Int.castRingHom ℝ)
  simp only [eq_intCast, Int.cast_natCast] at hc
  rw [← hc]
  exact h

theorem cyc_pos_int {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (n : ℕ) : 0 < (cyclotomic n ℤ).eval (ℓ : ℤ) :=
  cyclotomic_pos' n (by exact_mod_cast hℓ)

/-! ## Splitting off `Φ_f(ℓ)` -/

/-- `ℓ^f - 1 = Φ_f(ℓ) · R` in `ℤ`, where `R` divides `∏_{d ∈ properDivisors f} (ℓ^d - 1)`. -/
theorem cyc_split (ℓ : ℤ) {f : ℕ} (hf : 0 < f) :
    ∃ R : ℤ, ℓ ^ f - 1 = (cyclotomic f ℤ).eval ℓ * R ∧
      R ∣ ∏ d ∈ f.properDivisors, (ℓ ^ d - 1) := by
  refine ⟨∏ d ∈ f.properDivisors, (cyclotomic d ℤ).eval ℓ, ?_, ?_⟩
  · have h := prod_cyclotomic_eq_X_pow_sub_one hf ℤ
    rw [← Nat.insert_self_properDivisors hf.ne', Finset.prod_insert Nat.self_notMem_properDivisors] at h
    have h2 := congrArg (Polynomial.eval ℓ) h
    rw [eval_mul, Polynomial.eval_prod] at h2
    simp only [eval_sub, eval_pow, eval_X, eval_one] at h2
    exact h2.symm
  · refine Finset.prod_dvd_prod_of_dvd _ _ fun d _ => ?_
    have h := Polynomial.eval_dvd (x := ℓ) (cyclotomic.dvd_X_pow_sub_one d ℤ)
    simpa only [eval_sub, eval_pow, eval_X, eval_one] using h

/-! ## The `u`-part of `σ(ℓ^e)` -/

section UPart

variable {u : ℕ} [hu : Fact u.Prime]

/-- `u ∣ ℓ^d - 1` in `ℕ` iff `ℓ^d = 1` in `ZMod u`. -/
theorem dvd_iff_zmod {ℓ d : ℕ} (hℓ : 1 ≤ ℓ) : u ∣ ℓ ^ d - 1 ↔ (ℓ : ZMod u) ^ d = 1 := by
  have h1 : 1 ≤ ℓ ^ d := Nat.one_le_pow _ _ hℓ
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero]

/-- The same in `ℤ`. -/
theorem dvd_iff_zmod_int {ℓ d : ℕ} : (u : ℤ) ∣ (ℓ : ℤ) ^ d - 1 ↔ (ℓ : ZMod u) ^ d = 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero]

/-- **The `u`-part.** For an odd prime `u ∤ ℓ` dividing `σ(ℓ^e)`, with `x = v_u(σ(ℓ^e))` and `f` the order of
`ℓ` mod `u` (a divisor of `e + 1`): either `f = 1` and `u^x ∣ e + 1`, or `f > 1` and `x = i + j` with
`u^i ∣ Φ_f(ℓ)` and `u^j ∣ (e + 1) / f`. -/
theorem upart {ℓ e : ℕ} (hℓ : 2 ≤ ℓ) (huo : u % 2 = 1) (hlu : ¬u ∣ ℓ)
    (hx : u ∣ gs ℓ e) :
    orderOf (ℓ : ZMod u) ∣ e + 1 ∧
      ((orderOf (ℓ : ZMod u) = 1 ∧ u ^ padicValNat u (gs ℓ e) ∣ e + 1) ∨
        (1 < orderOf (ℓ : ZMod u) ∧ ∃ i j, padicValNat u (gs ℓ e) = i + j ∧
          (u : ℤ) ^ i ∣ (cyclotomic (orderOf (ℓ : ZMod u)) ℤ).eval (ℓ : ℤ) ∧
          u ^ j ∣ (e + 1) / orderOf (ℓ : ZMod u))) := by
  have hu2 := hu.out.two_le
  have hodd : Odd u := Nat.odd_iff.2 huo
  set f := orderOf (ℓ : ZMod u)
  have hgeo := gs_geom ℓ (by omega) e
  have hσ0 : gs ℓ e ≠ 0 := (gs_pos ℓ e).ne'
  have hU : ℓ ^ (e + 1) - 1 = (ℓ - 1) * gs ℓ e := by omega
  have hUd : u ∣ ℓ ^ (e + 1) - 1 := by
    rw [hU]
    exact Dvd.dvd.mul_left hx _
  have hpowN : (ℓ : ZMod u) ^ (e + 1) = 1 := (dvd_iff_zmod (by omega)).1 hUd
  have hfN : f ∣ e + 1 := orderOf_dvd_of_pow_eq_one hpowN
  have hfpos : 0 < f := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨e + 1, by omega, hpowN⟩)
  have hpowf : (ℓ : ZMod u) ^ f = 1 := pow_orderOf_eq_one _
  have hvU : padicValNat u (ℓ ^ (e + 1) - 1) = padicValNat u (ℓ - 1) + padicValNat u (gs ℓ e) := by
    rw [hU, padicValNat.mul (by omega) hσ0]
  refine ⟨hfN, ?_⟩
  rcases Nat.lt_or_ge 1 f with hf1 | hf1
  · -- `f > 1`: `u ∤ ℓ - 1`, and LTE for `(ℓ^f)^m - 1`
    right
    refine ⟨hf1, ?_⟩
    have hnd : ¬u ∣ ℓ - 1 := by
      intro hd
      have h1 : (ℓ : ZMod u) ^ 1 = 1 := (dvd_iff_zmod (by omega)).1 (by rwa [pow_one])
      have h2 : f ∣ 1 := orderOf_dvd_of_pow_eq_one h1
      have := Nat.le_of_dvd one_pos h2
      omega
    have hv0 : padicValNat u (ℓ - 1) = 0 := padicValNat.eq_zero_of_not_dvd hnd
    obtain ⟨m, hm⟩ := hfN
    have hm0 : m ≠ 0 := by
      rintro rfl
      omega
    have hx1 : 1 < ℓ ^ f := Nat.one_lt_pow hfpos.ne' (by omega)
    have hxd : u ∣ ℓ ^ f - 1 := (dvd_iff_zmod (by omega)).2 hpowf
    have hxn : ¬u ∣ ℓ ^ f := fun hd => hlu (hu.out.dvd_of_dvd_pow hd)
    have h5 := padicValNat.pow_sub_pow hodd hx1 hxd hxn hm0
    rw [one_pow, ← pow_mul, ← hm] at h5
    -- `v_u(ℓ^f - 1) = v_u(Φ_f(ℓ))`
    obtain ⟨R, hR, hRd⟩ := cyc_split (ℓ : ℤ) hfpos
    have hRn : ¬(u : ℤ) ∣ R := by
      intro hd
      have h6 := dvd_trans hd hRd
      have hpr : Prime (u : ℤ) := Nat.prime_iff_prime_int.1 hu.out
      obtain ⟨d, hdm, hdd⟩ := (Prime.dvd_finsetProd_iff hpr _).1 h6
      have hd' := Nat.mem_properDivisors.1 hdm
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd'.1 hfpos
      have h7 : (ℓ : ZMod u) ^ d = 1 := dvd_iff_zmod_int.1 hdd
      exact pow_ne_one_of_lt_orderOf hd0.ne' hd'.2 h7
    have hΦpos := cyc_pos_int hℓ f
    have hR0 : R ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hR
      have : (1 : ℤ) < (ℓ : ℤ) ^ f := by exact_mod_cast hx1
      linarith
    have hcast : ((ℓ ^ f - 1 : ℕ) : ℤ) = (ℓ : ℤ) ^ f - 1 := by
      rw [Nat.cast_sub hx1.le, Nat.cast_pow, Nat.cast_one]
    have hvΦ : padicValNat u (ℓ ^ f - 1) = padicValInt u ((cyclotomic f ℤ).eval (ℓ : ℤ)) := by
      have h8 : padicValInt u (((ℓ ^ f - 1 : ℕ) : ℤ)) =
          padicValInt u ((cyclotomic f ℤ).eval (ℓ : ℤ)) + padicValInt u R := by
        rw [hcast, hR, padicValInt.mul hΦpos.ne' hR0]
      rw [padicValInt.of_nat, padicValInt.eq_zero_of_not_dvd hRn, add_zero] at h8
      exact h8
    refine ⟨padicValInt u ((cyclotomic f ℤ).eval (ℓ : ℤ)), padicValNat u m, ?_, ?_, ?_⟩
    · omega
    · exact padicValInt_dvd _
    · rw [hm, Nat.mul_div_cancel_left _ hfpos]
      exact pow_padicValNat_dvd
  · -- `f = 1`: `u ∣ ℓ - 1`, and LTE gives `v_u(σ) = v_u(e + 1)`
    left
    have hf : f = 1 := by omega
    refine ⟨hf, ?_⟩
    have h1 := hpowf
    rw [hf] at h1
    have hd : u ∣ ℓ - 1 := by
      have := (dvd_iff_zmod (by omega)).2 h1
      rwa [pow_one] at this
    have h5 := padicValNat.pow_sub_pow hodd (by omega : 1 < ℓ) hd hlu (n := e + 1) (by omega)
    rw [one_pow] at h5
    have hv : padicValNat u (gs ℓ e) = padicValNat u (e + 1) := by omega
    rw [hv]
    exact pow_padicValNat_dvd

end UPart

/-! ## The constant `cmax` -/

/-- `cmax N` is the largest `φ d` (one divisor `d > 1` of `N`) or `φ d₁ + φ d₂` (two different
divisors above 1); so `N - 1 - cmax N` is the deficit `δ(N)` of Lemma 7. -/
def cmax (N : ℕ) : ℕ :=
  ((N.divisors.erase 1) ×ˢ (N.divisors.erase 1)).sup fun x =>
    if x.1 = x.2 then Nat.totient x.1 else Nat.totient x.1 + Nat.totient x.2

theorem cmax_one {N d : ℕ} (hd : d ∣ N) (hN : N ≠ 0) (h1 : d ≠ 1) : Nat.totient d ≤ cmax N := by
  have hm : (d, d) ∈ (N.divisors.erase 1) ×ˢ (N.divisors.erase 1) := by
    simp [Finset.mem_product, Nat.mem_divisors, hd, hN, h1]
  have h := Finset.le_sup (f := fun x : ℕ × ℕ =>
    if x.1 = x.2 then Nat.totient x.1 else Nat.totient x.1 + Nat.totient x.2) hm
  unfold cmax
  simpa using h

theorem cmax_two {N d₁ d₂ : ℕ} (h₁ : d₁ ∣ N) (h₂ : d₂ ∣ N) (hN : N ≠ 0) (h₁1 : d₁ ≠ 1) (h₂1 : d₂ ≠ 1)
    (h12 : d₁ ≠ d₂) : Nat.totient d₁ + Nat.totient d₂ ≤ cmax N := by
  have hm : (d₁, d₂) ∈ (N.divisors.erase 1) ×ˢ (N.divisors.erase 1) := by
    simp [Finset.mem_product, Nat.mem_divisors, h₁, h₂, hN, h₁1, h₂1]
  have h := Finset.le_sup (f := fun x : ℕ × ℕ =>
    if x.1 = x.2 then Nat.totient x.1 else Nat.totient x.1 + Nat.totient x.2) hm
  unfold cmax
  simpa [h12] using h

/-! ## Inequality (D) -/

/-- A prime's data: the order `f` of `ℓ` mod `w` (taken as 1 when `w ∤ σ(ℓ^e)`) and the split `x = i + j`. -/
theorem wdata {ℓ e w : ℕ} (hℓ : 2 ≤ ℓ) (hw : w.Prime) (hwo : w % 2 = 1) (hlw : ¬w ∣ ℓ) :
    ∃ f i j, 0 < f ∧ f ∣ e + 1 ∧ padicValNat w (gs ℓ e) = i + j ∧ w ^ j ∣ (e + 1) / f ∧
      ((f = 1 ∧ i = 0) ∨ (1 < f ∧ (w : ℤ) ^ i ∣ (cyclotomic f ℤ).eval (ℓ : ℤ))) := by
  have : Fact w.Prime := ⟨hw⟩
  by_cases hx : w ∣ gs ℓ e
  · obtain ⟨hfN, h | h⟩ := upart hℓ hwo hlw hx
    · refine ⟨1, 0, padicValNat w (gs ℓ e), one_pos, one_dvd _, by omega, ?_, Or.inl ⟨rfl, rfl⟩⟩
      rw [Nat.div_one]
      exact h.2
    · obtain ⟨hf1, i, j, hij, hi, hj⟩ := h
      exact ⟨orderOf (ℓ : ZMod w), i, j, by omega, hfN, hij, hj, Or.inr ⟨hf1, hi⟩⟩
  · refine ⟨1, 0, 0, one_pos, one_dvd _, ?_, by simp, Or.inl ⟨rfl, rfl⟩⟩
    rw [padicValNat.eq_zero_of_not_dvd hx]

/-- The exponent of `ℓ` that a prime with order `f` costs: 0 for `f = 1`, else `φ f`. -/
def ce (f : ℕ) : ℕ := if f = 1 then 0 else Nat.totient f

theorem ce_of_ne {f : ℕ} (h : f ≠ 1) : ce f = Nat.totient f := by
  unfold ce
  rw [if_neg h]

theorem ce_one : ce 1 = 0 := by
  unfold ce
  rw [if_pos rfl]

/-- A prime power `w^i` from the data of `wdata` is at most `1.786 · ℓ^(ce f)`. -/
theorem wi_le {ℓ w f i : ℕ} (hℓ : 3 ≤ ℓ)
    (h : (f = 1 ∧ i = 0) ∨ (1 < f ∧ (w : ℤ) ^ i ∣ (cyclotomic f ℤ).eval (ℓ : ℤ))) :
    ((w : ℝ) ^ i) ≤ 893 / 500 * (ℓ : ℝ) ^ ce f := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hf1, hd⟩
  · rw [ce_one, pow_zero, pow_zero]
    norm_num
  · have hpos := cyc_pos_int (by omega : 2 ≤ ℓ) f
    have h1 : (w : ℤ) ^ i ≤ (cyclotomic f ℤ).eval (ℓ : ℤ) := Int.le_of_dvd hpos hd
    have h2 : ((w : ℝ) ^ i) ≤ (((cyclotomic f ℤ).eval (ℓ : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
    have h3 := cyc_le_int hℓ f (by omega)
    rw [ce_of_ne (by omega)]
    linarith

theorem ce_le_one {N f : ℕ} (hN : N ≠ 0) (hf : f ∣ N) : ce f ≤ cmax N := by
  by_cases h : f = 1
  · rw [h, ce_one]
    exact Nat.zero_le _
  · rw [ce_of_ne h]
    exact cmax_one hf hN h

theorem ce_le_two {N f g : ℕ} (hN : N ≠ 0) (hf : f ∣ N) (hg : g ∣ N) (hfg : f ≠ g) :
    ce f + ce g ≤ cmax N := by
  by_cases h1 : f = 1
  · rw [h1, ce_one, zero_add]
    exact ce_le_one hN hg
  · by_cases h2 : g = 1
    · rw [h2, ce_one, add_zero]
      exact ce_le_one hN hf
    · rw [ce_of_ne h1, ce_of_ne h2]
      exact cmax_two hf hg hN h1 h2 hfg

/-- The `{u, v}`-part of `σ(ℓ^e)` is at most `1.786² · ℓ^c · (e + 1)²` with `c ≤ cmax (e + 1)`. -/
theorem uv_le {ℓ e u v : ℕ} (hℓ : 3 ≤ ℓ) (hu : u.Prime) (hv : v.Prime) (huo : u % 2 = 1)
    (hvo : v % 2 = 1) (hlu : ¬u ∣ ℓ) (hlv : ¬v ∣ ℓ) (huv : u ≠ v) :
    ∃ c, c ≤ cmax (e + 1) ∧ ((u : ℝ) ^ padicValNat u (gs ℓ e) * (v : ℝ) ^ padicValNat v (gs ℓ e)) ≤
      (893 / 500) ^ 2 * (ℓ : ℝ) ^ c * ((e + 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨f, i, j, hf0, hfN, hij, hj, hi⟩ := wdata (e := e) (by omega) hu huo hlu
  obtain ⟨g, i', j', hg0, hgN, hij', hj', hi'⟩ := wdata (e := e) (by omega) hv hvo hlv
  have hN0 : e + 1 ≠ 0 := by omega
  have hN0r : (0 : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hN1 : (1 : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ e + 1)
  have hcop : Nat.Coprime u v := (Nat.coprime_primes hu hv).2 huv
  -- `w^j ≤ (e + 1) / f ≤ e + 1`
  have hjle : ∀ {w k f' : ℕ}, 0 < f' → f' ∣ e + 1 → w ^ k ∣ (e + 1) / f' →
      ((w : ℝ) ^ k) ≤ ((e + 1 : ℕ) : ℝ) := by
    intro w k f' hf' hfd hd
    have h1 : w ^ k ≤ (e + 1) / f' := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) hfd) hf') hd
    have h2 : (e + 1) / f' ≤ e + 1 := Nat.div_le_self _ _
    exact_mod_cast h1.trans h2
  have hwi := wi_le hℓ hi
  have hwi' := wi_le hℓ hi'
  by_cases hfg : f = g
  · -- one order for both primes: the joint bound
    subst g
    refine ⟨ce f, ce_le_one hN0 hfN, ?_⟩
    have hJ : u ^ j * v ^ j' ∣ (e + 1) / f := Nat.Coprime.mul_dvd_of_dvd_of_dvd (hcop.pow _ _) hj hj'
    have hJle : ((u : ℝ) ^ j * (v : ℝ) ^ j') ≤ ((e + 1 : ℕ) : ℝ) := by
      have h1 : u ^ j * v ^ j' ≤ (e + 1) / f :=
        Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) hfN) hf0) hJ
      have h2 : (e + 1) / f ≤ e + 1 := Nat.div_le_self _ _
      exact_mod_cast h1.trans h2
    have hIle : ((u : ℝ) ^ i * (v : ℝ) ^ i') ≤ 893 / 500 * (ℓ : ℝ) ^ ce f := by
      rcases hi with ⟨rfl, rfl⟩ | ⟨hf1, hd⟩
      · rcases hi' with ⟨-, rfl⟩ | ⟨hf1', -⟩
        · rw [ce_one, pow_zero, pow_zero, pow_zero]
          norm_num
        · omega
      · rcases hi' with ⟨hf1', -⟩ | ⟨-, hd'⟩
        · omega
        · have hpos := cyc_pos_int (by omega : 2 ≤ ℓ) f
          have hcopz : IsCoprime ((u : ℤ) ^ i) ((v : ℤ) ^ i') :=
            (Nat.isCoprime_iff_coprime.2 hcop).pow
          have h1 : (u : ℤ) ^ i * (v : ℤ) ^ i' ≤ (cyclotomic f ℤ).eval (ℓ : ℤ) :=
            Int.le_of_dvd hpos (hcopz.mul_dvd hd hd')
          have h2 : ((u : ℝ) ^ i * (v : ℝ) ^ i') ≤ (((cyclotomic f ℤ).eval (ℓ : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast h1
          have h3 := cyc_le_int hℓ f (by omega)
          rw [ce_of_ne (by omega)]
          linarith
    have hsplit : (u : ℝ) ^ padicValNat u (gs ℓ e) * (v : ℝ) ^ padicValNat v (gs ℓ e) =
        ((u : ℝ) ^ i * (v : ℝ) ^ i') * ((u : ℝ) ^ j * (v : ℝ) ^ j') := by
      rw [hij, hij', pow_add, pow_add]
      ring
    rw [hsplit]
    have hB0 : (0 : ℝ) ≤ (u : ℝ) ^ j * (v : ℝ) ^ j' := by positivity
    have hP : (0 : ℝ) ≤ (ℓ : ℝ) ^ ce f := by positivity
    have hNN : ((e + 1 : ℕ) : ℝ) ≤ ((e + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hK : (893 / 500 : ℝ) * (ℓ : ℝ) ^ ce f ≤ (893 / 500) ^ 2 * (ℓ : ℝ) ^ ce f :=
      mul_le_mul_of_nonneg_right (by norm_num) hP
    calc ((u : ℝ) ^ i * (v : ℝ) ^ i') * ((u : ℝ) ^ j * (v : ℝ) ^ j')
        ≤ (893 / 500 * (ℓ : ℝ) ^ ce f) * ((e + 1 : ℕ) : ℝ) :=
          mul_le_mul hIle hJle hB0 (by positivity)
      _ ≤ ((893 / 500) ^ 2 * (ℓ : ℝ) ^ ce f) * ((e + 1 : ℕ) : ℝ) ^ 2 :=
          mul_le_mul hK hNN hN0r (by positivity)
  · -- two different orders: the bounds multiply
    refine ⟨ce f + ce g, ce_le_two hN0 hfN hgN hfg, ?_⟩
    have hj1 := hjle hf0 hfN hj
    have hj2 := hjle hg0 hgN hj'
    have hsplit : (u : ℝ) ^ padicValNat u (gs ℓ e) * (v : ℝ) ^ padicValNat v (gs ℓ e) =
        ((u : ℝ) ^ i * (u : ℝ) ^ j) * ((v : ℝ) ^ i' * (v : ℝ) ^ j') := by
      rw [hij, hij', pow_add, pow_add]
    rw [hsplit]
    have hU : (u : ℝ) ^ i * (u : ℝ) ^ j ≤ (893 / 500 * (ℓ : ℝ) ^ ce f) * ((e + 1 : ℕ) : ℝ) :=
      mul_le_mul hwi hj1 (by positivity) (by positivity)
    have hV : (v : ℝ) ^ i' * (v : ℝ) ^ j' ≤ (893 / 500 * (ℓ : ℝ) ^ ce g) * ((e + 1 : ℕ) : ℝ) :=
      mul_le_mul hwi' hj2 (by positivity) (by positivity)
    calc ((u : ℝ) ^ i * (u : ℝ) ^ j) * ((v : ℝ) ^ i' * (v : ℝ) ^ j')
        ≤ ((893 / 500 * (ℓ : ℝ) ^ ce f) * ((e + 1 : ℕ) : ℝ)) *
            ((893 / 500 * (ℓ : ℝ) ^ ce g) * ((e + 1 : ℕ) : ℝ)) :=
          mul_le_mul hU hV (by positivity) (by positivity)
      _ = (893 / 500) ^ 2 * (ℓ : ℝ) ^ (ce f + ce g) * ((e + 1 : ℕ) : ℝ) ^ 2 := by
        rw [pow_add]
        ring

/-- `g ≤ u^x v^y T` when `g ∣ u^B v^C T` and `u^x`, `v^y` are the exact powers of `u`, `v` in `g`. -/
theorem split_uv {g u v x y B C T : ℕ} (hu : u.Prime) (hv : v.Prime) (huv : u ≠ v) (hT : 0 < T)
    (hux : u ^ x ∣ g) (hvy : v ^ y ∣ g) (hnu : ¬u ^ (x + 1) ∣ g) (hnv : ¬v ^ (y + 1) ∣ g)
    (hdvd : g ∣ u ^ B * v ^ C * T) : g ≤ u ^ x * v ^ y * T := by
  have hcop : Nat.Coprime u v := (Nat.coprime_primes hu hv).2 huv
  obtain ⟨t, rfl⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (hcop.pow x y) hux hvy
  have htu : ¬u ∣ t := by
    rintro ⟨s, rfl⟩
    exact hnu ⟨v ^ y * s, by ring⟩
  have htv : ¬v ∣ t := by
    rintro ⟨s, rfl⟩
    exact hnv ⟨u ^ x * s, by ring⟩
  have htT : t ∣ T := by
    have h1 : t ∣ u ^ B * v ^ C * T := dvd_trans (dvd_mul_left t _) hdvd
    have h2 : Nat.Coprime t (u ^ B * v ^ C) :=
      Nat.Coprime.mul_right
        (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hu).2 htu).symm)
        (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hv).2 htv).symm)
    exact h2.dvd_of_dvd_mul_left h1
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hT htT)

/-- **Inequality (D)** for one prime: if `σ(ℓ^e)` divides `u^B v^C T` (with `u, v` the other primes), then
`10^6 · ℓ^(e - cmax (e + 1)) < 3189796 · (e + 1)² · T`. -/
theorem defD_core {ℓ e u v B C T : ℕ} (hℓp : ℓ.Prime) (hℓ : 3 ≤ ℓ) (hu : u.Prime) (hv : v.Prime)
    (huo : u % 2 = 1) (hvo : v % 2 = 1) (hlu : ℓ ≠ u) (hlv : ℓ ≠ v) (huv : u ≠ v) (he : 1 ≤ e)
    (hT : 0 < T) (hdvd : gs ℓ e ∣ u ^ B * v ^ C * T) :
    10 ^ 6 * ℓ ^ (e - cmax (e + 1)) < 3189796 * ((e + 1) ^ 2 * T) := by
  have hnu : ¬u ∣ ℓ := fun h => hlu ((Nat.prime_dvd_prime_iff_eq hu hℓp).1 h).symm
  have hnv : ¬v ∣ ℓ := fun h => hlv ((Nat.prime_dvd_prime_iff_eq hv hℓp).1 h).symm
  have hg0 : gs ℓ e ≠ 0 := (gs_pos ℓ e).ne'
  have : Fact u.Prime := ⟨hu⟩
  have : Fact v.Prime := ⟨hv⟩
  have hsp : gs ℓ e ≤ u ^ padicValNat u (gs ℓ e) * v ^ padicValNat v (gs ℓ e) * T :=
    split_uv (g := gs ℓ e) (x := padicValNat u (gs ℓ e)) (y := padicValNat v (gs ℓ e)) hu hv huv hT
      pow_padicValNat_dvd pow_padicValNat_dvd (pow_succ_padicValNat_not_dvd hg0)
      (pow_succ_padicValNat_not_dvd hg0) hdvd
  have hgle : ((gs ℓ e : ℕ) : ℝ) ≤
      ((u : ℝ) ^ padicValNat u (gs ℓ e) * (v : ℝ) ^ padicValNat v (gs ℓ e)) * T := by
    exact_mod_cast hsp
  have hlt : ℓ ^ e < gs ℓ e := pow_lt_gs ℓ e he
  obtain ⟨c, hc, hb⟩ := uv_le (e := e) hℓ hu hv huo hvo hnu hnv huv
  have hTr : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hmain : ((ℓ : ℝ) ^ e) < (893 / 500) ^ 2 * (ℓ : ℝ) ^ c * ((e + 1 : ℕ) : ℝ) ^ 2 * T := by
    have h1 : ((ℓ : ℝ) ^ e) < ((gs ℓ e : ℕ) : ℝ) := by exact_mod_cast hlt
    calc ((ℓ : ℝ) ^ e) < ((gs ℓ e : ℕ) : ℝ) := h1
      _ ≤ ((u : ℝ) ^ padicValNat u (gs ℓ e) * (v : ℝ) ^ padicValNat v (gs ℓ e)) * T := hgle
      _ ≤ ((893 / 500) ^ 2 * (ℓ : ℝ) ^ c * ((e + 1 : ℕ) : ℝ) ^ 2) * T :=
          mul_le_mul_of_nonneg_right hb hTr
  rcases Nat.lt_or_ge e c with hec | hec
  · -- `c > e`: the exponent `e - cmax` is 0
    have h0 : e - cmax (e + 1) = 0 := by omega
    rw [h0, pow_zero]
    have h1 : 1 ≤ (e + 1) ^ 2 * T := Nat.mul_pos (by positivity) hT
    calc 10 ^ 6 * 1 < 3189796 * 1 := by norm_num
      _ ≤ 3189796 * ((e + 1) ^ 2 * T) := Nat.mul_le_mul_left _ h1
  · have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
    have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
    have hsplit : ((ℓ : ℝ) ^ e) = (ℓ : ℝ) ^ (e - c) * (ℓ : ℝ) ^ c := by
      rw [← pow_add, Nat.sub_add_cancel hec]
    have hℓc : (0 : ℝ) < (ℓ : ℝ) ^ c := pow_pos hℓ0 c
    have h2 : (ℓ : ℝ) ^ (e - c) < (893 / 500) ^ 2 * ((e + 1 : ℕ) : ℝ) ^ 2 * T := by
      have h3 : (ℓ : ℝ) ^ (e - c) * (ℓ : ℝ) ^ c <
          ((893 / 500) ^ 2 * ((e + 1 : ℕ) : ℝ) ^ 2 * T) * (ℓ : ℝ) ^ c := by
        have h3' : (893 / 500 : ℝ) ^ 2 * (ℓ : ℝ) ^ c * ((e + 1 : ℕ) : ℝ) ^ 2 * T =
            ((893 / 500) ^ 2 * ((e + 1 : ℕ) : ℝ) ^ 2 * T) * (ℓ : ℝ) ^ c := by ring
        rw [← hsplit, ← h3']
        exact hmain
      exact lt_of_mul_lt_mul_right h3 hℓc.le
    have h4 : (ℓ : ℝ) ^ (e - cmax (e + 1)) ≤ (ℓ : ℝ) ^ (e - c) :=
      pow_le_pow_right₀ hℓ1 (by omega)
    have key : (10 ^ 6 : ℝ) * (ℓ : ℝ) ^ (e - cmax (e + 1)) <
        3189796 * (((e + 1 : ℕ) : ℝ) ^ 2 * (T : ℝ)) := by
      have h7 : (10 ^ 6 : ℝ) * (ℓ : ℝ) ^ (e - cmax (e + 1)) ≤ 10 ^ 6 * (ℓ : ℝ) ^ (e - c) :=
        mul_le_mul_of_nonneg_left h4 (by norm_num)
      have h8 : (10 ^ 6 : ℝ) * (ℓ : ℝ) ^ (e - c) <
          10 ^ 6 * ((893 / 500) ^ 2 * ((e + 1 : ℕ) : ℝ) ^ 2 * T) :=
        mul_lt_mul_of_pos_left h2 (by norm_num)
      have h9 : (10 ^ 6 : ℝ) * ((893 / 500) ^ 2 * ((e + 1 : ℕ) : ℝ) ^ 2 * T) =
          3189796 * (((e + 1 : ℕ) : ℝ) ^ 2 * (T : ℝ)) := by
        ring
      linarith
    exact_mod_cast key

/-- **Inequality (D)** for the exponent `a` of `p`, with `ℓ_min`. -/
theorem Ctx.defD {p q r a b c T H : ℕ} (t : Ctx p q r a b c T H) :
    10 ^ 6 * lmin a ^ (a - cmax (a + 1)) < 3189796 * ((a + 1) ^ 2 * T) := by
  have hp3 := t.p3
  have hT := t.Tpos
  have hdvd : gs p a ∣ q ^ b * r ^ c * T := by
    have h1 : gs p a ∣ p ^ a * (q ^ b * r ^ c * T) := by
      refine ⟨gs q b * gs r c * H, ?_⟩
      have h2 := t.hN
      calc p ^ a * (q ^ b * r ^ c * T) = p ^ a * q ^ b * r ^ c * T := by ring
        _ = gs p a * gs q b * gs r c * H := h2
        _ = gs p a * (gs q b * gs r c * H) := by ring
    exact ((gs_coprime p a).pow_right a).dvd_of_dvd_mul_left h1
  have h := defD_core t.hp hp3 t.hq t.hr t.hqo t.hro t.hpq t.hpr t.hqr (by have := t.ha; omega) hT hdvd
  have hl : lmin a ≤ p := lmin_le hp3 t.garcia.2.1
  calc 10 ^ 6 * lmin a ^ (a - cmax (a + 1)) ≤ 10 ^ 6 * p ^ (a - cmax (a + 1)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
    _ < _ := h

/-- (D) for all three exponents. -/
theorem Ctx.defD3 {p q r a b c T H : ℕ} (t : Ctx p q r a b c T H) :
    10 ^ 6 * lmin a ^ (a - cmax (a + 1)) < 3189796 * ((a + 1) ^ 2 * T) ∧
      10 ^ 6 * lmin b ^ (b - cmax (b + 1)) < 3189796 * ((b + 1) ^ 2 * T) ∧
        10 ^ 6 * lmin c ^ (c - cmax (c + 1)) < 3189796 * ((c + 1) ^ 2 * T) :=
  ⟨t.defD, t.swap12.defD, t.swap23.swap12.defD⟩

end OreH3

/-!
# Odd harmonic `p^a q^b r^c` with `a, b, c ≥ 2`, part F: the finite reduction

This is part F of the formalization: Lemma 8 and the reduction to the 22,240 triples of
part G. The kernel walks through the sorted exponent triples `a ≤ b ≤ c` in lex order. At each triple it
either meets the next triple of G's list or kills the triple by one of three tests:

* (S'): `ℓ^(a-6) u^(b-6) v^(c-6) < 324 T^7 ℓ^(6-a) u^(6-b) v^(6-c)` (Lemma 6 with `H < T`), with each prime
  below its role bound (`T`, `3T²`, `41T⁶`) on the right and at least `7, 5, 3` on the left (`lbV`);
* the same with the buckets of Lemma 8 on the left (`sbF`): a prime with an even exponent is `3`, `5`,
  `7` or at least `11`, and one with an odd exponent is `5`, `13`, `17` or at least `29`;
* inequality (D) of part E2 for one of the exponents (`dF`), with `cmax` from a table.

For `c ≥ 40` the first test is monotone in each exponent (`lbF_c`, `lbF_b`, `lbF_a`), so once it holds
the walk skips the rest of the row, the rest of the plane, or everything after. `walkF_sound`: a walk that
returns `true` leaves no context with sorted exponents in its range, other than those of the list.
-/

namespace OreH3

noncomputable section

/-! ## Kernel helpers -/

/-- `p` holds on some element. -/
def anyL {α : Type} (p : α → Bool) (xs : List α) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => p x || ih) xs

theorem anyL_sound {α : Type} {p : α → Bool} (xs : List α) (h : anyL p xs = true) :
    ∃ x ∈ xs, p x = true := by
  induction xs with
  | nil => exact absurd h Bool.false_ne_true
  | cons y ys ih =>
    have h' : (p y || anyL p ys) = true := h
    rw [Bool.or_eq_true] at h'
    rcases h' with h1 | h1
    · exact ⟨y, List.mem_cons.2 (Or.inl rfl), h1⟩
    · obtain ⟨x, hx, hpx⟩ := ih h1
      exact ⟨x, List.mem_cons.2 (Or.inr hx), hpx⟩

/-- The larger of two numbers. -/
def mx (x y : ℕ) : ℕ := cond (Nat.ble x y) y x

theorem le_mx_l {x y : ℕ} : x ≤ mx x y := by
  unfold mx
  cases h : Nat.ble x y
  · exact le_refl x
  · exact Nat.le_of_ble_eq_true h

theorem le_mx_r {x y : ℕ} : y ≤ mx x y := by
  unfold mx
  cases h : Nat.ble x y
  · exact (lt_of_ble_false h).le
  · exact le_refl y

theorem mx_le {x y M : ℕ} (hx : x ≤ M) (hy : y ≤ M) : mx x y ≤ M := by
  unfold mx
  cases Nat.ble x y
  · exact hx
  · exact hy

/-! ## The bound (S') -/

/-- `T` of the exponents `(a, b, c)`. -/
def tT (a b c : ℕ) : ℕ := Nat.mul (Nat.mul (a + 1) (b + 1)) (c + 1)

/-- The right side of (S') for the role order `σ`: `324 T^7 B₁^ja B₂^jb B₃^jc`, with `B` the role bounds. -/
def rhsS (T ja jb jc : ℕ) (σ : ℕ × ℕ × ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul 324 (Nat.pow T 7)) (Nat.pow (roleB T σ.1) ja))
    (Nat.pow (roleB T σ.2.1) jb)) (Nat.pow (roleB T σ.2.2) jc)

/-- The largest right side of (S') over the six role orders. -/
def rmaxT (T ja jb jc : ℕ) : ℕ :=
  mx (rhsS T ja jb jc (0, 1, 2)) (mx (rhsS T ja jb jc (0, 2, 1)) (mx (rhsS T ja jb jc (1, 0, 2))
    (mx (rhsS T ja jb jc (1, 2, 0)) (mx (rhsS T ja jb jc (2, 0, 1)) (rhsS T ja jb jc (2, 1, 0))))))

/-- The bound of (S') for the exponents `(a, b, c)`. -/
def rmax (a b c : ℕ) : ℕ := rmaxT (tT a b c) (Nat.sub 6 a) (Nat.sub 6 b) (Nat.sub 6 c)

/-- The least left side of (S') for sorted exponents: `7^(a-6) 5^(b-6) 3^(c-6)`. -/
def lbV (a b c : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.pow 7 (Nat.sub a 6)) (Nat.pow 5 (Nat.sub b 6))) (Nat.pow 3 (Nat.sub c 6))

theorem rhsS_eq (T ja jb jc : ℕ) (σ : ℕ × ℕ × ℕ) :
    rhsS T ja jb jc σ = 324 * T ^ 7 * roleB T σ.1 ^ ja * roleB T σ.2.1 ^ jb * roleB T σ.2.2 ^ jc := rfl

theorem le_rmaxT {T ja jb jc : ℕ} {σ : ℕ × ℕ × ℕ} (hσ : σ ∈ sigmas) :
    rhsS T ja jb jc σ ≤ rmaxT T ja jb jc := by
  simp only [sigmas, perms3, List.mem_cons, List.not_mem_nil, or_false] at hσ
  unfold rmaxT
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_mx_l
  · exact le_trans le_mx_l le_mx_r
  · exact le_trans le_mx_l (le_trans le_mx_r le_mx_r)
  · exact le_trans le_mx_l (le_trans le_mx_r (le_trans le_mx_r le_mx_r))
  · exact le_trans le_mx_l (le_trans le_mx_r (le_trans le_mx_r (le_trans le_mx_r le_mx_r)))
  · exact le_trans le_mx_r (le_trans le_mx_r (le_trans le_mx_r (le_trans le_mx_r le_mx_r)))

theorem rmaxT_le {T ja jb jc M : ℕ} (h : ∀ σ ∈ sigmas, rhsS T ja jb jc σ ≤ M) : rmaxT T ja jb jc ≤ M := by
  unfold rmaxT
  exact mx_le (h _ (by simp [sigmas, perms3])) (mx_le (h _ (by simp [sigmas, perms3]))
    (mx_le (h _ (by simp [sigmas, perms3])) (mx_le (h _ (by simp [sigmas, perms3]))
      (mx_le (h _ (by simp [sigmas, perms3])) (h _ (by simp [sigmas, perms3]))))))

/-- (S) with `ℓ^7 u^7 v^7` cancelled: `ℓ^(a-6) u^(b-6) v^(c-6) < 324 H^7 ℓ^(6-a) u^(6-b) v^(6-c)`. -/
theorem Ctx.sizeS' {ℓ u v a b c T H : ℕ} (t : Ctx ℓ u v a b c T H) :
    ℓ ^ (a - 6) * u ^ (b - 6) * v ^ (c - 6) < 324 * H ^ 7 * ℓ ^ (6 - a) * u ^ (6 - b) * v ^ (6 - c) := by
  have hl := t.p3
  have hu := t.q3
  have hv := t.r3
  have hS := t.sizeS
  have e : ∀ x k : ℕ, x ^ (k + 1) * x ^ (6 - k) = x ^ 7 * x ^ (k - 6) := by
    intro x k
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hpos : 0 < ℓ ^ (6 - a) * u ^ (6 - b) * v ^ (6 - c) :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)) (pow_pos (by omega) _)
  have h1 : (ℓ ^ (a - 6) * u ^ (b - 6) * v ^ (c - 6)) * (ℓ ^ 7 * u ^ 7 * v ^ 7) <
      (324 * H ^ 7 * ℓ ^ (6 - a) * u ^ (6 - b) * v ^ (6 - c)) * (ℓ ^ 7 * u ^ 7 * v ^ 7) := by
    calc (ℓ ^ (a - 6) * u ^ (b - 6) * v ^ (c - 6)) * (ℓ ^ 7 * u ^ 7 * v ^ 7)
        = (ℓ ^ 7 * ℓ ^ (a - 6)) * (u ^ 7 * u ^ (b - 6)) * (v ^ 7 * v ^ (c - 6)) := by ring
      _ = (ℓ ^ (a + 1) * ℓ ^ (6 - a)) * (u ^ (b + 1) * u ^ (6 - b)) * (v ^ (c + 1) * v ^ (6 - c)) := by
        rw [e ℓ a, e u b, e v c]
      _ = (ℓ ^ (a + 1) * u ^ (b + 1) * v ^ (c + 1)) * (ℓ ^ (6 - a) * u ^ (6 - b) * v ^ (6 - c)) := by
        ring
      _ < (324 * (ℓ * u * v * H) ^ 7) * (ℓ ^ (6 - a) * u ^ (6 - b) * v ^ (6 - c)) :=
        Nat.mul_lt_mul_of_pos_right hS hpos
      _ = (324 * H ^ 7 * ℓ ^ (6 - a) * u ^ (6 - b) * v ^ (6 - c)) * (ℓ ^ 7 * u ^ 7 * v ^ 7) := by ring
  exact Nat.lt_of_mul_lt_mul_right h1

/-- (S') with the role bounds of the order `σ`. -/
theorem rhs_bound {ℓ u v a b c T H : ℕ} (t : Ctx ℓ u v a b c T H) {σ : ℕ × ℕ × ℕ}
    (hl : ℓ < roleB T σ.1) (hu : u < roleB T σ.2.1) (hv : v < roleB T σ.2.2) :
    ℓ ^ (a - 6) * u ^ (b - 6) * v ^ (c - 6) < rhsS T (6 - a) (6 - b) (6 - c) σ := by
  refine lt_of_lt_of_le t.sizeS' ?_
  rw [rhsS_eq]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left t.HT.le _)) (Nat.pow_le_pow_left hl.le _)) (Nat.pow_le_pow_left hu.le _))
    (Nat.pow_le_pow_left hv.le _)

/-- The role order that puts the exponents back in the order `(a, b, c)`. -/
theorem exists_sigma {α β γ a b c : ℕ} (h : (α, β, γ) ∈ perms3 (a, b, c)) :
    ∃ σ ∈ sigmas, expOf α β γ σ.1 = a ∧ expOf α β γ σ.2.1 = b ∧ expOf α β γ σ.2.2 = c := by
  simp only [perms3, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
  · exact ⟨(0, 1, 2), by simp [sigmas, perms3], rfl, rfl, rfl⟩
  · exact ⟨(0, 2, 1), by simp [sigmas, perms3], rfl, rfl, rfl⟩
  · exact ⟨(1, 0, 2), by simp [sigmas, perms3], rfl, rfl, rfl⟩
  · exact ⟨(2, 0, 1), by simp [sigmas, perms3], rfl, rfl, rfl⟩
  · exact ⟨(1, 2, 0), by simp [sigmas, perms3], rfl, rfl, rfl⟩
  · exact ⟨(2, 1, 0), by simp [sigmas, perms3], rfl, rfl, rfl⟩

/-- (S') for a context, in its own order of the exponents, with the largest bound over the roles. -/
theorem Ctx.rmax_bound {p q r a b c T H : ℕ} (t : Ctx p q r a b c T H) :
    ∃ ℓ u v, Ctx ℓ u v a b c T H ∧ ℓ ^ (a - 6) * u ^ (b - 6) * v ^ (c - 6) < rmax a b c := by
  obtain ⟨s, m, w, α, β, γ, c', hs, hmw, hp⟩ := t.exists_roles_perm
  obtain ⟨σ, hσ, e1, e2, e3⟩ := exists_sigma hp
  obtain ⟨ℓ, u, v, rc⟩ := roleCtx_of c' hs hmw hσ
  rw [e1, e2, e3] at rc
  refine ⟨ℓ, u, v, rc.ctx, lt_of_lt_of_le (rhs_bound rc.ctx rc.bl rc.bu rc.bv) ?_⟩
  have hT : T = tT a b c := t.hT
  rw [hT]
  exact le_rmaxT hσ

/-! ## The least left side -/

theorem m3 {x y z a₁ a₂ a₃ : ℕ} (h₁ : a₁ ≤ x) (h₂ : a₂ ≤ y) (h₃ : a₃ ≤ z) : a₁ * a₂ * a₃ ≤ x * y * z :=
  Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃

theorem prod15 {y z : ℕ} (hy : 3 ≤ y) (hz : 3 ≤ z) (hyo : y % 2 = 1) (hzo : z % 2 = 1) (hyz : y ≠ z) :
    15 ≤ y * z := by
  rcases Nat.lt_or_gt_of_ne hyz with h | h
  · exact le_trans (by norm_num) (Nat.mul_le_mul hy (show 5 ≤ z by omega))
  · exact le_trans (by norm_num) (Nat.mul_le_mul (show 5 ≤ y by omega) hz)

theorem prod105 {x y z : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z) (hxo : x % 2 = 1) (hyo : y % 2 = 1)
    (hzo : z % 2 = 1) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 105 ≤ x * y * z := by
  rcases Nat.lt_or_gt_of_ne hxy with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hyz with h3 | h3
  all_goals first
    | omega
    | exact le_trans (by norm_num) (m3 (a₁ := 3) (a₂ := 5) (a₃ := 7) (by omega) (by omega) (by omega))
    | exact le_trans (by norm_num) (m3 (a₁ := 3) (a₂ := 7) (a₃ := 5) (by omega) (by omega) (by omega))
    | exact le_trans (by norm_num) (m3 (a₁ := 5) (a₂ := 3) (a₃ := 7) (by omega) (by omega) (by omega))
    | exact le_trans (by norm_num) (m3 (a₁ := 5) (a₂ := 7) (a₃ := 3) (by omega) (by omega) (by omega))
    | exact le_trans (by norm_num) (m3 (a₁ := 7) (a₂ := 3) (a₃ := 5) (by omega) (by omega) (by omega))
    | exact le_trans (by norm_num) (m3 (a₁ := 7) (a₂ := 5) (a₃ := 3) (by omega) (by omega) (by omega))

theorem pow3_le {x y z X Y Z k d₁ d₂ : ℕ} (h₁ : x * y * z ≤ X * Y * Z) (h₂ : y * z ≤ Y * Z) (h₃ : z ≤ Z) :
    x ^ k * y ^ (k + d₁) * z ^ (k + d₁ + d₂) ≤ X ^ k * Y ^ (k + d₁) * Z ^ (k + d₁ + d₂) := by
  have e : ∀ x y z : ℕ,
      x ^ k * y ^ (k + d₁) * z ^ (k + d₁ + d₂) = (x * y * z) ^ k * (y * z) ^ d₁ * z ^ d₂ := by
    intro x y z
    simp only [mul_pow, pow_add]
    ring
  rw [e x y z, e X Y Z]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _) (Nat.pow_le_pow_left h₂ _))
    (Nat.pow_le_pow_left h₃ _)

/-- The left side of (S') for sorted exponents is at least `lbV`. -/
theorem Ctx.lbV_le {ℓ u v a b c T H : ℕ} (t : Ctx ℓ u v a b c T H) (hab : a ≤ b) (hbc : b ≤ c) :
    lbV a b c ≤ ℓ ^ (a - 6) * u ^ (b - 6) * v ^ (c - 6) := by
  have h105 := prod105 t.p3 t.q3 t.r3 t.hpo t.hqo t.hro t.hpq t.hpr t.hqr
  have h15 := prod15 t.q3 t.r3 t.hqo t.hro t.hqr
  have e1 : b - 6 = (a - 6) + ((b - 6) - (a - 6)) := by omega
  have e2 : c - 6 = (a - 6) + ((b - 6) - (a - 6)) + ((c - 6) - (b - 6)) := by omega
  show 7 ^ (a - 6) * 5 ^ (b - 6) * 3 ^ (c - 6) ≤ _
  rw [e1, e2]
  exact pow3_le (le_trans (by norm_num) h105) (le_trans (by norm_num) h15) t.r3

/-- `lbF` kills. -/
theorem lbF_dead' {p q r a b c T H : ℕ} (t : Ctx p q r a b c T H) (hab : a ≤ b) (hbc : b ≤ c)
    (h : rmax a b c ≤ lbV a b c) : False := by
  obtain ⟨ℓ, u, v, t', hlt⟩ := t.rmax_bound
  exact absurd (lt_of_le_of_lt (le_trans h (t'.lbV_le hab hbc)) hlt) (lt_irrefl _)

/-! ## The buckets of Lemma 8 -/

/-- The buckets of a prime with exponent `e`: `1` for `e ≤ 6`; `3, 5, 7, ≥ 11` for even `e`; `5, 13, 17, ≥ 29`
for odd `e`. -/
def bkL (e : ℕ) : List ℕ :=
  cond (Nat.ble e 6) [1] (cond (Nat.beq (Nat.mod e 2) 0) [3, 5, 7, 11] [5, 13, 17, 29])

/-- The buckets that hold one prime. -/
def exB (x : ℕ) : Bool := Nat.beq x 3 || Nat.beq x 5 || Nat.beq x 7 || Nat.beq x 13 || Nat.beq x 17

/-- Two buckets of different primes. -/
def conB (x y : ℕ) : Bool := !(Nat.beq x y && exB x)

/-- Every consistent choice of buckets gives at least `R`. -/
def sbF (a b c R : ℕ) : Bool :=
  allL (fun x => allL (fun y => allL (fun z => !(conB x y && conB x z && conB y z) ||
    Nat.ble R (Nat.mul (Nat.mul (Nat.pow x (Nat.sub a 6)) (Nat.pow y (Nat.sub b 6))) (Nat.pow z (Nat.sub c 6))))
    (bkL c)) (bkL b)) (bkL a)

/-- The bucket of the prime `x` with exponent `e`. -/
def bkt (e x : ℕ) : ℕ := if e ≤ 6 then 1 else if e % 2 = 0 then min x 11 else min x 29

theorem bkt_mem {e x : ℕ} (hx : x.Prime) (hx3 : 3 ≤ x) (h4 : e % 2 = 1 → x % 4 = 1) : bkt e x ∈ bkL e := by
  unfold bkt bkL
  by_cases h6 : e ≤ 6
  · rw [if_pos h6, ble_true h6, cond_true]
    exact List.mem_cons.2 (Or.inl rfl)
  · rw [if_neg h6, ble_false (show 6 < e by omega), cond_false]
    by_cases h2 : e % 2 = 0
    · have hb : Nat.beq (Nat.mod e 2) 0 = true := beq_true h2
      rw [if_pos h2, hb, cond_true]
      rcases le_or_gt 11 x with h | h
      · rw [min_eq_right h]
        decide
      · rw [min_eq_left h.le]
        interval_cases x <;> first | decide | (norm_num at hx)
    · have hb : Nat.beq (Nat.mod e 2) 0 = false := beq_false h2
      have h4' := h4 (by omega)
      rw [if_neg h2, hb, cond_false]
      rcases le_or_gt 29 x with h | h
      · rw [min_eq_right h]
        decide
      · rw [min_eq_left h.le]
        interval_cases x <;> first | omega | decide | (norm_num at hx)

theorem bkt_pow_le (e x : ℕ) : bkt e x ^ (e - 6) ≤ x ^ (e - 6) := by
  unfold bkt
  split_ifs with h1 h2
  · rw [show e - 6 = 0 by omega, pow_zero, pow_zero]
  · exact Nat.pow_le_pow_left (min_le_left _ _) _
  · exact Nat.pow_le_pow_left (min_le_left _ _) _

theorem bkt_ex {e x : ℕ} (h : exB (bkt e x) = true) : bkt e x = x := by
  unfold bkt at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact absurd h (by decide)
  · rcases le_or_gt 11 x with h3 | h3
    · rw [min_eq_right h3] at h
      exact absurd h (by decide)
    · exact min_eq_left h3.le
  · rcases le_or_gt 29 x with h3 | h3
    · rw [min_eq_right h3] at h
      exact absurd h (by decide)
    · exact min_eq_left h3.le

theorem conB_bkt {e f x y : ℕ} (hxy : x ≠ y) : conB (bkt e x) (bkt f y) = true := by
  unfold conB
  cases h : (Nat.beq (bkt e x) (bkt f y) && exB (bkt e x))
  · rfl
  · rw [Bool.and_eq_true] at h
    have h1 := Nat.eq_of_beq_eq_true h.1
    have h2 : exB (bkt f y) = true := h1 ▸ h.2
    exact absurd ((bkt_ex h.2).symm.trans (h1.trans (bkt_ex h2))) hxy

/-- Soundness of `sbF`: every context in this order of the exponents has `R ≤ ℓ^(a-6) u^(b-6) v^(c-6)`. -/
theorem sbF_sound {ℓ u v a b c R T H : ℕ} (t : Ctx ℓ u v a b c T H) (hk : sbF a b c R = true) :
    R ≤ ℓ ^ (a - 6) * u ^ (b - 6) * v ^ (c - 6) := by
  obtain ⟨-, h4a, h4b, h4c⟩ := t.garcia
  have ma := bkt_mem t.hp t.p3 h4a
  have mb := bkt_mem t.hq t.q3 h4b
  have mc := bkt_mem t.hr t.r3 h4c
  have hc1 := conB_bkt (e := a) (f := b) t.hpq
  have hc2 := conB_bkt (e := a) (f := c) t.hpr
  have hc3 := conB_bkt (e := b) (f := c) t.hqr
  have k := allL_sound _ (allL_sound _ (allL_sound _ hk _ ma) _ mb) _ mc
  simp only [hc1, hc2, hc3, Bool.and_self, Bool.not_true, Bool.false_or] at k
  exact le_trans (Nat.le_of_ble_eq_true k)
    (Nat.mul_le_mul (Nat.mul_le_mul (bkt_pow_le a ℓ) (bkt_pow_le b u)) (bkt_pow_le c v))

/-! ## Inequality (D) in the kernel -/

/-- `φ d` for `d ≤ 312`, 9 bits each. -/
def PT : ℕ :=
  18933530401313483253699019577492314111423712727163306185050373213178865980678627892406442504277856312830131671305243912332387418772444367660276044493018051892723593715768704060451623347692080053137956157172948944678907765648504240605924780112446129058259346388634136029126834929545912266993609574562952978458975960171606013029810506593494151880158361182037104289028075324800159667041084349869829306941399180924774307630733979867331862956958109304215607370901553533067703379308484685685744972722083459907792774673645950263209092196655508630576412247159994604851015565164031790988121900254647792524344440692129238673861091786263925955458457630050875504751245698650067778625304423124166174575393667882385075318682582555674193817903937736510428526849978096310978393939044874073362566024581392780395022059075246551579593125130000763051103330376742076928

/-- The table `PT`. -/
def phT (d : ℕ) : ℕ := Nat.land (Nat.shiftRight PT (Nat.mul 9 d)) 511

/-- `cmax (e + 1)` for `e ≤ 311`, 9 bits each. -/
def CT : ℕ :=
  55353531995171649344394992166032546060818233335239985065472062993186474953860420031448440174043801960498597502906767087355454518492080228986909846029801057160855622160193773768974969410954563638704336688014201974035433954063855685654476387834209292519819844243708552981300442473344452519185500806603155442553303294514690600462040420103309968149283949823577965869031483272131738172260922375842129598188041681819034157254086892222937713986624836757480620280339086224593853218331442496772905304007473100889389739033593653669438565617262583057454525926221136847036636552360515098878250951368459524464572779454976689278122206649920918076993496017899712915733471220858673872746763368997619031435123536713150954188305580154691736543366578007871788647677671684508417279422616863846810572484694773766699117974565118385008175229752663942908308429883310592

/-- The table `CT`. -/
def ctab (e : ℕ) : ℕ := Nat.land (Nat.shiftRight CT (Nat.mul 9 e)) 511

/-- The number of `i < m` coprime to `n`. -/
def cntK (n m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => Nat.add acc (cond (Nat.beq (Nat.gcd n i) 1) 1 0)) m

/-- The divisors `d` of `N` with `2 ≤ d < m + 2`. -/
def dvL (N m : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [] (fun i acc => cond (Nat.beq (Nat.mod N (i + 2)) 0) ((i + 2) :: acc) acc) m

/-- Every value in `cmax N` (with the table `phT`) is at most `C`. -/
def cmChk (N C : ℕ) : Bool :=
  allL (fun x => allL (fun y => Nat.ble (cond (Nat.beq x y) (phT x) (Nat.add (phT x) (phT y))) C)
    (dvL N (Nat.sub N 1))) (dvL N (Nat.sub N 1))

theorem phT_ok : hAll (fun d => Nat.beq (cntK d d) (phT d)) 313 = true := by decide +kernel

theorem ct_ok : hAll (fun e => cmChk (e + 1) (ctab e)) 312 = true := by decide +kernel

theorem cntK_eq (n : ℕ) : ∀ m, cntK n m = ((Finset.range m).filter (fun a => n.Coprime a)).card
  | 0 => by rw [Finset.range_zero, Finset.filter_empty, Finset.card_empty]; rfl
  | m + 1 => by
    rw [Finset.range_add_one, Finset.filter_insert]
    have e : cntK n (m + 1) = cntK n m + cond (Nat.beq (Nat.gcd n m) 1) 1 0 := rfl
    rw [e, cntK_eq n m]
    by_cases hc : n.Coprime m
    · rw [if_pos hc, Finset.card_insert_of_notMem (by simp), beq_true hc]
      try rfl
    · rw [if_neg hc, beq_false hc]
      try rfl

theorem phT_eq {d : ℕ} (hd : d < 313) : phT d = Nat.totient d := by
  have h : Nat.beq (cntK d d) (phT d) = true := hAll_sound 313 phT_ok d hd
  rw [Nat.totient_eq_card_coprime, ← cntK_eq]
  exact (Nat.eq_of_beq_eq_true h).symm

theorem mem_dvL {N : ℕ} : ∀ m d, 2 ≤ d → d < m + 2 → d ∣ N → d ∈ dvL N m
  | 0, d, _, hd, _ => absurd hd (by omega)
  | m + 1, d, h2, hd, hdN => by
    have e : dvL N (m + 1) = cond (Nat.beq (Nat.mod N (m + 2)) 0) ((m + 2) :: dvL N m) (dvL N m) := rfl
    rw [e]
    rcases Nat.lt_or_ge d (m + 2) with h | h
    · have hm := mem_dvL m d h2 h hdN
      cases Nat.beq (Nat.mod N (m + 2)) 0
      · exact hm
      · exact List.mem_cons.2 (Or.inr hm)
    · have hdm : d = m + 2 := by omega
      subst hdm
      have hz : Nat.beq (Nat.mod N (m + 2)) 0 = true := beq_true (Nat.mod_eq_zero_of_dvd hdN)
      rw [hz]
      exact List.mem_cons.2 (Or.inl rfl)

theorem cmax_le_ctab {e : ℕ} (he : e < 312) : cmax (e + 1) ≤ ctab e := by
  have hk : cmChk (e + 1) (ctab e) = true := hAll_sound 312 ct_ok e he
  unfold cmax
  refine Finset.sup_le fun x hx => ?_
  obtain ⟨x1, x2⟩ := x
  simp only [Finset.mem_product, Finset.mem_erase, Nat.mem_divisors] at hx
  obtain ⟨⟨h11, hd1, -⟩, ⟨h21, hd2, -⟩⟩ := hx
  have p1 := Nat.pos_of_dvd_of_pos hd1 (Nat.succ_pos e)
  have p2 := Nat.pos_of_dvd_of_pos hd2 (Nat.succ_pos e)
  have l1 := Nat.le_of_dvd (Nat.succ_pos e) hd1
  have l2 := Nat.le_of_dvd (Nat.succ_pos e) hd2
  have m1 : x1 ∈ dvL (e + 1) e := mem_dvL e x1 (by omega) (by omega) hd1
  have m2 : x2 ∈ dvL (e + 1) e := mem_dvL e x2 (by omega) (by omega) hd2
  have k : Nat.ble (cond (Nat.beq x1 x2) (phT x1) (Nat.add (phT x1) (phT x2))) (ctab e) = true :=
    allL_sound _ (allL_sound _ hk x1 m1) x2 m2
  have q1 := phT_eq (show x1 < 313 by omega)
  have q2 := phT_eq (show x2 < 313 by omega)
  show (if x1 = x2 then Nat.totient x1 else Nat.totient x1 + Nat.totient x2) ≤ ctab e
  by_cases h12 : x1 = x2
  · rw [if_pos h12, ← q1]
    rw [beq_true h12] at k
    exact Nat.le_of_ble_eq_true k
  · rw [if_neg h12, ← q1, ← q2]
    rw [beq_false h12] at k
    exact Nat.le_of_ble_eq_true k

/-- Inequality (D) for the exponent `e` (with `cmax` from the table), or `e > 311`. -/
def dOK (e T : ℕ) : Bool :=
  Nat.blt 311 e || Nat.blt (Nat.mul 1000000 (Nat.pow (Nat.add 3 (Nat.mul 2 (Nat.mod e 2))) (Nat.sub e (ctab e))))
    (Nat.mul 3189796 (Nat.mul (Nat.pow (e + 1) 2) T))

/-- (D) fails for some exponent. -/
def dF (a b c : ℕ) : Bool := wl (tT a b c) (fun T => !(dOK a T && dOK b T && dOK c T))

theorem dOK_of {a T : ℕ} (h : 10 ^ 6 * lmin a ^ (a - cmax (a + 1)) < 3189796 * ((a + 1) ^ 2 * T)) :
    dOK a T = true := by
  unfold dOK
  rw [Bool.or_eq_true]
  rcases Nat.lt_or_ge 311 a with ha | ha
  · exact Or.inl (ble_true ha)
  · right
    have hc := cmax_le_ctab (show a < 312 by omega)
    have hl : 1 ≤ lmin a := by unfold lmin; omega
    have h2 : 10 ^ 6 * lmin a ^ (a - ctab a) < 3189796 * ((a + 1) ^ 2 * T) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (by omega))) h
    exact ble_true h2

theorem Ctx.dF_false {p q r a b c T H : ℕ} (t : Ctx p q r a b c T H) : dF a b c = false := by
  obtain ⟨h1, h2, h3⟩ := t.defD3
  have hT : tT a b c = T := t.hT.symm
  simp only [dF, wl_eq, hT, dOK_of h1, dOK_of h2, dOK_of h3, Bool.and_self, Bool.not_true]

/-! ## The kill tests -/

/-- No context has the exponents `(a, b, c)` in this order. -/
def Dead3 (a b c : ℕ) : Prop := ∀ p q r T H : ℕ, Ctx p q r a b c T H → False

/-- The kill tests of a sorted triple, with `R = rmax a b c`. -/
def killR (a b c R : ℕ) : Bool := Nat.ble R (lbV a b c) || dF a b c || sbF a b c R

theorem killR_sound {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hk : killR a b c (rmax a b c) = true) :
    Dead3 a b c := by
  intro p q r T H t
  obtain ⟨ℓ, u, v, t', hlt⟩ := t.rmax_bound
  unfold killR at hk
  rw [Bool.or_eq_true, Bool.or_eq_true] at hk
  rcases hk with (h | h) | h
  · exact lbF_dead' t hab hbc (Nat.le_of_ble_eq_true h)
  · rw [t.dF_false] at h
    exact Bool.false_ne_true h
  · exact absurd (lt_of_le_of_lt (sbF_sound t' h) hlt) (lt_irrefl _)

theorem lbF_dead {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (h : rmax a b c ≤ lbV a b c) : Dead3 a b c :=
  fun _ _ _ _ _ t => lbF_dead' t hab hbc h

/-! ## The stops: `lbF` is monotone for `c ≥ 40` -/

/-- The degree in `T` of a role bound. -/
def dg (r : ℕ) : ℕ := cond (Nat.beq r 0) 1 (cond (Nat.beq r 1) 2 6)

theorem roleB_scale {X Y n : ℕ} (h : X * n = Y * (n + 1)) (r : ℕ) :
    roleB X r * n ^ dg r = roleB Y r * (n + 1) ^ dg r := by
  unfold roleB dg
  cases Nat.beq r 0
  · cases Nat.beq r 1
    · show 41 * X ^ 6 * n ^ 6 = 41 * Y ^ 6 * (n + 1) ^ 6
      rw [mul_assoc, mul_assoc, ← mul_pow, ← mul_pow, h]
    · show 3 * X * X * n ^ 2 = 3 * Y * Y * (n + 1) ^ 2
      calc 3 * X * X * n ^ 2 = 3 * ((X * n) * (X * n)) := by ring
        _ = 3 * ((Y * (n + 1)) * (Y * (n + 1))) := by rw [h]
        _ = 3 * Y * Y * (n + 1) ^ 2 := by ring
  · show X * n ^ 1 = Y * (n + 1) ^ 1
    rw [pow_one, pow_one, h]

theorem rhsS_scale {X Y n : ℕ} (h : X * n = Y * (n + 1)) (ja jb jc : ℕ) (σ : ℕ × ℕ × ℕ) :
    rhsS X ja jb jc σ * n ^ (7 + dg σ.1 * ja + dg σ.2.1 * jb + dg σ.2.2 * jc) =
      rhsS Y ja jb jc σ * (n + 1) ^ (7 + dg σ.1 * ja + dg σ.2.1 * jb + dg σ.2.2 * jc) := by
  have hr : ∀ r j, roleB X r ^ j * (n ^ dg r) ^ j = roleB Y r ^ j * ((n + 1) ^ dg r) ^ j := by
    intro r j
    rw [← mul_pow, ← mul_pow, roleB_scale h r]
  have h7 : X ^ 7 * n ^ 7 = Y ^ 7 * (n + 1) ^ 7 := by rw [← mul_pow, ← mul_pow, h]
  have key : ∀ Z m : ℕ, rhsS Z ja jb jc σ * m ^ (7 + dg σ.1 * ja + dg σ.2.1 * jb + dg σ.2.2 * jc) =
      324 * (Z ^ 7 * m ^ 7) * (roleB Z σ.1 ^ ja * (m ^ dg σ.1) ^ ja) *
        (roleB Z σ.2.1 ^ jb * (m ^ dg σ.2.1) ^ jb) * (roleB Z σ.2.2 ^ jc * (m ^ dg σ.2.2) ^ jc) := by
    intro Z m
    rw [rhsS_eq, pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
    ring
  rw [key X n, key Y (n + 1), h7, hr, hr, hr]

theorem succ_pow_le {n κ : ℕ} (hn : 41 ≤ n) (hκ : κ ≤ 39) : (n + 1) ^ κ ≤ 3 * n ^ κ := by
  have h1 : (n + 1) ^ 39 * 41 ^ 39 ≤ 42 ^ 39 * n ^ 39 := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by omega) 39
  have h2 : (42 : ℕ) ^ 39 ≤ 3 * 41 ^ 39 := by norm_num
  have h3 : (n + 1) ^ 39 ≤ 3 * n ^ 39 := by
    have h4 : (n + 1) ^ 39 * 41 ^ 39 ≤ 3 * n ^ 39 * 41 ^ 39 :=
      calc (n + 1) ^ 39 * 41 ^ 39 ≤ 42 ^ 39 * n ^ 39 := h1
        _ ≤ 3 * 41 ^ 39 * n ^ 39 := Nat.mul_le_mul_right _ h2
        _ = 3 * n ^ 39 * 41 ^ 39 := by ring
    exact le_of_mul_le_mul_right h4 (by positivity)
  have hp : 0 < n ^ (39 - κ) := pow_pos (by omega) _
  have h5 : (n + 1) ^ κ * n ^ (39 - κ) ≤ 3 * n ^ κ * n ^ (39 - κ) :=
    calc (n + 1) ^ κ * n ^ (39 - κ) ≤ (n + 1) ^ κ * (n + 1) ^ (39 - κ) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (n + 1) ^ 39 := by rw [← pow_add, Nat.add_sub_of_le hκ]
      _ ≤ 3 * n ^ 39 := h3
      _ = 3 * n ^ κ * n ^ (39 - κ) := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hκ]
  exact le_of_mul_le_mul_right h5 hp

theorem rhsS_step {X Y n ja jb : ℕ} (h : X * n = Y * (n + 1)) (hn : 41 ≤ n) (σ : ℕ × ℕ × ℕ)
    (hκ : 7 + dg σ.1 * ja + dg σ.2.1 * jb + dg σ.2.2 * 0 ≤ 39) :
    rhsS X ja jb 0 σ ≤ 3 * rhsS Y ja jb 0 σ := by
  have hsc := rhsS_scale h ja jb 0 σ
  set κ := 7 + dg σ.1 * ja + dg σ.2.1 * jb + dg σ.2.2 * 0
  have hp := succ_pow_le hn hκ
  have h1 : rhsS X ja jb 0 σ * n ^ κ ≤ 3 * rhsS Y ja jb 0 σ * n ^ κ := by
    rw [hsc]
    calc rhsS Y ja jb 0 σ * (n + 1) ^ κ ≤ rhsS Y ja jb 0 σ * (3 * n ^ κ) := Nat.mul_le_mul_left _ hp
      _ = 3 * rhsS Y ja jb 0 σ * n ^ κ := by ring
  exact le_of_mul_le_mul_right h1 (pow_pos (by omega) _)

theorem rmaxT_step {X Y n ja jb : ℕ} (h : X * n = Y * (n + 1)) (hn : 41 ≤ n) (ha : ja ≤ 4) (hb : jb ≤ 4) :
    rmaxT X ja jb 0 ≤ 3 * rmaxT Y ja jb 0 := by
  refine rmaxT_le fun σ hσ => le_trans (rhsS_step h hn σ ?_) (Nat.mul_le_mul_left 3 (le_rmaxT hσ))
  simp only [sigmas, perms3, List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · show 7 + 1 * ja + 2 * jb + 6 * 0 ≤ 39
    omega
  · show 7 + 1 * ja + 6 * jb + 2 * 0 ≤ 39
    omega
  · show 7 + 2 * ja + 1 * jb + 6 * 0 ≤ 39
    omega
  · show 7 + 2 * ja + 6 * jb + 1 * 0 ≤ 39
    omega
  · show 7 + 6 * ja + 1 * jb + 2 * 0 ≤ 39
    omega
  · show 7 + 6 * ja + 2 * jb + 1 * 0 ≤ 39
    omega

theorem lbF_c {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 40 ≤ c) (h : rmax a b c ≤ lbV a b c) :
    rmax a b (c + 1) ≤ lbV a b (c + 1) := by
  have e1 : rmax a b (c + 1) = rmaxT (tT a b (c + 1)) (6 - a) (6 - b) 0 := by
    show rmaxT _ (6 - a) (6 - b) (6 - (c + 1)) = _
    rw [show 6 - (c + 1) = 0 by omega]
  have e2 : rmax a b c = rmaxT (tT a b c) (6 - a) (6 - b) 0 := by
    show rmaxT _ (6 - a) (6 - b) (6 - c) = _
    rw [show 6 - c = 0 by omega]
  have e3 : lbV a b (c + 1) = 3 * lbV a b c := by
    show 7 ^ (a - 6) * 5 ^ (b - 6) * 3 ^ (c + 1 - 6) = 3 * (7 ^ (a - 6) * 5 ^ (b - 6) * 3 ^ (c - 6))
    rw [show c + 1 - 6 = (c - 6) + 1 by omega, pow_succ]
    ring
  have hT : tT a b (c + 1) * (c + 1) = tT a b c * (c + 1 + 1) := by
    show (a + 1) * (b + 1) * (c + 1 + 1) * (c + 1) = (a + 1) * (b + 1) * (c + 1) * (c + 1 + 1)
    ring
  rw [e1, e3]
  rw [e2] at h
  exact le_trans (rmaxT_step hT (by omega) (by omega) (by omega)) (Nat.mul_le_mul_left 3 h)

theorem lbF_b {a b c : ℕ} (ha : 2 ≤ a) (hb : 40 ≤ b) (hbc : b < c) (h : rmax a b c ≤ lbV a b c) :
    rmax a (b + 1) c ≤ lbV a (b + 1) c := by
  have e1 : rmax a (b + 1) c = rmaxT (tT a (b + 1) c) (6 - a) 0 0 := by
    show rmaxT _ (6 - a) (6 - (b + 1)) (6 - c) = _
    rw [show 6 - (b + 1) = 0 by omega, show 6 - c = 0 by omega]
  have e2 : rmax a b c = rmaxT (tT a b c) (6 - a) 0 0 := by
    show rmaxT _ (6 - a) (6 - b) (6 - c) = _
    rw [show 6 - b = 0 by omega, show 6 - c = 0 by omega]
  have e3 : lbV a (b + 1) c = 5 * lbV a b c := by
    show 7 ^ (a - 6) * 5 ^ (b + 1 - 6) * 3 ^ (c - 6) = 5 * (7 ^ (a - 6) * 5 ^ (b - 6) * 3 ^ (c - 6))
    rw [show b + 1 - 6 = (b - 6) + 1 by omega, pow_succ]
    ring
  have hT : tT a (b + 1) c * (b + 1) = tT a b c * (b + 1 + 1) := by
    show (a + 1) * (b + 1 + 1) * (c + 1) * (b + 1) = (a + 1) * (b + 1) * (c + 1) * (b + 1 + 1)
    ring
  rw [e1, e3]
  rw [e2] at h
  exact le_trans (rmaxT_step hT (by omega) (by omega) (by omega))
    (le_trans (Nat.mul_le_mul_left 3 h) (Nat.mul_le_mul_right _ (by norm_num)))

theorem lbF_a {a b c : ℕ} (ha : 40 ≤ a) (hab : a < b) (hbc : b ≤ c) (h : rmax a b c ≤ lbV a b c) :
    rmax (a + 1) b c ≤ lbV (a + 1) b c := by
  have e1 : rmax (a + 1) b c = rmaxT (tT (a + 1) b c) 0 0 0 := by
    show rmaxT _ (6 - (a + 1)) (6 - b) (6 - c) = _
    rw [show 6 - (a + 1) = 0 by omega, show 6 - b = 0 by omega, show 6 - c = 0 by omega]
  have e2 : rmax a b c = rmaxT (tT a b c) 0 0 0 := by
    show rmaxT _ (6 - a) (6 - b) (6 - c) = _
    rw [show 6 - a = 0 by omega, show 6 - b = 0 by omega, show 6 - c = 0 by omega]
  have e3 : lbV (a + 1) b c = 7 * lbV a b c := by
    show 7 ^ (a + 1 - 6) * 5 ^ (b - 6) * 3 ^ (c - 6) = 7 * (7 ^ (a - 6) * 5 ^ (b - 6) * 3 ^ (c - 6))
    rw [show a + 1 - 6 = (a - 6) + 1 by omega, pow_succ]
    ring
  have hT : tT (a + 1) b c * (a + 1) = tT a b c * (a + 1 + 1) := by
    show (a + 1 + 1) * (b + 1) * (c + 1) * (a + 1) = (a + 1) * (b + 1) * (c + 1) * (a + 1 + 1)
    ring
  rw [e1, e3]
  rw [e2] at h
  exact le_trans (rmaxT_step hT (by omega) (by omega) (by omega))
    (le_trans (Nat.mul_le_mul_left 3 h) (Nat.mul_le_mul_right _ (by norm_num)))

theorem lbF_upc {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 40 ≤ c) (h : rmax a b c ≤ lbV a b c) :
    ∀ z, c ≤ z → rmax a b z ≤ lbV a b z := by
  intro z hz
  induction z, hz using Nat.le_induction with
  | base => exact h
  | succ z hz ih => exact lbF_c ha hb (by omega) ih

theorem lbF_upb {a b z : ℕ} (ha : 2 ≤ a) (hb : 40 ≤ b) (h : rmax a b z ≤ lbV a b z) :
    ∀ y, b ≤ y → y ≤ z → rmax a y z ≤ lbV a y z := by
  intro y hy
  induction y, hy using Nat.le_induction with
  | base => intro _; exact h
  | succ y hy ih => intro hyz; exact lbF_b ha (by omega) (by omega) (ih (by omega))

theorem lbF_upa {a y z : ℕ} (ha : 40 ≤ a) (hyz : y ≤ z) (h : rmax a y z ≤ lbV a y z) :
    ∀ x, a ≤ x → x ≤ y → rmax x y z ≤ lbV x y z := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => intro _; exact h
  | succ x hx ih => intro hxy; exact lbF_a (by omega) (by omega) hyz (ih (by omega))

/-! ## The walk -/

/-- `(a, b, c)` is the triple `s`. -/
def eq3 (a b c : ℕ) (s : ℕ × ℕ × ℕ) : Bool := Nat.beq s.1 a && Nat.beq s.2.1 b && Nat.beq s.2.2 c

/-- `(a, b, c)` is an order of `u`. -/
def memP (a b c : ℕ) (u : ℕ × ℕ × ℕ) : Bool := anyL (eq3 a b c) (perms3 u)

theorem memP_sound {a b c : ℕ} {u : ℕ × ℕ × ℕ} (h : memP a b c u = true) : (a, b, c) ∈ perms3 u := by
  obtain ⟨s, hs, he⟩ := anyL_sound _ h
  obtain ⟨s1, s2, s3⟩ := s
  simp only [eq3, Bool.and_eq_true, Nat.beq_eq] at he
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
  exact hs

/-- `(a, b, c) ≤ E` in lex order. -/
def lexB (a b c : ℕ) (E : ℕ × ℕ × ℕ) : Bool :=
  Nat.blt a E.1 || (Nat.beq a E.1 && (Nat.blt b E.2.1 || (Nat.beq b E.2.1 && Nat.ble c E.2.2)))

/-- `(a, b, c) ≤ (x, y, z)` in lex order. -/
def LexLE (a b c x y z : ℕ) : Prop := a < x ∨ (a = x ∧ (b < y ∨ (b = y ∧ c ≤ z)))

theorem lexB_iff (a b c : ℕ) (E : ℕ × ℕ × ℕ) : lexB a b c E = true ↔ LexLE a b c E.1 E.2.1 E.2.2 := by
  simp only [lexB, LexLE, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq]

/-- Lists of triples. -/
abbrev TL := List (ℕ × ℕ × ℕ)

/-- One step of the walk at `(a, b, c)` with the survivors `L` still to meet; `go` continues. -/
def stepF (E : ℕ × ℕ × ℕ) (go : ℕ → ℕ → ℕ → TL → Bool) (a b c : ℕ) (L : TL) : Bool :=
  !(lexB a b c E) || wl (rmax a b c) (fun R =>
    cond (Nat.ble 40 c && Nat.ble R (lbV a b c))
      (cond (Nat.blt b c) (wl (b + 1) (fun b' => go a b' b' L))
        (!(Nat.blt a b) || wl (a + 1) (fun a' => go a' a' a' L)))
      (wl (c + 1) (fun c' => List.casesOn (motive := fun _ => Bool) L (killR a b c R && go a b c' L)
        (fun u L' => cond (memP a b c u) (go a b c' L') (killR a b c R && go a b c' L)))))

/-- The walk with `n` steps of fuel. -/
def walkF (E : ℕ × ℕ × ℕ) (n : ℕ) : ℕ → ℕ → ℕ → TL → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → TL → Bool) (fun _ _ _ _ => false) (fun _ go => stepF E go) n

/-- Every sorted triple from `(a, b, c)` to `E` in lex order is dead. -/
def DeadFrom (E : ℕ × ℕ × ℕ) (a b c : ℕ) : Prop :=
  ∀ x y z, x ≤ y → y ≤ z → LexLE a b c x y z → LexLE x y z E.1 E.2.1 E.2.2 → Dead3 x y z

theorem walkF_sound (E : ℕ × ℕ × ℕ) (n : ℕ) : ∀ a b c (L : TL), walkF E n a b c L = true →
    (∀ u ∈ L, DeadT u) → 2 ≤ a → a ≤ b → b ≤ c → DeadFrom E a b c := by
  induction n with
  | zero => intro a b c L h; exact absurd h Bool.false_ne_true
  | succ n ih =>
    intro a b c L h hL ha hab hbc x y z hxy hyz hl hE
    have h2 : stepF E (walkF E n) a b c L = true := h
    unfold stepF at h2
    cases hlx : lexB a b c E
    · exfalso
      have hle : LexLE a b c E.1 E.2.1 E.2.2 := by unfold LexLE at hl hE ⊢; omega
      rw [← lexB_iff, hlx] at hle
      exact Bool.false_ne_true hle
    rw [hlx, Bool.not_true, Bool.false_or] at h2
    simp only [wl_eq] at h2
    cases hs : (Nat.ble 40 c && Nat.ble (rmax a b c) (lbV a b c))
    · rw [hs, cond_false] at h2
      have hnext : ∀ L' : TL, walkF E n a b (c + 1) L' = true → (∀ u ∈ L', DeadT u) → Dead3 a b c →
          Dead3 x y z := by
        intro L' hw hL' hd
        by_cases he : x = a ∧ y = b ∧ z = c
        · obtain ⟨rfl, rfl, rfl⟩ := he
          exact hd
        · exact ih a b (c + 1) L' hw hL' ha hab (by omega) x y z hxy hyz
            (by unfold LexLE at hl ⊢; omega) hE
      cases L with
      | nil =>
        have h3 : (killR a b c (rmax a b c) && walkF E n a b (c + 1) []) = true := h2
        rw [Bool.and_eq_true] at h3
        exact hnext [] h3.2 hL (killR_sound hab hbc h3.1)
      | cons u L' =>
        have h3 : cond (memP a b c u) (walkF E n a b (c + 1) L')
            (killR a b c (rmax a b c) && walkF E n a b (c + 1) (u :: L')) = true := h2
        cases hm : memP a b c u
        · rw [hm, cond_false, Bool.and_eq_true] at h3
          exact hnext (u :: L') h3.2 hL (killR_sound hab hbc h3.1)
        · rw [hm, cond_true] at h3
          exact hnext L' h3 (fun v hv => hL v (List.mem_cons.2 (Or.inr hv)))
            (fun p q r T H t => hL u (List.mem_cons.2 (Or.inl rfl)) p q r a b c T H t (memP_sound hm))
    · rw [hs, cond_true] at h2
      rw [Bool.and_eq_true] at hs
      have hc40 : 40 ≤ c := Nat.le_of_ble_eq_true hs.1
      have hlb : rmax a b c ≤ lbV a b c := Nat.le_of_ble_eq_true hs.2
      cases hb : Nat.blt b c
      · have hcb : c < b + 1 := lt_of_ble_false hb
        rw [hb, cond_false] at h2
        have hrow : ∀ y' z', b ≤ y' → y' ≤ z' → Dead3 a y' z' := by
          intro y' z' h1 h1'
          have k1 := lbF_upc (by omega) (by omega) hc40 hlb z' (by omega)
          have k2 := lbF_upb (by omega) (by omega) k1 y' h1 h1'
          exact lbF_dead (by omega) h1' k2
        cases hab2 : Nat.blt a b
        · have hba : b < a + 1 := lt_of_ble_false hab2
          have hxa : a ≤ x := by unfold LexLE at hl; omega
          have k1 := lbF_upc (by omega) (by omega) hc40 hlb z (by omega)
          have k2 := lbF_upb (by omega) (by omega) k1 y (by omega) hyz
          have k3 := lbF_upa (by omega) hyz k2 x hxa hxy
          exact lbF_dead hxy hyz k3
        · rw [hab2, Bool.not_true, Bool.false_or] at h2
          by_cases hxa : x = a
          · subst hxa
            exact hrow y z (by unfold LexLE at hl; omega) hyz
          · exact ih (a + 1) (a + 1) (a + 1) L h2 hL (by omega) le_rfl le_rfl x y z hxy hyz
              (by unfold LexLE at hl ⊢; omega) hE
      · have hbc2 : b + 1 ≤ c := Nat.le_of_ble_eq_true hb
        rw [hb, cond_true] at h2
        by_cases hxy' : x = a ∧ y = b
        · obtain ⟨rfl, rfl⟩ := hxy'
          have k1 := lbF_upc (by omega) (by omega) hc40 hlb z (by unfold LexLE at hl; omega)
          exact lbF_dead hab hyz k1
        · exact ih a (b + 1) (b + 1) L h2 hL ha (by omega) le_rfl x y z hxy hyz
            (by unfold LexLE at hl ⊢; omega) hE

/-- Two walks, the second from the triple after the first's end, cover the union. -/
theorem deadFrom_glue {E : ℕ × ℕ × ℕ} {a b c a' b' c' : ℕ} (h1 : DeadFrom (a', b', c') a b c)
    (h2 : DeadFrom E a' b' (c' + 1)) : DeadFrom E a b c := by
  intro x y z hxy hyz hl hE
  by_cases h : LexLE x y z a' b' c'
  · exact h1 x y z hxy hyz hl h
  · exact h2 x y z hxy hyz (by unfold LexLE at h ⊢; omega) hE

/-- A walk over the survivors of a list from position `k` on. -/
theorem chunk_dead {E : ℕ × ℕ × ℕ} {n a b c k : ℕ} {L : TL} (hL : ∀ u ∈ L, DeadT u)
    (hw : walkF E n a b c (List.drop k L) = true) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    DeadFrom E a b c :=
  walkF_sound E n a b c _ hw (fun u hu => hL u (List.mem_of_mem_drop hu)) ha hab hbc

end

end OreH3

namespace OreH3

def d2_0 : HL :=
  [[(25,4,7,0,1,33,0),(25,4,7,0,2,33,0),(25,4,7,1,0,78,0),(25,4,7,1,2,78,1),(7,4,25,2,1,1039,1),(25,4,7,2,1,1039,1)],
   [(26,4,7,0,1,28,0),(26,4,7,0,2,28,0),(26,4,7,1,0,64,0),(26,4,7,1,2,64,1),(7,4,26,2,1,1079,1),(26,4,7,2,1,1079,1)]]

def d2_1 : PL :=
  [(27,4,7,996)]

def d2_2 : HL :=
  [[(28,4,7,0,1,21,0),(28,4,7,0,2,21,0),(28,4,7,1,0,45,0),(28,4,7,1,2,45,1),(7,4,28,2,1,1159,1),(28,4,7,2,1,750,1)]]

def d2_3 : PL :=
  [(30,4,7,455),(31,4,7,365),(32,4,7,297),(33,4,7,246),(34,4,7,206),(36,4,7,149),(37,4,7,129),(38,4,7,113),
   (40,4,7,88),(42,4,7,70),(44,4,7,57),(45,4,7,52),(46,4,7,47),(48,4,7,40),(49,4,7,37),(50,4,7,34),(52,4,7,30),
   (54,4,7,26),(56,4,7,23),(57,4,7,22),(58,4,7,21),(60,4,7,19),(61,4,7,18),(62,4,7,17),(64,4,7,16),(66,4,7,14),
   (68,4,7,13),(70,4,7,12),(72,4,7,11),(73,4,7,11),(74,4,7,11),(76,4,7,10),(78,4,7,9),(80,4,7,9),(81,4,7,9),
   (82,4,7,8),(84,4,7,8),(85,4,7,8),(86,4,7,8),(88,4,7,7),(90,4,7,7),(92,4,7,7),(93,4,7,6),(94,4,7,6),(96,4,7,6),
   (100,4,7,6),(102,4,7,5),(105,4,7,5),(106,4,7,5),(108,4,7,5),(110,4,7,5),(112,4,7,5),(114,4,7,4),(118,4,7,4),
   (120,4,7,4),(122,4,7,4),(124,4,7,4),(126,4,7,4),(128,4,7,4),(130,4,7,4),(132,4,7,3),(136,4,7,3),(138,4,7,3),
   (140,4,7,3),(142,4,7,3),(144,4,7,3),(148,4,7,3),(150,4,7,3),(154,4,7,3),(156,4,7,3),(158,4,7,3),(160,4,7,3),
   (162,4,7,3),(166,4,7,3),(7,4,168,16)]

def d2_4 : HL :=
  [[(4,8,8,1,2,404,1),(4,8,8,2,1,404,1),(8,4,8,1,2,404,1),(8,4,8,2,1,404,1)],
   [(4,8,9,1,2,449,1),(4,8,9,2,1,449,1),(8,4,9,1,2,449,1),(9,4,8,1,2,449,1),(8,4,9,2,1,449,1),(9,4,8,2,1,449,1)],
   [(4,8,10,1,2,494,1),(4,8,10,2,1,494,1),(8,4,10,1,2,494,1),(10,4,8,1,2,494,1),(8,4,10,2,1,494,1),(10,4,8,2,1,494,1)],
   [(4,8,11,1,2,539,1),(4,8,11,2,1,539,1),(8,4,11,1,2,539,1),(11,4,8,1,2,539,1),(8,4,11,2,1,539,1),(11,4,8,2,1,539,1)]]

def d2_5 : HL :=
  [[(4,8,12,1,2,584,1),(4,8,12,2,1,584,1),(8,4,12,1,2,584,1),(12,4,8,1,2,584,1),(8,4,12,2,1,584,1),(12,4,8,2,1,584,1)],
   [(4,8,13,1,2,629,1),(4,8,13,2,1,629,1),(8,4,13,1,2,629,1),(13,4,8,1,2,629,1),(8,4,13,2,1,629,1),(13,4,8,2,1,629,1)],
   [(4,8,14,1,2,674,1),(4,8,14,2,1,674,1),(8,4,14,1,2,674,1),(14,4,8,1,2,674,1),(8,4,14,2,1,674,1),(14,4,8,2,1,674,1)],
   [(15,4,8,0,1,1072,0),(15,4,8,0,2,1072,0),(8,4,15,1,2,719,1),(15,4,8,1,2,719,1),(8,4,15,2,1,719,1),(15,4,8,2,1,719,1)]]

def d2_6 : HL :=
  [[(16,4,8,0,1,563,0),(16,4,8,0,2,563,0),(8,4,16,1,2,764,1),(16,4,8,1,2,764,1),(8,4,16,2,1,764,1),(16,4,8,2,1,764,1)],
   [(17,4,8,0,1,332,0),(17,4,8,0,2,332,0),(17,4,8,1,0,1369,0),(17,4,8,1,2,809,1),(8,4,17,2,1,809,1),(17,4,8,2,1,809,1)],
   [(18,4,8,0,1,213,0),(18,4,8,0,2,213,0),(18,4,8,1,0,788,0),(18,4,8,1,2,788,1),(8,4,18,2,1,854,1),(18,4,8,2,1,854,1)],
   [(19,4,8,0,1,146,0),(19,4,8,0,2,146,0),(19,4,8,1,0,493,0),(19,4,8,1,2,493,1),(8,4,19,2,1,899,1),(19,4,8,2,1,899,1)]]

def d2_7 : HL :=
  [[(20,4,8,0,1,105,0),(20,4,8,0,2,105,0),(20,4,8,1,0,328,0),(20,4,8,1,2,328,1),(8,4,20,2,1,944,1),(20,4,8,2,1,944,1)],
   [(21,4,8,0,1,79,0),(21,4,8,0,2,79,0),(21,4,8,1,0,231,0),(21,4,8,1,2,231,1),(8,4,21,2,1,989,1),(21,4,8,2,1,989,1)],
   [(22,4,8,0,1,62,0),(22,4,8,0,2,62,0),(22,4,8,1,0,169,0),(22,4,8,1,2,169,1),(8,4,22,2,1,1034,1),(22,4,8,2,1,1034,1)],
   [(24,4,8,0,1,40,0),(24,4,8,0,2,40,0),(24,4,8,1,0,100,0),(24,4,8,1,2,100,1),(8,4,24,2,1,1124,1),(24,4,8,2,1,1124,1)]]

def d2_8 : HL :=
  [[(25,4,8,0,1,34,0),(25,4,8,0,2,34,0),(25,4,8,1,0,80,0),(25,4,8,1,2,80,1),(25,4,8,2,0,2088,0),(25,4,8,2,1,1169,1)],
   [(26,4,8,0,1,29,0),(26,4,8,0,2,29,0),(26,4,8,1,0,66,0),(26,4,8,1,2,66,1),(8,4,26,2,1,1214,1),(26,4,8,2,1,1214,1)]]

def d2_9 : PL :=
  [(27,4,8,1078)]

def d2_10 : HL :=
  [[(28,4,8,0,1,22,0),(28,4,8,0,2,22,0),(28,4,8,1,0,46,0),(28,4,8,1,2,46,1),(28,4,8,2,0,809,0),(28,4,8,2,1,809,1)]]

def d2_11 : PL :=
  [(30,4,8,488),(31,4,8,390),(32,4,8,317),(33,4,8,261),(34,4,8,218),(36,4,8,158),(37,4,8,136),(38,4,8,119),
   (40,4,8,92),(42,4,8,73),(44,4,8,60),(45,4,8,54),(46,4,8,50),(48,4,8,42),(49,4,8,39),(50,4,8,36),(52,4,8,31),
   (54,4,8,27),(56,4,8,24),(57,4,8,23),(58,4,8,22),(60,4,8,19),(61,4,8,18),(62,4,8,18),(64,4,8,16),(66,4,8,15),
   (68,4,8,14),(70,4,8,13),(72,4,8,12),(73,4,8,11),(74,4,8,11),(76,4,8,10),(78,4,8,10),(80,4,8,9),(81,4,8,9),
   (82,4,8,9),(84,4,8,8),(85,4,8,8),(86,4,8,8),(88,4,8,7),(90,4,8,7),(92,4,8,7),(93,4,8,7),(94,4,8,6),(96,4,8,6),
   (100,4,8,6),(102,4,8,5),(105,4,8,5),(106,4,8,5),(108,4,8,5),(110,4,8,5),(112,4,8,5),(114,4,8,4),(118,4,8,4),
   (120,4,8,4),(122,4,8,4),(124,4,8,4),(126,4,8,4),(128,4,8,4),(130,4,8,4),(132,4,8,4),(136,4,8,3),(138,4,8,3),
   (140,4,8,3),(142,4,8,3),(144,4,8,3),(148,4,8,3),(150,4,8,3),(154,4,8,3),(156,4,8,3),(158,4,8,3),(160,4,8,3),
   (162,4,8,3),(166,4,8,3),(168,4,8,3)]

def d2_12 : HL :=
  [[(4,9,9,1,2,499,1),(4,9,9,2,1,499,1),(9,4,9,1,2,499,1),(9,4,9,2,1,499,1)],
   [(4,9,10,1,2,549,1),(4,9,10,2,1,549,1),(9,4,10,1,2,549,1),(10,4,9,1,2,549,1),(9,4,10,2,1,549,1),(10,4,9,2,1,549,1)],
   [(4,9,11,1,2,599,1),(4,9,11,2,1,599,1),(9,4,11,1,2,599,1),(11,4,9,1,2,599,1),(9,4,11,2,1,599,1),(11,4,9,2,1,599,1)],
   [(4,9,12,1,2,649,1),(4,9,12,2,1,649,1),(9,4,12,1,2,649,1),(12,4,9,1,2,649,1),(9,4,12,2,1,649,1),(12,4,9,2,1,649,1)]]

def d2_13 : HL :=
  [[(4,9,13,1,2,699,1),(4,9,13,2,1,699,1),(9,4,13,1,2,699,1),(13,4,9,1,2,699,1),(9,4,13,2,1,699,1),(13,4,9,2,1,699,1)],
   [(4,9,14,1,2,749,1),(4,9,14,2,1,749,1),(9,4,14,1,2,749,1),(14,4,9,1,2,749,1),(9,4,14,2,1,749,1),(14,4,9,2,1,749,1)],
   [(15,4,9,0,1,889,0),(15,4,9,0,2,889,0),(9,4,15,1,2,799,1),(15,4,9,1,2,799,1),(9,4,15,2,1,799,1),(15,4,9,2,1,799,1)],
   [(16,4,9,0,1,476,0),(16,4,9,0,2,476,0),(9,4,16,1,2,849,1),(16,4,9,1,2,849,1),(9,4,16,2,1,849,1),(16,4,9,2,1,849,1)]]

def d2_14 : HL :=
  [[(17,4,9,0,1,284,0),(17,4,9,0,2,284,0),(9,4,17,1,2,899,1),(17,4,9,1,2,899,1),(9,4,17,2,1,899,1),(17,4,9,2,1,899,1)],
   [(18,4,9,0,1,185,0),(18,4,9,0,2,185,0),(9,4,18,1,2,949,1),(18,4,9,1,2,697,1),(9,4,18,2,1,949,1),(18,4,9,2,1,949,1)],
   [(19,4,9,0,1,128,0),(19,4,9,0,2,128,0),(19,4,9,1,0,440,0),(19,4,9,1,2,440,1),(9,4,19,2,1,999,1),(19,4,9,2,1,999,1)],
   [(20,4,9,0,1,93,0),(20,4,9,0,2,93,0),(20,4,9,1,0,296,0),(20,4,9,1,2,296,1),(9,4,20,2,1,1049,1),(20,4,9,2,1,1049,1)]]

def d2_15 : HL :=
  [[(21,4,9,0,1,71,0),(21,4,9,0,2,71,0),(21,4,9,1,0,209,0),(21,4,9,1,2,209,1),(9,4,21,2,1,1099,1),(21,4,9,2,1,1099,1)],
   [(22,4,9,0,1,55,0),(22,4,9,0,2,55,0),(22,4,9,1,0,154,0),(22,4,9,1,2,154,1),(9,4,22,2,1,1149,1),(22,4,9,2,1,1149,1)],
   [(24,4,9,0,1,37,0),(24,4,9,0,2,37,0),(24,4,9,1,0,93,0),(24,4,9,1,2,93,1),(9,4,24,2,1,1249,1),(24,4,9,2,1,1249,1)],
   [(25,4,9,0,1,31,0),(25,4,9,0,2,31,0),(25,4,9,1,0,74,0),(25,4,9,1,2,74,1),(9,4,25,2,1,1299,1),(25,4,9,2,1,1299,1)]]

def d2_16 : HL :=
  [[(26,4,9,0,1,26,0),(26,4,9,0,2,26,0),(26,4,9,1,0,61,0),(26,4,9,1,2,61,1),(9,4,26,2,1,1349,1),(26,4,9,2,1,1349,1)]]

def d2_17 : PL :=
  [(27,4,9,1046)]

def d2_18 : HL :=
  [[(28,4,9,0,1,20,0),(28,4,9,0,2,20,0),(28,4,9,1,0,43,0),(28,4,9,1,2,43,1),(9,4,28,2,1,1449,1),(28,4,9,2,1,786,1)]]

def d2_19 : PL :=
  [(30,4,9,475),(31,4,9,380),(32,4,9,309),(33,4,9,255),(34,4,9,214),(36,4,9,155),(37,4,9,133),(38,4,9,116),
   (40,4,9,90),(42,4,9,72),(44,4,9,59),(45,4,9,53),(46,4,9,49),(48,4,9,41),(49,4,9,38),(50,4,9,35),(52,4,9,31),
   (54,4,9,27),(56,4,9,24),(57,4,9,22),(58,4,9,21),(60,4,9,19),(61,4,9,18),(62,4,9,17),(64,4,9,16),(66,4,9,15),
   (68,4,9,13),(70,4,9,12),(72,4,9,12),(73,4,9,11),(74,4,9,11),(76,4,9,10),(78,4,9,9),(80,4,9,9),(81,4,9,9),
   (82,4,9,8),(84,4,9,8),(85,4,9,8),(86,4,9,8),(88,4,9,7),(90,4,9,7),(92,4,9,7),(93,4,9,6),(94,4,9,6),(96,4,9,6),
   (100,4,9,6),(102,4,9,5),(105,4,9,5),(106,4,9,5),(108,4,9,5),(110,4,9,5),(112,4,9,5),(114,4,9,4),(118,4,9,4),
   (120,4,9,4),(122,4,9,4),(124,4,9,4),(126,4,9,4),(128,4,9,4),(130,4,9,4),(132,4,9,4),(136,4,9,3),(138,4,9,3),
   (140,4,9,3),(142,4,9,3),(144,4,9,3),(148,4,9,3),(150,4,9,3),(154,4,9,3),(156,4,9,3),(158,4,9,3),(160,4,9,3),
   (162,4,9,3),(166,4,9,3),(9,4,168,10)]

def d2_20 : HL :=
  [[(4,10,10,1,2,604,1),(4,10,10,2,1,604,1),(10,4,10,1,2,604,1),(10,4,10,2,1,604,1)],
   [(4,10,11,1,2,659,1),(4,10,11,2,1,659,1),(10,4,11,1,2,659,1),(11,4,10,1,2,659,1),(10,4,11,2,1,659,1),(11,4,10,2,1,659,1)],
   [(4,10,12,1,2,714,1),(4,10,12,2,1,714,1),(10,4,12,1,2,714,1),(12,4,10,1,2,714,1),(10,4,12,2,1,714,1),(12,4,10,2,1,714,1)],
   [(4,10,13,1,2,769,1),(4,10,13,2,1,769,1),(10,4,13,1,2,769,1),(13,4,10,1,2,769,1),(10,4,13,2,1,769,1),(13,4,10,2,1,769,1)]]

def d2_21 : HL :=
  [[(4,10,14,1,2,824,1),(4,10,14,2,1,824,1),(10,4,14,1,2,824,1),(14,4,10,1,2,824,1),(10,4,14,2,1,824,1),(14,4,10,2,1,824,1)],
   [(15,4,10,0,1,1026,0),(15,4,10,0,2,1026,0),(10,4,15,1,2,879,1),(15,4,10,1,2,879,1),(10,4,15,2,1,879,1),(15,4,10,2,1,879,1)],
   [(16,4,10,0,1,541,0),(16,4,10,0,2,541,0),(10,4,16,1,2,934,1),(16,4,10,1,2,934,1),(10,4,16,2,1,934,1),(16,4,10,2,1,934,1)],
   [(17,4,10,0,1,320,0),(17,4,10,0,2,320,0),(17,4,10,1,0,1371,0),(17,4,10,1,2,989,1),(10,4,17,2,1,989,1),(17,4,10,2,1,989,1)]]

def d2_22 : HL :=
  [[(18,4,10,0,1,206,0),(18,4,10,0,2,206,0),(18,4,10,1,0,789,0),(18,4,10,1,2,789,1),(10,4,18,2,1,1044,1),(18,4,10,2,1,1044,1)],
   [(19,4,10,0,1,141,0),(19,4,10,0,2,141,0),(19,4,10,1,0,493,0),(19,4,10,1,2,493,1),(10,4,19,2,1,1099,1),(19,4,10,2,1,1099,1)],
   [(20,4,10,0,1,102,0),(20,4,10,0,2,102,0),(20,4,10,1,0,329,0),(20,4,10,1,2,329,1),(10,4,20,2,1,1154,1),(20,4,10,2,1,1154,1)],
   [(21,4,10,0,1,77,0),(21,4,10,0,2,77,0),(21,4,10,1,0,231,0),(21,4,10,1,2,231,1),(10,4,21,2,1,1209,1),(21,4,10,2,1,1209,1)]]

def d2_23 : HL :=
  [[(22,4,10,0,1,60,0),(22,4,10,0,2,60,0),(22,4,10,1,0,169,0),(22,4,10,1,2,169,1),(10,4,22,2,1,1264,1),(22,4,10,2,1,1264,1)],
   [(24,4,10,0,1,40,0),(24,4,10,0,2,40,0),(24,4,10,1,0,100,0),(24,4,10,1,2,100,1),(10,4,24,2,1,1374,1),(24,4,10,2,1,1374,1)],
   [(25,4,10,0,1,33,0),(25,4,10,0,2,33,0),(25,4,10,1,0,81,0),(25,4,10,1,2,81,1),(25,4,10,2,0,2273,0),(25,4,10,2,1,1429,1)],
   [(26,4,10,0,1,28,0),(26,4,10,0,2,28,0),(26,4,10,1,0,66,0),(26,4,10,1,2,66,1),(10,4,26,2,1,1484,1),(26,4,10,2,1,1484,1)]]

def d2_24 : PL :=
  [(27,4,10,1164)]

def d2_25 : HL :=
  [[(28,4,10,0,1,21,0),(28,4,10,0,2,21,0),(28,4,10,1,0,47,0),(28,4,10,1,2,47,1),(28,4,10,2,0,870,0),(28,4,10,2,1,870,1)]]

def d2_26 : PL :=
  [(30,4,10,522),(31,4,10,416),(32,4,10,337),(33,4,10,278),(34,4,10,231),(36,4,10,167),(37,4,10,144),
   (38,4,10,125),(40,4,10,96),(42,4,10,77),(44,4,10,62),(45,4,10,57),(46,4,10,52),(48,4,10,43),(49,4,10,40),
   (50,4,10,37),(52,4,10,32),(54,4,10,28),(56,4,10,25),(57,4,10,24),(58,4,10,22),(60,4,10,20),(61,4,10,19),
   (62,4,10,18),(64,4,10,16),(66,4,10,15),(68,4,10,14),(70,4,10,13),(72,4,10,12),(73,4,10,12),(74,4,10,11),
   (76,4,10,10),(78,4,10,10),(80,4,10,9),(81,4,10,9),(82,4,10,9),(84,4,10,8),(85,4,10,8),(86,4,10,8),(88,4,10,7),
   (90,4,10,7),(92,4,10,7),(93,4,10,7),(94,4,10,7),(96,4,10,6),(100,4,10,6),(102,4,10,6),(105,4,10,5),
   (106,4,10,5),(108,4,10,5),(110,4,10,5),(112,4,10,5),(114,4,10,5),(118,4,10,4),(120,4,10,4),(122,4,10,4),
   (124,4,10,4),(126,4,10,4),(128,4,10,4),(130,4,10,4),(132,4,10,4),(136,4,10,3),(138,4,10,3),(140,4,10,3),
   (142,4,10,3),(144,4,10,3),(148,4,10,3),(150,4,10,3),(154,4,10,3),(156,4,10,3),(158,4,10,3),(160,4,10,3),
   (162,4,10,3),(166,4,10,3),(168,4,10,3)]

def d2_27 : HL :=
  [[(4,11,11,1,2,719,1),(4,11,11,2,1,719,1),(11,4,11,1,2,719,1),(11,4,11,2,1,719,1)],
   [(4,11,12,1,2,779,1),(4,11,12,2,1,779,1),(11,4,12,1,2,779,1),(12,4,11,1,2,779,1),(11,4,12,2,1,779,1),(12,4,11,2,1,779,1)],
   [(4,11,13,1,2,839,1),(4,11,13,2,1,839,1),(11,4,13,1,2,839,1),(13,4,11,1,2,839,1),(11,4,13,2,1,839,1),(13,4,11,2,1,839,1)],
   [(4,11,14,1,2,899,1),(4,11,14,2,1,899,1),(11,4,14,1,2,899,1),(14,4,11,1,2,899,1),(11,4,14,2,1,899,1),(14,4,11,2,1,899,1)]]

def d2_28 : HL :=
  [[(15,4,11,0,1,746,0),(15,4,11,0,2,746,0),(11,4,15,1,2,959,1),(15,4,11,1,2,959,1),(11,4,15,2,1,959,1),(15,4,11,2,1,959,1)],
   [(16,4,11,0,1,406,0),(16,4,11,0,2,406,0),(11,4,16,1,2,1019,1),(16,4,11,1,2,1019,1),(11,4,16,2,1,1019,1),(16,4,11,2,1,1019,1)],
   [(17,4,11,0,1,246,0),(17,4,11,0,2,246,0),(11,4,17,1,2,1079,1),(17,4,11,1,2,1073,1),(11,4,17,2,1,1079,1),(17,4,11,2,1,1079,1)],
   [(18,4,11,0,1,162,0),(18,4,11,0,2,162,0),(11,4,18,1,2,1139,1),(18,4,11,1,2,630,1),(11,4,18,2,1,1139,1),(18,4,11,2,1,1139,1)]]

def d2_29 : HL :=
  [[(19,4,11,0,1,113,0),(19,4,11,0,2,113,0),(19,4,11,1,0,401,0),(19,4,11,1,2,401,1),(11,4,19,2,1,1199,1),(19,4,11,2,1,1199,1)],
   [(20,4,11,0,1,83,0),(20,4,11,0,2,83,0),(20,4,11,1,0,271,0),(20,4,11,1,2,271,1),(11,4,20,2,1,1259,1),(20,4,11,2,1,1259,1)],
   [(21,4,11,0,1,64,0),(21,4,11,0,2,64,0),(21,4,11,1,0,193,0),(21,4,11,1,2,193,1),(11,4,21,2,1,1319,1),(21,4,11,2,1,1319,1)],
   [(22,4,11,0,1,50,0),(22,4,11,0,2,50,0),(22,4,11,1,0,143,0),(22,4,11,1,2,143,1),(11,4,22,2,1,1379,1),(22,4,11,2,1,1379,1)]]

def d2_30 : HL :=
  [[(24,4,11,0,1,34,0),(24,4,11,0,2,34,0),(24,4,11,1,0,86,0),(24,4,11,1,2,86,1),(11,4,24,2,1,1499,1),(24,4,11,2,1,1499,1)],
   [(25,4,11,0,1,28,0),(25,4,11,0,2,28,0),(25,4,11,1,0,70,0),(25,4,11,1,2,70,1),(11,4,25,2,1,1559,1),(25,4,11,2,1,1559,1)],
   [(26,4,11,0,1,24,0),(26,4,11,0,2,24,0),(26,4,11,1,0,58,0),(26,4,11,1,2,58,1),(11,4,26,2,1,1619,1),(26,4,11,2,1,1449,1)]]

def d2_31 : PL :=
  [(27,4,11,1058)]

def d2_32 : HL :=
  [[(28,4,11,0,1,19,0),(28,4,11,0,2,19,0),(28,4,11,1,0,41,0),(28,4,11,1,2,41,1),(11,4,28,2,1,1739,1),(28,4,11,2,1,795,1)]]

def d2_33 : PL :=
  [(30,4,11,480),(31,4,11,384),(32,4,11,312),(33,4,11,258),(34,4,11,215),(36,4,11,156),(37,4,11,135),
   (38,4,11,117),(40,4,11,91),(42,4,11,72),(44,4,11,59),(45,4,11,54),(46,4,11,49),(48,4,11,41),(49,4,11,38),
   (50,4,11,35),(52,4,11,31),(54,4,11,27),(56,4,11,24),(57,4,11,23),(58,4,11,21),(60,4,11,19),(61,4,11,18),
   (62,4,11,17),(64,4,11,16),(66,4,11,15),(68,4,11,13),(70,4,11,12),(72,4,11,12),(73,4,11,11),(74,4,11,11),
   (76,4,11,10),(78,4,11,10),(80,4,11,9),(81,4,11,9),(82,4,11,8),(84,4,11,8),(85,4,11,8),(86,4,11,8),(88,4,11,7),
   (90,4,11,7),(92,4,11,7),(93,4,11,6),(94,4,11,6),(96,4,11,6),(100,4,11,6),(102,4,11,5),(105,4,11,5),
   (106,4,11,5),(108,4,11,5),(110,4,11,5),(112,4,11,5),(114,4,11,4),(118,4,11,4),(120,4,11,4),(122,4,11,4),
   (124,4,11,4),(126,4,11,4),(128,4,11,4),(130,4,11,4),(132,4,11,4),(136,4,11,3),(138,4,11,3),(140,4,11,3),
   (142,4,11,3),(144,4,11,3),(148,4,11,3),(150,4,11,3),(154,4,11,3),(156,4,11,3),(158,4,11,3),(160,4,11,3),
   (162,4,11,3),(11,4,166,12),(11,4,168,8)]

def d2_34 : HL :=
  [[(4,12,12,1,2,844,1),(4,12,12,2,1,844,1),(12,4,12,1,2,844,1),(12,4,12,2,1,844,1)],
   [(4,12,13,1,2,909,1),(4,12,13,2,1,909,1),(12,4,13,1,2,909,1),(13,4,12,1,2,909,1),(12,4,13,2,1,909,1),(13,4,12,2,1,909,1)],
   [(4,12,14,1,2,974,1),(4,12,14,2,1,974,1),(12,4,14,1,2,974,1),(14,4,12,1,2,974,1),(12,4,14,2,1,974,1),(14,4,12,2,1,974,1)],
   [(15,4,12,0,1,950,0),(15,4,12,0,2,950,0),(12,4,15,1,2,1039,1),(15,4,12,1,2,1039,1),(12,4,15,2,1,1039,1),(15,4,12,2,1,1039,1)]]

def d2_35 : HL :=
  [[(16,4,12,0,1,505,0),(16,4,12,0,2,505,0),(12,4,16,1,2,1104,1),(16,4,12,1,2,1104,1),(12,4,16,2,1,1104,1),(16,4,12,2,1,1104,1)],
   [(17,4,12,0,1,300,0),(17,4,12,0,2,300,0),(17,4,12,1,0,1327,0),(17,4,12,1,2,1169,1),(12,4,17,2,1,1169,1),(17,4,12,2,1,1169,1)],
   [(18,4,12,0,1,194,0),(18,4,12,0,2,194,0),(18,4,12,1,0,765,0),(18,4,12,1,2,765,1),(12,4,18,2,1,1234,1),(18,4,12,2,1,1234,1)],
   [(19,4,12,0,1,134,0),(19,4,12,0,2,134,0),(19,4,12,1,0,479,0),(19,4,12,1,2,479,1),(12,4,19,2,1,1299,1),(19,4,12,2,1,1299,1)]]

def d2_36 : HL :=
  [[(20,4,12,0,1,97,0),(20,4,12,0,2,97,0),(20,4,12,1,0,320,0),(20,4,12,1,2,320,1),(12,4,20,2,1,1364,1),(20,4,12,2,1,1364,1)],
   [(21,4,12,0,1,74,0),(21,4,12,0,2,74,0),(21,4,12,1,0,225,0),(21,4,12,1,2,225,1),(12,4,21,2,1,1429,1),(21,4,12,2,1,1429,1)],
   [(22,4,12,0,1,58,0),(22,4,12,0,2,58,0),(22,4,12,1,0,166,0),(22,4,12,1,2,166,1),(12,4,22,2,1,1494,1),(22,4,12,2,1,1494,1)],
   [(24,4,12,0,1,38,0),(24,4,12,0,2,38,0),(24,4,12,1,0,99,0),(24,4,12,1,2,99,1),(12,4,24,2,1,1624,1),(24,4,12,2,1,1624,1)]]

def d2_37 : HL :=
  [[(25,4,12,0,1,32,0),(25,4,12,0,2,32,0),(25,4,12,1,0,79,0),(25,4,12,1,2,79,1),(25,4,12,2,0,2393,0),(25,4,12,2,1,1689,1)],
   [(26,4,12,0,1,27,0),(26,4,12,0,2,27,0),(26,4,12,1,0,65,0),(26,4,12,1,2,65,1),(26,4,12,2,0,1681,0),(26,4,12,2,1,1681,1)]]

def d2_38 : PL :=
  [(27,4,12,1220)]

def d2_39 : HL :=
  [[(28,4,12,0,1,21,0),(28,4,12,0,2,21,0),(28,4,12,1,0,46,0),(28,4,12,1,2,46,1),(28,4,12,2,0,910,0),(28,4,12,2,1,910,1)]]

def d2_40 : PL :=
  [(30,4,12,544),(31,4,12,433),(32,4,12,350),(33,4,12,288),(34,4,12,240),(36,4,12,172),(37,4,12,148),
   (38,4,12,129),(40,4,12,99),(42,4,12,79),(44,4,12,64),(45,4,12,58),(46,4,12,53),(48,4,12,44),(49,4,12,41),
   (50,4,12,38),(52,4,12,33),(54,4,12,29),(56,4,12,25),(57,4,12,24),(58,4,12,23),(60,4,12,20),(61,4,12,19),
   (62,4,12,18),(64,4,12,17),(66,4,12,15),(68,4,12,14),(70,4,12,13),(72,4,12,12),(73,4,12,12),(74,4,12,11),
   (76,4,12,11),(78,4,12,10),(80,4,12,9),(81,4,12,9),(82,4,12,9),(84,4,12,8),(85,4,12,8),(86,4,12,8),(88,4,12,8),
   (90,4,12,7),(92,4,12,7),(93,4,12,7),(94,4,12,7),(96,4,12,6),(100,4,12,6),(102,4,12,6),(105,4,12,5),
   (106,4,12,5),(108,4,12,5),(110,4,12,5),(112,4,12,5),(114,4,12,5),(118,4,12,4),(120,4,12,4),(122,4,12,4),
   (124,4,12,4),(126,4,12,4),(128,4,12,4),(130,4,12,4),(132,4,12,4),(136,4,12,3),(138,4,12,3),(140,4,12,3),
   (142,4,12,3),(144,4,12,3),(148,4,12,3),(150,4,12,3),(154,4,12,3),(156,4,12,3),(158,4,12,3),(160,4,12,3),
   (162,4,12,3),(166,4,12,3),(168,4,12,3)]

def d2_41 : HL :=
  [[(4,13,13,1,2,979,1),(4,13,13,2,1,979,1),(13,4,13,1,2,979,1),(13,4,13,2,1,979,1)],
   [(4,13,14,1,2,1049,1),(4,13,14,2,1,1049,1),(13,4,14,1,2,1049,1),(14,4,13,1,2,1049,1),(13,4,14,2,1,1049,1),(14,4,13,2,1,1049,1)],
   [(15,4,13,0,1,608,0),(15,4,13,0,2,608,0),(13,4,15,1,2,1119,1),(15,4,13,1,2,1119,1),(13,4,15,2,1,1119,1),(15,4,13,2,1,1119,1)],
   [(16,4,13,0,1,338,0),(16,4,13,0,2,338,0),(13,4,16,1,2,1189,1),(16,4,13,1,2,1189,1),(13,4,16,2,1,1189,1),(16,4,13,2,1,1189,1)]]

def d2_42 : HL :=
  [[(17,4,13,0,1,208,0),(17,4,13,0,2,208,0),(17,4,13,1,0,934,0),(17,4,13,1,2,934,1),(13,4,17,2,1,1259,1),(17,4,13,2,1,1259,1)],
   [(18,4,13,0,1,139,0),(18,4,13,0,2,139,0),(18,4,13,1,0,555,0),(18,4,13,1,2,555,1),(13,4,18,2,1,1329,1),(18,4,13,2,1,1329,1)],
   [(19,4,13,0,1,98,0),(19,4,13,0,2,98,0),(19,4,13,1,0,356,0),(19,4,13,1,2,356,1),(13,4,19,2,1,1399,1),(19,4,13,2,1,1399,1)],
   [(20,4,13,0,1,73,0),(20,4,13,0,2,73,0),(20,4,13,1,0,243,0),(20,4,13,1,2,243,1),(13,4,20,2,1,1469,1),(20,4,13,2,1,1469,1)]]

def d2_43 : HL :=
  [[(21,4,13,0,1,56,0),(21,4,13,0,2,56,0),(21,4,13,1,0,174,0),(21,4,13,1,2,174,1),(13,4,21,2,1,1539,1),(21,4,13,2,1,1539,1)],
   [(22,4,13,0,1,45,0),(22,4,13,0,2,45,0),(22,4,13,1,0,130,0),(22,4,13,1,2,130,1),(13,4,22,2,1,1609,1),(22,4,13,2,1,1609,1)],
   [(24,4,13,0,1,30,0),(24,4,13,0,2,30,0),(24,4,13,1,0,79,0),(24,4,13,1,2,79,1),(13,4,24,2,1,1749,1),(24,4,13,2,1,1749,1)],
   [(25,4,13,0,1,26,0),(25,4,13,0,2,26,0),(25,4,13,1,0,64,0),(25,4,13,1,2,64,1),(13,4,25,2,1,1819,1),(25,4,13,2,1,1819,1)]]

def d2_44 : HL :=
  [[(26,4,13,0,1,22,0),(26,4,13,0,2,22,0),(26,4,13,1,0,53,0),(26,4,13,1,2,53,1),(13,4,26,2,1,1889,1),(26,4,13,2,1,1428,1)]]

def d2_45 : PL :=
  [(27,4,13,1044)]

def d2_46 : HL :=
  [[(28,4,13,0,1,17,0),(28,4,13,0,2,17,0),(28,4,13,1,0,38,0),(28,4,13,1,2,38,1),(28,4,13,2,0,784,0),(28,4,13,2,1,784,1)]]

def d2_47 : PL :=
  [(30,4,13,474),(31,4,13,380),(32,4,13,309),(33,4,13,255),(34,4,13,213),(36,4,13,154),(37,4,13,133),
   (38,4,13,116),(40,4,13,90),(42,4,13,72),(44,4,13,59),(45,4,13,53),(46,4,13,49),(48,4,13,41),(49,4,13,38),
   (50,4,13,35),(52,4,13,31),(54,4,13,27),(56,4,13,24),(57,4,13,22),(58,4,13,21),(60,4,13,19),(61,4,13,18),
   (62,4,13,17),(64,4,13,16),(66,4,13,15),(68,4,13,13),(70,4,13,12),(72,4,13,12),(73,4,13,11),(74,4,13,11),
   (76,4,13,10),(78,4,13,9),(80,4,13,9),(81,4,13,9),(82,4,13,8),(84,4,13,8),(85,4,13,8),(86,4,13,8),(88,4,13,7),
   (90,4,13,7),(92,4,13,7),(93,4,13,6),(94,4,13,6),(96,4,13,6),(100,4,13,6),(102,4,13,5),(105,4,13,5),
   (106,4,13,5),(108,4,13,5),(110,4,13,5),(112,4,13,5),(114,4,13,4),(118,4,13,4),(120,4,13,4),(122,4,13,4),
   (124,4,13,4),(126,4,13,4),(128,4,13,4),(130,4,13,4),(132,4,13,4),(136,4,13,3),(138,4,13,3),(140,4,13,3),
   (142,4,13,3),(144,4,13,3),(148,4,13,3),(150,4,13,3),(154,4,13,3),(156,4,13,3),(158,4,13,3),(160,4,13,3),
   (13,4,162,15),(13,4,166,9),(13,4,168,6)]

def d2_48 : HL :=
  [[(4,14,14,1,2,1124,1),(4,14,14,2,1,1124,1),(14,4,14,1,2,1124,1),(14,4,14,2,1,1124,1)],
   [(15,4,14,0,1,859,0),(15,4,14,0,2,859,0),(14,4,15,1,2,1199,1),(15,4,14,1,2,1199,1),(14,4,15,2,1,1199,1),(15,4,14,2,1,1199,1)],
   [(16,4,14,0,1,461,0),(16,4,14,0,2,461,0),(14,4,16,1,2,1274,1),(16,4,14,1,2,1274,1),(14,4,16,2,1,1274,1),(16,4,14,2,1,1274,1)],
   [(17,4,14,0,1,276,0),(17,4,14,0,2,276,0),(17,4,14,1,0,1254,0),(17,4,14,1,2,1254,1),(14,4,17,2,1,1349,1),(17,4,14,2,1,1349,1)]]

def d2_49 : HL :=
  [[(18,4,14,0,1,180,0),(18,4,14,0,2,180,0),(18,4,14,1,0,727,0),(18,4,14,1,2,727,1),(14,4,18,2,1,1424,1),(18,4,14,2,1,1424,1)],
   [(19,4,14,0,1,125,0),(19,4,14,0,2,125,0),(19,4,14,1,0,457,0),(19,4,14,1,2,457,1),(14,4,19,2,1,1499,1),(19,4,14,2,1,1499,1)],
   [(20,4,14,0,1,91,0),(20,4,14,0,2,91,0),(20,4,14,1,0,306,0),(20,4,14,1,2,306,1),(14,4,20,2,1,1574,1),(20,4,14,2,1,1574,1)],
   [(21,4,14,0,1,69,0),(21,4,14,0,2,69,0),(21,4,14,1,0,216,0),(21,4,14,1,2,216,1),(14,4,21,2,1,1649,1),(21,4,14,2,1,1649,1)]]

def d2_50 : HL :=
  [[(22,4,14,0,1,54,0),(22,4,14,0,2,54,0),(22,4,14,1,0,159,0),(22,4,14,1,2,159,1),(14,4,22,2,1,1724,1),(22,4,14,2,1,1724,1)],
   [(24,4,14,0,1,36,0),(24,4,14,0,2,36,0),(24,4,14,1,0,95,0),(24,4,14,1,2,95,1),(14,4,24,2,1,1874,1),(24,4,14,2,1,1874,1)],
   [(25,4,14,0,1,30,0),(25,4,14,0,2,30,0),(25,4,14,1,0,76,0),(25,4,14,1,2,76,1),(25,4,14,2,0,2460,0),(25,4,14,2,1,1949,1)],
   [(26,4,14,0,1,26,0),(26,4,14,0,2,26,0),(26,4,14,1,0,63,0),(26,4,14,1,2,63,1),(26,4,14,2,0,1726,0),(26,4,14,2,1,1726,1)]]

def d2_51 : HL :=
  [[(27,4,14,0,1,22,0),(27,4,14,0,2,22,0),(27,4,14,1,0,52,0),(27,4,14,1,2,52,1),(27,4,14,2,0,1250,0),(27,4,14,2,1,1250,1)],
   [(28,4,14,0,1,20,0),(28,4,14,0,2,20,0),(28,4,14,1,0,44,0),(28,4,14,1,2,44,1),(28,4,14,2,0,932,0),(28,4,14,2,1,932,1)]]

def d2_52 : PL :=
  [(30,4,14,555),(31,4,14,442),(32,4,14,357),(33,4,14,293),(34,4,14,244),(36,4,14,175),(37,4,14,151),
   (38,4,14,131),(40,4,14,101),(42,4,14,80),(44,4,14,65),(45,4,14,59),(46,4,14,54),(48,4,14,45),(49,4,14,42),
   (50,4,14,38),(52,4,14,33),(54,4,14,29),(56,4,14,26),(57,4,14,24),(58,4,14,23),(60,4,14,21),(61,4,14,20),
   (62,4,14,19),(64,4,14,17),(66,4,14,15),(68,4,14,14),(70,4,14,13),(72,4,14,12),(73,4,14,12),(74,4,14,11),
   (76,4,14,11),(78,4,14,10),(80,4,14,9),(81,4,14,9),(82,4,14,9),(84,4,14,8),(85,4,14,8),(86,4,14,8),(88,4,14,8),
   (90,4,14,7),(92,4,14,7),(93,4,14,7),(94,4,14,7),(96,4,14,6),(100,4,14,6),(102,4,14,6),(105,4,14,5),
   (106,4,14,5),(108,4,14,5),(110,4,14,5),(112,4,14,5),(114,4,14,5),(118,4,14,4),(120,4,14,4),(122,4,14,4),
   (124,4,14,4),(126,4,14,4),(128,4,14,4),(130,4,14,4),(132,4,14,4),(136,4,14,3),(138,4,14,3),(140,4,14,3),
   (142,4,14,3),(144,4,14,3),(148,4,14,3),(150,4,14,3),(154,4,14,3),(156,4,14,3),(158,4,14,3),(160,4,14,3),
   (162,4,14,3),(166,4,14,3),(168,4,14,3)]

def d2_53 : HL :=
  [[(15,4,15,0,2,486,0),(15,4,15,0,1,486,0),(15,4,15,1,2,1279,1),(15,4,15,2,1,1279,1)],
   [(16,4,15,0,1,276,0),(16,4,15,0,2,276,0),(15,4,16,1,2,1359,1),(16,4,15,1,2,1359,1),(15,4,16,2,1,1359,1),(16,4,15,2,1,1359,1)],
   [(17,4,15,0,1,173,0),(17,4,15,0,2,173,0),(17,4,15,1,0,797,0),(17,4,15,1,2,797,1),(15,4,17,2,1,1439,1),(17,4,15,2,1,1439,1)],
   [(18,4,15,0,1,117,0),(18,4,15,0,2,117,0),(18,4,15,1,0,479,0),(18,4,15,1,2,479,1),(15,4,18,2,1,1519,1),(18,4,15,2,1,1519,1)]]

def d2_54 : HL :=
  [[(19,4,15,0,1,84,0),(19,4,15,0,2,84,0),(19,4,15,1,0,311,0),(19,4,15,1,2,311,1),(15,4,19,2,1,1599,1),(19,4,15,2,1,1599,1)],
   [(20,4,15,0,1,63,0),(20,4,15,0,2,63,0),(20,4,15,1,0,214,0),(20,4,15,1,2,214,1),(15,4,20,2,1,1679,1),(20,4,15,2,1,1679,1)],
   [(21,4,15,0,1,49,0),(21,4,15,0,2,49,0),(21,4,15,1,0,155,0),(21,4,15,1,2,155,1),(15,4,21,2,1,1759,1),(21,4,15,2,1,1759,1)],
   [(22,4,15,0,1,39,0),(22,4,15,0,2,39,0),(22,4,15,1,0,116,0),(22,4,15,1,2,116,1),(15,4,22,2,1,1839,1),(22,4,15,2,1,1839,1)]]

def d2_55 : HL :=
  [[(24,4,15,0,1,27,0),(24,4,15,0,2,27,0),(24,4,15,1,0,72,0),(24,4,15,1,2,72,1),(15,4,24,2,1,1999,1),(24,4,15,2,1,1999,1)],
   [(25,4,15,0,1,23,0),(25,4,15,0,2,23,0),(25,4,15,1,0,59,0),(25,4,15,1,2,59,1),(25,4,15,2,0,1944,0),(25,4,15,2,1,1944,1)],
   [(26,4,15,0,1,20,0),(26,4,15,0,2,20,0),(26,4,15,1,0,49,0),(26,4,15,1,2,49,1),(15,4,26,2,1,2159,1),(26,4,15,2,1,1380,1)]]

def d2_56 : PL :=
  [(27,4,15,1011)]

def d2_57 : HL :=
  [[(28,4,15,0,1,16,0),(28,4,15,0,2,16,0),(28,4,15,1,0,35,0),(28,4,15,1,2,35,1),(28,4,15,2,0,760,0),(28,4,15,2,1,760,1)]]

def d2_58 : PL :=
  [(30,4,15,461),(31,4,15,369),(32,4,15,301),(33,4,15,249),(34,4,15,208),(36,4,15,151),(37,4,15,130),
   (38,4,15,114),(40,4,15,88),(42,4,15,70),(44,4,15,58),(45,4,15,52),(46,4,15,48),(48,4,15,40),(49,4,15,37),
   (50,4,15,35),(52,4,15,30),(54,4,15,26),(56,4,15,23),(57,4,15,22),(58,4,15,21),(60,4,15,19),(61,4,15,18),
   (62,4,15,17),(64,4,15,16),(66,4,15,14),(68,4,15,13),(70,4,15,12),(72,4,15,11),(73,4,15,11),(74,4,15,11),
   (76,4,15,10),(78,4,15,9),(80,4,15,9),(81,4,15,9),(82,4,15,8),(84,4,15,8),(85,4,15,8),(86,4,15,8),(88,4,15,7),
   (90,4,15,7),(92,4,15,7),(93,4,15,6),(94,4,15,6),(96,4,15,6),(100,4,15,6),(102,4,15,5),(105,4,15,5),
   (106,4,15,5),(108,4,15,5),(110,4,15,5),(112,4,15,5),(114,4,15,4),(118,4,15,4),(120,4,15,4),(122,4,15,4),
   (124,4,15,4),(126,4,15,4),(128,4,15,4),(130,4,15,4),(132,4,15,4),(136,4,15,3),(138,4,15,3),(140,4,15,3),
   (142,4,15,3),(144,4,15,3),(148,4,15,3),(150,4,15,3),(154,4,15,3),(156,4,15,3),(158,4,15,3),(15,4,160,14),
   (15,4,162,11),(15,4,166,7),(15,4,168,5)]

def d2_59 : HL :=
  [[(16,4,16,0,2,414,0),(16,4,16,0,1,414,0),(16,4,16,1,2,1444,1),(16,4,16,2,1,1444,1)],
   [(17,4,16,0,1,251,0),(17,4,16,0,2,251,0),(17,4,16,1,0,1163,0),(17,4,16,1,2,1163,1),(16,4,17,2,1,1529,1),(17,4,16,2,1,1529,1)],
   [(18,4,16,0,1,165,0),(18,4,16,0,2,165,0),(18,4,16,1,0,679,0),(18,4,16,1,2,679,1),(16,4,18,2,1,1614,1),(18,4,16,2,1,1614,1)],
   [(19,4,16,0,1,115,0),(19,4,16,0,2,115,0),(19,4,16,1,0,429,0),(19,4,16,1,2,429,1),(16,4,19,2,1,1699,1),(19,4,16,2,1,1699,1)]]

def d2_60 : HL :=
  [[(20,4,16,0,1,84,0),(20,4,16,0,2,84,0),(20,4,16,1,0,289,0),(20,4,16,1,2,289,1),(16,4,20,2,1,1784,1),(20,4,16,2,1,1784,1)],
   [(21,4,16,0,1,64,0),(21,4,16,0,2,64,0),(21,4,16,1,0,205,0),(21,4,16,1,2,205,1),(16,4,21,2,1,1869,1),(21,4,16,2,1,1869,1)],
   [(22,4,16,0,1,51,0),(22,4,16,0,2,51,0),(22,4,16,1,0,151,0),(22,4,16,1,2,151,1),(16,4,22,2,1,1954,1),(22,4,16,2,1,1954,1)],
   [(24,4,16,0,1,34,0),(24,4,16,0,2,34,0),(24,4,16,1,0,91,0),(24,4,16,1,2,91,1),(16,4,24,2,1,2124,1),(24,4,16,2,1,2124,1)]]

def d2_61 : HL :=
  [[(25,4,16,0,1,29,0),(25,4,16,0,2,29,0),(25,4,16,1,0,73,0),(25,4,16,1,2,73,1),(25,4,16,2,0,2484,0),(25,4,16,2,1,2209,1)],
   [(26,4,16,0,1,25,0),(26,4,16,0,2,25,0),(26,4,16,1,0,60,0),(26,4,16,1,2,60,1),(26,4,16,2,0,1741,0),(26,4,16,2,1,1741,1)],
   [(27,4,16,0,1,21,0),(27,4,16,0,2,21,0),(27,4,16,1,0,50,0),(27,4,16,1,2,50,1),(27,4,16,2,0,1261,0),(27,4,16,2,1,1261,1)],
   [(28,4,16,0,1,19,0),(28,4,16,0,2,19,0),(28,4,16,1,0,43,0),(28,4,16,1,2,43,1),(28,4,16,2,0,940,0),(28,4,16,2,1,940,1)]]

def d2_62 : HL :=
  [[(30,4,16,0,1,15,0),(30,4,16,0,2,15,0),(30,4,16,1,0,32,0),(30,4,16,1,2,32,1),(30,4,16,2,0,560,0),(30,4,16,2,1,560,1)]]

def d2_63 : PL :=
  [(31,4,16,445),(32,4,16,360),(33,4,16,295),(34,4,16,246),(36,4,16,176),(37,4,16,152),(38,4,16,131),
   (40,4,16,101),(42,4,16,80),(44,4,16,65),(45,4,16,59),(46,4,16,54),(48,4,16,45),(49,4,16,42),(50,4,16,39),
   (52,4,16,33),(54,4,16,29),(56,4,16,26),(57,4,16,24),(58,4,16,23),(60,4,16,21),(61,4,16,20),(62,4,16,19),
   (64,4,16,17),(66,4,16,16),(68,4,16,14),(70,4,16,13),(72,4,16,12),(73,4,16,12),(74,4,16,11),(76,4,16,11),
   (78,4,16,10),(80,4,16,9),(81,4,16,9),(82,4,16,9),(84,4,16,8),(85,4,16,8),(86,4,16,8),(88,4,16,8),(90,4,16,7),
   (92,4,16,7),(93,4,16,7),(94,4,16,7),(96,4,16,6),(100,4,16,6),(102,4,16,6),(105,4,16,5),(106,4,16,5),
   (108,4,16,5),(110,4,16,5),(112,4,16,5),(114,4,16,5),(118,4,16,4),(120,4,16,4),(122,4,16,4),(124,4,16,4),
   (126,4,16,4),(128,4,16,4),(130,4,16,4),(132,4,16,4),(136,4,16,3),(138,4,16,3),(140,4,16,3),(142,4,16,3),
   (144,4,16,3),(148,4,16,3),(150,4,16,3),(154,4,16,3),(156,4,16,3),(158,4,16,3),(160,4,16,3),(162,4,16,3),
   (166,4,16,3),(168,4,16,3)]

def d2_64 : HL :=
  [[(17,4,17,0,2,142,0),(17,4,17,0,1,142,0),(17,4,17,1,2,669,1),(17,4,17,1,0,669,0),(17,4,17,2,1,1619,1)],
   [(17,4,18,0,2,225,0),(17,4,18,0,1,225,0),(18,4,17,1,0,408,0),(18,4,17,1,2,408,1),(17,4,18,2,1,1709,1),(18,4,17,2,1,1709,1)],
   [(19,4,17,0,1,71,0),(19,4,17,0,2,71,0),(19,4,17,1,0,268,0),(19,4,17,1,2,268,1),(17,4,19,2,1,1799,1),(19,4,17,2,1,1799,1)],
   [(20,4,17,0,1,54,0),(20,4,17,0,2,54,0),(20,4,17,1,0,187,0),(20,4,17,1,2,187,1),(17,4,20,2,1,1889,1),(20,4,17,2,1,1889,1)]]

def d2_65 : HL :=
  [[(21,4,17,0,1,42,0),(21,4,17,0,2,42,0),(21,4,17,1,0,136,0),(21,4,17,1,2,136,1),(17,4,21,2,1,1979,1),(21,4,17,2,1,1979,1)],
   [(22,4,17,0,1,34,0),(22,4,17,0,2,34,0),(22,4,17,1,0,103,0),(22,4,17,1,2,103,1),(17,4,22,2,1,2069,1),(22,4,17,2,1,2069,1)],
   [(24,4,17,0,1,24,0),(24,4,17,0,2,24,0),(24,4,17,1,0,65,0),(24,4,17,1,2,65,1),(17,4,24,2,1,2249,1),(24,4,17,2,1,2249,1)],
   [(25,4,17,0,1,21,0),(25,4,17,0,2,21,0),(25,4,17,1,0,53,0),(25,4,17,1,2,53,1),(25,4,17,2,0,1846,0),(25,4,17,2,1,1846,1)]]

def d2_66 : HL :=
  [[(26,4,17,0,1,18,0),(26,4,17,0,2,18,0),(26,4,17,1,0,44,0),(26,4,17,1,2,44,1),(17,4,26,2,1,2429,1),(26,4,17,2,1,1314,1)]]

def d2_67 : PL :=
  [(27,4,17,964)]

def d2_68 : HL :=
  [[(28,4,17,0,1,14,0),(28,4,17,0,2,14,0),(28,4,17,1,0,32,0),(28,4,17,1,2,32,1),(28,4,17,2,0,727,0),(28,4,17,2,1,727,1)]]

def d2_69 : PL :=
  [(30,4,17,443),(31,4,17,355),(32,4,17,290),(33,4,17,240),(34,4,17,201),(36,4,17,146),(37,4,17,126),
   (38,4,17,110),(40,4,17,86),(42,4,17,69),(44,4,17,56),(45,4,17,51),(46,4,17,47),(48,4,17,40),(49,4,17,37),
   (50,4,17,34),(52,4,17,29),(54,4,17,26),(56,4,17,23),(57,4,17,22),(58,4,17,21),(60,4,17,19),(61,4,17,18),
   (62,4,17,17),(64,4,17,15),(66,4,17,14),(68,4,17,13),(70,4,17,12),(72,4,17,11),(73,4,17,11),(74,4,17,10),
   (76,4,17,10),(78,4,17,9),(80,4,17,9),(81,4,17,8),(82,4,17,8),(84,4,17,8),(85,4,17,8),(86,4,17,7),(88,4,17,7),
   (90,4,17,7),(92,4,17,6),(93,4,17,6),(94,4,17,6),(96,4,17,6),(100,4,17,6),(102,4,17,5),(106,4,17,5),
   (108,4,17,5),(110,4,17,5),(112,4,17,5),(114,4,17,4),(118,4,17,4),(120,4,17,4),(122,4,17,4),(124,4,17,4),
   (126,4,17,4),(128,4,17,4),(130,4,17,4),(132,4,17,3),(136,4,17,3),(138,4,17,3),(140,4,17,3),(142,4,17,3),
   (144,4,17,3),(148,4,17,3),(150,4,17,3),(154,4,17,3),(17,4,156,15),(17,4,158,12),(17,4,160,10),(17,4,162,8),
   (17,4,166,6),(17,4,168,5)]

def d2_70 : HL :=
  [[(18,4,18,0,2,149,0),(18,4,18,0,1,149,0),(18,4,18,1,2,626,1),(18,4,18,1,0,626,0),(18,4,18,2,1,1804,1)],
   [(19,4,18,0,1,105,0),(19,4,18,0,2,105,0),(19,4,18,1,0,398,0),(19,4,18,1,2,398,1),(18,4,19,2,1,1899,1),(19,4,18,2,1,1899,1)],
   [(20,4,18,0,1,77,0),(20,4,18,0,2,77,0),(20,4,18,1,0,269,0),(20,4,18,1,2,269,1),(18,4,20,2,1,1994,1),(20,4,18,2,1,1994,1)],
   [(21,4,18,0,1,59,0),(21,4,18,0,2,59,0),(21,4,18,1,0,192,0),(21,4,18,1,2,192,1),(18,4,21,2,1,2089,1),(21,4,18,2,1,2089,1)]]

def d2_71 : HL :=
  [[(22,4,18,0,1,47,0),(22,4,18,0,2,47,0),(22,4,18,1,0,142,0),(22,4,18,1,2,142,1),(18,4,22,2,1,2184,1),(22,4,18,2,1,2184,1)],
   [(24,4,18,0,1,32,0),(24,4,18,0,2,32,0),(24,4,18,1,0,86,0),(24,4,18,1,2,86,1),(18,4,24,2,1,2374,1),(24,4,18,2,1,2374,1)],
   [(25,4,18,0,1,27,0),(25,4,18,0,2,27,0),(25,4,18,1,0,70,0),(25,4,18,1,2,70,1),(25,4,18,2,0,2473,0),(25,4,18,2,1,2469,1)],
   [(26,4,18,0,1,23,0),(26,4,18,0,2,23,0),(26,4,18,1,0,57,0),(26,4,18,1,2,57,1),(26,4,18,2,0,1734,0),(26,4,18,2,1,1734,1)]]

def d2_72 : HL :=
  [[(27,4,18,0,1,20,0),(27,4,18,0,2,20,0),(27,4,18,1,0,48,0),(27,4,18,1,2,48,1),(27,4,18,2,0,1256,0),(27,4,18,2,1,1256,1)],
   [(28,4,18,0,1,18,0),(28,4,18,0,2,18,0),(28,4,18,1,0,41,0),(28,4,18,1,2,41,1),(28,4,18,2,0,936,0),(28,4,18,2,1,936,1)],
   [(30,4,18,0,1,14,0),(30,4,18,0,2,14,0),(30,4,18,1,0,31,0),(30,4,18,1,2,31,1),(30,4,18,2,0,558,0),(30,4,18,2,1,558,1)]]

def d2_73 : PL :=
  [(31,4,18,444),(32,4,18,359),(33,4,18,295),(34,4,18,245),(36,4,18,176),(37,4,18,151),(38,4,18,131),
   (40,4,18,101),(42,4,18,80),(44,4,18,65),(45,4,18,59),(46,4,18,54),(48,4,18,45),(49,4,18,42),(50,4,18,39),
   (52,4,18,33),(54,4,18,29),(56,4,18,26),(57,4,18,24),(58,4,18,23),(60,4,18,21),(61,4,18,20),(62,4,18,19),
   (64,4,18,17),(66,4,18,16),(68,4,18,14),(70,4,18,13),(72,4,18,12),(73,4,18,12),(74,4,18,11),(76,4,18,11),
   (78,4,18,10),(80,4,18,9),(81,4,18,9),(82,4,18,9),(84,4,18,8),(85,4,18,8),(86,4,18,8),(88,4,18,8),(90,4,18,7),
   (92,4,18,7),(93,4,18,7),(94,4,18,7),(96,4,18,6),(100,4,18,6),(102,4,18,6),(105,4,18,5),(106,4,18,5),
   (108,4,18,5),(110,4,18,5),(112,4,18,5),(114,4,18,5),(118,4,18,4),(120,4,18,4),(122,4,18,4),(124,4,18,4),
   (126,4,18,4),(128,4,18,4),(130,4,18,4),(132,4,18,4),(136,4,18,3),(138,4,18,3),(140,4,18,3),(142,4,18,3),
   (144,4,18,3),(148,4,18,3),(150,4,18,3),(154,4,18,3),(156,4,18,3),(158,4,18,3),(160,4,18,3),(162,4,18,3),
   (166,4,18,3)]

def d2_74 : HL :=
  [[(19,4,19,0,2,60,0),(19,4,19,0,1,60,0),(19,4,19,1,2,229,1),(19,4,19,1,0,229,0),(19,4,19,2,1,1999,1)],
   [(19,4,20,0,2,95,0),(19,4,20,0,1,95,0),(19,4,20,1,2,366,1),(19,4,20,1,0,366,0),(19,4,20,2,1,2099,1),(20,4,19,2,1,2099,1)],
   [(21,4,19,0,1,36,0),(21,4,19,0,2,36,0),(21,4,19,1,0,119,0),(21,4,19,1,2,119,1),(19,4,21,2,1,2199,1),(21,4,19,2,1,2199,1)],
   [(19,4,22,0,2,85,0),(19,4,22,0,1,85,0),(22,4,19,1,0,91,0),(22,4,19,1,2,91,1),(19,4,22,2,1,2299,1),(22,4,19,2,1,2299,1)]]

def d2_75 : HL :=
  [[(24,4,19,0,1,21,0),(24,4,19,0,2,21,0),(24,4,19,1,0,58,0),(24,4,19,1,2,58,1),(19,4,24,2,1,2499,1),(24,4,19,2,1,2499,1)],
   [(25,4,19,0,1,18,0),(25,4,19,0,2,18,0),(25,4,19,1,0,47,0),(25,4,19,1,2,47,1),(25,4,19,2,0,1732,0),(25,4,19,2,1,1732,1)],
   [(26,4,19,0,1,16,0),(26,4,19,0,2,16,0),(26,4,19,1,0,40,0),(26,4,19,1,2,40,1),(19,4,26,2,1,2699,1),(26,4,19,2,1,1236,1)]]

def d2_76 : PL :=
  [(27,4,19,910)]

def d2_77 : HL :=
  [[(28,4,19,0,1,13,0),(28,4,19,0,2,13,0),(28,4,19,1,0,29,0),(28,4,19,1,2,29,1),(28,4,19,2,0,688,0),(28,4,19,2,1,688,1)]]

def d2_78 : PL :=
  [(30,4,19,421),(31,4,19,338),(32,4,19,276),(33,4,19,229),(34,4,19,192),(36,4,19,140),(37,4,19,121),
   (38,4,19,106),(40,4,19,83),(42,4,19,66),(44,4,19,54),(45,4,19,49),(46,4,19,45),(48,4,19,38),(49,4,19,36),
   (50,4,19,33),(52,4,19,29),(54,4,19,25),(56,4,19,22),(57,4,19,21),(58,4,19,20),(60,4,19,18),(61,4,19,17),
   (62,4,19,16),(64,4,19,15),(66,4,19,14),(68,4,19,13),(70,4,19,12),(72,4,19,11),(73,4,19,11),(74,4,19,10),
   (76,4,19,10),(78,4,19,9),(80,4,19,9),(81,4,19,8),(82,4,19,8),(84,4,19,8),(85,4,19,8),(86,4,19,7),(88,4,19,7),
   (90,4,19,7),(92,4,19,6),(93,4,19,6),(94,4,19,6),(96,4,19,6),(100,4,19,5),(102,4,19,5),(106,4,19,5),
   (108,4,19,5),(110,4,19,5),(112,4,19,4),(114,4,19,4),(118,4,19,4),(120,4,19,4),(122,4,19,4),(124,4,19,4),
   (126,4,19,4),(128,4,19,4),(130,4,19,4),(132,4,19,3),(136,4,19,3),(138,4,19,3),(140,4,19,3),(142,4,19,3),
   (144,4,19,3),(148,4,19,3),(150,4,19,3),(19,4,154,13),(19,4,156,11),(19,4,158,10),(19,4,160,8),(19,4,162,7),
   (19,4,166,5)]

def d2_79 : HL :=
  [[(20,4,20,0,2,71,0),(20,4,20,0,1,71,0),(20,4,20,1,2,249,1),(20,4,20,1,0,249,0),(20,4,20,2,1,2204,1)],
   [(21,4,20,0,1,54,0),(21,4,20,0,2,54,0),(21,4,20,1,0,178,0),(21,4,20,1,2,178,1),(20,4,21,2,1,2309,1),(21,4,20,2,1,2309,1)],
   [(22,4,20,0,1,43,0),(22,4,20,0,2,43,0),(22,4,20,1,0,133,0),(22,4,20,1,2,133,1),(20,4,22,2,1,2414,1),(22,4,20,2,1,2414,1)],
   [(24,4,20,0,1,30,0),(24,4,20,0,2,30,0),(24,4,20,1,0,81,0),(24,4,20,1,2,81,1),(20,4,24,2,1,2624,1),(24,4,20,2,1,2624,1)]]

def d2_80 : HL :=
  [[(25,4,20,0,1,25,0),(25,4,20,0,2,25,0),(25,4,20,1,0,66,0),(25,4,20,1,2,66,1),(25,4,20,2,0,2435,0),(25,4,20,2,1,2435,1)],
   [(26,4,20,0,1,22,0),(26,4,20,0,2,22,0),(26,4,20,1,0,54,0),(26,4,20,1,2,54,1),(26,4,20,2,0,1709,0),(26,4,20,2,1,1709,1)]]

def d2_81 : PL :=
  [(27,4,20,1239)]

def d2_82 : HL :=
  [[(28,4,20,0,1,17,0),(28,4,20,0,2,17,0),(28,4,20,1,0,39,0),(28,4,20,1,2,39,1),(28,4,20,2,0,923,0),(28,4,20,2,1,923,1)]]

def d2_83 : PL :=
  [(30,4,20,551),(31,4,20,438),(32,4,20,355),(33,4,20,291),(34,4,20,242),(36,4,20,174),(37,4,20,150),
   (38,4,20,130),(40,4,20,100),(42,4,20,79),(44,4,20,64),(45,4,20,58),(46,4,20,53),(48,4,20,45),(49,4,20,41),
   (50,4,20,38),(52,4,20,33),(54,4,20,29),(56,4,20,26),(57,4,20,24),(58,4,20,23),(60,4,20,20),(61,4,20,19),
   (62,4,20,19),(64,4,20,17),(66,4,20,15),(68,4,20,14),(70,4,20,13),(72,4,20,12),(73,4,20,12),(74,4,20,11),
   (76,4,20,11),(78,4,20,10),(80,4,20,9),(81,4,20,9),(82,4,20,9),(84,4,20,8),(85,4,20,8),(86,4,20,8),(88,4,20,8),
   (90,4,20,7),(92,4,20,7),(93,4,20,7),(94,4,20,7),(96,4,20,6),(100,4,20,6),(102,4,20,6),(105,4,20,5),
   (106,4,20,5),(108,4,20,5),(110,4,20,5),(112,4,20,5),(114,4,20,5),(118,4,20,4),(120,4,20,4),(122,4,20,4),
   (124,4,20,4),(126,4,20,4),(128,4,20,4),(130,4,20,4),(132,4,20,4),(136,4,20,3),(138,4,20,3),(140,4,20,3),
   (142,4,20,3),(144,4,20,3),(148,4,20,3),(150,4,20,3),(154,4,20,3),(156,4,20,3),(158,4,20,3),(160,4,20,3),
   (162,4,20,3),(166,4,20,3)]

def d2_84 : HL :=
  [[(21,4,21,0,2,31,0),(21,4,21,0,1,31,0),(21,4,21,1,2,103,1),(21,4,21,1,0,103,0),(21,4,21,2,1,2419,1)],
   [(21,4,22,0,2,50,0),(21,4,22,0,1,50,0),(21,4,22,1,2,165,1),(21,4,22,1,0,165,0),(21,4,22,2,1,2529,1),(22,4,21,2,1,2529,1)],
   [(21,4,24,0,2,45,0),(21,4,24,0,1,45,0),(24,4,21,1,0,51,0),(24,4,21,1,2,51,1),(21,4,24,2,1,2749,1),(24,4,21,2,1,2325,1)],
   [(25,4,21,0,1,16,0),(25,4,21,0,2,16,0),(25,4,21,1,0,42,0),(25,4,21,1,2,42,1),(25,4,21,2,0,1608,0),(25,4,21,2,1,1608,1)]]

def d2_85 : HL :=
  [[(21,4,26,0,2,41,0),(21,4,26,0,1,41,0),(26,4,21,1,0,36,0),(26,4,21,1,2,36,1),(26,4,21,2,0,1152,0),(26,4,21,2,1,1152,1)]]

def d2_86 : PL :=
  [(27,4,21,851)]

def d2_87 : HL :=
  [[(21,4,28,0,2,37,0),(21,4,28,0,1,37,0),(28,4,21,1,0,27,0),(28,4,21,1,2,27,1),(28,4,21,2,0,645,0),(28,4,21,2,1,645,1)]]

def d2_88 : PL :=
  [(30,4,21,397),(31,4,21,320),(32,4,21,262),(33,4,21,217),(34,4,21,183),(36,4,21,134),(37,4,21,116),
   (38,4,21,101),(40,4,21,79),(42,4,21,64),(44,4,21,52),(45,4,21,48),(46,4,21,44),(48,4,21,37),(49,4,21,34),
   (50,4,21,32),(52,4,21,28),(54,4,21,25),(56,4,21,22),(57,4,21,21),(58,4,21,20),(60,4,21,18),(61,4,21,17),
   (62,4,21,16),(64,4,21,15),(66,4,21,13),(68,4,21,12),(70,4,21,12),(72,4,21,11),(73,4,21,10),(74,4,21,10),
   (76,4,21,9),(78,4,21,9),(80,4,21,8),(81,4,21,8),(82,4,21,8),(84,4,21,8),(85,4,21,7),(86,4,21,7),(88,4,21,7),
   (90,4,21,7),(92,4,21,6),(93,4,21,6),(94,4,21,6),(96,4,21,6),(100,4,21,5),(102,4,21,5),(106,4,21,5),
   (108,4,21,5),(110,4,21,5),(112,4,21,4),(114,4,21,4),(118,4,21,4),(120,4,21,4),(122,4,21,4),(124,4,21,4),
   (126,4,21,4),(128,4,21,4),(130,4,21,3),(132,4,21,3),(136,4,21,3),(138,4,21,3),(140,4,21,3),(142,4,21,3),
   (144,4,21,3),(21,4,148,16),(21,4,150,14),(21,4,154,10),(21,4,156,9),(21,4,158,8),(21,4,160,7),(21,4,162,6)]

def d2_89 : HL :=
  [[(22,4,22,0,2,40,0),(22,4,22,0,1,40,0),(22,4,22,1,2,123,1),(22,4,22,1,0,123,0),(22,4,22,2,1,2644,1)],
   [(24,4,22,0,1,27,0),(24,4,22,0,2,27,0),(24,4,22,1,0,76,0),(24,4,22,1,2,76,1),(22,4,24,2,1,2874,1),(24,4,22,2,1,2874,1)],
   [(25,4,22,0,1,23,0),(25,4,22,0,2,23,0),(25,4,22,1,0,62,0),(25,4,22,1,2,62,1),(25,4,22,2,0,2375,0),(25,4,22,2,1,2375,1)],
   [(26,4,22,0,1,20,0),(26,4,22,0,2,20,0),(26,4,22,1,0,51,0),(26,4,22,1,2,51,1),(26,4,22,2,0,1669,0),(26,4,22,2,1,1669,1)]]

def d2_90 : PL :=
  [(27,4,22,1211)]

def d2_91 : HL :=
  [[(28,4,22,0,1,16,0),(28,4,22,0,2,16,0),(28,4,22,1,0,37,0),(28,4,22,1,2,37,1),(28,4,22,2,0,904,0),(28,4,22,2,1,904,1)]]

def d2_92 : PL :=
  [(30,4,22,540),(31,4,22,430),(32,4,22,348),(33,4,22,286),(34,4,22,238),(36,4,22,171),(37,4,22,147),
   (38,4,22,128),(40,4,22,99),(42,4,22,78),(44,4,22,64),(45,4,22,58),(46,4,22,53),(48,4,22,44),(49,4,22,41),
   (50,4,22,38),(52,4,22,33),(54,4,22,29),(56,4,22,25),(57,4,22,24),(58,4,22,23),(60,4,22,20),(61,4,22,19),
   (62,4,22,18),(64,4,22,17),(66,4,22,15),(68,4,22,14),(70,4,22,13),(72,4,22,12),(73,4,22,12),(74,4,22,11),
   (76,4,22,11),(78,4,22,10),(80,4,22,9),(81,4,22,9),(82,4,22,9),(84,4,22,8),(85,4,22,8),(86,4,22,8),(88,4,22,8),
   (90,4,22,7),(92,4,22,7),(93,4,22,7),(94,4,22,7),(96,4,22,6),(100,4,22,6),(102,4,22,6),(105,4,22,5),
   (106,4,22,5),(108,4,22,5),(110,4,22,5),(112,4,22,5),(114,4,22,5),(118,4,22,4),(120,4,22,4),(122,4,22,4),
   (124,4,22,4),(126,4,22,4),(128,4,22,4),(130,4,22,4),(132,4,22,4),(136,4,22,3),(138,4,22,3),(140,4,22,3),
   (142,4,22,3),(144,4,22,3),(148,4,22,3),(150,4,22,3),(154,4,22,3),(156,4,22,3),(158,4,22,3),(160,4,22,3),
   (162,4,22,3)]

def d2_93 : HL :=
  [[(24,4,24,0,2,25,0),(24,4,24,0,1,25,0),(24,4,24,1,2,70,1),(24,4,24,1,0,70,0),(24,4,24,2,1,3124,1)],
   [(25,4,24,0,1,22,0),(25,4,24,0,2,22,0),(25,4,24,1,0,58,0),(25,4,24,1,2,58,1),(25,4,24,2,0,2300,0),(25,4,24,2,1,2300,1)],
   [(26,4,24,0,1,19,0),(26,4,24,0,2,19,0),(26,4,24,1,0,48,0),(26,4,24,1,2,48,1),(26,4,24,2,0,1619,0),(26,4,24,2,1,1619,1)]]

def d2_94 : PL :=
  [(27,4,24,1176)]

def d2_95 : HL :=
  [[(28,4,24,0,1,15,0),(28,4,24,0,2,15,0),(28,4,24,1,0,35,0),(28,4,24,1,2,35,1),(28,4,24,2,0,879,0),(28,4,24,2,1,879,1)]]

def d2_96 : PL :=
  [(30,4,24,527),(31,4,24,420),(32,4,24,340),(33,4,24,280),(34,4,24,233),(36,4,24,168),(37,4,24,145),
   (38,4,24,126),(40,4,24,97),(42,4,24,77),(44,4,24,63),(45,4,24,57),(46,4,24,52),(48,4,24,44),(49,4,24,40),
   (50,4,24,37),(52,4,24,32),(54,4,24,28),(56,4,24,25),(57,4,24,24),(58,4,24,22),(60,4,24,20),(61,4,24,19),
   (62,4,24,18),(64,4,24,17),(66,4,24,15),(68,4,24,14),(70,4,24,13),(72,4,24,12),(73,4,24,12),(74,4,24,11),
   (76,4,24,10),(78,4,24,10),(80,4,24,9),(81,4,24,9),(82,4,24,9),(84,4,24,8),(85,4,24,8),(86,4,24,8),(88,4,24,7),
   (90,4,24,7),(92,4,24,7),(93,4,24,7),(94,4,24,7),(96,4,24,6),(100,4,24,6),(102,4,24,6),(105,4,24,5),
   (106,4,24,5),(108,4,24,5),(110,4,24,5),(112,4,24,5),(114,4,24,5),(118,4,24,4),(120,4,24,4),(122,4,24,4),
   (124,4,24,4),(126,4,24,4),(128,4,24,4),(130,4,24,4),(132,4,24,4),(136,4,24,3),(138,4,24,3),(140,4,24,3),
   (142,4,24,3),(144,4,24,3),(148,4,24,3),(150,4,24,3),(154,4,24,3),(156,4,24,3),(158,4,24,3),(160,4,24,3),
   (162,4,24,3)]

def d2_97 : HL :=
  [[(25,4,25,0,2,12,0),(25,4,25,0,1,12,0),(25,4,25,1,2,33,1),(25,4,25,1,0,33,0),(25,4,25,2,1,1354,1),(25,4,25,2,0,1354,0)],
   [(25,4,26,0,2,20,0),(25,4,26,0,1,20,0),(25,4,26,1,2,54,1),(25,4,26,1,0,54,0),(25,4,26,2,1,2212,1),(25,4,26,2,0,2212,0)]]

def d2_98 : PL :=
  [(27,4,25,728),(28,4,25,556),(30,4,25,346),(31,4,25,281),(32,4,25,231),(33,4,25,193),(34,4,25,163),
   (36,4,25,120),(37,4,25,104),(38,4,25,92),(40,4,25,72),(42,4,25,58),(44,4,25,48),(45,4,25,44),(46,4,25,40),
   (48,4,25,34),(49,4,25,32),(50,4,25,30),(52,4,25,26),(54,4,25,23),(56,4,25,20),(57,4,25,19),(58,4,25,18),
   (60,4,25,17),(61,4,25,16),(62,4,25,15),(64,4,25,14),(66,4,25,13),(68,4,25,12),(70,4,25,11),(72,4,25,10),
   (73,4,25,10),(74,4,25,10),(76,4,25,9),(78,4,25,8),(80,4,25,8),(81,4,25,8),(82,4,25,8),(84,4,25,7),(85,4,25,7),
   (86,4,25,7),(88,4,25,7),(90,4,25,6),(92,4,25,6),(93,4,25,6),(94,4,25,6),(96,4,25,6),(98,4,25,5),(100,4,25,5),
   (102,4,25,5),(106,4,25,5),(108,4,25,5),(110,4,25,4),(112,4,25,4),(114,4,25,4),(118,4,25,4),(120,4,25,4),
   (122,4,25,4),(124,4,25,4),(126,4,25,4),(128,4,25,3),(130,4,25,3),(132,4,25,3),(136,4,25,3),(138,4,25,3),
   (25,4,140,15),(25,4,142,14),(25,4,144,12),(25,4,148,10),(25,4,150,9),(25,4,154,7),(25,4,156,6),(25,4,158,6),
   (25,4,160,5),(25,4,162,5)]

def d2_99 : HL :=
  [[(26,4,26,0,2,17,0),(26,4,26,0,1,17,0),(26,4,26,1,2,45,1),(26,4,26,1,0,45,0),(26,4,26,2,1,1560,1),(26,4,26,2,0,1560,0)]]

def d2_100 : PL :=
  [(27,4,26,1136)]

def d2_101 : HL :=
  [[(26,4,28,0,2,16,0),(26,4,28,0,1,16,0),(28,4,26,1,0,33,0),(28,4,26,1,2,33,1),(28,4,26,2,0,850,0),(28,4,26,2,1,850,1)]]

def d2_102 : PL :=
  [(30,4,26,511),(31,4,26,408),(32,4,26,331),(33,4,26,272),(34,4,26,227),(36,4,26,164),(37,4,26,141),
   (38,4,26,123),(40,4,26,95),(42,4,26,75),(44,4,26,61),(45,4,26,56),(46,4,26,51),(48,4,26,43),(49,4,26,40),
   (50,4,26,37),(52,4,26,32),(54,4,26,28),(56,4,26,25),(57,4,26,23),(58,4,26,22),(60,4,26,20),(61,4,26,19),
   (62,4,26,18),(64,4,26,16),(66,4,26,15),(68,4,26,14),(70,4,26,13),(72,4,26,12),(73,4,26,11),(74,4,26,11),
   (76,4,26,10),(78,4,26,10),(80,4,26,9),(81,4,26,9),(82,4,26,9),(84,4,26,8),(85,4,26,8),(86,4,26,8),(88,4,26,7),
   (90,4,26,7),(92,4,26,7),(93,4,26,7),(94,4,26,6),(96,4,26,6),(98,4,26,6),(100,4,26,6),(102,4,26,6),(105,4,26,5),
   (106,4,26,5),(108,4,26,5),(110,4,26,5),(112,4,26,5),(114,4,26,5),(118,4,26,4),(120,4,26,4),(122,4,26,4),
   (124,4,26,4),(126,4,26,4),(128,4,26,4),(130,4,26,4),(132,4,26,4),(136,4,26,3),(138,4,26,3),(140,4,26,3),
   (142,4,26,3),(144,4,26,3),(148,4,26,3),(150,4,26,3),(154,4,26,3),(156,4,26,3),(158,4,26,3),(160,4,26,3),
   (27,4,27,668),(27,4,28,1091),(30,4,27,321),(31,4,27,261),(32,4,27,215),(33,4,27,180),(34,4,27,153),
   (36,4,27,113),(37,4,27,98),(38,4,27,86),(40,4,27,68),(42,4,27,55),(44,4,27,46),(45,4,27,42),(46,4,27,38),
   (48,4,27,33),(49,4,27,30),(50,4,27,28),(52,4,27,25),(54,4,27,22),(56,4,27,20),(57,4,27,19),(58,4,27,18),
   (60,4,27,16),(61,4,27,15),(62,4,27,15),(64,4,27,13),(66,4,27,12),(68,4,27,11),(70,4,27,11),(72,4,27,10),
   (73,4,27,10),(74,4,27,9),(76,4,27,9),(78,4,27,8),(80,4,27,8),(81,4,27,8),(82,4,27,7),(84,4,27,7),(85,4,27,7),
   (86,4,27,7),(88,4,27,6),(90,4,27,6),(92,4,27,6),(94,4,27,6),(96,4,27,5),(98,4,27,5),(100,4,27,5),(102,4,27,5),
   (106,4,27,5),(108,4,27,4),(110,4,27,4),(112,4,27,4),(114,4,27,4),(118,4,27,4),(120,4,27,4),(122,4,27,4),
   (124,4,27,4),(126,4,27,3),(128,4,27,3),(130,4,27,3),(132,4,27,3),(27,4,136,15),(27,4,138,14),(27,4,140,13),
   (27,4,142,11),(27,4,144,10),(27,4,148,9),(27,4,150,8),(27,4,154,6),(27,4,156,6),(27,4,158,5),(27,4,160,5)]

def d2_103 : HL :=
  [[(28,4,28,0,2,13,0),(28,4,28,0,1,13,0),(28,4,28,1,2,31,1),(28,4,28,1,0,31,0),(28,4,28,2,1,818,1),(28,4,28,2,0,818,0)]]

def d2_104 : PL :=
  [(30,4,28,493),(31,4,28,394),(32,4,28,320),(33,4,28,264),(34,4,28,220),(36,4,28,159),(37,4,28,137),
   (38,4,28,120),(40,4,28,93),(42,4,28,74),(44,4,28,60),(45,4,28,55),(46,4,28,50),(48,4,28,42),(49,4,28,39),
   (50,4,28,36),(52,4,28,31),(54,4,28,27),(56,4,28,24),(57,4,28,23),(58,4,28,22),(60,4,28,19),(61,4,28,19),
   (62,4,28,18),(64,4,28,16),(66,4,28,15),(68,4,28,14),(70,4,28,13),(72,4,28,12),(73,4,28,11),(74,4,28,11),
   (76,4,28,10),(78,4,28,10),(80,4,28,9),(81,4,28,9),(82,4,28,9),(84,4,28,8),(85,4,28,8),(86,4,28,8),(88,4,28,7),
   (90,4,28,7),(92,4,28,7),(93,4,28,7),(94,4,28,6),(96,4,28,6),(98,4,28,6),(100,4,28,6),(102,4,28,5),(105,4,28,5),
   (106,4,28,5),(108,4,28,5),(110,4,28,5),(112,4,28,5),(114,4,28,4),(118,4,28,4),(120,4,28,4),(122,4,28,4),
   (124,4,28,4),(126,4,28,4),(128,4,28,4),(130,4,28,4),(132,4,28,4),(136,4,28,3),(138,4,28,3),(140,4,28,3),
   (142,4,28,3),(144,4,28,3),(148,4,28,3),(150,4,28,3),(154,4,28,3),(156,4,28,3),(158,4,28,3),(30,4,30,474),
   (31,4,30,380),(32,4,30,309),(33,4,30,255),(34,4,30,213),(36,4,30,154),(37,4,30,133),(38,4,30,116),(40,4,30,90),
   (42,4,30,72),(44,4,30,59),(45,4,30,53),(46,4,30,49),(48,4,30,41),(49,4,30,38),(50,4,30,35),(52,4,30,31),
   (54,4,30,27),(56,4,30,24),(57,4,30,22),(58,4,30,21),(60,4,30,19),(61,4,30,18),(62,4,30,17),(64,4,30,16),
   (66,4,30,15),(68,4,30,13),(70,4,30,12),(72,4,30,12),(73,4,30,11),(74,4,30,11),(76,4,30,10),(78,4,30,9),
   (80,4,30,9),(81,4,30,9),(82,4,30,8),(84,4,30,8),(85,4,30,8),(86,4,30,8),(88,4,30,7),(90,4,30,7),(92,4,30,7),
   (93,4,30,6),(94,4,30,6),(96,4,30,6),(98,4,30,6),(100,4,30,6),(102,4,30,5),(105,4,30,5),(106,4,30,5),
   (108,4,30,5),(110,4,30,5),(112,4,30,5),(114,4,30,4),(118,4,30,4),(120,4,30,4),(122,4,30,4),(124,4,30,4),
   (126,4,30,4),(128,4,30,4),(130,4,30,4),(132,4,30,4),(136,4,30,3),(138,4,30,3),(140,4,30,3),(142,4,30,3),
   (144,4,30,3),(148,4,30,3),(150,4,30,3),(154,4,30,3),(156,4,30,3),(31,4,31,223),(31,4,32,365),(33,4,31,156),
   (34,4,31,133),(36,4,31,99),(37,4,31,87),(38,4,31,77),(40,4,31,61),(42,4,31,50),(44,4,31,41),(45,4,31,38),
   (46,4,31,35),(48,4,31,30),(49,4,31,28),(50,4,31,26),(52,4,31,23),(54,4,31,20),(56,4,31,18),(57,4,31,17),
   (58,4,31,16),(60,4,31,15),(61,4,31,14),(62,4,31,14),(64,4,31,12),(66,4,31,12),(68,4,31,11),(70,4,31,10),
   (72,4,31,9),(73,4,31,9),(74,4,31,9),(76,4,31,8),(78,4,31,8),(80,4,31,7),(81,4,31,7),(82,4,31,7),(84,4,31,7),
   (85,4,31,7),(86,4,31,6),(88,4,31,6),(90,4,31,6),(92,4,31,6),(94,4,31,5),(96,4,31,5),(98,4,31,5),(100,4,31,5),
   (102,4,31,5),(106,4,31,4),(108,4,31,4),(110,4,31,4),(112,4,31,4),(114,4,31,4),(118,4,31,4),(120,4,31,4),
   (122,4,31,4),(124,4,31,3),(31,4,126,16),(31,4,128,15)]

def d2_105 : PL :=
  [(31,4,130,14),(31,4,132,13),(31,4,136,11),(31,4,138,10),(31,4,140,9),(31,4,142,8),(31,4,144,8),(31,4,148,7),
   (31,4,150,6),(31,4,154,5),(31,4,156,5),(32,4,32,297),(33,4,32,246),(34,4,32,206),(36,4,32,149),(37,4,32,129),
   (38,4,32,112),(40,4,32,87),(42,4,32,70),(44,4,32,57),(45,4,32,52),(46,4,32,47),(48,4,32,40),(49,4,32,37),
   (50,4,32,34),(52,4,32,30),(54,4,32,26),(56,4,32,23),(57,4,32,22),(58,4,32,21),(60,4,32,19),(61,4,32,18),
   (62,4,32,17),(64,4,32,16),(66,4,32,14),(68,4,32,13),(70,4,32,12),(72,4,32,11),(73,4,32,11),(74,4,32,11),
   (76,4,32,10),(78,4,32,9),(80,4,32,9),(81,4,32,9),(82,4,32,8),(84,4,32,8),(85,4,32,8),(86,4,32,8),(88,4,32,7),
   (90,4,32,7),(92,4,32,7),(93,4,32,6),(94,4,32,6),(96,4,32,6),(98,4,32,6),(100,4,32,6),(102,4,32,5),(105,4,32,5),
   (106,4,32,5),(108,4,32,5),(110,4,32,5),(112,4,32,5),(114,4,32,4),(118,4,32,4),(120,4,32,4),(122,4,32,4),
   (124,4,32,4),(126,4,32,4),(128,4,32,4),(130,4,32,4),(132,4,32,3),(136,4,32,3),(138,4,32,3),(140,4,32,3),
   (142,4,32,3),(144,4,32,3),(148,4,32,3),(150,4,32,3),(154,4,32,3),(33,4,33,144),(33,4,34,236),(33,4,36,226),
   (37,4,33,81),(38,4,33,72),(40,4,33,57),(42,4,33,47),(44,4,33,39),(45,4,33,36),(46,4,33,33),(48,4,33,28),
   (49,4,33,26),(50,4,33,25),(52,4,33,22),(54,4,33,19),(56,4,33,17),(57,4,33,16),(58,4,33,16),(60,4,33,14),
   (61,4,33,14),(62,4,33,13),(64,4,33,12),(66,4,33,11),(68,4,33,10),(70,4,33,10),(72,4,33,9),(73,4,33,9),
   (74,4,33,8),(76,4,33,8),(78,4,33,8),(80,4,33,7),(81,4,33,7),(82,4,33,7),(84,4,33,6),(86,4,33,6),(88,4,33,6),
   (90,4,33,6),(92,4,33,5),(94,4,33,5),(96,4,33,5),(98,4,33,5),(100,4,33,5),(102,4,33,5),(106,4,33,4),
   (108,4,33,4),(110,4,33,4),(112,4,33,4),(114,4,33,4),(118,4,33,4),(120,4,33,4),(33,4,122,15),(33,4,124,14),
   (33,4,126,13),(33,4,128,12),(33,4,130,12),(33,4,132,11),(33,4,136,9),(33,4,138,9),(33,4,140,8),(33,4,142,7),
   (33,4,144,7),(33,4,148,6),(33,4,150,5),(33,4,154,5),(34,4,34,198),(36,4,34,144),(37,4,34,125),(38,4,34,109),
   (40,4,34,85),(42,4,34,68),(44,4,34,55),(45,4,34,50),(46,4,34,46),(48,4,34,39),(49,4,34,36),(50,4,34,34),
   (52,4,34,29),(54,4,34,26),(56,4,34,23),(57,4,34,22),(58,4,34,20),(60,4,34,18),(61,4,34,18),(62,4,34,17),
   (64,4,34,15),(66,4,34,14),(68,4,34,13),(70,4,34,12),(72,4,34,11),(73,4,34,11),(74,4,34,10),(76,4,34,10),
   (78,4,34,9),(80,4,34,9),(81,4,34,8),(82,4,34,8),(84,4,34,8),(85,4,34,8),(86,4,34,7),(88,4,34,7),(90,4,34,7),
   (92,4,34,6),(93,4,34,6),(94,4,34,6),(96,4,34,6),(98,4,34,6),(100,4,34,5),(102,4,34,5),(105,4,34,5),
   (106,4,34,5),(108,4,34,5),(110,4,34,5),(112,4,34,4),(114,4,34,4),(118,4,34,4),(120,4,34,4),(122,4,34,4),
   (124,4,34,4),(126,4,34,4),(128,4,34,4),(130,4,34,4)]

def d2_106 : PL :=
  [(132,4,34,3),(136,4,34,3),(138,4,34,3),(140,4,34,3),(142,4,34,3),(144,4,34,3),(148,4,34,3),(150,4,34,3),
   (36,4,36,139),(37,4,36,120),(38,4,36,105),(40,4,36,82),(42,4,36,66),(44,4,36,54),(45,4,36,49),(46,4,36,45),
   (48,4,36,38),(49,4,36,35),(50,4,36,33),(52,4,36,28),(54,4,36,25),(56,4,36,22),(57,4,36,21),(58,4,36,20),
   (60,4,36,18),(61,4,36,17),(62,4,36,16),(64,4,36,15),(66,4,36,14),(68,4,36,13),(70,4,36,12),(72,4,36,11),
   (73,4,36,11),(74,4,36,10),(76,4,36,10),(78,4,36,9),(80,4,36,9),(81,4,36,8),(82,4,36,8),(84,4,36,8),(85,4,36,7),
   (86,4,36,7),(88,4,36,7),(90,4,36,7),(92,4,36,6),(93,4,36,6),(94,4,36,6),(96,4,36,6),(98,4,36,6),(100,4,36,5),
   (102,4,36,5),(105,4,36,5),(106,4,36,5),(108,4,36,5),(110,4,36,5),(112,4,36,4),(114,4,36,4),(118,4,36,4),
   (120,4,36,4),(122,4,36,4),(124,4,36,4),(126,4,36,4),(128,4,36,4),(130,4,36,4),(132,4,36,3),(136,4,36,3),
   (138,4,36,3),(140,4,36,3),(142,4,36,3),(144,4,36,3),(148,4,36,3),(150,4,36,3),(37,4,37,70),(37,4,38,115),
   (37,4,40,111),(37,4,42,106),(44,4,37,35),(45,4,37,32),(46,4,37,30),(48,4,37,26),(49,4,37,24),(50,4,37,22),
   (52,4,37,20),(54,4,37,18),(56,4,37,16),(57,4,37,15),(58,4,37,14),(60,4,37,13),(61,4,37,13),(62,4,37,12),
   (64,4,37,11),(66,4,37,10),(68,4,37,10),(70,4,37,9),(72,4,37,8),(73,4,37,8),(74,4,37,8),(76,4,37,7),(78,4,37,7),
   (80,4,37,7),(82,4,37,6),(84,4,37,6),(86,4,37,6),(88,4,37,6),(90,4,37,5),(92,4,37,5),(37,4,94,27),(37,4,96,25),
   (37,4,98,24),(100,4,37,4),(102,4,37,4),(106,4,37,4),(108,4,37,4),(110,4,37,4),(37,4,112,16),(37,4,114,15),
   (37,4,118,13),(37,4,120,12),(37,4,122,11),(37,4,124,11),(37,4,126,10),(37,4,128,9),(37,4,130,9),(37,4,132,8),
   (37,4,136,7),(37,4,138,7),(37,4,140,6),(37,4,142,6),(37,4,144,6),(37,4,148,5),(37,4,150,5),(38,4,38,101),
   (40,4,38,79),(42,4,38,63),(44,4,38,52),(45,4,38,48),(46,4,38,44),(48,4,38,37),(49,4,38,34),(50,4,38,32),
   (52,4,38,28),(54,4,38,24),(56,4,38,22),(57,4,38,21),(58,4,38,19),(60,4,38,18),(61,4,38,17),(62,4,38,16),
   (64,4,38,15),(66,4,38,13),(68,4,38,12),(70,4,38,12),(72,4,38,11),(73,4,38,10),(74,4,38,10),(76,4,38,9),
   (78,4,38,9),(80,4,38,8),(81,4,38,8),(82,4,38,8),(84,4,38,8),(85,4,38,7),(86,4,38,7),(88,4,38,7),(90,4,38,7),
   (92,4,38,6),(93,4,38,6),(94,4,38,6),(96,4,38,6),(98,4,38,6),(100,4,38,5),(102,4,38,5),(105,4,38,5),
   (106,4,38,5),(108,4,38,5),(110,4,38,5),(112,4,38,4),(114,4,38,4),(118,4,38,4),(120,4,38,4),(122,4,38,4),
   (124,4,38,4),(126,4,38,4),(128,4,38,4),(130,4,38,3),(132,4,38,3),(136,4,38,3),(138,4,38,3),(140,4,38,3),
   (142,4,38,3),(144,4,38,3),(148,4,38,3),(40,4,40,76),(42,4,40,61),(44,4,40,50),(45,4,40,46),(46,4,40,42),
   (48,4,40,36),(49,4,40,33),(50,4,40,31)]

def d2_107 : PL :=
  [(52,4,40,27),(54,4,40,24),(56,4,40,21),(57,4,40,20),(58,4,40,19),(60,4,40,17),(61,4,40,16),(62,4,40,16),
   (64,4,40,14),(66,4,40,13),(68,4,40,12),(70,4,40,11),(72,4,40,11),(73,4,40,10),(74,4,40,10),(76,4,40,9),
   (78,4,40,9),(80,4,40,8),(81,4,40,8),(82,4,40,8),(84,4,40,7),(85,4,40,7),(86,4,40,7),(88,4,40,7),(90,4,40,6),
   (92,4,40,6),(93,4,40,6),(94,4,40,6),(96,4,40,6),(98,4,40,5),(100,4,40,5),(102,4,40,5),(105,4,40,5),
   (106,4,40,5),(108,4,40,5),(110,4,40,4),(112,4,40,4),(114,4,40,4),(118,4,40,4),(120,4,40,4),(122,4,40,4),
   (124,4,40,4),(126,4,40,4),(128,4,40,4),(130,4,40,3),(132,4,40,3),(136,4,40,3),(138,4,40,3),(140,4,40,3),
   (142,4,40,3),(144,4,40,3),(42,4,42,59),(44,4,42,49),(45,4,42,44),(46,4,42,41),(48,4,42,35),(49,4,42,32),
   (50,4,42,30),(52,4,42,26),(54,4,42,23),(56,4,42,21),(57,4,42,20),(58,4,42,19),(60,4,42,17),(61,4,42,16),
   (62,4,42,15),(64,4,42,14),(66,4,42,13),(68,4,42,12),(70,4,42,11),(72,4,42,10),(73,4,42,10),(74,4,42,10),
   (76,4,42,9),(78,4,42,9),(80,4,42,8),(81,4,42,8),(82,4,42,8),(84,4,42,7),(85,4,42,7),(86,4,42,7),(88,4,42,7),
   (90,4,42,6),(92,4,42,6),(93,4,42,6),(94,4,42,6),(96,4,42,6),(98,4,42,5),(100,4,42,5),(102,4,42,5),(105,4,42,5),
   (106,4,42,5),(108,4,42,5),(110,4,42,4),(112,4,42,4),(114,4,42,4),(118,4,42,4),(120,4,42,4),(122,4,42,4),
   (124,4,42,4),(126,4,42,4),(128,4,42,3),(130,4,42,3),(132,4,42,3),(136,4,42,3),(138,4,42,3),(140,4,42,3),
   (142,4,42,3),(144,4,42,3),(44,4,44,47),(45,4,44,43),(46,4,44,39),(48,4,44,34),(49,4,44,31),(50,4,44,29),
   (52,4,44,25),(54,4,44,23),(56,4,44,20),(57,4,44,19),(58,4,44,18),(60,4,44,16),(61,4,44,16),(62,4,44,15),
   (64,4,44,14),(66,4,44,13),(68,4,44,12),(70,4,44,11),(72,4,44,10),(73,4,44,10),(74,4,44,9),(76,4,44,9),
   (78,4,44,8),(80,4,44,8),(81,4,44,8),(82,4,44,8),(84,4,44,7),(85,4,44,7),(86,4,44,7),(88,4,44,7),(90,4,44,6),
   (92,4,44,6),(93,4,44,6),(94,4,44,6),(96,4,44,6),(98,4,44,5),(100,4,44,5),(102,4,44,5),(105,4,44,5),
   (106,4,44,5),(108,4,44,4),(110,4,44,4),(112,4,44,4),(114,4,44,4),(118,4,44,4),(120,4,44,4),(122,4,44,4),
   (124,4,44,4),(126,4,44,4),(128,4,44,3),(130,4,44,3),(132,4,44,3),(136,4,44,3),(138,4,44,3),(140,4,44,3),
   (45,4,45,25),(45,4,46,41),(45,4,48,40),(45,4,49,22),(45,4,50,39),(45,4,52,37),(45,4,54,36),(45,4,56,34),
   (57,4,45,13),(45,4,58,33),(45,4,60,32),(61,4,45,11),(45,4,62,30),(45,4,64,29),(45,4,66,28),(45,4,68,27),
   (45,4,70,26),(45,4,72,25),(45,4,74,23),(45,4,76,22),(45,4,78,21),(45,4,80,20),(45,4,82,20),(45,4,84,19),
   (45,4,86,18),(45,4,88,17),(45,4,90,16),(45,4,92,16),(45,4,94,15),(45,4,96,14),(45,4,98,13),(45,4,100,13),
   (45,4,102,12),(45,4,106,11),(45,4,108,11),(45,4,110,10)]

def d2_108 : PL :=
  [(45,4,112,10),(45,4,114,9),(45,4,118,8),(45,4,120,8),(45,4,122,7),(45,4,124,7),(45,4,126,7),(45,4,128,6),
   (45,4,130,6),(45,4,132,6),(45,4,136,5),(45,4,138,5),(45,4,140,5),(46,4,46,38),(48,4,46,33),(49,4,46,30),
   (50,4,46,28),(52,4,46,25),(54,4,46,22),(56,4,46,20),(57,4,46,18),(58,4,46,18),(60,4,46,16),(61,4,46,15),
   (62,4,46,15),(64,4,46,13),(66,4,46,12),(68,4,46,11),(70,4,46,11),(72,4,46,10),(73,4,46,10),(74,4,46,9),
   (76,4,46,9),(78,4,46,8),(80,4,46,8),(81,4,46,8),(82,4,46,7),(84,4,46,7),(85,4,46,7),(86,4,46,7),(88,4,46,6),
   (90,4,46,6),(92,4,46,6),(93,4,46,6),(94,4,46,6),(96,4,46,5),(98,4,46,5),(100,4,46,5),(102,4,46,5),(105,4,46,5),
   (106,4,46,5),(108,4,46,4),(110,4,46,4),(112,4,46,4),(114,4,46,4),(118,4,46,4),(120,4,46,4),(122,4,46,4),
   (124,4,46,4),(126,4,46,3),(128,4,46,3),(130,4,46,3),(132,4,46,3),(136,4,46,3),(138,4,46,3),(48,4,48,31),
   (49,4,48,29),(50,4,48,27),(52,4,48,24),(54,4,48,21),(56,4,48,19),(57,4,48,18),(58,4,48,17),(60,4,48,15),
   (61,4,48,15),(62,4,48,14),(64,4,48,13),(66,4,48,12),(68,4,48,11),(70,4,48,10),(72,4,48,10),(73,4,48,9),
   (74,4,48,9),(76,4,48,9),(78,4,48,8),(80,4,48,8),(81,4,48,7),(82,4,48,7),(84,4,48,7),(85,4,48,7),(86,4,48,7),
   (88,4,48,6),(90,4,48,6),(92,4,48,6),(93,4,48,6),(94,4,48,6),(96,4,48,5),(98,4,48,5),(100,4,48,5),(102,4,48,5),
   (105,4,48,5),(106,4,48,4),(108,4,48,4),(110,4,48,4),(112,4,48,4),(114,4,48,4),(118,4,48,4),(120,4,48,4),
   (122,4,48,4),(124,4,48,3),(126,4,48,3),(128,4,48,3),(130,4,48,3),(132,4,48,3),(136,4,48,3),(49,4,49,17),
   (49,4,50,28),(49,4,52,27),(49,4,54,26),(49,4,56,25),(57,4,49,11),(49,4,58,25),(49,4,60,24),(49,4,62,23),
   (49,4,64,22),(49,4,66,21),(49,4,68,20),(49,4,70,19),(49,4,72,19),(49,4,74,18),(49,4,76,17),(49,4,78,17),
   (49,4,80,16),(49,4,82,15),(49,4,84,15),(49,4,86,14),(49,4,88,13),(49,4,90,13),(49,4,92,12),(49,4,94,12),
   (49,4,96,11),(49,4,98,11),(49,4,100,10),(49,4,102,10),(49,4,106,9),(49,4,108,9),(49,4,110,8),(49,4,112,8),
   (49,4,114,8),(49,4,118,7),(49,4,120,7),(49,4,122,6),(49,4,124,6),(49,4,126,6),(49,4,128,5),(49,4,130,5),
   (49,4,132,5),(50,4,50,26),(50,4,52,26),(54,4,50,21),(56,4,50,18),(57,4,50,17),(58,4,50,17),(60,4,50,15),
   (61,4,50,14),(62,4,50,14),(64,4,50,13),(66,4,50,12),(68,4,50,11),(70,4,50,10),(72,4,50,9),(73,4,50,9),
   (74,4,50,9),(76,4,50,8),(78,4,50,8),(80,4,50,7),(81,4,50,7),(82,4,50,7),(84,4,50,7),(85,4,50,7),(86,4,50,6),
   (88,4,50,6),(90,4,50,6),(92,4,50,6),(93,4,50,6),(94,4,50,5),(96,4,50,5),(98,4,50,5),(100,4,50,5),(102,4,50,5),
   (106,4,50,4),(108,4,50,4),(110,4,50,4),(112,4,50,4),(114,4,50,4),(118,4,50,4),(120,4,50,4),(122,4,50,4),
   (124,4,50,3),(126,4,50,3)]

def d2_109 : PL :=
  [(128,4,50,3),(130,4,50,3),(132,4,50,3),(52,4,52,22),(52,4,54,22),(56,4,52,18),(57,4,52,17),(58,4,52,16),
   (60,4,52,15),(61,4,52,14),(62,4,52,13),(64,4,52,12),(66,4,52,11),(68,4,52,11),(70,4,52,10),(72,4,52,9),
   (73,4,52,9),(74,4,52,9),(76,4,52,8),(78,4,52,8),(80,4,52,7),(81,4,52,7),(82,4,52,7),(84,4,52,7),(85,4,52,6),
   (86,4,52,6),(88,4,52,6),(90,4,52,6),(92,4,52,6),(93,4,52,5),(94,4,52,5),(96,4,52,5),(98,4,52,5),(100,4,52,5),
   (102,4,52,5),(106,4,52,4),(108,4,52,4),(110,4,52,4),(112,4,52,4),(114,4,52,4),(118,4,52,4),(120,4,52,4),
   (122,4,52,3),(124,4,52,3),(126,4,52,3),(128,4,52,3),(130,4,52,3),(54,4,54,19),(56,4,54,17),(57,4,54,16),
   (58,4,54,16),(60,4,54,14),(61,4,54,14),(62,4,54,13),(64,4,54,12),(66,4,54,11),(68,4,54,10),(70,4,54,10),
   (72,4,54,9),(73,4,54,9),(74,4,54,8),(76,4,54,8),(78,4,54,8),(80,4,54,7),(81,4,54,7),(82,4,54,7),(84,4,54,6),
   (85,4,54,6),(86,4,54,6),(88,4,54,6),(90,4,54,6),(92,4,54,5),(93,4,54,5),(94,4,54,5),(96,4,54,5),(98,4,54,5),
   (100,4,54,5),(102,4,54,5),(106,4,54,4),(108,4,54,4),(110,4,54,4),(112,4,54,4),(114,4,54,4),(118,4,54,4),
   (120,4,54,4),(122,4,54,3),(124,4,54,3),(126,4,54,3),(128,4,54,3),(56,4,56,17),(57,4,56,16),(56,4,58,16),
   (56,4,60,16),(61,4,56,13),(56,4,62,15),(64,4,56,12),(66,4,56,11),(68,4,56,10),(70,4,56,9),(72,4,56,9),
   (73,4,56,9),(74,4,56,8),(76,4,56,8),(78,4,56,7),(80,4,56,7),(81,4,56,7),(82,4,56,7),(84,4,56,6),(85,4,56,6),
   (86,4,56,6),(88,4,56,6),(90,4,56,6),(92,4,56,5),(93,4,56,5),(94,4,56,5),(96,4,56,5),(98,4,56,5),(100,4,56,5),
   (102,4,56,4),(106,4,56,4),(108,4,56,4),(110,4,56,4),(112,4,56,4),(114,4,56,4),(118,4,56,4),(120,4,56,3),
   (122,4,56,3),(124,4,56,3),(126,4,56,3),(57,4,58,15),(57,4,60,15),(57,4,62,15),(57,4,64,14),(57,4,66,14),
   (57,4,68,13),(57,4,70,13),(57,4,72,12),(57,4,74,12),(57,4,76,11),(57,4,78,11),(57,4,80,11),(57,4,82,10),
   (57,4,84,10),(57,4,86,10),(57,4,88,9),(57,4,90,9),(57,4,92,9),(57,4,94,8),(57,4,96,8),(57,4,98,8),(57,4,100,7),
   (57,4,102,7),(57,4,106,7),(57,4,108,6),(57,4,110,6),(57,4,112,6),(57,4,114,6),(57,4,118,5),(57,4,120,5),
   (57,4,122,5),(57,4,124,5),(58,4,58,15),(58,4,60,14),(61,4,58,13),(62,4,58,12),(64,4,58,11),(66,4,58,11),
   (68,4,58,10),(70,4,58,9),(72,4,58,9),(73,4,58,8),(74,4,58,8),(76,4,58,8),(78,4,58,7),(58,4,80,10),(81,4,58,7),
   (58,4,82,10),(84,4,58,6),(85,4,58,6),(86,4,58,6),(88,4,58,6),(90,4,58,5),(92,4,58,5),(93,4,58,5),(94,4,58,5),
   (96,4,58,5),(98,4,58,5),(100,4,58,5),(102,4,58,4),(106,4,58,4),(108,4,58,4),(110,4,58,4),(112,4,58,4),
   (114,4,58,4),(118,4,58,3),(120,4,58,3),(122,4,58,3),(60,4,60,13),(61,4,60,12),(62,4,60,12)]

def d2_110 : PL :=
  [(60,4,64,12),(66,4,60,10),(68,4,60,10),(70,4,60,9),(72,4,60,8),(73,4,60,8),(60,4,74,10),(60,4,76,10),
   (60,4,78,10),(60,4,80,9),(81,4,60,7),(82,4,60,6),(84,4,60,6),(85,4,60,6),(86,4,60,6),(88,4,60,6),(90,4,60,5),
   (92,4,60,5),(93,4,60,5),(94,4,60,5),(96,4,60,5),(98,4,60,5),(100,4,60,4),(102,4,60,4),(106,4,60,4),
   (108,4,60,4),(110,4,60,4),(112,4,60,4),(114,4,60,4),(118,4,60,3),(120,4,60,3),(61,4,62,12),(61,4,64,12),
   (61,4,66,11),(61,4,68,11),(61,4,70,11),(61,4,72,10),(61,4,74,10),(61,4,76,10),(61,4,78,9),(61,4,80,9),
   (61,4,82,9),(61,4,84,9),(61,4,86,8),(61,4,88,8),(61,4,90,8),(61,4,92,7),(61,4,94,7),(61,4,96,7),(61,4,98,7),
   (61,4,100,6),(61,4,102,6),(61,4,106,6),(61,4,108,6),(61,4,110,5),(61,4,112,5),(61,4,114,5),(61,4,118,5),
   (62,4,62,12),(62,4,64,11),(66,4,62,10),(68,4,62,9),(62,4,70,10),(62,4,72,10),(73,4,62,8),(62,4,74,10),
   (62,4,76,9),(62,4,78,9),(62,4,80,9),(81,4,62,6),(82,4,62,6),(84,4,62,6),(85,4,62,6),(86,4,62,6),(88,4,62,5),
   (90,4,62,5),(92,4,62,5),(93,4,62,5),(94,4,62,5),(96,4,62,5),(62,4,98,6),(100,4,62,4),(102,4,62,4),(106,4,62,4),
   (108,4,62,4),(110,4,62,4),(112,4,62,4),(114,4,62,4),(118,4,62,3),(64,4,64,10),(64,4,66,10),(64,4,68,10),
   (64,4,70,10),(64,4,72,9),(73,4,64,8),(64,4,74,9),(64,4,76,9),(64,4,78,8),(80,4,64,6),(81,4,64,6),(82,4,64,6),
   (84,4,64,6),(85,4,64,6),(86,4,64,6),(88,4,64,5),(90,4,64,5),(92,4,64,5),(93,4,64,5),(94,4,64,5),(64,4,96,6),
   (98,4,64,4),(100,4,64,4),(102,4,64,4),(106,4,64,4),(108,4,64,4),(110,4,64,4),(112,4,64,4),(114,4,64,3),
   (66,4,66,9),(66,4,68,9),(66,4,70,9),(66,4,72,9),(73,4,66,8),(66,4,74,8),(66,4,76,8),(66,4,78,8),(80,4,66,6),
   (81,4,66,6),(82,4,66,6),(84,4,66,6),(85,4,66,6),(86,4,66,5),(88,4,66,5),(90,4,66,5),(66,4,92,6),(93,4,66,5),
   (66,4,94,6),(96,4,66,4),(98,4,66,4),(100,4,66,4),(102,4,66,4),(106,4,66,4),(108,4,66,4),(110,4,66,4),
   (112,4,66,4),(68,4,68,9),(68,4,70,8),(68,4,72,8),(73,4,68,7),(68,4,74,8),(68,4,76,8),(78,4,68,6),(80,4,68,6),
   (81,4,68,6),(82,4,68,6),(84,4,68,6),(85,4,68,5),(86,4,68,5),(68,4,88,6),(68,4,90,6),(68,4,92,6),(93,4,68,5),
   (68,4,94,6),(96,4,68,4),(98,4,68,4),(100,4,68,4),(102,4,68,4),(106,4,68,4),(108,4,68,4),(70,4,70,8),
   (70,4,72,8),(73,4,70,7),(70,4,74,7),(70,4,76,7),(78,4,70,6),(80,4,70,6),(81,4,70,6),(82,4,70,6),(70,4,84,6),
   (85,4,70,5),(70,4,86,6),(70,4,88,6),(70,4,90,6),(70,4,92,6),(93,4,70,5),(94,4,70,4),(96,4,70,4),(98,4,70,4),
   (100,4,70,4),(102,4,70,4),(106,4,70,4),(72,4,72,7),(73,4,72,7),(72,4,74,7),(76,4,72,6),(78,4,72,6),(72,4,80,6),
   (81,4,72,6),(72,4,82,6),(72,4,84,6)]

def d2_111 : PL :=
  [(85,4,72,5),(72,4,86,6),(72,4,88,6),(72,4,90,6),(72,4,92,5),(94,4,72,4),(96,4,72,4),(98,4,72,4),(100,4,72,4),
   (102,4,72,4),(73,4,74,7),(73,4,76,7),(73,4,78,6),(73,4,80,6),(73,4,82,6),(73,4,84,6),(73,4,86,6),(73,4,88,6),
   (73,4,90,5),(73,4,92,5),(73,4,94,5),(73,4,96,5),(73,4,98,5),(73,4,100,5),(73,4,102,5),(74,4,74,7),(74,4,76,6),
   (74,4,78,6),(74,4,80,6),(81,4,74,6),(74,4,82,6),(74,4,84,6),(85,4,74,5),(74,4,86,6),(74,4,88,5),(74,4,90,5),
   (92,4,74,4),(94,4,74,4),(96,4,74,4),(98,4,74,4),(100,4,74,4),(76,4,76,6),(76,4,78,6),(76,4,80,6),(81,4,76,5),
   (76,4,82,6),(76,4,84,5),(85,4,76,5),(76,4,86,5),(76,4,88,5),(90,4,76,4),(92,4,76,4),(94,4,76,4),(96,4,76,4),
   (78,4,78,6),(78,4,80,5),(81,4,78,5),(78,4,82,5),(78,4,84,5),(85,4,78,5),(78,4,86,5),(78,4,88,5),(90,4,78,4),
   (92,4,78,4),(94,4,78,4),(80,4,80,5),(81,4,80,5),(80,4,82,5),(80,4,84,5),(85,4,80,5),(80,4,86,5),(88,4,80,4),
   (90,4,80,4),(81,4,82,5),(81,4,84,5),(81,4,86,5),(81,4,88,5),(81,4,90,5),(82,4,82,5),(82,4,84,5),(85,4,82,5),
   (82,4,86,5),(88,4,82,4),(84,4,84,5)]

def d2_112 : HL :=
  [[(5,5,5,1,2,215,1),(5,5,5,2,1,215,1)],
   [(5,5,6,1,2,251,1),(5,5,6,2,1,251,1),(6,5,5,1,2,251,1),(6,5,5,2,1,251,1)],
   [(5,5,7,1,2,287,1),(5,5,7,2,1,287,1),(7,5,5,1,2,287,1),(7,5,5,2,1,287,1)],
   [(5,5,8,1,2,323,1),(5,5,8,2,1,323,1),(8,5,5,1,2,323,1),(8,5,5,2,1,323,1)]]

def d2_113 : HL :=
  [[(5,5,9,1,2,359,1),(5,5,9,2,1,359,1),(9,5,5,1,2,359,1),(9,5,5,2,1,359,1)],
   [(5,5,10,1,2,395,1),(5,5,10,2,1,395,1),(10,5,5,1,2,395,1),(10,5,5,2,1,395,1)],
   [(5,5,11,1,2,431,1),(5,5,11,2,1,431,1),(11,5,5,1,2,431,1),(11,5,5,2,1,431,1)],
   [(5,5,12,1,2,467,1),(5,5,12,2,1,467,1),(12,5,5,1,2,467,1),(12,5,5,2,1,467,1)]]

def d2_114 : HL :=
  [[(5,5,13,1,2,503,1),(5,5,13,2,1,503,1),(13,5,5,1,2,503,1),(13,5,5,2,1,503,1)],
   [(5,5,14,1,2,539,1),(5,5,14,2,1,539,1),(14,5,5,1,2,539,1),(14,5,5,2,1,539,1)],
   [(5,5,15,1,2,575,1),(5,5,15,2,1,575,1),(15,5,5,1,2,575,1),(15,5,5,2,1,575,1)],
   [(5,5,16,1,2,611,1),(5,5,16,2,1,611,1),(16,5,5,1,2,611,1),(16,5,5,2,1,611,1)]]

def d2_115 : HL :=
  [[(5,5,17,1,2,647,1),(5,5,17,2,1,647,1),(17,5,5,1,2,647,1),(17,5,5,2,1,647,1)],
   [(5,5,18,1,2,683,1),(5,5,18,2,1,683,1),(18,5,5,1,2,683,1),(18,5,5,2,1,683,1)],
   [(19,5,5,0,1,267,0),(5,5,19,2,1,719,1),(19,5,5,1,0,267,0),(19,5,5,1,2,719,1),(19,5,5,2,1,719,1)],
   [(20,5,5,0,1,185,0),(5,5,20,2,1,755,1),(20,5,5,1,0,185,0),(20,5,5,1,2,755,1),(20,5,5,2,1,755,1)]]

def d2_116 : HL :=
  [[(21,5,5,0,1,135,0),(5,5,21,2,1,791,1),(21,5,5,1,0,135,0),(21,5,5,1,2,791,1),(21,5,5,2,1,791,1)],
   [(22,5,5,0,1,102,0),(5,5,22,2,1,827,1),(22,5,5,1,0,102,0),(22,5,5,1,2,827,1),(22,5,5,2,1,827,1)]]

def d2_117 : PL :=
  [(24,5,5,521),(25,5,5,387),(26,5,5,295),(27,5,5,231),(28,5,5,185),(30,5,5,124),(31,5,5,104),(32,5,5,89),
   (33,5,5,76),(34,5,5,66),(36,5,5,51),(37,5,5,46),(38,5,5,41),(40,5,5,34),(42,5,5,28),(44,5,5,24),(45,5,5,22),
   (46,5,5,21),(48,5,5,18),(49,5,5,17),(50,5,5,16),(52,5,5,14),(54,5,5,13),(56,5,5,12),(57,5,5,11),(58,5,5,11),
   (60,5,5,10),(61,5,5,9),(62,5,5,9),(64,5,5,8),(66,5,5,8),(68,5,5,7),(70,5,5,7),(72,5,5,7),(73,5,5,6),(74,5,5,6),
   (76,5,5,6),(78,5,5,6),(80,5,5,5),(81,5,5,5),(82,5,5,5),(84,5,5,5),(85,5,5,5),(86,5,5,5),(88,5,5,4),(90,5,5,4),
   (92,5,5,4),(94,5,5,4),(96,5,5,4),(100,5,5,4),(102,5,5,4),(106,5,5,3),(108,5,5,3),(110,5,5,3),(112,5,5,3),
   (114,5,5,3),(118,5,5,3),(120,5,5,3),(122,5,5,3),(124,5,5,3),(126,5,5,3),(128,5,5,3),(130,5,5,3)]

def d2_118 : HL :=
  [[(5,6,6,1,2,293,1),(5,6,6,2,1,293,1),(6,5,6,1,2,293,1),(6,5,6,2,1,293,1)],
   [(5,6,7,1,2,335,1),(5,6,7,2,1,335,1),(6,5,7,1,2,335,1),(7,5,6,1,2,335,1),(6,5,7,2,1,335,1),(7,5,6,2,1,335,1)],
   [(5,6,8,1,2,377,1),(5,6,8,2,1,377,1),(6,5,8,1,2,377,1),(8,5,6,1,2,377,1),(6,5,8,2,1,377,1),(8,5,6,2,1,377,1)],
   [(5,6,9,1,2,419,1),(5,6,9,2,1,419,1),(6,5,9,1,2,419,1),(9,5,6,1,2,419,1),(6,5,9,2,1,419,1),(9,5,6,2,1,419,1)]]

def d2_119 : HL :=
  [[(5,6,10,1,2,461,1),(5,6,10,2,1,461,1),(6,5,10,1,2,461,1),(10,5,6,1,2,461,1),(6,5,10,2,1,461,1),(10,5,6,2,1,461,1)],
   [(5,6,11,1,2,503,1),(5,6,11,2,1,503,1),(6,5,11,1,2,503,1),(11,5,6,1,2,503,1),(6,5,11,2,1,503,1),(11,5,6,2,1,503,1)],
   [(5,6,12,1,2,545,1),(5,6,12,2,1,545,1),(6,5,12,1,2,545,1),(12,5,6,1,2,545,1),(6,5,12,2,1,545,1),(12,5,6,2,1,545,1)],
   [(5,6,13,1,2,587,1),(5,6,13,2,1,587,1),(6,5,13,1,2,587,1),(13,5,6,1,2,587,1),(6,5,13,2,1,587,1),(13,5,6,2,1,587,1)]]

def d2_120 : HL :=
  [[(5,6,14,1,2,629,1),(5,6,14,2,1,629,1),(6,5,14,1,2,629,1),(14,5,6,1,2,629,1),(6,5,14,2,1,629,1),(14,5,6,2,1,629,1)],
   [(15,5,6,0,1,619,0),(15,5,6,0,2,619,0),(15,5,6,1,0,1443,0),(15,5,6,1,2,671,1),(6,5,15,2,1,671,1),(15,5,6,2,1,671,1)],
   [(5,6,16,1,2,713,1),(5,6,16,2,1,713,1),(6,5,16,1,2,713,1),(16,5,6,1,2,713,1),(6,5,16,2,1,713,1),(16,5,6,2,1,713,1)],
   [(17,5,6,0,1,209,0),(17,5,6,0,2,209,0),(17,5,6,1,0,423,0),(17,5,6,1,2,423,1),(6,5,17,2,1,755,1),(17,5,6,2,1,755,1)]]

def d2_121 : HL :=
  [[(18,5,6,0,1,139,0),(18,5,6,0,2,139,0),(18,5,6,1,0,266,0),(18,5,6,1,2,266,1),(6,5,18,2,1,797,1),(18,5,6,2,1,797,1)],
   [(19,5,6,0,1,98,0),(19,5,6,0,2,98,0),(19,5,6,1,0,179,0),(19,5,6,1,2,179,1),(19,5,6,2,0,1743,0),(19,5,6,2,1,839,1)],
   [(20,5,6,0,1,72,0),(20,5,6,0,2,72,0),(20,5,6,1,0,127,0),(20,5,6,1,2,127,1),(6,5,20,2,1,881,1),(20,5,6,2,1,881,1)]]

def d2_122 : PL :=
  [(21,5,6,700),(22,5,6,481),(24,5,6,257),(25,5,6,197),(26,5,6,155),(27,5,6,125),(28,5,6,102),(30,5,6,72),
   (31,5,6,61),(32,5,6,53),(33,5,6,46),(34,5,6,41),(36,5,6,33),(37,5,6,29),(38,5,6,27),(40,5,6,22),(42,5,6,19),
   (44,5,6,16),(45,5,6,15),(46,5,6,14),(48,5,6,13),(49,5,6,12),(50,5,6,11),(52,5,6,10),(54,5,6,9),(56,5,6,9),
   (57,5,6,8),(58,5,6,8),(60,5,6,7),(61,5,6,7),(62,5,6,7),(64,5,6,6),(66,5,6,6),(68,5,6,6),(70,5,6,5),(72,5,6,5),
   (73,5,6,5),(74,5,6,5),(76,5,6,5),(78,5,6,4),(80,5,6,4),(82,5,6,4),(84,5,6,4),(86,5,6,4),(88,5,6,4),(90,5,6,4),
   (92,5,6,3),(94,5,6,3),(96,5,6,3),(100,5,6,3),(102,5,6,3),(106,5,6,3),(108,5,6,3),(110,5,6,3),(112,5,6,3),
   (114,5,6,3)]

def d2_123 : HL :=
  [[(5,7,7,1,2,383,1),(5,7,7,2,1,383,1),(7,5,7,1,2,383,1),(7,5,7,2,1,383,1)],
   [(5,7,8,1,2,431,1),(5,7,8,2,1,431,1),(7,5,8,1,2,431,1),(8,5,7,1,2,431,1),(7,5,8,2,1,431,1),(8,5,7,2,1,431,1)],
   [(5,7,9,1,2,479,1),(5,7,9,2,1,479,1),(7,5,9,1,2,479,1),(9,5,7,1,2,479,1),(7,5,9,2,1,479,1),(9,5,7,2,1,479,1)],
   [(5,7,10,1,2,527,1),(5,7,10,2,1,527,1),(7,5,10,1,2,527,1),(10,5,7,1,2,527,1),(7,5,10,2,1,527,1),(10,5,7,2,1,527,1)]]

def d2_124 : HL :=
  [[(5,7,11,1,2,575,1),(5,7,11,2,1,575,1),(7,5,11,1,2,575,1),(11,5,7,1,2,575,1),(7,5,11,2,1,575,1),(11,5,7,2,1,575,1)],
   [(5,7,12,1,2,623,1),(5,7,12,2,1,623,1),(7,5,12,1,2,623,1),(12,5,7,1,2,623,1),(7,5,12,2,1,623,1),(12,5,7,2,1,623,1)],
   [(5,7,13,1,2,671,1),(5,7,13,2,1,671,1),(7,5,13,1,2,671,1),(13,5,7,1,2,671,1),(7,5,13,2,1,671,1),(13,5,7,2,1,671,1)],
   [(5,7,14,1,2,719,1),(5,7,14,2,1,719,1),(7,5,14,1,2,719,1),(14,5,7,1,2,719,1),(7,5,14,2,1,719,1),(14,5,7,2,1,719,1)]]

def d2_125 : HL :=
  [[(15,5,7,0,1,583,0),(15,5,7,0,2,583,0),(7,5,15,1,2,767,1),(15,5,7,1,2,767,1),(7,5,15,2,1,767,1),(15,5,7,2,1,767,1)],
   [(16,5,7,0,1,323,0),(16,5,7,0,2,323,0),(7,5,16,1,2,815,1),(16,5,7,1,2,706,1),(7,5,16,2,1,815,1),(16,5,7,2,1,815,1)],
   [(17,5,7,0,1,199,0),(17,5,7,0,2,199,0),(17,5,7,1,0,408,0),(17,5,7,1,2,408,1),(7,5,17,2,1,863,1),(17,5,7,2,1,863,1)],
   [(18,5,7,0,1,133,0),(18,5,7,0,2,133,0),(18,5,7,1,0,257,0),(18,5,7,1,2,257,1),(7,5,18,2,1,911,1),(18,5,7,2,1,911,1)]]

def d2_126 : HL :=
  [[(19,5,7,0,1,94,0),(19,5,7,0,2,94,0),(19,5,7,1,0,174,0),(19,5,7,1,2,174,1),(7,5,19,2,1,959,1),(19,5,7,2,1,959,1)],
   [(20,5,7,0,1,70,0),(20,5,7,0,2,70,0),(20,5,7,1,0,124,0),(20,5,7,1,2,124,1),(7,5,20,2,1,1007,1),(20,5,7,2,1,1007,1)]]

def d2_127 : PL :=
  [(21,5,7,705),(22,5,7,485),(24,5,7,259),(25,5,7,198),(26,5,7,156),(27,5,7,125),(28,5,7,103),(30,5,7,72),
   (31,5,7,62),(32,5,7,53),(33,5,7,47),(34,5,7,41),(36,5,7,33),(37,5,7,30),(38,5,7,27),(40,5,7,22),(42,5,7,19),
   (44,5,7,17),(45,5,7,15),(46,5,7,14),(48,5,7,13),(49,5,7,12),(50,5,7,11),(52,5,7,10),(54,5,7,9),(56,5,7,9),
   (57,5,7,8),(58,5,7,8),(60,5,7,7),(61,5,7,7),(62,5,7,7),(64,5,7,6),(66,5,7,6),(68,5,7,6),(70,5,7,5),(72,5,7,5),
   (73,5,7,5),(74,5,7,5),(76,5,7,5),(78,5,7,4),(80,5,7,4),(82,5,7,4),(84,5,7,4),(86,5,7,4),(88,5,7,4),(90,5,7,4),
   (92,5,7,3),(94,5,7,3),(96,5,7,3),(100,5,7,3),(102,5,7,3),(106,5,7,3),(108,5,7,3),(110,5,7,3),(112,5,7,3),
   (114,5,7,3)]

def d2_128 : HL :=
  [[(5,8,8,1,2,485,1),(5,8,8,2,1,485,1),(8,5,8,1,2,485,1),(8,5,8,2,1,485,1)],
   [(5,8,9,1,2,539,1),(5,8,9,2,1,539,1),(8,5,9,1,2,539,1),(9,5,8,1,2,539,1),(8,5,9,2,1,539,1),(9,5,8,2,1,539,1)],
   [(5,8,10,1,2,593,1),(5,8,10,2,1,593,1),(8,5,10,1,2,593,1),(10,5,8,1,2,593,1),(8,5,10,2,1,593,1),(10,5,8,2,1,593,1)],
   [(5,8,11,1,2,647,1),(5,8,11,2,1,647,1),(8,5,11,1,2,647,1),(11,5,8,1,2,647,1),(8,5,11,2,1,647,1),(11,5,8,2,1,647,1)]]

def d2_129 : HL :=
  [[(5,8,12,1,2,701,1),(5,8,12,2,1,701,1),(8,5,12,1,2,701,1),(12,5,8,1,2,701,1),(8,5,12,2,1,701,1),(12,5,8,2,1,701,1)],
   [(5,8,13,1,2,755,1),(5,8,13,2,1,755,1),(8,5,13,1,2,755,1),(13,5,8,1,2,755,1),(8,5,13,2,1,755,1),(13,5,8,2,1,755,1)],
   [(5,8,14,1,2,809,1),(5,8,14,2,1,809,1),(8,5,14,1,2,809,1),(14,5,8,1,2,809,1),(8,5,14,2,1,809,1),(14,5,8,2,1,809,1)],
   [(15,5,8,0,1,606,0),(15,5,8,0,2,606,0),(15,5,8,1,0,1453,0),(15,5,8,1,2,863,1),(8,5,15,2,1,863,1),(15,5,8,2,1,863,1)]]

def d2_130 : HL :=
  [[(16,5,8,0,1,335,0),(16,5,8,0,2,335,0),(16,5,8,1,0,741,0),(16,5,8,1,2,741,1),(8,5,16,2,1,917,1),(16,5,8,2,1,917,1)],
   [(17,5,8,0,1,206,0),(17,5,8,0,2,206,0),(17,5,8,1,0,425,0),(17,5,8,1,2,425,1),(8,5,17,2,1,971,1),(17,5,8,2,1,971,1)],
   [(18,5,8,0,1,137,0),(18,5,8,0,2,137,0),(18,5,8,1,0,267,0),(18,5,8,1,2,267,1),(8,5,18,2,1,1025,1),(18,5,8,2,1,1025,1)],
   [(19,5,8,0,1,96,0),(19,5,8,0,2,96,0),(19,5,8,1,0,180,0),(19,5,8,1,2,180,1),(19,5,8,2,0,1893,0),(19,5,8,2,1,1079,1)]]

def d2_131 : HL :=
  [[(20,5,8,0,1,71,0),(20,5,8,0,2,71,0),(20,5,8,1,0,128,0),(20,5,8,1,2,128,1),(8,5,20,2,1,1133,1),(20,5,8,2,1,1133,1)]]

def d2_132 : PL :=
  [(21,5,8,751),(22,5,8,515),(24,5,8,273),(25,5,8,209),(26,5,8,164),(27,5,8,131),(28,5,8,107),(30,5,8,75),
   (31,5,8,64),(32,5,8,55),(33,5,8,48),(34,5,8,43),(36,5,8,34),(37,5,8,30),(38,5,8,28),(40,5,8,23),(42,5,8,20),
   (44,5,8,17),(45,5,8,16),(46,5,8,15),(48,5,8,13),(49,5,8,12),(50,5,8,12),(52,5,8,11),(54,5,8,10),(56,5,8,9),
   (57,5,8,8),(58,5,8,8),(60,5,8,8),(61,5,8,7),(62,5,8,7),(64,5,8,7),(66,5,8,6),(68,5,8,6),(70,5,8,5),(72,5,8,5),
   (73,5,8,5),(74,5,8,5),(76,5,8,5),(78,5,8,5),(80,5,8,4),(82,5,8,4),(84,5,8,4),(86,5,8,4),(88,5,8,4),(90,5,8,4),
   (92,5,8,3),(94,5,8,3),(96,5,8,3),(100,5,8,3),(102,5,8,3),(106,5,8,3),(108,5,8,3),(110,5,8,3),(112,5,8,3),
   (114,5,8,3)]

def d2_133 : HL :=
  [[(5,9,9,1,2,599,1),(5,9,9,2,1,599,1),(9,5,9,1,2,599,1),(9,5,9,2,1,599,1)],
   [(5,9,10,1,2,659,1),(5,9,10,2,1,659,1),(9,5,10,1,2,659,1),(10,5,9,1,2,659,1),(9,5,10,2,1,659,1),(10,5,9,2,1,659,1)],
   [(5,9,11,1,2,719,1),(5,9,11,2,1,719,1),(9,5,11,1,2,719,1),(11,5,9,1,2,719,1),(9,5,11,2,1,719,1),(11,5,9,2,1,719,1)],
   [(5,9,12,1,2,779,1),(5,9,12,2,1,779,1),(9,5,12,1,2,779,1),(12,5,9,1,2,779,1),(9,5,12,2,1,779,1),(12,5,9,2,1,779,1)]]

def d2_134 : HL :=
  [[(5,9,13,1,2,839,1),(5,9,13,2,1,839,1),(9,5,13,1,2,839,1),(13,5,9,1,2,839,1),(9,5,13,2,1,839,1),(13,5,9,2,1,839,1)],
   [(5,9,14,1,2,899,1),(5,9,14,2,1,899,1),(9,5,14,1,2,899,1),(14,5,9,1,2,899,1),(9,5,14,2,1,899,1),(14,5,9,2,1,899,1)],
   [(15,5,9,0,1,497,0),(15,5,9,0,2,497,0),(9,5,15,1,2,959,1),(15,5,9,1,2,959,1),(9,5,15,2,1,959,1),(15,5,9,2,1,959,1)],
   [(16,5,9,0,1,280,0),(16,5,9,0,2,280,0),(9,5,16,1,2,1019,1),(16,5,9,1,2,626,1),(9,5,16,2,1,1019,1),(16,5,9,2,1,1019,1)]]

def d2_135 : HL :=
  [[(17,5,9,0,1,175,0),(17,5,9,0,2,175,0),(17,5,9,1,0,365,0),(17,5,9,1,2,365,1),(9,5,17,2,1,1079,1),(17,5,9,2,1,1079,1)],
   [(18,5,9,0,1,118,0),(18,5,9,0,2,118,0),(18,5,9,1,0,232,0),(18,5,9,1,2,232,1),(9,5,18,2,1,1139,1),(18,5,9,2,1,1139,1)],
   [(19,5,9,0,1,84,0),(19,5,9,0,2,84,0),(19,5,9,1,0,158,0),(19,5,9,1,2,158,1),(9,5,19,2,1,1199,1),(19,5,9,2,1,1199,1)],
   [(20,5,9,0,1,63,0),(20,5,9,0,2,63,0),(20,5,9,1,0,113,0),(20,5,9,1,2,113,1),(9,5,20,2,1,1259,1),(20,5,9,2,1,1055,1)]]

def d2_136 : PL :=
  [(21,5,9,691),(22,5,9,476),(24,5,9,254),(25,5,9,195),(26,5,9,153),(27,5,9,123),(28,5,9,101),(30,5,9,71),
   (31,5,9,61),(32,5,9,53),(33,5,9,46),(34,5,9,41),(36,5,9,32),(37,5,9,29),(38,5,9,27),(40,5,9,22),(42,5,9,19),
   (44,5,9,16),(45,5,9,15),(46,5,9,14),(48,5,9,13),(49,5,9,12),(50,5,9,11),(52,5,9,10),(54,5,9,9),(56,5,9,9),
   (57,5,9,8),(58,5,9,8),(60,5,9,7),(61,5,9,7),(62,5,9,7),(64,5,9,6),(66,5,9,6),(68,5,9,6),(70,5,9,5),(72,5,9,5),
   (73,5,9,5),(74,5,9,5),(76,5,9,5),(78,5,9,4),(80,5,9,4),(82,5,9,4),(84,5,9,4),(86,5,9,4),(88,5,9,4),(90,5,9,4),
   (92,5,9,3),(94,5,9,3),(96,5,9,3),(100,5,9,3),(102,5,9,3),(106,5,9,3),(108,5,9,3),(110,5,9,3),(9,5,112,13),
   (9,5,114,6)]

def d2_137 : HL :=
  [[(5,10,10,1,2,725,1),(5,10,10,2,1,725,1),(10,5,10,1,2,725,1),(10,5,10,2,1,725,1)],
   [(5,10,11,1,2,791,1),(5,10,11,2,1,791,1),(10,5,11,1,2,791,1),(11,5,10,1,2,791,1),(10,5,11,2,1,791,1),(11,5,10,2,1,791,1)],
   [(5,10,12,1,2,857,1),(5,10,12,2,1,857,1),(10,5,12,1,2,857,1),(12,5,10,1,2,857,1),(10,5,12,2,1,857,1),(12,5,10,2,1,857,1)],
   [(5,10,13,1,2,923,1),(5,10,13,2,1,923,1),(10,5,13,1,2,923,1),(13,5,10,1,2,923,1),(10,5,13,2,1,923,1),(13,5,10,2,1,923,1)]]

def d2_138 : HL :=
  [[(5,10,14,1,2,989,1),(5,10,14,2,1,989,1),(10,5,14,1,2,989,1),(14,5,10,1,2,989,1),(10,5,14,2,1,989,1),(14,5,10,2,1,989,1)],
   [(15,5,10,0,1,568,0),(15,5,10,0,2,568,0),(15,5,10,1,0,1391,0),(15,5,10,1,2,1055,1),(10,5,15,2,1,1055,1),(15,5,10,2,1,1055,1)],
   [(16,5,10,0,1,316,0),(16,5,10,0,2,316,0),(16,5,10,1,0,712,0),(16,5,10,1,2,712,1),(10,5,16,2,1,1121,1),(16,5,10,2,1,1121,1)],
   [(17,5,10,0,1,195,0),(17,5,10,0,2,195,0),(17,5,10,1,0,411,0),(17,5,10,1,2,411,1),(10,5,17,2,1,1187,1),(17,5,10,2,1,1187,1)]]

def d2_139 : HL :=
  [[(18,5,10,0,1,130,0),(18,5,10,0,2,130,0),(18,5,10,1,0,259,0),(18,5,10,1,2,259,1),(10,5,18,2,1,1253,1),(18,5,10,2,1,1253,1)],
   [(19,5,10,0,1,92,0),(19,5,10,0,2,92,0),(19,5,10,1,0,175,0),(19,5,10,1,2,175,1),(19,5,10,2,0,1954,0),(19,5,10,2,1,1319,1)],
   [(20,5,10,0,1,68,0),(20,5,10,0,2,68,0),(20,5,10,1,0,124,0),(20,5,10,1,2,124,1),(20,5,10,2,0,1190,0),(20,5,10,2,1,1190,1)]]

def d2_140 : PL :=
  [(21,5,10,772),(22,5,10,528),(24,5,10,279),(25,5,10,213),(26,5,10,167),(27,5,10,134),(28,5,10,109),(30,5,10,76),
   (31,5,10,65),(32,5,10,56),(33,5,10,49),(34,5,10,43),(36,5,10,34),(37,5,10,31),(38,5,10,28),(40,5,10,23),
   (42,5,10,20),(44,5,10,17),(45,5,10,16),(46,5,10,15),(48,5,10,13),(49,5,10,13),(50,5,10,12),(52,5,10,11),
   (54,5,10,10),(56,5,10,9),(57,5,10,9),(58,5,10,8),(60,5,10,8),(61,5,10,7),(62,5,10,7),(64,5,10,7),(66,5,10,6),
   (68,5,10,6),(70,5,10,6),(72,5,10,5),(73,5,10,5),(74,5,10,5),(76,5,10,5),(78,5,10,5),(80,5,10,4),(82,5,10,4),
   (84,5,10,4),(86,5,10,4),(88,5,10,4),(90,5,10,4),(92,5,10,3),(94,5,10,3),(96,5,10,3),(100,5,10,3),(102,5,10,3),
   (106,5,10,3),(108,5,10,3),(110,5,10,3),(112,5,10,3),(114,5,10,3)]

def d2_141 : HL :=
  [[(5,11,11,1,2,863,1),(5,11,11,2,1,863,1),(11,5,11,1,2,863,1),(11,5,11,2,1,863,1)],
   [(5,11,12,1,2,935,1),(5,11,12,2,1,935,1),(11,5,12,1,2,935,1),(12,5,11,1,2,935,1),(11,5,12,2,1,935,1),(12,5,11,2,1,935,1)],
   [(5,11,13,1,2,1007,1),(5,11,13,2,1,1007,1),(11,5,13,1,2,1007,1),(13,5,11,1,2,1007,1),(11,5,13,2,1,1007,1),(13,5,11,2,1,1007,1)],
   [(5,11,14,1,2,1079,1),(5,11,14,2,1,1079,1),(11,5,14,1,2,1079,1),(14,5,11,1,2,1079,1),(11,5,14,2,1,1079,1),(14,5,11,2,1,1079,1)]]

def d2_142 : HL :=
  [[(15,5,11,0,1,409,0),(15,5,11,0,2,409,0),(15,5,11,1,0,1011,0),(15,5,11,1,2,1011,1),(11,5,15,2,1,1151,1),(15,5,11,2,1,1151,1)],
   [(16,5,11,0,1,235,0),(16,5,11,0,2,235,0),(11,5,16,1,2,1223,1),(16,5,11,1,2,534,1),(11,5,16,2,1,1223,1),(16,5,11,2,1,1223,1)],
   [(17,5,11,0,1,149,0),(17,5,11,0,2,149,0),(17,5,11,1,0,316,0),(17,5,11,1,2,316,1),(11,5,17,2,1,1295,1),(17,5,11,2,1,1295,1)],
   [(18,5,11,0,1,102,0),(18,5,11,0,2,102,0),(18,5,11,1,0,204,0),(18,5,11,1,2,204,1),(11,5,18,2,1,1367,1),(18,5,11,2,1,1367,1)]]

def d2_143 : HL :=
  [[(19,5,11,0,1,73,0),(19,5,11,0,2,73,0),(19,5,11,1,0,140,0),(19,5,11,1,2,140,1),(11,5,19,2,1,1439,1),(19,5,11,2,1,1439,1)],
   [(20,5,11,0,1,55,0),(20,5,11,0,2,55,0),(20,5,11,1,0,101,0),(20,5,11,1,2,101,1),(11,5,20,2,1,1511,1),(20,5,11,2,1,993,1)]]

def d2_144 : PL :=
  [(21,5,11,653),(22,5,11,451),(24,5,11,243),(25,5,11,187),(26,5,11,147),(27,5,11,119),(28,5,11,97),(30,5,11,69),
   (31,5,11,59),(32,5,11,51),(33,5,11,45),(34,5,11,39),(36,5,11,32),(37,5,11,28),(38,5,11,26),(40,5,11,22),
   (42,5,11,18),(44,5,11,16),(45,5,11,15),(46,5,11,14),(48,5,11,12),(49,5,11,12),(50,5,11,11),(52,5,11,10),
   (54,5,11,9),(56,5,11,8),(57,5,11,8),(58,5,11,8),(60,5,11,7),(61,5,11,7),(62,5,11,7),(64,5,11,6),(66,5,11,6),
   (68,5,11,6),(70,5,11,5),(72,5,11,5),(73,5,11,5),(74,5,11,5),(76,5,11,5),(78,5,11,4),(80,5,11,4),(82,5,11,4),
   (84,5,11,4),(86,5,11,4),(88,5,11,4),(90,5,11,3),(92,5,11,3),(94,5,11,3),(96,5,11,3),(100,5,11,3),(102,5,11,3),
   (106,5,11,3),(11,5,108,16),(11,5,110,11),(11,5,112,7),(11,5,114,5)]

def d2_145 : HL :=
  [[(5,12,12,1,2,1013,1),(5,12,12,2,1,1013,1),(12,5,12,1,2,1013,1),(12,5,12,2,1,1013,1)],
   [(5,12,13,1,2,1091,1),(5,12,13,2,1,1091,1),(12,5,13,1,2,1091,1),(13,5,12,1,2,1091,1),(12,5,13,2,1,1091,1),(13,5,12,2,1,1091,1)],
   [(5,12,14,1,2,1169,1),(5,12,14,2,1,1169,1),(12,5,14,1,2,1169,1),(14,5,12,1,2,1169,1),(12,5,14,2,1,1169,1),(14,5,12,2,1,1169,1)],
   [(15,5,12,0,1,516,0),(15,5,12,0,2,516,0),(15,5,12,1,0,1288,0),(15,5,12,1,2,1247,1),(12,5,15,2,1,1247,1),(15,5,12,2,1,1247,1)]]

def d2_146 : HL :=
  [[(16,5,12,0,1,290,0),(16,5,12,0,2,290,0),(16,5,12,1,0,664,0),(16,5,12,1,2,664,1),(12,5,16,2,1,1325,1),(16,5,12,2,1,1325,1)],
   [(17,5,12,0,1,180,0),(17,5,12,0,2,180,0),(17,5,12,1,0,385,0),(17,5,12,1,2,385,1),(12,5,17,2,1,1403,1),(17,5,12,2,1,1403,1)],
   [(18,5,12,0,1,121,0),(18,5,12,0,2,121,0),(18,5,12,1,0,244,0),(18,5,12,1,2,244,1),(12,5,18,2,1,1481,1),(18,5,12,2,1,1481,1)],
   [(19,5,12,0,1,86,0),(19,5,12,0,2,86,0),(19,5,12,1,0,166,0),(19,5,12,1,2,166,1),(19,5,12,2,0,1950,0),(19,5,12,2,1,1559,1)]]

def d2_147 : HL :=
  [[(20,5,12,0,1,64,0),(20,5,12,0,2,64,0),(20,5,12,1,0,118,0),(20,5,12,1,2,118,1),(20,5,12,2,0,1187,0),(20,5,12,2,1,1187,1)]]

def d2_148 : PL :=
  [(21,5,12,771),(22,5,12,527),(24,5,12,279),(25,5,12,213),(26,5,12,167),(27,5,12,134),(28,5,12,109),(30,5,12,76),
   (31,5,12,65),(32,5,12,56),(33,5,12,49),(34,5,12,43),(36,5,12,34),(37,5,12,31),(38,5,12,28),(40,5,12,23),
   (42,5,12,20),(44,5,12,17),(45,5,12,16),(46,5,12,15),(48,5,12,13),(49,5,12,13),(50,5,12,12),(52,5,12,11),
   (54,5,12,10),(56,5,12,9),(57,5,12,9),(58,5,12,8),(60,5,12,8),(61,5,12,7),(62,5,12,7),(64,5,12,7),(66,5,12,6),
   (68,5,12,6),(70,5,12,6),(72,5,12,5),(73,5,12,5),(74,5,12,5),(76,5,12,5),(78,5,12,5),(80,5,12,4),(82,5,12,4),
   (84,5,12,4),(86,5,12,4),(88,5,12,4),(90,5,12,4),(92,5,12,3),(94,5,12,3),(96,5,12,3),(100,5,12,3),(102,5,12,3),
   (106,5,12,3),(108,5,12,3),(110,5,12,3),(112,5,12,3)]

def d2_149 : HL :=
  [[(5,13,13,1,2,1175,1),(5,13,13,2,1,1175,1),(13,5,13,1,2,1175,1),(13,5,13,2,1,1175,1)],
   [(5,13,14,1,2,1259,1),(5,13,14,2,1,1259,1),(13,5,14,1,2,1259,1),(14,5,13,1,2,1259,1),(13,5,14,2,1,1259,1),(14,5,13,2,1,1259,1)],
   [(15,5,13,0,1,328,0),(15,5,13,0,2,328,0),(15,5,13,1,0,825,0),(15,5,13,1,2,825,1),(13,5,15,2,1,1343,1),(15,5,13,2,1,1343,1)],
   [(16,5,13,0,1,193,0),(16,5,13,0,2,193,0),(16,5,13,1,0,445,0),(16,5,13,1,2,445,1),(13,5,16,2,1,1427,1),(16,5,13,2,1,1427,1)]]

def d2_150 : HL :=
  [[(17,5,13,0,1,124,0),(17,5,13,0,2,124,0),(17,5,13,1,0,268,0),(17,5,13,1,2,268,1),(13,5,17,2,1,1511,1),(17,5,13,2,1,1511,1)],
   [(18,5,13,0,1,86,0),(18,5,13,0,2,86,0),(18,5,13,1,0,175,0),(18,5,13,1,2,175,1),(13,5,18,2,1,1595,1),(18,5,13,2,1,1595,1)],
   [(19,5,13,0,1,63,0),(19,5,13,0,2,63,0),(19,5,13,1,0,121,0),(19,5,13,1,2,121,1),(19,5,13,2,0,1465,0),(19,5,13,2,1,1465,1)],
   [(20,5,13,0,1,48,0),(20,5,13,0,2,48,0),(20,5,13,1,0,89,0),(20,5,13,1,2,89,1),(13,5,20,2,1,1763,1),(20,5,13,2,1,911,1)]]

def d2_151 : PL :=
  [(21,5,13,602),(22,5,13,418),(24,5,13,227),(25,5,13,175),(26,5,13,138),(27,5,13,112),(28,5,13,92),(30,5,13,65),
   (31,5,13,56),(32,5,13,49),(33,5,13,43),(34,5,13,38),(36,5,13,30),(37,5,13,27),(38,5,13,25),(40,5,13,21),
   (42,5,13,18),(44,5,13,15),(45,5,13,14),(46,5,13,14),(48,5,13,12),(49,5,13,11),(50,5,13,11),(52,5,13,10),
   (54,5,13,9),(56,5,13,8),(57,5,13,8),(58,5,13,8),(60,5,13,7),(61,5,13,7),(62,5,13,7),(64,5,13,6),(66,5,13,6),
   (68,5,13,5),(70,5,13,5),(72,5,13,5),(74,5,13,5),(76,5,13,4),(78,5,13,4),(80,5,13,4),(82,5,13,4),(84,5,13,4),
   (86,5,13,4),(88,5,13,4),(90,5,13,3),(92,5,13,3),(94,5,13,3),(96,5,13,3),(100,5,13,3),(102,5,13,3),
   (13,5,106,13),(13,5,108,9),(13,5,110,7),(13,5,112,5)]

def d2_152 : HL :=
  [[(5,14,14,1,2,1349,1),(5,14,14,2,1,1349,1),(14,5,14,1,2,1349,1),(14,5,14,2,1,1349,1)],
   [(15,5,14,0,1,459,0),(15,5,14,0,2,459,0),(15,5,14,1,0,1164,0),(15,5,14,1,2,1164,1),(14,5,15,2,1,1439,1),(15,5,14,2,1,1439,1)],
   [(16,5,14,0,1,261,0),(16,5,14,0,2,261,0),(16,5,14,1,0,607,0),(16,5,14,1,2,607,1),(14,5,16,2,1,1529,1),(16,5,14,2,1,1529,1)],
   [(17,5,14,0,1,164,0),(17,5,14,0,2,164,0),(17,5,14,1,0,355,0),(17,5,14,1,2,355,1),(14,5,17,2,1,1619,1),(17,5,14,2,1,1619,1)]]

def d2_153 : HL :=
  [[(18,5,14,0,1,111,0),(18,5,14,0,2,111,0),(18,5,14,1,0,226,0),(18,5,14,1,2,226,1),(14,5,18,2,1,1709,1),(18,5,14,2,1,1709,1)],
   [(19,5,14,0,1,79,0),(19,5,14,0,2,79,0),(19,5,14,1,0,154,0),(19,5,14,1,2,154,1),(19,5,14,2,0,1900,0),(19,5,14,2,1,1799,1)],
   [(20,5,14,0,1,60,0),(20,5,14,0,2,60,0),(20,5,14,1,0,111,0),(20,5,14,1,2,111,1),(20,5,14,2,0,1159,0),(20,5,14,2,1,1159,1)]]

def d2_154 : PL :=
  [(21,5,14,754),(22,5,14,516),(24,5,14,274),(25,5,14,209),(26,5,14,164),(27,5,14,131),(28,5,14,107),(30,5,14,75),
   (31,5,14,64),(32,5,14,55),(33,5,14,48),(34,5,14,43),(36,5,14,34),(37,5,14,31),(38,5,14,28),(40,5,14,23),
   (42,5,14,20),(44,5,14,17),(45,5,14,16),(46,5,14,15),(48,5,14,13),(49,5,14,12),(50,5,14,12),(52,5,14,11),
   (54,5,14,10),(56,5,14,9),(57,5,14,8),(58,5,14,8),(60,5,14,8),(61,5,14,7),(62,5,14,7),(64,5,14,7),(66,5,14,6),
   (68,5,14,6),(70,5,14,5),(72,5,14,5),(73,5,14,5),(74,5,14,5),(76,5,14,5),(78,5,14,5),(80,5,14,4),(82,5,14,4),
   (84,5,14,4),(86,5,14,4),(88,5,14,4),(90,5,14,4),(92,5,14,3),(94,5,14,3),(96,5,14,3),(100,5,14,3),(102,5,14,3),
   (106,5,14,3),(108,5,14,3),(110,5,14,3),(112,5,14,3)]

def d2_155 : HL :=
  [[(15,5,15,0,2,258,0),(15,5,15,0,1,258,0),(15,5,15,1,2,659,1),(15,5,15,1,0,659,0),(15,5,15,2,1,1535,1)],
   [(16,5,15,0,1,155,0),(16,5,15,0,2,155,0),(16,5,15,1,0,364,0),(16,5,15,1,2,364,1),(15,5,16,2,1,1631,1),(16,5,15,2,1,1631,1)],
   [(17,5,15,0,1,102,0),(17,5,15,0,2,102,0),(17,5,15,1,0,223,0),(17,5,15,1,2,223,1),(15,5,17,2,1,1727,1),(17,5,15,2,1,1727,1)],
   [(18,5,15,0,1,72,0),(18,5,15,0,2,72,0),(18,5,15,1,0,148,0),(18,5,15,1,2,148,1),(15,5,18,2,1,1823,1),(18,5,15,2,1,1823,1)]]

def d2_156 : HL :=
  [[(19,5,15,0,1,53,0),(19,5,15,0,2,53,0),(19,5,15,1,0,104,0),(19,5,15,1,2,104,1),(19,5,15,2,0,1307,0),(19,5,15,2,1,1307,1)],
   [(20,5,15,0,1,41,0),(20,5,15,0,2,41,0),(20,5,15,1,0,77,0),(20,5,15,1,2,77,1),(20,5,15,2,0,819,0),(20,5,15,2,1,819,1)]]

def d2_157 : PL :=
  [(21,5,15,545),(22,5,15,381),(24,5,15,209),(25,5,15,162),(26,5,15,128),(27,5,15,104),(28,5,15,86),(30,5,15,61),
   (31,5,15,53),(32,5,15,46),(33,5,15,40),(34,5,15,36),(36,5,15,29),(37,5,15,26),(38,5,15,24),(40,5,15,20),
   (42,5,15,17),(44,5,15,15),(45,5,15,14),(46,5,15,13),(48,5,15,12),(49,5,15,11),(50,5,15,10),(52,5,15,10),
   (54,5,15,9),(56,5,15,8),(57,5,15,8),(58,5,15,7),(60,5,15,7),(61,5,15,7),(62,5,15,6),(64,5,15,6),(66,5,15,6),
   (68,5,15,5),(70,5,15,5),(72,5,15,5),(74,5,15,5),(76,5,15,4),(78,5,15,4),(80,5,15,4),(82,5,15,4),(84,5,15,4),
   (86,5,15,4),(88,5,15,3),(90,5,15,3),(92,5,15,3),(94,5,15,3),(96,5,15,3),(100,5,15,3),(15,5,102,13),
   (15,5,106,8),(15,5,108,7),(15,5,110,5)]

def d2_158 : HL :=
  [[(16,5,16,0,2,231,0),(16,5,16,0,1,231,0),(16,5,16,1,2,545,1),(16,5,16,1,0,545,0),(16,5,16,2,1,1733,1)],
   [(17,5,16,0,1,147,0),(17,5,16,0,2,147,0),(17,5,16,1,0,322,0),(17,5,16,1,2,322,1),(16,5,17,2,1,1835,1),(17,5,16,2,1,1835,1)],
   [(18,5,16,0,1,100,0),(18,5,16,0,2,100,0),(18,5,16,1,0,207,0),(18,5,16,1,2,207,1),(16,5,18,2,1,1937,1),(18,5,16,2,1,1937,1)],
   [(19,5,16,0,1,72,0),(19,5,16,0,2,72,0),(19,5,16,1,0,142,0),(19,5,16,1,2,142,1),(19,5,16,2,0,1818,0),(19,5,16,2,1,1818,1)]]

def d2_159 : HL :=
  [[(20,5,16,0,1,55,0),(20,5,16,0,2,55,0),(20,5,16,1,0,103,0),(20,5,16,1,2,103,1),(20,5,16,2,0,1113,0),(20,5,16,2,1,1113,1)]]

def d2_160 : PL :=
  [(21,5,16,726),(22,5,16,498),(24,5,16,265),(25,5,16,203),(26,5,16,159),(27,5,16,128),(28,5,16,105),(30,5,16,73),
   (31,5,16,63),(32,5,16,54),(33,5,16,47),(34,5,16,42),(36,5,16,33),(37,5,16,30),(38,5,16,27),(40,5,16,23),
   (42,5,16,19),(44,5,16,17),(45,5,16,16),(46,5,16,15),(48,5,16,13),(49,5,16,12),(50,5,16,12),(52,5,16,10),
   (54,5,16,10),(56,5,16,9),(57,5,16,8),(58,5,16,8),(60,5,16,7),(61,5,16,7),(62,5,16,7),(64,5,16,7),(66,5,16,6),
   (68,5,16,6),(70,5,16,5),(72,5,16,5),(73,5,16,5),(74,5,16,5),(76,5,16,5),(78,5,16,4),(80,5,16,4),(82,5,16,4),
   (84,5,16,4),(86,5,16,4),(88,5,16,4),(90,5,16,4),(92,5,16,3),(94,5,16,3),(96,5,16,3),(100,5,16,3),(102,5,16,3),
   (106,5,16,3),(108,5,16,3),(110,5,16,3)]

def d2_161 : HL :=
  [[(17,5,17,0,2,83,0),(17,5,17,0,1,83,0),(17,5,17,1,2,183,1),(17,5,17,1,0,183,0),(17,5,17,2,1,1943,1)],
   [(17,5,18,0,2,130,0),(17,5,18,0,1,130,0),(17,5,18,1,2,289,1),(17,5,18,1,0,289,0),(17,5,18,2,1,2051,1),(18,5,17,2,1,1954,1)]]

def d2_162 : PL :=
  [(19,5,17,1148)]

def d2_163 : HL :=
  [[(20,5,17,0,1,35,0),(20,5,17,0,2,35,0),(20,5,17,1,0,66,0),(20,5,17,1,2,66,1),(20,5,17,2,0,726,0),(20,5,17,2,1,726,1)]]

def d2_164 : PL :=
  [(21,5,17,487),(22,5,17,343),(24,5,17,190),(25,5,17,148),(26,5,17,118),(27,5,17,96),(28,5,17,80),(30,5,17,57),
   (31,5,17,49),(32,5,17,43),(33,5,17,38),(34,5,17,34),(36,5,17,27),(37,5,17,25),(38,5,17,22),(40,5,17,19),
   (42,5,17,16),(44,5,17,14),(45,5,17,13),(46,5,17,13),(48,5,17,11),(49,5,17,11),(50,5,17,10),(52,5,17,9),
   (54,5,17,8),(56,5,17,8),(57,5,17,7),(58,5,17,7),(60,5,17,7),(61,5,17,6),(62,5,17,6),(64,5,17,6),(66,5,17,5),
   (68,5,17,5),(70,5,17,5),(72,5,17,5),(74,5,17,4),(76,5,17,4),(78,5,17,4),(80,5,17,4),(82,5,17,4),(84,5,17,4),
   (86,5,17,3),(88,5,17,3),(90,5,17,3),(92,5,17,3),(94,5,17,3),(17,5,96,16),(17,5,100,11),(17,5,102,9),
   (17,5,106,6),(17,5,108,5)]

def d2_165 : HL :=
  [[(18,5,18,0,2,90,0),(18,5,18,0,1,90,0),(18,5,18,1,2,187,1),(18,5,18,1,0,187,0),(18,5,18,2,1,2165,1)],
   [(19,5,18,0,1,65,0),(19,5,18,0,2,65,0),(19,5,18,1,0,130,0),(19,5,18,1,2,130,1),(19,5,18,2,0,1716,0),(19,5,18,2,1,1716,1)],
   [(20,5,18,0,1,50,0),(20,5,18,0,2,50,0),(20,5,18,1,0,94,0),(20,5,18,1,2,94,1),(20,5,18,2,0,1055,0),(20,5,18,2,1,1055,1)]]

def d2_166 : PL :=
  [(21,5,18,690),(22,5,18,475),(24,5,18,254),(25,5,18,195),(26,5,18,153),(27,5,18,123),(28,5,18,101),(30,5,18,71),
   (31,5,18,61),(32,5,18,53),(33,5,18,46),(34,5,18,41),(36,5,18,32),(37,5,18,29),(38,5,18,27),(40,5,18,22),
   (42,5,18,19),(44,5,18,16),(45,5,18,15),(46,5,18,14),(48,5,18,13),(49,5,18,12),(50,5,18,11),(52,5,18,10),
   (54,5,18,9),(56,5,18,9),(57,5,18,8),(58,5,18,8),(60,5,18,7),(61,5,18,7),(62,5,18,7),(64,5,18,6),(66,5,18,6),
   (68,5,18,6),(70,5,18,5),(72,5,18,5),(73,5,18,5),(74,5,18,5),(76,5,18,5),(78,5,18,4),(80,5,18,4),(82,5,18,4),
   (84,5,18,4),(86,5,18,4),(88,5,18,4),(90,5,18,4),(92,5,18,3),(94,5,18,3),(96,5,18,3),(100,5,18,3),(102,5,18,3),
   (106,5,18,3),(108,5,18,3),(19,5,19,996)]

def d2_167 : HL :=
  [[(19,5,20,0,2,59,0),(19,5,20,0,1,59,0),(19,5,20,1,2,117,1),(19,5,20,1,0,117,0),(20,5,19,2,0,636,0),(20,5,19,2,1,636,1)]]

def d2_168 : PL :=
  [(21,5,19,431),(22,5,19,305),(24,5,19,171),(25,5,19,134),(26,5,19,108),(27,5,19,88),(28,5,19,73),(30,5,19,53),
   (31,5,19,46),(32,5,19,40),(33,5,19,35),(34,5,19,31),(36,5,19,26),(37,5,19,23),(38,5,19,21),(40,5,19,18),
   (42,5,19,15),(44,5,19,14),(45,5,19,13),(46,5,19,12),(48,5,19,11),(49,5,19,10),(50,5,19,10),(52,5,19,9),
   (54,5,19,8),(56,5,19,7),(57,5,19,7),(58,5,19,7),(60,5,19,6),(61,5,19,6),(62,5,19,6),(64,5,19,6),(66,5,19,5),
   (68,5,19,5),(70,5,19,5),(72,5,19,5),(74,5,19,4),(76,5,19,4),(78,5,19,4),(80,5,19,4),(82,5,19,4),(84,5,19,4),
   (86,5,19,3),(88,5,19,3),(90,5,19,3),(19,5,92,16),(19,5,94,13),(19,5,96,12),(19,5,100,8),(19,5,102,7),
   (19,5,106,5)]

def d2_169 : HL :=
  [[(20,5,20,0,2,45,0),(20,5,20,0,1,45,0),(20,5,20,1,2,86,1),(20,5,20,1,0,86,0),(20,5,20,2,1,989,1),(20,5,20,2,0,989,0)]]

def d2_170 : PL :=
  [(21,5,20,650),(22,5,20,449),(24,5,20,242),(25,5,20,186),(26,5,20,147),(27,5,20,118),(28,5,20,97),(30,5,20,69),
   (31,5,20,59),(32,5,20,51),(33,5,20,45),(34,5,20,39),(36,5,20,31),(37,5,20,28),(38,5,20,26),(40,5,20,22),
   (42,5,20,18),(44,5,20,16),(45,5,20,15),(46,5,20,14),(48,5,20,12),(49,5,20,12),(50,5,20,11),(52,5,20,10),
   (54,5,20,9),(56,5,20,8),(57,5,20,8),(58,5,20,8),(60,5,20,7),(61,5,20,7),(62,5,20,7),(64,5,20,6),(66,5,20,6),
   (68,5,20,6),(70,5,20,5),(72,5,20,5),(73,5,20,5),(74,5,20,5),(76,5,20,5),(78,5,20,4),(80,5,20,4),(82,5,20,4),
   (84,5,20,4),(86,5,20,4),(88,5,20,4),(90,5,20,3),(92,5,20,3),(94,5,20,3),(96,5,20,3),(98,5,20,3),(100,5,20,3),
   (102,5,20,3),(106,5,20,3),(21,5,21,377),(21,5,22,608),(24,5,21,154),(25,5,21,121),(26,5,21,97),(27,5,21,80),
   (28,5,21,67),(30,5,21,49),(31,5,21,42),(32,5,21,37),(33,5,21,33),(34,5,21,29),(36,5,21,24),(37,5,21,22),
   (38,5,21,20),(40,5,21,17),(42,5,21,15),(44,5,21,13),(45,5,21,12),(46,5,21,11),(48,5,21,10),(49,5,21,10),
   (50,5,21,9),(52,5,21,8),(54,5,21,8),(56,5,21,7),(57,5,21,7),(58,5,21,7),(60,5,21,6),(62,5,21,6),(64,5,21,5),
   (66,5,21,5),(68,5,21,5),(70,5,21,5),(72,5,21,4),(74,5,21,4),(76,5,21,4),(78,5,21,4),(80,5,21,4),(82,5,21,4),
   (84,5,21,3),(86,5,21,3),(21,5,88,15),(21,5,90,13),(21,5,92,12),(21,5,94,10),(21,5,96,9),(21,5,98,8),
   (21,5,100,7),(21,5,102,6),(22,5,22,422),(24,5,22,229),(25,5,22,176),(26,5,22,139),(27,5,22,113),(28,5,22,93),
   (30,5,22,66),(31,5,22,56),(32,5,22,49),(33,5,22,43),(34,5,22,38),(36,5,22,30),(37,5,22,27),(38,5,22,25),
   (40,5,22,21),(42,5,22,18),(44,5,22,16),(45,5,22,15),(46,5,22,14),(48,5,22,12),(49,5,22,11),(50,5,22,11),
   (52,5,22,10),(54,5,22,9),(56,5,22,8),(57,5,22,8),(58,5,22,8),(60,5,22,7),(61,5,22,7),(62,5,22,7),(64,5,22,6),
   (66,5,22,6),(68,5,22,5),(70,5,22,5),(72,5,22,5),(73,5,22,5),(74,5,22,5),(76,5,22,4),(78,5,22,4),(80,5,22,4),
   (82,5,22,4),(84,5,22,4),(86,5,22,4),(88,5,22,4),(90,5,22,3),(92,5,22,3),(94,5,22,3),(96,5,22,3),(98,5,22,3),
   (100,5,22,3),(102,5,22,3),(24,5,24,215),(25,5,24,166),(26,5,24,132),(27,5,24,107),(28,5,24,88),(30,5,24,63),
   (31,5,24,54),(32,5,24,47),(33,5,24,41),(34,5,24,36),(36,5,24,29),(37,5,24,26),(38,5,24,24),(40,5,24,20),
   (42,5,24,17),(44,5,24,15),(45,5,24,14),(46,5,24,13),(48,5,24,12),(49,5,24,11),(50,5,24,11),(52,5,24,10),
   (54,5,24,9),(56,5,24,8),(57,5,24,8),(58,5,24,7),(60,5,24,7),(61,5,24,7),(62,5,24,6),(64,5,24,6),(66,5,24,6),
   (68,5,24,5),(70,5,24,5),(72,5,24,5),(73,5,24,5),(74,5,24,5),(76,5,24,4),(78,5,24,4),(80,5,24,4),(82,5,24,4),
   (84,5,24,4),(86,5,24,4),(88,5,24,3),(90,5,24,3),(92,5,24,3),(94,5,24,3)]

def d2_171 : PL :=
  [(96,5,24,3),(98,5,24,3),(100,5,24,3),(102,5,24,3),(25,5,25,96),(25,5,26,156),(27,5,25,65),(25,5,28,146),
   (30,5,25,41),(31,5,25,36),(32,5,25,31),(33,5,25,28),(34,5,25,25),(36,5,25,21),(37,5,25,19),(38,5,25,17),
   (40,5,25,15),(42,5,25,13),(44,5,25,11),(45,5,25,11),(46,5,25,10),(48,5,25,9),(49,5,25,9),(50,5,25,8),
   (52,5,25,8),(54,5,25,7),(56,5,25,6),(58,5,25,6),(60,5,25,6),(62,5,25,5),(64,5,25,5),(25,5,66,28),(68,5,25,4),
   (70,5,25,4),(72,5,25,4),(74,5,25,4),(76,5,25,4),(25,5,78,16),(25,5,80,14),(25,5,82,13),(25,5,84,11),
   (25,5,86,10),(25,5,88,9),(25,5,90,8),(25,5,92,8),(25,5,94,7),(25,5,96,6),(25,5,98,5),(25,5,100,5),
   (26,5,26,124),(27,5,26,101),(28,5,26,83),(30,5,26,60),(31,5,26,51),(32,5,26,45),(33,5,26,39),(34,5,26,35),
   (36,5,26,28),(37,5,26,25),(38,5,26,23),(40,5,26,20),(42,5,26,17),(44,5,26,15),(45,5,26,14),(46,5,26,13),
   (48,5,26,11),(49,5,26,11),(50,5,26,10),(52,5,26,9),(54,5,26,9),(56,5,26,8),(57,5,26,8),(58,5,26,7),(60,5,26,7),
   (61,5,26,7),(62,5,26,6),(64,5,26,6),(66,5,26,6),(68,5,26,5),(70,5,26,5),(72,5,26,5),(73,5,26,5),(74,5,26,5),
   (76,5,26,4),(78,5,26,4),(80,5,26,4),(82,5,26,4),(84,5,26,4),(86,5,26,4),(88,5,26,3),(90,5,26,3),(92,5,26,3),
   (94,5,26,3),(96,5,26,3),(98,5,26,3),(100,5,26,3),(27,5,27,58),(27,5,28,95),(27,5,30,89),(31,5,27,32),
   (27,5,32,83),(33,5,27,26),(27,5,34,78),(27,5,36,72),(37,5,27,17),(38,5,27,16),(40,5,27,14),(42,5,27,12),
   (44,5,27,11),(45,5,27,10),(46,5,27,10),(48,5,27,9),(49,5,27,8),(50,5,27,8),(52,5,27,7),(27,5,54,36),
   (56,5,27,6),(58,5,27,6),(27,5,60,28),(27,5,62,26),(27,5,64,23),(27,5,66,21),(68,5,27,4),(70,5,27,4),
   (27,5,72,16),(27,5,74,15),(27,5,76,14),(27,5,78,12),(27,5,80,11),(27,5,82,10),(27,5,84,9),(27,5,86,9),
   (27,5,88,8),(27,5,90,7),(27,5,92,6),(27,5,94,6),(27,5,96,5),(27,5,98,5),(28,5,28,79),(30,5,28,57),(31,5,28,49),
   (32,5,28,43),(33,5,28,38),(34,5,28,33),(36,5,28,27),(37,5,28,24),(38,5,28,22),(40,5,28,19),(42,5,28,16),
   (44,5,28,14),(45,5,28,13),(46,5,28,12),(48,5,28,11),(49,5,28,11),(50,5,28,10),(52,5,28,9),(54,5,28,8),
   (56,5,28,8),(57,5,28,7),(58,5,28,7),(60,5,28,7),(61,5,28,6),(62,5,28,6),(64,5,28,6),(66,5,28,5),(68,5,28,5),
   (70,5,28,5),(72,5,28,5),(73,5,28,5),(74,5,28,4),(76,5,28,4),(78,5,28,4),(80,5,28,4),(82,5,28,4),(84,5,28,4),
   (86,5,28,3),(88,5,28,3),(90,5,28,3),(92,5,28,3),(94,5,28,3),(96,5,28,3),(30,5,30,53),(31,5,30,46),(32,5,30,40),
   (33,5,30,36),(34,5,30,32),(36,5,30,26),(37,5,30,23),(38,5,30,21),(40,5,30,18),(42,5,30,16),(44,5,30,14),
   (45,5,30,13),(46,5,30,12),(48,5,30,11),(49,5,30,10),(50,5,30,10),(52,5,30,9),(54,5,30,8),(56,5,30,7)]

def d2_172 : PL :=
  [(57,5,30,7),(58,5,30,7),(60,5,30,6),(61,5,30,6),(62,5,30,6),(64,5,30,6),(66,5,30,5),(68,5,30,5),(70,5,30,5),
   (72,5,30,5),(74,5,30,4),(76,5,30,4),(78,5,30,4),(80,5,30,4),(82,5,30,4),(84,5,30,4),(86,5,30,3),(88,5,30,3),
   (90,5,30,3),(92,5,30,3),(94,5,30,3),(31,5,31,27),(31,5,32,44),(31,5,33,24),(31,5,34,41),(31,5,36,39),
   (37,5,31,15),(31,5,38,37),(31,5,40,34),(31,5,42,32),(31,5,44,30),(45,5,31,9),(31,5,46,28),(31,5,48,26),
   (31,5,50,25),(31,5,52,23),(31,5,54,21),(31,5,56,20),(31,5,58,19),(31,5,60,17),(31,5,62,16),(31,5,64,15),
   (31,5,66,14),(31,5,68,13),(31,5,70,12),(31,5,72,11),(31,5,74,10),(31,5,76,9),(31,5,78,9),(31,5,80,8),
   (31,5,82,7),(31,5,84,7),(31,5,86,6),(31,5,88,6),(31,5,90,5),(31,5,92,5),(31,5,94,5),(32,5,32,38),(33,5,32,34),
   (34,5,32,30),(36,5,32,25),(37,5,32,22),(38,5,32,20),(40,5,32,17),(42,5,32,15),(44,5,32,13),(45,5,32,12),
   (46,5,32,12),(48,5,32,10),(49,5,32,10),(50,5,32,9),(52,5,32,9),(54,5,32,8),(56,5,32,7),(57,5,32,7),(58,5,32,7),
   (60,5,32,6),(61,5,32,6),(62,5,32,6),(64,5,32,6),(66,5,32,5),(68,5,32,5),(70,5,32,5),(72,5,32,4),(74,5,32,4),
   (76,5,32,4),(78,5,32,4),(80,5,32,4),(82,5,32,4),(84,5,32,3),(86,5,32,3),(88,5,32,3),(90,5,32,3),(92,5,32,3),
   (33,5,33,20),(33,5,34,32),(33,5,36,30),(33,5,37,16),(33,5,38,29),(33,5,40,27),(33,5,42,26),(33,5,44,24),
   (33,5,46,23),(33,5,48,21),(33,5,50,20),(33,5,52,19),(33,5,54,17),(33,5,56,16),(33,5,58,15),(33,5,60,14),
   (33,5,62,13),(33,5,64,12),(33,5,66,12),(33,5,68,11),(33,5,70,10),(33,5,72,9),(33,5,74,9),(33,5,76,8),
   (33,5,78,8),(33,5,80,7),(33,5,82,7),(33,5,84,6),(33,5,86,6),(33,5,88,5),(33,5,90,5),(34,5,34,29),(34,5,36,27),
   (37,5,34,21),(38,5,34,20),(40,5,34,17),(42,5,34,14),(44,5,34,13),(45,5,34,12),(46,5,34,11),(48,5,34,10),
   (49,5,34,10),(50,5,34,9),(52,5,34,8),(54,5,34,8),(56,5,34,7),(57,5,34,7),(58,5,34,7),(60,5,34,6),(61,5,34,6),
   (62,5,34,6),(64,5,34,5),(66,5,34,5),(68,5,34,5),(70,5,34,5),(72,5,34,4),(74,5,34,4),(76,5,34,4),(78,5,34,4),
   (80,5,34,4),(82,5,34,4),(84,5,34,3),(86,5,34,3),(88,5,34,3),(90,5,34,3),(36,5,36,22),(37,5,36,20),(36,5,38,21),
   (40,5,36,16),(42,5,36,14),(44,5,36,12),(45,5,36,11),(46,5,36,11),(48,5,36,10),(49,5,36,9),(50,5,36,9),
   (52,5,36,8),(54,5,36,7),(56,5,36,7),(57,5,36,7),(58,5,36,6),(60,5,36,6),(61,5,36,6),(62,5,36,6),(64,5,36,5),
   (66,5,36,5),(68,5,36,5),(70,5,36,4),(72,5,36,4),(74,5,36,4),(76,5,36,4),(78,5,36,4),(80,5,36,4),(82,5,36,3),
   (84,5,36,3),(86,5,36,3),(37,5,38,19),(37,5,40,18),(37,5,42,17),(37,5,44,16),(37,5,46,16),(37,5,48,15),
   (37,5,50,14),(37,5,52,13),(37,5,54,12),(37,5,56,12)]

def d2_173 : PL :=
  [(37,5,58,11),(37,5,60,10),(37,5,62,10),(37,5,64,9),(37,5,66,9),(37,5,68,8),(37,5,70,8),(37,5,72,7),(37,5,74,7),
   (37,5,76,6),(37,5,78,6),(37,5,80,6),(37,5,82,5),(37,5,84,5),(37,5,86,5),(38,5,38,18),(40,5,38,15),(38,5,42,16),
   (44,5,38,12),(45,5,38,11),(46,5,38,10),(48,5,38,9),(49,5,38,9),(50,5,38,8),(52,5,38,8),(54,5,38,7),(56,5,38,7),
   (57,5,38,6),(58,5,38,6),(60,5,38,6),(61,5,38,6),(62,5,38,5),(64,5,38,5),(66,5,38,5),(68,5,38,5),(70,5,38,4),
   (72,5,38,4),(74,5,38,4),(76,5,38,4),(78,5,38,4),(80,5,38,3),(82,5,38,3),(84,5,38,3),(40,5,40,14),(40,5,42,14),
   (44,5,40,11),(45,5,40,10),(46,5,40,10),(48,5,40,9),(49,5,40,9),(50,5,40,8),(52,5,40,7),(40,5,54,10),
   (56,5,40,6),(57,5,40,6),(58,5,40,6),(60,5,40,6),(61,5,40,5),(62,5,40,5),(64,5,40,5),(66,5,40,5),(68,5,40,4),
   (70,5,40,4),(72,5,40,4),(74,5,40,4),(76,5,40,4),(78,5,40,4),(80,5,40,3),(82,5,40,3),(42,5,42,12),(42,5,44,11),
   (45,5,42,10),(46,5,42,10),(42,5,48,10),(49,5,42,8),(42,5,50,10),(42,5,52,9),(42,5,54,9),(56,5,42,6),
   (57,5,42,6),(58,5,42,6),(60,5,42,5),(61,5,42,5),(62,5,42,5),(64,5,42,5),(66,5,42,5),(68,5,42,4),(70,5,42,4),
   (72,5,42,4),(74,5,42,4),(76,5,42,4),(78,5,42,3),(44,5,44,10),(45,5,44,10),(44,5,46,10),(44,5,48,9),(49,5,44,8),
   (44,5,50,9),(44,5,52,8),(54,5,44,6),(56,5,44,6),(57,5,44,6),(58,5,44,6),(60,5,44,5),(61,5,44,5),(62,5,44,5),
   (44,5,64,6),(66,5,44,4),(68,5,44,4),(70,5,44,4),(72,5,44,4),(74,5,44,4),(76,5,44,3),(45,5,46,9),(45,5,48,9),
   (45,5,50,8),(45,5,52,8),(45,5,54,8),(45,5,56,7),(45,5,58,7),(45,5,60,7),(45,5,62,6),(45,5,64,6),(45,5,66,6),
   (45,5,68,5),(45,5,70,5),(45,5,72,5),(45,5,74,5),(46,5,46,9),(46,5,48,8),(49,5,46,8),(46,5,50,8),(46,5,52,8),
   (54,5,46,6),(56,5,46,6),(57,5,46,6),(58,5,46,5),(46,5,60,6),(61,5,46,5),(46,5,62,6),(64,5,46,4),(66,5,46,4),
   (68,5,46,4),(70,5,46,4),(72,5,46,4),(48,5,48,8),(49,5,48,7),(48,5,50,7),(52,5,48,6),(54,5,48,6),(48,5,56,6),
   (57,5,48,5),(48,5,58,6),(48,5,60,6),(61,5,48,5),(48,5,62,6),(64,5,48,4),(66,5,48,4),(68,5,48,4),(70,5,48,4),
   (49,5,50,7),(49,5,52,7),(49,5,54,6),(49,5,56,6),(49,5,58,6),(49,5,60,6),(49,5,62,5),(49,5,64,5),(49,5,66,5),
   (49,5,68,5),(50,5,50,7),(50,5,52,6),(50,5,54,6),(50,5,56,6),(57,5,50,5),(50,5,58,6),(50,5,60,5),(61,5,50,5),
   (62,5,50,4),(64,5,50,4),(66,5,50,4),(68,5,50,4),(52,5,52,6),(52,5,54,6),(52,5,56,5),(57,5,52,5),(52,5,58,5),
   (52,5,60,5),(62,5,52,4),(64,5,52,4),(54,5,54,5),(54,5,56,5),(57,5,54,5),(54,5,58,5),(60,5,54,4),(56,5,56,5),
   (57,5,56,5),(58,5,56,4)]

def d2_174 : HL :=
  [[(6,6,6,1,2,342,1),(6,6,6,2,1,342,1)],
   [(6,6,7,1,2,391,1),(6,6,7,2,1,391,1),(7,6,6,1,2,391,1),(7,6,6,2,1,391,1)],
   [(6,6,8,1,2,440,1),(6,6,8,2,1,440,1),(8,6,6,1,2,440,1),(8,6,6,2,1,440,1)],
   [(6,6,9,1,2,489,1),(6,6,9,2,1,489,1),(9,6,6,1,2,489,1),(9,6,6,2,1,489,1)]]

def d2_175 : HL :=
  [[(6,6,10,1,2,538,1),(6,6,10,2,1,538,1),(10,6,6,1,2,538,1),(10,6,6,2,1,538,1)],
   [(6,6,11,1,2,587,1),(6,6,11,2,1,587,1),(11,6,6,1,2,587,1),(11,6,6,2,1,587,1)],
   [(6,6,12,1,2,636,1),(6,6,12,2,1,636,1),(12,6,6,1,2,636,1),(12,6,6,2,1,636,1)],
   [(13,6,6,0,1,1566,0),(13,6,6,0,2,1566,0),(13,6,6,1,0,1566,0),(13,6,6,1,2,685,1),(13,6,6,2,0,1566,0),(13,6,6,2,1,685,1)]]

def d2_176 : HL :=
  [[(14,6,6,0,1,663,0),(14,6,6,0,2,663,0),(14,6,6,1,0,663,0),(14,6,6,1,2,663,1),(14,6,6,2,0,663,0),(14,6,6,2,1,663,1)]]

def d2_177 : PL :=
  [(15,6,6,338),(16,6,6,197),(17,6,6,126),(18,6,6,87),(19,6,6,63),(20,6,6,48),(21,6,6,38),(22,6,6,31),(24,6,6,21),
   (25,6,6,18),(26,6,6,16),(27,6,6,14),(28,6,6,13),(30,6,6,10),(31,6,6,9),(32,6,6,9),(33,6,6,8),(34,6,6,7),
   (36,6,6,6),(37,6,6,6),(38,6,6,6),(40,6,6,5),(42,6,6,5),(44,6,6,4),(46,6,6,4),(48,6,6,4),(50,6,6,3),(52,6,6,3),
   (54,6,6,3),(56,6,6,3),(58,6,6,3),(60,6,6,3),(62,6,6,3)]

def d2_178 : HL :=
  [[(6,7,7,1,2,447,1),(6,7,7,2,1,447,1),(7,6,7,1,2,447,1),(7,6,7,2,1,447,1)],
   [(6,7,8,1,2,503,1),(6,7,8,2,1,503,1),(7,6,8,1,2,503,1),(8,6,7,1,2,503,1),(7,6,8,2,1,503,1),(8,6,7,2,1,503,1)],
   [(6,7,9,1,2,559,1),(6,7,9,2,1,559,1),(7,6,9,1,2,559,1),(9,6,7,1,2,559,1),(7,6,9,2,1,559,1),(9,6,7,2,1,559,1)],
   [(6,7,10,1,2,615,1),(6,7,10,2,1,615,1),(7,6,10,1,2,615,1),(10,6,7,1,2,615,1),(7,6,10,2,1,615,1),(10,6,7,2,1,615,1)]]

def d2_179 : HL :=
  [[(6,7,11,1,2,671,1),(6,7,11,2,1,671,1),(7,6,11,1,2,671,1),(11,6,7,1,2,671,1),(7,6,11,2,1,671,1),(11,6,7,2,1,671,1)],
   [(6,7,12,1,2,727,1),(6,7,12,2,1,727,1),(7,6,12,1,2,727,1),(12,6,7,1,2,727,1),(7,6,12,2,1,727,1),(12,6,7,2,1,727,1)],
   [(13,6,7,0,1,1422,0),(13,6,7,0,2,1422,0),(7,6,13,1,2,783,1),(13,6,7,1,2,783,1),(7,6,13,2,1,783,1),(13,6,7,2,1,783,1)],
   [(14,6,7,0,1,609,0),(14,6,7,0,2,609,0),(7,6,14,1,2,839,1),(14,6,7,1,2,609,1),(7,6,14,2,1,839,1),(14,6,7,2,1,609,1)]]

def d2_180 : PL :=
  [(15,6,7,314),(16,6,7,184),(17,6,7,119),(18,6,7,82),(19,6,7,60),(20,6,7,46),(21,6,7,36),(22,6,7,29),(24,6,7,21),
   (25,6,7,18),(26,6,7,15),(27,6,7,14),(28,6,7,12),(30,6,7,10),(31,6,7,9),(32,6,7,8),(33,6,7,8),(34,6,7,7),
   (36,6,7,6),(37,6,7,6),(38,6,7,6),(40,6,7,5),(42,6,7,5),(44,6,7,4),(46,6,7,4),(48,6,7,4),(50,6,7,3),(52,6,7,3),
   (54,6,7,3),(56,6,7,3),(58,6,7,3),(60,6,7,3)]

def d2_181 : HL :=
  [[(6,8,8,1,2,566,1),(6,8,8,2,1,566,1),(8,6,8,1,2,566,1),(8,6,8,2,1,566,1)],
   [(6,8,9,1,2,629,1),(6,8,9,2,1,629,1),(8,6,9,1,2,629,1),(9,6,8,1,2,629,1),(8,6,9,2,1,629,1),(9,6,8,2,1,629,1)],
   [(6,8,10,1,2,692,1),(6,8,10,2,1,692,1),(8,6,10,1,2,692,1),(10,6,8,1,2,692,1),(8,6,10,2,1,692,1),(10,6,8,2,1,692,1)],
   [(6,8,11,1,2,755,1),(6,8,11,2,1,755,1),(8,6,11,1,2,755,1),(11,6,8,1,2,755,1),(8,6,11,2,1,755,1),(11,6,8,2,1,755,1)]]

def d2_182 : HL :=
  [[(6,8,12,1,2,818,1),(6,8,12,2,1,818,1),(8,6,12,1,2,818,1),(12,6,8,1,2,818,1),(8,6,12,2,1,818,1),(12,6,8,2,1,818,1)],
   [(13,6,8,0,1,1471,0),(13,6,8,0,2,1471,0),(13,6,8,1,0,1471,0),(13,6,8,1,2,881,1),(13,6,8,2,0,1471,0),(13,6,8,2,1,881,1)],
   [(14,6,8,0,1,628,0),(14,6,8,0,2,628,0),(14,6,8,1,0,628,0),(14,6,8,1,2,628,1),(14,6,8,2,0,628,0),(14,6,8,2,1,628,1)]]

def d2_183 : PL :=
  [(15,6,8,322),(16,6,8,189),(17,6,8,121),(18,6,8,84),(19,6,8,61),(20,6,8,46),(21,6,8,37),(22,6,8,30),(24,6,8,21),
   (25,6,8,18),(26,6,8,16),(27,6,8,14),(28,6,8,12),(30,6,8,10),(31,6,8,9),(32,6,8,8),(33,6,8,8),(34,6,8,7),
   (36,6,8,6),(37,6,8,6),(38,6,8,6),(40,6,8,5),(42,6,8,5),(44,6,8,4),(46,6,8,4),(48,6,8,4),(50,6,8,3),(52,6,8,3),
   (54,6,8,3),(56,6,8,3),(58,6,8,3),(60,6,8,3)]

def d2_184 : HL :=
  [[(6,9,9,1,2,699,1),(6,9,9,2,1,699,1),(9,6,9,1,2,699,1),(9,6,9,2,1,699,1)],
   [(6,9,10,1,2,769,1),(6,9,10,2,1,769,1),(9,6,10,1,2,769,1),(10,6,9,1,2,769,1),(9,6,10,2,1,769,1),(10,6,9,2,1,769,1)],
   [(6,9,11,1,2,839,1),(6,9,11,2,1,839,1),(9,6,11,1,2,839,1),(11,6,9,1,2,839,1),(9,6,11,2,1,839,1),(11,6,9,2,1,839,1)],
   [(6,9,12,1,2,909,1),(6,9,12,2,1,909,1),(9,6,12,1,2,909,1),(12,6,9,1,2,909,1),(9,6,12,2,1,909,1),(12,6,9,2,1,909,1)]]

def d2_185 : PL :=
  [(13,6,9,1122),(14,6,9,495),(15,6,9,261),(16,6,9,156),(17,6,9,102),(18,6,9,71),(19,6,9,53),(20,6,9,41),
   (21,6,9,32),(22,6,9,26),(24,6,9,19),(25,6,9,16),(26,6,9,14),(27,6,9,13),(28,6,9,11),(30,6,9,9),(31,6,9,9),
   (32,6,9,8),(33,6,9,7),(34,6,9,7),(36,6,9,6),(37,6,9,6),(38,6,9,5),(40,6,9,5),(42,6,9,4),(44,6,9,4),(46,6,9,4),
   (48,6,9,3),(50,6,9,3),(52,6,9,3),(54,6,9,3),(56,6,9,3),(9,6,58,10),(9,6,60,5)]

def d2_186 : HL :=
  [[(6,10,10,1,2,846,1),(6,10,10,2,1,846,1),(10,6,10,1,2,846,1),(10,6,10,2,1,846,1)],
   [(6,10,11,1,2,923,1),(6,10,11,2,1,923,1),(10,6,11,1,2,923,1),(11,6,10,1,2,923,1),(10,6,11,2,1,923,1),(11,6,10,2,1,923,1)],
   [(6,10,12,1,2,1000,1),(6,10,12,2,1,1000,1),(10,6,12,1,2,1000,1),(12,6,10,1,2,1000,1),(10,6,12,2,1,1000,1),(12,6,10,2,1,1000,1)],
   [(13,6,10,0,1,1314,0),(13,6,10,0,2,1314,0),(13,6,10,1,0,1314,0),(13,6,10,1,2,1077,1),(13,6,10,2,0,1314,0),(13,6,10,2,1,1077,1)]]

def d2_187 : HL :=
  [[(14,6,10,0,1,568,0),(14,6,10,0,2,568,0),(14,6,10,1,0,568,0),(14,6,10,1,2,568,1),(14,6,10,2,0,568,0),(14,6,10,2,1,568,1)]]

def d2_188 : PL :=
  [(15,6,10,295),(16,6,10,174),(17,6,10,113),(18,6,10,78),(19,6,10,57),(20,6,10,44),(21,6,10,35),(22,6,10,28),
   (24,6,10,20),(25,6,10,17),(26,6,10,15),(27,6,10,13),(28,6,10,12),(30,6,10,10),(31,6,10,9),(32,6,10,8),
   (33,6,10,8),(34,6,10,7),(36,6,10,6),(37,6,10,6),(38,6,10,6),(40,6,10,5),(42,6,10,5),(44,6,10,4),(46,6,10,4),
   (48,6,10,4),(50,6,10,3),(52,6,10,3),(54,6,10,3),(56,6,10,3),(58,6,10,3)]

def d2_189 : HL :=
  [[(6,11,11,1,2,1007,1),(6,11,11,2,1,1007,1),(11,6,11,1,2,1007,1),(11,6,11,2,1,1007,1)],
   [(6,11,12,1,2,1091,1),(6,11,12,2,1,1091,1),(11,6,12,1,2,1091,1),(12,6,11,1,2,1091,1),(11,6,12,2,1,1091,1),(12,6,11,2,1,1091,1)]]

def d2_190 : PL :=
  [(13,6,11,850),(14,6,11,388),(15,6,11,210),(16,6,11,128),(17,6,11,85),(18,6,11,61),(19,6,11,45),(20,6,11,35),
   (21,6,11,28),(22,6,11,23),(24,6,11,17),(25,6,11,15),(26,6,11,13),(27,6,11,11),(28,6,11,10),(30,6,11,9),
   (31,6,11,8),(32,6,11,7),(33,6,11,7),(34,6,11,6),(36,6,11,6),(38,6,11,5),(40,6,11,5),(42,6,11,4),(44,6,11,4),
   (46,6,11,4),(48,6,11,3),(50,6,11,3),(11,6,52,16),(11,6,54,11),(11,6,56,7),(11,6,58,5)]

def d2_191 : HL :=
  [[(6,12,12,1,2,1182,1),(6,12,12,2,1,1182,1),(12,6,12,1,2,1182,1),(12,6,12,2,1,1182,1)]]

def d2_192 : PL :=
  [(13,6,12,1134),(14,6,12,500),(15,6,12,263),(16,6,12,157),(17,6,12,103),(18,6,12,72),(19,6,12,53),(20,6,12,41),
   (21,6,12,32),(22,6,12,26),(24,6,12,19),(25,6,12,16),(26,6,12,14),(27,6,12,13),(28,6,12,11),(30,6,12,9),
   (31,6,12,9),(32,6,12,8),(33,6,12,7),(34,6,12,7),(36,6,12,6),(37,6,12,6),(38,6,12,5),(40,6,12,5),(42,6,12,4),
   (44,6,12,4),(46,6,12,4),(48,6,12,3),(50,6,12,3),(52,6,12,3),(54,6,12,3),(56,6,12,3),(13,6,13,626),
   (14,6,13,297),(15,6,13,166),(16,6,13,103),(17,6,13,70),(18,6,13,51),(19,6,13,38),(20,6,13,30),(21,6,13,24),
   (22,6,13,20),(24,6,13,15),(25,6,13,13),(26,6,13,11),(27,6,13,10),(28,6,13,9),(30,6,13,8),(31,6,13,7),
   (32,6,13,7),(33,6,13,6),(34,6,13,6),(36,6,13,5),(38,6,13,5),(40,6,13,4),(42,6,13,4),(44,6,13,4),(46,6,13,3),
   (13,6,48,15),(13,6,50,11),(13,6,52,8),(13,6,54,6),(14,6,14,430),(15,6,14,230),(16,6,14,139),(17,6,14,92),
   (18,6,14,65),(19,6,14,48),(20,6,14,37),(21,6,14,30),(22,6,14,25),(24,6,14,18),(25,6,14,15),(26,6,14,13),
   (27,6,14,12),(28,6,14,11),(30,6,14,9),(31,6,14,8),(32,6,14,7),(33,6,14,7),(34,6,14,6),(36,6,14,6),(37,6,14,5),
   (38,6,14,5),(40,6,14,5),(42,6,14,4),(44,6,14,4),(46,6,14,4),(48,6,14,3),(50,6,14,3),(52,6,14,3),(54,6,14,3),
   (15,6,15,128),(15,6,16,199),(17,6,15,57),(18,6,15,42),(19,6,15,32),(20,6,15,26),(21,6,15,21),(22,6,15,18),
   (24,6,15,13),(25,6,15,11),(26,6,15,10),(27,6,15,9),(28,6,15,8),(30,6,15,7),(32,6,15,6),(34,6,15,5),(36,6,15,5),
   (38,6,15,4),(40,6,15,4),(42,6,15,4),(15,6,44,13),(15,6,46,11),(15,6,48,9),(15,6,50,7),(15,6,52,5),
   (16,6,16,122),(17,6,16,82),(18,6,16,58),(19,6,16,44),(20,6,16,34),(21,6,16,27),(22,6,16,23),(24,6,16,16),
   (25,6,16,14),(26,6,16,13),(27,6,16,11),(28,6,16,10),(30,6,16,8),(31,6,16,8),(32,6,16,7),(33,6,16,7),
   (34,6,16,6),(36,6,16,5),(37,6,16,5),(38,6,16,5),(40,6,16,4),(42,6,16,4),(44,6,16,4),(46,6,16,3),(48,6,16,3),
   (50,6,16,3),(52,6,16,3),(17,6,17,46),(17,6,18,72),(19,6,17,27),(17,6,20,62),(21,6,17,18),(22,6,17,15),
   (24,6,17,11),(25,6,17,10),(26,6,17,9),(27,6,17,8),(17,6,28,34),(30,6,17,6),(17,6,32,25),(17,6,34,21),
   (36,6,17,4),(17,6,38,15),(17,6,40,13),(17,6,42,11),(17,6,44,9),(17,6,46,7),(17,6,48,6),(17,6,50,5),
   (18,6,18,52),(19,6,18,39),(20,6,18,31),(21,6,18,25),(22,6,18,21),(24,6,18,15),(25,6,18,13),(26,6,18,12),
   (27,6,18,10),(28,6,18,9),(30,6,18,8),(31,6,18,7),(32,6,18,7),(33,6,18,6),(34,6,18,6),(36,6,18,5),(37,6,18,5),
   (38,6,18,5),(40,6,18,4),(42,6,18,4),(44,6,18,4),(46,6,18,3),(48,6,18,3),(19,6,19,22),(19,6,20,35),(21,6,19,15),
   (19,6,22,31),(19,6,24,27),(19,6,26,24),(19,6,28,21),(19,6,30,18),(19,6,32,16),(19,6,34,14),(19,6,36,12)]

def d2_193 : PL :=
  [(19,6,38,10),(19,6,40,9),(19,6,42,8),(19,6,44,6),(19,6,46,6),(19,6,48,5),(20,6,20,27),(21,6,20,22),
   (22,6,20,19),(24,6,20,14),(25,6,20,12),(26,6,20,11),(27,6,20,10),(28,6,20,9),(30,6,20,7),(31,6,20,7),
   (32,6,20,6),(33,6,20,6),(34,6,20,6),(36,6,20,5),(37,6,20,5),(38,6,20,4),(40,6,20,4),(42,6,20,4),(44,6,20,3),
   (46,6,20,3),(21,6,21,13),(21,6,22,20),(21,6,24,18),(21,6,26,16),(21,6,28,14),(21,6,30,13),(21,6,32,11),
   (21,6,34,10),(21,6,36,9),(21,6,38,8),(21,6,40,7),(21,6,42,6),(21,6,44,5),(22,6,22,17),(22,6,24,15),
   (25,6,22,11),(26,6,22,10),(27,6,22,9),(28,6,22,8),(30,6,22,7),(31,6,22,6),(32,6,22,6),(33,6,22,6),(34,6,22,5),
   (36,6,22,5),(38,6,22,4),(40,6,22,4),(42,6,22,4),(44,6,22,3),(24,6,24,11),(25,6,24,10),(24,6,26,10),(27,6,24,8),
   (24,6,28,9),(30,6,24,6),(31,6,24,6),(32,6,24,6),(33,6,24,5),(34,6,24,5),(36,6,24,4),(38,6,24,4),(40,6,24,4),
   (25,6,26,9),(25,6,28,8),(25,6,30,8),(25,6,32,7),(25,6,34,6),(25,6,36,6),(25,6,38,5),(25,6,40,5),(26,6,26,8),
   (27,6,26,8),(26,6,28,8),(30,6,26,6),(31,6,26,5),(26,6,32,6),(33,6,26,5),(26,6,34,6),(36,6,26,4),(38,6,26,4),
   (27,6,28,7),(27,6,30,6),(27,6,32,6),(27,6,34,5),(27,6,36,5),(28,6,28,6),(28,6,30,6),(31,6,28,5),(28,6,32,5),
   (33,6,28,5),(34,6,28,4),(30,6,30,5),(31,6,30,5),(32,6,30,4)]

def d2_194 : HL :=
  [[(7,7,7,1,2,511,1),(7,7,7,2,1,511,1)],
   [(7,7,8,1,2,575,1),(7,7,8,2,1,575,1),(8,7,7,1,2,575,1),(8,7,7,2,1,575,1)],
   [(7,7,9,1,2,639,1),(7,7,9,2,1,639,1),(9,7,7,1,2,639,1),(9,7,7,2,1,639,1)],
   [(7,7,10,1,2,703,1),(7,7,10,2,1,703,1),(10,7,7,1,2,703,1),(10,7,7,2,1,703,1)]]

def d2_195 : HL :=
  [[(7,7,11,1,2,767,1),(7,7,11,2,1,767,1),(11,7,7,1,2,767,1),(11,7,7,2,1,767,1)],
   [(7,7,12,1,2,831,1),(7,7,12,2,1,831,1),(12,7,7,1,2,831,1),(12,7,7,2,1,831,1)],
   [(7,7,13,1,2,895,1),(7,7,13,2,1,895,1),(13,7,7,1,2,895,1),(13,7,7,2,1,895,1)],
   [(7,7,14,1,2,959,1),(7,7,14,2,1,959,1),(14,7,7,1,2,560,1),(14,7,7,2,1,560,1)]]

def d2_196 : PL :=
  [(15,7,7,291),(16,7,7,172),(17,7,7,112),(18,7,7,78),(19,7,7,57),(20,7,7,44),(21,7,7,34),(22,7,7,28),(24,7,7,20),
   (25,7,7,17),(26,7,7,15),(27,7,7,13),(28,7,7,12),(30,7,7,10),(31,7,7,9),(32,7,7,8),(33,7,7,8),(34,7,7,7),
   (36,7,7,6),(37,7,7,6),(38,7,7,5),(40,7,7,5),(42,7,7,5),(44,7,7,4),(46,7,7,4),(48,7,7,4),(50,7,7,3),(52,7,7,3),
   (54,7,7,3),(56,7,7,3),(58,7,7,3),(7,7,60,15)]

def d2_197 : HL :=
  [[(7,8,8,1,2,647,1),(7,8,8,2,1,647,1),(8,7,8,1,2,647,1),(8,7,8,2,1,647,1)],
   [(7,8,9,1,2,719,1),(7,8,9,2,1,719,1),(8,7,9,1,2,719,1),(9,7,8,1,2,719,1),(8,7,9,2,1,719,1),(9,7,8,2,1,719,1)],
   [(7,8,10,1,2,791,1),(7,8,10,2,1,791,1),(8,7,10,1,2,791,1),(10,7,8,1,2,791,1),(8,7,10,2,1,791,1),(10,7,8,2,1,791,1)],
   [(7,8,11,1,2,863,1),(7,8,11,2,1,863,1),(8,7,11,1,2,863,1),(11,7,8,1,2,863,1),(8,7,11,2,1,863,1),(11,7,8,2,1,863,1)]]

def d2_198 : HL :=
  [[(7,8,12,1,2,935,1),(7,8,12,2,1,935,1),(8,7,12,1,2,935,1),(12,7,8,1,2,935,1),(8,7,12,2,1,935,1),(12,7,8,2,1,935,1)],
   [(7,8,13,1,2,1007,1),(7,8,13,2,1,1007,1),(13,7,8,1,0,1336,0),(13,7,8,1,2,1007,1),(13,7,8,2,0,1336,0),(13,7,8,2,1,1007,1)],
   [(7,8,14,1,2,1079,1),(7,8,14,2,1,1079,1),(14,7,8,1,0,577,0),(14,7,8,1,2,577,1),(14,7,8,2,0,577,0),(14,7,8,2,1,577,1)]]

def d2_199 : PL :=
  [(15,7,8,299),(16,7,8,176),(17,7,8,114),(18,7,8,79),(19,7,8,58),(20,7,8,44),(21,7,8,35),(22,7,8,28),(24,7,8,20),
   (25,7,8,17),(26,7,8,15),(27,7,8,13),(28,7,8,12),(30,7,8,10),(31,7,8,9),(32,7,8,8),(33,7,8,8),(34,7,8,7),
   (36,7,8,6),(37,7,8,6),(38,7,8,6),(40,7,8,5),(42,7,8,5),(44,7,8,4),(46,7,8,4),(48,7,8,4),(50,7,8,3),(52,7,8,3),
   (54,7,8,3),(56,7,8,3),(58,7,8,3)]

def d2_200 : HL :=
  [[(7,9,9,1,2,799,1),(7,9,9,2,1,799,1),(9,7,9,1,2,799,1),(9,7,9,2,1,799,1)],
   [(7,9,10,1,2,879,1),(7,9,10,2,1,879,1),(9,7,10,1,2,879,1),(10,7,9,1,2,879,1),(9,7,10,2,1,879,1),(10,7,9,2,1,879,1)],
   [(7,9,11,1,2,959,1),(7,9,11,2,1,959,1),(9,7,11,1,2,959,1),(11,7,9,1,2,959,1),(9,7,11,2,1,959,1),(11,7,9,2,1,959,1)],
   [(7,9,12,1,2,1039,1),(7,9,12,2,1,1039,1),(9,7,12,1,2,1039,1),(12,7,9,1,2,1039,1),(9,7,12,2,1,1039,1),(12,7,9,2,1,1039,1)]]

def d2_201 : PL :=
  [(13,7,9,1019),(14,7,9,455),(15,7,9,242),(16,7,9,146),(17,7,9,96),(18,7,9,67),(19,7,9,50),(20,7,9,39),
   (21,7,9,31),(22,7,9,25),(24,7,9,18),(25,7,9,16),(26,7,9,14),(27,7,9,12),(28,7,9,11),(30,7,9,9),(31,7,9,8),
   (32,7,9,8),(33,7,9,7),(34,7,9,7),(36,7,9,6),(37,7,9,5),(38,7,9,5),(40,7,9,5),(42,7,9,4),(44,7,9,4),(46,7,9,4),
   (48,7,9,3),(50,7,9,3),(52,7,9,3),(54,7,9,3),(9,7,56,15),(9,7,58,8)]

def d2_202 : HL :=
  [[(7,10,10,1,2,967,1),(7,10,10,2,1,967,1),(10,7,10,1,2,967,1),(10,7,10,2,1,967,1)],
   [(7,10,11,1,2,1055,1),(7,10,11,2,1,1055,1),(10,7,11,1,2,1055,1),(11,7,10,1,2,1055,1),(10,7,11,2,1,1055,1),(11,7,10,2,1,1055,1)],
   [(7,10,12,1,2,1143,1),(7,10,12,2,1,1143,1),(10,7,12,1,2,1143,1),(12,7,10,1,2,1143,1),(10,7,12,2,1,1143,1),(12,7,10,2,1,1143,1)]]

def d2_203 : PL :=
  [(13,7,10,1193),(14,7,10,522),(15,7,10,274),(16,7,10,163),(17,7,10,106),(18,7,10,74),(19,7,10,54),(20,7,10,42),
   (21,7,10,33),(22,7,10,27),(24,7,10,19),(25,7,10,17),(26,7,10,15),(27,7,10,13),(28,7,10,12),(30,7,10,9),
   (31,7,10,9),(32,7,10,8),(33,7,10,7),(34,7,10,7),(36,7,10,6),(37,7,10,6),(38,7,10,5),(40,7,10,5),(42,7,10,4),
   (44,7,10,4),(46,7,10,4),(48,7,10,4),(50,7,10,3),(52,7,10,3),(54,7,10,3),(56,7,10,3)]

def d2_204 : HL :=
  [[(7,11,11,1,2,1151,1),(7,11,11,2,1,1151,1),(11,7,11,1,2,1151,1),(11,7,11,2,1,1151,1)],
   [(7,11,12,1,2,1247,1),(7,11,12,2,1,1247,1),(11,7,12,1,2,1247,1),(12,7,11,1,2,1247,1),(11,7,12,2,1,1247,1),(12,7,11,2,1,1247,1)]]

def d2_205 : PL :=
  [(13,7,11,772),(14,7,11,357),(15,7,11,195),(16,7,11,120),(17,7,11,80),(18,7,11,57),(19,7,11,43),(20,7,11,34),
   (21,7,11,27),(22,7,11,22),(24,7,11,16),(25,7,11,14),(26,7,11,12),(27,7,11,11),(28,7,11,10),(30,7,11,8),
   (31,7,11,8),(32,7,11,7),(33,7,11,7),(34,7,11,6),(36,7,11,5),(38,7,11,5),(40,7,11,4),(42,7,11,4),(44,7,11,4),
   (46,7,11,3),(48,7,11,3),(50,7,11,3),(11,7,52,14),(11,7,54,9),(11,7,56,6)]

def d2_206 : HL :=
  [[(7,12,12,1,2,1351,1),(7,12,12,2,1,1351,1),(12,7,12,1,2,1351,1),(12,7,12,2,1,1351,1)]]

def d2_207 : PL :=
  [(13,7,12,1030),(14,7,12,459),(15,7,12,244),(16,7,12,147),(17,7,12,97),(18,7,12,68),(19,7,12,50),(20,7,12,39),
   (21,7,12,31),(22,7,12,25),(24,7,12,18),(25,7,12,16),(26,7,12,14),(27,7,12,12),(28,7,12,11),(30,7,12,9),
   (31,7,12,8),(32,7,12,8),(33,7,12,7),(34,7,12,7),(36,7,12,6),(37,7,12,6),(38,7,12,5),(40,7,12,5),(42,7,12,4),
   (44,7,12,4),(46,7,12,4),(48,7,12,3),(50,7,12,3),(52,7,12,3),(54,7,12,3),(13,7,13,569),(14,7,13,273),
   (15,7,13,154),(16,7,13,97),(17,7,13,66),(18,7,13,48),(19,7,13,36),(20,7,13,29),(21,7,13,23),(22,7,13,19),
   (24,7,13,14),(25,7,13,13),(26,7,13,11),(27,7,13,10),(28,7,13,9),(30,7,13,8),(31,7,13,7),(32,7,13,6),
   (34,7,13,6),(36,7,13,5),(38,7,13,5),(40,7,13,4),(42,7,13,4),(44,7,13,3),(46,7,13,3),(13,7,48,13),(13,7,50,10),
   (13,7,52,7),(13,7,54,5),(14,7,14,395),(15,7,14,214),(16,7,14,130),(17,7,14,87),(18,7,14,61),(19,7,14,46),
   (20,7,14,36),(21,7,14,29),(22,7,14,23),(24,7,14,17),(25,7,14,15),(26,7,14,13),(27,7,14,12),(28,7,14,10),
   (30,7,14,9),(31,7,14,8),(32,7,14,7),(33,7,14,7),(34,7,14,6),(36,7,14,6),(37,7,14,5),(38,7,14,5),(40,7,14,5),
   (42,7,14,4),(44,7,14,4),(46,7,14,4),(48,7,14,3),(50,7,14,3),(52,7,14,3),(15,7,15,119),(15,7,16,184),
   (17,7,15,54),(18,7,15,39),(19,7,15,30),(20,7,15,24),(21,7,15,20),(22,7,15,17),(24,7,15,13),(25,7,15,11),
   (26,7,15,10),(27,7,15,9),(28,7,15,8),(30,7,15,7),(32,7,15,6),(34,7,15,5),(36,7,15,5),(38,7,15,4),(40,7,15,4),
   (15,7,42,15),(15,7,44,12),(15,7,46,10),(15,7,48,8),(15,7,50,6),(16,7,16,114),(17,7,16,77),(18,7,16,55),
   (19,7,16,41),(20,7,16,32),(21,7,16,26),(22,7,16,22),(24,7,16,16),(25,7,16,14),(26,7,16,12),(27,7,16,11),
   (28,7,16,10),(30,7,16,8),(31,7,16,7),(32,7,16,7),(33,7,16,6),(34,7,16,6),(36,7,16,5),(37,7,16,5),(38,7,16,5),
   (40,7,16,4),(42,7,16,4),(44,7,16,4),(46,7,16,3),(48,7,16,3),(50,7,16,3),(17,7,17,43),(17,7,18,67),(19,7,17,25),
   (17,7,20,59),(17,7,21,27),(17,7,22,51),(24,7,17,11),(25,7,17,10),(26,7,17,9),(17,7,28,32),(17,7,30,27),
   (17,7,32,23),(17,7,34,20),(36,7,17,4),(17,7,38,14),(17,7,40,12),(17,7,42,10),(17,7,44,8),(17,7,46,7),
   (17,7,48,6),(18,7,18,49),(19,7,18,37),(20,7,18,29),(21,7,18,24),(22,7,18,20),(24,7,18,14),(25,7,18,13),
   (26,7,18,11),(27,7,18,10),(28,7,18,9),(30,7,18,8),(31,7,18,7),(32,7,18,7),(33,7,18,6),(34,7,18,6),(36,7,18,5),
   (37,7,18,5),(38,7,18,5),(40,7,18,4),(42,7,18,4),(44,7,18,4),(46,7,18,3),(48,7,18,3),(19,7,19,21),(19,7,20,33),
   (21,7,19,14),(19,7,22,29),(19,7,24,26),(19,7,26,23),(19,7,28,20),(19,7,30,17),(19,7,32,15),(19,7,34,13),
   (19,7,36,11),(19,7,38,10),(19,7,40,8),(19,7,42,7),(19,7,44,6),(19,7,46,5),(20,7,20,26),(21,7,20,21)]

def d2_208 : PL :=
  [(22,7,20,18),(24,7,20,13),(25,7,20,12),(26,7,20,10),(27,7,20,9),(28,7,20,8),(30,7,20,7),(31,7,20,7),
   (32,7,20,6),(33,7,20,6),(34,7,20,5),(36,7,20,5),(38,7,20,4),(40,7,20,4),(42,7,20,4),(44,7,20,3),(21,7,22,19),
   (21,7,24,17),(21,7,26,15),(21,7,28,14),(21,7,30,12),(21,7,32,11),(21,7,34,9),(21,7,36,8),(21,7,38,7),
   (21,7,40,6),(21,7,42,6),(21,7,44,5),(22,7,22,16),(24,7,22,12),(25,7,22,11),(26,7,22,10),(27,7,22,9),
   (28,7,22,8),(22,7,30,10),(31,7,22,6),(32,7,22,6),(33,7,22,5),(34,7,22,5),(36,7,22,5),(38,7,22,4),(40,7,22,4),
   (42,7,22,3),(24,7,24,11),(25,7,24,10),(24,7,26,10),(27,7,24,8),(24,7,28,9),(30,7,24,6),(31,7,24,6),(32,7,24,5),
   (33,7,24,5),(34,7,24,5),(36,7,24,4),(38,7,24,4),(25,7,26,9),(25,7,28,8),(25,7,30,7),(25,7,32,7),(25,7,34,6),
   (25,7,36,5),(25,7,38,5),(26,7,26,8),(27,7,26,7),(26,7,28,7),(30,7,26,6),(31,7,26,5),(26,7,32,6),(33,7,26,5),
   (34,7,26,4),(36,7,26,4),(27,7,28,7),(27,7,30,6),(27,7,32,6),(27,7,34,5),(28,7,28,6),(28,7,30,6),(31,7,28,5),
   (28,7,32,5),(34,7,28,4),(30,7,30,5)]

def d2_209 : HL :=
  [[(8,8,8,1,2,728,1),(8,8,8,2,1,728,1)],
   [(8,8,9,1,2,809,1),(8,8,9,2,1,809,1),(9,8,8,1,2,809,1),(9,8,8,2,1,809,1)],
   [(8,8,10,1,2,890,1),(8,8,10,2,1,890,1),(10,8,8,1,2,890,1),(10,8,8,2,1,890,1)],
   [(8,8,11,1,2,971,1),(8,8,11,2,1,971,1),(11,8,8,1,2,971,1),(11,8,8,2,1,971,1)]]

def d2_210 : HL :=
  [[(8,8,12,1,2,1052,1),(8,8,12,2,1,1052,1),(12,8,8,1,2,1052,1),(12,8,8,2,1,1052,1)],
   [(13,8,8,0,1,1382,0),(13,8,8,0,2,1382,0),(13,8,8,1,0,1382,0),(13,8,8,1,2,1133,1),(13,8,8,2,0,1382,0),(13,8,8,2,1,1133,1)],
   [(14,8,8,0,1,594,0),(14,8,8,0,2,594,0),(14,8,8,1,0,594,0),(14,8,8,1,2,594,1),(14,8,8,2,0,594,0),(14,8,8,2,1,594,1)]]

def d2_211 : PL :=
  [(15,8,8,307),(16,8,8,180),(17,8,8,116),(18,8,8,81),(19,8,8,59),(20,8,8,45),(21,8,8,36),(22,8,8,29),(24,8,8,20),
   (25,8,8,18),(26,8,8,15),(27,8,8,14),(28,8,8,12),(30,8,8,10),(31,8,8,9),(32,8,8,8),(33,8,8,8),(34,8,8,7),
   (36,8,8,6),(37,8,8,6),(38,8,8,6),(40,8,8,5),(42,8,8,5),(44,8,8,4),(46,8,8,4),(48,8,8,4),(50,8,8,3),(52,8,8,3),
   (54,8,8,3),(56,8,8,3),(58,8,8,3)]

def d2_212 : HL :=
  [[(8,9,9,1,2,899,1),(8,9,9,2,1,899,1),(9,8,9,1,2,899,1),(9,8,9,2,1,899,1)],
   [(8,9,10,1,2,989,1),(8,9,10,2,1,989,1),(9,8,10,1,2,989,1),(10,8,9,1,2,989,1),(9,8,10,2,1,989,1),(10,8,9,2,1,989,1)],
   [(8,9,11,1,2,1079,1),(8,9,11,2,1,1079,1),(9,8,11,1,2,1079,1),(11,8,9,1,2,1079,1),(9,8,11,2,1,1079,1),(11,8,9,2,1,1079,1)],
   [(8,9,12,1,2,1169,1),(8,9,12,2,1,1169,1),(9,8,12,1,2,1169,1),(12,8,9,1,2,1169,1),(9,8,12,2,1,1169,1),(12,8,9,2,1,1169,1)]]

def d2_213 : PL :=
  [(13,8,9,1054),(14,8,9,469),(15,8,9,249),(16,8,9,149),(17,8,9,98),(18,8,9,69),(19,8,9,51),(20,8,9,39),
   (21,8,9,31),(22,8,9,26),(24,8,9,18),(25,8,9,16),(26,8,9,14),(27,8,9,12),(28,8,9,11),(30,8,9,9),(31,8,9,8),
   (32,8,9,8),(33,8,9,7),(34,8,9,7),(36,8,9,6),(37,8,9,6),(38,8,9,5),(40,8,9,5),(42,8,9,4),(44,8,9,4),(46,8,9,4),
   (48,8,9,3),(50,8,9,3),(52,8,9,3),(54,8,9,3),(9,8,56,16)]

def d2_214 : HL :=
  [[(8,10,10,1,2,1088,1),(8,10,10,2,1,1088,1),(10,8,10,1,2,1088,1),(10,8,10,2,1,1088,1)],
   [(8,10,11,1,2,1187,1),(8,10,11,2,1,1187,1),(10,8,11,1,2,1187,1),(11,8,10,1,2,1187,1),(10,8,11,2,1,1187,1),(11,8,10,2,1,1187,1)],
   [(8,10,12,1,2,1286,1),(8,10,12,2,1,1286,1),(10,8,12,1,2,1286,1),(12,8,10,1,2,1286,1),(10,8,12,2,1,1286,1),(12,8,10,2,1,1286,1)]]

def d2_215 : PL :=
  [(13,8,10,1234),(14,8,10,538),(15,8,10,281),(16,8,10,167),(17,8,10,108),(18,8,10,75),(19,8,10,55),(20,8,10,43),
   (21,8,10,34),(22,8,10,27),(24,8,10,19),(25,8,10,17),(26,8,10,15),(27,8,10,13),(28,8,10,12),(30,8,10,10),
   (31,8,10,9),(32,8,10,8),(33,8,10,7),(34,8,10,7),(36,8,10,6),(37,8,10,6),(38,8,10,5),(40,8,10,5),(42,8,10,4),
   (44,8,10,4),(46,8,10,4),(48,8,10,4),(50,8,10,3),(52,8,10,3),(54,8,10,3),(56,8,10,3)]

def d2_216 : HL :=
  [[(8,11,11,1,2,1295,1),(8,11,11,2,1,1295,1),(11,8,11,1,2,1295,1),(11,8,11,2,1,1295,1)],
   [(8,11,12,1,2,1403,1),(8,11,12,2,1,1403,1),(11,8,12,1,2,1403,1),(12,8,11,1,2,1403,1),(11,8,12,2,1,1403,1),(12,8,11,2,1,1403,1)]]

def d2_217 : PL :=
  [(13,8,11,799),(14,8,11,368),(15,8,11,200),(16,8,11,123),(17,8,11,82),(18,8,11,58),(19,8,11,44),(20,8,11,34),
   (21,8,11,27),(22,8,11,23),(24,8,11,16),(25,8,11,14),(26,8,11,13),(27,8,11,11),(28,8,11,10),(30,8,11,8),
   (31,8,11,8),(32,8,11,7),(33,8,11,7),(34,8,11,6),(36,8,11,5),(38,8,11,5),(40,8,11,4),(42,8,11,4),(44,8,11,4),
   (46,8,11,3),(48,8,11,3),(50,8,11,3),(11,8,52,15),(11,8,54,10)]

def d2_218 : HL :=
  [[(8,12,12,1,2,1520,1),(8,12,12,2,1,1520,1),(12,8,12,1,2,1520,1),(12,8,12,2,1,1520,1)]]

def d2_219 : PL :=
  [(13,8,12,1065),(14,8,12,473),(15,8,12,251),(16,8,12,150),(17,8,12,99),(18,8,12,69),(19,8,12,51),(20,8,12,39),
   (21,8,12,31),(22,8,12,26),(24,8,12,18),(25,8,12,16),(26,8,12,14),(27,8,12,12),(28,8,12,11),(30,8,12,9),
   (31,8,12,8),(32,8,12,8),(33,8,12,7),(34,8,12,7),(36,8,12,6),(37,8,12,6),(38,8,12,5),(40,8,12,5),(42,8,12,4),
   (44,8,12,4),(46,8,12,4),(48,8,12,3),(50,8,12,3),(52,8,12,3),(54,8,12,3),(13,8,13,588),(14,8,13,281),
   (15,8,13,158),(16,8,13,99),(17,8,13,67),(18,8,13,49),(19,8,13,37),(20,8,13,29),(21,8,13,24),(22,8,13,20),
   (24,8,13,14),(25,8,13,13),(26,8,13,11),(27,8,13,10),(28,8,13,9),(30,8,13,8),(31,8,13,7),(32,8,13,7),
   (33,8,13,6),(34,8,13,6),(36,8,13,5),(38,8,13,5),(40,8,13,4),(42,8,13,4),(44,8,13,4),(46,8,13,3),(13,8,48,14),
   (13,8,50,10),(13,8,52,8),(14,8,14,407),(15,8,14,219),(16,8,14,133),(17,8,14,88),(18,8,14,63),(19,8,14,47),
   (20,8,14,36),(21,8,14,29),(22,8,14,24),(24,8,14,17),(25,8,14,15),(26,8,14,13),(27,8,14,12),(28,8,14,10),
   (30,8,14,9),(31,8,14,8),(32,8,14,7),(33,8,14,7),(34,8,14,6),(36,8,14,6),(37,8,14,5),(38,8,14,5),(40,8,14,5),
   (42,8,14,4),(44,8,14,4),(46,8,14,4),(48,8,14,3),(50,8,14,3),(52,8,14,3),(15,8,15,122),(15,8,16,189),
   (17,8,15,55),(18,8,15,40),(19,8,15,31),(20,8,15,25),(21,8,15,20),(22,8,15,17),(24,8,15,13),(25,8,15,11),
   (26,8,15,10),(27,8,15,9),(28,8,15,8),(30,8,15,7),(32,8,15,6),(34,8,15,5),(36,8,15,5),(38,8,15,4),(40,8,15,4),
   (15,8,42,16),(15,8,44,13),(15,8,46,10),(15,8,48,8),(15,8,50,7),(16,8,16,117),(17,8,16,78),(18,8,16,56),
   (19,8,16,42),(20,8,16,33),(21,8,16,27),(22,8,16,22),(24,8,16,16),(25,8,16,14),(26,8,16,12),(27,8,16,11),
   (28,8,16,10),(30,8,16,8),(31,8,16,8),(32,8,16,7),(33,8,16,6),(34,8,16,6),(36,8,16,5),(37,8,16,5),(38,8,16,5),
   (40,8,16,4),(42,8,16,4),(44,8,16,4),(46,8,16,3),(48,8,16,3),(50,8,16,3),(17,8,17,44),(17,8,18,69),(19,8,17,26),
   (17,8,20,60),(17,8,21,28),(17,8,22,52),(24,8,17,11),(25,8,17,10),(26,8,17,9),(27,8,17,8),(17,8,28,33),
   (17,8,30,28),(17,8,32,24),(17,8,34,20),(36,8,17,4),(17,8,38,14),(17,8,40,12),(17,8,42,10),(17,8,44,8),
   (17,8,46,7),(17,8,48,6),(18,8,18,50),(19,8,18,38),(20,8,18,30),(21,8,18,24),(22,8,18,20),(24,8,18,15),
   (25,8,18,13),(26,8,18,11),(27,8,18,10),(28,8,18,9),(30,8,18,8),(31,8,18,7),(32,8,18,7),(33,8,18,6),(34,8,18,6),
   (36,8,18,5),(37,8,18,5),(38,8,18,5),(40,8,18,4),(42,8,18,4),(44,8,18,4),(46,8,18,3),(19,8,19,21),(19,8,20,34),
   (21,8,19,15),(19,8,22,30),(19,8,24,26),(19,8,26,23),(19,8,28,20),(19,8,30,18),(19,8,32,15),(19,8,34,13),
   (19,8,36,11),(19,8,38,10),(19,8,40,9),(19,8,42,7),(19,8,44,6),(19,8,46,5),(20,8,20,27),(21,8,20,22)]

def d2_220 : PL :=
  [(22,8,20,18),(24,8,20,13),(25,8,20,12),(26,8,20,11),(27,8,20,9),(28,8,20,9),(30,8,20,7),(31,8,20,7),
   (32,8,20,6),(33,8,20,6),(34,8,20,5),(36,8,20,5),(38,8,20,4),(40,8,20,4),(42,8,20,4),(44,8,20,3),(21,8,22,20),
   (21,8,24,18),(21,8,26,16),(21,8,28,14),(21,8,30,12),(21,8,32,11),(21,8,34,10),(21,8,36,8),(21,8,38,7),
   (21,8,40,7),(21,8,42,6),(22,8,22,16),(24,8,22,12),(25,8,22,11),(26,8,22,10),(27,8,22,9),(28,8,22,8),
   (30,8,22,7),(31,8,22,6),(32,8,22,6),(33,8,22,5),(34,8,22,5),(36,8,22,5),(38,8,22,4),(40,8,22,4),(42,8,22,3),
   (24,8,24,11),(25,8,24,10),(24,8,26,10),(27,8,24,8),(24,8,28,9),(30,8,24,6),(31,8,24,6),(32,8,24,5),(33,8,24,5),
   (34,8,24,5),(36,8,24,4),(38,8,24,4),(25,8,26,9),(25,8,28,8),(25,8,30,7),(25,8,32,7),(25,8,34,6),(25,8,36,6),
   (26,8,26,8),(27,8,26,7),(26,8,28,7),(30,8,26,6),(31,8,26,5),(26,8,32,6),(34,8,26,4),(36,8,26,4),(27,8,28,7),
   (27,8,30,6),(27,8,32,6),(27,8,34,5),(28,8,28,6),(28,8,30,6),(31,8,28,5),(28,8,32,5),(30,8,30,5)]

def d2_221 : HL :=
  [[(9,9,9,1,2,999,1),(9,9,9,2,1,999,1)],
   [(9,9,10,1,2,1099,1),(9,9,10,2,1,1099,1),(10,9,9,1,2,1099,1),(10,9,9,2,1,1099,1)],
   [(9,9,11,1,2,1199,1),(9,9,11,2,1,1199,1),(11,9,9,1,2,1199,1),(11,9,9,2,1,1199,1)],
   [(9,9,12,1,2,1299,1),(9,9,12,2,1,1299,1),(12,9,9,1,2,1299,1),(12,9,9,2,1,1299,1)]]

def d2_222 : PL :=
  [(13,9,9,804),(14,9,9,370),(15,9,9,201),(16,9,9,123),(17,9,9,82),(18,9,9,59),(19,9,9,44),(20,9,9,34),
   (21,9,9,28),(22,9,9,23),(24,9,9,16),(25,9,9,14),(26,9,9,13),(27,9,9,11),(28,9,9,10),(30,9,9,8),(31,9,9,8),
   (32,9,9,7),(33,9,9,7),(34,9,9,6),(36,9,9,5),(38,9,9,5),(40,9,9,4),(42,9,9,4),(44,9,9,4),(46,9,9,3),(48,9,9,3),
   (50,9,9,3),(52,9,9,3),(54,9,9,3)]

def d2_223 : HL :=
  [[(9,10,10,1,2,1209,1),(9,10,10,2,1,1209,1),(10,9,10,1,2,1209,1),(10,9,10,2,1,1209,1)],
   [(9,10,11,1,2,1319,1),(9,10,11,2,1,1319,1),(10,9,11,1,2,1319,1),(11,9,10,1,2,1319,1),(10,9,11,2,1,1319,1),(11,9,10,2,1,1319,1)],
   [(9,10,12,1,2,1429,1),(9,10,12,2,1,1429,1),(10,9,12,1,2,1429,1),(12,9,10,1,2,1429,1),(10,9,12,2,1,1429,1),(12,9,10,2,1,1429,1)]]

def d2_224 : PL :=
  [(13,9,10,941),(14,9,10,425),(15,9,10,228),(16,9,10,138),(17,9,10,91),(18,9,10,64),(19,9,10,48),(20,9,10,37),
   (21,9,10,30),(22,9,10,24),(24,9,10,17),(25,9,10,15),(26,9,10,13),(27,9,10,12),(28,9,10,11),(30,9,10,9),
   (31,9,10,8),(32,9,10,7),(33,9,10,7),(34,9,10,6),(36,9,10,6),(37,9,10,5),(38,9,10,5),(40,9,10,5),(42,9,10,4),
   (44,9,10,4),(46,9,10,4),(48,9,10,3),(50,9,10,3),(52,9,10,3),(54,9,10,3)]

def d2_225 : HL :=
  [[(9,11,11,1,2,1439,1),(9,11,11,2,1,1439,1),(11,9,11,1,2,1439,1),(11,9,11,2,1,1439,1)],
   [(9,11,12,1,2,1559,1),(9,11,12,2,1,1559,1),(11,9,12,1,2,1559,1),(12,9,11,1,2,1559,1),(11,9,12,2,1,1559,1),(12,9,11,2,1,1559,1)]]

def d2_226 : PL :=
  [(13,9,11,609),(14,9,11,290),(15,9,11,162),(16,9,11,102),(17,9,11,69),(18,9,11,50),(19,9,11,38),(20,9,11,30),
   (21,9,11,24),(22,9,11,20),(24,9,11,15),(25,9,11,13),(26,9,11,11),(27,9,11,10),(28,9,11,9),(30,9,11,8),
   (31,9,11,7),(32,9,11,7),(34,9,11,6),(36,9,11,5),(38,9,11,5),(40,9,11,4),(42,9,11,4),(44,9,11,4),(46,9,11,3),
   (48,9,11,3),(11,9,50,15),(11,9,52,10)]

def d2_227 : HL :=
  [[(9,12,12,1,2,1689,1),(9,12,12,2,1,1689,1),(12,9,12,1,2,1689,1),(12,9,12,2,1,1689,1)]]

def d2_228 : PL :=
  [(13,9,12,813),(14,9,12,373),(15,9,12,203),(16,9,12,124),(17,9,12,83),(18,9,12,59),(19,9,12,44),(20,9,12,34),
   (21,9,12,28),(22,9,12,23),(24,9,12,16),(25,9,12,14),(26,9,12,13),(27,9,12,11),(28,9,12,10),(30,9,12,8),
   (31,9,12,8),(32,9,12,7),(33,9,12,7),(34,9,12,6),(36,9,12,5),(37,9,12,5),(38,9,12,5),(40,9,12,4),(42,9,12,4),
   (44,9,12,4),(46,9,12,3),(48,9,12,3),(50,9,12,3),(52,9,12,3),(13,9,13,449),(14,9,13,222),(15,9,13,128),
   (16,9,13,82),(17,9,13,57),(18,9,13,42),(19,9,13,32),(20,9,13,25),(21,9,13,21),(22,9,13,17),(24,9,13,13),
   (25,9,13,11),(26,9,13,10),(27,9,13,9),(28,9,13,8),(30,9,13,7),(32,9,13,6),(34,9,13,5),(36,9,13,5),(38,9,13,4),
   (40,9,13,4),(42,9,13,4),(44,9,13,3),(13,9,46,14),(13,9,48,10),(13,9,50,8),(14,9,14,321),(15,9,14,178),
   (16,9,14,110),(17,9,14,74),(18,9,14,53),(19,9,14,40),(20,9,14,32),(21,9,14,26),(22,9,14,21),(24,9,14,15),
   (25,9,14,13),(26,9,14,12),(27,9,14,11),(28,9,14,10),(30,9,14,8),(31,9,14,7),(32,9,14,7),(33,9,14,6),
   (34,9,14,6),(36,9,14,5),(38,9,14,5),(40,9,14,4),(42,9,14,4),(44,9,14,4),(46,9,14,3),(48,9,14,3),(15,9,15,99),
   (15,9,16,153),(17,9,15,46),(18,9,15,34),(19,9,15,27),(20,9,15,22),(21,9,15,18),(22,9,15,15),(24,9,15,11),
   (25,9,15,10),(26,9,15,9),(28,9,15,7),(30,9,15,6),(32,9,15,5),(34,9,15,5),(36,9,15,4),(38,9,15,4),(15,9,40,16),
   (15,9,42,13),(15,9,44,10),(15,9,46,8),(15,9,48,7),(16,9,16,97),(17,9,16,66),(18,9,16,48),(19,9,16,36),
   (20,9,16,29),(21,9,16,23),(22,9,16,19),(24,9,16,14),(25,9,16,12),(26,9,16,11),(27,9,16,10),(28,9,16,9),
   (30,9,16,8),(31,9,16,7),(32,9,16,6),(33,9,16,6),(34,9,16,6),(36,9,16,5),(38,9,16,5),(40,9,16,4),(42,9,16,4),
   (44,9,16,3),(46,9,16,3),(17,9,17,37),(17,9,18,58),(19,9,17,22),(17,9,20,50),(21,9,17,15),(17,9,22,44),
   (24,9,17,10),(17,9,26,32),(17,9,28,28),(17,9,30,24),(17,9,32,20),(34,9,17,4),(17,9,36,14),(17,9,38,12),
   (17,9,40,10),(17,9,42,8),(17,9,44,7),(18,9,18,42),(19,9,18,33),(20,9,18,26),(21,9,18,21),(22,9,18,18),
   (24,9,18,13),(25,9,18,12),(26,9,18,10),(27,9,18,9),(28,9,18,8),(30,9,18,7),(31,9,18,7),(32,9,18,6),(33,9,18,6),
   (34,9,18,5),(36,9,18,5),(38,9,18,4),(40,9,18,4),(42,9,18,4),(44,9,18,3),(19,9,19,18),(19,9,20,29),(19,9,22,26),
   (19,9,24,23),(19,9,26,20),(19,9,28,17),(19,9,30,15),(19,9,32,13),(19,9,34,11),(19,9,36,10),(19,9,38,8),
   (19,9,40,7),(19,9,42,6),(20,9,20,23),(21,9,20,19),(22,9,20,16),(24,9,20,12),(25,9,20,11),(26,9,20,10),
   (27,9,20,9),(28,9,20,8),(30,9,20,7),(31,9,20,6),(32,9,20,6),(33,9,20,5),(34,9,20,5),(36,9,20,4),(38,9,20,4),
   (40,9,20,4),(21,9,22,17),(21,9,24,15),(21,9,26,14),(21,9,28,12),(21,9,30,11),(21,9,32,10),(21,9,34,8)]

def d2_229 : PL :=
  [(21,9,36,7),(21,9,38,7),(21,9,40,6),(22,9,22,15),(24,9,22,11),(25,9,22,10),(26,9,22,9),(27,9,22,8),(28,9,22,7),
   (30,9,22,6),(31,9,22,6),(32,9,22,5),(34,9,22,5),(36,9,22,4),(38,9,22,4),(24,9,24,10),(25,9,24,9),(24,9,26,9),
   (27,9,24,7),(24,9,28,8),(30,9,24,6),(31,9,24,5),(32,9,24,5),(34,9,24,4),(36,9,24,4),(25,9,26,8),(25,9,28,7),
   (25,9,30,7),(25,9,32,6),(25,9,34,5),(26,9,26,7),(27,9,26,7),(28,9,26,6),(26,9,30,6),(26,9,32,6),(27,9,28,6),
   (27,9,30,6),(28,9,28,6),(28,9,30,5)]

def d2_230 : HL :=
  [[(10,10,10,1,2,1330,1),(10,10,10,2,1,1330,1)]]

def d2_231 : PL :=
  [(11,10,10,14637)]

def d2_232 : HL :=
  [[(10,10,12,1,2,1572,1),(10,10,12,2,1,1572,1),(12,10,10,1,2,1572,1),(12,10,10,2,1,1572,1)]]

def d2_233 : PL :=
  [(13,10,10,1102),(14,10,10,487),(15,10,10,257),(16,10,10,154),(17,10,10,101),(18,10,10,71),(19,10,10,52),
   (20,10,10,40),(21,10,10,32),(22,10,10,26),(24,10,10,19),(25,10,10,16),(26,10,10,14),(27,10,10,13),
   (28,10,10,11),(30,10,10,9),(31,10,10,8),(32,10,10,8),(33,10,10,7),(34,10,10,7),(36,10,10,6),(37,10,10,6),
   (38,10,10,5),(40,10,10,5),(42,10,10,4),(44,10,10,4),(46,10,10,4),(48,10,10,3),(50,10,10,3),(52,10,10,3),
   (54,10,10,3),(11,10,11,7963),(12,10,11,1956),(13,10,11,713),(14,10,11,333),(15,10,11,183),(16,10,11,113),
   (17,10,11,76),(18,10,11,55),(19,10,11,41),(20,10,11,32),(21,10,11,26),(22,10,11,22),(24,10,11,16),
   (25,10,11,14),(26,10,11,12),(27,10,11,11),(28,10,11,10),(30,10,11,8),(31,10,11,7),(32,10,11,7),(33,10,11,6),
   (34,10,11,6),(36,10,11,5),(38,10,11,5),(40,10,11,4),(42,10,11,4),(44,10,11,4),(46,10,11,3),(48,10,11,3),
   (50,10,11,3),(11,10,52,12),(12,10,12,2737),(13,10,12,951),(14,10,12,428),(15,10,12,229),(16,10,12,139),
   (17,10,12,92),(18,10,12,65),(19,10,12,48),(20,10,12,37),(21,10,12,30),(22,10,12,24),(24,10,12,18),
   (25,10,12,15),(26,10,12,13),(27,10,12,12),(28,10,12,11),(30,10,12,9),(31,10,12,8),(32,10,12,7),(33,10,12,7),
   (34,10,12,6),(36,10,12,6),(37,10,12,5),(38,10,12,5),(40,10,12,5),(42,10,12,4),(44,10,12,4),(46,10,12,4),
   (48,10,12,3),(50,10,12,3),(52,10,12,3),(13,10,13,525),(14,10,13,255),(15,10,13,144),(16,10,13,91),
   (17,10,13,63),(18,10,13,46),(19,10,13,35),(20,10,13,28),(21,10,13,22),(22,10,13,19),(24,10,13,14),
   (25,10,13,12),(26,10,13,11),(27,10,13,10),(28,10,13,9),(30,10,13,7),(31,10,13,7),(32,10,13,6),(34,10,13,6),
   (36,10,13,5),(38,10,13,4),(40,10,13,4),(42,10,13,4),(44,10,13,3),(13,10,46,16),(13,10,48,12),(13,10,50,9),
   (14,10,14,369),(15,10,14,201),(16,10,14,123),(17,10,14,82),(18,10,14,59),(19,10,14,44),(20,10,14,34),
   (21,10,14,27),(22,10,14,23),(24,10,14,16),(25,10,14,14),(26,10,14,13),(27,10,14,11),(28,10,14,10),(30,10,14,8),
   (31,10,14,8),(32,10,14,7),(33,10,14,7),(34,10,14,6),(36,10,14,5),(37,10,14,5),(38,10,14,5),(40,10,14,4),
   (42,10,14,4),(44,10,14,4),(46,10,14,3),(48,10,14,3),(50,10,14,3),(15,10,15,112),(15,10,16,173),(17,10,15,51),
   (18,10,15,38),(19,10,15,29),(20,10,15,23),(21,10,15,19),(22,10,15,16),(24,10,15,12),(25,10,15,11),
   (26,10,15,10),(27,10,15,9),(28,10,15,8),(30,10,15,7),(32,10,15,6),(34,10,15,5),(15,10,36,27),(38,10,15,4),
   (40,10,15,4),(15,10,42,14),(15,10,44,12),(15,10,46,9),(15,10,48,7),(16,10,16,108),(17,10,16,73),(18,10,16,52),
   (19,10,16,40),(20,10,16,31),(21,10,16,25),(22,10,16,21),(24,10,16,15),(25,10,16,13),(26,10,16,12),
   (27,10,16,10),(28,10,16,9),(30,10,16,8),(31,10,16,7),(32,10,16,7),(33,10,16,6),(34,10,16,6),(36,10,16,5),
   (38,10,16,5),(40,10,16,4),(42,10,16,4),(44,10,16,4),(46,10,16,3),(17,10,17,41),(17,10,18,64),(19,10,17,24),
   (17,10,20,56),(21,10,17,16),(17,10,22,48)]

def d2_234 : PL :=
  [(24,10,17,11),(25,10,17,9),(17,10,26,36),(17,10,28,31),(17,10,30,26),(17,10,32,22),(17,10,34,19),(17,10,36,16),
   (17,10,38,13),(17,10,40,11),(17,10,42,9),(17,10,44,8),(17,10,46,7),(18,10,18,47),(19,10,18,35),(20,10,18,28),
   (21,10,18,23),(22,10,18,19),(24,10,18,14),(25,10,18,12),(26,10,18,11),(27,10,18,10),(28,10,18,9),(30,10,18,7),
   (31,10,18,7),(32,10,18,6),(33,10,18,6),(34,10,18,6),(36,10,18,5),(38,10,18,4),(40,10,18,4),(42,10,18,4),
   (44,10,18,3),(19,10,19,20),(19,10,20,32),(19,10,21,16),(19,10,22,28),(19,10,24,25),(19,10,26,22),(19,10,28,19),
   (19,10,30,16),(19,10,32,14),(19,10,34,12),(19,10,36,11),(19,10,38,9),(19,10,40,8),(19,10,42,7),(20,10,20,25),
   (21,10,20,21),(22,10,20,17),(24,10,20,13),(25,10,20,11),(26,10,20,10),(27,10,20,9),(28,10,20,8),(30,10,20,7),
   (31,10,20,6),(32,10,20,6),(33,10,20,6),(34,10,20,5),(36,10,20,5),(38,10,20,4),(40,10,20,4),(42,10,20,4),
   (21,10,22,19),(21,10,24,17),(21,10,26,15),(21,10,28,13),(21,10,30,12),(21,10,32,10),(21,10,34,9),(21,10,36,8),
   (21,10,38,7),(21,10,40,6),(22,10,22,16),(24,10,22,12),(25,10,22,10),(26,10,22,9),(27,10,22,8),(28,10,22,8),
   (30,10,22,6),(31,10,22,6),(32,10,22,6),(33,10,22,5),(34,10,22,5),(36,10,22,4),(38,10,22,4),(24,10,24,11),
   (25,10,24,9),(24,10,26,10),(27,10,24,8),(24,10,28,9),(30,10,24,6),(31,10,24,6),(32,10,24,5),(24,10,34,6),
   (36,10,24,4),(25,10,26,9),(25,10,28,8),(25,10,30,7),(25,10,32,6),(25,10,34,6),(26,10,26,8),(27,10,26,7),
   (26,10,28,7),(26,10,30,6),(26,10,32,6),(27,10,28,7),(27,10,30,6),(27,10,32,5),(28,10,28,6),(28,10,30,5),
   (11,11,11,4332),(12,11,11,1178),(13,11,11,461),(14,11,11,227),(15,11,11,131),(16,11,11,83),(17,11,11,58),
   (18,11,11,42),(19,11,11,32),(20,11,11,26),(21,11,11,21),(22,11,11,18),(24,11,11,13),(25,11,11,12),
   (26,11,11,10),(27,11,11,9),(28,11,11,8),(30,11,11,7),(32,11,11,6),(34,11,11,5),(36,11,11,5),(38,11,11,4),
   (40,11,11,4),(42,11,11,4),(44,11,11,3),(46,11,11,3),(11,11,48,15),(12,11,12,1648),(13,11,12,616),
   (14,11,12,293),(15,11,12,164),(16,11,12,102),(17,11,12,69),(18,11,12,50),(19,11,12,38),(20,11,12,30),
   (21,11,12,24),(22,11,12,20),(24,11,12,15),(25,11,12,13),(26,11,12,11),(27,11,12,10),(28,11,12,9),(30,11,12,8),
   (31,11,12,7),(32,11,12,7),(33,11,12,6),(34,11,12,6),(36,11,12,5),(38,11,12,5),(40,11,12,4),(42,11,12,4),
   (44,11,12,4),(46,11,12,3),(48,11,12,3),(11,12,50,15),(13,11,13,340),(14,11,13,174),(15,11,13,103),
   (16,11,13,67),(17,11,13,47),(18,11,13,35),(19,11,13,27),(20,11,13,22),(21,11,13,18),(22,11,13,15),
   (24,11,13,12),(25,11,13,10),(26,11,13,9),(28,11,13,8),(30,11,13,6),(32,11,13,6),(34,11,13,5),(36,11,13,4),
   (38,11,13,4),(40,11,13,4),(42,11,13,3),(13,11,44,14),(13,11,46,10),(14,11,14,252),(15,11,14,143),(16,11,14,91),
   (17,11,14,62),(18,11,14,45),(19,11,14,35),(20,11,14,27),(21,11,14,22),(22,11,14,19)]

def d2_235 : PL :=
  [(24,11,14,14),(25,11,14,12),(26,11,14,11),(27,11,14,10),(28,11,14,9),(30,11,14,7),(31,11,14,7),(32,11,14,6),
   (33,11,14,6),(34,11,14,6),(36,11,14,5),(38,11,14,4),(40,11,14,4),(42,11,14,4),(44,11,14,3),(46,11,14,3),
   (15,11,15,80),(15,11,16,123),(17,11,15,38),(18,11,15,29),(19,11,15,23),(20,11,15,19),(21,11,15,16),
   (22,11,15,13),(24,11,15,10),(26,11,15,8),(28,11,15,7),(30,11,15,6),(32,11,15,5),(34,11,15,4),(36,11,15,4),
   (15,11,38,16),(15,11,40,13),(15,11,42,10),(15,11,44,8),(16,11,16,79),(17,11,16,55),(18,11,16,41),(19,11,16,31),
   (20,11,16,25),(21,11,16,20),(22,11,16,17),(24,11,16,13),(25,11,16,11),(26,11,16,10),(27,11,16,9),(28,11,16,8),
   (30,11,16,7),(31,11,16,6),(32,11,16,6),(33,11,16,6),(34,11,16,5),(36,11,16,5),(38,11,16,4),(40,11,16,4),
   (42,11,16,4),(44,11,16,3),(17,11,17,31),(17,11,18,48),(17,11,19,25),(17,11,20,42),(17,11,22,37),(17,11,24,31),
   (17,11,26,27),(17,11,28,23),(17,11,30,20),(17,11,32,17),(17,11,34,14),(17,11,36,12),(17,11,38,10),(17,11,40,8),
   (18,11,18,36),(19,11,18,28),(20,11,18,22),(21,11,18,19),(22,11,18,16),(24,11,18,12),(25,11,18,10),(26,11,18,9),
   (27,11,18,8),(28,11,18,8),(30,11,18,6),(31,11,18,6),(32,11,18,6),(34,11,18,5),(36,11,18,4),(38,11,18,4),
   (40,11,18,4),(19,11,20,25),(19,11,22,22),(19,11,24,19),(19,11,26,17),(19,11,28,15),(19,11,30,13),(19,11,32,11),
   (19,11,34,10),(19,11,36,8),(19,11,38,7),(20,11,20,20),(21,11,20,17),(22,11,20,14),(24,11,20,11),(25,11,20,10),
   (26,11,20,9),(27,11,20,8),(28,11,20,7),(30,11,20,6),(31,11,20,6),(32,11,20,5),(34,11,20,5),(36,11,20,4),
   (21,11,22,15),(21,11,24,13),(21,11,26,12),(21,11,28,11),(21,11,30,9),(21,11,32,8),(21,11,34,7),(21,11,36,6),
   (22,11,22,13),(24,11,22,10),(25,11,22,9),(22,11,26,10),(27,11,22,7),(22,11,28,9),(30,11,22,6),(32,11,22,5),
   (34,11,22,4),(24,11,24,9),(25,11,24,8),(24,11,26,8),(27,11,24,7),(28,11,24,6),(30,11,24,5),(25,11,26,7),
   (25,11,28,7),(25,11,30,6),(26,11,26,7),(27,11,26,6),(26,11,28,6),(12,12,12,2306),(13,12,12,821),(14,12,12,377),
   (15,12,12,205),(16,12,12,125),(17,12,12,84),(18,12,12,59),(19,12,12,44),(20,12,12,35),(21,12,12,28),
   (22,12,12,23),(24,12,12,17),(25,12,12,14),(26,12,12,13),(27,12,12,11),(28,12,12,10),(30,12,12,8),(31,12,12,8),
   (32,12,12,7),(33,12,12,7),(34,12,12,6),(36,12,12,6),(38,12,12,5),(40,12,12,4),(42,12,12,4),(44,12,12,4),
   (46,12,12,4),(48,12,12,3),(13,12,13,453),(14,12,13,224),(15,12,13,129),(16,12,13,82),(17,12,13,57),
   (18,12,13,42),(19,12,13,32),(20,12,13,26),(21,12,13,21),(22,12,13,18),(24,12,13,13),(25,12,13,11),
   (26,12,13,10),(27,12,13,9),(28,12,13,8),(30,12,13,7),(31,12,13,6),(32,12,13,6),(34,12,13,5),(36,12,13,5),
   (38,12,13,4),(40,12,13,4),(42,12,13,4),(44,12,13,3),(13,12,46,14),(13,12,48,10),(14,12,14,324),(15,12,14,179),
   (16,12,14,111),(17,12,14,75),(18,12,14,54),(19,12,14,41)]

def d2_236 : PL :=
  [(20,12,14,32),(21,12,14,26),(22,12,14,21),(24,12,14,15),(25,12,14,13),(26,12,14,12),(27,12,14,11),
   (28,12,14,10),(30,12,14,8),(31,12,14,7),(32,12,14,7),(33,12,14,6),(34,12,14,6),(36,12,14,5),(38,12,14,5),
   (40,12,14,4),(42,12,14,4),(44,12,14,4),(46,12,14,3),(15,12,15,100),(15,12,16,155),(17,12,15,46),(18,12,15,35),
   (19,12,15,27),(20,12,15,22),(21,12,15,18),(22,12,15,15),(24,12,15,11),(25,12,15,10),(26,12,15,9),(27,12,15,8),
   (28,12,15,7),(30,12,15,6),(32,12,15,5),(34,12,15,5),(36,12,15,4),(38,12,15,4),(15,12,40,16),(15,12,42,13),
   (15,12,44,10),(16,12,16,97),(17,12,16,66),(18,12,16,48),(19,12,16,37),(20,12,16,29),(21,12,16,23),
   (22,12,16,20),(24,12,16,14),(25,12,16,13),(26,12,16,11),(27,12,16,10),(28,12,16,9),(30,12,16,8),(31,12,16,7),
   (32,12,16,6),(33,12,16,6),(34,12,16,6),(36,12,16,5),(38,12,16,5),(40,12,16,4),(42,12,16,4),(44,12,16,3),
   (17,12,17,37),(17,12,18,58),(19,12,17,22),(17,12,20,51),(21,12,17,15),(17,12,22,44),(24,12,17,10),(25,12,17,9),
   (17,12,26,33),(17,12,28,28),(17,12,30,24),(17,12,32,20),(34,12,17,4),(17,12,36,14),(17,12,38,12),(17,12,40,10),
   (17,12,42,8),(18,12,18,43),(19,12,18,33),(20,12,18,26),(21,12,18,21),(22,12,18,18),(24,12,18,13),(25,12,18,12),
   (26,12,18,10),(27,12,18,9),(28,12,18,8),(30,12,18,7),(31,12,18,7),(32,12,18,6),(33,12,18,6),(34,12,18,5),
   (36,12,18,5),(38,12,18,4),(40,12,18,4),(42,12,18,4),(19,12,19,18),(19,12,20,29),(19,12,21,15),(19,12,22,26),
   (19,12,24,23),(19,12,26,20),(19,12,28,17),(19,12,30,15),(19,12,32,13),(19,12,34,11),(19,12,36,10),(19,12,38,9),
   (19,12,40,7),(20,12,20,23),(21,12,20,19),(22,12,20,16),(24,12,20,12),(25,12,20,11),(26,12,20,10),(27,12,20,9),
   (28,12,20,8),(30,12,20,7),(31,12,20,6),(32,12,20,6),(34,12,20,5),(36,12,20,5),(38,12,20,4),(21,12,22,17),
   (21,12,24,15),(21,12,26,14),(21,12,28,12),(21,12,30,11),(21,12,32,10),(21,12,34,8),(21,12,36,7),(21,12,38,7),
   (22,12,22,15),(24,12,22,11),(25,12,22,10),(26,12,22,9),(27,12,22,8),(28,12,22,7),(30,12,22,6),(31,12,22,6),
   (32,12,22,5),(34,12,22,5),(36,12,22,4),(24,12,24,10),(25,12,24,9),(24,12,26,9),(27,12,24,7),(24,12,28,8),
   (30,12,24,6),(32,12,24,5),(25,12,26,8),(25,12,28,7),(25,12,30,7),(25,12,32,6),(26,12,26,7),(27,12,26,7),
   (28,12,26,6),(26,12,30,6),(27,12,28,6),(13,13,13,250),(14,13,13,133),(15,13,13,81),(16,13,13,54),(17,13,13,39),
   (18,13,13,29),(19,13,13,23),(20,13,13,19),(21,13,13,16),(22,13,13,13),(24,13,13,10),(26,13,13,8),(28,13,13,7),
   (30,13,13,6),(32,13,13,5),(34,13,13,5),(36,13,13,4),(38,13,13,4),(40,13,13,3),(13,13,42,13),(14,13,14,193),
   (15,13,14,113),(16,13,14,73),(17,13,14,51),(18,13,14,38),(19,13,14,29),(20,13,14,23),(21,13,14,19),
   (22,13,14,16),(24,13,14,12),(25,13,14,11),(26,13,14,10),(27,13,14,9),(28,13,14,8),(30,13,14,7),(31,13,14,6),
   (32,13,14,6),(34,13,14,5),(36,13,14,5)]

def d2_237 : PL :=
  [(38,13,14,4),(40,13,14,4),(42,13,14,3),(13,14,44,15),(15,13,15,63),(15,13,16,97),(17,13,15,32),(15,13,18,83),
   (19,13,15,19),(20,13,15,16),(22,13,15,12),(24,13,15,9),(26,13,15,7),(28,13,15,6),(15,13,30,28),(15,13,32,23),
   (34,13,15,4),(15,13,36,15),(15,13,38,12),(16,13,16,64),(17,13,16,45),(18,13,16,34),(19,13,16,26),(20,13,16,21),
   (21,13,16,18),(22,13,16,15),(24,13,16,11),(25,13,16,10),(26,13,16,9),(27,13,16,8),(28,13,16,7),(30,13,16,6),
   (32,13,16,5),(34,13,16,5),(36,13,16,4),(38,13,16,4),(40,13,16,4),(42,13,16,3),(17,13,18,40),(17,13,20,35),
   (17,13,22,30),(17,13,24,26),(17,13,26,22),(17,13,28,19),(17,13,30,16),(17,13,32,14),(17,13,34,12),
   (17,13,36,10),(18,13,18,30),(19,13,18,24),(20,13,18,19),(21,13,18,16),(22,13,18,14),(24,13,18,10),(25,13,18,9),
   (26,13,18,8),(27,13,18,8),(28,13,18,7),(30,13,18,6),(32,13,18,5),(34,13,18,5),(36,13,18,4),(38,13,18,4),
   (19,13,20,21),(19,13,22,19),(19,13,24,16),(19,13,26,14),(19,13,28,13),(19,13,30,11),(19,13,32,9),(19,13,34,8),
   (20,13,20,17),(21,13,20,14),(22,13,20,12),(24,13,20,10),(25,13,20,8),(26,13,20,8),(27,13,20,7),(28,13,20,6),
   (30,13,20,5),(32,13,20,5),(34,13,20,4),(21,13,22,13),(21,13,24,12),(21,13,26,10),(21,13,28,9),(21,13,30,8),
   (22,13,22,11),(22,13,24,10),(25,13,22,8),(22,13,26,9),(27,13,22,6),(28,13,22,6),(30,13,22,5),(24,13,24,8),
   (25,13,24,7),(26,13,24,6),(14,14,14,279),(15,14,14,157),(16,14,14,98),(17,14,14,67),(18,14,14,49),
   (19,14,14,37),(20,14,14,29),(21,14,14,24),(22,14,14,20),(24,14,14,14),(25,14,14,13),(26,14,14,11),
   (27,14,14,10),(28,14,14,9),(30,14,14,8),(31,14,14,7),(32,14,14,6),(33,14,14,6),(34,14,14,6),(36,14,14,5),
   (38,14,14,5),(40,14,14,4),(42,14,14,4),(44,14,14,4),(15,14,15,87),(15,14,16,135),(17,14,15,41),(18,14,15,31),
   (19,14,15,24),(20,14,15,20),(21,14,15,17),(22,14,15,14),(24,14,15,11),(25,14,15,9),(26,14,15,8),(27,14,15,8),
   (28,14,15,7),(30,14,15,6),(32,14,15,5),(15,14,34,26),(36,14,15,4),(38,14,15,4),(15,14,40,14),(15,14,42,11),
   (16,14,16,86),(17,14,16,59),(18,14,16,43),(19,14,16,33),(20,14,16,26),(21,14,16,22),(22,14,16,18),
   (24,14,16,13),(25,14,16,12),(26,14,16,10),(27,14,16,9),(28,14,16,9),(30,14,16,7),(31,14,16,7),(32,14,16,6),
   (34,14,16,5),(36,14,16,5),(38,14,16,4),(40,14,16,4),(17,14,17,33),(17,14,18,52),(17,14,19,26),(17,14,20,45),
   (21,14,17,14),(17,14,22,39),(17,14,24,34),(25,14,17,8),(17,14,26,29),(17,14,28,25),(17,14,30,21),(17,14,32,18),
   (17,14,34,15),(17,14,36,13),(17,14,38,11),(17,14,40,9),(18,14,18,39),(19,14,18,30),(20,14,18,24),(21,14,18,20),
   (22,14,18,16),(24,14,18,12),(25,14,18,11),(26,14,18,10),(27,14,18,9),(28,14,18,8),(30,14,18,7),(31,14,18,6),
   (32,14,18,6),(34,14,18,5),(36,14,18,5),(38,14,18,4),(19,14,19,17),(19,14,20,27),(21,14,19,12),(19,14,22,23),
   (19,14,24,21),(19,14,26,18),(19,14,28,16),(19,14,30,14)]

def d2_238 : PL :=
  [(19,14,32,12),(19,14,34,10),(19,14,36,9),(20,14,20,21),(21,14,20,18),(22,14,20,15),(24,14,20,11),(25,14,20,10),
   (26,14,20,9),(27,14,20,8),(28,14,20,7),(30,14,20,6),(32,14,20,5),(34,14,20,5),(36,14,20,4),(21,14,22,16),
   (21,14,24,14),(21,14,26,13),(21,14,28,11),(21,14,30,10),(21,14,32,9),(21,14,34,8),(22,14,22,14),(24,14,22,10),
   (25,14,22,9),(26,14,22,8),(27,14,22,7),(22,14,28,10),(30,14,22,6),(32,14,22,5),(24,14,24,9),(25,14,24,8),
   (24,14,26,9),(27,14,24,7),(28,14,24,6),(30,14,24,5),(25,14,26,8),(25,14,28,7),(26,14,26,7),(15,15,15,49),
   (15,15,16,75),(15,15,18,64),(20,15,15,13),(22,15,15,10),(24,15,15,8),(26,15,15,6),(15,15,28,26),(15,15,30,21),
   (32,15,15,4),(15,15,34,14),(15,16,16,117),(17,15,16,37),(18,15,16,28),(19,15,16,22),(20,15,16,18),
   (21,15,16,15),(22,15,16,13),(24,15,16,10),(25,15,16,9),(26,15,16,8),(27,15,16,7),(28,15,16,7),(30,15,16,6),
   (15,16,32,27),(34,15,16,4),(36,15,16,4),(15,16,38,15),(17,15,18,32),(17,15,20,28),(17,15,22,24),(17,15,24,21),
   (15,17,26,24),(17,15,28,15),(15,17,30,16),(17,15,32,11),(15,18,18,85),(19,15,18,20),(20,15,18,16),
   (21,15,18,14),(22,15,18,12),(24,15,18,9),(25,15,18,8),(26,15,18,7),(28,15,18,6),(15,18,30,28),(15,18,32,23),
   (34,15,18,4),(15,18,36,15),(19,15,20,18),(19,15,22,16),(19,15,24,14),(19,15,26,12),(19,15,28,10),(20,15,20,15),
   (21,15,20,12),(22,15,20,11),(24,15,20,8),(25,15,20,7),(15,20,26,35),(28,15,20,6),(15,20,30,24),(32,15,20,4),
   (21,15,22,11),(21,15,24,10),(21,15,26,9),(22,15,22,10),(15,22,24,36),(26,15,22,6),(15,22,28,24),(15,24,24,30),
   (16,16,16,75),(17,16,16,53),(18,16,16,39),(19,16,16,30),(20,16,16,24),(21,16,16,20),(22,16,16,17),
   (24,16,16,12),(25,16,16,11),(26,16,16,10),(27,16,16,9),(28,16,16,8),(30,16,16,7),(32,16,16,6),(34,16,16,5),
   (36,16,16,5),(38,16,16,4),(17,16,17,29),(17,16,18,46),(17,16,19,23),(17,16,20,40),(21,16,17,13),(17,16,22,35),
   (17,16,24,30),(17,16,26,26),(17,16,28,22),(17,16,30,19),(17,16,32,16),(17,16,34,13),(17,16,36,11),
   (18,16,18,35),(19,16,18,27),(20,16,18,22),(21,16,18,18),(22,16,18,15),(24,16,18,11),(25,16,18,10),(26,16,18,9),
   (27,16,18,8),(28,16,18,7),(30,16,18,6),(32,16,18,5),(34,16,18,5),(19,16,19,15),(19,16,20,24),(19,16,22,21),
   (19,16,24,19),(19,16,26,16),(19,16,28,14),(19,16,30,12),(19,16,32,11),(19,16,34,9),(20,16,20,19),(21,16,20,16),
   (22,16,20,14),(24,16,20,10),(25,16,20,9),(26,16,20,8),(27,16,20,8),(28,16,20,7),(30,16,20,6),(32,16,20,5),
   (21,16,22,15),(21,16,24,13),(21,16,26,12),(21,16,28,10),(21,16,30,9),(22,16,22,12),(24,16,22,10),(25,16,22,9),
   (22,16,26,10),(27,16,22,7),(28,16,22,6),(30,16,22,6),(24,16,24,9),(25,16,24,8),(24,16,26,8),(17,17,18,26),
   (17,17,20,22),(17,17,22,19),(17,17,24,17),(17,17,26,14),(17,18,18,41),(19,17,18,16),(17,18,20,35),
   (21,17,18,12),(17,18,22,31),(17,18,24,26),(17,18,26,23),(17,18,28,19)]

def d2_239 : PL :=
  [(17,18,30,16),(17,18,32,14),(19,17,20,15),(17,19,22,15),(19,17,24,11),(17,20,20,31),(21,17,20,10),
   (17,20,22,27),(17,20,24,23),(17,20,26,20),(17,20,28,17),(17,20,30,14),(17,22,22,23),(17,22,24,20),
   (17,22,26,17),(18,18,18,31),(19,18,18,24),(20,18,18,20),(21,18,18,16),(22,18,18,14),(24,18,18,11),(25,18,18,9),
   (26,18,18,8),(28,18,18,7),(30,18,18,6),(32,18,18,5),(19,18,19,13),(19,18,20,21),(19,18,22,19),(19,18,24,17),
   (19,18,26,15),(19,18,28,13),(19,18,30,11),(20,18,20,17),(21,18,20,15),(20,18,22,16),(24,18,20,10),(25,18,20,9),
   (26,18,20,8),(28,18,20,6),(21,18,22,13),(21,18,24,12),(21,18,26,10),(22,18,22,11),(22,18,24,10),(22,18,26,9),
   (19,20,20,19),(19,20,22,17),(19,20,24,15),(19,20,26,13),(19,22,22,15),(20,20,20,16),(21,20,20,13),
   (22,20,20,11),(24,20,20,9),(21,20,22,12),(21,20,24,11),(22,20,22,10)]

/-- The triples of this file: the survivors (4, 7, 25) to (20, 22, 22). -/
def d2_trips : List (ℕ × ℕ × ℕ) :=
  (((((((d2_0.map hardTri ++ (d2_1.map pinTri ++ d2_2.map hardTri)) ++ ((d2_3.map pinTri ++ d2_4.map hardTri) ++
    (d2_5.map hardTri ++ d2_6.map hardTri))) ++ (((d2_7.map hardTri ++ d2_8.map hardTri) ++ (d2_9.map pinTri ++
    d2_10.map hardTri)) ++ ((d2_11.map pinTri ++ d2_12.map hardTri) ++ (d2_13.map hardTri ++ d2_14.map hardTri))))
    ++ (((d2_15.map hardTri ++ (d2_16.map hardTri ++ d2_17.map pinTri)) ++ ((d2_18.map hardTri ++ d2_19.map
    pinTri) ++ (d2_20.map hardTri ++ d2_21.map hardTri))) ++ (((d2_22.map hardTri ++ d2_23.map hardTri) ++
    (d2_24.map pinTri ++ d2_25.map hardTri)) ++ ((d2_26.map pinTri ++ d2_27.map hardTri) ++ (d2_28.map hardTri ++
    d2_29.map hardTri))))) ++ ((((d2_30.map hardTri ++ (d2_31.map pinTri ++ d2_32.map hardTri)) ++ ((d2_33.map
    pinTri ++ d2_34.map hardTri) ++ (d2_35.map hardTri ++ d2_36.map hardTri))) ++ (((d2_37.map hardTri ++
    d2_38.map pinTri) ++ (d2_39.map hardTri ++ d2_40.map pinTri)) ++ ((d2_41.map hardTri ++ d2_42.map hardTri) ++
    (d2_43.map hardTri ++ d2_44.map hardTri)))) ++ (((d2_45.map pinTri ++ (d2_46.map hardTri ++ d2_47.map pinTri))
    ++ ((d2_48.map hardTri ++ d2_49.map hardTri) ++ (d2_50.map hardTri ++ d2_51.map hardTri))) ++ (((d2_52.map
    pinTri ++ d2_53.map hardTri) ++ (d2_54.map hardTri ++ d2_55.map hardTri)) ++ ((d2_56.map pinTri ++ d2_57.map
    hardTri) ++ (d2_58.map pinTri ++ d2_59.map hardTri)))))) ++ (((((d2_60.map hardTri ++ (d2_61.map hardTri ++
    d2_62.map hardTri)) ++ ((d2_63.map pinTri ++ d2_64.map hardTri) ++ (d2_65.map hardTri ++ d2_66.map hardTri)))
    ++ (((d2_67.map pinTri ++ d2_68.map hardTri) ++ (d2_69.map pinTri ++ d2_70.map hardTri)) ++ ((d2_71.map
    hardTri ++ d2_72.map hardTri) ++ (d2_73.map pinTri ++ d2_74.map hardTri)))) ++ (((d2_75.map hardTri ++
    (d2_76.map pinTri ++ d2_77.map hardTri)) ++ ((d2_78.map pinTri ++ d2_79.map hardTri) ++ (d2_80.map hardTri ++
    d2_81.map pinTri))) ++ (((d2_82.map hardTri ++ d2_83.map pinTri) ++ (d2_84.map hardTri ++ d2_85.map hardTri))
    ++ ((d2_86.map pinTri ++ d2_87.map hardTri) ++ (d2_88.map pinTri ++ d2_89.map hardTri))))) ++ ((((d2_90.map
    pinTri ++ (d2_91.map hardTri ++ d2_92.map pinTri)) ++ ((d2_93.map hardTri ++ d2_94.map pinTri) ++ (d2_95.map
    hardTri ++ d2_96.map pinTri))) ++ (((d2_97.map hardTri ++ d2_98.map pinTri) ++ (d2_99.map hardTri ++
    d2_100.map pinTri)) ++ ((d2_101.map hardTri ++ d2_102.map pinTri) ++ (d2_103.map hardTri ++ d2_104.map
    pinTri)))) ++ (((d2_105.map pinTri ++ (d2_106.map pinTri ++ d2_107.map pinTri)) ++ ((d2_108.map pinTri ++
    d2_109.map pinTri) ++ (d2_110.map pinTri ++ d2_111.map pinTri))) ++ (((d2_112.map hardTri ++ d2_113.map
    hardTri) ++ (d2_114.map hardTri ++ d2_115.map hardTri)) ++ ((d2_116.map hardTri ++ d2_117.map pinTri) ++
    (d2_118.map hardTri ++ d2_119.map hardTri))))))) ++ ((((((d2_120.map hardTri ++ (d2_121.map hardTri ++
    d2_122.map pinTri)) ++ ((d2_123.map hardTri ++ d2_124.map hardTri) ++ (d2_125.map hardTri ++ d2_126.map
    hardTri))) ++ (((d2_127.map pinTri ++ d2_128.map hardTri) ++ (d2_129.map hardTri ++ d2_130.map hardTri)) ++
    ((d2_131.map hardTri ++ d2_132.map pinTri) ++ (d2_133.map hardTri ++ d2_134.map hardTri)))) ++ (((d2_135.map
    hardTri ++ (d2_136.map pinTri ++ d2_137.map hardTri)) ++ ((d2_138.map hardTri ++ d2_139.map hardTri) ++
    (d2_140.map pinTri ++ d2_141.map hardTri))) ++ (((d2_142.map hardTri ++ d2_143.map hardTri) ++ (d2_144.map
    pinTri ++ d2_145.map hardTri)) ++ ((d2_146.map hardTri ++ d2_147.map hardTri) ++ (d2_148.map pinTri ++
    d2_149.map hardTri))))) ++ ((((d2_150.map hardTri ++ (d2_151.map pinTri ++ d2_152.map hardTri)) ++
    ((d2_153.map hardTri ++ d2_154.map pinTri) ++ (d2_155.map hardTri ++ d2_156.map hardTri))) ++ (((d2_157.map
    pinTri ++ d2_158.map hardTri) ++ (d2_159.map hardTri ++ d2_160.map pinTri)) ++ ((d2_161.map hardTri ++
    d2_162.map pinTri) ++ (d2_163.map hardTri ++ d2_164.map pinTri)))) ++ (((d2_165.map hardTri ++ (d2_166.map
    pinTri ++ d2_167.map hardTri)) ++ ((d2_168.map pinTri ++ d2_169.map hardTri) ++ (d2_170.map pinTri ++
    d2_171.map pinTri))) ++ (((d2_172.map pinTri ++ d2_173.map pinTri) ++ (d2_174.map hardTri ++ d2_175.map
    hardTri)) ++ ((d2_176.map hardTri ++ d2_177.map pinTri) ++ (d2_178.map hardTri ++ d2_179.map hardTri)))))) ++
    (((((d2_180.map pinTri ++ (d2_181.map hardTri ++ d2_182.map hardTri)) ++ ((d2_183.map pinTri ++ d2_184.map
    hardTri) ++ (d2_185.map pinTri ++ d2_186.map hardTri))) ++ (((d2_187.map hardTri ++ d2_188.map pinTri) ++
    (d2_189.map hardTri ++ d2_190.map pinTri)) ++ ((d2_191.map hardTri ++ d2_192.map pinTri) ++ (d2_193.map pinTri
    ++ d2_194.map hardTri)))) ++ (((d2_195.map hardTri ++ (d2_196.map pinTri ++ d2_197.map hardTri)) ++
    ((d2_198.map hardTri ++ d2_199.map pinTri) ++ (d2_200.map hardTri ++ d2_201.map pinTri))) ++ (((d2_202.map
    hardTri ++ d2_203.map pinTri) ++ (d2_204.map hardTri ++ d2_205.map pinTri)) ++ ((d2_206.map hardTri ++
    d2_207.map pinTri) ++ (d2_208.map pinTri ++ d2_209.map hardTri))))) ++ ((((d2_210.map hardTri ++ (d2_211.map
    pinTri ++ d2_212.map hardTri)) ++ ((d2_213.map pinTri ++ d2_214.map hardTri) ++ (d2_215.map pinTri ++
    d2_216.map hardTri))) ++ (((d2_217.map pinTri ++ d2_218.map hardTri) ++ (d2_219.map pinTri ++ d2_220.map
    pinTri)) ++ ((d2_221.map hardTri ++ d2_222.map pinTri) ++ (d2_223.map hardTri ++ d2_224.map pinTri)))) ++
    (((d2_225.map hardTri ++ (d2_226.map pinTri ++ d2_227.map hardTri)) ++ ((d2_228.map pinTri ++ d2_229.map
    pinTri) ++ (d2_230.map hardTri ++ d2_231.map pinTri))) ++ (((d2_232.map hardTri ++ d2_233.map pinTri) ++
    (d2_234.map pinTri ++ d2_235.map pinTri)) ++ ((d2_236.map pinTri ++ d2_237.map pinTri) ++ (d2_238.map pinTri
    ++ d2_239.map pinTri))))))))

set_option maxHeartbeats 0 in
/-- No context has its exponents in an order of a triple of this file. Each group is checked here by one
`decide +kernel`, which runs the kernel at once, so the groups are checked one after another. -/
theorem d2_trips_dead : ∀ t ∈ d2_trips, DeadT t := by
  have h0 : deadH d2_0 = true := by decide +kernel
  have h1 : deadP d2_1 = true := by decide +kernel
  have h2 : deadH d2_2 = true := by decide +kernel
  have h3 : deadP d2_3 = true := by decide +kernel
  have h4 : deadH d2_4 = true := by decide +kernel
  have h5 : deadH d2_5 = true := by decide +kernel
  have h6 : deadH d2_6 = true := by decide +kernel
  have h7 : deadH d2_7 = true := by decide +kernel
  have h8 : deadH d2_8 = true := by decide +kernel
  have h9 : deadP d2_9 = true := by decide +kernel
  have h10 : deadH d2_10 = true := by decide +kernel
  have h11 : deadP d2_11 = true := by decide +kernel
  have h12 : deadH d2_12 = true := by decide +kernel
  have h13 : deadH d2_13 = true := by decide +kernel
  have h14 : deadH d2_14 = true := by decide +kernel
  have h15 : deadH d2_15 = true := by decide +kernel
  have h16 : deadH d2_16 = true := by decide +kernel
  have h17 : deadP d2_17 = true := by decide +kernel
  have h18 : deadH d2_18 = true := by decide +kernel
  have h19 : deadP d2_19 = true := by decide +kernel
  have h20 : deadH d2_20 = true := by decide +kernel
  have h21 : deadH d2_21 = true := by decide +kernel
  have h22 : deadH d2_22 = true := by decide +kernel
  have h23 : deadH d2_23 = true := by decide +kernel
  have h24 : deadP d2_24 = true := by decide +kernel
  have h25 : deadH d2_25 = true := by decide +kernel
  have h26 : deadP d2_26 = true := by decide +kernel
  have h27 : deadH d2_27 = true := by decide +kernel
  have h28 : deadH d2_28 = true := by decide +kernel
  have h29 : deadH d2_29 = true := by decide +kernel
  have h30 : deadH d2_30 = true := by decide +kernel
  have h31 : deadP d2_31 = true := by decide +kernel
  have h32 : deadH d2_32 = true := by decide +kernel
  have h33 : deadP d2_33 = true := by decide +kernel
  have h34 : deadH d2_34 = true := by decide +kernel
  have h35 : deadH d2_35 = true := by decide +kernel
  have h36 : deadH d2_36 = true := by decide +kernel
  have h37 : deadH d2_37 = true := by decide +kernel
  have h38 : deadP d2_38 = true := by decide +kernel
  have h39 : deadH d2_39 = true := by decide +kernel
  have h40 : deadP d2_40 = true := by decide +kernel
  have h41 : deadH d2_41 = true := by decide +kernel
  have h42 : deadH d2_42 = true := by decide +kernel
  have h43 : deadH d2_43 = true := by decide +kernel
  have h44 : deadH d2_44 = true := by decide +kernel
  have h45 : deadP d2_45 = true := by decide +kernel
  have h46 : deadH d2_46 = true := by decide +kernel
  have h47 : deadP d2_47 = true := by decide +kernel
  have h48 : deadH d2_48 = true := by decide +kernel
  have h49 : deadH d2_49 = true := by decide +kernel
  have h50 : deadH d2_50 = true := by decide +kernel
  have h51 : deadH d2_51 = true := by decide +kernel
  have h52 : deadP d2_52 = true := by decide +kernel
  have h53 : deadH d2_53 = true := by decide +kernel
  have h54 : deadH d2_54 = true := by decide +kernel
  have h55 : deadH d2_55 = true := by decide +kernel
  have h56 : deadP d2_56 = true := by decide +kernel
  have h57 : deadH d2_57 = true := by decide +kernel
  have h58 : deadP d2_58 = true := by decide +kernel
  have h59 : deadH d2_59 = true := by decide +kernel
  have h60 : deadH d2_60 = true := by decide +kernel
  have h61 : deadH d2_61 = true := by decide +kernel
  have h62 : deadH d2_62 = true := by decide +kernel
  have h63 : deadP d2_63 = true := by decide +kernel
  have h64 : deadH d2_64 = true := by decide +kernel
  have h65 : deadH d2_65 = true := by decide +kernel
  have h66 : deadH d2_66 = true := by decide +kernel
  have h67 : deadP d2_67 = true := by decide +kernel
  have h68 : deadH d2_68 = true := by decide +kernel
  have h69 : deadP d2_69 = true := by decide +kernel
  have h70 : deadH d2_70 = true := by decide +kernel
  have h71 : deadH d2_71 = true := by decide +kernel
  have h72 : deadH d2_72 = true := by decide +kernel
  have h73 : deadP d2_73 = true := by decide +kernel
  have h74 : deadH d2_74 = true := by decide +kernel
  have h75 : deadH d2_75 = true := by decide +kernel
  have h76 : deadP d2_76 = true := by decide +kernel
  have h77 : deadH d2_77 = true := by decide +kernel
  have h78 : deadP d2_78 = true := by decide +kernel
  have h79 : deadH d2_79 = true := by decide +kernel
  have h80 : deadH d2_80 = true := by decide +kernel
  have h81 : deadP d2_81 = true := by decide +kernel
  have h82 : deadH d2_82 = true := by decide +kernel
  have h83 : deadP d2_83 = true := by decide +kernel
  have h84 : deadH d2_84 = true := by decide +kernel
  have h85 : deadH d2_85 = true := by decide +kernel
  have h86 : deadP d2_86 = true := by decide +kernel
  have h87 : deadH d2_87 = true := by decide +kernel
  have h88 : deadP d2_88 = true := by decide +kernel
  have h89 : deadH d2_89 = true := by decide +kernel
  have h90 : deadP d2_90 = true := by decide +kernel
  have h91 : deadH d2_91 = true := by decide +kernel
  have h92 : deadP d2_92 = true := by decide +kernel
  have h93 : deadH d2_93 = true := by decide +kernel
  have h94 : deadP d2_94 = true := by decide +kernel
  have h95 : deadH d2_95 = true := by decide +kernel
  have h96 : deadP d2_96 = true := by decide +kernel
  have h97 : deadH d2_97 = true := by decide +kernel
  have h98 : deadP d2_98 = true := by decide +kernel
  have h99 : deadH d2_99 = true := by decide +kernel
  have h100 : deadP d2_100 = true := by decide +kernel
  have h101 : deadH d2_101 = true := by decide +kernel
  have h102 : deadP d2_102 = true := by decide +kernel
  have h103 : deadH d2_103 = true := by decide +kernel
  have h104 : deadP d2_104 = true := by decide +kernel
  have h105 : deadP d2_105 = true := by decide +kernel
  have h106 : deadP d2_106 = true := by decide +kernel
  have h107 : deadP d2_107 = true := by decide +kernel
  have h108 : deadP d2_108 = true := by decide +kernel
  have h109 : deadP d2_109 = true := by decide +kernel
  have h110 : deadP d2_110 = true := by decide +kernel
  have h111 : deadP d2_111 = true := by decide +kernel
  have h112 : deadH d2_112 = true := by decide +kernel
  have h113 : deadH d2_113 = true := by decide +kernel
  have h114 : deadH d2_114 = true := by decide +kernel
  have h115 : deadH d2_115 = true := by decide +kernel
  have h116 : deadH d2_116 = true := by decide +kernel
  have h117 : deadP d2_117 = true := by decide +kernel
  have h118 : deadH d2_118 = true := by decide +kernel
  have h119 : deadH d2_119 = true := by decide +kernel
  have h120 : deadH d2_120 = true := by decide +kernel
  have h121 : deadH d2_121 = true := by decide +kernel
  have h122 : deadP d2_122 = true := by decide +kernel
  have h123 : deadH d2_123 = true := by decide +kernel
  have h124 : deadH d2_124 = true := by decide +kernel
  have h125 : deadH d2_125 = true := by decide +kernel
  have h126 : deadH d2_126 = true := by decide +kernel
  have h127 : deadP d2_127 = true := by decide +kernel
  have h128 : deadH d2_128 = true := by decide +kernel
  have h129 : deadH d2_129 = true := by decide +kernel
  have h130 : deadH d2_130 = true := by decide +kernel
  have h131 : deadH d2_131 = true := by decide +kernel
  have h132 : deadP d2_132 = true := by decide +kernel
  have h133 : deadH d2_133 = true := by decide +kernel
  have h134 : deadH d2_134 = true := by decide +kernel
  have h135 : deadH d2_135 = true := by decide +kernel
  have h136 : deadP d2_136 = true := by decide +kernel
  have h137 : deadH d2_137 = true := by decide +kernel
  have h138 : deadH d2_138 = true := by decide +kernel
  have h139 : deadH d2_139 = true := by decide +kernel
  have h140 : deadP d2_140 = true := by decide +kernel
  have h141 : deadH d2_141 = true := by decide +kernel
  have h142 : deadH d2_142 = true := by decide +kernel
  have h143 : deadH d2_143 = true := by decide +kernel
  have h144 : deadP d2_144 = true := by decide +kernel
  have h145 : deadH d2_145 = true := by decide +kernel
  have h146 : deadH d2_146 = true := by decide +kernel
  have h147 : deadH d2_147 = true := by decide +kernel
  have h148 : deadP d2_148 = true := by decide +kernel
  have h149 : deadH d2_149 = true := by decide +kernel
  have h150 : deadH d2_150 = true := by decide +kernel
  have h151 : deadP d2_151 = true := by decide +kernel
  have h152 : deadH d2_152 = true := by decide +kernel
  have h153 : deadH d2_153 = true := by decide +kernel
  have h154 : deadP d2_154 = true := by decide +kernel
  have h155 : deadH d2_155 = true := by decide +kernel
  have h156 : deadH d2_156 = true := by decide +kernel
  have h157 : deadP d2_157 = true := by decide +kernel
  have h158 : deadH d2_158 = true := by decide +kernel
  have h159 : deadH d2_159 = true := by decide +kernel
  have h160 : deadP d2_160 = true := by decide +kernel
  have h161 : deadH d2_161 = true := by decide +kernel
  have h162 : deadP d2_162 = true := by decide +kernel
  have h163 : deadH d2_163 = true := by decide +kernel
  have h164 : deadP d2_164 = true := by decide +kernel
  have h165 : deadH d2_165 = true := by decide +kernel
  have h166 : deadP d2_166 = true := by decide +kernel
  have h167 : deadH d2_167 = true := by decide +kernel
  have h168 : deadP d2_168 = true := by decide +kernel
  have h169 : deadH d2_169 = true := by decide +kernel
  have h170 : deadP d2_170 = true := by decide +kernel
  have h171 : deadP d2_171 = true := by decide +kernel
  have h172 : deadP d2_172 = true := by decide +kernel
  have h173 : deadP d2_173 = true := by decide +kernel
  have h174 : deadH d2_174 = true := by decide +kernel
  have h175 : deadH d2_175 = true := by decide +kernel
  have h176 : deadH d2_176 = true := by decide +kernel
  have h177 : deadP d2_177 = true := by decide +kernel
  have h178 : deadH d2_178 = true := by decide +kernel
  have h179 : deadH d2_179 = true := by decide +kernel
  have h180 : deadP d2_180 = true := by decide +kernel
  have h181 : deadH d2_181 = true := by decide +kernel
  have h182 : deadH d2_182 = true := by decide +kernel
  have h183 : deadP d2_183 = true := by decide +kernel
  have h184 : deadH d2_184 = true := by decide +kernel
  have h185 : deadP d2_185 = true := by decide +kernel
  have h186 : deadH d2_186 = true := by decide +kernel
  have h187 : deadH d2_187 = true := by decide +kernel
  have h188 : deadP d2_188 = true := by decide +kernel
  have h189 : deadH d2_189 = true := by decide +kernel
  have h190 : deadP d2_190 = true := by decide +kernel
  have h191 : deadH d2_191 = true := by decide +kernel
  have h192 : deadP d2_192 = true := by decide +kernel
  have h193 : deadP d2_193 = true := by decide +kernel
  have h194 : deadH d2_194 = true := by decide +kernel
  have h195 : deadH d2_195 = true := by decide +kernel
  have h196 : deadP d2_196 = true := by decide +kernel
  have h197 : deadH d2_197 = true := by decide +kernel
  have h198 : deadH d2_198 = true := by decide +kernel
  have h199 : deadP d2_199 = true := by decide +kernel
  have h200 : deadH d2_200 = true := by decide +kernel
  have h201 : deadP d2_201 = true := by decide +kernel
  have h202 : deadH d2_202 = true := by decide +kernel
  have h203 : deadP d2_203 = true := by decide +kernel
  have h204 : deadH d2_204 = true := by decide +kernel
  have h205 : deadP d2_205 = true := by decide +kernel
  have h206 : deadH d2_206 = true := by decide +kernel
  have h207 : deadP d2_207 = true := by decide +kernel
  have h208 : deadP d2_208 = true := by decide +kernel
  have h209 : deadH d2_209 = true := by decide +kernel
  have h210 : deadH d2_210 = true := by decide +kernel
  have h211 : deadP d2_211 = true := by decide +kernel
  have h212 : deadH d2_212 = true := by decide +kernel
  have h213 : deadP d2_213 = true := by decide +kernel
  have h214 : deadH d2_214 = true := by decide +kernel
  have h215 : deadP d2_215 = true := by decide +kernel
  have h216 : deadH d2_216 = true := by decide +kernel
  have h217 : deadP d2_217 = true := by decide +kernel
  have h218 : deadH d2_218 = true := by decide +kernel
  have h219 : deadP d2_219 = true := by decide +kernel
  have h220 : deadP d2_220 = true := by decide +kernel
  have h221 : deadH d2_221 = true := by decide +kernel
  have h222 : deadP d2_222 = true := by decide +kernel
  have h223 : deadH d2_223 = true := by decide +kernel
  have h224 : deadP d2_224 = true := by decide +kernel
  have h225 : deadH d2_225 = true := by decide +kernel
  have h226 : deadP d2_226 = true := by decide +kernel
  have h227 : deadH d2_227 = true := by decide +kernel
  have h228 : deadP d2_228 = true := by decide +kernel
  have h229 : deadP d2_229 = true := by decide +kernel
  have h230 : deadH d2_230 = true := by decide +kernel
  have h231 : deadP d2_231 = true := by decide +kernel
  have h232 : deadH d2_232 = true := by decide +kernel
  have h233 : deadP d2_233 = true := by decide +kernel
  have h234 : deadP d2_234 = true := by decide +kernel
  have h235 : deadP d2_235 = true := by decide +kernel
  have h236 : deadP d2_236 = true := by decide +kernel
  have h237 : deadP d2_237 = true := by decide +kernel
  have h238 : deadP d2_238 = true := by decide +kernel
  have h239 : deadP d2_239 = true := by decide +kernel
  exact (dead_app (dead_app (dead_app (dead_app (dead_app (dead_app (dead_app (deadH_map h0) (dead_app (deadP_map h1)
    (deadH_map h2))) (dead_app (dead_app (deadP_map h3) (deadH_map h4)) (dead_app (deadH_map h5) (deadH_map h6))))
    (dead_app (dead_app (dead_app (deadH_map h7) (deadH_map h8)) (dead_app (deadP_map h9) (deadH_map h10)))
    (dead_app (dead_app (deadP_map h11) (deadH_map h12)) (dead_app (deadH_map h13) (deadH_map h14))))) (dead_app
    (dead_app (dead_app (deadH_map h15) (dead_app (deadH_map h16) (deadP_map h17))) (dead_app (dead_app (deadH_map
    h18) (deadP_map h19)) (dead_app (deadH_map h20) (deadH_map h21)))) (dead_app (dead_app (dead_app (deadH_map
    h22) (deadH_map h23)) (dead_app (deadP_map h24) (deadH_map h25))) (dead_app (dead_app (deadP_map h26)
    (deadH_map h27)) (dead_app (deadH_map h28) (deadH_map h29)))))) (dead_app (dead_app (dead_app (dead_app
    (deadH_map h30) (dead_app (deadP_map h31) (deadH_map h32))) (dead_app (dead_app (deadP_map h33) (deadH_map
    h34)) (dead_app (deadH_map h35) (deadH_map h36)))) (dead_app (dead_app (dead_app (deadH_map h37) (deadP_map
    h38)) (dead_app (deadH_map h39) (deadP_map h40))) (dead_app (dead_app (deadH_map h41) (deadH_map h42))
    (dead_app (deadH_map h43) (deadH_map h44))))) (dead_app (dead_app (dead_app (deadP_map h45) (dead_app
    (deadH_map h46) (deadP_map h47))) (dead_app (dead_app (deadH_map h48) (deadH_map h49)) (dead_app (deadH_map
    h50) (deadH_map h51)))) (dead_app (dead_app (dead_app (deadP_map h52) (deadH_map h53)) (dead_app (deadH_map
    h54) (deadH_map h55))) (dead_app (dead_app (deadP_map h56) (deadH_map h57)) (dead_app (deadP_map h58)
    (deadH_map h59))))))) (dead_app (dead_app (dead_app (dead_app (dead_app (deadH_map h60) (dead_app (deadH_map
    h61) (deadH_map h62))) (dead_app (dead_app (deadP_map h63) (deadH_map h64)) (dead_app (deadH_map h65)
    (deadH_map h66)))) (dead_app (dead_app (dead_app (deadP_map h67) (deadH_map h68)) (dead_app (deadP_map h69)
    (deadH_map h70))) (dead_app (dead_app (deadH_map h71) (deadH_map h72)) (dead_app (deadP_map h73) (deadH_map
    h74))))) (dead_app (dead_app (dead_app (deadH_map h75) (dead_app (deadP_map h76) (deadH_map h77))) (dead_app
    (dead_app (deadP_map h78) (deadH_map h79)) (dead_app (deadH_map h80) (deadP_map h81)))) (dead_app (dead_app
    (dead_app (deadH_map h82) (deadP_map h83)) (dead_app (deadH_map h84) (deadH_map h85))) (dead_app (dead_app
    (deadP_map h86) (deadH_map h87)) (dead_app (deadP_map h88) (deadH_map h89)))))) (dead_app (dead_app (dead_app
    (dead_app (deadP_map h90) (dead_app (deadH_map h91) (deadP_map h92))) (dead_app (dead_app (deadH_map h93)
    (deadP_map h94)) (dead_app (deadH_map h95) (deadP_map h96)))) (dead_app (dead_app (dead_app (deadH_map h97)
    (deadP_map h98)) (dead_app (deadH_map h99) (deadP_map h100))) (dead_app (dead_app (deadH_map h101) (deadP_map
    h102)) (dead_app (deadH_map h103) (deadP_map h104))))) (dead_app (dead_app (dead_app (deadP_map h105)
    (dead_app (deadP_map h106) (deadP_map h107))) (dead_app (dead_app (deadP_map h108) (deadP_map h109)) (dead_app
    (deadP_map h110) (deadP_map h111)))) (dead_app (dead_app (dead_app (deadH_map h112) (deadH_map h113))
    (dead_app (deadH_map h114) (deadH_map h115))) (dead_app (dead_app (deadH_map h116) (deadP_map h117)) (dead_app
    (deadH_map h118) (deadH_map h119)))))))) (dead_app (dead_app (dead_app (dead_app (dead_app (dead_app
    (deadH_map h120) (dead_app (deadH_map h121) (deadP_map h122))) (dead_app (dead_app (deadH_map h123) (deadH_map
    h124)) (dead_app (deadH_map h125) (deadH_map h126)))) (dead_app (dead_app (dead_app (deadP_map h127)
    (deadH_map h128)) (dead_app (deadH_map h129) (deadH_map h130))) (dead_app (dead_app (deadH_map h131)
    (deadP_map h132)) (dead_app (deadH_map h133) (deadH_map h134))))) (dead_app (dead_app (dead_app (deadH_map
    h135) (dead_app (deadP_map h136) (deadH_map h137))) (dead_app (dead_app (deadH_map h138) (deadH_map h139))
    (dead_app (deadP_map h140) (deadH_map h141)))) (dead_app (dead_app (dead_app (deadH_map h142) (deadH_map
    h143)) (dead_app (deadP_map h144) (deadH_map h145))) (dead_app (dead_app (deadH_map h146) (deadH_map h147))
    (dead_app (deadP_map h148) (deadH_map h149)))))) (dead_app (dead_app (dead_app (dead_app (deadH_map h150)
    (dead_app (deadP_map h151) (deadH_map h152))) (dead_app (dead_app (deadH_map h153) (deadP_map h154)) (dead_app
    (deadH_map h155) (deadH_map h156)))) (dead_app (dead_app (dead_app (deadP_map h157) (deadH_map h158))
    (dead_app (deadH_map h159) (deadP_map h160))) (dead_app (dead_app (deadH_map h161) (deadP_map h162)) (dead_app
    (deadH_map h163) (deadP_map h164))))) (dead_app (dead_app (dead_app (deadH_map h165) (dead_app (deadP_map
    h166) (deadH_map h167))) (dead_app (dead_app (deadP_map h168) (deadH_map h169)) (dead_app (deadP_map h170)
    (deadP_map h171)))) (dead_app (dead_app (dead_app (deadP_map h172) (deadP_map h173)) (dead_app (deadH_map
    h174) (deadH_map h175))) (dead_app (dead_app (deadH_map h176) (deadP_map h177)) (dead_app (deadH_map h178)
    (deadH_map h179))))))) (dead_app (dead_app (dead_app (dead_app (dead_app (deadP_map h180) (dead_app (deadH_map
    h181) (deadH_map h182))) (dead_app (dead_app (deadP_map h183) (deadH_map h184)) (dead_app (deadP_map h185)
    (deadH_map h186)))) (dead_app (dead_app (dead_app (deadH_map h187) (deadP_map h188)) (dead_app (deadH_map
    h189) (deadP_map h190))) (dead_app (dead_app (deadH_map h191) (deadP_map h192)) (dead_app (deadP_map h193)
    (deadH_map h194))))) (dead_app (dead_app (dead_app (deadH_map h195) (dead_app (deadP_map h196) (deadH_map
    h197))) (dead_app (dead_app (deadH_map h198) (deadP_map h199)) (dead_app (deadH_map h200) (deadP_map h201))))
    (dead_app (dead_app (dead_app (deadH_map h202) (deadP_map h203)) (dead_app (deadH_map h204) (deadP_map h205)))
    (dead_app (dead_app (deadH_map h206) (deadP_map h207)) (dead_app (deadP_map h208) (deadH_map h209))))))
    (dead_app (dead_app (dead_app (dead_app (deadH_map h210) (dead_app (deadP_map h211) (deadH_map h212)))
    (dead_app (dead_app (deadP_map h213) (deadH_map h214)) (dead_app (deadP_map h215) (deadH_map h216))))
    (dead_app (dead_app (dead_app (deadP_map h217) (deadH_map h218)) (dead_app (deadP_map h219) (deadP_map h220)))
    (dead_app (dead_app (deadH_map h221) (deadP_map h222)) (dead_app (deadH_map h223) (deadP_map h224)))))
    (dead_app (dead_app (dead_app (deadH_map h225) (dead_app (deadP_map h226) (deadH_map h227))) (dead_app
    (dead_app (deadP_map h228) (deadP_map h229)) (dead_app (deadH_map h230) (deadP_map h231)))) (dead_app
    (dead_app (dead_app (deadH_map h232) (deadP_map h233)) (dead_app (deadP_map h234) (deadP_map h235))) (dead_app
    (dead_app (deadP_map h236) (deadP_map h237)) (dead_app (deadP_map h238) (deadP_map h239)))))))))

end OreH3

namespace OreH3

/-! ## The walk over the range of this step -/

/-- A chunk of the walk from a sorted triple. -/
theorem cw {E : ℕ × ℕ × ℕ} {n a b c j : ℕ} (hw : walkF E n a b c (List.drop j d2_trips) = true)
    (h : (Nat.ble 2 a && Nat.ble a b && Nat.ble b c) = true) : DeadFrom E a b c := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact chunk_dead d2_trips_dead hw h.1.1 h.1.2 h.2

set_option maxHeartbeats 0 in
/-- Every sorted triple from (4, 7, 25) to (1000000, 0, 0) in lex order is dead. The walk runs in chunks, checked
one after another as `have`s, each by its own `decide +kernel`. -/
theorem walk_dead : DeadFrom (1000000, 0, 0) 4 7 25 := by
  have wc0 : walkF (4, 13, 57) 1005 4 7 25 (List.drop 0 d2_trips) = true := by decide +kernel
  have wc1 : walkF (4, 19, 132) 1005 4 13 58 (List.drop 579 d2_trips) = true := by decide +kernel
  have wc2 : walkF (4, 26, 127) 1005 4 19 133 (List.drop 1136 d2_trips) = true := by decide +kernel
  have wc3 : walkF (4, 34, 95) 1005 4 26 128 (List.drop 1606 d2_trips) = true := by decide +kernel
  have wc4 : walkF (4, 43, 92) 1005 4 34 96 (List.drop 2077 d2_trips) = true := by decide +kernel
  have wc5 : walkF (4, 54, 110) 1005 4 43 93 (List.drop 2403 d2_trips) = true := by decide +kernel
  have wc6 : walkF (4, 73, 81) 1005 4 54 111 (List.drop 2775 d2_trips) = true := by decide +kernel
  have wc7 : walkF (5, 12, 39) 1005 4 73 82 (List.drop 3108 d2_trips) = true := by decide +kernel
  have wc8 : walkF (5, 22, 101) 1005 5 12 40 (List.drop 3694 d2_trips) = true := by decide +kernel
  have wc9 : walkF (5, 37, 81) 1005 5 22 102 (List.drop 4295 d2_trips) = true := by decide +kernel
  have wc10 : walkF (6, 15, 42) 1005 5 37 82 (List.drop 4754 d2_trips) = true := by decide +kernel
  have wc11 : walkF (7, 21, 23) 1005 6 15 43 (List.drop 5282 d2_trips) = true := by decide +kernel
  have wc12 : walkF (9, 9, 53) 1005 7 21 24 (List.drop 5871 d2_trips) = true := by decide +kernel
  have wc13 : walkF (10, 20, 36) 1005 9 9 54 (List.drop 6387 d2_trips) = true := by decide +kernel
  have wc14 : walkF (12, 19, 37) 1005 10 20 37 (List.drop 6956 d2_trips) = true := by decide +kernel
  have wc15 : walkF (14, 31, 30) 1005 12 19 38 (List.drop 7404 d2_trips) = true := by decide +kernel
  have wc16 : walkF (17, 33, 34) 1005 14 31 31 (List.drop 7734 d2_trips) = true := by decide +kernel
  have wc17 : walkF (21, 38, 39) 1005 17 33 35 (List.drop 7910 d2_trips) = true := by decide +kernel
  have wc18 : walkF (29, 31, 37) 1005 21 38 40 (List.drop 7953 d2_trips) = true := by decide +kernel
  have wc19 : walkF (1000000, 0, 0) 338 29 31 38 (List.drop 7953 d2_trips) = true := by decide +kernel
  exact deadFrom_glue (cw wc0 rfl) <| deadFrom_glue (cw wc1 rfl) <| deadFrom_glue (cw wc2 rfl) <|
    deadFrom_glue (cw wc3 rfl) <| deadFrom_glue (cw wc4 rfl) <| deadFrom_glue (cw wc5 rfl) <|
    deadFrom_glue (cw wc6 rfl) <| deadFrom_glue (cw wc7 rfl) <| deadFrom_glue (cw wc8 rfl) <|
    deadFrom_glue (cw wc9 rfl) <| deadFrom_glue (cw wc10 rfl) <| deadFrom_glue (cw wc11 rfl) <|
    deadFrom_glue (cw wc12 rfl) <| deadFrom_glue (cw wc13 rfl) <| deadFrom_glue (cw wc14 rfl) <|
    deadFrom_glue (cw wc15 rfl) <| deadFrom_glue (cw wc16 rfl) <| deadFrom_glue (cw wc17 rfl) <|
    deadFrom_glue (cw wc18 rfl) <| cw wc19 rfl

/-- Every sorted triple `(x, y, z)` with `x ≥ 40` is dead: (S') fails at `(40, 40, 40)` and
stays failed upwards (part F). -/
theorem tail_dead {x y z : ℕ} (hx : 40 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) : Dead3 x y z := by
  have h0 : Nat.ble (rmax 40 40 40) (lbV 40 40 40) = true := by decide +kernel
  have k1 := lbF_upc (by norm_num) (by norm_num) le_rfl (Nat.le_of_ble_eq_true h0) z (by omega)
  have k2 := lbF_upb (by norm_num) le_rfl k1 y (by omega) hyz
  exact lbF_dead hxy hyz (lbF_upa le_rfl hyz k2 x hx hxy)

theorem step_H3 : OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro p q r a b c hp hq hr hpq hpr hqr ha hab hbc hlo hodd hn
  obtain ⟨H, t⟩ := ctx_of_harmonic hp hq hr hpq hpr hqr ha (ha.trans hab)
    ((ha.trans hab).trans hbc) hodd hn
  rcases Nat.lt_or_ge a 40 with h40 | h40
  · exact walk_dead a b c hab hbc (by unfold LexLE; omega)
      (by show LexLE a b c 1000000 0 0; unfold LexLE; omega) p q r _ H t
  · exact tail_dead h40 hab hbc p q r _ H t

end OreH3

theorem OMA.solution : OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H3_R1.H3 := OreH3.step_H3
