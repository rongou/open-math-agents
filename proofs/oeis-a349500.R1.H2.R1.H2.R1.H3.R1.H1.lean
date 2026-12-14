import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Step oeis-a349500.R1.H2.R1.H2.R1.H3.R1.H1
-- Credit: @chinwas

/-!
# No odd harmonic `p² q^b r^c` with `2 ≤ b ≤ c` and `(b, c) ≤ (80, 135)`

Step `H1` of the reduction `oeis-a349500.R1.H2.R1.H2.R1.H3.R1`: no odd `n = p^a q^b r^c`, with
distinct primes `p, q, r` and sorted exponents in the range `(2, 2, 2) ≤ (a, b, c) ≤ (2, 80, 135)` (lexicographic order),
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
  each triple by (S'), (D) or the bucket bound, except the 6938 triples of this step's data file;
* G: each of those triples is killed in every order of the roles by the ℓ-adic pin and the chase,
  with Pratt certificates for the primes it uses.

The walk runs in 18 chunks, each its own `decide +kernel`, checked one after another.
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

def d0_0 : HL :=
  [[(2,2,2,1,2,26,1),(2,2,2,2,1,26,1)],[(2,2,3,1,2,35,1),(2,2,3,2,1,35,1),(3,2,2,1,2,35,1),(3,2,2,2,1,35,1)],
   [(2,2,4,1,2,44,1),(2,2,4,2,1,44,1),(4,2,2,1,2,44,1),(4,2,2,2,1,44,1)],
   [(2,2,5,1,2,53,1),(2,2,5,2,1,53,1),(5,2,2,1,2,53,1),(5,2,2,2,1,53,1)]]

def d0_1 : HL :=
  [[(2,2,6,1,2,62,1),(2,2,6,2,1,62,1),(6,2,2,1,2,62,1),(6,2,2,2,1,62,1)],
   [(2,2,7,1,2,71,1),(2,2,7,2,1,71,1),(7,2,2,1,2,71,1),(7,2,2,2,1,71,1)],
   [(2,2,8,1,2,80,1),(2,2,8,2,1,80,1),(8,2,2,1,2,80,1),(8,2,2,2,1,80,1)],
   [(2,2,9,1,2,89,1),(2,2,9,2,1,89,1),(9,2,2,1,2,89,1),(9,2,2,2,1,89,1)]]

def d0_2 : HL :=
  [[(2,2,10,1,2,98,1),(2,2,10,2,1,98,1),(10,2,2,1,2,98,1),(10,2,2,2,1,98,1)],
   [(2,2,11,1,2,107,1),(2,2,11,2,1,107,1),(11,2,2,1,2,107,1),(11,2,2,2,1,107,1)],
   [(2,2,12,1,2,116,1),(2,2,12,2,1,116,1),(12,2,2,1,2,116,1),(12,2,2,2,1,116,1)],
   [(2,2,13,1,2,125,1),(2,2,13,2,1,125,1),(13,2,2,1,2,125,1),(13,2,2,2,1,125,1)]]

def d0_3 : HL :=
  [[(2,2,14,1,2,134,1),(2,2,14,2,1,134,1),(14,2,2,1,2,134,1),(14,2,2,2,1,134,1)],
   [(2,2,15,1,2,143,1),(2,2,15,2,1,143,1),(15,2,2,1,2,143,1),(15,2,2,2,1,143,1)],
   [(2,2,16,1,2,152,1),(2,2,16,2,1,152,1),(16,2,2,1,2,152,1),(16,2,2,2,1,152,1)],
   [(2,2,17,1,2,161,1),(2,2,17,2,1,161,1),(17,2,2,1,2,161,1),(17,2,2,2,1,161,1)]]

def d0_4 : HL :=
  [[(2,2,18,1,2,170,1),(2,2,18,2,1,170,1),(18,2,2,1,2,170,1),(18,2,2,2,1,170,1)],
   [(2,2,19,1,2,179,1),(2,2,19,2,1,179,1),(19,2,2,1,2,179,1),(19,2,2,2,1,179,1)],
   [(2,2,20,1,2,188,1),(2,2,20,2,1,188,1),(20,2,2,1,2,188,1),(20,2,2,2,1,188,1)],
   [(2,2,21,1,2,197,1),(2,2,21,2,1,197,1),(21,2,2,1,2,197,1),(21,2,2,2,1,197,1)]]

def d0_5 : HL :=
  [[(2,2,22,1,2,206,1),(2,2,22,2,1,206,1),(22,2,2,1,2,206,1),(22,2,2,2,1,206,1)],
   [(2,2,24,1,2,224,1),(2,2,24,2,1,224,1),(24,2,2,1,2,224,1),(24,2,2,2,1,224,1)],
   [(25,2,2,0,1,399,0),(2,2,25,2,1,233,1),(25,2,2,1,0,399,0),(25,2,2,1,2,233,1),(25,2,2,2,1,233,1)],
   [(2,2,26,1,2,242,1),(2,2,26,2,1,242,1),(26,2,2,1,2,242,1),(26,2,2,2,1,242,1)]]

def d0_6 : PL :=
  [(28,2,2,17865),(30,2,2,8707),(31,2,2,6333),(32,2,2,4714),(33,2,2,3582),(34,2,2,2772),(36,2,2,1744),
   (37,2,2,1412),(38,2,2,1158),(40,2,2,805),(42,2,2,581),(44,2,2,433),(45,2,2,413),(46,2,2,422),(48,2,2,440),
   (49,2,2,449),(50,2,2,404),(52,2,2,321),(54,2,2,260),(56,2,2,214),(57,2,2,195),(58,2,2,179),(60,2,2,151),
   (61,2,2,139),(62,2,2,129),(64,2,2,111),(66,2,2,97),(68,2,2,85),(70,2,2,75),(72,2,2,67),(73,2,2,63),(74,2,2,60),
   (76,2,2,54),(78,2,2,49),(80,2,2,45),(81,2,2,43),(82,2,2,41),(84,2,2,38),(85,2,2,36),(86,2,2,35),(88,2,2,32),
   (90,2,2,30),(92,2,2,28),(93,2,2,27),(94,2,2,26),(96,2,2,24),(100,2,2,22),(102,2,2,20),(105,2,2,19),
   (106,2,2,18),(108,2,2,17),(110,2,2,16),(112,2,2,16),(114,2,2,15),(117,2,2,14),(118,2,2,14),(120,2,2,13),
   (121,2,2,13),(122,2,2,13),(124,2,2,12),(126,2,2,12),(128,2,2,11),(130,2,2,11),(132,2,2,10),(133,2,2,10),
   (136,2,2,10),(138,2,2,9),(140,2,2,9),(141,2,2,9),(142,2,2,9),(144,2,2,9),(145,2,2,8),(148,2,2,8),(150,2,2,8),
   (154,2,2,7),(156,2,2,7),(157,2,2,7),(158,2,2,7),(160,2,2,7),(162,2,2,7),(165,2,2,7),(166,2,2,6),(168,2,2,6),
   (172,2,2,6),(176,2,2,6),(177,2,2,6),(178,2,2,6),(180,2,2,6),(182,2,2,5),(184,2,2,5),(186,2,2,5),(190,2,2,5),
   (192,2,2,5),(193,2,2,5),(196,2,2,5),(198,2,2,5),(200,2,2,5),(201,2,2,5),(202,2,2,5),(204,2,2,4),(208,2,2,4),
   (210,2,2,4),(212,2,2,4),(214,2,2,4),(216,2,2,4),(218,2,2,4),(220,2,2,4),(222,2,2,4),(226,2,2,4),(228,2,2,4),
   (232,2,2,4),(234,2,2,4),(236,2,2,4),(238,2,2,4),(240,2,2,4),(246,2,2,3),(248,2,2,3),(250,2,2,3),(252,2,2,3),
   (256,2,2,3),(258,2,2,3),(262,2,2,3),(264,2,2,3),(266,2,2,3),(268,2,2,3),(270,2,2,3),(276,2,2,3),(280,2,2,3),
   (282,2,2,3),(286,2,2,3),(288,2,2,3),(290,2,2,3),(292,2,2,3),(294,2,2,3),(298,2,2,3),(300,2,2,3),(302,2,2,3),
   (304,2,2,3),(306,2,2,3),(308,2,2,3),(310,2,2,3)]

def d0_7 : HL :=
  [[(2,3,3,1,2,47,1),(2,3,3,2,1,47,1),(3,2,3,1,2,47,1),(3,2,3,2,1,47,1)],
   [(2,3,4,1,2,59,1),(2,3,4,2,1,59,1),(3,2,4,1,2,59,1),(4,2,3,1,2,59,1),(3,2,4,2,1,59,1),(4,2,3,2,1,59,1)],
   [(2,3,5,1,2,71,1),(2,3,5,2,1,71,1),(3,2,5,1,2,71,1),(5,2,3,1,2,71,1),(3,2,5,2,1,71,1),(5,2,3,2,1,71,1)],
   [(2,3,6,1,2,83,1),(2,3,6,2,1,83,1),(3,2,6,1,2,83,1),(6,2,3,1,2,83,1),(3,2,6,2,1,83,1),(6,2,3,2,1,83,1)]]

def d0_8 : HL :=
  [[(2,3,7,1,2,95,1),(2,3,7,2,1,95,1),(3,2,7,1,2,95,1),(7,2,3,1,2,95,1),(3,2,7,2,1,95,1),(7,2,3,2,1,95,1)],
   [(2,3,8,1,2,107,1),(2,3,8,2,1,107,1),(3,2,8,1,2,107,1),(8,2,3,1,2,107,1),(3,2,8,2,1,107,1),(8,2,3,2,1,107,1)],
   [(2,3,9,1,2,119,1),(2,3,9,2,1,119,1),(3,2,9,1,2,119,1),(9,2,3,1,2,119,1),(3,2,9,2,1,119,1),(9,2,3,2,1,119,1)],
   [(2,3,10,1,2,131,1),(2,3,10,2,1,131,1),(3,2,10,1,2,131,1),(10,2,3,1,2,131,1),(3,2,10,2,1,131,1),(10,2,3,2,1,131,1)]]

def d0_9 : HL :=
  [[(2,3,11,1,2,143,1),(2,3,11,2,1,143,1),(3,2,11,1,2,143,1),(11,2,3,1,2,143,1),(3,2,11,2,1,143,1),(11,2,3,2,1,143,1)],
   [(2,3,12,1,2,155,1),(2,3,12,2,1,155,1),(3,2,12,1,2,155,1),(12,2,3,1,2,155,1),(3,2,12,2,1,155,1),(12,2,3,2,1,155,1)],
   [(2,3,13,1,2,167,1),(2,3,13,2,1,167,1),(3,2,13,1,2,167,1),(13,2,3,1,2,167,1),(3,2,13,2,1,167,1),(13,2,3,2,1,167,1)],
   [(2,3,14,1,2,179,1),(2,3,14,2,1,179,1),(3,2,14,1,2,179,1),(14,2,3,1,2,179,1),(3,2,14,2,1,179,1),(14,2,3,2,1,179,1)]]

def d0_10 : HL :=
  [[(2,3,15,1,2,191,1),(2,3,15,2,1,191,1),(3,2,15,1,2,191,1),(15,2,3,1,2,191,1),(3,2,15,2,1,191,1),(15,2,3,2,1,191,1)],
   [(2,3,16,1,2,203,1),(2,3,16,2,1,203,1),(3,2,16,1,2,203,1),(16,2,3,1,2,203,1),(3,2,16,2,1,203,1),(16,2,3,2,1,203,1)],
   [(2,3,17,1,2,215,1),(2,3,17,2,1,215,1),(3,2,17,1,2,215,1),(17,2,3,1,2,215,1),(3,2,17,2,1,215,1),(17,2,3,2,1,215,1)],
   [(2,3,18,1,2,227,1),(2,3,18,2,1,227,1),(3,2,18,1,2,227,1),(18,2,3,1,2,227,1),(3,2,18,2,1,227,1),(18,2,3,2,1,227,1)]]

def d0_11 : HL :=
  [[(2,3,19,1,2,239,1),(2,3,19,2,1,239,1),(3,2,19,1,2,239,1),(19,2,3,1,2,239,1),(3,2,19,2,1,239,1),(19,2,3,2,1,239,1)],
   [(2,3,20,1,2,251,1),(2,3,20,2,1,251,1),(3,2,20,1,2,251,1),(20,2,3,1,2,251,1),(3,2,20,2,1,251,1),(20,2,3,2,1,251,1)],
   [(2,3,21,1,2,263,1),(2,3,21,2,1,263,1),(3,2,21,1,2,263,1),(21,2,3,1,2,263,1),(3,2,21,2,1,263,1),(21,2,3,2,1,263,1)],
   [(2,3,22,1,2,275,1),(2,3,22,2,1,275,1),(3,2,22,1,2,275,1),(22,2,3,1,2,275,1),(3,2,22,2,1,275,1),(22,2,3,2,1,275,1)]]

def d0_12 : HL :=
  [[(2,3,24,1,2,299,1),(2,3,24,2,1,299,1),(3,2,24,1,2,299,1),(24,2,3,1,2,299,1),(3,2,24,2,1,299,1),(24,2,3,2,1,299,1)],
   [(25,2,3,0,1,274,0),(2,3,25,2,1,311,1),(3,2,25,1,2,311,1),(25,2,3,1,2,311,1),(3,2,25,2,1,311,1),(25,2,3,2,1,311,1)],
   [(26,2,3,0,1,214,0),(2,3,26,2,1,323,1),(3,2,26,1,2,323,1),(26,2,3,1,2,323,1),(3,2,26,2,1,323,1),(26,2,3,2,1,323,1)]]

def d0_13 : PL :=
  [(28,2,3,21639),(30,2,3,10351),(31,2,3,7467),(32,2,3,5516),(33,2,3,4163),(34,2,3,3202),(36,2,3,1991),
   (37,2,3,1604),(38,2,3,1309),(40,2,3,902),(42,2,3,646),(44,2,3,539),(45,2,3,551),(46,2,3,563),(48,2,3,486),
   (49,2,3,428),(50,2,3,379),(52,2,3,302),(54,2,3,245),(56,2,3,202),(57,2,3,184),(58,2,3,168),(60,2,3,142),
   (61,2,3,132),(62,2,3,122),(64,2,3,105),(66,2,3,92),(68,2,3,81),(70,2,3,71),(72,2,3,64),(73,2,3,60),(74,2,3,57),
   (76,2,3,52),(78,2,3,47),(80,2,3,43),(81,2,3,41),(82,2,3,39),(84,2,3,36),(85,2,3,34),(86,2,3,33),(88,2,3,31),
   (90,2,3,28),(92,2,3,27),(93,2,3,26),(94,2,3,25),(96,2,3,23),(100,2,3,21),(102,2,3,19),(105,2,3,18),
   (106,2,3,17),(108,2,3,17),(110,2,3,16),(112,2,3,15),(114,2,3,14),(117,2,3,13),(118,2,3,13),(120,2,3,13),
   (121,2,3,12),(122,2,3,12),(124,2,3,12),(126,2,3,11),(128,2,3,11),(130,2,3,10),(132,2,3,10),(133,2,3,10),
   (136,2,3,9),(138,2,3,9),(140,2,3,9),(141,2,3,9),(142,2,3,9),(144,2,3,8),(145,2,3,8),(148,2,3,8),(150,2,3,8),
   (154,2,3,7),(156,2,3,7),(157,2,3,7),(158,2,3,7),(160,2,3,7),(162,2,3,7),(165,2,3,6),(166,2,3,6),(168,2,3,6),
   (172,2,3,6),(176,2,3,6),(177,2,3,6),(178,2,3,5),(180,2,3,5),(182,2,3,5),(184,2,3,5),(186,2,3,5),(190,2,3,5),
   (192,2,3,5),(193,2,3,5),(196,2,3,5),(198,2,3,5),(200,2,3,4),(202,2,3,4),(204,2,3,4),(208,2,3,4),(210,2,3,4),
   (212,2,3,4),(214,2,3,4),(216,2,3,4),(218,2,3,4),(220,2,3,4),(222,2,3,4),(226,2,3,4),(228,2,3,4),(232,2,3,4),
   (234,2,3,4),(236,2,3,3),(238,2,3,3),(240,2,3,3),(246,2,3,3),(248,2,3,3),(250,2,3,3),(252,2,3,3),(256,2,3,3),
   (258,2,3,3),(262,2,3,3),(264,2,3,3),(266,2,3,3),(268,2,3,3),(270,2,3,3),(276,2,3,3),(280,2,3,3),(282,2,3,3),
   (286,2,3,3),(288,2,3,3),(290,2,3,3),(292,2,3,3),(294,2,3,3),(298,2,3,3),(300,2,3,3),(302,2,3,3),(304,2,3,3)]

def d0_14 : HL :=
  [[(2,4,4,1,2,74,1),(2,4,4,2,1,74,1),(4,2,4,1,2,74,1),(4,2,4,2,1,74,1)],
   [(2,4,5,1,2,89,1),(2,4,5,2,1,89,1),(4,2,5,1,2,89,1),(5,2,4,1,2,89,1),(4,2,5,2,1,89,1),(5,2,4,2,1,89,1)],
   [(2,4,6,1,2,104,1),(2,4,6,2,1,104,1),(4,2,6,1,2,104,1),(6,2,4,1,2,104,1),(4,2,6,2,1,104,1),(6,2,4,2,1,104,1)],
   [(2,4,7,1,2,119,1),(2,4,7,2,1,119,1),(4,2,7,1,2,119,1),(7,2,4,1,2,119,1),(4,2,7,2,1,119,1),(7,2,4,2,1,119,1)]]

def d0_15 : HL :=
  [[(2,4,8,1,2,134,1),(2,4,8,2,1,134,1),(4,2,8,1,2,134,1),(8,2,4,1,2,134,1),(4,2,8,2,1,134,1),(8,2,4,2,1,134,1)],
   [(2,4,9,1,2,149,1),(2,4,9,2,1,149,1),(4,2,9,1,2,149,1),(9,2,4,1,2,149,1),(4,2,9,2,1,149,1),(9,2,4,2,1,149,1)],
   [(2,4,10,1,2,164,1),(2,4,10,2,1,164,1),(4,2,10,1,2,164,1),(10,2,4,1,2,164,1),(4,2,10,2,1,164,1),(10,2,4,2,1,164,1)],
   [(2,4,11,1,2,179,1),(2,4,11,2,1,179,1),(4,2,11,1,2,179,1),(11,2,4,1,2,179,1),(4,2,11,2,1,179,1),(11,2,4,2,1,179,1)]]

def d0_16 : HL :=
  [[(2,4,12,1,2,194,1),(2,4,12,2,1,194,1),(4,2,12,1,2,194,1),(12,2,4,1,2,194,1),(4,2,12,2,1,194,1),(12,2,4,2,1,194,1)],
   [(2,4,13,1,2,209,1),(2,4,13,2,1,209,1),(4,2,13,1,2,209,1),(13,2,4,1,2,209,1),(4,2,13,2,1,209,1),(13,2,4,2,1,209,1)],
   [(2,4,14,1,2,224,1),(2,4,14,2,1,224,1),(4,2,14,1,2,224,1),(14,2,4,1,2,224,1),(4,2,14,2,1,224,1),(14,2,4,2,1,224,1)],
   [(2,4,15,1,2,239,1),(2,4,15,2,1,239,1),(4,2,15,1,2,239,1),(15,2,4,1,2,239,1),(4,2,15,2,1,239,1),(15,2,4,2,1,239,1)]]

def d0_17 : HL :=
  [[(2,4,16,1,2,254,1),(2,4,16,2,1,254,1),(4,2,16,1,2,254,1),(16,2,4,1,2,254,1),(4,2,16,2,1,254,1),(16,2,4,2,1,254,1)],
   [(2,4,17,1,2,269,1),(2,4,17,2,1,269,1),(4,2,17,1,2,269,1),(17,2,4,1,2,269,1),(4,2,17,2,1,269,1),(17,2,4,2,1,269,1)],
   [(2,4,18,1,2,284,1),(2,4,18,2,1,284,1),(4,2,18,1,2,284,1),(18,2,4,1,2,284,1),(4,2,18,2,1,284,1),(18,2,4,2,1,284,1)],
   [(2,4,19,1,2,299,1),(2,4,19,2,1,299,1),(4,2,19,1,2,299,1),(19,2,4,1,2,299,1),(4,2,19,2,1,299,1),(19,2,4,2,1,299,1)]]

def d0_18 : HL :=
  [[(2,4,20,1,2,314,1),(2,4,20,2,1,314,1),(4,2,20,1,2,314,1),(20,2,4,1,2,314,1),(4,2,20,2,1,314,1),(20,2,4,2,1,314,1)],
   [(21,2,4,0,1,561,0),(2,4,21,2,1,329,1),(4,2,21,1,2,329,1),(21,2,4,1,2,329,1),(4,2,21,2,1,329,1),(21,2,4,2,1,329,1)],
   [(2,4,22,1,2,344,1),(2,4,22,2,1,344,1),(4,2,22,1,2,344,1),(22,2,4,1,2,344,1),(4,2,22,2,1,344,1),(22,2,4,2,1,344,1)],
   [(24,2,4,0,1,217,0),(2,4,24,2,1,374,1),(4,2,24,1,2,374,1),(24,2,4,1,2,374,1),(4,2,24,2,1,374,1),(24,2,4,2,1,374,1)]]

def d0_19 : HL :=
  [[(25,2,4,0,1,169,0),(2,4,25,2,1,389,1),(25,2,4,1,0,355,0),(25,2,4,1,2,389,1),(4,2,25,2,1,389,1),(25,2,4,2,1,389,1)],
   [(26,2,4,0,1,134,0),(2,4,26,2,1,404,1),(26,2,4,1,0,273,0),(26,2,4,1,2,404,1),(4,2,26,2,1,404,1),(26,2,4,2,1,404,1)],
   [(28,2,4,0,1,90,0),(2,4,28,2,1,434,1),(28,2,4,1,0,173,0),(28,2,4,1,2,434,1),(4,2,28,2,1,434,1),(28,2,4,2,1,434,1)]]

def d0_20 : PL :=
  [(30,2,4,10993),(31,2,4,7901),(32,2,4,5817),(33,2,4,4376),(34,2,4,3357),(36,2,4,2077),(37,2,4,1670),
   (38,2,4,1360),(40,2,4,934),(42,2,4,667),(44,2,4,674),(45,2,4,633),(46,2,4,549),(48,2,4,421),(49,2,4,372),
   (50,2,4,330),(52,2,4,264),(54,2,4,215),(56,2,4,178),(57,2,4,162),(58,2,4,149),(60,2,4,126),(61,2,4,117),
   (62,2,4,108),(64,2,4,94),(66,2,4,82),(68,2,4,72),(70,2,4,64),(72,2,4,57),(73,2,4,54),(74,2,4,52),(76,2,4,47),
   (78,2,4,42),(80,2,4,39),(81,2,4,37),(82,2,4,35),(84,2,4,33),(85,2,4,31),(86,2,4,30),(88,2,4,28),(90,2,4,26),
   (92,2,4,24),(93,2,4,24),(94,2,4,23),(96,2,4,21),(100,2,4,19),(102,2,4,18),(105,2,4,17),(106,2,4,16),
   (108,2,4,15),(110,2,4,15),(112,2,4,14),(114,2,4,13),(117,2,4,12),(118,2,4,12),(120,2,4,12),(121,2,4,11),
   (122,2,4,11),(124,2,4,11),(126,2,4,10),(128,2,4,10),(130,2,4,10),(132,2,4,9),(133,2,4,9),(136,2,4,9),
   (138,2,4,9),(140,2,4,8),(141,2,4,8),(142,2,4,8),(144,2,4,8),(145,2,4,8),(148,2,4,7),(150,2,4,7),(154,2,4,7),
   (156,2,4,7),(157,2,4,7),(158,2,4,6),(160,2,4,6),(162,2,4,6),(165,2,4,6),(166,2,4,6),(168,2,4,6),(172,2,4,6),
   (176,2,4,5),(177,2,4,5),(178,2,4,5),(180,2,4,5),(182,2,4,5),(184,2,4,5),(186,2,4,5),(190,2,4,5),(192,2,4,5),
   (193,2,4,5),(196,2,4,4),(198,2,4,4),(200,2,4,4),(202,2,4,4),(204,2,4,4),(208,2,4,4),(210,2,4,4),(212,2,4,4),
   (214,2,4,4),(216,2,4,4),(218,2,4,4),(220,2,4,4),(222,2,4,4),(226,2,4,4),(228,2,4,4),(232,2,4,3),(234,2,4,3),
   (236,2,4,3),(238,2,4,3),(240,2,4,3),(246,2,4,3),(248,2,4,3),(250,2,4,3),(252,2,4,3),(256,2,4,3),(258,2,4,3),
   (262,2,4,3),(264,2,4,3),(266,2,4,3),(268,2,4,3),(270,2,4,3),(276,2,4,3),(280,2,4,3),(282,2,4,3),(286,2,4,3),
   (288,2,4,3),(290,2,4,3),(292,2,4,3),(294,2,4,3)]

def d0_21 : HL :=
  [[(2,5,5,1,2,107,1),(2,5,5,2,1,107,1),(5,2,5,1,2,107,1),(5,2,5,2,1,107,1)],
   [(2,5,6,1,2,125,1),(2,5,6,2,1,125,1),(5,2,6,1,2,125,1),(6,2,5,1,2,125,1),(5,2,6,2,1,125,1),(6,2,5,2,1,125,1)],
   [(2,5,7,1,2,143,1),(2,5,7,2,1,143,1),(5,2,7,1,2,143,1),(7,2,5,1,2,143,1),(5,2,7,2,1,143,1),(7,2,5,2,1,143,1)],
   [(2,5,8,1,2,161,1),(2,5,8,2,1,161,1),(5,2,8,1,2,161,1),(8,2,5,1,2,161,1),(5,2,8,2,1,161,1),(8,2,5,2,1,161,1)]]

def d0_22 : HL :=
  [[(2,5,9,1,2,179,1),(2,5,9,2,1,179,1),(5,2,9,1,2,179,1),(9,2,5,1,2,179,1),(5,2,9,2,1,179,1),(9,2,5,2,1,179,1)],
   [(2,5,10,1,2,197,1),(2,5,10,2,1,197,1),(5,2,10,1,2,197,1),(10,2,5,1,2,197,1),(5,2,10,2,1,197,1),(10,2,5,2,1,197,1)],
   [(2,5,11,1,2,215,1),(2,5,11,2,1,215,1),(5,2,11,1,2,215,1),(11,2,5,1,2,215,1),(5,2,11,2,1,215,1),(11,2,5,2,1,215,1)],
   [(2,5,12,1,2,233,1),(2,5,12,2,1,233,1),(5,2,12,1,2,233,1),(12,2,5,1,2,233,1),(5,2,12,2,1,233,1),(12,2,5,2,1,233,1)]]

def d0_23 : HL :=
  [[(2,5,13,1,2,251,1),(2,5,13,2,1,251,1),(5,2,13,1,2,251,1),(13,2,5,1,2,251,1),(5,2,13,2,1,251,1),(13,2,5,2,1,251,1)],
   [(2,5,14,1,2,269,1),(2,5,14,2,1,269,1),(5,2,14,1,2,269,1),(14,2,5,1,2,269,1),(5,2,14,2,1,269,1),(14,2,5,2,1,269,1)],
   [(2,5,15,1,2,287,1),(2,5,15,2,1,287,1),(5,2,15,1,2,287,1),(15,2,5,1,2,287,1),(5,2,15,2,1,287,1),(15,2,5,2,1,287,1)],
   [(2,5,16,1,2,305,1),(2,5,16,2,1,305,1),(5,2,16,1,2,305,1),(16,2,5,1,2,305,1),(5,2,16,2,1,305,1),(16,2,5,2,1,305,1)]]

def d0_24 : HL :=
  [[(2,5,17,1,2,323,1),(2,5,17,2,1,323,1),(5,2,17,1,2,323,1),(17,2,5,1,2,323,1),(5,2,17,2,1,323,1),(17,2,5,2,1,323,1)],
   [(2,5,18,1,2,341,1),(2,5,18,2,1,341,1),(5,2,18,1,2,341,1),(18,2,5,1,2,341,1),(5,2,18,2,1,341,1),(18,2,5,2,1,341,1)],
   [(19,2,5,0,1,611,0),(2,5,19,2,1,359,1),(5,2,19,1,2,359,1),(19,2,5,1,2,359,1),(5,2,19,2,1,359,1),(19,2,5,2,1,359,1)],
   [(2,5,20,1,2,377,1),(2,5,20,2,1,377,1),(5,2,20,1,2,377,1),(20,2,5,1,2,377,1),(5,2,20,2,1,377,1),(20,2,5,2,1,377,1)]]

def d0_25 : HL :=
  [[(21,2,5,0,1,282,0),(2,5,21,2,1,395,1),(5,2,21,1,2,395,1),(21,2,5,1,2,395,1),(5,2,21,2,1,395,1),(21,2,5,2,1,395,1)],
   [(22,2,5,0,1,205,0),(2,5,22,2,1,413,1),(5,2,22,1,2,413,1),(22,2,5,1,2,413,1),(5,2,22,2,1,413,1),(22,2,5,2,1,413,1)],
   [(24,2,5,0,1,120,0),(2,5,24,2,1,449,1),(5,2,24,1,2,449,1),(24,2,5,1,2,449,1),(5,2,24,2,1,449,1),(24,2,5,2,1,449,1)],
   [(25,2,5,0,1,96,0),(25,2,5,0,2,403,0),(25,2,5,1,0,302,0),(25,2,5,1,2,467,1),(5,2,25,2,1,467,1),(25,2,5,2,1,467,1)]]

def d0_26 : HL :=
  [[(26,2,5,0,1,78,0),(26,2,5,0,2,308,0),(5,2,26,1,2,485,1),(26,2,5,1,2,485,1),(5,2,26,2,1,485,1),(26,2,5,2,1,485,1)],
   [(28,2,5,0,1,55,0),(28,2,5,0,2,193,0),(28,2,5,1,0,150,0),(28,2,5,1,2,521,1),(5,2,28,2,1,521,1),(28,2,5,2,1,521,1)],
   [(30,2,5,0,1,40,0),(30,2,5,0,2,131,0),(30,2,5,1,0,103,0),(30,2,5,1,2,451,1),(5,2,30,2,1,557,1),(30,2,5,2,1,557,1)],
   [(31,2,5,0,1,35,0),(31,2,5,0,2,110,0),(31,2,5,1,0,87,0),(31,2,5,1,2,363,1),(5,2,31,2,1,575,1),(31,2,5,2,1,575,1)]]

def d0_27 : HL :=
  [[(32,2,5,0,1,31,0),(32,2,5,0,2,93,0),(32,2,5,1,0,75,0),(32,2,5,1,2,296,1),(5,2,32,2,1,593,1),(32,2,5,2,1,593,1)],
   [(33,2,5,0,1,28,0),(33,2,5,0,2,80,0),(33,2,5,1,0,65,0),(33,2,5,1,2,245,1),(5,2,33,2,1,611,1),(33,2,5,2,1,611,1)],
   [(34,2,5,0,1,25,0),(34,2,5,0,2,70,0),(34,2,5,1,0,57,0),(34,2,5,1,2,206,1),(5,2,34,2,1,629,1),(34,2,5,2,1,629,1)],
   [(36,2,5,0,1,21,0),(36,2,5,0,2,54,0),(36,2,5,1,0,44,0),(36,2,5,1,2,150,1),(5,2,36,2,1,665,1),(36,2,5,2,1,665,1)]]

def d0_28 : PL :=
  [(37,2,5,1642)]

def d0_29 : HL :=
  [[(38,2,5,0,1,17,0),(38,2,5,0,2,43,0),(38,2,5,1,0,36,0),(38,2,5,1,2,113,1),(5,2,38,2,1,701,1),(38,2,5,2,1,701,1)]]

def d0_30 : PL :=
  [(40,2,5,918),(42,2,5,773),(44,2,5,594),(45,2,5,514),(46,2,5,447),(48,2,5,345),(49,2,5,306),(50,2,5,273),
   (52,2,5,220),(54,2,5,180),(56,2,5,150),(57,2,5,137),(58,2,5,126),(60,2,5,107),(61,2,5,100),(62,2,5,93),
   (64,2,5,80),(66,2,5,71),(68,2,5,62),(70,2,5,56),(72,2,5,50),(73,2,5,47),(74,2,5,45),(76,2,5,41),(78,2,5,37),
   (80,2,5,34),(81,2,5,33),(82,2,5,31),(84,2,5,29),(85,2,5,28),(86,2,5,27),(88,2,5,25),(90,2,5,23),(92,2,5,22),
   (93,2,5,21),(94,2,5,20),(96,2,5,19),(100,2,5,17),(102,2,5,16),(105,2,5,15),(106,2,5,15),(108,2,5,14),
   (110,2,5,13),(112,2,5,13),(114,2,5,12),(117,2,5,11),(118,2,5,11),(120,2,5,11),(121,2,5,10),(122,2,5,10),
   (124,2,5,10),(126,2,5,10),(128,2,5,9),(130,2,5,9),(132,2,5,9),(133,2,5,8),(136,2,5,8),(138,2,5,8),(140,2,5,8),
   (141,2,5,7),(142,2,5,7),(144,2,5,7),(145,2,5,7),(148,2,5,7),(150,2,5,7),(154,2,5,6),(156,2,5,6),(157,2,5,6),
   (158,2,5,6),(160,2,5,6),(162,2,5,6),(165,2,5,6),(166,2,5,5),(168,2,5,5),(172,2,5,5),(176,2,5,5),(177,2,5,5),
   (178,2,5,5),(180,2,5,5),(182,2,5,5),(184,2,5,5),(186,2,5,5),(190,2,5,4),(192,2,5,4),(196,2,5,4),(198,2,5,4),
   (200,2,5,4),(202,2,5,4),(204,2,5,4),(208,2,5,4),(210,2,5,4),(212,2,5,4),(214,2,5,4),(216,2,5,4),(218,2,5,4),
   (220,2,5,3),(222,2,5,3),(226,2,5,3),(228,2,5,3),(232,2,5,3),(234,2,5,3),(236,2,5,3),(238,2,5,3),(240,2,5,3),
   (246,2,5,3),(248,2,5,3),(250,2,5,3),(252,2,5,3),(256,2,5,3),(258,2,5,3),(262,2,5,3),(264,2,5,3),(266,2,5,3),
   (268,2,5,3),(270,2,5,3),(276,2,5,3),(280,2,5,3),(282,2,5,3)]

def d0_31 : HL :=
  [[(2,6,6,1,2,146,1),(2,6,6,2,1,146,1),(6,2,6,1,2,146,1),(6,2,6,2,1,146,1)],
   [(2,6,7,1,2,167,1),(2,6,7,2,1,167,1),(6,2,7,1,2,167,1),(7,2,6,1,2,167,1),(6,2,7,2,1,167,1),(7,2,6,2,1,167,1)],
   [(2,6,8,1,2,188,1),(2,6,8,2,1,188,1),(6,2,8,1,2,188,1),(8,2,6,1,2,188,1),(6,2,8,2,1,188,1),(8,2,6,2,1,188,1)],
   [(2,6,9,1,2,209,1),(2,6,9,2,1,209,1),(6,2,9,1,2,209,1),(9,2,6,1,2,209,1),(6,2,9,2,1,209,1),(9,2,6,2,1,209,1)]]

def d0_32 : HL :=
  [[(2,6,10,1,2,230,1),(2,6,10,2,1,230,1),(6,2,10,1,2,230,1),(10,2,6,1,2,230,1),(6,2,10,2,1,230,1),(10,2,6,2,1,230,1)],
   [(2,6,11,1,2,251,1),(2,6,11,2,1,251,1),(6,2,11,1,2,251,1),(11,2,6,1,2,251,1),(6,2,11,2,1,251,1),(11,2,6,2,1,251,1)],
   [(2,6,12,1,2,272,1),(2,6,12,2,1,272,1),(6,2,12,1,2,272,1),(12,2,6,1,2,272,1),(6,2,12,2,1,272,1),(12,2,6,2,1,272,1)],
   [(2,6,13,1,2,293,1),(2,6,13,2,1,293,1),(6,2,13,1,2,293,1),(13,2,6,1,2,293,1),(6,2,13,2,1,293,1),(13,2,6,2,1,293,1)]]

def d0_33 : HL :=
  [[(2,6,14,1,2,314,1),(2,6,14,2,1,314,1),(6,2,14,1,2,314,1),(14,2,6,1,2,314,1),(6,2,14,2,1,314,1),(14,2,6,2,1,314,1)],
   [(2,6,15,1,2,335,1),(2,6,15,2,1,335,1),(6,2,15,1,2,335,1),(15,2,6,1,2,335,1),(6,2,15,2,1,335,1),(15,2,6,2,1,335,1)],
   [(2,6,16,1,2,356,1),(2,6,16,2,1,356,1),(6,2,16,1,2,356,1),(16,2,6,1,2,356,1),(6,2,16,2,1,356,1),(16,2,6,2,1,356,1)],
   [(17,2,6,0,1,639,0),(17,2,6,0,2,639,0),(6,2,17,1,2,377,1),(17,2,6,1,2,377,1),(6,2,17,2,1,377,1),(17,2,6,2,1,377,1)]]

def d0_34 : HL :=
  [[(18,2,6,0,1,392,0),(18,2,6,0,2,392,0),(6,2,18,1,2,398,1),(18,2,6,1,2,398,1),(6,2,18,2,1,398,1),(18,2,6,2,1,398,1)],
   [(19,2,6,0,1,258,0),(19,2,6,0,2,258,0),(6,2,19,1,2,419,1),(19,2,6,1,2,419,1),(6,2,19,2,1,419,1),(19,2,6,2,1,419,1)],
   [(20,2,6,0,1,180,0),(20,2,6,0,2,180,0),(6,2,20,1,2,440,1),(20,2,6,1,2,440,1),(6,2,20,2,1,440,1),(20,2,6,2,1,440,1)],
   [(21,2,6,0,1,132,0),(21,2,6,0,2,132,0),(21,2,6,1,0,910,0),(21,2,6,1,2,461,1),(6,2,21,2,1,461,1),(21,2,6,2,1,461,1)]]

def d0_35 : HL :=
  [[(22,2,6,0,1,100,0),(22,2,6,0,2,100,0),(6,2,22,1,2,482,1),(22,2,6,1,2,482,1),(6,2,22,2,1,482,1),(22,2,6,2,1,482,1)],
   [(24,2,6,0,1,63,0),(24,2,6,0,2,63,0),(24,2,6,1,0,325,0),(24,2,6,1,2,325,1),(6,2,24,2,1,524,1),(24,2,6,2,1,524,1)],
   [(25,2,6,0,1,52,0),(25,2,6,0,2,52,0),(25,2,6,1,0,247,0),(25,2,6,1,2,247,1),(6,2,25,2,1,545,1),(25,2,6,2,1,545,1)],
   [(26,2,6,0,1,43,0),(26,2,6,0,2,43,0),(26,2,6,1,0,193,0),(26,2,6,1,2,193,1),(6,2,26,2,1,566,1),(26,2,6,2,1,566,1)]]

def d0_36 : HL :=
  [[(28,2,6,0,1,32,0),(28,2,6,0,2,32,0),(28,2,6,1,0,125,0),(28,2,6,1,2,125,1),(6,2,28,2,1,608,1),(28,2,6,2,1,608,1)],
   [(30,2,6,0,1,24,0),(30,2,6,0,2,24,0),(30,2,6,1,0,87,0),(30,2,6,1,2,87,1),(6,2,30,2,1,650,1),(30,2,6,2,1,650,1)],
   [(31,2,6,0,1,22,0),(31,2,6,0,2,22,0),(31,2,6,1,0,74,0),(31,2,6,1,2,74,1),(6,2,31,2,1,671,1),(31,2,6,2,1,671,1)],
   [(32,2,6,0,1,19,0),(32,2,6,0,2,19,0),(32,2,6,1,0,64,0),(32,2,6,1,2,64,1),(6,2,32,2,1,692,1),(32,2,6,2,1,692,1)]]

def d0_37 : HL :=
  [[(33,2,6,0,1,18,0),(33,2,6,0,2,18,0),(33,2,6,1,0,56,0),(33,2,6,1,2,56,1),(6,2,33,2,1,713,1),(33,2,6,2,1,713,1)],
   [(34,2,6,0,1,16,0),(34,2,6,0,2,16,0),(34,2,6,1,0,49,0),(34,2,6,1,2,49,1),(6,2,34,2,1,734,1),(34,2,6,2,1,734,1)],
   [(36,2,6,0,1,13,0),(36,2,6,0,2,13,0),(36,2,6,1,0,39,0),(36,2,6,1,2,39,1),(6,2,36,2,1,776,1),(36,2,6,2,1,776,1)],
   [(37,2,6,0,1,12,0),(37,2,6,0,2,12,0),(37,2,6,1,0,35,0),(37,2,6,1,2,35,1),(37,2,6,2,0,1552,0),(37,2,6,2,1,797,1)]]

def d0_38 : HL :=
  [[(38,2,6,0,1,12,0),(38,2,6,0,2,12,0),(38,2,6,1,0,31,0),(38,2,6,1,2,31,1),(6,2,38,2,1,818,1),(38,2,6,2,1,818,1)],
   [(40,2,6,0,1,10,0),(40,2,6,0,2,10,0),(40,2,6,1,0,26,0),(40,2,6,1,2,26,1),(6,2,40,2,1,860,1),(40,2,6,2,1,860,1)],
   [(42,2,6,0,1,9,0),(42,2,6,0,2,9,0),(42,2,6,1,0,22,0),(42,2,6,1,2,22,1),(42,2,6,2,0,622,0),(42,2,6,2,1,622,1)]]

def d0_39 : PL :=
  [(44,2,6,460),(45,2,6,400),(46,2,6,350),(48,2,6,273),(49,2,6,243),(50,2,6,217),(52,2,6,176),(54,2,6,146),
   (56,2,6,122),(57,2,6,112),(58,2,6,103),(60,2,6,89),(61,2,6,82),(62,2,6,77),(64,2,6,67),(66,2,6,59),(68,2,6,53),
   (70,2,6,47),(72,2,6,42),(73,2,6,40),(74,2,6,38),(76,2,6,35),(78,2,6,32),(80,2,6,29),(81,2,6,28),(82,2,6,27),
   (84,2,6,25),(85,2,6,24),(86,2,6,23),(88,2,6,22),(90,2,6,20),(92,2,6,19),(93,2,6,18),(94,2,6,18),(96,2,6,17),
   (100,2,6,15),(102,2,6,14),(105,2,6,13),(106,2,6,13),(108,2,6,12),(110,2,6,12),(112,2,6,11),(114,2,6,11),
   (117,2,6,10),(118,2,6,10),(120,2,6,10),(121,2,6,9),(122,2,6,9),(124,2,6,9),(126,2,6,9),(128,2,6,8),(130,2,6,8),
   (132,2,6,8),(133,2,6,8),(136,2,6,7),(138,2,6,7),(140,2,6,7),(141,2,6,7),(142,2,6,7),(144,2,6,7),(145,2,6,6),
   (148,2,6,6),(150,2,6,6),(154,2,6,6),(156,2,6,6),(157,2,6,6),(158,2,6,5),(160,2,6,5),(162,2,6,5),(165,2,6,5),
   (166,2,6,5),(168,2,6,5),(172,2,6,5),(176,2,6,5),(177,2,6,5),(178,2,6,4),(180,2,6,4),(182,2,6,4),(184,2,6,4),
   (186,2,6,4),(190,2,6,4),(192,2,6,4),(196,2,6,4),(198,2,6,4),(200,2,6,4),(202,2,6,4),(204,2,6,4),(208,2,6,4),
   (210,2,6,3),(212,2,6,3),(214,2,6,3),(216,2,6,3),(218,2,6,3),(220,2,6,3),(222,2,6,3),(226,2,6,3),(228,2,6,3),
   (232,2,6,3),(234,2,6,3),(236,2,6,3),(238,2,6,3),(240,2,6,3),(246,2,6,3),(248,2,6,3),(250,2,6,3),(252,2,6,3),
   (256,2,6,3),(258,2,6,3),(262,2,6,3),(264,2,6,3),(266,2,6,3),(268,2,6,3)]

def d0_40 : HL :=
  [[(2,7,7,1,2,191,1),(2,7,7,2,1,191,1),(7,2,7,1,2,191,1),(7,2,7,2,1,191,1)],
   [(2,7,8,1,2,215,1),(2,7,8,2,1,215,1),(7,2,8,1,2,215,1),(8,2,7,1,2,215,1),(7,2,8,2,1,215,1),(8,2,7,2,1,215,1)],
   [(2,7,9,1,2,239,1),(2,7,9,2,1,239,1),(7,2,9,1,2,239,1),(9,2,7,1,2,239,1),(7,2,9,2,1,239,1),(9,2,7,2,1,239,1)],
   [(2,7,10,1,2,263,1),(2,7,10,2,1,263,1),(7,2,10,1,2,263,1),(10,2,7,1,2,263,1),(7,2,10,2,1,263,1),(10,2,7,2,1,263,1)]]

def d0_41 : HL :=
  [[(2,7,11,1,2,287,1),(2,7,11,2,1,287,1),(7,2,11,1,2,287,1),(11,2,7,1,2,287,1),(7,2,11,2,1,287,1),(11,2,7,2,1,287,1)],
   [(2,7,12,1,2,311,1),(2,7,12,2,1,311,1),(7,2,12,1,2,311,1),(12,2,7,1,2,311,1),(7,2,12,2,1,311,1),(12,2,7,2,1,311,1)],
   [(2,7,13,1,2,335,1),(2,7,13,2,1,335,1),(7,2,13,1,2,335,1),(13,2,7,1,2,335,1),(7,2,13,2,1,335,1),(13,2,7,2,1,335,1)],
   [(2,7,14,1,2,359,1),(2,7,14,2,1,359,1),(7,2,14,1,2,359,1),(14,2,7,1,2,359,1),(7,2,14,2,1,359,1),(14,2,7,2,1,359,1)]]

def d0_42 : HL :=
  [[(2,7,15,1,2,383,1),(2,7,15,2,1,383,1),(7,2,15,1,2,383,1),(15,2,7,1,2,383,1),(7,2,15,2,1,383,1),(15,2,7,2,1,383,1)],
   [(2,7,16,1,2,407,1),(2,7,16,2,1,407,1),(7,2,16,1,2,407,1),(16,2,7,1,2,407,1),(7,2,16,2,1,407,1),(16,2,7,2,1,407,1)],
   [(17,2,7,0,1,631,0),(17,2,7,0,2,631,0),(7,2,17,1,2,431,1),(17,2,7,1,2,431,1),(7,2,17,2,1,431,1),(17,2,7,2,1,431,1)],
   [(18,2,7,0,1,387,0),(18,2,7,0,2,387,0),(7,2,18,1,2,455,1),(18,2,7,1,2,455,1),(7,2,18,2,1,455,1),(18,2,7,2,1,455,1)]]

def d0_43 : HL :=
  [[(19,2,7,0,1,255,0),(19,2,7,0,2,255,0),(7,2,19,1,2,479,1),(19,2,7,1,2,479,1),(7,2,19,2,1,479,1),(19,2,7,2,1,479,1)],
   [(20,2,7,0,1,178,0),(20,2,7,0,2,178,0),(7,2,20,1,2,503,1),(20,2,7,1,2,503,1),(7,2,20,2,1,503,1),(20,2,7,2,1,503,1)],
   [(21,2,7,0,1,131,0),(21,2,7,0,2,131,0),(7,2,21,1,2,527,1),(21,2,7,1,2,527,1),(7,2,21,2,1,527,1),(21,2,7,2,1,527,1)],
   [(22,2,7,0,1,99,0),(22,2,7,0,2,99,0),(7,2,22,1,2,551,1),(22,2,7,1,2,551,1),(7,2,22,2,1,551,1),(22,2,7,2,1,551,1)]]

def d0_44 : HL :=
  [[(24,2,7,0,1,62,0),(24,2,7,0,2,62,0),(7,2,24,1,2,599,1),(24,2,7,1,2,332,1),(7,2,24,2,1,599,1),(24,2,7,2,1,599,1)],
   [(25,2,7,0,1,51,0),(25,2,7,0,2,51,0),(25,2,7,1,0,252,0),(25,2,7,1,2,252,1),(7,2,25,2,1,623,1),(25,2,7,2,1,623,1)],
   [(26,2,7,0,1,43,0),(26,2,7,0,2,43,0),(26,2,7,1,0,197,0),(26,2,7,1,2,197,1),(7,2,26,2,1,647,1),(26,2,7,2,1,647,1)],
   [(28,2,7,0,1,31,0),(28,2,7,0,2,31,0),(28,2,7,1,0,128,0),(28,2,7,1,2,128,1),(7,2,28,2,1,695,1),(28,2,7,2,1,695,1)]]

def d0_45 : HL :=
  [[(30,2,7,0,1,24,0),(30,2,7,0,2,24,0),(30,2,7,1,0,89,0),(30,2,7,1,2,89,1),(7,2,30,2,1,743,1),(30,2,7,2,1,743,1)],
   [(31,2,7,0,1,21,0),(31,2,7,0,2,21,0),(31,2,7,1,0,75,0),(31,2,7,1,2,75,1),(7,2,31,2,1,767,1),(31,2,7,2,1,767,1)],
   [(32,2,7,0,1,19,0),(32,2,7,0,2,19,0),(32,2,7,1,0,65,0),(32,2,7,1,2,65,1),(7,2,32,2,1,791,1),(32,2,7,2,1,791,1)],
   [(33,2,7,0,1,17,0),(33,2,7,0,2,17,0),(33,2,7,1,0,56,0),(33,2,7,1,2,56,1),(7,2,33,2,1,815,1),(33,2,7,2,1,815,1)]]

def d0_46 : HL :=
  [[(34,2,7,0,1,16,0),(34,2,7,0,2,16,0),(34,2,7,1,0,50,0),(34,2,7,1,2,50,1),(7,2,34,2,1,839,1),(34,2,7,2,1,839,1)],
   [(36,2,7,0,1,13,0),(36,2,7,0,2,13,0),(36,2,7,1,0,39,0),(36,2,7,1,2,39,1),(7,2,36,2,1,887,1),(36,2,7,2,1,887,1)],
   [(37,2,7,0,1,12,0),(37,2,7,0,2,12,0),(37,2,7,1,0,35,0),(37,2,7,1,2,35,1),(7,2,37,2,1,911,1),(37,2,7,2,1,911,1)],
   [(38,2,7,0,1,11,0),(38,2,7,0,2,11,0),(38,2,7,1,0,32,0),(38,2,7,1,2,32,1),(7,2,38,2,1,935,1),(38,2,7,2,1,935,1)]]

def d0_47 : HL :=
  [[(40,2,7,0,1,10,0),(40,2,7,0,2,10,0),(40,2,7,1,0,26,0),(40,2,7,1,2,26,1),(7,2,40,2,1,983,1),(40,2,7,2,1,937,1)],
   [(42,2,7,0,1,9,0),(42,2,7,0,2,9,0),(42,2,7,1,0,22,0),(42,2,7,1,2,22,1),(7,2,42,2,1,1031,1),(42,2,7,2,1,667,1)]]

def d0_48 : PL :=
  [(44,2,7,492),(45,2,7,427),(46,2,7,373),(48,2,7,290),(49,2,7,258),(50,2,7,230),(52,2,7,186),(54,2,7,153),
   (56,2,7,128),(57,2,7,118),(58,2,7,108),(60,2,7,93),(61,2,7,86),(62,2,7,80),(64,2,7,70),(66,2,7,62),(68,2,7,55),
   (70,2,7,49),(72,2,7,44),(73,2,7,42),(74,2,7,40),(76,2,7,36),(78,2,7,33),(80,2,7,30),(81,2,7,29),(82,2,7,28),
   (84,2,7,26),(85,2,7,25),(86,2,7,24),(88,2,7,22),(90,2,7,21),(92,2,7,20),(93,2,7,19),(94,2,7,18),(96,2,7,17),
   (100,2,7,15),(102,2,7,15),(105,2,7,14),(106,2,7,13),(108,2,7,13),(110,2,7,12),(112,2,7,12),(114,2,7,11),
   (117,2,7,10),(118,2,7,10),(120,2,7,10),(121,2,7,10),(122,2,7,9),(124,2,7,9),(126,2,7,9),(128,2,7,9),
   (130,2,7,8),(132,2,7,8),(133,2,7,8),(136,2,7,7),(138,2,7,7),(140,2,7,7),(141,2,7,7),(142,2,7,7),(144,2,7,7),
   (145,2,7,7),(148,2,7,6),(150,2,7,6),(154,2,7,6),(156,2,7,6),(157,2,7,6),(158,2,7,6),(160,2,7,5),(162,2,7,5),
   (165,2,7,5),(166,2,7,5),(168,2,7,5),(172,2,7,5),(176,2,7,5),(177,2,7,5),(178,2,7,5),(180,2,7,4),(182,2,7,4),
   (184,2,7,4),(186,2,7,4),(190,2,7,4),(192,2,7,4),(196,2,7,4),(198,2,7,4),(200,2,7,4),(202,2,7,4),(204,2,7,4),
   (208,2,7,4),(210,2,7,4),(212,2,7,3),(214,2,7,3),(216,2,7,3),(218,2,7,3),(220,2,7,3),(222,2,7,3),(226,2,7,3),
   (228,2,7,3),(232,2,7,3),(234,2,7,3),(236,2,7,3),(238,2,7,3),(240,2,7,3),(246,2,7,3),(248,2,7,3),(250,2,7,3),
   (252,2,7,3),(256,2,7,3),(258,2,7,3),(262,2,7,3),(264,2,7,3),(266,2,7,3),(268,2,7,3),(7,2,270,16)]

def d0_49 : HL :=
  [[(2,8,8,1,2,242,1),(2,8,8,2,1,242,1),(8,2,8,1,2,242,1),(8,2,8,2,1,242,1)],
   [(2,8,9,1,2,269,1),(2,8,9,2,1,269,1),(8,2,9,1,2,269,1),(9,2,8,1,2,269,1),(8,2,9,2,1,269,1),(9,2,8,2,1,269,1)],
   [(2,8,10,1,2,296,1),(2,8,10,2,1,296,1),(8,2,10,1,2,296,1),(10,2,8,1,2,296,1),(8,2,10,2,1,296,1),(10,2,8,2,1,296,1)],
   [(2,8,11,1,2,323,1),(2,8,11,2,1,323,1),(8,2,11,1,2,323,1),(11,2,8,1,2,323,1),(8,2,11,2,1,323,1),(11,2,8,2,1,323,1)]]

def d0_50 : HL :=
  [[(2,8,12,1,2,350,1),(2,8,12,2,1,350,1),(8,2,12,1,2,350,1),(12,2,8,1,2,350,1),(8,2,12,2,1,350,1),(12,2,8,2,1,350,1)],
   [(2,8,13,1,2,377,1),(2,8,13,2,1,377,1),(8,2,13,1,2,377,1),(13,2,8,1,2,377,1),(8,2,13,2,1,377,1),(13,2,8,2,1,377,1)],
   [(2,8,14,1,2,404,1),(2,8,14,2,1,404,1),(8,2,14,1,2,404,1),(14,2,8,1,2,404,1),(8,2,14,2,1,404,1),(14,2,8,2,1,404,1)],
   [(2,8,15,1,2,431,1),(2,8,15,2,1,431,1),(8,2,15,1,2,431,1),(15,2,8,1,2,431,1),(8,2,15,2,1,431,1),(15,2,8,2,1,431,1)]]

def d0_51 : HL :=
  [[(2,8,16,1,2,458,1),(2,8,16,2,1,458,1),(8,2,16,1,2,458,1),(16,2,8,1,2,458,1),(8,2,16,2,1,458,1),(16,2,8,2,1,458,1)],
   [(17,2,8,0,1,673,0),(17,2,8,0,2,673,0),(8,2,17,1,2,485,1),(17,2,8,1,2,485,1),(8,2,17,2,1,485,1),(17,2,8,2,1,485,1)],
   [(18,2,8,0,1,411,0),(18,2,8,0,2,411,0),(8,2,18,1,2,512,1),(18,2,8,1,2,512,1),(8,2,18,2,1,512,1),(18,2,8,2,1,512,1)],
   [(19,2,8,0,1,270,0),(19,2,8,0,2,270,0),(8,2,19,1,2,539,1),(19,2,8,1,2,539,1),(8,2,19,2,1,539,1),(19,2,8,2,1,539,1)]]

def d0_52 : HL :=
  [[(20,2,8,0,1,188,0),(20,2,8,0,2,188,0),(8,2,20,1,2,566,1),(20,2,8,1,2,566,1),(8,2,20,2,1,566,1),(20,2,8,2,1,566,1)],
   [(21,2,8,0,1,137,0),(21,2,8,0,2,137,0),(21,2,8,1,0,1011,0),(21,2,8,1,2,593,1),(8,2,21,2,1,593,1),(21,2,8,2,1,593,1)],
   [(22,2,8,0,1,104,0),(22,2,8,0,2,104,0),(8,2,22,1,2,620,1),(22,2,8,1,2,620,1),(8,2,22,2,1,620,1),(22,2,8,2,1,620,1)],
   [(24,2,8,0,1,65,0),(24,2,8,0,2,65,0),(24,2,8,1,0,355,0),(24,2,8,1,2,355,1),(8,2,24,2,1,674,1),(24,2,8,2,1,674,1)]]

def d0_53 : HL :=
  [[(25,2,8,0,1,53,0),(25,2,8,0,2,53,0),(25,2,8,1,0,268,0),(25,2,8,1,2,268,1),(8,2,25,2,1,701,1),(25,2,8,2,1,701,1)],
   [(26,2,8,0,1,44,0),(26,2,8,0,2,44,0),(26,2,8,1,0,209,0),(26,2,8,1,2,209,1),(8,2,26,2,1,728,1),(26,2,8,2,1,728,1)],
   [(28,2,8,0,1,32,0),(28,2,8,0,2,32,0),(28,2,8,1,0,135,0),(28,2,8,1,2,135,1),(8,2,28,2,1,782,1),(28,2,8,2,1,782,1)],
   [(30,2,8,0,1,25,0),(30,2,8,0,2,25,0),(30,2,8,1,0,93,0),(30,2,8,1,2,93,1),(8,2,30,2,1,836,1),(30,2,8,2,1,836,1)]]

def d0_54 : HL :=
  [[(31,2,8,0,1,22,0),(31,2,8,0,2,22,0),(31,2,8,1,0,79,0),(31,2,8,1,2,79,1),(8,2,31,2,1,863,1),(31,2,8,2,1,863,1)],
   [(32,2,8,0,1,20,0),(32,2,8,0,2,20,0),(32,2,8,1,0,68,0),(32,2,8,1,2,68,1),(8,2,32,2,1,890,1),(32,2,8,2,1,890,1)],
   [(33,2,8,0,1,18,0),(33,2,8,0,2,18,0),(33,2,8,1,0,59,0),(33,2,8,1,2,59,1),(8,2,33,2,1,917,1),(33,2,8,2,1,917,1)],
   [(34,2,8,0,1,16,0),(34,2,8,0,2,16,0),(34,2,8,1,0,52,0),(34,2,8,1,2,52,1),(8,2,34,2,1,944,1),(34,2,8,2,1,944,1)]]

def d0_55 : HL :=
  [[(36,2,8,0,1,14,0),(36,2,8,0,2,14,0),(36,2,8,1,0,41,0),(36,2,8,1,2,41,1),(8,2,36,2,1,998,1),(36,2,8,2,1,998,1)],
   [(37,2,8,0,1,13,0),(37,2,8,0,2,13,0),(37,2,8,1,0,37,0),(37,2,8,1,2,37,1),(37,2,8,2,0,1859,0),(37,2,8,2,1,1025,1)],
   [(38,2,8,0,1,12,0),(38,2,8,0,2,12,0),(38,2,8,1,0,33,0),(38,2,8,1,2,33,1),(8,2,38,2,1,1052,1),(38,2,8,2,1,1052,1)],
   [(40,2,8,0,1,10,0),(40,2,8,0,2,10,0),(40,2,8,1,0,27,0),(40,2,8,1,2,27,1),(40,2,8,2,0,1025,0),(40,2,8,2,1,1025,1)]]

def d0_56 : HL :=
  [[(42,2,8,0,1,9,0),(42,2,8,0,2,9,0),(42,2,8,1,0,23,0),(42,2,8,1,2,23,1),(42,2,8,2,0,727,0),(42,2,8,2,1,727,1)]]

def d0_57 : PL :=
  [(44,2,8,533),(45,2,8,462),(46,2,8,403),(48,2,8,312),(49,2,8,277),(50,2,8,247),(52,2,8,199),(54,2,8,164),
   (56,2,8,136),(57,2,8,125),(58,2,8,115),(60,2,8,98),(61,2,8,91),(62,2,8,85),(64,2,8,74),(66,2,8,65),(68,2,8,58),
   (70,2,8,51),(72,2,8,46),(73,2,8,44),(74,2,8,42),(76,2,8,38),(78,2,8,35),(80,2,8,32),(81,2,8,30),(82,2,8,29),
   (84,2,8,27),(85,2,8,26),(86,2,8,25),(88,2,8,23),(90,2,8,22),(92,2,8,20),(93,2,8,20),(94,2,8,19),(96,2,8,18),
   (100,2,8,16),(102,2,8,15),(105,2,8,14),(106,2,8,14),(108,2,8,13),(110,2,8,12),(112,2,8,12),(114,2,8,11),
   (117,2,8,11),(118,2,8,11),(120,2,8,10),(121,2,8,10),(122,2,8,10),(124,2,8,9),(126,2,8,9),(128,2,8,9),
   (130,2,8,8),(132,2,8,8),(133,2,8,8),(136,2,8,8),(138,2,8,7),(140,2,8,7),(141,2,8,7),(142,2,8,7),(144,2,8,7),
   (145,2,8,7),(148,2,8,6),(150,2,8,6),(154,2,8,6),(156,2,8,6),(157,2,8,6),(158,2,8,6),(160,2,8,6),(162,2,8,5),
   (165,2,8,5),(166,2,8,5),(168,2,8,5),(172,2,8,5),(176,2,8,5),(177,2,8,5),(178,2,8,5),(180,2,8,5),(182,2,8,4),
   (184,2,8,4),(186,2,8,4),(190,2,8,4),(192,2,8,4),(196,2,8,4),(198,2,8,4),(200,2,8,4),(202,2,8,4),(204,2,8,4),
   (208,2,8,4),(210,2,8,4),(212,2,8,4),(214,2,8,3),(216,2,8,3),(218,2,8,3),(220,2,8,3),(222,2,8,3),(226,2,8,3),
   (228,2,8,3),(232,2,8,3),(234,2,8,3),(236,2,8,3),(238,2,8,3),(240,2,8,3),(246,2,8,3),(248,2,8,3),(250,2,8,3),
   (252,2,8,3),(256,2,8,3),(258,2,8,3),(262,2,8,3),(264,2,8,3),(266,2,8,3),(268,2,8,3),(270,2,8,3)]

def d0_58 : HL :=
  [[(2,9,9,1,2,299,1),(2,9,9,2,1,299,1),(9,2,9,1,2,299,1),(9,2,9,2,1,299,1)],
   [(2,9,10,1,2,329,1),(2,9,10,2,1,329,1),(9,2,10,1,2,329,1),(10,2,9,1,2,329,1),(9,2,10,2,1,329,1),(10,2,9,2,1,329,1)],
   [(2,9,11,1,2,359,1),(2,9,11,2,1,359,1),(9,2,11,1,2,359,1),(11,2,9,1,2,359,1),(9,2,11,2,1,359,1),(11,2,9,2,1,359,1)],
   [(2,9,12,1,2,389,1),(2,9,12,2,1,389,1),(9,2,12,1,2,389,1),(12,2,9,1,2,389,1),(9,2,12,2,1,389,1),(12,2,9,2,1,389,1)]]

def d0_59 : HL :=
  [[(2,9,13,1,2,419,1),(2,9,13,2,1,419,1),(9,2,13,1,2,419,1),(13,2,9,1,2,419,1),(9,2,13,2,1,419,1),(13,2,9,2,1,419,1)],
   [(2,9,14,1,2,449,1),(2,9,14,2,1,449,1),(9,2,14,1,2,449,1),(14,2,9,1,2,449,1),(9,2,14,2,1,449,1),(14,2,9,2,1,449,1)],
   [(2,9,15,1,2,479,1),(2,9,15,2,1,479,1),(9,2,15,1,2,479,1),(15,2,9,1,2,479,1),(9,2,15,2,1,479,1),(15,2,9,2,1,479,1)],
   [(2,9,16,1,2,509,1),(2,9,16,2,1,509,1),(9,2,16,1,2,509,1),(16,2,9,1,2,509,1),(9,2,16,2,1,509,1),(16,2,9,2,1,509,1)]]

def d0_60 : HL :=
  [[(17,2,9,0,1,588,0),(17,2,9,0,2,588,0),(9,2,17,1,2,539,1),(17,2,9,1,2,539,1),(9,2,17,2,1,539,1),(17,2,9,2,1,539,1)],
   [(18,2,9,0,1,363,0),(18,2,9,0,2,363,0),(9,2,18,1,2,569,1),(18,2,9,1,2,569,1),(9,2,18,2,1,569,1),(18,2,9,2,1,569,1)],
   [(19,2,9,0,1,241,0),(19,2,9,0,2,241,0),(9,2,19,1,2,599,1),(19,2,9,1,2,599,1),(9,2,19,2,1,599,1),(19,2,9,2,1,599,1)],
   [(20,2,9,0,1,169,0),(20,2,9,0,2,169,0),(9,2,20,1,2,629,1),(20,2,9,1,2,629,1),(9,2,20,2,1,629,1),(20,2,9,2,1,629,1)]]

def d0_61 : HL :=
  [[(21,2,9,0,1,124,0),(21,2,9,0,2,124,0),(9,2,21,1,2,659,1),(21,2,9,1,2,659,1),(9,2,21,2,1,659,1),(21,2,9,2,1,659,1)],
   [(22,2,9,0,1,94,0),(22,2,9,0,2,94,0),(9,2,22,1,2,689,1),(22,2,9,1,2,640,1),(9,2,22,2,1,689,1),(22,2,9,2,1,689,1)],
   [(24,2,9,0,1,60,0),(24,2,9,0,2,60,0),(9,2,24,1,2,749,1),(24,2,9,1,2,334,1),(9,2,24,2,1,749,1),(24,2,9,2,1,749,1)],
   [(25,2,9,0,1,49,0),(25,2,9,0,2,49,0),(25,2,9,1,0,254,0),(25,2,9,1,2,254,1),(9,2,25,2,1,779,1),(25,2,9,2,1,779,1)]]

def d0_62 : HL :=
  [[(26,2,9,0,1,41,0),(26,2,9,0,2,41,0),(26,2,9,1,0,198,0),(26,2,9,1,2,198,1),(9,2,26,2,1,809,1),(26,2,9,2,1,809,1)],
   [(27,2,9,0,1,35,0),(27,2,9,0,2,35,0),(27,2,9,1,0,158,0),(27,2,9,1,2,158,1),(9,2,27,2,1,839,1),(27,2,9,2,1,839,1)],
   [(28,2,9,0,1,30,0),(28,2,9,0,2,30,0),(28,2,9,1,0,128,0),(28,2,9,1,2,128,1),(9,2,28,2,1,869,1),(28,2,9,2,1,869,1)],
   [(30,2,9,0,1,23,0),(30,2,9,0,2,23,0),(30,2,9,1,0,89,0),(30,2,9,1,2,89,1),(9,2,30,2,1,929,1),(30,2,9,2,1,929,1)]]

def d0_63 : HL :=
  [[(31,2,9,0,1,21,0),(31,2,9,0,2,21,0),(31,2,9,1,0,76,0),(31,2,9,1,2,76,1),(9,2,31,2,1,959,1),(31,2,9,2,1,959,1)],
   [(32,2,9,0,1,19,0),(32,2,9,0,2,19,0),(32,2,9,1,0,65,0),(32,2,9,1,2,65,1),(9,2,32,2,1,989,1),(32,2,9,2,1,989,1)],
   [(33,2,9,0,1,17,0),(33,2,9,0,2,17,0),(33,2,9,1,0,57,0),(33,2,9,1,2,57,1),(9,2,33,2,1,1019,1),(33,2,9,2,1,1019,1)],
   [(34,2,9,0,1,15,0),(34,2,9,0,2,15,0),(34,2,9,1,0,50,0),(34,2,9,1,2,50,1),(9,2,34,2,1,1049,1),(34,2,9,2,1,1049,1)]]

def d0_64 : HL :=
  [[(36,2,9,0,1,13,0),(36,2,9,0,2,13,0),(36,2,9,1,0,39,0),(36,2,9,1,2,39,1),(9,2,36,2,1,1109,1),(36,2,9,2,1,1109,1)],
   [(37,2,9,0,1,12,0),(37,2,9,0,2,12,0),(37,2,9,1,0,35,0),(37,2,9,1,2,35,1),(9,2,37,2,1,1139,1),(37,2,9,2,1,1139,1)],
   [(38,2,9,0,1,11,0),(38,2,9,0,2,11,0),(38,2,9,1,0,32,0),(38,2,9,1,2,32,1),(9,2,38,2,1,1169,1),(38,2,9,2,1,1169,1)],
   [(40,2,9,0,1,10,0),(40,2,9,0,2,10,0),(40,2,9,1,0,27,0),(40,2,9,1,2,27,1),(9,2,40,2,1,1229,1),(40,2,9,2,1,1045,1)]]

def d0_65 : HL :=
  [[(42,2,9,0,1,9,0),(42,2,9,0,2,9,0),(42,2,9,1,0,22,0),(42,2,9,1,2,22,1),(9,2,42,2,1,1289,1),(42,2,9,2,1,740,1)]]

def d0_66 : PL :=
  [(44,2,9,542),(45,2,9,469),(46,2,9,409),(48,2,9,317),(49,2,9,281),(50,2,9,251),(52,2,9,202),(54,2,9,166),
   (56,2,9,138),(57,2,9,127),(58,2,9,117),(60,2,9,100),(61,2,9,92),(62,2,9,86),(64,2,9,75),(66,2,9,66),
   (68,2,9,58),(70,2,9,52),(72,2,9,47),(73,2,9,44),(74,2,9,42),(76,2,9,38),(78,2,9,35),(80,2,9,32),(81,2,9,31),
   (82,2,9,29),(84,2,9,27),(85,2,9,26),(86,2,9,25),(88,2,9,23),(90,2,9,22),(92,2,9,20),(93,2,9,20),(94,2,9,19),
   (96,2,9,18),(100,2,9,16),(102,2,9,15),(105,2,9,14),(106,2,9,14),(108,2,9,13),(110,2,9,13),(112,2,9,12),
   (114,2,9,11),(117,2,9,11),(118,2,9,11),(120,2,9,10),(121,2,9,10),(122,2,9,10),(124,2,9,9),(126,2,9,9),
   (128,2,9,9),(130,2,9,8),(132,2,9,8),(133,2,9,8),(136,2,9,8),(138,2,9,7),(140,2,9,7),(141,2,9,7),(142,2,9,7),
   (144,2,9,7),(145,2,9,7),(148,2,9,7),(150,2,9,6),(154,2,9,6),(156,2,9,6),(157,2,9,6),(158,2,9,6),(160,2,9,6),
   (162,2,9,5),(165,2,9,5),(166,2,9,5),(168,2,9,5),(172,2,9,5),(176,2,9,5),(177,2,9,5),(178,2,9,5),(180,2,9,5),
   (182,2,9,4),(184,2,9,4),(186,2,9,4),(190,2,9,4),(192,2,9,4),(196,2,9,4),(198,2,9,4),(200,2,9,4),(202,2,9,4),
   (204,2,9,4),(208,2,9,4),(210,2,9,4),(212,2,9,4),(214,2,9,3),(216,2,9,3),(218,2,9,3),(220,2,9,3),(222,2,9,3),
   (226,2,9,3),(228,2,9,3),(232,2,9,3),(234,2,9,3),(236,2,9,3),(238,2,9,3),(240,2,9,3),(246,2,9,3),(248,2,9,3),
   (250,2,9,3),(252,2,9,3),(256,2,9,3),(258,2,9,3),(262,2,9,3),(264,2,9,3),(266,2,9,3),(268,2,9,3),(270,2,9,3)]

def d0_67 : HL :=
  [[(2,10,10,1,2,362,1),(2,10,10,2,1,362,1),(10,2,10,1,2,362,1),(10,2,10,2,1,362,1)],
   [(2,10,11,1,2,395,1),(2,10,11,2,1,395,1),(10,2,11,1,2,395,1),(11,2,10,1,2,395,1),(10,2,11,2,1,395,1),(11,2,10,2,1,395,1)],
   [(2,10,12,1,2,428,1),(2,10,12,2,1,428,1),(10,2,12,1,2,428,1),(12,2,10,1,2,428,1),(10,2,12,2,1,428,1),(12,2,10,2,1,428,1)],
   [(2,10,13,1,2,461,1),(2,10,13,2,1,461,1),(10,2,13,1,2,461,1),(13,2,10,1,2,461,1),(10,2,13,2,1,461,1),(13,2,10,2,1,461,1)]]

def d0_68 : HL :=
  [[(2,10,14,1,2,494,1),(2,10,14,2,1,494,1),(10,2,14,1,2,494,1),(14,2,10,1,2,494,1),(10,2,14,2,1,494,1),(14,2,10,2,1,494,1)],
   [(2,10,15,1,2,527,1),(2,10,15,2,1,527,1),(10,2,15,1,2,527,1),(15,2,10,1,2,527,1),(10,2,15,2,1,527,1),(15,2,10,2,1,527,1)],
   [(2,10,16,1,2,560,1),(2,10,16,2,1,560,1),(10,2,16,1,2,560,1),(16,2,10,1,2,560,1),(10,2,16,2,1,560,1),(16,2,10,2,1,560,1)],
   [(17,2,10,0,1,673,0),(17,2,10,0,2,673,0),(10,2,17,1,2,593,1),(17,2,10,1,2,593,1),(10,2,17,2,1,593,1),(17,2,10,2,1,593,1)]]

def d0_69 : HL :=
  [[(18,2,10,0,1,411,0),(18,2,10,0,2,411,0),(10,2,18,1,2,626,1),(18,2,10,1,2,626,1),(10,2,18,2,1,626,1),(18,2,10,2,1,626,1)],
   [(19,2,10,0,1,270,0),(19,2,10,0,2,270,0),(10,2,19,1,2,659,1),(19,2,10,1,2,659,1),(10,2,19,2,1,659,1),(19,2,10,2,1,659,1)],
   [(20,2,10,0,1,188,0),(20,2,10,0,2,188,0),(10,2,20,1,2,692,1),(20,2,10,1,2,692,1),(10,2,20,2,1,692,1),(20,2,10,2,1,692,1)],
   [(21,2,10,0,1,137,0),(21,2,10,0,2,137,0),(21,2,10,1,0,1067,0),(21,2,10,1,2,725,1),(10,2,21,2,1,725,1),(21,2,10,2,1,725,1)]]

def d0_70 : HL :=
  [[(22,2,10,0,1,104,0),(22,2,10,0,2,104,0),(22,2,10,1,0,719,0),(22,2,10,1,2,719,1),(10,2,22,2,1,758,1),(22,2,10,2,1,758,1)],
   [(24,2,10,0,1,65,0),(24,2,10,0,2,65,0),(24,2,10,1,0,371,0),(24,2,10,1,2,371,1),(10,2,24,2,1,824,1),(24,2,10,2,1,824,1)],
   [(25,2,10,0,1,53,0),(25,2,10,0,2,53,0),(25,2,10,1,0,280,0),(25,2,10,1,2,280,1),(10,2,25,2,1,857,1),(25,2,10,2,1,857,1)],
   [(26,2,10,0,1,44,0),(26,2,10,0,2,44,0),(26,2,10,1,0,217,0),(26,2,10,1,2,217,1),(10,2,26,2,1,890,1),(26,2,10,2,1,890,1)]]

def d0_71 : HL :=
  [[(27,2,10,0,1,38,0),(27,2,10,0,2,38,0),(27,2,10,1,0,172,0),(27,2,10,1,2,172,1),(10,2,27,2,1,923,1),(27,2,10,2,1,923,1)],
   [(28,2,10,0,1,32,0),(28,2,10,0,2,32,0),(28,2,10,1,0,140,0),(28,2,10,1,2,140,1),(10,2,28,2,1,956,1),(28,2,10,2,1,956,1)],
   [(30,2,10,0,1,25,0),(30,2,10,0,2,25,0),(30,2,10,1,0,96,0),(30,2,10,1,2,96,1),(10,2,30,2,1,1022,1),(30,2,10,2,1,1022,1)],
   [(31,2,10,0,1,22,0),(31,2,10,0,2,22,0),(31,2,10,1,0,82,0),(31,2,10,1,2,82,1),(10,2,31,2,1,1055,1),(31,2,10,2,1,1055,1)]]

def d0_72 : HL :=
  [[(32,2,10,0,1,20,0),(32,2,10,0,2,20,0),(32,2,10,1,0,70,0),(32,2,10,1,2,70,1),(10,2,32,2,1,1088,1),(32,2,10,2,1,1088,1)],
   [(33,2,10,0,1,18,0),(33,2,10,0,2,18,0),(33,2,10,1,0,61,0),(33,2,10,1,2,61,1),(10,2,33,2,1,1121,1),(33,2,10,2,1,1121,1)],
   [(34,2,10,0,1,16,0),(34,2,10,0,2,16,0),(34,2,10,1,0,53,0),(34,2,10,1,2,53,1),(10,2,34,2,1,1154,1),(34,2,10,2,1,1154,1)],
   [(36,2,10,0,1,14,0),(36,2,10,0,2,14,0),(36,2,10,1,0,42,0),(36,2,10,1,2,42,1),(10,2,36,2,1,1220,1),(36,2,10,2,1,1220,1)]]

def d0_73 : HL :=
  [[(37,2,10,0,1,13,0),(37,2,10,0,2,13,0),(37,2,10,1,0,38,0),(37,2,10,1,2,38,1),(37,2,10,2,0,2117,0),(37,2,10,2,1,1253,1)],
   [(38,2,10,0,1,12,0),(38,2,10,0,2,12,0),(38,2,10,1,0,34,0),(38,2,10,1,2,34,1),(10,2,38,2,1,1286,1),(38,2,10,2,1,1286,1)],
   [(40,2,10,0,1,10,0),(40,2,10,0,2,10,0),(40,2,10,1,0,28,0),(40,2,10,1,2,28,1),(40,2,10,2,0,1154,0),(40,2,10,2,1,1154,1)],
   [(42,2,10,0,1,9,0),(42,2,10,0,2,9,0),(42,2,10,1,0,24,0),(42,2,10,1,2,24,1),(42,2,10,2,0,813,0),(42,2,10,2,1,813,1)]]

def d0_74 : HL :=
  [[(44,2,10,0,1,8,0),(44,2,10,0,2,8,0),(44,2,10,1,0,20,0),(44,2,10,1,2,20,1),(44,2,10,2,0,593,0),(44,2,10,2,1,593,1)]]

def d0_75 : PL :=
  [(45,2,10,512),(46,2,10,445),(48,2,10,343),(49,2,10,304),(50,2,10,271),(52,2,10,218),(54,2,10,178),
   (56,2,10,148),(57,2,10,135),(58,2,10,124),(60,2,10,106),(61,2,10,98),(62,2,10,91),(64,2,10,79),(66,2,10,70),
   (68,2,10,62),(70,2,10,55),(72,2,10,49),(73,2,10,47),(74,2,10,44),(76,2,10,40),(78,2,10,37),(80,2,10,33),
   (81,2,10,32),(82,2,10,31),(84,2,10,28),(85,2,10,27),(86,2,10,26),(88,2,10,24),(90,2,10,23),(92,2,10,21),
   (93,2,10,21),(94,2,10,20),(96,2,10,19),(100,2,10,17),(102,2,10,16),(105,2,10,15),(106,2,10,14),(108,2,10,14),
   (110,2,10,13),(112,2,10,12),(114,2,10,12),(117,2,10,11),(118,2,10,11),(120,2,10,10),(121,2,10,10),
   (122,2,10,10),(124,2,10,10),(126,2,10,9),(128,2,10,9),(130,2,10,9),(132,2,10,8),(133,2,10,8),(136,2,10,8),
   (138,2,10,8),(140,2,10,7),(141,2,10,7),(142,2,10,7),(144,2,10,7),(145,2,10,7),(148,2,10,7),(150,2,10,6),
   (154,2,10,6),(156,2,10,6),(157,2,10,6),(158,2,10,6),(160,2,10,6),(162,2,10,6),(165,2,10,5),(166,2,10,5),
   (168,2,10,5),(172,2,10,5),(176,2,10,5),(177,2,10,5),(178,2,10,5),(180,2,10,5),(182,2,10,5),(184,2,10,4),
   (186,2,10,4),(190,2,10,4),(192,2,10,4),(196,2,10,4),(198,2,10,4),(200,2,10,4),(202,2,10,4),(204,2,10,4),
   (208,2,10,4),(210,2,10,4),(212,2,10,4),(214,2,10,4),(216,2,10,4),(218,2,10,3),(220,2,10,3),(222,2,10,3),
   (226,2,10,3),(228,2,10,3),(232,2,10,3),(234,2,10,3),(236,2,10,3),(238,2,10,3),(240,2,10,3),(246,2,10,3),
   (248,2,10,3),(250,2,10,3),(252,2,10,3),(256,2,10,3),(258,2,10,3),(262,2,10,3),(264,2,10,3),(266,2,10,3),
   (268,2,10,3),(270,2,10,3),(276,2,10,3)]

def d0_76 : HL :=
  [[(2,11,11,1,2,431,1),(2,11,11,2,1,431,1),(11,2,11,1,2,431,1),(11,2,11,2,1,431,1)],
   [(2,11,12,1,2,467,1),(2,11,12,2,1,467,1),(11,2,12,1,2,467,1),(12,2,11,1,2,467,1),(11,2,12,2,1,467,1),(12,2,11,2,1,467,1)],
   [(2,11,13,1,2,503,1),(2,11,13,2,1,503,1),(11,2,13,1,2,503,1),(13,2,11,1,2,503,1),(11,2,13,2,1,503,1),(13,2,11,2,1,503,1)],
   [(2,11,14,1,2,539,1),(2,11,14,2,1,539,1),(11,2,14,1,2,539,1),(14,2,11,1,2,539,1),(11,2,14,2,1,539,1),(14,2,11,2,1,539,1)]]

def d0_77 : HL :=
  [[(2,11,15,1,2,575,1),(2,11,15,2,1,575,1),(11,2,15,1,2,575,1),(15,2,11,1,2,575,1),(11,2,15,2,1,575,1),(15,2,11,2,1,575,1)],
   [(2,11,16,1,2,611,1),(2,11,16,2,1,611,1),(11,2,16,1,2,611,1),(16,2,11,1,2,611,1),(11,2,16,2,1,611,1),(16,2,11,2,1,611,1)],
   [(17,2,11,0,1,527,0),(17,2,11,0,2,527,0),(11,2,17,1,2,647,1),(17,2,11,1,2,647,1),(11,2,17,2,1,647,1),(17,2,11,2,1,647,1)],
   [(18,2,11,0,1,328,0),(18,2,11,0,2,328,0),(11,2,18,1,2,683,1),(18,2,11,1,2,683,1),(11,2,18,2,1,683,1),(18,2,11,2,1,683,1)]]

def d0_78 : HL :=
  [[(19,2,11,0,1,219,0),(19,2,11,0,2,219,0),(11,2,19,1,2,719,1),(19,2,11,1,2,719,1),(11,2,19,2,1,719,1),(19,2,11,2,1,719,1)],
   [(20,2,11,0,1,155,0),(20,2,11,0,2,155,0),(11,2,20,1,2,755,1),(20,2,11,1,2,755,1),(11,2,20,2,1,755,1),(20,2,11,2,1,755,1)],
   [(21,2,11,0,1,114,0),(21,2,11,0,2,114,0),(11,2,21,1,2,791,1),(21,2,11,1,2,791,1),(11,2,21,2,1,791,1),(21,2,11,2,1,791,1)],
   [(22,2,11,0,1,88,0),(22,2,11,0,2,88,0),(11,2,22,1,2,827,1),(22,2,11,1,2,621,1),(11,2,22,2,1,827,1),(22,2,11,2,1,827,1)]]

def d0_79 : HL :=
  [[(24,2,11,0,1,56,0),(24,2,11,0,2,56,0),(24,2,11,1,0,325,0),(24,2,11,1,2,325,1),(11,2,24,2,1,899,1),(24,2,11,2,1,899,1)],
   [(25,2,11,0,1,46,0),(25,2,11,0,2,46,0),(25,2,11,1,0,247,0),(25,2,11,1,2,247,1),(11,2,25,2,1,935,1),(25,2,11,2,1,935,1)],
   [(26,2,11,0,1,39,0),(26,2,11,0,2,39,0),(26,2,11,1,0,193,0),(26,2,11,1,2,193,1),(11,2,26,2,1,971,1),(26,2,11,2,1,971,1)],
   [(27,2,11,0,1,33,0),(27,2,11,0,2,33,0),(27,2,11,1,0,154,0),(27,2,11,1,2,154,1),(11,2,27,2,1,1007,1),(27,2,11,2,1,1007,1)]]

def d0_80 : HL :=
  [[(28,2,11,0,1,29,0),(28,2,11,0,2,29,0),(28,2,11,1,0,125,0),(28,2,11,1,2,125,1),(11,2,28,2,1,1043,1),(28,2,11,2,1,1043,1)],
   [(30,2,11,0,1,22,0),(30,2,11,0,2,22,0),(30,2,11,1,0,87,0),(30,2,11,1,2,87,1),(11,2,30,2,1,1115,1),(30,2,11,2,1,1115,1)],
   [(31,2,11,0,1,20,0),(31,2,11,0,2,20,0),(31,2,11,1,0,74,0),(31,2,11,1,2,74,1),(11,2,31,2,1,1151,1),(31,2,11,2,1,1151,1)],
   [(32,2,11,0,1,18,0),(32,2,11,0,2,18,0),(32,2,11,1,0,64,0),(32,2,11,1,2,64,1),(11,2,32,2,1,1187,1),(32,2,11,2,1,1187,1)]]

def d0_81 : HL :=
  [[(33,2,11,0,1,16,0),(33,2,11,0,2,16,0),(33,2,11,1,0,56,0),(33,2,11,1,2,56,1),(11,2,33,2,1,1223,1),(33,2,11,2,1,1223,1)],
   [(34,2,11,0,1,15,0),(34,2,11,0,2,15,0),(34,2,11,1,0,49,0),(34,2,11,1,2,49,1),(11,2,34,2,1,1259,1),(34,2,11,2,1,1259,1)],
   [(36,2,11,0,1,12,0),(36,2,11,0,2,12,0),(36,2,11,1,0,39,0),(36,2,11,1,2,39,1),(11,2,36,2,1,1331,1),(36,2,11,2,1,1331,1)],
   [(37,2,11,0,1,12,0),(37,2,11,0,2,12,0),(37,2,11,1,0,35,0),(37,2,11,1,2,35,1),(11,2,37,2,1,1367,1),(37,2,11,2,1,1367,1)]]

def d0_82 : HL :=
  [[(38,2,11,0,1,11,0),(38,2,11,0,2,11,0),(38,2,11,1,0,31,0),(38,2,11,1,2,31,1),(11,2,38,2,1,1403,1),(38,2,11,2,1,1403,1)],
   [(40,2,11,0,1,9,0),(40,2,11,0,2,9,0),(40,2,11,1,0,26,0),(40,2,11,1,2,26,1),(11,2,40,2,1,1475,1),(40,2,11,2,1,1122,1)],
   [(42,2,11,0,1,8,0),(42,2,11,0,2,8,0),(42,2,11,1,0,22,0),(42,2,11,1,2,22,1),(11,2,42,2,1,1547,1),(42,2,11,2,1,791,1)],
   [(44,2,11,0,1,8,0),(44,2,11,0,2,8,0),(44,2,11,1,0,19,0),(44,2,11,1,2,19,1),(44,2,11,2,0,578,0),(44,2,11,2,1,578,1)]]

def d0_83 : PL :=
  [(45,2,11,499),(46,2,11,435),(48,2,11,336),(49,2,11,297),(50,2,11,265),(52,2,11,213),(54,2,11,174),
   (56,2,11,145),(57,2,11,133),(58,2,11,122),(60,2,11,104),(61,2,11,97),(62,2,11,90),(64,2,11,78),(66,2,11,68),
   (68,2,11,61),(70,2,11,54),(72,2,11,48),(73,2,11,46),(74,2,11,44),(76,2,11,40),(78,2,11,36),(80,2,11,33),
   (81,2,11,32),(82,2,11,30),(84,2,11,28),(85,2,11,27),(86,2,11,26),(88,2,11,24),(90,2,11,23),(92,2,11,21),
   (93,2,11,20),(94,2,11,20),(96,2,11,19),(100,2,11,17),(102,2,11,16),(105,2,11,15),(106,2,11,14),(108,2,11,13),
   (110,2,11,13),(112,2,11,12),(114,2,11,12),(117,2,11,11),(118,2,11,11),(120,2,11,10),(121,2,11,10),
   (122,2,11,10),(124,2,11,10),(126,2,11,9),(128,2,11,9),(130,2,11,9),(132,2,11,8),(133,2,11,8),(136,2,11,8),
   (138,2,11,8),(140,2,11,7),(141,2,11,7),(142,2,11,7),(144,2,11,7),(145,2,11,7),(148,2,11,7),(150,2,11,6),
   (154,2,11,6),(156,2,11,6),(157,2,11,6),(158,2,11,6),(160,2,11,6),(162,2,11,6),(165,2,11,5),(166,2,11,5),
   (168,2,11,5),(172,2,11,5),(176,2,11,5),(177,2,11,5),(178,2,11,5),(180,2,11,5),(182,2,11,5),(184,2,11,4),
   (186,2,11,4),(190,2,11,4),(192,2,11,4),(196,2,11,4),(198,2,11,4),(200,2,11,4),(202,2,11,4),(204,2,11,4),
   (208,2,11,4),(210,2,11,4),(212,2,11,4),(214,2,11,4),(216,2,11,3),(218,2,11,3),(220,2,11,3),(222,2,11,3),
   (226,2,11,3),(228,2,11,3),(232,2,11,3),(234,2,11,3),(236,2,11,3),(238,2,11,3),(240,2,11,3),(246,2,11,3),
   (248,2,11,3),(250,2,11,3),(252,2,11,3),(256,2,11,3),(258,2,11,3),(262,2,11,3),(264,2,11,3),(266,2,11,3),
   (268,2,11,3),(270,2,11,3),(11,2,276,6)]

def d0_84 : HL :=
  [[(2,12,12,1,2,506,1),(2,12,12,2,1,506,1),(12,2,12,1,2,506,1),(12,2,12,2,1,506,1)],
   [(2,12,13,1,2,545,1),(2,12,13,2,1,545,1),(12,2,13,1,2,545,1),(13,2,12,1,2,545,1),(12,2,13,2,1,545,1),(13,2,12,2,1,545,1)],
   [(2,12,14,1,2,584,1),(2,12,14,2,1,584,1),(12,2,14,1,2,584,1),(14,2,12,1,2,584,1),(12,2,14,2,1,584,1),(14,2,12,2,1,584,1)],
   [(2,12,15,1,2,623,1),(2,12,15,2,1,623,1),(12,2,15,1,2,623,1),(15,2,12,1,2,623,1),(12,2,15,2,1,623,1),(15,2,12,2,1,623,1)]]

def d0_85 : HL :=
  [[(2,12,16,1,2,662,1),(2,12,16,2,1,662,1),(12,2,16,1,2,662,1),(16,2,12,1,2,662,1),(12,2,16,2,1,662,1),(16,2,12,2,1,662,1)],
   [(17,2,12,0,1,652,0),(17,2,12,0,2,652,0),(12,2,17,1,2,701,1),(17,2,12,1,2,701,1),(12,2,17,2,1,701,1),(17,2,12,2,1,701,1)],
   [(18,2,12,0,1,399,0),(18,2,12,0,2,399,0),(12,2,18,1,2,740,1),(18,2,12,1,2,740,1),(12,2,18,2,1,740,1),(18,2,12,2,1,740,1)],
   [(19,2,12,0,1,263,0),(19,2,12,0,2,263,0),(12,2,19,1,2,779,1),(19,2,12,1,2,779,1),(12,2,19,2,1,779,1),(19,2,12,2,1,779,1)]]

def d0_86 : HL :=
  [[(20,2,12,0,1,183,0),(20,2,12,0,2,183,0),(12,2,20,1,2,818,1),(20,2,12,1,2,818,1),(12,2,20,2,1,818,1),(20,2,12,2,1,818,1)],
   [(21,2,12,0,1,134,0),(21,2,12,0,2,134,0),(21,2,12,1,0,1089,0),(21,2,12,1,2,857,1),(12,2,21,2,1,857,1),(21,2,12,2,1,857,1)],
   [(22,2,12,0,1,101,0),(22,2,12,0,2,101,0),(22,2,12,1,0,733,0),(22,2,12,1,2,733,1),(12,2,22,2,1,896,1),(22,2,12,2,1,896,1)],
   [(24,2,12,0,1,64,0),(24,2,12,0,2,64,0),(24,2,12,1,0,377,0),(24,2,12,1,2,377,1),(12,2,24,2,1,974,1),(24,2,12,2,1,974,1)]]

def d0_87 : HL :=
  [[(25,2,12,0,1,52,0),(25,2,12,0,2,52,0),(25,2,12,1,0,285,0),(25,2,12,1,2,285,1),(12,2,25,2,1,1013,1),(25,2,12,2,1,1013,1)],
   [(26,2,12,0,1,44,0),(26,2,12,0,2,44,0),(26,2,12,1,0,221,0),(26,2,12,1,2,221,1),(12,2,26,2,1,1052,1),(26,2,12,2,1,1052,1)],
   [(27,2,12,0,1,37,0),(27,2,12,0,2,37,0),(27,2,12,1,0,175,0),(27,2,12,1,2,175,1),(12,2,27,2,1,1091,1),(27,2,12,2,1,1091,1)],
   [(28,2,12,0,1,32,0),(28,2,12,0,2,32,0),(28,2,12,1,0,142,0),(28,2,12,1,2,142,1),(12,2,28,2,1,1130,1),(28,2,12,2,1,1130,1)]]

def d0_88 : HL :=
  [[(30,2,12,0,1,25,0),(30,2,12,0,2,25,0),(30,2,12,1,0,98,0),(30,2,12,1,2,98,1),(12,2,30,2,1,1208,1),(30,2,12,2,1,1208,1)],
   [(31,2,12,0,1,22,0),(31,2,12,0,2,22,0),(31,2,12,1,0,83,0),(31,2,12,1,2,83,1),(12,2,31,2,1,1247,1),(31,2,12,2,1,1247,1)],
   [(32,2,12,0,1,20,0),(32,2,12,0,2,20,0),(32,2,12,1,0,71,0),(32,2,12,1,2,71,1),(12,2,32,2,1,1286,1),(32,2,12,2,1,1286,1)],
   [(33,2,12,0,1,18,0),(33,2,12,0,2,18,0),(33,2,12,1,0,61,0),(33,2,12,1,2,61,1),(12,2,33,2,1,1325,1),(33,2,12,2,1,1325,1)]]

def d0_89 : HL :=
  [[(34,2,12,0,1,16,0),(34,2,12,0,2,16,0),(34,2,12,1,0,54,0),(34,2,12,1,2,54,1),(12,2,34,2,1,1364,1),(34,2,12,2,1,1364,1)],
   [(36,2,12,0,1,14,0),(36,2,12,0,2,14,0),(36,2,12,1,0,42,0),(36,2,12,1,2,42,1),(12,2,36,2,1,1442,1),(36,2,12,2,1,1442,1)],
   [(37,2,12,0,1,12,0),(37,2,12,0,2,12,0),(37,2,12,1,0,38,0),(37,2,12,1,2,38,1),(37,2,12,2,0,2331,0),(37,2,12,2,1,1481,1)],
   [(38,2,12,0,1,12,0),(38,2,12,0,2,12,0),(38,2,12,1,0,34,0),(38,2,12,1,2,34,1),(12,2,38,2,1,1520,1),(38,2,12,2,1,1520,1)]]

def d0_90 : HL :=
  [[(40,2,12,0,1,10,0),(40,2,12,0,2,10,0),(40,2,12,1,0,28,0),(40,2,12,1,2,28,1),(40,2,12,2,0,1260,0),(40,2,12,2,1,1260,1)],
   [(42,2,12,0,1,9,0),(42,2,12,0,2,9,0),(42,2,12,1,0,24,0),(42,2,12,1,2,24,1),(42,2,12,2,0,883,0),(42,2,12,2,1,883,1)],
   [(44,2,12,0,1,8,0),(44,2,12,0,2,8,0),(44,2,12,1,0,20,0),(44,2,12,1,2,20,1),(44,2,12,2,0,641,0),(44,2,12,2,1,641,1)]]

def d0_91 : PL :=
  [(45,2,12,553),(46,2,12,480),(48,2,12,369),(49,2,12,326),(50,2,12,290),(52,2,12,232),(54,2,12,189),
   (56,2,12,157),(57,2,12,144),(58,2,12,132),(60,2,12,112),(61,2,12,104),(62,2,12,96),(64,2,12,84),(66,2,12,73),
   (68,2,12,65),(70,2,12,57),(72,2,12,51),(73,2,12,49),(74,2,12,46),(76,2,12,42),(78,2,12,38),(80,2,12,35),
   (81,2,12,33),(82,2,12,32),(84,2,12,30),(85,2,12,28),(86,2,12,27),(88,2,12,25),(90,2,12,24),(92,2,12,22),
   (93,2,12,21),(94,2,12,21),(96,2,12,19),(100,2,12,17),(102,2,12,16),(105,2,12,15),(106,2,12,15),(108,2,12,14),
   (110,2,12,13),(112,2,12,13),(114,2,12,12),(117,2,12,11),(118,2,12,11),(120,2,12,11),(121,2,12,11),
   (122,2,12,10),(124,2,12,10),(126,2,12,10),(128,2,12,9),(130,2,12,9),(132,2,12,9),(133,2,12,9),(136,2,12,8),
   (138,2,12,8),(140,2,12,8),(141,2,12,8),(142,2,12,7),(144,2,12,7),(145,2,12,7),(148,2,12,7),(150,2,12,7),
   (154,2,12,6),(156,2,12,6),(157,2,12,6),(158,2,12,6),(160,2,12,6),(162,2,12,6),(165,2,12,6),(166,2,12,5),
   (168,2,12,5),(172,2,12,5),(176,2,12,5),(177,2,12,5),(178,2,12,5),(180,2,12,5),(182,2,12,5),(184,2,12,5),
   (186,2,12,5),(190,2,12,4),(192,2,12,4),(196,2,12,4),(198,2,12,4),(200,2,12,4),(202,2,12,4),(204,2,12,4),
   (208,2,12,4),(210,2,12,4),(212,2,12,4),(214,2,12,4),(216,2,12,4),(218,2,12,4),(220,2,12,3),(222,2,12,3),
   (226,2,12,3),(228,2,12,3),(232,2,12,3),(234,2,12,3),(236,2,12,3),(238,2,12,3),(240,2,12,3),(246,2,12,3),
   (248,2,12,3),(250,2,12,3),(252,2,12,3),(256,2,12,3),(258,2,12,3),(262,2,12,3),(264,2,12,3),(266,2,12,3),
   (268,2,12,3),(270,2,12,3),(276,2,12,3)]

def d0_92 : HL :=
  [[(2,13,13,1,2,587,1),(2,13,13,2,1,587,1),(13,2,13,1,2,587,1),(13,2,13,2,1,587,1)],
   [(2,13,14,1,2,629,1),(2,13,14,2,1,629,1),(13,2,14,1,2,629,1),(14,2,13,1,2,629,1),(13,2,14,2,1,629,1),(14,2,13,2,1,629,1)],
   [(15,2,13,0,1,1552,0),(15,2,13,0,2,1552,0),(13,2,15,1,2,671,1),(15,2,13,1,2,671,1),(13,2,15,2,1,671,1),(15,2,13,2,1,671,1)],
   [(2,13,16,1,2,713,1),(2,13,16,2,1,713,1),(13,2,16,1,2,713,1),(16,2,13,1,2,713,1),(13,2,16,2,1,713,1),(16,2,13,2,1,713,1)]]

def d0_93 : HL :=
  [[(17,2,13,0,1,459,0),(17,2,13,0,2,459,0),(13,2,17,1,2,755,1),(17,2,13,1,2,755,1),(13,2,17,2,1,755,1),(17,2,13,2,1,755,1)],
   [(18,2,13,0,1,289,0),(18,2,13,0,2,289,0),(13,2,18,1,2,797,1),(18,2,13,1,2,797,1),(13,2,18,2,1,797,1),(18,2,13,2,1,797,1)],
   [(19,2,13,0,1,195,0),(19,2,13,0,2,195,0),(13,2,19,1,2,839,1),(19,2,13,1,2,839,1),(13,2,19,2,1,839,1),(19,2,13,2,1,839,1)],
   [(20,2,13,0,1,139,0),(20,2,13,0,2,139,0),(13,2,20,1,2,881,1),(20,2,13,1,2,881,1),(13,2,20,2,1,881,1),(20,2,13,2,1,881,1)]]

def d0_94 : HL :=
  [[(21,2,13,0,1,103,0),(21,2,13,0,2,103,0),(21,2,13,1,0,859,0),(21,2,13,1,2,859,1),(13,2,21,2,1,923,1),(21,2,13,2,1,923,1)],
   [(22,2,13,0,1,80,0),(22,2,13,0,2,80,0),(13,2,22,1,2,965,1),(22,2,13,1,2,587,1),(13,2,22,2,1,965,1),(22,2,13,2,1,965,1)],
   [(24,2,13,0,1,51,0),(24,2,13,0,2,51,0),(24,2,13,1,0,309,0),(24,2,13,1,2,309,1),(13,2,24,2,1,1049,1),(24,2,13,2,1,1049,1)],
   [(25,2,13,0,1,43,0),(25,2,13,0,2,43,0),(25,2,13,1,0,236,0),(25,2,13,1,2,236,1),(13,2,25,2,1,1091,1),(25,2,13,2,1,1091,1)]]

def d0_95 : HL :=
  [[(26,2,13,0,1,36,0),(26,2,13,0,2,36,0),(26,2,13,1,0,185,0),(26,2,13,1,2,185,1),(13,2,26,2,1,1133,1),(26,2,13,2,1,1133,1)],
   [(27,2,13,0,1,31,0),(27,2,13,0,2,31,0),(27,2,13,1,0,148,0),(27,2,13,1,2,148,1),(13,2,27,2,1,1175,1),(27,2,13,2,1,1175,1)],
   [(28,2,13,0,1,27,0),(28,2,13,0,2,27,0),(28,2,13,1,0,120,0),(28,2,13,1,2,120,1),(13,2,28,2,1,1217,1),(28,2,13,2,1,1217,1)],
   [(30,2,13,0,1,21,0),(30,2,13,0,2,21,0),(30,2,13,1,0,84,0),(30,2,13,1,2,84,1),(13,2,30,2,1,1301,1),(30,2,13,2,1,1301,1)]]

def d0_96 : HL :=
  [[(31,2,13,0,1,19,0),(31,2,13,0,2,19,0),(31,2,13,1,0,72,0),(31,2,13,1,2,72,1),(13,2,31,2,1,1343,1),(31,2,13,2,1,1343,1)],
   [(32,2,13,0,1,17,0),(32,2,13,0,2,17,0),(32,2,13,1,0,62,0),(32,2,13,1,2,62,1),(13,2,32,2,1,1385,1),(32,2,13,2,1,1385,1)],
   [(33,2,13,0,1,15,0),(33,2,13,0,2,15,0),(33,2,13,1,0,54,0),(33,2,13,1,2,54,1),(13,2,33,2,1,1427,1),(33,2,13,2,1,1427,1)],
   [(34,2,13,0,1,14,0),(34,2,13,0,2,14,0),(34,2,13,1,0,47,0),(34,2,13,1,2,47,1),(13,2,34,2,1,1469,1),(34,2,13,2,1,1469,1)]]

def d0_97 : HL :=
  [[(36,2,13,0,1,12,0),(36,2,13,0,2,12,0),(36,2,13,1,0,38,0),(36,2,13,1,2,38,1),(13,2,36,2,1,1553,1),(36,2,13,2,1,1553,1)],
   [(37,2,13,0,1,11,0),(37,2,13,0,2,11,0),(37,2,13,1,0,34,0),(37,2,13,1,2,34,1),(13,2,37,2,1,1595,1),(37,2,13,2,1,1595,1)],
   [(38,2,13,0,1,10,0),(38,2,13,0,2,10,0),(38,2,13,1,0,31,0),(38,2,13,1,2,31,1),(13,2,38,2,1,1637,1),(38,2,13,2,1,1637,1)],
   [(40,2,13,0,1,9,0),(40,2,13,0,2,9,0),(40,2,13,1,0,25,0),(40,2,13,1,2,25,1),(13,2,40,2,1,1721,1),(40,2,13,2,1,1175,1)]]

def d0_98 : HL :=
  [[(42,2,13,0,1,8,0),(42,2,13,0,2,8,0),(42,2,13,1,0,22,0),(42,2,13,1,2,22,1),(13,2,42,2,1,1805,1),(42,2,13,2,1,826,1)],
   [(44,2,13,0,1,7,0),(44,2,13,0,2,7,0),(44,2,13,1,0,19,0),(44,2,13,1,2,19,1),(44,2,13,2,0,602,0),(44,2,13,2,1,602,1)]]

def d0_99 : PL :=
  [(45,2,13,520),(46,2,13,452),(48,2,13,348),(49,2,13,308),(50,2,13,274),(52,2,13,221),(54,2,13,180),
   (56,2,13,150),(57,2,13,137),(58,2,13,126),(60,2,13,107),(61,2,13,99),(62,2,13,92),(64,2,13,80),(66,2,13,70),
   (68,2,13,62),(70,2,13,55),(72,2,13,50),(73,2,13,47),(74,2,13,45),(76,2,13,40),(78,2,13,37),(80,2,13,34),
   (81,2,13,32),(82,2,13,31),(84,2,13,29),(85,2,13,28),(86,2,13,27),(88,2,13,25),(90,2,13,23),(92,2,13,21),
   (93,2,13,21),(94,2,13,20),(96,2,13,19),(100,2,13,17),(102,2,13,16),(105,2,13,15),(106,2,13,14),(108,2,13,14),
   (110,2,13,13),(112,2,13,12),(114,2,13,12),(117,2,13,11),(118,2,13,11),(120,2,13,11),(121,2,13,10),
   (122,2,13,10),(124,2,13,10),(126,2,13,9),(128,2,13,9),(130,2,13,9),(132,2,13,8),(133,2,13,8),(136,2,13,8),
   (138,2,13,8),(140,2,13,8),(141,2,13,7),(142,2,13,7),(144,2,13,7),(145,2,13,7),(148,2,13,7),(150,2,13,7),
   (154,2,13,6),(156,2,13,6),(157,2,13,6),(158,2,13,6),(160,2,13,6),(162,2,13,6),(165,2,13,5),(166,2,13,5),
   (168,2,13,5),(172,2,13,5),(176,2,13,5),(177,2,13,5),(178,2,13,5),(180,2,13,5),(182,2,13,5),(184,2,13,5),
   (186,2,13,4),(190,2,13,4),(192,2,13,4),(196,2,13,4),(198,2,13,4),(200,2,13,4),(202,2,13,4),(204,2,13,4),
   (208,2,13,4),(210,2,13,4),(212,2,13,4),(214,2,13,4),(216,2,13,4),(218,2,13,3),(220,2,13,3),(222,2,13,3),
   (226,2,13,3),(228,2,13,3),(232,2,13,3),(234,2,13,3),(236,2,13,3),(238,2,13,3),(240,2,13,3),(246,2,13,3),
   (248,2,13,3),(250,2,13,3),(252,2,13,3),(256,2,13,3),(258,2,13,3),(262,2,13,3),(264,2,13,3),(266,2,13,3),
   (268,2,13,3),(270,2,13,3),(13,2,276,7)]

def d0_100 : HL :=
  [[(2,14,14,1,2,674,1),(2,14,14,2,1,674,1),(14,2,14,1,2,674,1),(14,2,14,2,1,674,1)],
   [(2,14,15,1,2,719,1),(2,14,15,2,1,719,1),(14,2,15,1,2,719,1),(15,2,14,1,2,719,1),(14,2,15,2,1,719,1),(15,2,14,2,1,719,1)],
   [(2,14,16,1,2,764,1),(2,14,16,2,1,764,1),(14,2,16,1,2,764,1),(16,2,14,1,2,764,1),(14,2,16,2,1,764,1),(16,2,14,2,1,764,1)],
   [(17,2,14,0,1,616,0),(17,2,14,0,2,616,0),(14,2,17,1,2,809,1),(17,2,14,1,2,809,1),(14,2,17,2,1,809,1),(17,2,14,2,1,809,1)]]

def d0_101 : HL :=
  [[(18,2,14,0,1,379,0),(18,2,14,0,2,379,0),(14,2,18,1,2,854,1),(18,2,14,1,2,854,1),(14,2,18,2,1,854,1),(18,2,14,2,1,854,1)],
   [(19,2,14,0,1,250,0),(19,2,14,0,2,250,0),(14,2,19,1,2,899,1),(19,2,14,1,2,899,1),(14,2,19,2,1,899,1),(19,2,14,2,1,899,1)],
   [(20,2,14,0,1,175,0),(20,2,14,0,2,175,0),(14,2,20,1,2,944,1),(20,2,14,1,2,944,1),(14,2,20,2,1,944,1),(20,2,14,2,1,944,1)],
   [(21,2,14,0,1,128,0),(21,2,14,0,2,128,0),(21,2,14,1,0,1085,0),(21,2,14,1,2,989,1),(14,2,21,2,1,989,1),(21,2,14,2,1,989,1)]]

def d0_102 : HL :=
  [[(22,2,14,0,1,97,0),(22,2,14,0,2,97,0),(22,2,14,1,0,731,0),(22,2,14,1,2,731,1),(14,2,22,2,1,1034,1),(22,2,14,2,1,1034,1)],
   [(24,2,14,0,1,61,0),(24,2,14,0,2,61,0),(24,2,14,1,0,376,0),(24,2,14,1,2,376,1),(14,2,24,2,1,1124,1),(24,2,14,2,1,1124,1)],
   [(25,2,14,0,1,50,0),(25,2,14,0,2,50,0),(25,2,14,1,0,284,0),(25,2,14,1,2,284,1),(14,2,25,2,1,1169,1),(25,2,14,2,1,1169,1)],
   [(26,2,14,0,1,42,0),(26,2,14,0,2,42,0),(26,2,14,1,0,220,0),(26,2,14,1,2,220,1),(14,2,26,2,1,1214,1),(26,2,14,2,1,1214,1)]]

def d0_103 : HL :=
  [[(27,2,14,0,1,36,0),(27,2,14,0,2,36,0),(27,2,14,1,0,175,0),(27,2,14,1,2,175,1),(14,2,27,2,1,1259,1),(27,2,14,2,1,1259,1)],
   [(28,2,14,0,1,31,0),(28,2,14,0,2,31,0),(28,2,14,1,0,141,0),(28,2,14,1,2,141,1),(14,2,28,2,1,1304,1),(28,2,14,2,1,1304,1)],
   [(30,2,14,0,1,24,0),(30,2,14,0,2,24,0),(30,2,14,1,0,97,0),(30,2,14,1,2,97,1),(14,2,30,2,1,1394,1),(30,2,14,2,1,1394,1)],
   [(31,2,14,0,1,21,0),(31,2,14,0,2,21,0),(31,2,14,1,0,83,0),(31,2,14,1,2,83,1),(14,2,31,2,1,1439,1),(31,2,14,2,1,1439,1)]]

def d0_104 : HL :=
  [[(32,2,14,0,1,19,0),(32,2,14,0,2,19,0),(32,2,14,1,0,71,0),(32,2,14,1,2,71,1),(14,2,32,2,1,1484,1),(32,2,14,2,1,1484,1)],
   [(33,2,14,0,1,17,0),(33,2,14,0,2,17,0),(33,2,14,1,0,61,0),(33,2,14,1,2,61,1),(14,2,33,2,1,1529,1),(33,2,14,2,1,1529,1)],
   [(34,2,14,0,1,16,0),(34,2,14,0,2,16,0),(34,2,14,1,0,54,0),(34,2,14,1,2,54,1),(14,2,34,2,1,1574,1),(34,2,14,2,1,1574,1)],
   [(36,2,14,0,1,13,0),(36,2,14,0,2,13,0),(36,2,14,1,0,42,0),(36,2,14,1,2,42,1),(14,2,36,2,1,1664,1),(36,2,14,2,1,1664,1)]]

def d0_105 : HL :=
  [[(37,2,14,0,1,12,0),(37,2,14,0,2,12,0),(37,2,14,1,0,38,0),(37,2,14,1,2,38,1),(37,2,14,2,0,2505,0),(37,2,14,2,1,1709,1)],
   [(38,2,14,0,1,11,0),(38,2,14,0,2,11,0),(38,2,14,1,0,34,0),(38,2,14,1,2,34,1),(14,2,38,2,1,1754,1),(38,2,14,2,1,1754,1)],
   [(40,2,14,0,1,10,0),(40,2,14,0,2,10,0),(40,2,14,1,0,28,0),(40,2,14,1,2,28,1),(40,2,14,2,0,1346,0),(40,2,14,2,1,1346,1)],
   [(42,2,14,0,1,9,0),(42,2,14,0,2,9,0),(42,2,14,1,0,24,0),(42,2,14,1,2,24,1),(42,2,14,2,0,939,0),(42,2,14,2,1,939,1)]]

def d0_106 : HL :=
  [[(44,2,14,0,1,8,0),(44,2,14,0,2,8,0),(44,2,14,1,0,20,0),(44,2,14,1,2,20,1),(44,2,14,2,0,680,0),(44,2,14,2,1,680,1)]]

def d0_107 : PL :=
  [(45,2,14,585),(46,2,14,507),(48,2,14,389),(49,2,14,343),(50,2,14,305),(52,2,14,244),(54,2,14,199),
   (56,2,14,164),(57,2,14,150),(58,2,14,138),(60,2,14,117),(61,2,14,108),(62,2,14,100),(64,2,14,87),(66,2,14,76),
   (68,2,14,67),(70,2,14,59),(72,2,14,53),(73,2,14,50),(74,2,14,48),(76,2,14,43),(78,2,14,39),(80,2,14,36),
   (81,2,14,34),(82,2,14,33),(84,2,14,30),(85,2,14,29),(86,2,14,28),(88,2,14,26),(90,2,14,24),(92,2,14,23),
   (93,2,14,22),(94,2,14,21),(96,2,14,20),(100,2,14,18),(102,2,14,17),(105,2,14,15),(106,2,14,15),(108,2,14,14),
   (110,2,14,14),(112,2,14,13),(114,2,14,12),(117,2,14,12),(118,2,14,11),(120,2,14,11),(121,2,14,11),
   (122,2,14,11),(124,2,14,10),(126,2,14,10),(128,2,14,9),(130,2,14,9),(132,2,14,9),(133,2,14,9),(136,2,14,8),
   (138,2,14,8),(140,2,14,8),(141,2,14,8),(142,2,14,8),(144,2,14,7),(145,2,14,7),(148,2,14,7),(150,2,14,7),
   (154,2,14,6),(156,2,14,6),(157,2,14,6),(158,2,14,6),(160,2,14,6),(162,2,14,6),(165,2,14,6),(166,2,14,6),
   (168,2,14,5),(172,2,14,5),(176,2,14,5),(177,2,14,5),(178,2,14,5),(180,2,14,5),(182,2,14,5),(184,2,14,5),
   (186,2,14,5),(190,2,14,4),(192,2,14,4),(196,2,14,4),(198,2,14,4),(200,2,14,4),(202,2,14,4),(204,2,14,4),
   (208,2,14,4),(210,2,14,4),(212,2,14,4),(214,2,14,4),(216,2,14,4),(218,2,14,4),(220,2,14,4),(222,2,14,3),
   (226,2,14,3),(228,2,14,3),(232,2,14,3),(234,2,14,3),(236,2,14,3),(238,2,14,3),(240,2,14,3),(246,2,14,3),
   (248,2,14,3),(250,2,14,3),(252,2,14,3),(256,2,14,3),(258,2,14,3),(262,2,14,3),(264,2,14,3),(266,2,14,3),
   (268,2,14,3),(270,2,14,3),(276,2,14,3)]

def d0_108 : HL :=
  [[(15,2,15,0,2,1278,0),(15,2,15,0,1,1278,0),(15,2,15,1,2,767,1),(15,2,15,2,1,767,1)],
   [(16,2,15,0,1,668,0),(16,2,15,0,2,668,0),(15,2,16,1,2,815,1),(16,2,15,1,2,815,1),(15,2,16,2,1,815,1),(16,2,15,2,1,815,1)],
   [(17,2,15,0,1,391,0),(17,2,15,0,2,391,0),(15,2,17,1,2,863,1),(17,2,15,1,2,863,1),(15,2,17,2,1,863,1),(17,2,15,2,1,863,1)],
   [(18,2,15,0,1,250,0),(18,2,15,0,2,250,0),(15,2,18,1,2,911,1),(18,2,15,1,2,911,1),(15,2,18,2,1,911,1),(18,2,15,2,1,911,1)]]

def d0_109 : HL :=
  [[(19,2,15,0,1,170,0),(19,2,15,0,2,170,0),(15,2,19,1,2,959,1),(19,2,15,1,2,959,1),(15,2,19,2,1,959,1),(19,2,15,2,1,959,1)],
   [(20,2,15,0,1,122,0),(20,2,15,0,2,122,0),(15,2,20,1,2,1007,1),(20,2,15,1,2,1007,1),(15,2,20,2,1,1007,1),(20,2,15,2,1,1007,1)],
   [(21,2,15,0,1,92,0),(21,2,15,0,2,92,0),(21,2,15,1,0,792,0),(21,2,15,1,2,792,1),(15,2,21,2,1,1055,1),(21,2,15,2,1,1055,1)],
   [(22,2,15,0,1,71,0),(22,2,15,0,2,71,0),(15,2,22,1,2,1103,1),(22,2,15,1,2,544,1),(15,2,22,2,1,1103,1),(22,2,15,2,1,1103,1)]]

def d0_110 : HL :=
  [[(24,2,15,0,1,46,0),(24,2,15,0,2,46,0),(24,2,15,1,0,289,0),(24,2,15,1,2,289,1),(15,2,24,2,1,1199,1),(24,2,15,2,1,1199,1)],
   [(25,2,15,0,1,39,0),(25,2,15,0,2,39,0),(25,2,15,1,0,221,0),(25,2,15,1,2,221,1),(15,2,25,2,1,1247,1),(25,2,15,2,1,1247,1)],
   [(26,2,15,0,1,33,0),(26,2,15,0,2,33,0),(26,2,15,1,0,174,0),(26,2,15,1,2,174,1),(15,2,26,2,1,1295,1),(26,2,15,2,1,1295,1)],
   [(27,2,15,0,1,28,0),(27,2,15,0,2,28,0),(27,2,15,1,0,139,0),(27,2,15,1,2,139,1),(15,2,27,2,1,1343,1),(27,2,15,2,1,1343,1)]]

def d0_111 : HL :=
  [[(28,2,15,0,1,25,0),(28,2,15,0,2,25,0),(28,2,15,1,0,114,0),(28,2,15,1,2,114,1),(15,2,28,2,1,1391,1),(28,2,15,2,1,1391,1)],
   [(30,2,15,0,1,19,0),(30,2,15,0,2,19,0),(30,2,15,1,0,80,0),(30,2,15,1,2,80,1),(15,2,30,2,1,1487,1),(30,2,15,2,1,1487,1)],
   [(31,2,15,0,1,17,0),(31,2,15,0,2,17,0),(31,2,15,1,0,68,0),(31,2,15,1,2,68,1),(15,2,31,2,1,1535,1),(31,2,15,2,1,1535,1)],
   [(32,2,15,0,1,16,0),(32,2,15,0,2,16,0),(32,2,15,1,0,59,0),(32,2,15,1,2,59,1),(15,2,32,2,1,1583,1),(32,2,15,2,1,1583,1)]]

def d0_112 : HL :=
  [[(33,2,15,0,1,14,0),(33,2,15,0,2,14,0),(33,2,15,1,0,51,0),(33,2,15,1,2,51,1),(15,2,33,2,1,1631,1),(33,2,15,2,1,1631,1)],
   [(34,2,15,0,1,13,0),(34,2,15,0,2,13,0),(34,2,15,1,0,45,0),(34,2,15,1,2,45,1),(15,2,34,2,1,1679,1),(34,2,15,2,1,1679,1)],
   [(36,2,15,0,1,11,0),(36,2,15,0,2,11,0),(36,2,15,1,0,36,0),(36,2,15,1,2,36,1),(15,2,36,2,1,1775,1),(36,2,15,2,1,1775,1)],
   [(37,2,15,0,1,10,0),(37,2,15,0,2,10,0),(37,2,15,1,0,32,0),(37,2,15,1,2,32,1),(15,2,37,2,1,1823,1),(37,2,15,2,1,1823,1)]]

def d0_113 : HL :=
  [[(38,2,15,0,1,10,0),(38,2,15,0,2,10,0),(38,2,15,1,0,29,0),(38,2,15,1,2,29,1),(15,2,38,2,1,1871,1),(38,2,15,2,1,1792,1)],
   [(40,2,15,0,1,9,0),(40,2,15,0,2,9,0),(40,2,15,1,0,25,0),(40,2,15,1,2,25,1),(15,2,40,2,1,1967,1),(40,2,15,2,1,1207,1)],
   [(42,2,15,0,1,8,0),(42,2,15,0,2,8,0),(42,2,15,1,0,21,0),(42,2,15,1,2,21,1),(42,2,15,2,0,848,0),(42,2,15,2,1,848,1)],
   [(44,2,15,0,1,7,0),(44,2,15,0,2,7,0),(44,2,15,1,0,18,0),(44,2,15,1,2,18,1),(44,2,15,2,0,617,0),(44,2,15,2,1,617,1)]]

def d0_114 : PL :=
  [(45,2,15,532),(46,2,15,463),(48,2,15,356),(49,2,15,315),(50,2,15,280),(52,2,15,225),(54,2,15,184),
   (56,2,15,152),(57,2,15,140),(58,2,15,128),(60,2,15,109),(61,2,15,101),(62,2,15,94),(64,2,15,81),(66,2,15,71),
   (68,2,15,63),(70,2,15,56),(72,2,15,50),(73,2,15,48),(74,2,15,45),(76,2,15,41),(78,2,15,37),(80,2,15,34),
   (81,2,15,33),(82,2,15,31),(84,2,15,29),(85,2,15,28),(86,2,15,27),(88,2,15,25),(90,2,15,23),(92,2,15,22),
   (93,2,15,21),(94,2,15,20),(96,2,15,19),(100,2,15,17),(102,2,15,16),(105,2,15,15),(106,2,15,15),(108,2,15,14),
   (110,2,15,13),(112,2,15,13),(114,2,15,12),(117,2,15,11),(118,2,15,11),(120,2,15,11),(121,2,15,10),
   (122,2,15,10),(124,2,15,10),(126,2,15,10),(128,2,15,9),(130,2,15,9),(132,2,15,9),(133,2,15,8),(136,2,15,8),
   (138,2,15,8),(140,2,15,8),(141,2,15,7),(142,2,15,7),(144,2,15,7),(145,2,15,7),(148,2,15,7),(150,2,15,7),
   (154,2,15,6),(156,2,15,6),(157,2,15,6),(158,2,15,6),(160,2,15,6),(162,2,15,6),(165,2,15,5),(166,2,15,5),
   (168,2,15,5),(172,2,15,5),(176,2,15,5),(177,2,15,5),(178,2,15,5),(180,2,15,5),(182,2,15,5),(184,2,15,5),
   (186,2,15,4),(190,2,15,4),(192,2,15,4),(196,2,15,4),(198,2,15,4),(200,2,15,4),(202,2,15,4),(204,2,15,4),
   (208,2,15,4),(210,2,15,4),(212,2,15,4),(214,2,15,4),(216,2,15,4),(218,2,15,3),(220,2,15,3),(222,2,15,3),
   (226,2,15,3),(228,2,15,3),(232,2,15,3),(234,2,15,3),(236,2,15,3),(238,2,15,3),(240,2,15,3),(246,2,15,3),
   (248,2,15,3),(250,2,15,3),(252,2,15,3),(256,2,15,3),(258,2,15,3),(262,2,15,3),(264,2,15,3),(266,2,15,3),
   (268,2,15,3),(15,2,270,14),(15,2,276,7)]

def d0_115 : HL :=
  [[(2,16,16,1,2,866,1),(2,16,16,2,1,866,1),(16,2,16,1,2,866,1),(16,2,16,2,1,866,1)],
   [(17,2,16,0,1,571,0),(17,2,16,0,2,571,0),(16,2,17,1,2,917,1),(17,2,16,1,2,917,1),(16,2,17,2,1,917,1),(17,2,16,2,1,917,1)],
   [(18,2,16,0,1,354,0),(18,2,16,0,2,354,0),(16,2,18,1,2,968,1),(18,2,16,1,2,968,1),(16,2,18,2,1,968,1),(18,2,16,2,1,968,1)],
   [(19,2,16,0,1,235,0),(19,2,16,0,2,235,0),(16,2,19,1,2,1019,1),(19,2,16,1,2,1019,1),(16,2,19,2,1,1019,1),(19,2,16,2,1,1019,1)]]

def d0_116 : HL :=
  [[(20,2,16,0,1,165,0),(20,2,16,0,2,165,0),(16,2,20,1,2,1070,1),(20,2,16,1,2,1070,1),(16,2,20,2,1,1070,1),(20,2,16,2,1,1070,1)],
   [(21,2,16,0,1,121,0),(21,2,16,0,2,121,0),(21,2,16,1,0,1062,0),(21,2,16,1,2,1062,1),(16,2,21,2,1,1121,1),(21,2,16,2,1,1121,1)],
   [(22,2,16,0,1,93,0),(22,2,16,0,2,93,0),(22,2,16,1,0,716,0),(22,2,16,1,2,716,1),(16,2,22,2,1,1172,1),(22,2,16,2,1,1172,1)],
   [(24,2,16,0,1,59,0),(24,2,16,0,2,59,0),(24,2,16,1,0,370,0),(24,2,16,1,2,370,1),(16,2,24,2,1,1274,1),(24,2,16,2,1,1274,1)]]

def d0_117 : HL :=
  [[(25,2,16,0,1,48,0),(25,2,16,0,2,48,0),(25,2,16,1,0,279,0),(25,2,16,1,2,279,1),(16,2,25,2,1,1325,1),(25,2,16,2,1,1325,1)],
   [(26,2,16,0,1,41,0),(26,2,16,0,2,41,0),(26,2,16,1,0,217,0),(26,2,16,1,2,217,1),(16,2,26,2,1,1376,1),(26,2,16,2,1,1376,1)],
   [(27,2,16,0,1,35,0),(27,2,16,0,2,35,0),(27,2,16,1,0,172,0),(27,2,16,1,2,172,1),(16,2,27,2,1,1427,1),(27,2,16,2,1,1427,1)],
   [(28,2,16,0,1,30,0),(28,2,16,0,2,30,0),(28,2,16,1,0,139,0),(28,2,16,1,2,139,1),(16,2,28,2,1,1478,1),(28,2,16,2,1,1478,1)]]

def d0_118 : HL :=
  [[(30,2,16,0,1,23,0),(30,2,16,0,2,23,0),(30,2,16,1,0,96,0),(30,2,16,1,2,96,1),(16,2,30,2,1,1580,1),(30,2,16,2,1,1580,1)],
   [(31,2,16,0,1,21,0),(31,2,16,0,2,21,0),(31,2,16,1,0,81,0),(31,2,16,1,2,81,1),(16,2,31,2,1,1631,1),(31,2,16,2,1,1631,1)],
   [(32,2,16,0,1,18,0),(32,2,16,0,2,18,0),(32,2,16,1,0,70,0),(32,2,16,1,2,70,1),(16,2,32,2,1,1682,1),(32,2,16,2,1,1682,1)],
   [(33,2,16,0,1,17,0),(33,2,16,0,2,17,0),(33,2,16,1,0,61,0),(33,2,16,1,2,61,1),(16,2,33,2,1,1733,1),(33,2,16,2,1,1733,1)]]

def d0_119 : HL :=
  [[(34,2,16,0,1,15,0),(34,2,16,0,2,15,0),(34,2,16,1,0,53,0),(34,2,16,1,2,53,1),(16,2,34,2,1,1784,1),(34,2,16,2,1,1784,1)],
   [(36,2,16,0,1,13,0),(36,2,16,0,2,13,0),(36,2,16,1,0,42,0),(36,2,16,1,2,42,1),(16,2,36,2,1,1886,1),(36,2,16,2,1,1886,1)],
   [(37,2,16,0,1,12,0),(37,2,16,0,2,12,0),(37,2,16,1,0,37,0),(37,2,16,1,2,37,1),(37,2,16,2,0,2645,0),(37,2,16,2,1,1937,1)],
   [(38,2,16,0,1,11,0),(38,2,16,0,2,11,0),(38,2,16,1,0,34,0),(38,2,16,1,2,34,1),(16,2,38,2,1,1988,1),(38,2,16,2,1,1988,1)]]

def d0_120 : HL :=
  [[(40,2,16,0,1,10,0),(40,2,16,0,2,10,0),(40,2,16,1,0,28,0),(40,2,16,1,2,28,1),(40,2,16,2,0,1414,0),(40,2,16,2,1,1414,1)],
   [(42,2,16,0,1,9,0),(42,2,16,0,2,9,0),(42,2,16,1,0,24,0),(42,2,16,1,2,24,1),(42,2,16,2,0,984,0),(42,2,16,2,1,984,1)],
   [(44,2,16,0,1,8,0),(44,2,16,0,2,8,0),(44,2,16,1,0,20,0),(44,2,16,1,2,20,1),(44,2,16,2,0,711,0),(44,2,16,2,1,711,1)]]

def d0_121 : PL :=
  [(45,2,16,611),(46,2,16,529),(48,2,16,405),(49,2,16,357),(50,2,16,317),(52,2,16,253),(54,2,16,206),
   (56,2,16,170),(57,2,16,155),(58,2,16,142),(60,2,16,120),(61,2,16,111),(62,2,16,103),(64,2,16,89),(66,2,16,78),
   (68,2,16,69),(70,2,16,61),(72,2,16,55),(73,2,16,52),(74,2,16,49),(76,2,16,44),(78,2,16,40),(80,2,16,37),
   (81,2,16,35),(82,2,16,34),(84,2,16,31),(85,2,16,30),(86,2,16,29),(88,2,16,27),(90,2,16,25),(92,2,16,23),
   (93,2,16,22),(94,2,16,22),(96,2,16,20),(100,2,16,18),(102,2,16,17),(105,2,16,16),(106,2,16,15),(108,2,16,15),
   (110,2,16,14),(112,2,16,13),(114,2,16,13),(117,2,16,12),(118,2,16,12),(120,2,16,11),(121,2,16,11),
   (122,2,16,11),(124,2,16,10),(126,2,16,10),(128,2,16,10),(130,2,16,9),(132,2,16,9),(133,2,16,9),(136,2,16,8),
   (138,2,16,8),(140,2,16,8),(141,2,16,8),(142,2,16,8),(144,2,16,7),(145,2,16,7),(148,2,16,7),(150,2,16,7),
   (154,2,16,6),(156,2,16,6),(157,2,16,6),(158,2,16,6),(160,2,16,6),(162,2,16,6),(165,2,16,6),(166,2,16,6),
   (168,2,16,6),(172,2,16,5),(176,2,16,5),(177,2,16,5),(178,2,16,5),(180,2,16,5),(182,2,16,5),(184,2,16,5),
   (186,2,16,5),(190,2,16,4),(192,2,16,4),(196,2,16,4),(198,2,16,4),(200,2,16,4),(202,2,16,4),(204,2,16,4),
   (208,2,16,4),(210,2,16,4),(212,2,16,4),(214,2,16,4),(216,2,16,4),(218,2,16,4),(220,2,16,4),(222,2,16,3),
   (226,2,16,3),(228,2,16,3),(232,2,16,3),(234,2,16,3),(236,2,16,3),(238,2,16,3),(240,2,16,3),(246,2,16,3),
   (248,2,16,3),(250,2,16,3),(252,2,16,3),(256,2,16,3),(258,2,16,3),(262,2,16,3),(264,2,16,3),(266,2,16,3),
   (268,2,16,3),(270,2,16,3),(276,2,16,3),(280,2,16,3)]

def d0_122 : HL :=
  [[(17,2,17,0,2,328,0),(17,2,17,0,1,328,0),(17,2,17,1,2,971,1),(17,2,17,2,1,971,1)],
   [(17,2,18,0,2,523,0),(17,2,18,0,1,523,0),(17,2,18,1,2,1025,1),(18,2,17,1,2,1025,1),(17,2,18,2,1,1025,1),(18,2,17,2,1,1025,1)],
   [(19,2,17,0,1,147,0),(19,2,17,0,2,147,0),(17,2,19,1,2,1079,1),(19,2,17,1,2,1079,1),(17,2,19,2,1,1079,1),(19,2,17,2,1,1079,1)],
   [(20,2,17,0,1,107,0),(20,2,17,0,2,107,0),(17,2,20,1,2,1133,1),(20,2,17,1,2,1094,1),(17,2,20,2,1,1133,1),(20,2,17,2,1,1133,1)]]

def d0_123 : HL :=
  [[(21,2,17,0,1,81,0),(21,2,17,0,2,81,0),(21,2,17,1,0,719,0),(21,2,17,1,2,719,1),(17,2,21,2,1,1187,1),(21,2,17,2,1,1187,1)],
   [(22,2,17,0,1,63,0),(22,2,17,0,2,63,0),(22,2,17,1,0,497,0),(22,2,17,1,2,497,1),(17,2,22,2,1,1241,1),(22,2,17,2,1,1241,1)],
   [(24,2,17,0,1,42,0),(24,2,17,0,2,42,0),(24,2,17,1,0,267,0),(24,2,17,1,2,267,1),(17,2,24,2,1,1349,1),(24,2,17,2,1,1349,1)],
   [(25,2,17,0,1,35,0),(25,2,17,0,2,35,0),(25,2,17,1,0,205,0),(25,2,17,1,2,205,1),(17,2,25,2,1,1403,1),(25,2,17,2,1,1403,1)]]

def d0_124 : HL :=
  [[(26,2,17,0,1,30,0),(26,2,17,0,2,30,0),(26,2,17,1,0,161,0),(26,2,17,1,2,161,1),(17,2,26,2,1,1457,1),(26,2,17,2,1,1457,1)],
   [(27,2,17,0,1,26,0),(27,2,17,0,2,26,0),(27,2,17,1,0,130,0),(27,2,17,1,2,130,1),(17,2,27,2,1,1511,1),(27,2,17,2,1,1511,1)],
   [(28,2,17,0,1,23,0),(28,2,17,0,2,23,0),(28,2,17,1,0,107,0),(28,2,17,1,2,107,1),(17,2,28,2,1,1565,1),(28,2,17,2,1,1565,1)],
   [(30,2,17,0,1,18,0),(30,2,17,0,2,18,0),(30,2,17,1,0,75,0),(30,2,17,1,2,75,1),(17,2,30,2,1,1673,1),(30,2,17,2,1,1673,1)]]

def d0_125 : HL :=
  [[(31,2,17,0,1,16,0),(31,2,17,0,2,16,0),(31,2,17,1,0,64,0),(31,2,17,1,2,64,1),(17,2,31,2,1,1727,1),(31,2,17,2,1,1727,1)],
   [(32,2,17,0,1,15,0),(32,2,17,0,2,15,0),(32,2,17,1,0,56,0),(32,2,17,1,2,56,1),(17,2,32,2,1,1781,1),(32,2,17,2,1,1781,1)],
   [(33,2,17,0,1,13,0),(33,2,17,0,2,13,0),(33,2,17,1,0,49,0),(33,2,17,1,2,49,1),(17,2,33,2,1,1835,1),(33,2,17,2,1,1835,1)],
   [(34,2,17,0,1,12,0),(34,2,17,0,2,12,0),(34,2,17,1,0,43,0),(34,2,17,1,2,43,1),(17,2,34,2,1,1889,1),(34,2,17,2,1,1889,1)]]

def d0_126 : HL :=
  [[(36,2,17,0,1,10,0),(36,2,17,0,2,10,0),(36,2,17,1,0,34,0),(36,2,17,1,2,34,1),(17,2,36,2,1,1997,1),(36,2,17,2,1,1997,1)],
   [(37,2,17,0,1,10,0),(37,2,17,0,2,10,0),(37,2,17,1,0,31,0),(37,2,17,1,2,31,1),(17,2,37,2,1,2051,1),(37,2,17,2,1,2051,1)],
   [(38,2,17,0,1,9,0),(38,2,17,0,2,9,0),(38,2,17,1,0,28,0),(38,2,17,1,2,28,1),(17,2,38,2,1,2105,1),(38,2,17,2,1,1817,1)],
   [(40,2,17,0,1,8,0),(40,2,17,0,2,8,0),(40,2,17,1,0,23,0),(40,2,17,1,2,23,1),(17,2,40,2,1,2213,1),(40,2,17,2,1,1223,1)]]

def d0_127 : HL :=
  [[(42,2,17,0,1,7,0),(42,2,17,0,2,7,0),(42,2,17,1,0,20,0),(42,2,17,1,2,20,1),(42,2,17,2,0,858,0),(42,2,17,2,1,858,1)],
   [(44,2,17,0,1,6,0),(44,2,17,0,2,6,0),(44,2,17,1,0,17,0),(44,2,17,1,2,17,1),(44,2,17,2,0,624,0),(44,2,17,2,1,624,1)]]

def d0_128 : PL :=
  [(45,2,17,538),(46,2,17,468),(48,2,17,360),(49,2,17,318),(50,2,17,283),(52,2,17,227),(54,2,17,185),
   (56,2,17,154),(57,2,17,141),(58,2,17,129),(60,2,17,110),(61,2,17,102),(62,2,17,95),(64,2,17,82),(66,2,17,72),
   (68,2,17,63),(70,2,17,56),(72,2,17,51),(73,2,17,48),(74,2,17,46),(76,2,17,41),(78,2,17,38),(80,2,17,34),
   (81,2,17,33),(82,2,17,32),(84,2,17,29),(85,2,17,28),(86,2,17,27),(88,2,17,25),(90,2,17,23),(92,2,17,22),
   (93,2,17,21),(94,2,17,20),(96,2,17,19),(100,2,17,17),(102,2,17,16),(105,2,17,15),(106,2,17,15),(108,2,17,14),
   (110,2,17,13),(112,2,17,13),(114,2,17,12),(117,2,17,11),(118,2,17,11),(120,2,17,11),(121,2,17,10),
   (122,2,17,10),(124,2,17,10),(126,2,17,10),(128,2,17,9),(130,2,17,9),(132,2,17,9),(133,2,17,8),(136,2,17,8),
   (138,2,17,8),(140,2,17,8),(141,2,17,7),(142,2,17,7),(144,2,17,7),(145,2,17,7),(148,2,17,7),(150,2,17,7),
   (154,2,17,6),(156,2,17,6),(157,2,17,6),(158,2,17,6),(160,2,17,6),(162,2,17,6),(165,2,17,6),(166,2,17,5),
   (168,2,17,5),(172,2,17,5),(176,2,17,5),(177,2,17,5),(178,2,17,5),(180,2,17,5),(182,2,17,5),(184,2,17,5),
   (186,2,17,4),(190,2,17,4),(192,2,17,4),(196,2,17,4),(198,2,17,4),(200,2,17,4),(202,2,17,4),(204,2,17,4),
   (208,2,17,4),(210,2,17,4),(212,2,17,4),(214,2,17,4),(216,2,17,4),(218,2,17,3),(220,2,17,3),(222,2,17,3),
   (226,2,17,3),(228,2,17,3),(232,2,17,3),(234,2,17,3),(236,2,17,3),(238,2,17,3),(240,2,17,3),(246,2,17,3),
   (248,2,17,3),(250,2,17,3),(252,2,17,3),(256,2,17,3),(258,2,17,3),(262,2,17,3),(264,2,17,3),(266,2,17,3),
   (17,2,268,15),(17,2,270,12),(17,2,276,7),(17,2,280,5)]

def d0_129 : HL :=
  [[(18,2,18,0,2,326,0),(18,2,18,0,1,326,0),(18,2,18,1,2,1082,1),(18,2,18,2,1,1082,1)],
   [(19,2,18,0,1,218,0),(19,2,18,0,2,218,0),(18,2,19,1,2,1139,1),(19,2,18,1,2,1139,1),(18,2,19,2,1,1139,1),(19,2,18,2,1,1139,1)],
   [(20,2,18,0,1,154,0),(20,2,18,0,2,154,0),(18,2,20,1,2,1196,1),(20,2,18,1,2,1196,1),(18,2,20,2,1,1196,1),(20,2,18,2,1,1196,1)],
   [(21,2,18,0,1,114,0),(21,2,18,0,2,114,0),(21,2,18,1,0,1026,0),(21,2,18,1,2,1026,1),(18,2,21,2,1,1253,1),(21,2,18,2,1,1253,1)]]

def d0_130 : HL :=
  [[(22,2,18,0,1,87,0),(22,2,18,0,2,87,0),(22,2,18,1,0,693,0),(22,2,18,1,2,693,1),(18,2,22,2,1,1310,1),(22,2,18,2,1,1310,1)],
   [(24,2,18,0,1,56,0),(24,2,18,0,2,56,0),(24,2,18,1,0,359,0),(24,2,18,1,2,359,1),(18,2,24,2,1,1424,1),(24,2,18,2,1,1424,1)],
   [(25,2,18,0,1,46,0),(25,2,18,0,2,46,0),(25,2,18,1,0,271,0),(25,2,18,1,2,271,1),(18,2,25,2,1,1481,1),(25,2,18,2,1,1481,1)],
   [(26,2,18,0,1,39,0),(26,2,18,0,2,39,0),(26,2,18,1,0,211,0),(26,2,18,1,2,211,1),(18,2,26,2,1,1538,1),(26,2,18,2,1,1538,1)]]

def d0_131 : HL :=
  [[(27,2,18,0,1,33,0),(27,2,18,0,2,33,0),(27,2,18,1,0,168,0),(27,2,18,1,2,168,1),(18,2,27,2,1,1595,1),(27,2,18,2,1,1595,1)],
   [(28,2,18,0,1,29,0),(28,2,18,0,2,29,0),(28,2,18,1,0,136,0),(28,2,18,1,2,136,1),(18,2,28,2,1,1652,1),(28,2,18,2,1,1652,1)],
   [(30,2,18,0,1,22,0),(30,2,18,0,2,22,0),(30,2,18,1,0,94,0),(30,2,18,1,2,94,1),(18,2,30,2,1,1766,1),(30,2,18,2,1,1766,1)],
   [(31,2,18,0,1,20,0),(31,2,18,0,2,20,0),(31,2,18,1,0,80,0),(31,2,18,1,2,80,1),(18,2,31,2,1,1823,1),(31,2,18,2,1,1823,1)]]

def d0_132 : HL :=
  [[(32,2,18,0,1,18,0),(32,2,18,0,2,18,0),(32,2,18,1,0,68,0),(32,2,18,1,2,68,1),(18,2,32,2,1,1880,1),(32,2,18,2,1,1880,1)],
   [(33,2,18,0,1,16,0),(33,2,18,0,2,16,0),(33,2,18,1,0,59,0),(33,2,18,1,2,59,1),(18,2,33,2,1,1937,1),(33,2,18,2,1,1937,1)],
   [(34,2,18,0,1,15,0),(34,2,18,0,2,15,0),(34,2,18,1,0,52,0),(34,2,18,1,2,52,1),(18,2,34,2,1,1994,1),(34,2,18,2,1,1994,1)],
   [(36,2,18,0,1,12,0),(36,2,18,0,2,12,0),(36,2,18,1,0,41,0),(36,2,18,1,2,41,1),(18,2,36,2,1,2108,1),(36,2,18,2,1,2108,1)]]

def d0_133 : HL :=
  [[(37,2,18,0,1,12,0),(37,2,18,0,2,12,0),(37,2,18,1,0,37,0),(37,2,18,1,2,37,1),(37,2,18,2,0,2754,0),(37,2,18,2,1,2165,1)],
   [(38,2,18,0,1,11,0),(38,2,18,0,2,11,0),(38,2,18,1,0,33,0),(38,2,18,1,2,33,1),(38,2,18,2,0,2205,0),(38,2,18,2,1,2205,1)],
   [(40,2,18,0,1,9,0),(40,2,18,0,2,9,0),(40,2,18,1,0,28,0),(40,2,18,1,2,28,1),(40,2,18,2,0,1467,0),(40,2,18,2,1,1467,1)],
   [(42,2,18,0,1,8,0),(42,2,18,0,2,8,0),(42,2,18,1,0,23,0),(42,2,18,1,2,23,1),(42,2,18,2,0,1019,0),(42,2,18,2,1,1019,1)]]

def d0_134 : HL :=
  [[(44,2,18,0,1,7,0),(44,2,18,0,2,7,0),(44,2,18,1,0,20,0),(44,2,18,1,2,20,1),(44,2,18,2,0,734,0),(44,2,18,2,1,734,1)]]

def d0_135 : PL :=
  [(45,2,18,631),(46,2,18,546),(48,2,18,417),(49,2,18,368),(50,2,18,326),(52,2,18,260),(54,2,18,211),
   (56,2,18,174),(57,2,18,159),(58,2,18,146),(60,2,18,123),(61,2,18,114),(62,2,18,106),(64,2,18,91),(66,2,18,80),
   (68,2,18,70),(70,2,18,62),(72,2,18,56),(73,2,18,53),(74,2,18,50),(76,2,18,45),(78,2,18,41),(80,2,18,37),
   (81,2,18,36),(82,2,18,34),(84,2,18,32),(85,2,18,30),(86,2,18,29),(88,2,18,27),(90,2,18,25),(92,2,18,23),
   (93,2,18,23),(94,2,18,22),(96,2,18,21),(100,2,18,18),(102,2,18,17),(105,2,18,16),(106,2,18,16),(108,2,18,15),
   (110,2,18,14),(112,2,18,13),(114,2,18,13),(117,2,18,12),(118,2,18,12),(120,2,18,11),(121,2,18,11),
   (122,2,18,11),(124,2,18,10),(126,2,18,10),(128,2,18,10),(130,2,18,9),(132,2,18,9),(133,2,18,9),(136,2,18,8),
   (138,2,18,8),(140,2,18,8),(141,2,18,8),(142,2,18,8),(144,2,18,8),(145,2,18,7),(148,2,18,7),(150,2,18,7),
   (154,2,18,7),(156,2,18,6),(157,2,18,6),(158,2,18,6),(160,2,18,6),(162,2,18,6),(165,2,18,6),(166,2,18,6),
   (168,2,18,6),(172,2,18,5),(176,2,18,5),(177,2,18,5),(178,2,18,5),(180,2,18,5),(182,2,18,5),(184,2,18,5),
   (186,2,18,5),(190,2,18,4),(192,2,18,4),(196,2,18,4),(198,2,18,4),(200,2,18,4),(202,2,18,4),(204,2,18,4),
   (208,2,18,4),(210,2,18,4),(212,2,18,4),(214,2,18,4),(216,2,18,4),(218,2,18,4),(220,2,18,4),(222,2,18,4),
   (226,2,18,3),(228,2,18,3),(232,2,18,3),(234,2,18,3),(236,2,18,3),(238,2,18,3),(240,2,18,3),(246,2,18,3),
   (248,2,18,3),(250,2,18,3),(252,2,18,3),(256,2,18,3),(258,2,18,3),(262,2,18,3),(264,2,18,3),(266,2,18,3),
   (268,2,18,3),(270,2,18,3),(276,2,18,3),(280,2,18,3)]

def d0_136 : HL :=
  [[(19,2,19,0,2,125,0),(19,2,19,0,1,125,0),(19,2,19,1,2,1199,1),(19,2,19,2,1,1199,1)],
   [(19,2,20,0,2,200,0),(19,2,20,0,1,200,0),(19,2,20,1,2,1259,1),(20,2,19,1,2,973,1),(19,2,20,2,1,1259,1),(20,2,19,2,1,1259,1)],
   [(21,2,19,0,1,70,0),(21,2,19,0,2,70,0),(21,2,19,1,0,644,0),(21,2,19,1,2,644,1),(19,2,21,2,1,1319,1),(21,2,19,2,1,1319,1)],
   [(22,2,19,0,1,55,0),(22,2,19,0,2,55,0),(22,2,19,1,0,448,0),(22,2,19,1,2,448,1),(19,2,22,2,1,1379,1),(22,2,19,2,1,1379,1)]]

def d0_137 : HL :=
  [[(24,2,19,0,1,37,0),(24,2,19,0,2,37,0),(24,2,19,1,0,244,0),(24,2,19,1,2,244,1),(19,2,24,2,1,1499,1),(24,2,19,2,1,1499,1)],
   [(25,2,19,0,1,31,0),(25,2,19,0,2,31,0),(25,2,19,1,0,188,0),(25,2,19,1,2,188,1),(19,2,25,2,1,1559,1),(25,2,19,2,1,1559,1)],
   [(26,2,19,0,1,27,0),(26,2,19,0,2,27,0),(26,2,19,1,0,149,0),(26,2,19,1,2,149,1),(19,2,26,2,1,1619,1),(26,2,19,2,1,1619,1)],
   [(27,2,19,0,1,23,0),(27,2,19,0,2,23,0),(27,2,19,1,0,120,0),(27,2,19,1,2,120,1),(19,2,27,2,1,1679,1),(27,2,19,2,1,1679,1)]]

def d0_138 : HL :=
  [[(28,2,19,0,1,20,0),(28,2,19,0,2,20,0),(28,2,19,1,0,99,0),(28,2,19,1,2,99,1),(19,2,28,2,1,1739,1),(28,2,19,2,1,1739,1)],
   [(30,2,19,0,1,16,0),(30,2,19,0,2,16,0),(30,2,19,1,0,70,0),(30,2,19,1,2,70,1),(19,2,30,2,1,1859,1),(30,2,19,2,1,1859,1)],
   [(31,2,19,0,1,15,0),(31,2,19,0,2,15,0),(31,2,19,1,0,60,0),(31,2,19,1,2,60,1),(19,2,31,2,1,1919,1),(31,2,19,2,1,1919,1)],
   [(32,2,19,0,1,13,0),(32,2,19,0,2,13,0),(32,2,19,1,0,52,0),(32,2,19,1,2,52,1),(19,2,32,2,1,1979,1),(32,2,19,2,1,1979,1)]]

def d0_139 : HL :=
  [[(33,2,19,0,1,12,0),(33,2,19,0,2,12,0),(33,2,19,1,0,46,0),(33,2,19,1,2,46,1),(19,2,33,2,1,2039,1),(33,2,19,2,1,2039,1)],
   [(34,2,19,0,1,11,0),(34,2,19,0,2,11,0),(34,2,19,1,0,41,0),(34,2,19,1,2,41,1),(19,2,34,2,1,2099,1),(34,2,19,2,1,2099,1)],
   [(36,2,19,0,1,10,0),(36,2,19,0,2,10,0),(36,2,19,1,0,32,0),(36,2,19,1,2,32,1),(19,2,36,2,1,2219,1),(36,2,19,2,1,2219,1)],
   [(37,2,19,0,1,9,0),(37,2,19,0,2,9,0),(37,2,19,1,0,29,0),(37,2,19,1,2,29,1),(37,2,19,2,0,2258,0),(37,2,19,2,1,2258,1)]]

def d0_140 : HL :=
  [[(38,2,19,0,1,8,0),(38,2,19,0,2,8,0),(38,2,19,1,0,27,0),(38,2,19,1,2,27,1),(19,2,38,2,1,2339,1),(38,2,19,2,1,1819,1)],
   [(40,2,19,0,1,8,0),(40,2,19,0,2,8,0),(40,2,19,1,0,22,0),(40,2,19,1,2,22,1),(19,2,40,2,1,2459,1),(40,2,19,2,1,1224,1)],
   [(42,2,19,0,1,7,0),(42,2,19,0,2,7,0),(42,2,19,1,0,19,0),(42,2,19,1,2,19,1),(42,2,19,2,0,859,0),(42,2,19,2,1,859,1)],
   [(44,2,19,0,1,6,0),(44,2,19,0,2,6,0),(44,2,19,1,0,17,0),(44,2,19,1,2,17,1),(44,2,19,2,0,625,0),(44,2,19,2,1,625,1)]]

def d0_141 : PL :=
  [(45,2,19,539),(46,2,19,468),(48,2,19,360),(49,2,19,319),(50,2,19,283),(52,2,19,227),(54,2,19,186),
   (56,2,19,154),(57,2,19,141),(58,2,19,129),(60,2,19,110),(61,2,19,102),(62,2,19,95),(64,2,19,82),(66,2,19,72),
   (68,2,19,64),(70,2,19,57),(72,2,19,51),(73,2,19,48),(74,2,19,46),(76,2,19,41),(78,2,19,38),(80,2,19,34),
   (81,2,19,33),(82,2,19,32),(84,2,19,29),(85,2,19,28),(86,2,19,27),(88,2,19,25),(90,2,19,23),(92,2,19,22),
   (93,2,19,21),(94,2,19,20),(96,2,19,19),(100,2,19,17),(102,2,19,16),(105,2,19,15),(106,2,19,15),(108,2,19,14),
   (110,2,19,13),(112,2,19,13),(114,2,19,12),(117,2,19,11),(118,2,19,11),(120,2,19,11),(121,2,19,10),
   (122,2,19,10),(124,2,19,10),(126,2,19,10),(128,2,19,9),(130,2,19,9),(132,2,19,9),(133,2,19,8),(136,2,19,8),
   (138,2,19,8),(140,2,19,8),(141,2,19,7),(142,2,19,7),(144,2,19,7),(145,2,19,7),(148,2,19,7),(150,2,19,7),
   (154,2,19,6),(156,2,19,6),(157,2,19,6),(158,2,19,6),(160,2,19,6),(162,2,19,6),(165,2,19,6),(166,2,19,5),
   (168,2,19,5),(172,2,19,5),(176,2,19,5),(178,2,19,5),(180,2,19,5),(182,2,19,5),(184,2,19,5),(186,2,19,4),
   (190,2,19,4),(192,2,19,4),(196,2,19,4),(198,2,19,4),(200,2,19,4),(202,2,19,4),(204,2,19,4),(208,2,19,4),
   (210,2,19,4),(212,2,19,4),(214,2,19,4),(216,2,19,4),(218,2,19,3),(220,2,19,3),(222,2,19,3),(226,2,19,3),
   (228,2,19,3),(232,2,19,3),(234,2,19,3),(236,2,19,3),(238,2,19,3),(240,2,19,3),(246,2,19,3),(248,2,19,3),
   (250,2,19,3),(252,2,19,3),(256,2,19,3),(258,2,19,3),(262,2,19,3),(264,2,19,3),(19,2,266,14),(19,2,268,12),
   (19,2,270,11),(19,2,276,6),(19,2,280,5)]

def d0_142 : HL :=
  [[(20,2,20,0,2,142,0),(20,2,20,0,1,142,0),(20,2,20,1,2,1322,1),(20,2,20,2,1,1322,1)],
   [(21,2,20,0,1,106,0),(21,2,20,0,2,106,0),(21,2,20,1,0,979,0),(21,2,20,1,2,979,1),(20,2,21,2,1,1385,1),(21,2,20,2,1,1385,1)],
   [(22,2,20,0,1,81,0),(22,2,20,0,2,81,0),(22,2,20,1,0,664,0),(22,2,20,1,2,664,1),(20,2,22,2,1,1448,1),(22,2,20,2,1,1448,1)],
   [(24,2,20,0,1,52,0),(24,2,20,0,2,52,0),(24,2,20,1,0,345,0),(24,2,20,1,2,345,1),(20,2,24,2,1,1574,1),(24,2,20,2,1,1574,1)]]

def d0_143 : HL :=
  [[(25,2,20,0,1,43,0),(25,2,20,0,2,43,0),(25,2,20,1,0,262,0),(25,2,20,1,2,262,1),(20,2,25,2,1,1637,1),(25,2,20,2,1,1637,1)],
   [(26,2,20,0,1,37,0),(26,2,20,0,2,37,0),(26,2,20,1,0,204,0),(26,2,20,1,2,204,1),(20,2,26,2,1,1700,1),(26,2,20,2,1,1700,1)],
   [(27,2,20,0,1,31,0),(27,2,20,0,2,31,0),(27,2,20,1,0,162,0),(27,2,20,1,2,162,1),(20,2,27,2,1,1763,1),(27,2,20,2,1,1763,1)],
   [(28,2,20,0,1,27,0),(28,2,20,0,2,27,0),(28,2,20,1,0,132,0),(28,2,20,1,2,132,1),(20,2,28,2,1,1826,1),(28,2,20,2,1,1826,1)]]

def d0_144 : HL :=
  [[(30,2,20,0,1,21,0),(30,2,20,0,2,21,0),(30,2,20,1,0,91,0),(30,2,20,1,2,91,1),(20,2,30,2,1,1952,1),(30,2,20,2,1,1952,1)],
   [(31,2,20,0,1,19,0),(31,2,20,0,2,19,0),(31,2,20,1,0,78,0),(31,2,20,1,2,78,1),(20,2,31,2,1,2015,1),(31,2,20,2,1,2015,1)],
   [(32,2,20,0,1,17,0),(32,2,20,0,2,17,0),(32,2,20,1,0,67,0),(32,2,20,1,2,67,1),(20,2,32,2,1,2078,1),(32,2,20,2,1,2078,1)],
   [(33,2,20,0,1,15,0),(33,2,20,0,2,15,0),(33,2,20,1,0,58,0),(33,2,20,1,2,58,1),(20,2,33,2,1,2141,1),(33,2,20,2,1,2141,1)]]

def d0_145 : HL :=
  [[(34,2,20,0,1,14,0),(34,2,20,0,2,14,0),(34,2,20,1,0,51,0),(34,2,20,1,2,51,1),(20,2,34,2,1,2204,1),(34,2,20,2,1,2204,1)],
   [(36,2,20,0,1,12,0),(36,2,20,0,2,12,0),(36,2,20,1,0,40,0),(36,2,20,1,2,40,1),(20,2,36,2,1,2330,1),(36,2,20,2,1,2330,1)],
   [(37,2,20,0,1,11,0),(37,2,20,0,2,11,0),(37,2,20,1,0,36,0),(37,2,20,1,2,36,1),(37,2,20,2,0,2836,0),(37,2,20,2,1,2393,1)],
   [(38,2,20,0,1,10,0),(38,2,20,0,2,10,0),(38,2,20,1,0,33,0),(38,2,20,1,2,33,1),(38,2,20,2,0,2268,0),(38,2,20,2,1,2268,1)]]

def d0_146 : HL :=
  [[(40,2,20,0,1,9,0),(40,2,20,0,2,9,0),(40,2,20,1,0,27,0),(40,2,20,1,2,27,1),(40,2,20,2,0,1507,0),(40,2,20,2,1,1507,1)],
   [(42,2,20,0,1,8,0),(42,2,20,0,2,8,0),(42,2,20,1,0,23,0),(42,2,20,1,2,23,1),(42,2,20,2,0,1045,0),(42,2,20,2,1,1045,1)],
   [(44,2,20,0,1,7,0),(44,2,20,0,2,7,0),(44,2,20,1,0,20,0),(44,2,20,1,2,20,1),(44,2,20,2,0,752,0),(44,2,20,2,1,752,1)]]

def d0_147 : PL :=
  [(45,2,20,646)]

def d0_148 : HL :=
  [[(46,2,20,0,1,7,0),(46,2,20,0,2,7,0),(46,2,20,1,0,17,0),(46,2,20,1,2,17,1),(46,2,20,2,0,559,0),(46,2,20,2,1,559,1)]]

def d0_149 : PL :=
  [(48,2,20,426),(49,2,20,375),(50,2,20,333),(52,2,20,265),(54,2,20,215),(56,2,20,177),(57,2,20,162),
   (58,2,20,148),(60,2,20,125),(61,2,20,116),(62,2,20,107),(64,2,20,93),(66,2,20,81),(68,2,20,71),(70,2,20,63),
   (72,2,20,56),(73,2,20,53),(74,2,20,51),(76,2,20,46),(78,2,20,42),(80,2,20,38),(81,2,20,36),(82,2,20,35),
   (84,2,20,32),(85,2,20,31),(86,2,20,30),(88,2,20,27),(90,2,20,25),(92,2,20,24),(93,2,20,23),(94,2,20,22),
   (96,2,20,21),(100,2,20,18),(102,2,20,17),(105,2,20,16),(106,2,20,16),(108,2,20,15),(110,2,20,14),(112,2,20,14),
   (114,2,20,13),(117,2,20,12),(118,2,20,12),(120,2,20,11),(121,2,20,11),(122,2,20,11),(124,2,20,11),
   (126,2,20,10),(128,2,20,10),(130,2,20,9),(132,2,20,9),(133,2,20,9),(136,2,20,9),(138,2,20,8),(140,2,20,8),
   (141,2,20,8),(142,2,20,8),(144,2,20,8),(145,2,20,7),(148,2,20,7),(150,2,20,7),(154,2,20,7),(156,2,20,6),
   (157,2,20,6),(158,2,20,6),(160,2,20,6),(162,2,20,6),(165,2,20,6),(166,2,20,6),(168,2,20,6),(172,2,20,5),
   (176,2,20,5),(177,2,20,5),(178,2,20,5),(180,2,20,5),(182,2,20,5),(184,2,20,5),(186,2,20,5),(190,2,20,5),
   (192,2,20,4),(196,2,20,4),(198,2,20,4),(200,2,20,4),(202,2,20,4),(204,2,20,4),(208,2,20,4),(210,2,20,4),
   (212,2,20,4),(214,2,20,4),(216,2,20,4),(218,2,20,4),(220,2,20,4),(222,2,20,4),(226,2,20,3),(228,2,20,3),
   (232,2,20,3),(234,2,20,3),(236,2,20,3),(238,2,20,3),(240,2,20,3),(246,2,20,3),(248,2,20,3),(250,2,20,3),
   (252,2,20,3),(256,2,20,3),(258,2,20,3),(262,2,20,3),(264,2,20,3),(266,2,20,3),(268,2,20,3),(270,2,20,3),
   (276,2,20,3),(280,2,20,3)]

def d0_150 : HL :=
  [[(21,2,21,0,2,61,0),(21,2,21,0,1,61,0),(21,2,21,1,2,572,1),(21,2,21,1,0,572,0),(21,2,21,2,1,1451,1)],
   [(21,2,22,0,2,98,0),(21,2,22,0,1,98,0),(21,2,22,1,2,926,1),(21,2,22,1,0,926,0),(21,2,22,2,1,1517,1),(22,2,21,2,1,1517,1)],
   [(21,2,24,0,2,90,0),(21,2,24,0,1,90,0),(24,2,21,1,0,220,0),(24,2,21,1,2,220,1),(21,2,24,2,1,1649,1),(24,2,21,2,1,1649,1)],
   [(25,2,21,0,1,28,0),(25,2,21,0,2,28,0),(25,2,21,1,0,171,0),(25,2,21,1,2,171,1),(21,2,25,2,1,1715,1),(25,2,21,2,1,1715,1)]]

def d0_151 : HL :=
  [[(21,2,26,0,2,82,0),(21,2,26,0,1,82,0),(26,2,21,1,0,136,0),(26,2,21,1,2,136,1),(21,2,26,2,1,1781,1),(26,2,21,2,1,1781,1)],
   [(27,2,21,0,1,21,0),(27,2,21,0,2,21,0),(27,2,21,1,0,110,0),(27,2,21,1,2,110,1),(21,2,27,2,1,1847,1),(27,2,21,2,1,1847,1)],
   [(28,2,21,0,1,18,0),(28,2,21,0,2,18,0),(28,2,21,1,0,91,0),(28,2,21,1,2,91,1),(21,2,28,2,1,1913,1),(28,2,21,2,1,1913,1)],
   [(30,2,21,0,1,15,0),(30,2,21,0,2,15,0),(30,2,21,1,0,65,0),(30,2,21,1,2,65,1),(21,2,30,2,1,2045,1),(30,2,21,2,1,2045,1)]]

def d0_152 : HL :=
  [[(31,2,21,0,1,13,0),(31,2,21,0,2,13,0),(31,2,21,1,0,56,0),(31,2,21,1,2,56,1),(21,2,31,2,1,2111,1),(31,2,21,2,1,2111,1)],
   [(32,2,21,0,1,12,0),(32,2,21,0,2,12,0),(32,2,21,1,0,49,0),(32,2,21,1,2,49,1),(21,2,32,2,1,2177,1),(32,2,21,2,1,2177,1)],
   [(33,2,21,0,1,11,0),(33,2,21,0,2,11,0),(33,2,21,1,0,43,0),(33,2,21,1,2,43,1),(21,2,33,2,1,2243,1),(33,2,21,2,1,2243,1)],
   [(34,2,21,0,1,10,0),(34,2,21,0,2,10,0),(34,2,21,1,0,38,0),(34,2,21,1,2,38,1),(21,2,34,2,1,2309,1),(34,2,21,2,1,2309,1)]]

def d0_153 : HL :=
  [[(36,2,21,0,1,9,0),(36,2,21,0,2,9,0),(36,2,21,1,0,31,0),(36,2,21,1,2,31,1),(21,2,36,2,1,2441,1),(36,2,21,2,1,2441,1)],
   [(37,2,21,0,1,8,0),(37,2,21,0,2,8,0),(37,2,21,1,0,28,0),(37,2,21,1,2,28,1),(37,2,21,2,0,2239,0),(37,2,21,2,1,2239,1)],
   [(38,2,21,0,1,8,0),(38,2,21,0,2,8,0),(38,2,21,1,0,25,0),(38,2,21,1,2,25,1),(21,2,38,2,1,2573,1),(38,2,21,2,1,1804,1)],
   [(40,2,21,0,1,7,0),(40,2,21,0,2,7,0),(40,2,21,1,0,21,0),(40,2,21,1,2,21,1),(21,2,40,2,1,2705,1),(40,2,21,2,1,1215,1)]]

def d0_154 : HL :=
  [[(42,2,21,0,1,6,0),(42,2,21,0,2,6,0),(42,2,21,1,0,18,0),(42,2,21,1,2,18,1),(42,2,21,2,0,853,0),(42,2,21,2,1,853,1)],
   [(44,2,21,0,1,6,0),(44,2,21,0,2,6,0),(44,2,21,1,0,16,0),(44,2,21,1,2,16,1),(44,2,21,2,0,620,0),(44,2,21,2,1,620,1)]]

def d0_155 : PL :=
  [(45,2,21,535),(46,2,21,465),(48,2,21,358),(49,2,21,317),(50,2,21,282),(52,2,21,226),(54,2,21,185),
   (56,2,21,153),(57,2,21,140),(58,2,21,129),(60,2,21,109),(61,2,21,101),(62,2,21,94),(64,2,21,82),(66,2,21,72),
   (68,2,21,63),(70,2,21,56),(72,2,21,50),(73,2,21,48),(74,2,21,45),(76,2,21,41),(78,2,21,37),(80,2,21,34),
   (81,2,21,33),(82,2,21,31),(84,2,21,29),(85,2,21,28),(86,2,21,27),(88,2,21,25),(90,2,21,23),(92,2,21,22),
   (93,2,21,21),(94,2,21,20),(96,2,21,19),(100,2,21,17),(102,2,21,16),(105,2,21,15),(106,2,21,15),(108,2,21,14),
   (110,2,21,13),(112,2,21,13),(114,2,21,12),(117,2,21,11),(118,2,21,11),(120,2,21,11),(121,2,21,10),
   (122,2,21,10),(124,2,21,10),(126,2,21,10),(128,2,21,9),(130,2,21,9),(132,2,21,9),(133,2,21,8),(136,2,21,8),
   (138,2,21,8),(140,2,21,8),(141,2,21,7),(142,2,21,7),(144,2,21,7),(145,2,21,7),(148,2,21,7),(150,2,21,7),
   (154,2,21,6),(156,2,21,6),(157,2,21,6),(158,2,21,6),(160,2,21,6),(162,2,21,6),(165,2,21,5),(166,2,21,5),
   (168,2,21,5),(172,2,21,5),(176,2,21,5),(178,2,21,5),(180,2,21,5),(182,2,21,5),(184,2,21,5),(186,2,21,4),
   (190,2,21,4),(192,2,21,4),(196,2,21,4),(198,2,21,4),(200,2,21,4),(202,2,21,4),(204,2,21,4),(208,2,21,4),
   (210,2,21,4),(212,2,21,4),(214,2,21,4),(216,2,21,4),(218,2,21,3),(220,2,21,3),(222,2,21,3),(226,2,21,3),
   (228,2,21,3),(232,2,21,3),(234,2,21,3),(236,2,21,3),(238,2,21,3),(240,2,21,3),(246,2,21,3),(248,2,21,3),
   (250,2,21,3),(252,2,21,3),(256,2,21,3),(258,2,21,3),(21,2,262,16),(21,2,264,14),(21,2,266,12),(21,2,268,11),
   (21,2,270,9),(21,2,276,6),(21,2,280,5)]

def d0_156 : HL :=
  [[(22,2,22,0,2,75,0),(22,2,22,0,1,75,0),(22,2,22,1,2,630,1),(22,2,22,1,0,630,0),(22,2,22,2,1,1586,1)],
   [(24,2,22,0,1,49,0),(24,2,22,0,2,49,0),(24,2,22,1,0,330,0),(24,2,22,1,2,330,1),(22,2,24,2,1,1724,1),(24,2,22,2,1,1724,1)],
   [(25,2,22,0,1,41,0),(25,2,22,0,2,41,0),(25,2,22,1,0,250,0),(25,2,22,1,2,250,1),(22,2,25,2,1,1793,1),(25,2,22,2,1,1793,1)],
   [(26,2,22,0,1,34,0),(26,2,22,0,2,34,0),(26,2,22,1,0,195,0),(26,2,22,1,2,195,1),(22,2,26,2,1,1862,1),(26,2,22,2,1,1862,1)]]

def d0_157 : HL :=
  [[(27,2,22,0,1,30,0),(27,2,22,0,2,30,0),(27,2,22,1,0,156,0),(27,2,22,1,2,156,1),(22,2,27,2,1,1931,1),(27,2,22,2,1,1931,1)],
   [(28,2,22,0,1,26,0),(28,2,22,0,2,26,0),(28,2,22,1,0,127,0),(28,2,22,1,2,127,1),(22,2,28,2,1,2000,1),(28,2,22,2,1,2000,1)],
   [(30,2,22,0,1,20,0),(30,2,22,0,2,20,0),(30,2,22,1,0,88,0),(30,2,22,1,2,88,1),(22,2,30,2,1,2138,1),(30,2,22,2,1,2138,1)],
   [(31,2,22,0,1,18,0),(31,2,22,0,2,18,0),(31,2,22,1,0,75,0),(31,2,22,1,2,75,1),(22,2,31,2,1,2207,1),(31,2,22,2,1,2207,1)]]

def d0_158 : HL :=
  [[(32,2,22,0,1,16,0),(32,2,22,0,2,16,0),(32,2,22,1,0,65,0),(32,2,22,1,2,65,1),(22,2,32,2,1,2276,1),(32,2,22,2,1,2276,1)],
   [(33,2,22,0,1,15,0),(33,2,22,0,2,15,0),(33,2,22,1,0,56,0),(33,2,22,1,2,56,1),(22,2,33,2,1,2345,1),(33,2,22,2,1,2345,1)],
   [(34,2,22,0,1,13,0),(34,2,22,0,2,13,0),(34,2,22,1,0,49,0),(34,2,22,1,2,49,1),(22,2,34,2,1,2414,1),(34,2,22,2,1,2414,1)],
   [(36,2,22,0,1,11,0),(36,2,22,0,2,11,0),(36,2,22,1,0,39,0),(36,2,22,1,2,39,1),(22,2,36,2,1,2552,1),(36,2,22,2,1,2552,1)]]

def d0_159 : HL :=
  [[(37,2,22,0,1,11,0),(37,2,22,0,2,11,0),(37,2,22,1,0,35,0),(37,2,22,1,2,35,1),(37,2,22,2,0,2893,0),(37,2,22,2,1,2621,1)],
   [(38,2,22,0,1,10,0),(38,2,22,0,2,10,0),(38,2,22,1,0,32,0),(38,2,22,1,2,32,1),(38,2,22,2,0,2313,0),(38,2,22,2,1,2313,1)],
   [(40,2,22,0,1,9,0),(40,2,22,0,2,9,0),(40,2,22,1,0,26,0),(40,2,22,1,2,26,1),(40,2,22,2,0,1535,0),(40,2,22,2,1,1535,1)],
   [(42,2,22,0,1,8,0),(42,2,22,0,2,8,0),(42,2,22,1,0,22,0),(42,2,22,1,2,22,1),(42,2,22,2,0,1063,0),(42,2,22,2,1,1063,1)]]

def d0_160 : HL :=
  [[(44,2,22,0,1,7,0),(44,2,22,0,2,7,0),(44,2,22,1,0,19,0),(44,2,22,1,2,19,1),(44,2,22,2,0,765,0),(44,2,22,2,1,765,1)]]

def d0_161 : PL :=
  [(45,2,22,656)]

def d0_162 : HL :=
  [[(46,2,22,0,1,6,0),(46,2,22,0,2,6,0),(46,2,22,1,0,17,0),(46,2,22,1,2,17,1),(46,2,22,2,0,567,0),(46,2,22,2,1,567,1)]]

def d0_163 : PL :=
  [(48,2,22,432),(49,2,22,381),(50,2,22,337),(52,2,22,269),(54,2,22,218),(56,2,22,180),(57,2,22,164),
   (58,2,22,150),(60,2,22,127),(61,2,22,117),(62,2,22,109),(64,2,22,94),(66,2,22,82),(68,2,22,72),(70,2,22,64),
   (72,2,22,57),(73,2,22,54),(74,2,22,51),(76,2,22,46),(78,2,22,42),(80,2,22,38),(81,2,22,37),(82,2,22,35),
   (84,2,22,32),(85,2,22,31),(86,2,22,30),(88,2,22,28),(90,2,22,26),(92,2,22,24),(93,2,22,23),(94,2,22,22),
   (96,2,22,21),(100,2,22,19),(102,2,22,18),(105,2,22,16),(106,2,22,16),(108,2,22,15),(110,2,22,14),(112,2,22,14),
   (114,2,22,13),(117,2,22,12),(118,2,22,12),(120,2,22,11),(121,2,22,11),(122,2,22,11),(124,2,22,11),
   (126,2,22,10),(128,2,22,10),(130,2,22,9),(132,2,22,9),(133,2,22,9),(136,2,22,9),(138,2,22,8),(140,2,22,8),
   (141,2,22,8),(142,2,22,8),(144,2,22,8),(145,2,22,7),(148,2,22,7),(150,2,22,7),(154,2,22,7),(156,2,22,6),
   (157,2,22,6),(158,2,22,6),(160,2,22,6),(162,2,22,6),(165,2,22,6),(166,2,22,6),(168,2,22,6),(172,2,22,5),
   (176,2,22,5),(177,2,22,5),(178,2,22,5),(180,2,22,5),(182,2,22,5),(184,2,22,5),(186,2,22,5),(190,2,22,5),
   (192,2,22,4),(196,2,22,4),(198,2,22,4),(200,2,22,4),(202,2,22,4),(204,2,22,4),(208,2,22,4),(210,2,22,4),
   (212,2,22,4),(214,2,22,4),(216,2,22,4),(218,2,22,4),(220,2,22,4),(222,2,22,4),(226,2,22,3),(228,2,22,3),
   (232,2,22,3),(234,2,22,3),(236,2,22,3),(238,2,22,3),(240,2,22,3),(246,2,22,3),(248,2,22,3),(250,2,22,3),
   (252,2,22,3),(256,2,22,3),(258,2,22,3),(262,2,22,3),(264,2,22,3),(266,2,22,3),(268,2,22,3),(270,2,22,3),
   (276,2,22,3)]

def d0_164 : HL :=
  [[(24,2,24,0,2,45,0),(24,2,24,0,1,45,0),(24,2,24,1,2,313,1),(24,2,24,1,0,313,0),(24,2,24,2,1,1874,1)],
   [(25,2,24,0,1,38,0),(25,2,24,0,2,38,0),(25,2,24,1,0,238,0),(25,2,24,1,2,238,1),(24,2,25,2,1,1949,1),(25,2,24,2,1,1949,1)],
   [(26,2,24,0,1,32,0),(26,2,24,0,2,32,0),(26,2,24,1,0,186,0),(26,2,24,1,2,186,1),(24,2,26,2,1,2024,1),(26,2,24,2,1,2024,1)],
   [(27,2,24,0,1,28,0),(27,2,24,0,2,28,0),(27,2,24,1,0,149,0),(27,2,24,1,2,149,1),(24,2,27,2,1,2099,1),(27,2,24,2,1,2099,1)]]

def d0_165 : HL :=
  [[(28,2,24,0,1,24,0),(28,2,24,0,2,24,0),(28,2,24,1,0,121,0),(28,2,24,1,2,121,1),(24,2,28,2,1,2174,1),(28,2,24,2,1,2174,1)],
   [(30,2,24,0,1,19,0),(30,2,24,0,2,19,0),(30,2,24,1,0,85,0),(30,2,24,1,2,85,1),(24,2,30,2,1,2324,1),(30,2,24,2,1,2324,1)],
   [(31,2,24,0,1,17,0),(31,2,24,0,2,17,0),(31,2,24,1,0,72,0),(31,2,24,1,2,72,1),(24,2,31,2,1,2399,1),(31,2,24,2,1,2399,1)],
   [(32,2,24,0,1,15,0),(32,2,24,0,2,15,0),(32,2,24,1,0,62,0),(32,2,24,1,2,62,1),(24,2,32,2,1,2474,1),(32,2,24,2,1,2474,1)]]

def d0_166 : HL :=
  [[(33,2,24,0,1,14,0),(33,2,24,0,2,14,0),(33,2,24,1,0,54,0),(33,2,24,1,2,54,1),(24,2,33,2,1,2549,1),(33,2,24,2,1,2549,1)],
   [(34,2,24,0,1,13,0),(34,2,24,0,2,13,0),(34,2,24,1,0,48,0),(34,2,24,1,2,48,1),(24,2,34,2,1,2624,1),(34,2,24,2,1,2624,1)],
   [(36,2,24,0,1,11,0),(36,2,24,0,2,11,0),(36,2,24,1,0,38,0),(36,2,24,1,2,38,1),(24,2,36,2,1,2774,1),(36,2,24,2,1,2774,1)],
   [(37,2,24,0,1,10,0),(37,2,24,0,2,10,0),(37,2,24,1,0,34,0),(37,2,24,1,2,34,1),(37,2,24,2,0,2930,0),(37,2,24,2,1,2849,1)]]

def d0_167 : HL :=
  [[(38,2,24,0,1,10,0),(38,2,24,0,2,10,0),(38,2,24,1,0,31,0),(38,2,24,1,2,31,1),(38,2,24,2,0,2341,0),(38,2,24,2,1,2341,1)],
   [(40,2,24,0,1,8,0),(40,2,24,0,2,8,0),(40,2,24,1,0,26,0),(40,2,24,1,2,26,1),(40,2,24,2,0,1552,0),(40,2,24,2,1,1552,1)],
   [(42,2,24,0,1,8,0),(42,2,24,0,2,8,0),(42,2,24,1,0,22,0),(42,2,24,1,2,22,1),(42,2,24,2,0,1075,0),(42,2,24,2,1,1075,1)],
   [(44,2,24,0,1,7,0),(44,2,24,0,2,7,0),(44,2,24,1,0,19,0),(44,2,24,1,2,19,1),(44,2,24,2,0,772,0),(44,2,24,2,1,772,1)]]

def d0_168 : PL :=
  [(45,2,24,663)]

def d0_169 : HL :=
  [[(46,2,24,0,1,6,0),(46,2,24,0,2,6,0),(46,2,24,1,0,16,0),(46,2,24,1,2,16,1),(46,2,24,2,0,573,0),(46,2,24,2,1,573,1)]]

def d0_170 : PL :=
  [(48,2,24,436),(49,2,24,384),(50,2,24,340),(52,2,24,271),(54,2,24,220),(56,2,24,181),(57,2,24,165),
   (58,2,24,151),(60,2,24,128),(61,2,24,118),(62,2,24,109),(64,2,24,94),(66,2,24,82),(68,2,24,72),(70,2,24,64),
   (72,2,24,57),(73,2,24,54),(74,2,24,51),(76,2,24,46),(78,2,24,42),(80,2,24,38),(81,2,24,37),(82,2,24,35),
   (84,2,24,32),(85,2,24,31),(86,2,24,30),(88,2,24,28),(90,2,24,26),(92,2,24,24),(93,2,24,23),(94,2,24,22),
   (96,2,24,21),(100,2,24,19),(102,2,24,18),(105,2,24,16),(106,2,24,16),(108,2,24,15),(110,2,24,14),(112,2,24,14),
   (114,2,24,13),(117,2,24,12),(118,2,24,12),(120,2,24,12),(121,2,24,11),(122,2,24,11),(124,2,24,11),
   (126,2,24,10),(128,2,24,10),(130,2,24,10),(132,2,24,9),(133,2,24,9),(136,2,24,9),(138,2,24,8),(140,2,24,8),
   (141,2,24,8),(142,2,24,8),(144,2,24,8),(145,2,24,8),(148,2,24,7),(150,2,24,7),(154,2,24,7),(156,2,24,6),
   (157,2,24,6),(158,2,24,6),(160,2,24,6),(162,2,24,6),(165,2,24,6),(166,2,24,6),(168,2,24,6),(172,2,24,5),
   (176,2,24,5),(177,2,24,5),(178,2,24,5),(180,2,24,5),(182,2,24,5),(184,2,24,5),(186,2,24,5),(190,2,24,5),
   (192,2,24,4),(196,2,24,4),(198,2,24,4),(200,2,24,4),(202,2,24,4),(204,2,24,4),(208,2,24,4),(210,2,24,4),
   (212,2,24,4),(214,2,24,4),(216,2,24,4),(218,2,24,4),(220,2,24,4),(222,2,24,4),(226,2,24,3),(228,2,24,3),
   (232,2,24,3),(234,2,24,3),(236,2,24,3),(238,2,24,3),(240,2,24,3),(246,2,24,3),(248,2,24,3),(250,2,24,3),
   (252,2,24,3),(256,2,24,3),(258,2,24,3),(262,2,24,3),(264,2,24,3),(266,2,24,3),(268,2,24,3),(270,2,24,3),
   (276,2,24,3)]

def d0_171 : HL :=
  [[(25,2,25,0,2,22,0),(25,2,25,0,1,22,0),(25,2,25,1,2,139,1),(25,2,25,1,0,139,0),(25,2,25,2,1,2027,1)],
   [(25,2,26,0,2,35,0),(25,2,26,0,1,35,0),(25,2,26,1,2,226,1),(25,2,26,1,0,226,0),(25,2,26,2,1,2105,1),(26,2,25,2,1,2105,1)],
   [(25,2,27,0,2,19,0),(25,2,27,0,1,19,0),(27,2,25,1,0,91,0),(27,2,25,1,2,91,1),(25,2,27,2,1,2183,1),(27,2,25,2,1,2183,1)],
   [(25,2,28,0,2,33,0),(25,2,28,0,1,33,0),(25,2,28,1,2,213,1),(25,2,28,1,0,213,0),(25,2,28,2,1,2261,1),(28,2,25,2,1,2261,1)]]

def d0_172 : HL :=
  [[(25,2,30,0,2,30,0),(25,2,30,0,1,30,0),(30,2,25,1,0,55,0),(30,2,25,1,2,55,1),(25,2,30,2,1,2417,1),(30,2,25,2,1,2417,1)],
   [(31,2,25,0,1,11,0),(31,2,25,0,2,11,0),(31,2,25,1,0,48,0),(31,2,25,1,2,48,1),(25,2,31,2,1,2495,1),(31,2,25,2,1,2495,1)],
   [(25,2,32,0,2,28,0),(25,2,32,0,1,28,0),(32,2,25,1,0,42,0),(32,2,25,1,2,42,1),(25,2,32,2,1,2573,1),(32,2,25,2,1,2573,1)],
   [(33,2,25,0,1,9,0),(33,2,25,0,2,9,0),(33,2,25,1,0,37,0),(33,2,25,1,2,37,1),(25,2,33,2,1,2651,1),(33,2,25,2,1,2651,1)]]

def d0_173 : HL :=
  [[(25,2,34,0,2,26,0),(25,2,34,0,1,26,0),(34,2,25,1,0,33,0),(34,2,25,1,2,33,1),(25,2,34,2,1,2729,1),(34,2,25,2,1,2729,1)],
   [(25,2,36,0,2,24,0),(25,2,36,0,1,24,0),(36,2,25,1,0,27,0),(36,2,25,1,2,27,1),(25,2,36,2,1,2885,1),(36,2,25,2,1,2701,1)]]

def d0_174 : PL :=
  [(37,2,25,2150)]

def d0_175 : HL :=
  [[(25,2,38,0,2,22,0),(25,2,38,0,1,22,0),(38,2,25,1,0,22,0),(38,2,25,1,2,22,1),(25,2,38,2,1,3041,1),(38,2,25,2,1,1735,1)],
   [(25,2,40,0,2,20,0),(25,2,40,0,1,20,0),(40,2,25,1,0,19,0),(40,2,25,1,2,19,1),(40,2,25,2,0,1171,0),(40,2,25,2,1,1171,1)],
   [(25,2,42,0,2,18,0),(25,2,42,0,1,18,0),(42,2,25,1,0,16,0),(42,2,25,1,2,16,1),(42,2,25,2,0,824,0),(42,2,25,2,1,824,1)],
   [(25,2,44,0,2,16,0),(25,2,44,0,1,16,0),(44,2,25,1,0,14,0),(44,2,25,1,2,14,1),(44,2,25,2,0,600,0),(44,2,25,2,1,600,1)]]

def d0_176 : PL :=
  [(45,2,25,518),(46,2,25,451),(48,2,25,347),(49,2,25,307),(50,2,25,274),(52,2,25,220),(54,2,25,180),
   (56,2,25,149),(57,2,25,137),(58,2,25,126),(60,2,25,107),(61,2,25,99),(62,2,25,92),(64,2,25,80),(66,2,25,70),
   (68,2,25,62),(70,2,25,55),(72,2,25,49),(73,2,25,47),(74,2,25,45),(76,2,25,40),(78,2,25,37),(80,2,25,34),
   (81,2,25,32),(82,2,25,31),(84,2,25,29),(85,2,25,27),(86,2,25,26),(88,2,25,25),(90,2,25,23),(92,2,25,21),
   (93,2,25,21),(94,2,25,20),(96,2,25,19),(100,2,25,17),(102,2,25,16),(105,2,25,15),(106,2,25,14),(108,2,25,14),
   (110,2,25,13),(112,2,25,12),(114,2,25,12),(117,2,25,11),(118,2,25,11),(120,2,25,11),(121,2,25,10),
   (122,2,25,10),(124,2,25,10),(126,2,25,9),(128,2,25,9),(130,2,25,9),(132,2,25,8),(133,2,25,8),(136,2,25,8),
   (138,2,25,8),(140,2,25,7),(141,2,25,7),(142,2,25,7),(144,2,25,7),(145,2,25,7),(148,2,25,7),(150,2,25,7),
   (154,2,25,6),(156,2,25,6),(157,2,25,6),(158,2,25,6),(160,2,25,6),(162,2,25,6),(165,2,25,5),(166,2,25,5),
   (168,2,25,5),(172,2,25,5),(176,2,25,5),(178,2,25,5),(180,2,25,5),(182,2,25,5),(184,2,25,5),(186,2,25,4),
   (190,2,25,4),(192,2,25,4),(196,2,25,4),(198,2,25,4),(200,2,25,4),(202,2,25,4),(204,2,25,4),(208,2,25,4),
   (210,2,25,4),(212,2,25,4),(214,2,25,4),(216,2,25,4),(218,2,25,3),(220,2,25,3),(222,2,25,3),(226,2,25,3),
   (228,2,25,3),(232,2,25,3),(234,2,25,3),(236,2,25,3),(238,2,25,3),(240,2,25,3),(246,2,25,3),(248,2,25,3),
   (250,2,25,3),(252,2,25,3),(25,2,256,16),(25,2,258,14),(25,2,262,11),(25,2,264,10),(25,2,266,9),(25,2,268,8),
   (25,2,270,7),(25,2,276,5)]

def d0_177 : HL :=
  [[(26,2,26,0,2,30,0),(26,2,26,0,1,30,0),(26,2,26,1,2,177,1),(26,2,26,1,0,177,0),(26,2,26,2,1,2186,1)]]

def d0_178 : PL :=
  [(27,2,26,84316)]

def d0_179 : HL :=
  [[(26,2,28,0,2,28,0),(26,2,28,0,1,28,0),(28,2,26,1,0,116,0),(28,2,26,1,2,116,1),(26,2,28,2,1,2348,1),(28,2,26,2,1,2348,1)],
   [(30,2,26,0,1,18,0),(30,2,26,0,2,18,0),(30,2,26,1,0,81,0),(30,2,26,1,2,81,1),(26,2,30,2,1,2510,1),(30,2,26,2,1,2510,1)]]

def d0_180 : PL :=
  [(31,2,26,16206)]

def d0_181 : HL :=
  [[(32,2,26,0,1,15,0),(32,2,26,0,2,15,0),(32,2,26,1,0,60,0),(32,2,26,1,2,60,1),(26,2,32,2,1,2672,1),(32,2,26,2,1,2672,1)]]

def d0_182 : PL :=
  [(33,2,26,8473)]

def d0_183 : HL :=
  [[(34,2,26,0,1,12,0),(34,2,26,0,2,12,0),(34,2,26,1,0,46,0),(34,2,26,1,2,46,1),(26,2,34,2,1,2834,1),(34,2,26,2,1,2834,1)],
   [(36,2,26,0,1,10,0),(36,2,26,0,2,10,0),(36,2,26,1,0,36,0),(36,2,26,1,2,36,1),(26,2,36,2,1,2996,1),(36,2,26,2,1,2996,1)]]

def d0_184 : PL :=
  [(37,2,26,2948)]

def d0_185 : HL :=
  [[(38,2,26,0,1,9,0),(38,2,26,0,2,9,0),(38,2,26,1,0,30,0),(38,2,26,1,2,30,1),(38,2,26,2,0,2355,0),(38,2,26,2,1,2355,1)],
   [(40,2,26,0,1,8,0),(40,2,26,0,2,8,0),(40,2,26,1,0,25,0),(40,2,26,1,2,25,1),(40,2,26,2,0,1561,0),(40,2,26,2,1,1561,1)],
   [(42,2,26,0,1,7,0),(42,2,26,0,2,7,0),(42,2,26,1,0,21,0),(42,2,26,1,2,21,1),(42,2,26,2,0,1081,0),(42,2,26,2,1,1081,1)],
   [(44,2,26,0,1,7,0),(44,2,26,0,2,7,0),(44,2,26,1,0,18,0),(44,2,26,1,2,18,1),(44,2,26,2,0,776,0),(44,2,26,2,1,776,1)]]

def d0_186 : PL :=
  [(45,2,26,666)]

def d0_187 : HL :=
  [[(46,2,26,0,1,6,0),(46,2,26,0,2,6,0),(46,2,26,1,0,16,0),(46,2,26,1,2,16,1),(46,2,26,2,0,576,0),(46,2,26,2,1,576,1)]]

def d0_188 : PL :=
  [(48,2,26,438),(49,2,26,386),(50,2,26,342),(52,2,26,272),(54,2,26,221),(56,2,26,182),(57,2,26,166),
   (58,2,26,152),(60,2,26,128),(61,2,26,118),(62,2,26,110),(64,2,26,95),(66,2,26,83),(68,2,26,73),(70,2,26,64),
   (72,2,26,57),(73,2,26,54),(74,2,26,52),(76,2,26,47),(78,2,26,42),(80,2,26,39),(81,2,26,37),(82,2,26,35),
   (84,2,26,32),(85,2,26,31),(86,2,26,30),(88,2,26,28),(90,2,26,26),(92,2,26,24),(93,2,26,23),(94,2,26,23),
   (96,2,26,21),(100,2,26,19),(102,2,26,18),(105,2,26,16),(106,2,26,16),(108,2,26,15),(110,2,26,14),(112,2,26,14),
   (114,2,26,13),(117,2,26,12),(118,2,26,12),(120,2,26,12),(121,2,26,11),(122,2,26,11),(124,2,26,11),
   (126,2,26,10),(128,2,26,10),(130,2,26,10),(132,2,26,9),(133,2,26,9),(136,2,26,9),(138,2,26,8),(140,2,26,8),
   (141,2,26,8),(142,2,26,8),(144,2,26,8),(145,2,26,8),(148,2,26,7),(150,2,26,7),(154,2,26,7),(156,2,26,6),
   (157,2,26,6),(158,2,26,6),(160,2,26,6),(162,2,26,6),(165,2,26,6),(166,2,26,6),(168,2,26,6),(172,2,26,5),
   (176,2,26,5),(177,2,26,5),(178,2,26,5),(180,2,26,5),(182,2,26,5),(184,2,26,5),(186,2,26,5),(190,2,26,5),
   (192,2,26,4),(196,2,26,4),(198,2,26,4),(200,2,26,4),(202,2,26,4),(204,2,26,4),(208,2,26,4),(210,2,26,4),
   (212,2,26,4),(214,2,26,4),(216,2,26,4),(218,2,26,4),(220,2,26,4),(222,2,26,4),(226,2,26,3),(228,2,26,3),
   (232,2,26,3),(234,2,26,3),(236,2,26,3),(238,2,26,3),(240,2,26,3),(246,2,26,3),(248,2,26,3),(250,2,26,3),
   (252,2,26,3),(256,2,26,3),(258,2,26,3),(262,2,26,3),(264,2,26,3),(266,2,26,3),(268,2,26,3),(270,2,26,3),
   (276,2,26,3),(27,2,27,50659),(28,2,27,32530),(30,2,27,14916),(31,2,27,10563),(32,2,27,7673),(33,2,27,5701),
   (34,2,27,4323),(36,2,27,2620),(37,2,27,2087),(38,2,27,1685),(40,2,27,1139),(42,2,27,803),(44,2,27,586),
   (45,2,27,506),(46,2,27,440),(48,2,27,340),(49,2,27,301),(50,2,27,268),(52,2,27,216),(54,2,27,176),
   (56,2,27,147),(57,2,27,134),(58,2,27,123),(60,2,27,105),(61,2,27,97),(62,2,27,91),(64,2,27,79),(66,2,27,69),
   (68,2,27,61),(70,2,27,54),(72,2,27,49),(73,2,27,46),(74,2,27,44),(76,2,27,40),(78,2,27,36),(80,2,27,33),
   (81,2,27,32),(82,2,27,31),(84,2,27,28),(85,2,27,27),(86,2,27,26),(88,2,27,24),(90,2,27,23),(92,2,27,21),
   (93,2,27,21),(94,2,27,20),(96,2,27,19),(100,2,27,17),(102,2,27,16),(105,2,27,15),(106,2,27,14),(108,2,27,14),
   (110,2,27,13),(112,2,27,12),(114,2,27,12),(117,2,27,11),(118,2,27,11),(120,2,27,10),(121,2,27,10),
   (122,2,27,10),(124,2,27,10),(126,2,27,9),(128,2,27,9),(130,2,27,9),(132,2,27,8),(133,2,27,8),(136,2,27,8),
   (138,2,27,8),(140,2,27,7),(141,2,27,7),(142,2,27,7),(144,2,27,7),(145,2,27,7),(148,2,27,7),(150,2,27,6),
   (154,2,27,6),(156,2,27,6),(157,2,27,6),(158,2,27,6),(160,2,27,6),(162,2,27,6),(165,2,27,5),(166,2,27,5),
   (168,2,27,5),(172,2,27,5),(176,2,27,5),(178,2,27,5),(180,2,27,5),(182,2,27,5)]

def d0_189 : PL :=
  [(184,2,27,4),(186,2,27,4),(190,2,27,4),(192,2,27,4),(196,2,27,4),(198,2,27,4),(200,2,27,4),(202,2,27,4),
   (204,2,27,4),(208,2,27,4),(210,2,27,4),(212,2,27,4),(214,2,27,4),(216,2,27,3),(218,2,27,3),(220,2,27,3),
   (222,2,27,3),(226,2,27,3),(228,2,27,3),(232,2,27,3),(234,2,27,3),(236,2,27,3),(238,2,27,3),(240,2,27,3),
   (246,2,27,3),(248,2,27,3),(250,2,27,3),(27,2,252,16),(27,2,256,13),(27,2,258,12),(27,2,262,10),(27,2,264,9),
   (27,2,266,8),(27,2,268,7),(27,2,270,7),(27,2,276,5),(28,2,28,52946),(30,2,28,23312),(31,2,28,16217),
   (32,2,28,11587),(33,2,28,8479),(34,2,28,6338),(36,2,28,3745),(37,2,28,2949),(38,2,28,2356),(40,2,28,1562),
   (42,2,28,1081),(44,2,28,777),(45,2,28,666),(46,2,28,576),(48,2,28,439),(49,2,28,386),(50,2,28,342),
   (52,2,28,272),(54,2,28,221),(56,2,28,182),(57,2,28,166),(58,2,28,152),(60,2,28,128),(61,2,28,118),
   (62,2,28,110),(64,2,28,95),(66,2,28,83),(68,2,28,73),(70,2,28,64),(72,2,28,57),(73,2,28,54),(74,2,28,52),
   (76,2,28,47),(78,2,28,42),(80,2,28,39),(81,2,28,37),(82,2,28,35),(84,2,28,32),(85,2,28,31),(86,2,28,30),
   (88,2,28,28),(90,2,28,26),(92,2,28,24),(93,2,28,23),(94,2,28,23),(96,2,28,21),(100,2,28,19),(102,2,28,18),
   (105,2,28,16),(106,2,28,16),(108,2,28,15),(110,2,28,14),(112,2,28,14),(114,2,28,13),(117,2,28,12),
   (118,2,28,12),(120,2,28,12),(121,2,28,11),(122,2,28,11),(124,2,28,11),(126,2,28,10),(128,2,28,10),
   (130,2,28,10),(132,2,28,9),(133,2,28,9),(136,2,28,9),(138,2,28,8),(140,2,28,8),(141,2,28,8),(142,2,28,8),
   (144,2,28,8),(145,2,28,8),(148,2,28,7),(150,2,28,7),(154,2,28,7),(156,2,28,6),(157,2,28,6),(158,2,28,6),
   (160,2,28,6),(162,2,28,6),(165,2,28,6),(166,2,28,6),(168,2,28,6),(172,2,28,5),(176,2,28,5),(177,2,28,5),
   (178,2,28,5),(180,2,28,5),(182,2,28,5),(184,2,28,5),(186,2,28,5),(190,2,28,5),(192,2,28,4),(196,2,28,4),
   (198,2,28,4),(200,2,28,4),(202,2,28,4),(204,2,28,4),(208,2,28,4),(210,2,28,4),(212,2,28,4),(214,2,28,4),
   (216,2,28,4),(218,2,28,4),(220,2,28,4),(222,2,28,4),(226,2,28,3),(228,2,28,3),(232,2,28,3),(234,2,28,3),
   (236,2,28,3),(238,2,28,3),(240,2,28,3),(246,2,28,3),(248,2,28,3),(250,2,28,3),(252,2,28,3),(256,2,28,3),
   (258,2,28,3),(262,2,28,3),(264,2,28,3),(266,2,28,3),(268,2,28,3),(270,2,28,3),(276,2,28,3),(30,2,30,23187),
   (31,2,30,16133),(32,2,30,11530),(33,2,30,8438),(34,2,30,6309),(36,2,30,3729),(37,2,30,2937),(38,2,30,2347),
   (40,2,30,1556),(42,2,30,1077),(44,2,30,774),(45,2,30,664),(46,2,30,574),(48,2,30,437),(49,2,30,385),
   (50,2,30,341),(52,2,30,271),(54,2,30,220),(56,2,30,181),(57,2,30,165),(58,2,30,151),(60,2,30,128),
   (61,2,30,118),(62,2,30,109),(64,2,30,95),(66,2,30,82),(68,2,30,73),(70,2,30,64),(72,2,30,57),(73,2,30,54),
   (74,2,30,51),(76,2,30,46),(78,2,30,42),(80,2,30,38),(81,2,30,37),(82,2,30,35),(84,2,30,32),(85,2,30,31),
   (86,2,30,30)]

def d0_190 : PL :=
  [(88,2,30,28),(90,2,30,26),(92,2,30,24),(93,2,30,23),(94,2,30,23),(96,2,30,21),(100,2,30,19),(102,2,30,18),
   (105,2,30,16),(106,2,30,16),(108,2,30,15),(110,2,30,14),(112,2,30,14),(114,2,30,13),(117,2,30,12),
   (118,2,30,12),(120,2,30,12),(121,2,30,11),(122,2,30,11),(124,2,30,11),(126,2,30,10),(128,2,30,10),
   (130,2,30,10),(132,2,30,9),(133,2,30,9),(136,2,30,9),(138,2,30,8),(140,2,30,8),(141,2,30,8),(142,2,30,8),
   (144,2,30,8),(145,2,30,8),(148,2,30,7),(150,2,30,7),(154,2,30,7),(156,2,30,6),(157,2,30,6),(158,2,30,6),
   (160,2,30,6),(162,2,30,6),(165,2,30,6),(166,2,30,6),(168,2,30,6),(172,2,30,5),(176,2,30,5),(177,2,30,5),
   (178,2,30,5),(180,2,30,5),(182,2,30,5),(184,2,30,5),(186,2,30,5),(190,2,30,5),(192,2,30,4),(196,2,30,4),
   (198,2,30,4),(200,2,30,4),(202,2,30,4),(204,2,30,4),(208,2,30,4),(210,2,30,4),(212,2,30,4),(214,2,30,4),
   (216,2,30,4),(218,2,30,4),(220,2,30,4),(222,2,30,4),(226,2,30,3),(228,2,30,3),(232,2,30,3),(234,2,30,3),
   (236,2,30,3),(238,2,30,3),(240,2,30,3),(246,2,30,3),(248,2,30,3),(250,2,30,3),(252,2,30,3),(256,2,30,3),
   (258,2,30,3),(262,2,30,3),(264,2,30,3),(266,2,30,3),(268,2,30,3),(270,2,30,3),(276,2,30,3),(31,2,31,9636),
   (32,2,31,7024),(33,2,31,5236),(34,2,31,3982),(36,2,31,2426),(37,2,31,1938),(38,2,31,1569),(40,2,31,1065),
   (42,2,31,753),(44,2,31,551),(45,2,31,477),(46,2,31,416),(48,2,31,322),(49,2,31,285),(50,2,31,254),
   (52,2,31,205),(54,2,31,168),(56,2,31,140),(57,2,31,128),(58,2,31,118),(60,2,31,101),(61,2,31,93),(62,2,31,87),
   (64,2,31,76),(66,2,31,66),(68,2,31,59),(70,2,31,52),(72,2,31,47),(73,2,31,45),(74,2,31,42),(76,2,31,39),
   (78,2,31,35),(80,2,31,32),(81,2,31,31),(82,2,31,30),(84,2,31,27),(85,2,31,26),(86,2,31,25),(88,2,31,24),
   (90,2,31,22),(92,2,31,21),(93,2,31,20),(94,2,31,19),(96,2,31,18),(100,2,31,16),(102,2,31,15),(105,2,31,14),
   (106,2,31,14),(108,2,31,13),(110,2,31,13),(112,2,31,12),(114,2,31,12),(117,2,31,11),(118,2,31,11),
   (120,2,31,10),(121,2,31,10),(122,2,31,10),(124,2,31,9),(126,2,31,9),(128,2,31,9),(130,2,31,9),(132,2,31,8),
   (133,2,31,8),(136,2,31,8),(138,2,31,8),(140,2,31,7),(141,2,31,7),(142,2,31,7),(144,2,31,7),(145,2,31,7),
   (148,2,31,7),(150,2,31,6),(154,2,31,6),(156,2,31,6),(157,2,31,6),(158,2,31,6),(160,2,31,6),(162,2,31,6),
   (165,2,31,5),(166,2,31,5),(168,2,31,5),(172,2,31,5),(176,2,31,5),(178,2,31,5),(180,2,31,5),(182,2,31,5),
   (184,2,31,4),(186,2,31,4),(190,2,31,4),(192,2,31,4),(196,2,31,4),(198,2,31,4),(200,2,31,4),(202,2,31,4),
   (204,2,31,4),(208,2,31,4),(210,2,31,4),(212,2,31,4),(214,2,31,4),(216,2,31,3),(218,2,31,3),(220,2,31,3),
   (222,2,31,3),(226,2,31,3),(228,2,31,3),(232,2,31,3),(234,2,31,3),(236,2,31,3),(238,2,31,3),(240,2,31,3),
   (31,2,246,15),(31,2,248,14),(31,2,250,13),(31,2,252,12),(31,2,256,10)]

def d0_191 : PL :=
  [(31,2,258,9),(31,2,262,8),(31,2,264,7),(31,2,266,7),(31,2,268,6),(31,2,270,6),(32,2,32,11415),(33,2,32,8358),
   (34,2,32,6251),(36,2,32,3696),(37,2,32,2912),(38,2,32,2328),(40,2,32,1544),(42,2,32,1070),(44,2,32,769),
   (45,2,32,660),(46,2,32,570),(48,2,32,435),(49,2,32,383),(50,2,32,339),(52,2,32,270),(54,2,32,219),
   (56,2,32,180),(57,2,32,164),(58,2,32,151),(60,2,32,127),(61,2,32,118),(62,2,32,109),(64,2,32,94),(66,2,32,82),
   (68,2,32,72),(70,2,32,64),(72,2,32,57),(73,2,32,54),(74,2,32,51),(76,2,32,46),(78,2,32,42),(80,2,32,38),
   (81,2,32,37),(82,2,32,35),(84,2,32,32),(85,2,32,31),(86,2,32,30),(88,2,32,28),(90,2,32,26),(92,2,32,24),
   (93,2,32,23),(94,2,32,22),(96,2,32,21),(100,2,32,19),(102,2,32,18),(105,2,32,16),(106,2,32,16),(108,2,32,15),
   (110,2,32,14),(112,2,32,14),(114,2,32,13),(117,2,32,12),(118,2,32,12),(120,2,32,11),(121,2,32,11),
   (122,2,32,11),(124,2,32,11),(126,2,32,10),(128,2,32,10),(130,2,32,10),(132,2,32,9),(133,2,32,9),(136,2,32,9),
   (138,2,32,8),(140,2,32,8),(141,2,32,8),(142,2,32,8),(144,2,32,8),(145,2,32,7),(148,2,32,7),(150,2,32,7),
   (154,2,32,7),(156,2,32,6),(157,2,32,6),(158,2,32,6),(160,2,32,6),(162,2,32,6),(165,2,32,6),(166,2,32,6),
   (168,2,32,6),(172,2,32,5),(176,2,32,5),(177,2,32,5),(178,2,32,5),(180,2,32,5),(182,2,32,5),(184,2,32,5),
   (186,2,32,5),(190,2,32,5),(192,2,32,4),(196,2,32,4),(198,2,32,4),(200,2,32,4),(202,2,32,4),(204,2,32,4),
   (208,2,32,4),(210,2,32,4),(212,2,32,4),(214,2,32,4),(216,2,32,4),(218,2,32,4),(220,2,32,4),(222,2,32,4),
   (226,2,32,3),(228,2,32,3),(232,2,32,3),(234,2,32,3),(236,2,32,3),(238,2,32,3),(240,2,32,3),(246,2,32,3),
   (248,2,32,3),(250,2,32,3),(252,2,32,3),(256,2,32,3),(258,2,32,3),(262,2,32,3),(264,2,32,3),(266,2,32,3),
   (268,2,32,3),(270,2,32,3),(33,2,33,4982),(33,2,34,8243),(36,2,33,2321),(37,2,33,1856),(38,2,33,1504),
   (40,2,33,1024),(42,2,33,725),(44,2,33,532),(45,2,33,461),(46,2,33,402),(48,2,33,311),(49,2,33,276),
   (50,2,33,247),(52,2,33,199),(54,2,33,163),(56,2,33,136),(57,2,33,125),(58,2,33,115),(60,2,33,98),(61,2,33,91),
   (62,2,33,85),(64,2,33,74),(66,2,33,65),(68,2,33,58),(70,2,33,51),(72,2,33,46),(73,2,33,44),(74,2,33,42),
   (76,2,33,38),(78,2,33,35),(80,2,33,32),(81,2,33,30),(82,2,33,29),(84,2,33,27),(85,2,33,26),(86,2,33,25),
   (88,2,33,23),(90,2,33,22),(92,2,33,20),(93,2,33,20),(94,2,33,19),(96,2,33,18),(100,2,33,16),(102,2,33,15),
   (105,2,33,14),(106,2,33,14),(108,2,33,13),(110,2,33,12),(112,2,33,12),(114,2,33,11),(117,2,33,11),
   (118,2,33,11),(120,2,33,10),(121,2,33,10),(122,2,33,10),(124,2,33,9),(126,2,33,9),(128,2,33,9),(130,2,33,8),
   (132,2,33,8),(133,2,33,8),(136,2,33,8),(138,2,33,7),(140,2,33,7),(141,2,33,7),(142,2,33,7),(144,2,33,7),
   (145,2,33,7),(148,2,33,6),(150,2,33,6),(154,2,33,6),(156,2,33,6),(157,2,33,6)]

def d0_192 : PL :=
  [(158,2,33,6),(160,2,33,6),(162,2,33,5),(166,2,33,5),(168,2,33,5),(172,2,33,5),(176,2,33,5),(178,2,33,5),
   (180,2,33,5),(182,2,33,4),(184,2,33,4),(186,2,33,4),(190,2,33,4),(192,2,33,4),(196,2,33,4),(198,2,33,4),
   (200,2,33,4),(202,2,33,4),(204,2,33,4),(208,2,33,4),(210,2,33,4),(212,2,33,4),(214,2,33,3),(216,2,33,3),
   (218,2,33,3),(220,2,33,3),(222,2,33,3),(226,2,33,3),(228,2,33,3),(232,2,33,3),(234,2,33,3),(236,2,33,3),
   (238,2,33,3),(240,2,33,3),(33,2,246,13),(33,2,248,12),(33,2,250,12),(33,2,252,11),(33,2,256,9),(33,2,258,9),
   (33,2,262,7),(33,2,264,7),(33,2,266,6),(33,2,268,6),(33,2,270,5),(34,2,34,6168),(36,2,34,3651),(37,2,34,2878),
   (38,2,34,2301),(40,2,34,1527),(42,2,34,1059),(44,2,34,761),(45,2,34,653),(46,2,34,565),(48,2,34,431),
   (49,2,34,379),(50,2,34,336),(52,2,34,268),(54,2,34,217),(56,2,34,179),(57,2,34,163),(58,2,34,149),
   (60,2,34,126),(61,2,34,117),(62,2,34,108),(64,2,34,94),(66,2,34,82),(68,2,34,72),(70,2,34,64),(72,2,34,57),
   (73,2,34,54),(74,2,34,51),(76,2,34,46),(78,2,34,42),(80,2,34,38),(81,2,34,36),(82,2,34,35),(84,2,34,32),
   (85,2,34,31),(86,2,34,30),(88,2,34,28),(90,2,34,26),(92,2,34,24),(93,2,34,23),(94,2,34,22),(96,2,34,21),
   (100,2,34,19),(102,2,34,18),(105,2,34,16),(106,2,34,16),(108,2,34,15),(110,2,34,14),(112,2,34,14),
   (114,2,34,13),(117,2,34,12),(118,2,34,12),(120,2,34,11),(121,2,34,11),(122,2,34,11),(124,2,34,11),
   (126,2,34,10),(128,2,34,10),(130,2,34,9),(132,2,34,9),(133,2,34,9),(136,2,34,9),(138,2,34,8),(140,2,34,8),
   (141,2,34,8),(142,2,34,8),(144,2,34,8),(145,2,34,7),(148,2,34,7),(150,2,34,7),(154,2,34,7),(156,2,34,6),
   (157,2,34,6),(158,2,34,6),(160,2,34,6),(162,2,34,6),(165,2,34,6),(166,2,34,6),(168,2,34,6),(172,2,34,5),
   (176,2,34,5),(177,2,34,5),(178,2,34,5),(180,2,34,5),(182,2,34,5),(184,2,34,5),(186,2,34,5),(190,2,34,5),
   (192,2,34,4),(196,2,34,4),(198,2,34,4),(200,2,34,4),(202,2,34,4),(204,2,34,4),(208,2,34,4),(210,2,34,4),
   (212,2,34,4),(214,2,34,4),(216,2,34,4),(218,2,34,4),(220,2,34,4),(222,2,34,4),(226,2,34,3),(228,2,34,3),
   (232,2,34,3),(234,2,34,3),(236,2,34,3),(238,2,34,3),(240,2,34,3),(246,2,34,3),(248,2,34,3),(250,2,34,3),
   (252,2,34,3),(256,2,34,3),(258,2,34,3),(262,2,34,3),(264,2,34,3),(266,2,34,3),(268,2,34,3),(270,2,34,3),
   (36,2,36,3593),(37,2,36,2834),(38,2,36,2267),(40,2,36,1506),(42,2,36,1045),(44,2,36,752),(45,2,36,645),
   (46,2,36,558),(48,2,36,426),(49,2,36,375),(50,2,36,333),(52,2,36,265),(54,2,36,215),(56,2,36,177),
   (57,2,36,162),(58,2,36,148),(60,2,36,125),(61,2,36,116),(62,2,36,107),(64,2,36,93),(66,2,36,81),(68,2,36,71),
   (70,2,36,63),(72,2,36,56),(73,2,36,53),(74,2,36,51),(76,2,36,46),(78,2,36,42),(80,2,36,38),(81,2,36,36),
   (82,2,36,35),(84,2,36,32),(85,2,36,31),(86,2,36,30),(88,2,36,27),(90,2,36,25)]

def d0_193 : PL :=
  [(92,2,36,24),(93,2,36,23),(94,2,36,22),(96,2,36,21),(100,2,36,18),(102,2,36,17),(105,2,36,16),(106,2,36,16),
   (108,2,36,15),(110,2,36,14),(112,2,36,14),(114,2,36,13),(117,2,36,12),(118,2,36,12),(120,2,36,11),
   (121,2,36,11),(122,2,36,11),(124,2,36,11),(126,2,36,10),(128,2,36,10),(130,2,36,9),(132,2,36,9),(133,2,36,9),
   (136,2,36,9),(138,2,36,8),(140,2,36,8),(141,2,36,8),(142,2,36,8),(144,2,36,8),(145,2,36,7),(148,2,36,7),
   (150,2,36,7),(154,2,36,7),(156,2,36,6),(157,2,36,6),(158,2,36,6),(160,2,36,6),(162,2,36,6),(165,2,36,6),
   (166,2,36,6),(168,2,36,6),(172,2,36,5),(176,2,36,5),(177,2,36,5),(178,2,36,5),(180,2,36,5),(182,2,36,5),
   (184,2,36,5),(186,2,36,5),(190,2,36,5),(192,2,36,4),(196,2,36,4),(198,2,36,4),(200,2,36,4),(202,2,36,4),
   (204,2,36,4),(208,2,36,4),(210,2,36,4),(212,2,36,4),(214,2,36,4),(216,2,36,4),(218,2,36,4),(220,2,36,4),
   (222,2,36,4),(226,2,36,3),(228,2,36,3),(232,2,36,3),(234,2,36,3),(236,2,36,3),(238,2,36,3),(240,2,36,3),
   (246,2,36,3),(248,2,36,3),(250,2,36,3),(252,2,36,3),(256,2,36,3),(258,2,36,3),(262,2,36,3),(264,2,36,3),
   (266,2,36,3),(268,2,36,3),(270,2,36,3),(37,2,37,1685),(37,2,38,2783),(40,2,37,937),(42,2,37,668),(44,2,37,492),
   (45,2,37,427),(46,2,37,373),(48,2,37,290),(49,2,37,258),(50,2,37,230),(52,2,37,187),(54,2,37,154),
   (56,2,37,128),(57,2,37,118),(58,2,37,109),(60,2,37,93),(61,2,37,86),(62,2,37,80),(64,2,37,70),(66,2,37,62),
   (68,2,37,55),(70,2,37,49),(72,2,37,44),(73,2,37,42),(74,2,37,40),(76,2,37,36),(78,2,37,33),(80,2,37,30),
   (81,2,37,29),(82,2,37,28),(84,2,37,26),(85,2,37,25),(86,2,37,24),(88,2,37,22),(90,2,37,21),(92,2,37,20),
   (93,2,37,19),(94,2,37,18),(96,2,37,17),(100,2,37,16),(102,2,37,15),(105,2,37,14),(106,2,37,13),(108,2,37,13),
   (110,2,37,12),(112,2,37,12),(114,2,37,11),(117,2,37,10),(118,2,37,10),(120,2,37,10),(121,2,37,10),(122,2,37,9),
   (124,2,37,9),(126,2,37,9),(128,2,37,9),(130,2,37,8),(132,2,37,8),(133,2,37,8),(136,2,37,7),(138,2,37,7),
   (140,2,37,7),(141,2,37,7),(142,2,37,7),(144,2,37,7),(145,2,37,7),(148,2,37,6),(150,2,37,6),(154,2,37,6),
   (156,2,37,6),(157,2,37,6),(158,2,37,6),(160,2,37,5),(162,2,37,5),(166,2,37,5),(168,2,37,5),(172,2,37,5),
   (176,2,37,5),(178,2,37,5),(180,2,37,4),(182,2,37,4),(184,2,37,4),(186,2,37,4),(190,2,37,4),(192,2,37,4),
   (196,2,37,4),(198,2,37,4),(200,2,37,4),(202,2,37,4),(204,2,37,4),(208,2,37,4),(210,2,37,4),(212,2,37,3),
   (214,2,37,3),(216,2,37,3),(218,2,37,3),(220,2,37,3),(222,2,37,3),(226,2,37,3),(228,2,37,3),(232,2,37,3),
   (37,2,234,16),(37,2,236,15),(37,2,238,14),(37,2,240,13),(37,2,246,11),(37,2,248,10),(37,2,250,9),(37,2,252,9),
   (37,2,256,8),(37,2,258,7),(37,2,262,6),(37,2,264,6),(37,2,266,5),(37,2,268,5),(37,2,270,5),(38,2,38,2227),
   (40,2,38,1481),(42,2,38,1028)]

def d0_194 : PL :=
  [(44,2,38,741),(45,2,38,636),(46,2,38,550),(48,2,38,420),(49,2,38,370),(50,2,38,328),(52,2,38,262),
   (54,2,38,212),(56,2,38,175),(57,2,38,160),(58,2,38,147),(60,2,38,124),(61,2,38,115),(62,2,38,106),(64,2,38,92),
   (66,2,38,80),(68,2,38,71),(70,2,38,63),(72,2,38,56),(73,2,38,53),(74,2,38,50),(76,2,38,45),(78,2,38,41),
   (80,2,38,38),(81,2,38,36),(82,2,38,34),(84,2,38,32),(85,2,38,30),(86,2,38,29),(88,2,38,27),(90,2,38,25),
   (92,2,38,24),(93,2,38,23),(94,2,38,22),(96,2,38,21),(100,2,38,18),(102,2,38,17),(105,2,38,16),(106,2,38,16),
   (108,2,38,15),(110,2,38,14),(112,2,38,13),(114,2,38,13),(117,2,38,12),(118,2,38,12),(120,2,38,11),
   (121,2,38,11),(122,2,38,11),(124,2,38,10),(126,2,38,10),(128,2,38,10),(130,2,38,9),(132,2,38,9),(133,2,38,9),
   (136,2,38,8),(138,2,38,8),(140,2,38,8),(141,2,38,8),(142,2,38,8),(144,2,38,8),(145,2,38,7),(148,2,38,7),
   (150,2,38,7),(154,2,38,7),(156,2,38,6),(157,2,38,6),(158,2,38,6),(160,2,38,6),(162,2,38,6),(165,2,38,6),
   (166,2,38,6),(168,2,38,6),(172,2,38,5),(176,2,38,5),(177,2,38,5),(178,2,38,5),(180,2,38,5),(182,2,38,5),
   (184,2,38,5),(186,2,38,5),(190,2,38,4),(192,2,38,4),(196,2,38,4),(198,2,38,4),(200,2,38,4),(202,2,38,4),
   (204,2,38,4),(208,2,38,4),(210,2,38,4),(212,2,38,4),(214,2,38,4),(216,2,38,4),(218,2,38,4),(220,2,38,4),
   (222,2,38,4),(226,2,38,3),(228,2,38,3),(232,2,38,3),(234,2,38,3),(236,2,38,3),(238,2,38,3),(240,2,38,3),
   (246,2,38,3),(248,2,38,3),(250,2,38,3),(252,2,38,3),(256,2,38,3),(258,2,38,3),(262,2,38,3),(264,2,38,3),
   (266,2,38,3),(268,2,38,3),(270,2,38,3),(40,2,40,1453),(42,2,40,1010),(44,2,40,728),(45,2,40,626),(46,2,40,542),
   (48,2,40,414),(49,2,40,365),(50,2,40,323),(52,2,40,258),(54,2,40,210),(56,2,40,173),(57,2,40,158),
   (58,2,40,145),(60,2,40,123),(61,2,40,113),(62,2,40,105),(64,2,40,91),(66,2,40,79),(68,2,40,70),(70,2,40,62),
   (72,2,40,55),(73,2,40,52),(74,2,40,50),(76,2,40,45),(78,2,40,41),(80,2,40,37),(81,2,40,36),(82,2,40,34),
   (84,2,40,31),(85,2,40,30),(86,2,40,29),(88,2,40,27),(90,2,40,25),(92,2,40,23),(93,2,40,23),(94,2,40,22),
   (96,2,40,21),(100,2,40,18),(102,2,40,17),(105,2,40,16),(106,2,40,16),(108,2,40,15),(110,2,40,14),(112,2,40,13),
   (114,2,40,13),(117,2,40,12),(118,2,40,12),(120,2,40,11),(121,2,40,11),(122,2,40,11),(124,2,40,10),
   (126,2,40,10),(128,2,40,10),(130,2,40,9),(132,2,40,9),(133,2,40,9),(136,2,40,8),(138,2,40,8),(140,2,40,8),
   (141,2,40,8),(142,2,40,8),(144,2,40,7),(145,2,40,7),(148,2,40,7),(150,2,40,7),(154,2,40,7),(156,2,40,6),
   (157,2,40,6),(158,2,40,6),(160,2,40,6),(162,2,40,6),(165,2,40,6),(166,2,40,6),(168,2,40,6),(172,2,40,5),
   (176,2,40,5),(177,2,40,5),(178,2,40,5),(180,2,40,5),(182,2,40,5),(184,2,40,5),(186,2,40,5),(190,2,40,4),
   (192,2,40,4),(196,2,40,4),(198,2,40,4),(200,2,40,4)]

def d0_195 : PL :=
  [(202,2,40,4),(204,2,40,4),(208,2,40,4),(210,2,40,4),(212,2,40,4),(214,2,40,4),(216,2,40,4),(218,2,40,4),
   (220,2,40,4),(222,2,40,4),(226,2,40,3),(228,2,40,3),(232,2,40,3),(234,2,40,3),(236,2,40,3),(238,2,40,3),
   (240,2,40,3),(246,2,40,3),(248,2,40,3),(250,2,40,3),(252,2,40,3),(256,2,40,3),(258,2,40,3),(262,2,40,3),
   (264,2,40,3),(266,2,40,3),(268,2,40,3),(42,2,42,990),(44,2,42,714),(45,2,42,614),(46,2,42,532),(48,2,42,407),
   (49,2,42,359),(50,2,42,318),(52,2,42,254),(54,2,42,206),(56,2,42,170),(57,2,42,156),(58,2,42,143),
   (60,2,42,121),(61,2,42,112),(62,2,42,104),(64,2,42,90),(66,2,42,78),(68,2,42,69),(70,2,42,61),(72,2,42,55),
   (73,2,42,52),(74,2,42,49),(76,2,42,44),(78,2,42,40),(80,2,42,37),(81,2,42,35),(82,2,42,34),(84,2,42,31),
   (85,2,42,30),(86,2,42,29),(88,2,42,27),(90,2,42,25),(92,2,42,23),(93,2,42,22),(94,2,42,22),(96,2,42,20),
   (98,2,42,19),(100,2,42,18),(102,2,42,17),(105,2,42,16),(106,2,42,15),(108,2,42,15),(110,2,42,14),(112,2,42,13),
   (114,2,42,13),(117,2,42,12),(118,2,42,12),(120,2,42,11),(121,2,42,11),(122,2,42,11),(124,2,42,10),
   (126,2,42,10),(128,2,42,10),(130,2,42,9),(132,2,42,9),(133,2,42,9),(136,2,42,8),(138,2,42,8),(140,2,42,8),
   (141,2,42,8),(142,2,42,8),(144,2,42,7),(145,2,42,7),(148,2,42,7),(150,2,42,7),(154,2,42,7),(156,2,42,6),
   (157,2,42,6),(158,2,42,6),(160,2,42,6),(162,2,42,6),(165,2,42,6),(166,2,42,6),(168,2,42,6),(172,2,42,5),
   (176,2,42,5),(177,2,42,5),(178,2,42,5),(180,2,42,5),(182,2,42,5),(184,2,42,5),(186,2,42,5),(190,2,42,4),
   (192,2,42,4),(196,2,42,4),(198,2,42,4),(200,2,42,4),(202,2,42,4),(204,2,42,4),(208,2,42,4),(210,2,42,4),
   (212,2,42,4),(214,2,42,4),(216,2,42,4),(218,2,42,4),(220,2,42,4),(222,2,42,3),(226,2,42,3),(228,2,42,3),
   (232,2,42,3),(234,2,42,3),(236,2,42,3),(238,2,42,3),(240,2,42,3),(246,2,42,3),(248,2,42,3),(250,2,42,3),
   (252,2,42,3),(256,2,42,3),(258,2,42,3),(262,2,42,3),(264,2,42,3),(266,2,42,3),(44,2,44,700),(45,2,44,602),
   (46,2,44,521),(48,2,44,399),(49,2,44,352),(50,2,44,313),(52,2,44,250),(54,2,44,203),(56,2,44,168),
   (57,2,44,153),(58,2,44,141),(60,2,44,119),(61,2,44,110),(62,2,44,102),(64,2,44,89),(66,2,44,77),(68,2,44,68),
   (70,2,44,60),(72,2,44,54),(73,2,44,51),(74,2,44,49),(76,2,44,44),(78,2,44,40),(80,2,44,36),(81,2,44,35),
   (82,2,44,33),(84,2,44,31),(85,2,44,30),(86,2,44,29),(88,2,44,26),(90,2,44,25),(92,2,44,23),(93,2,44,22),
   (94,2,44,22),(96,2,44,20),(98,2,44,19),(100,2,44,18),(102,2,44,17),(105,2,44,16),(106,2,44,15),(108,2,44,15),
   (110,2,44,14),(112,2,44,13),(114,2,44,13),(117,2,44,12),(118,2,44,12),(120,2,44,11),(121,2,44,11),
   (122,2,44,11),(124,2,44,10),(126,2,44,10),(128,2,44,10),(130,2,44,9),(132,2,44,9),(133,2,44,9),(136,2,44,8),
   (138,2,44,8),(140,2,44,8),(141,2,44,8),(142,2,44,8)]

def d0_196 : PL :=
  [(144,2,44,7),(145,2,44,7),(148,2,44,7),(150,2,44,7),(154,2,44,6),(156,2,44,6),(157,2,44,6),(158,2,44,6),
   (160,2,44,6),(162,2,44,6),(165,2,44,6),(166,2,44,6),(168,2,44,5),(172,2,44,5),(176,2,44,5),(177,2,44,5),
   (178,2,44,5),(180,2,44,5),(182,2,44,5),(184,2,44,5),(186,2,44,5),(190,2,44,4),(192,2,44,4),(196,2,44,4),
   (198,2,44,4),(200,2,44,4),(202,2,44,4),(204,2,44,4),(208,2,44,4),(210,2,44,4),(212,2,44,4),(214,2,44,4),
   (216,2,44,4),(218,2,44,4),(220,2,44,4),(222,2,44,3),(226,2,44,3),(228,2,44,3),(232,2,44,3),(234,2,44,3),
   (236,2,44,3),(238,2,44,3),(240,2,44,3),(246,2,44,3),(248,2,44,3),(250,2,44,3),(252,2,44,3),(256,2,44,3),
   (258,2,44,3),(262,2,44,3),(264,2,44,3),(45,2,45,357),(45,2,46,589),(45,2,48,575),(49,2,45,219),(50,2,45,197),
   (52,2,45,160),(54,2,45,133),(56,2,45,112),(57,2,45,103),(58,2,45,95),(60,2,45,82),(61,2,45,76),(62,2,45,71),
   (64,2,45,62),(66,2,45,55),(68,2,45,49),(70,2,45,44),(72,2,45,40),(73,2,45,38),(74,2,45,36),(76,2,45,33),
   (78,2,45,30),(80,2,45,28),(81,2,45,27),(82,2,45,25),(84,2,45,24),(85,2,45,23),(86,2,45,22),(88,2,45,21),
   (90,2,45,19),(92,2,45,18),(93,2,45,17),(94,2,45,17),(96,2,45,16),(98,2,45,15),(100,2,45,14),(102,2,45,14),
   (105,2,45,13),(106,2,45,12),(108,2,45,12),(110,2,45,11),(112,2,45,11),(114,2,45,10),(117,2,45,10),
   (118,2,45,10),(120,2,45,9),(121,2,45,9),(122,2,45,9),(124,2,45,9),(126,2,45,8),(128,2,45,8),(130,2,45,8),
   (132,2,45,8),(133,2,45,7),(136,2,45,7),(138,2,45,7),(140,2,45,7),(141,2,45,7),(142,2,45,6),(144,2,45,6),
   (145,2,45,6),(148,2,45,6),(150,2,45,6),(154,2,45,6),(156,2,45,5),(158,2,45,5),(160,2,45,5),(162,2,45,5),
   (166,2,45,5),(168,2,45,5),(172,2,45,5),(176,2,45,4),(178,2,45,4),(180,2,45,4),(182,2,45,4),(184,2,45,4),
   (186,2,45,4),(190,2,45,4),(192,2,45,4),(196,2,45,4),(198,2,45,4),(200,2,45,4),(202,2,45,4),(204,2,45,4),
   (208,2,45,3),(210,2,45,3),(212,2,45,3),(214,2,45,3),(45,2,216,16),(45,2,218,15),(45,2,220,15),(45,2,222,14),
   (45,2,226,12),(45,2,228,12),(45,2,232,11),(45,2,234,10),(45,2,236,10),(45,2,238,9),(45,2,240,9),(45,2,246,7),
   (45,2,248,7),(45,2,250,7),(45,2,252,6),(45,2,256,6),(45,2,258,5),(45,2,262,5),(45,2,264,5),(46,2,46,511),
   (48,2,46,391),(49,2,46,345),(50,2,46,307),(52,2,46,245),(54,2,46,200),(56,2,46,165),(57,2,46,151),
   (58,2,46,138),(60,2,46,117),(61,2,46,109),(62,2,46,101),(64,2,46,87),(66,2,46,76),(68,2,46,67),(70,2,46,60),
   (72,2,46,53),(73,2,46,51),(74,2,46,48),(76,2,46,43),(78,2,46,39),(80,2,46,36),(81,2,46,35),(82,2,46,33),
   (84,2,46,30),(85,2,46,29),(86,2,46,28),(88,2,46,26),(90,2,46,24),(92,2,46,23),(93,2,46,22),(94,2,46,21),
   (96,2,46,20),(98,2,46,19),(100,2,46,18),(102,2,46,17),(105,2,46,16),(106,2,46,15),(108,2,46,14),(110,2,46,14),
   (112,2,46,13),(114,2,46,13)]

def d0_197 : PL :=
  [(117,2,46,12),(118,2,46,11),(120,2,46,11),(121,2,46,11),(122,2,46,11),(124,2,46,10),(126,2,46,10),(128,2,46,9),
   (130,2,46,9),(132,2,46,9),(133,2,46,9),(136,2,46,8),(138,2,46,8),(140,2,46,8),(141,2,46,8),(142,2,46,8),
   (144,2,46,7),(145,2,46,7),(148,2,46,7),(150,2,46,7),(154,2,46,6),(156,2,46,6),(157,2,46,6),(158,2,46,6),
   (160,2,46,6),(162,2,46,6),(165,2,46,6),(166,2,46,6),(168,2,46,5),(172,2,46,5),(176,2,46,5),(177,2,46,5),
   (178,2,46,5),(180,2,46,5),(182,2,46,5),(184,2,46,5),(186,2,46,5),(190,2,46,4),(192,2,46,4),(196,2,46,4),
   (198,2,46,4),(200,2,46,4),(202,2,46,4),(204,2,46,4),(208,2,46,4),(210,2,46,4),(212,2,46,4),(214,2,46,4),
   (216,2,46,4),(218,2,46,4),(220,2,46,4),(222,2,46,3),(226,2,46,3),(228,2,46,3),(232,2,46,3),(234,2,46,3),
   (236,2,46,3),(238,2,46,3),(240,2,46,3),(246,2,46,3),(248,2,46,3),(250,2,46,3),(252,2,46,3),(256,2,46,3),
   (258,2,46,3),(262,2,46,3),(48,2,48,383),(49,2,48,338),(50,2,48,300),(52,2,48,240),(54,2,48,196),(56,2,48,162),
   (57,2,48,148),(58,2,48,136),(60,2,48,115),(61,2,48,107),(62,2,48,99),(64,2,48,86),(66,2,48,75),(68,2,48,66),
   (70,2,48,59),(72,2,48,53),(73,2,48,50),(74,2,48,47),(76,2,48,43),(78,2,48,39),(80,2,48,36),(81,2,48,34),
   (82,2,48,33),(84,2,48,30),(85,2,48,29),(86,2,48,28),(88,2,48,26),(90,2,48,24),(92,2,48,23),(93,2,48,22),
   (94,2,48,21),(96,2,48,20),(98,2,48,19),(100,2,48,18),(102,2,48,17),(105,2,48,15),(106,2,48,15),(108,2,48,14),
   (110,2,48,14),(112,2,48,13),(114,2,48,12),(117,2,48,12),(118,2,48,11),(120,2,48,11),(121,2,48,11),
   (122,2,48,11),(124,2,48,10),(126,2,48,10),(128,2,48,9),(130,2,48,9),(132,2,48,9),(133,2,48,9),(136,2,48,8),
   (138,2,48,8),(140,2,48,8),(141,2,48,8),(142,2,48,8),(144,2,48,7),(145,2,48,7),(148,2,48,7),(150,2,48,7),
   (154,2,48,6),(156,2,48,6),(157,2,48,6),(158,2,48,6),(160,2,48,6),(162,2,48,6),(165,2,48,6),(166,2,48,6),
   (168,2,48,5),(172,2,48,5),(176,2,48,5),(177,2,48,5),(178,2,48,5),(180,2,48,5),(182,2,48,5),(184,2,48,5),
   (186,2,48,5),(190,2,48,4),(192,2,48,4),(196,2,48,4),(198,2,48,4),(200,2,48,4),(202,2,48,4),(204,2,48,4),
   (208,2,48,4),(210,2,48,4),(212,2,48,4),(214,2,48,4),(216,2,48,4),(218,2,48,4),(220,2,48,3),(222,2,48,3),
   (226,2,48,3),(228,2,48,3),(232,2,48,3),(234,2,48,3),(236,2,48,3),(238,2,48,3),(240,2,48,3),(246,2,48,3),
   (248,2,48,3),(250,2,48,3),(252,2,48,3),(256,2,48,3),(258,2,48,3),(49,2,49,200),(49,2,50,331),(49,2,52,323),
   (49,2,54,315),(56,2,49,103),(57,2,49,95),(58,2,49,88),(60,2,49,76),(61,2,49,71),(62,2,49,66),(64,2,49,58),
   (66,2,49,52),(68,2,49,46),(70,2,49,41),(72,2,49,37),(73,2,49,36),(74,2,49,34),(76,2,49,31),(78,2,49,28),
   (80,2,49,26),(81,2,49,25),(82,2,49,24),(84,2,49,22),(85,2,49,22),(86,2,49,21),(88,2,49,20),(90,2,49,18),
   (92,2,49,17)]

def d0_198 : PL :=
  [(93,2,49,17),(94,2,49,16),(96,2,49,15),(98,2,49,15),(100,2,49,14),(102,2,49,13),(105,2,49,12),(106,2,49,12),
   (108,2,49,11),(110,2,49,11),(112,2,49,10),(114,2,49,10),(117,2,49,9),(118,2,49,9),(120,2,49,9),(121,2,49,9),
   (122,2,49,9),(124,2,49,8),(126,2,49,8),(128,2,49,8),(130,2,49,8),(132,2,49,7),(133,2,49,7),(136,2,49,7),
   (138,2,49,7),(140,2,49,6),(141,2,49,6),(142,2,49,6),(144,2,49,6),(148,2,49,6),(150,2,49,6),(154,2,49,5),
   (156,2,49,5),(158,2,49,5),(160,2,49,5),(162,2,49,5),(166,2,49,5),(168,2,49,5),(172,2,49,4),(176,2,49,4),
   (178,2,49,4),(180,2,49,4),(182,2,49,4),(184,2,49,4),(186,2,49,4),(190,2,49,4),(192,2,49,4),(196,2,49,4),
   (198,2,49,4),(200,2,49,4),(202,2,49,3),(204,2,49,3),(49,2,208,16),(49,2,210,15),(49,2,212,14),(49,2,214,14),
   (49,2,216,13),(49,2,218,12),(49,2,220,12),(49,2,222,11),(49,2,226,10),(49,2,228,10),(49,2,232,9),(49,2,234,9),
   (49,2,236,8),(49,2,238,8),(49,2,240,7),(49,2,246,6),(49,2,248,6),(49,2,250,6),(49,2,252,6),(49,2,256,5),
   (49,2,258,5),(50,2,50,294),(52,2,50,235),(54,2,50,192),(56,2,50,159),(57,2,50,145),(58,2,50,133),(60,2,50,113),
   (61,2,50,105),(62,2,50,97),(64,2,50,84),(66,2,50,74),(68,2,50,65),(70,2,50,58),(72,2,50,52),(73,2,50,49),
   (74,2,50,47),(76,2,50,42),(78,2,50,38),(80,2,50,35),(81,2,50,34),(82,2,50,32),(84,2,50,30),(85,2,50,29),
   (86,2,50,28),(88,2,50,26),(90,2,50,24),(92,2,50,22),(93,2,50,22),(94,2,50,21),(96,2,50,20),(98,2,50,18),
   (100,2,50,17),(102,2,50,16),(105,2,50,15),(106,2,50,15),(108,2,50,14),(110,2,50,13),(112,2,50,13),
   (114,2,50,12),(117,2,50,12),(118,2,50,11),(120,2,50,11),(121,2,50,11),(122,2,50,10),(124,2,50,10),
   (126,2,50,10),(128,2,50,9),(130,2,50,9),(132,2,50,9),(133,2,50,9),(136,2,50,8),(138,2,50,8),(140,2,50,8),
   (141,2,50,8),(142,2,50,7),(144,2,50,7),(145,2,50,7),(148,2,50,7),(150,2,50,7),(154,2,50,6),(156,2,50,6),
   (157,2,50,6),(158,2,50,6),(160,2,50,6),(162,2,50,6),(165,2,50,6),(166,2,50,6),(168,2,50,5),(172,2,50,5),
   (176,2,50,5),(177,2,50,5),(178,2,50,5),(180,2,50,5),(182,2,50,5),(184,2,50,5),(186,2,50,5),(190,2,50,4),
   (192,2,50,4),(196,2,50,4),(198,2,50,4),(200,2,50,4),(202,2,50,4),(204,2,50,4),(208,2,50,4),(210,2,50,4),
   (212,2,50,4),(214,2,50,4),(216,2,50,4),(218,2,50,4),(220,2,50,3),(222,2,50,3),(226,2,50,3),(228,2,50,3),
   (232,2,50,3),(234,2,50,3),(236,2,50,3),(238,2,50,3),(240,2,50,3),(246,2,50,3),(248,2,50,3),(250,2,50,3),
   (252,2,50,3),(256,2,50,3),(258,2,50,3),(52,2,52,230),(54,2,52,188),(56,2,52,156),(57,2,52,143),(58,2,52,131),
   (60,2,52,111),(61,2,52,103),(62,2,52,96),(64,2,52,83),(66,2,52,73),(68,2,52,64),(70,2,52,57),(72,2,52,51),
   (73,2,52,48),(74,2,52,46),(76,2,52,42),(78,2,52,38),(80,2,52,35),(81,2,52,33),(82,2,52,32),(84,2,52,29),
   (85,2,52,28),(86,2,52,27)]

def d0_199 : PL :=
  [(88,2,52,25),(90,2,52,24),(92,2,52,22),(93,2,52,21),(94,2,52,21),(96,2,52,19),(98,2,52,18),(100,2,52,17),
   (102,2,52,16),(105,2,52,15),(106,2,52,15),(108,2,52,14),(110,2,52,13),(112,2,52,13),(114,2,52,12),
   (117,2,52,11),(118,2,52,11),(120,2,52,11),(121,2,52,11),(122,2,52,10),(124,2,52,10),(126,2,52,10),(128,2,52,9),
   (130,2,52,9),(132,2,52,9),(133,2,52,9),(136,2,52,8),(138,2,52,8),(140,2,52,8),(141,2,52,8),(142,2,52,7),
   (144,2,52,7),(145,2,52,7),(148,2,52,7),(150,2,52,7),(154,2,52,6),(156,2,52,6),(157,2,52,6),(158,2,52,6),
   (160,2,52,6),(162,2,52,6),(165,2,52,6),(166,2,52,5),(168,2,52,5),(172,2,52,5),(176,2,52,5),(177,2,52,5),
   (178,2,52,5),(180,2,52,5),(182,2,52,5),(184,2,52,5),(186,2,52,4),(190,2,52,4),(192,2,52,4),(196,2,52,4),
   (198,2,52,4),(200,2,52,4),(202,2,52,4),(204,2,52,4),(208,2,52,4),(210,2,52,4),(212,2,52,4),(214,2,52,4),
   (216,2,52,4),(218,2,52,4),(220,2,52,3),(222,2,52,3),(226,2,52,3),(228,2,52,3),(232,2,52,3),(234,2,52,3),
   (236,2,52,3),(238,2,52,3),(240,2,52,3),(246,2,52,3),(248,2,52,3),(250,2,52,3),(252,2,52,3),(256,2,52,3),
   (54,2,54,184),(56,2,54,152),(57,2,54,140),(58,2,54,128),(60,2,54,109),(61,2,54,101),(62,2,54,94),(64,2,54,82),
   (66,2,54,71),(68,2,54,63),(70,2,54,56),(72,2,54,50),(73,2,54,48),(74,2,54,45),(76,2,54,41),(78,2,54,37),
   (80,2,54,34),(81,2,54,33),(82,2,54,31),(84,2,54,29),(85,2,54,28),(86,2,54,27),(88,2,54,25),(90,2,54,23),
   (92,2,54,22),(93,2,54,21),(94,2,54,20),(96,2,54,19),(98,2,54,18),(100,2,54,17),(102,2,54,16),(105,2,54,15),
   (106,2,54,15),(108,2,54,14),(110,2,54,13),(112,2,54,13),(114,2,54,12),(117,2,54,11),(118,2,54,11),
   (120,2,54,11),(121,2,54,10),(122,2,54,10),(124,2,54,10),(126,2,54,10),(128,2,54,9),(130,2,54,9),(132,2,54,9),
   (133,2,54,8),(136,2,54,8),(138,2,54,8),(140,2,54,8),(141,2,54,7),(142,2,54,7),(144,2,54,7),(145,2,54,7),
   (148,2,54,7),(150,2,54,7),(154,2,54,6),(156,2,54,6),(157,2,54,6),(158,2,54,6),(160,2,54,6),(162,2,54,6),
   (165,2,54,5),(166,2,54,5),(168,2,54,5),(172,2,54,5),(176,2,54,5),(177,2,54,5),(178,2,54,5),(180,2,54,5),
   (182,2,54,5),(184,2,54,5),(186,2,54,4),(190,2,54,4),(192,2,54,4),(196,2,54,4),(198,2,54,4),(200,2,54,4),
   (202,2,54,4),(204,2,54,4),(208,2,54,4),(210,2,54,4),(212,2,54,4),(214,2,54,4),(216,2,54,4),(218,2,54,3),
   (220,2,54,3),(222,2,54,3),(226,2,54,3),(228,2,54,3),(232,2,54,3),(234,2,54,3),(236,2,54,3),(238,2,54,3),
   (240,2,54,3),(246,2,54,3),(248,2,54,3),(250,2,54,3),(252,2,54,3),(56,2,56,149),(57,2,56,137),(58,2,56,126),
   (60,2,56,107),(61,2,56,99),(62,2,56,92),(64,2,56,80),(66,2,56,70),(68,2,56,62),(70,2,56,55),(72,2,56,49),
   (73,2,56,47),(74,2,56,45),(76,2,56,40),(78,2,56,37),(80,2,56,34),(81,2,56,32),(82,2,56,31),(84,2,56,29),
   (85,2,56,27),(86,2,56,26)]

def d0_200 : PL :=
  [(88,2,56,25),(90,2,56,23),(92,2,56,21),(93,2,56,21),(94,2,56,20),(96,2,56,19),(98,2,56,18),(100,2,56,17),
   (102,2,56,16),(105,2,56,15),(106,2,56,14),(108,2,56,14),(110,2,56,13),(112,2,56,12),(114,2,56,12),
   (117,2,56,11),(118,2,56,11),(120,2,56,11),(121,2,56,10),(122,2,56,10),(124,2,56,10),(126,2,56,9),(128,2,56,9),
   (130,2,56,9),(132,2,56,8),(133,2,56,8),(136,2,56,8),(138,2,56,8),(140,2,56,7),(141,2,56,7),(142,2,56,7),
   (144,2,56,7),(145,2,56,7),(148,2,56,7),(150,2,56,7),(154,2,56,6),(156,2,56,6),(157,2,56,6),(158,2,56,6),
   (160,2,56,6),(162,2,56,6),(165,2,56,5),(166,2,56,5),(168,2,56,5),(172,2,56,5),(176,2,56,5),(177,2,56,5),
   (178,2,56,5),(180,2,56,5),(182,2,56,5),(184,2,56,5),(186,2,56,4),(190,2,56,4),(192,2,56,4),(196,2,56,4),
   (198,2,56,4),(200,2,56,4),(202,2,56,4),(204,2,56,4),(208,2,56,4),(210,2,56,4),(212,2,56,4),(214,2,56,4),
   (216,2,56,4),(218,2,56,3),(220,2,56,3),(222,2,56,3),(226,2,56,3),(228,2,56,3),(232,2,56,3),(234,2,56,3),
   (236,2,56,3),(238,2,56,3),(240,2,56,3),(246,2,56,3),(248,2,56,3),(250,2,56,3),(252,2,56,3),(57,2,57,81),
   (57,2,58,134),(57,2,60,131),(61,2,57,61),(57,2,62,128),(57,2,64,125),(57,2,66,121),(68,2,57,40),(70,2,57,36),
   (72,2,57,33),(73,2,57,31),(74,2,57,30),(76,2,57,27),(78,2,57,25),(80,2,57,23),(81,2,57,22),(82,2,57,22),
   (84,2,57,20),(85,2,57,19),(86,2,57,19),(88,2,57,18),(90,2,57,17),(92,2,57,16),(93,2,57,15),(94,2,57,15),
   (96,2,57,14),(98,2,57,13),(100,2,57,13),(102,2,57,12),(105,2,57,11),(106,2,57,11),(108,2,57,10),(110,2,57,10),
   (112,2,57,10),(114,2,57,9),(117,2,57,9),(118,2,57,9),(120,2,57,8),(121,2,57,8),(122,2,57,8),(124,2,57,8),
   (126,2,57,7),(128,2,57,7),(130,2,57,7),(132,2,57,7),(136,2,57,6),(138,2,57,6),(140,2,57,6),(142,2,57,6),
   (144,2,57,6),(148,2,57,5),(150,2,57,5),(154,2,57,5),(156,2,57,5),(57,2,158,28),(57,2,160,27),(57,2,162,26),
   (166,2,57,4),(168,2,57,4),(172,2,57,4),(176,2,57,4),(178,2,57,4),(180,2,57,4),(182,2,57,4),(184,2,57,4),
   (186,2,57,4),(57,2,190,15),(57,2,192,15),(57,2,196,14),(57,2,198,13),(57,2,200,13),(57,2,202,12),(57,2,204,12),
   (57,2,208,11),(57,2,210,11),(57,2,212,10),(57,2,214,10),(57,2,216,9),(57,2,218,9),(57,2,220,9),(57,2,222,8),
   (57,2,226,8),(57,2,228,7),(57,2,232,7),(57,2,234,7),(57,2,236,6),(57,2,238,6),(57,2,240,6),(57,2,246,5),
   (57,2,248,5),(57,2,250,5),(58,2,58,123),(60,2,58,105),(61,2,58,97),(62,2,58,90),(64,2,58,78),(66,2,58,69),
   (68,2,58,61),(70,2,58,54),(72,2,58,49),(73,2,58,46),(74,2,58,44),(76,2,58,40),(78,2,58,36),(80,2,58,33),
   (81,2,58,32),(82,2,58,30),(84,2,58,28),(85,2,58,27),(86,2,58,26),(88,2,58,24),(90,2,58,23),(92,2,58,21),
   (93,2,58,20),(94,2,58,20),(96,2,58,19),(98,2,58,18),(100,2,58,17),(102,2,58,16),(105,2,58,15),(106,2,58,14),
   (108,2,58,14)]

def d0_201 : PL :=
  [(110,2,58,13),(112,2,58,12),(114,2,58,12),(117,2,58,11),(118,2,58,11),(120,2,58,10),(121,2,58,10),
   (122,2,58,10),(124,2,58,10),(126,2,58,9),(128,2,58,9),(130,2,58,9),(132,2,58,8),(133,2,58,8),(136,2,58,8),
   (138,2,58,8),(140,2,58,7),(141,2,58,7),(142,2,58,7),(144,2,58,7),(145,2,58,7),(148,2,58,7),(150,2,58,6),
   (154,2,58,6),(156,2,58,6),(157,2,58,6),(158,2,58,6),(160,2,58,6),(162,2,58,6),(165,2,58,5),(166,2,58,5),
   (168,2,58,5),(172,2,58,5),(176,2,58,5),(177,2,58,5),(178,2,58,5),(180,2,58,5),(182,2,58,5),(184,2,58,4),
   (186,2,58,4),(190,2,58,4),(192,2,58,4),(196,2,58,4),(198,2,58,4),(200,2,58,4),(202,2,58,4),(204,2,58,4),
   (208,2,58,4),(210,2,58,4),(212,2,58,4),(214,2,58,4),(216,2,58,3),(218,2,58,3),(220,2,58,3),(222,2,58,3),
   (226,2,58,3),(228,2,58,3),(232,2,58,3),(234,2,58,3),(236,2,58,3),(238,2,58,3),(240,2,58,3),(246,2,58,3),
   (248,2,58,3),(250,2,58,3),(60,2,60,102),(61,2,60,95),(62,2,60,88),(64,2,60,77),(66,2,60,67),(68,2,60,60),
   (70,2,60,53),(72,2,60,48),(73,2,60,45),(74,2,60,43),(76,2,60,39),(78,2,60,36),(80,2,60,33),(81,2,60,31),
   (82,2,60,30),(84,2,60,28),(85,2,60,27),(86,2,60,26),(88,2,60,24),(90,2,60,22),(92,2,60,21),(93,2,60,20),
   (94,2,60,20),(96,2,60,18),(98,2,60,17),(100,2,60,16),(102,2,60,16),(105,2,60,14),(106,2,60,14),(108,2,60,13),
   (110,2,60,13),(112,2,60,12),(114,2,60,12),(117,2,60,11),(118,2,60,11),(120,2,60,10),(121,2,60,10),
   (122,2,60,10),(124,2,60,10),(126,2,60,9),(128,2,60,9),(130,2,60,9),(132,2,60,8),(133,2,60,8),(136,2,60,8),
   (138,2,60,8),(140,2,60,7),(141,2,60,7),(142,2,60,7),(144,2,60,7),(145,2,60,7),(148,2,60,7),(150,2,60,6),
   (154,2,60,6),(156,2,60,6),(157,2,60,6),(158,2,60,6),(160,2,60,6),(162,2,60,6),(165,2,60,5),(166,2,60,5),
   (168,2,60,5),(172,2,60,5),(176,2,60,5),(177,2,60,5),(178,2,60,5),(180,2,60,5),(182,2,60,5),(184,2,60,4),
   (186,2,60,4),(190,2,60,4),(192,2,60,4),(196,2,60,4),(198,2,60,4),(200,2,60,4),(202,2,60,4),(204,2,60,4),
   (208,2,60,4),(210,2,60,4),(212,2,60,4),(214,2,60,4),(216,2,60,3),(218,2,60,3),(220,2,60,3),(222,2,60,3),
   (226,2,60,3),(228,2,60,3),(232,2,60,3),(234,2,60,3),(236,2,60,3),(238,2,60,3),(240,2,60,3),(246,2,60,3),
   (248,2,60,3),(61,2,61,56),(61,2,62,93),(61,2,64,91),(61,2,66,89),(61,2,68,87),(61,2,70,85),(61,2,72,83),
   (73,2,61,29),(61,2,74,81),(61,2,76,79),(61,2,78,77),(80,2,61,22),(81,2,61,21),(82,2,61,20),(61,2,84,71),
   (85,2,61,18),(86,2,61,18),(88,2,61,17),(90,2,61,16),(92,2,61,15),(93,2,61,14),(94,2,61,14),(96,2,61,13),
   (98,2,61,13),(100,2,61,12),(102,2,61,11),(105,2,61,11),(106,2,61,10),(108,2,61,10),(110,2,61,10),(112,2,61,9),
   (114,2,61,9),(117,2,61,8),(118,2,61,8),(120,2,61,8),(121,2,61,8),(122,2,61,8),(124,2,61,7),(126,2,61,7),
   (128,2,61,7),(61,2,130,36)]

def d0_202 : PL :=
  [(61,2,132,35),(136,2,61,6),(138,2,61,6),(140,2,61,6),(142,2,61,6),(144,2,61,6),(61,2,148,27),(61,2,150,26),
   (61,2,154,24),(61,2,156,23),(61,2,158,23),(61,2,160,22),(61,2,162,21),(166,2,61,4),(168,2,61,4),(172,2,61,4),
   (176,2,61,4),(61,2,178,16),(61,2,180,16),(61,2,182,15),(61,2,184,14),(61,2,186,14),(61,2,190,13),(61,2,192,13),
   (61,2,196,12),(61,2,198,11),(61,2,200,11),(61,2,202,11),(61,2,204,10),(61,2,208,9),(61,2,210,9),(61,2,212,9),
   (61,2,214,8),(61,2,216,8),(61,2,218,8),(61,2,220,8),(61,2,222,7),(61,2,226,7),(61,2,228,7),(61,2,232,6),
   (61,2,234,6),(61,2,236,6),(61,2,238,5),(61,2,240,5),(61,2,246,5),(62,2,62,86),(64,2,62,75),(66,2,62,66),
   (68,2,62,59),(70,2,62,52),(72,2,62,47),(73,2,62,44),(74,2,62,42),(76,2,62,38),(78,2,62,35),(80,2,62,32),
   (81,2,62,31),(82,2,62,30),(84,2,62,27),(85,2,62,26),(86,2,62,25),(88,2,62,24),(90,2,62,22),(92,2,62,21),
   (93,2,62,20),(94,2,62,19),(96,2,62,18),(98,2,62,17),(100,2,62,16),(102,2,62,15),(105,2,62,14),(106,2,62,14),
   (108,2,62,13),(110,2,62,13),(112,2,62,12),(114,2,62,12),(117,2,62,11),(118,2,62,11),(120,2,62,10),
   (121,2,62,10),(122,2,62,10),(124,2,62,9),(126,2,62,9),(128,2,62,9),(130,2,62,9),(132,2,62,8),(133,2,62,8),
   (136,2,62,8),(138,2,62,8),(140,2,62,7),(141,2,62,7),(142,2,62,7),(144,2,62,7),(145,2,62,7),(148,2,62,7),
   (150,2,62,6),(154,2,62,6),(156,2,62,6),(157,2,62,6),(158,2,62,6),(160,2,62,6),(162,2,62,5),(165,2,62,5),
   (166,2,62,5),(168,2,62,5),(172,2,62,5),(176,2,62,5),(177,2,62,5),(178,2,62,5),(180,2,62,5),(182,2,62,4),
   (184,2,62,4),(186,2,62,4),(190,2,62,4),(192,2,62,4),(196,2,62,4),(198,2,62,4),(200,2,62,4),(202,2,62,4),
   (204,2,62,4),(208,2,62,4),(210,2,62,4),(212,2,62,4),(214,2,62,3),(216,2,62,3),(218,2,62,3),(220,2,62,3),
   (222,2,62,3),(226,2,62,3),(228,2,62,3),(232,2,62,3),(234,2,62,3),(236,2,62,3),(238,2,62,3),(240,2,62,3),
   (246,2,62,3),(64,2,64,74),(66,2,64,65),(68,2,64,57),(70,2,64,51),(72,2,64,46),(73,2,64,44),(74,2,64,42),
   (76,2,64,38),(78,2,64,34),(80,2,64,32),(81,2,64,30),(82,2,64,29),(84,2,64,27),(85,2,64,26),(86,2,64,25),
   (88,2,64,23),(90,2,64,22),(92,2,64,20),(93,2,64,20),(94,2,64,19),(96,2,64,18),(98,2,64,17),(100,2,64,16),
   (102,2,64,15),(105,2,64,14),(106,2,64,14),(108,2,64,13),(110,2,64,12),(112,2,64,12),(114,2,64,11),
   (117,2,64,11),(118,2,64,10),(120,2,64,10),(121,2,64,10),(122,2,64,10),(124,2,64,9),(126,2,64,9),(128,2,64,9),
   (130,2,64,8),(132,2,64,8),(133,2,64,8),(136,2,64,8),(138,2,64,7),(140,2,64,7),(141,2,64,7),(142,2,64,7),
   (144,2,64,7),(145,2,64,7),(148,2,64,6),(150,2,64,6),(154,2,64,6),(156,2,64,6),(157,2,64,6),(158,2,64,6),
   (160,2,64,6),(162,2,64,5),(165,2,64,5),(166,2,64,5),(168,2,64,5),(172,2,64,5),(176,2,64,5),(177,2,64,5),
   (178,2,64,5),(180,2,64,5)]

def d0_203 : PL :=
  [(182,2,64,4),(184,2,64,4),(186,2,64,4),(190,2,64,4),(192,2,64,4),(196,2,64,4),(198,2,64,4),(200,2,64,4),
   (202,2,64,4),(204,2,64,4),(208,2,64,4),(210,2,64,4),(212,2,64,4),(214,2,64,3),(216,2,64,3),(218,2,64,3),
   (220,2,64,3),(222,2,64,3),(226,2,64,3),(228,2,64,3),(232,2,64,3),(234,2,64,3),(236,2,64,3),(238,2,64,3),
   (240,2,64,3),(66,2,66,63),(68,2,66,56),(70,2,66,50),(72,2,66,45),(73,2,66,43),(74,2,66,41),(76,2,66,37),
   (78,2,66,34),(80,2,66,31),(81,2,66,30),(82,2,66,29),(84,2,66,26),(85,2,66,25),(86,2,66,25),(88,2,66,23),
   (90,2,66,21),(92,2,66,20),(93,2,66,19),(94,2,66,19),(96,2,66,18),(98,2,66,17),(100,2,66,16),(102,2,66,15),
   (105,2,66,14),(106,2,66,14),(108,2,66,13),(110,2,66,12),(112,2,66,12),(114,2,66,11),(117,2,66,11),
   (118,2,66,10),(120,2,66,10),(121,2,66,10),(122,2,66,10),(124,2,66,9),(126,2,66,9),(128,2,66,9),(130,2,66,8),
   (132,2,66,8),(133,2,66,8),(136,2,66,8),(138,2,66,7),(140,2,66,7),(141,2,66,7),(142,2,66,7),(144,2,66,7),
   (145,2,66,7),(148,2,66,6),(150,2,66,6),(154,2,66,6),(156,2,66,6),(157,2,66,6),(158,2,66,6),(160,2,66,6),
   (162,2,66,5),(165,2,66,5),(166,2,66,5),(168,2,66,5),(172,2,66,5),(176,2,66,5),(177,2,66,5),(178,2,66,5),
   (180,2,66,5),(182,2,66,4),(184,2,66,4),(186,2,66,4),(190,2,66,4),(192,2,66,4),(196,2,66,4),(198,2,66,4),
   (200,2,66,4),(202,2,66,4),(204,2,66,4),(208,2,66,4),(210,2,66,4),(212,2,66,3),(214,2,66,3),(216,2,66,3),
   (218,2,66,3),(220,2,66,3),(222,2,66,3),(226,2,66,3),(228,2,66,3),(232,2,66,3),(234,2,66,3),(236,2,66,3),
   (238,2,66,3),(240,2,66,3),(68,2,68,55),(70,2,68,49),(72,2,68,44),(73,2,68,42),(74,2,68,40),(76,2,68,36),
   (78,2,68,33),(80,2,68,30),(81,2,68,29),(82,2,68,28),(84,2,68,26),(85,2,68,25),(86,2,68,24),(88,2,68,22),
   (90,2,68,21),(92,2,68,20),(93,2,68,19),(94,2,68,18),(96,2,68,17),(98,2,68,16),(100,2,68,16),(102,2,68,15),
   (105,2,68,14),(106,2,68,13),(108,2,68,13),(110,2,68,12),(112,2,68,12),(114,2,68,11),(117,2,68,10),
   (118,2,68,10),(120,2,68,10),(121,2,68,10),(122,2,68,9),(124,2,68,9),(126,2,68,9),(128,2,68,9),(130,2,68,8),
   (132,2,68,8),(133,2,68,8),(136,2,68,8),(138,2,68,7),(140,2,68,7),(141,2,68,7),(142,2,68,7),(144,2,68,7),
   (145,2,68,7),(148,2,68,6),(150,2,68,6),(154,2,68,6),(156,2,68,6),(157,2,68,6),(158,2,68,6),(160,2,68,5),
   (162,2,68,5),(165,2,68,5),(166,2,68,5),(168,2,68,5),(172,2,68,5),(176,2,68,5),(177,2,68,5),(178,2,68,5),
   (180,2,68,4),(182,2,68,4),(184,2,68,4),(186,2,68,4),(190,2,68,4),(192,2,68,4),(196,2,68,4),(198,2,68,4),
   (200,2,68,4),(202,2,68,4),(204,2,68,4),(208,2,68,4),(210,2,68,4),(212,2,68,3),(214,2,68,3),(216,2,68,3),
   (218,2,68,3),(220,2,68,3),(222,2,68,3),(226,2,68,3),(228,2,68,3),(232,2,68,3),(234,2,68,3),(236,2,68,3),
   (238,2,68,3),(70,2,70,48)]

def d0_204 : PL :=
  [(72,2,70,43),(73,2,70,41),(74,2,70,39),(76,2,70,36),(78,2,70,33),(80,2,70,30),(81,2,70,29),(82,2,70,28),
   (84,2,70,26),(85,2,70,25),(86,2,70,24),(88,2,70,22),(90,2,70,21),(92,2,70,19),(93,2,70,19),(94,2,70,18),
   (96,2,70,17),(98,2,70,16),(100,2,70,15),(102,2,70,15),(105,2,70,13),(106,2,70,13),(108,2,70,13),(110,2,70,12),
   (112,2,70,11),(114,2,70,11),(117,2,70,10),(118,2,70,10),(120,2,70,10),(121,2,70,10),(122,2,70,9),(124,2,70,9),
   (126,2,70,9),(128,2,70,8),(130,2,70,8),(132,2,70,8),(133,2,70,8),(136,2,70,7),(138,2,70,7),(140,2,70,7),
   (141,2,70,7),(142,2,70,7),(144,2,70,7),(145,2,70,7),(148,2,70,6),(150,2,70,6),(154,2,70,6),(156,2,70,6),
   (157,2,70,6),(158,2,70,6),(160,2,70,5),(162,2,70,5),(165,2,70,5),(166,2,70,5),(168,2,70,5),(172,2,70,5),
   (176,2,70,5),(177,2,70,5),(178,2,70,5),(180,2,70,4),(182,2,70,4),(184,2,70,4),(186,2,70,4),(190,2,70,4),
   (192,2,70,4),(196,2,70,4),(198,2,70,4),(200,2,70,4),(202,2,70,4),(204,2,70,4),(208,2,70,4),(210,2,70,3),
   (212,2,70,3),(214,2,70,3),(216,2,70,3),(218,2,70,3),(220,2,70,3),(222,2,70,3),(226,2,70,3),(228,2,70,3),
   (232,2,70,3),(234,2,70,3),(236,2,70,3),(72,2,72,42),(73,2,72,40),(74,2,72,38),(76,2,72,35),(78,2,72,32),
   (80,2,72,29),(81,2,72,28),(82,2,72,27),(84,2,72,25),(85,2,72,24),(86,2,72,23),(88,2,72,22),(90,2,72,20),
   (92,2,72,19),(93,2,72,18),(94,2,72,18),(96,2,72,17),(98,2,72,16),(100,2,72,15),(102,2,72,14),(105,2,72,13),
   (106,2,72,13),(108,2,72,12),(110,2,72,12),(112,2,72,11),(114,2,72,11),(117,2,72,10),(118,2,72,10),
   (120,2,72,10),(121,2,72,9),(122,2,72,9),(124,2,72,9),(126,2,72,9),(128,2,72,8),(130,2,72,8),(132,2,72,8),
   (133,2,72,8),(136,2,72,7),(138,2,72,7),(140,2,72,7),(141,2,72,7),(142,2,72,7),(144,2,72,7),(145,2,72,6),
   (148,2,72,6),(150,2,72,6),(154,2,72,6),(156,2,72,6),(157,2,72,6),(158,2,72,5),(160,2,72,5),(162,2,72,5),
   (165,2,72,5),(166,2,72,5),(168,2,72,5),(172,2,72,5),(176,2,72,5),(177,2,72,5),(178,2,72,4),(180,2,72,4),
   (182,2,72,4),(184,2,72,4),(186,2,72,4),(190,2,72,4),(192,2,72,4),(196,2,72,4),(198,2,72,4),(200,2,72,4),
   (202,2,72,4),(204,2,72,4),(208,2,72,4),(210,2,72,3),(212,2,72,3),(214,2,72,3),(216,2,72,3),(218,2,72,3),
   (220,2,72,3),(222,2,72,3),(226,2,72,3),(228,2,72,3),(232,2,72,3),(234,2,72,3),(73,2,73,24),(73,2,74,40),
   (73,2,76,39),(73,2,78,38),(73,2,80,37),(73,2,81,21),(73,2,82,36),(73,2,84,36),(85,2,73,15),(73,2,86,35),
   (73,2,88,34),(73,2,90,33),(73,2,92,32),(93,2,73,12),(73,2,94,32),(73,2,96,31),(73,2,98,30),(73,2,100,30),
   (73,2,102,29),(105,2,73,9),(73,2,106,27),(73,2,108,27),(73,2,110,26),(73,2,112,25),(73,2,114,25),(73,2,118,24),
   (73,2,120,23),(73,2,122,22),(73,2,124,22),(73,2,126,21),(73,2,128,21),(73,2,130,20),(73,2,132,20),
   (73,2,136,19),(73,2,138,18)]

def d0_205 : PL :=
  [(73,2,140,18),(73,2,142,17),(73,2,144,17),(73,2,148,16),(73,2,150,15),(73,2,154,15),(73,2,156,14),
   (73,2,158,14),(73,2,160,13),(73,2,162,13),(73,2,166,12),(73,2,168,12),(73,2,172,11),(73,2,176,11),
   (73,2,178,10),(73,2,180,10),(73,2,182,10),(73,2,184,10),(73,2,186,9),(73,2,190,9),(73,2,192,8),(73,2,196,8),
   (73,2,198,8),(73,2,200,8),(73,2,202,7),(73,2,204,7),(73,2,208,7),(73,2,210,6),(73,2,212,6),(73,2,214,6),
   (73,2,216,6),(73,2,218,6),(73,2,220,6),(73,2,222,5),(73,2,226,5),(73,2,228,5),(73,2,232,5),(74,2,74,38),
   (76,2,74,34),(74,2,78,36),(80,2,74,29),(81,2,74,28),(82,2,74,27),(84,2,74,25),(85,2,74,24),(86,2,74,23),
   (88,2,74,21),(90,2,74,20),(92,2,74,19),(93,2,74,18),(94,2,74,18),(96,2,74,17),(98,2,74,16),(100,2,74,15),
   (102,2,74,14),(105,2,74,13),(106,2,74,13),(108,2,74,12),(110,2,74,12),(112,2,74,11),(114,2,74,11),
   (117,2,74,10),(118,2,74,10),(120,2,74,10),(121,2,74,9),(122,2,74,9),(124,2,74,9),(126,2,74,9),(128,2,74,8),
   (130,2,74,8),(132,2,74,8),(133,2,74,8),(136,2,74,7),(138,2,74,7),(140,2,74,7),(141,2,74,7),(142,2,74,7),
   (144,2,74,6),(145,2,74,6),(148,2,74,6),(150,2,74,6),(154,2,74,6),(156,2,74,6),(157,2,74,6),(158,2,74,5),
   (160,2,74,5),(162,2,74,5),(165,2,74,5),(166,2,74,5),(168,2,74,5),(172,2,74,5),(176,2,74,5),(178,2,74,4),
   (180,2,74,4),(182,2,74,4),(184,2,74,4),(186,2,74,4),(190,2,74,4),(192,2,74,4),(196,2,74,4),(198,2,74,4),
   (200,2,74,4),(202,2,74,4),(204,2,74,4),(208,2,74,3),(210,2,74,3),(212,2,74,3),(214,2,74,3),(216,2,74,3),
   (218,2,74,3),(220,2,74,3),(222,2,74,3),(226,2,74,3),(228,2,74,3),(76,2,76,34),(76,2,78,33),(80,2,76,28),
   (81,2,76,27),(82,2,76,26),(84,2,76,24),(85,2,76,23),(86,2,76,23),(88,2,76,21),(90,2,76,20),(92,2,76,18),
   (93,2,76,18),(94,2,76,17),(96,2,76,16),(98,2,76,15),(100,2,76,15),(102,2,76,14),(105,2,76,13),(106,2,76,13),
   (108,2,76,12),(110,2,76,12),(112,2,76,11),(114,2,76,11),(117,2,76,10),(118,2,76,10),(120,2,76,9),(121,2,76,9),
   (122,2,76,9),(124,2,76,9),(126,2,76,8),(128,2,76,8),(130,2,76,8),(132,2,76,8),(133,2,76,8),(136,2,76,7),
   (138,2,76,7),(140,2,76,7),(141,2,76,7),(142,2,76,7),(144,2,76,6),(145,2,76,6),(148,2,76,6),(150,2,76,6),
   (154,2,76,6),(156,2,76,6),(157,2,76,5),(158,2,76,5),(160,2,76,5),(162,2,76,5),(165,2,76,5),(166,2,76,5),
   (168,2,76,5),(172,2,76,5),(176,2,76,4),(178,2,76,4),(180,2,76,4),(182,2,76,4),(184,2,76,4),(186,2,76,4),
   (190,2,76,4),(192,2,76,4),(196,2,76,4),(198,2,76,4),(200,2,76,4),(202,2,76,4),(204,2,76,4),(208,2,76,3),
   (210,2,76,3),(212,2,76,3),(214,2,76,3),(216,2,76,3),(218,2,76,3),(220,2,76,3),(222,2,76,3),(226,2,76,3),
   (228,2,76,3),(78,2,78,30),(80,2,78,28),(81,2,78,27),(82,2,78,26),(78,2,84,28),(85,2,78,23),(86,2,78,22),
   (88,2,78,21),(90,2,78,19),(92,2,78,18)]

def d0_206 : PL :=
  [(93,2,78,18),(94,2,78,17),(96,2,78,16),(98,2,78,15),(100,2,78,14),(102,2,78,14),(105,2,78,13),(106,2,78,12),
   (108,2,78,12),(110,2,78,11),(112,2,78,11),(114,2,78,10),(117,2,78,10),(118,2,78,10),(120,2,78,9),(121,2,78,9),
   (122,2,78,9),(124,2,78,9),(126,2,78,8),(128,2,78,8),(130,2,78,8),(132,2,78,8),(133,2,78,7),(136,2,78,7),
   (138,2,78,7),(140,2,78,7),(141,2,78,7),(142,2,78,7),(144,2,78,6),(145,2,78,6),(148,2,78,6),(150,2,78,6),
   (154,2,78,6),(156,2,78,5),(157,2,78,5),(158,2,78,5),(160,2,78,5),(162,2,78,5),(165,2,78,5),(166,2,78,5),
   (168,2,78,5),(172,2,78,5),(176,2,78,4),(178,2,78,4),(180,2,78,4),(182,2,78,4),(184,2,78,4),(186,2,78,4),
   (190,2,78,4),(192,2,78,4),(196,2,78,4),(198,2,78,4),(200,2,78,4),(202,2,78,4),(204,2,78,4),(208,2,78,3),
   (210,2,78,3),(212,2,78,3),(214,2,78,3),(216,2,78,3),(218,2,78,3),(220,2,78,3),(222,2,78,3),(226,2,78,3),
   (80,2,80,27),(81,2,80,26),(80,2,82,27),(80,2,84,26),(85,2,80,23),(86,2,80,22),(88,2,80,20),(90,2,80,19),
   (92,2,80,18),(93,2,80,17),(94,2,80,17),(96,2,80,16),(98,2,80,15),(100,2,80,14),(102,2,80,13),(105,2,80,13),
   (106,2,80,12),(108,2,80,12),(110,2,80,11),(112,2,80,11),(114,2,80,10),(117,2,80,10),(118,2,80,9),(120,2,80,9),
   (121,2,80,9),(122,2,80,9),(124,2,80,9),(126,2,80,8),(128,2,80,8),(130,2,80,8),(132,2,80,7),(133,2,80,7)]

/-- The triples of this file: the survivors (2, 2, 2) to (2, 80, 133). -/
def d0_trips : List (ℕ × ℕ × ℕ) :=
  (((((((d0_0.map hardTri ++ (d0_1.map hardTri ++ d0_2.map hardTri)) ++ (d0_3.map hardTri ++ (d0_4.map hardTri
    ++ d0_5.map hardTri))) ++ ((d0_6.map pinTri ++ (d0_7.map hardTri ++ d0_8.map hardTri)) ++ (d0_9.map hardTri ++
    (d0_10.map hardTri ++ d0_11.map hardTri)))) ++ (((d0_12.map hardTri ++ (d0_13.map pinTri ++ d0_14.map
    hardTri)) ++ (d0_15.map hardTri ++ (d0_16.map hardTri ++ d0_17.map hardTri))) ++ ((d0_18.map hardTri ++
    (d0_19.map hardTri ++ d0_20.map pinTri)) ++ ((d0_21.map hardTri ++ d0_22.map hardTri) ++ (d0_23.map hardTri ++
    d0_24.map hardTri))))) ++ ((((d0_25.map hardTri ++ (d0_26.map hardTri ++ d0_27.map hardTri)) ++ (d0_28.map
    pinTri ++ (d0_29.map hardTri ++ d0_30.map pinTri))) ++ ((d0_31.map hardTri ++ (d0_32.map hardTri ++ d0_33.map
    hardTri)) ++ ((d0_34.map hardTri ++ d0_35.map hardTri) ++ (d0_36.map hardTri ++ d0_37.map hardTri)))) ++
    (((d0_38.map hardTri ++ (d0_39.map pinTri ++ d0_40.map hardTri)) ++ (d0_41.map hardTri ++ (d0_42.map hardTri
    ++ d0_43.map hardTri))) ++ ((d0_44.map hardTri ++ (d0_45.map hardTri ++ d0_46.map hardTri)) ++ ((d0_47.map
    hardTri ++ d0_48.map pinTri) ++ (d0_49.map hardTri ++ d0_50.map hardTri)))))) ++ (((((d0_51.map hardTri ++
    (d0_52.map hardTri ++ d0_53.map hardTri)) ++ (d0_54.map hardTri ++ (d0_55.map hardTri ++ d0_56.map hardTri)))
    ++ ((d0_57.map pinTri ++ (d0_58.map hardTri ++ d0_59.map hardTri)) ++ ((d0_60.map hardTri ++ d0_61.map
    hardTri) ++ (d0_62.map hardTri ++ d0_63.map hardTri)))) ++ (((d0_64.map hardTri ++ (d0_65.map hardTri ++
    d0_66.map pinTri)) ++ (d0_67.map hardTri ++ (d0_68.map hardTri ++ d0_69.map hardTri))) ++ ((d0_70.map hardTri
    ++ (d0_71.map hardTri ++ d0_72.map hardTri)) ++ ((d0_73.map hardTri ++ d0_74.map hardTri) ++ (d0_75.map pinTri
    ++ d0_76.map hardTri))))) ++ ((((d0_77.map hardTri ++ (d0_78.map hardTri ++ d0_79.map hardTri)) ++ (d0_80.map
    hardTri ++ (d0_81.map hardTri ++ d0_82.map hardTri))) ++ ((d0_83.map pinTri ++ (d0_84.map hardTri ++ d0_85.map
    hardTri)) ++ ((d0_86.map hardTri ++ d0_87.map hardTri) ++ (d0_88.map hardTri ++ d0_89.map hardTri)))) ++
    (((d0_90.map hardTri ++ (d0_91.map pinTri ++ d0_92.map hardTri)) ++ (d0_93.map hardTri ++ (d0_94.map hardTri
    ++ d0_95.map hardTri))) ++ ((d0_96.map hardTri ++ (d0_97.map hardTri ++ d0_98.map hardTri)) ++ ((d0_99.map
    pinTri ++ d0_100.map hardTri) ++ (d0_101.map hardTri ++ d0_102.map hardTri))))))) ++ ((((((d0_103.map hardTri
    ++ (d0_104.map hardTri ++ d0_105.map hardTri)) ++ (d0_106.map hardTri ++ (d0_107.map pinTri ++ d0_108.map
    hardTri))) ++ ((d0_109.map hardTri ++ (d0_110.map hardTri ++ d0_111.map hardTri)) ++ ((d0_112.map hardTri ++
    d0_113.map hardTri) ++ (d0_114.map pinTri ++ d0_115.map hardTri)))) ++ (((d0_116.map hardTri ++ (d0_117.map
    hardTri ++ d0_118.map hardTri)) ++ (d0_119.map hardTri ++ (d0_120.map hardTri ++ d0_121.map pinTri))) ++
    ((d0_122.map hardTri ++ (d0_123.map hardTri ++ d0_124.map hardTri)) ++ ((d0_125.map hardTri ++ d0_126.map
    hardTri) ++ (d0_127.map hardTri ++ d0_128.map pinTri))))) ++ ((((d0_129.map hardTri ++ (d0_130.map hardTri ++
    d0_131.map hardTri)) ++ (d0_132.map hardTri ++ (d0_133.map hardTri ++ d0_134.map hardTri))) ++ ((d0_135.map
    pinTri ++ (d0_136.map hardTri ++ d0_137.map hardTri)) ++ ((d0_138.map hardTri ++ d0_139.map hardTri) ++
    (d0_140.map hardTri ++ d0_141.map pinTri)))) ++ (((d0_142.map hardTri ++ (d0_143.map hardTri ++ d0_144.map
    hardTri)) ++ (d0_145.map hardTri ++ (d0_146.map hardTri ++ d0_147.map pinTri))) ++ ((d0_148.map hardTri ++
    (d0_149.map pinTri ++ d0_150.map hardTri)) ++ ((d0_151.map hardTri ++ d0_152.map hardTri) ++ (d0_153.map
    hardTri ++ d0_154.map hardTri)))))) ++ (((((d0_155.map pinTri ++ (d0_156.map hardTri ++ d0_157.map hardTri))
    ++ (d0_158.map hardTri ++ (d0_159.map hardTri ++ d0_160.map hardTri))) ++ ((d0_161.map pinTri ++ (d0_162.map
    hardTri ++ d0_163.map pinTri)) ++ ((d0_164.map hardTri ++ d0_165.map hardTri) ++ (d0_166.map hardTri ++
    d0_167.map hardTri)))) ++ (((d0_168.map pinTri ++ (d0_169.map hardTri ++ d0_170.map pinTri)) ++ (d0_171.map
    hardTri ++ (d0_172.map hardTri ++ d0_173.map hardTri))) ++ ((d0_174.map pinTri ++ (d0_175.map hardTri ++
    d0_176.map pinTri)) ++ ((d0_177.map hardTri ++ d0_178.map pinTri) ++ (d0_179.map hardTri ++ d0_180.map
    pinTri))))) ++ ((((d0_181.map hardTri ++ (d0_182.map pinTri ++ d0_183.map hardTri)) ++ (d0_184.map pinTri ++
    (d0_185.map hardTri ++ d0_186.map pinTri))) ++ ((d0_187.map hardTri ++ (d0_188.map pinTri ++ d0_189.map
    pinTri)) ++ ((d0_190.map pinTri ++ d0_191.map pinTri) ++ (d0_192.map pinTri ++ d0_193.map pinTri)))) ++
    (((d0_194.map pinTri ++ (d0_195.map pinTri ++ d0_196.map pinTri)) ++ (d0_197.map pinTri ++ (d0_198.map pinTri
    ++ d0_199.map pinTri))) ++ ((d0_200.map pinTri ++ (d0_201.map pinTri ++ d0_202.map pinTri)) ++ ((d0_203.map
    pinTri ++ d0_204.map pinTri) ++ (d0_205.map pinTri ++ d0_206.map pinTri))))))))

set_option maxHeartbeats 0 in
/-- No context has its exponents in an order of a triple of this file. Each group is checked here by one
`decide +kernel`, which runs the kernel at once, so the groups are checked one after another. -/
theorem d0_trips_dead : ∀ t ∈ d0_trips, DeadT t := by
  have h0 : deadH d0_0 = true := by decide +kernel
  have h1 : deadH d0_1 = true := by decide +kernel
  have h2 : deadH d0_2 = true := by decide +kernel
  have h3 : deadH d0_3 = true := by decide +kernel
  have h4 : deadH d0_4 = true := by decide +kernel
  have h5 : deadH d0_5 = true := by decide +kernel
  have h6 : deadP d0_6 = true := by decide +kernel
  have h7 : deadH d0_7 = true := by decide +kernel
  have h8 : deadH d0_8 = true := by decide +kernel
  have h9 : deadH d0_9 = true := by decide +kernel
  have h10 : deadH d0_10 = true := by decide +kernel
  have h11 : deadH d0_11 = true := by decide +kernel
  have h12 : deadH d0_12 = true := by decide +kernel
  have h13 : deadP d0_13 = true := by decide +kernel
  have h14 : deadH d0_14 = true := by decide +kernel
  have h15 : deadH d0_15 = true := by decide +kernel
  have h16 : deadH d0_16 = true := by decide +kernel
  have h17 : deadH d0_17 = true := by decide +kernel
  have h18 : deadH d0_18 = true := by decide +kernel
  have h19 : deadH d0_19 = true := by decide +kernel
  have h20 : deadP d0_20 = true := by decide +kernel
  have h21 : deadH d0_21 = true := by decide +kernel
  have h22 : deadH d0_22 = true := by decide +kernel
  have h23 : deadH d0_23 = true := by decide +kernel
  have h24 : deadH d0_24 = true := by decide +kernel
  have h25 : deadH d0_25 = true := by decide +kernel
  have h26 : deadH d0_26 = true := by decide +kernel
  have h27 : deadH d0_27 = true := by decide +kernel
  have h28 : deadP d0_28 = true := by decide +kernel
  have h29 : deadH d0_29 = true := by decide +kernel
  have h30 : deadP d0_30 = true := by decide +kernel
  have h31 : deadH d0_31 = true := by decide +kernel
  have h32 : deadH d0_32 = true := by decide +kernel
  have h33 : deadH d0_33 = true := by decide +kernel
  have h34 : deadH d0_34 = true := by decide +kernel
  have h35 : deadH d0_35 = true := by decide +kernel
  have h36 : deadH d0_36 = true := by decide +kernel
  have h37 : deadH d0_37 = true := by decide +kernel
  have h38 : deadH d0_38 = true := by decide +kernel
  have h39 : deadP d0_39 = true := by decide +kernel
  have h40 : deadH d0_40 = true := by decide +kernel
  have h41 : deadH d0_41 = true := by decide +kernel
  have h42 : deadH d0_42 = true := by decide +kernel
  have h43 : deadH d0_43 = true := by decide +kernel
  have h44 : deadH d0_44 = true := by decide +kernel
  have h45 : deadH d0_45 = true := by decide +kernel
  have h46 : deadH d0_46 = true := by decide +kernel
  have h47 : deadH d0_47 = true := by decide +kernel
  have h48 : deadP d0_48 = true := by decide +kernel
  have h49 : deadH d0_49 = true := by decide +kernel
  have h50 : deadH d0_50 = true := by decide +kernel
  have h51 : deadH d0_51 = true := by decide +kernel
  have h52 : deadH d0_52 = true := by decide +kernel
  have h53 : deadH d0_53 = true := by decide +kernel
  have h54 : deadH d0_54 = true := by decide +kernel
  have h55 : deadH d0_55 = true := by decide +kernel
  have h56 : deadH d0_56 = true := by decide +kernel
  have h57 : deadP d0_57 = true := by decide +kernel
  have h58 : deadH d0_58 = true := by decide +kernel
  have h59 : deadH d0_59 = true := by decide +kernel
  have h60 : deadH d0_60 = true := by decide +kernel
  have h61 : deadH d0_61 = true := by decide +kernel
  have h62 : deadH d0_62 = true := by decide +kernel
  have h63 : deadH d0_63 = true := by decide +kernel
  have h64 : deadH d0_64 = true := by decide +kernel
  have h65 : deadH d0_65 = true := by decide +kernel
  have h66 : deadP d0_66 = true := by decide +kernel
  have h67 : deadH d0_67 = true := by decide +kernel
  have h68 : deadH d0_68 = true := by decide +kernel
  have h69 : deadH d0_69 = true := by decide +kernel
  have h70 : deadH d0_70 = true := by decide +kernel
  have h71 : deadH d0_71 = true := by decide +kernel
  have h72 : deadH d0_72 = true := by decide +kernel
  have h73 : deadH d0_73 = true := by decide +kernel
  have h74 : deadH d0_74 = true := by decide +kernel
  have h75 : deadP d0_75 = true := by decide +kernel
  have h76 : deadH d0_76 = true := by decide +kernel
  have h77 : deadH d0_77 = true := by decide +kernel
  have h78 : deadH d0_78 = true := by decide +kernel
  have h79 : deadH d0_79 = true := by decide +kernel
  have h80 : deadH d0_80 = true := by decide +kernel
  have h81 : deadH d0_81 = true := by decide +kernel
  have h82 : deadH d0_82 = true := by decide +kernel
  have h83 : deadP d0_83 = true := by decide +kernel
  have h84 : deadH d0_84 = true := by decide +kernel
  have h85 : deadH d0_85 = true := by decide +kernel
  have h86 : deadH d0_86 = true := by decide +kernel
  have h87 : deadH d0_87 = true := by decide +kernel
  have h88 : deadH d0_88 = true := by decide +kernel
  have h89 : deadH d0_89 = true := by decide +kernel
  have h90 : deadH d0_90 = true := by decide +kernel
  have h91 : deadP d0_91 = true := by decide +kernel
  have h92 : deadH d0_92 = true := by decide +kernel
  have h93 : deadH d0_93 = true := by decide +kernel
  have h94 : deadH d0_94 = true := by decide +kernel
  have h95 : deadH d0_95 = true := by decide +kernel
  have h96 : deadH d0_96 = true := by decide +kernel
  have h97 : deadH d0_97 = true := by decide +kernel
  have h98 : deadH d0_98 = true := by decide +kernel
  have h99 : deadP d0_99 = true := by decide +kernel
  have h100 : deadH d0_100 = true := by decide +kernel
  have h101 : deadH d0_101 = true := by decide +kernel
  have h102 : deadH d0_102 = true := by decide +kernel
  have h103 : deadH d0_103 = true := by decide +kernel
  have h104 : deadH d0_104 = true := by decide +kernel
  have h105 : deadH d0_105 = true := by decide +kernel
  have h106 : deadH d0_106 = true := by decide +kernel
  have h107 : deadP d0_107 = true := by decide +kernel
  have h108 : deadH d0_108 = true := by decide +kernel
  have h109 : deadH d0_109 = true := by decide +kernel
  have h110 : deadH d0_110 = true := by decide +kernel
  have h111 : deadH d0_111 = true := by decide +kernel
  have h112 : deadH d0_112 = true := by decide +kernel
  have h113 : deadH d0_113 = true := by decide +kernel
  have h114 : deadP d0_114 = true := by decide +kernel
  have h115 : deadH d0_115 = true := by decide +kernel
  have h116 : deadH d0_116 = true := by decide +kernel
  have h117 : deadH d0_117 = true := by decide +kernel
  have h118 : deadH d0_118 = true := by decide +kernel
  have h119 : deadH d0_119 = true := by decide +kernel
  have h120 : deadH d0_120 = true := by decide +kernel
  have h121 : deadP d0_121 = true := by decide +kernel
  have h122 : deadH d0_122 = true := by decide +kernel
  have h123 : deadH d0_123 = true := by decide +kernel
  have h124 : deadH d0_124 = true := by decide +kernel
  have h125 : deadH d0_125 = true := by decide +kernel
  have h126 : deadH d0_126 = true := by decide +kernel
  have h127 : deadH d0_127 = true := by decide +kernel
  have h128 : deadP d0_128 = true := by decide +kernel
  have h129 : deadH d0_129 = true := by decide +kernel
  have h130 : deadH d0_130 = true := by decide +kernel
  have h131 : deadH d0_131 = true := by decide +kernel
  have h132 : deadH d0_132 = true := by decide +kernel
  have h133 : deadH d0_133 = true := by decide +kernel
  have h134 : deadH d0_134 = true := by decide +kernel
  have h135 : deadP d0_135 = true := by decide +kernel
  have h136 : deadH d0_136 = true := by decide +kernel
  have h137 : deadH d0_137 = true := by decide +kernel
  have h138 : deadH d0_138 = true := by decide +kernel
  have h139 : deadH d0_139 = true := by decide +kernel
  have h140 : deadH d0_140 = true := by decide +kernel
  have h141 : deadP d0_141 = true := by decide +kernel
  have h142 : deadH d0_142 = true := by decide +kernel
  have h143 : deadH d0_143 = true := by decide +kernel
  have h144 : deadH d0_144 = true := by decide +kernel
  have h145 : deadH d0_145 = true := by decide +kernel
  have h146 : deadH d0_146 = true := by decide +kernel
  have h147 : deadP d0_147 = true := by decide +kernel
  have h148 : deadH d0_148 = true := by decide +kernel
  have h149 : deadP d0_149 = true := by decide +kernel
  have h150 : deadH d0_150 = true := by decide +kernel
  have h151 : deadH d0_151 = true := by decide +kernel
  have h152 : deadH d0_152 = true := by decide +kernel
  have h153 : deadH d0_153 = true := by decide +kernel
  have h154 : deadH d0_154 = true := by decide +kernel
  have h155 : deadP d0_155 = true := by decide +kernel
  have h156 : deadH d0_156 = true := by decide +kernel
  have h157 : deadH d0_157 = true := by decide +kernel
  have h158 : deadH d0_158 = true := by decide +kernel
  have h159 : deadH d0_159 = true := by decide +kernel
  have h160 : deadH d0_160 = true := by decide +kernel
  have h161 : deadP d0_161 = true := by decide +kernel
  have h162 : deadH d0_162 = true := by decide +kernel
  have h163 : deadP d0_163 = true := by decide +kernel
  have h164 : deadH d0_164 = true := by decide +kernel
  have h165 : deadH d0_165 = true := by decide +kernel
  have h166 : deadH d0_166 = true := by decide +kernel
  have h167 : deadH d0_167 = true := by decide +kernel
  have h168 : deadP d0_168 = true := by decide +kernel
  have h169 : deadH d0_169 = true := by decide +kernel
  have h170 : deadP d0_170 = true := by decide +kernel
  have h171 : deadH d0_171 = true := by decide +kernel
  have h172 : deadH d0_172 = true := by decide +kernel
  have h173 : deadH d0_173 = true := by decide +kernel
  have h174 : deadP d0_174 = true := by decide +kernel
  have h175 : deadH d0_175 = true := by decide +kernel
  have h176 : deadP d0_176 = true := by decide +kernel
  have h177 : deadH d0_177 = true := by decide +kernel
  have h178 : deadP d0_178 = true := by decide +kernel
  have h179 : deadH d0_179 = true := by decide +kernel
  have h180 : deadP d0_180 = true := by decide +kernel
  have h181 : deadH d0_181 = true := by decide +kernel
  have h182 : deadP d0_182 = true := by decide +kernel
  have h183 : deadH d0_183 = true := by decide +kernel
  have h184 : deadP d0_184 = true := by decide +kernel
  have h185 : deadH d0_185 = true := by decide +kernel
  have h186 : deadP d0_186 = true := by decide +kernel
  have h187 : deadH d0_187 = true := by decide +kernel
  have h188 : deadP d0_188 = true := by decide +kernel
  have h189 : deadP d0_189 = true := by decide +kernel
  have h190 : deadP d0_190 = true := by decide +kernel
  have h191 : deadP d0_191 = true := by decide +kernel
  have h192 : deadP d0_192 = true := by decide +kernel
  have h193 : deadP d0_193 = true := by decide +kernel
  have h194 : deadP d0_194 = true := by decide +kernel
  have h195 : deadP d0_195 = true := by decide +kernel
  have h196 : deadP d0_196 = true := by decide +kernel
  have h197 : deadP d0_197 = true := by decide +kernel
  have h198 : deadP d0_198 = true := by decide +kernel
  have h199 : deadP d0_199 = true := by decide +kernel
  have h200 : deadP d0_200 = true := by decide +kernel
  have h201 : deadP d0_201 = true := by decide +kernel
  have h202 : deadP d0_202 = true := by decide +kernel
  have h203 : deadP d0_203 = true := by decide +kernel
  have h204 : deadP d0_204 = true := by decide +kernel
  have h205 : deadP d0_205 = true := by decide +kernel
  have h206 : deadP d0_206 = true := by decide +kernel
  exact (dead_app (dead_app (dead_app (dead_app (dead_app (dead_app (dead_app (deadH_map h0) (dead_app (deadH_map h1)
    (deadH_map h2))) (dead_app (deadH_map h3) (dead_app (deadH_map h4) (deadH_map h5)))) (dead_app (dead_app
    (deadP_map h6) (dead_app (deadH_map h7) (deadH_map h8))) (dead_app (deadH_map h9) (dead_app (deadH_map h10)
    (deadH_map h11))))) (dead_app (dead_app (dead_app (deadH_map h12) (dead_app (deadP_map h13) (deadH_map h14)))
    (dead_app (deadH_map h15) (dead_app (deadH_map h16) (deadH_map h17)))) (dead_app (dead_app (deadH_map h18)
    (dead_app (deadH_map h19) (deadP_map h20))) (dead_app (dead_app (deadH_map h21) (deadH_map h22)) (dead_app
    (deadH_map h23) (deadH_map h24)))))) (dead_app (dead_app (dead_app (dead_app (deadH_map h25) (dead_app
    (deadH_map h26) (deadH_map h27))) (dead_app (deadP_map h28) (dead_app (deadH_map h29) (deadP_map h30))))
    (dead_app (dead_app (deadH_map h31) (dead_app (deadH_map h32) (deadH_map h33))) (dead_app (dead_app (deadH_map
    h34) (deadH_map h35)) (dead_app (deadH_map h36) (deadH_map h37))))) (dead_app (dead_app (dead_app (deadH_map
    h38) (dead_app (deadP_map h39) (deadH_map h40))) (dead_app (deadH_map h41) (dead_app (deadH_map h42)
    (deadH_map h43)))) (dead_app (dead_app (deadH_map h44) (dead_app (deadH_map h45) (deadH_map h46))) (dead_app
    (dead_app (deadH_map h47) (deadP_map h48)) (dead_app (deadH_map h49) (deadH_map h50))))))) (dead_app (dead_app
    (dead_app (dead_app (dead_app (deadH_map h51) (dead_app (deadH_map h52) (deadH_map h53))) (dead_app (deadH_map
    h54) (dead_app (deadH_map h55) (deadH_map h56)))) (dead_app (dead_app (deadP_map h57) (dead_app (deadH_map
    h58) (deadH_map h59))) (dead_app (dead_app (deadH_map h60) (deadH_map h61)) (dead_app (deadH_map h62)
    (deadH_map h63))))) (dead_app (dead_app (dead_app (deadH_map h64) (dead_app (deadH_map h65) (deadP_map h66)))
    (dead_app (deadH_map h67) (dead_app (deadH_map h68) (deadH_map h69)))) (dead_app (dead_app (deadH_map h70)
    (dead_app (deadH_map h71) (deadH_map h72))) (dead_app (dead_app (deadH_map h73) (deadH_map h74)) (dead_app
    (deadP_map h75) (deadH_map h76)))))) (dead_app (dead_app (dead_app (dead_app (deadH_map h77) (dead_app
    (deadH_map h78) (deadH_map h79))) (dead_app (deadH_map h80) (dead_app (deadH_map h81) (deadH_map h82))))
    (dead_app (dead_app (deadP_map h83) (dead_app (deadH_map h84) (deadH_map h85))) (dead_app (dead_app (deadH_map
    h86) (deadH_map h87)) (dead_app (deadH_map h88) (deadH_map h89))))) (dead_app (dead_app (dead_app (deadH_map
    h90) (dead_app (deadP_map h91) (deadH_map h92))) (dead_app (deadH_map h93) (dead_app (deadH_map h94)
    (deadH_map h95)))) (dead_app (dead_app (deadH_map h96) (dead_app (deadH_map h97) (deadH_map h98))) (dead_app
    (dead_app (deadP_map h99) (deadH_map h100)) (dead_app (deadH_map h101) (deadH_map h102)))))))) (dead_app
    (dead_app (dead_app (dead_app (dead_app (dead_app (deadH_map h103) (dead_app (deadH_map h104) (deadH_map
    h105))) (dead_app (deadH_map h106) (dead_app (deadP_map h107) (deadH_map h108)))) (dead_app (dead_app
    (deadH_map h109) (dead_app (deadH_map h110) (deadH_map h111))) (dead_app (dead_app (deadH_map h112) (deadH_map
    h113)) (dead_app (deadP_map h114) (deadH_map h115))))) (dead_app (dead_app (dead_app (deadH_map h116)
    (dead_app (deadH_map h117) (deadH_map h118))) (dead_app (deadH_map h119) (dead_app (deadH_map h120) (deadP_map
    h121)))) (dead_app (dead_app (deadH_map h122) (dead_app (deadH_map h123) (deadH_map h124))) (dead_app
    (dead_app (deadH_map h125) (deadH_map h126)) (dead_app (deadH_map h127) (deadP_map h128)))))) (dead_app
    (dead_app (dead_app (dead_app (deadH_map h129) (dead_app (deadH_map h130) (deadH_map h131))) (dead_app
    (deadH_map h132) (dead_app (deadH_map h133) (deadH_map h134)))) (dead_app (dead_app (deadP_map h135) (dead_app
    (deadH_map h136) (deadH_map h137))) (dead_app (dead_app (deadH_map h138) (deadH_map h139)) (dead_app
    (deadH_map h140) (deadP_map h141))))) (dead_app (dead_app (dead_app (deadH_map h142) (dead_app (deadH_map
    h143) (deadH_map h144))) (dead_app (deadH_map h145) (dead_app (deadH_map h146) (deadP_map h147)))) (dead_app
    (dead_app (deadH_map h148) (dead_app (deadP_map h149) (deadH_map h150))) (dead_app (dead_app (deadH_map h151)
    (deadH_map h152)) (dead_app (deadH_map h153) (deadH_map h154))))))) (dead_app (dead_app (dead_app (dead_app
    (dead_app (deadP_map h155) (dead_app (deadH_map h156) (deadH_map h157))) (dead_app (deadH_map h158) (dead_app
    (deadH_map h159) (deadH_map h160)))) (dead_app (dead_app (deadP_map h161) (dead_app (deadH_map h162)
    (deadP_map h163))) (dead_app (dead_app (deadH_map h164) (deadH_map h165)) (dead_app (deadH_map h166)
    (deadH_map h167))))) (dead_app (dead_app (dead_app (deadP_map h168) (dead_app (deadH_map h169) (deadP_map
    h170))) (dead_app (deadH_map h171) (dead_app (deadH_map h172) (deadH_map h173)))) (dead_app (dead_app
    (deadP_map h174) (dead_app (deadH_map h175) (deadP_map h176))) (dead_app (dead_app (deadH_map h177) (deadP_map
    h178)) (dead_app (deadH_map h179) (deadP_map h180)))))) (dead_app (dead_app (dead_app (dead_app (deadH_map
    h181) (dead_app (deadP_map h182) (deadH_map h183))) (dead_app (deadP_map h184) (dead_app (deadH_map h185)
    (deadP_map h186)))) (dead_app (dead_app (deadH_map h187) (dead_app (deadP_map h188) (deadP_map h189)))
    (dead_app (dead_app (deadP_map h190) (deadP_map h191)) (dead_app (deadP_map h192) (deadP_map h193)))))
    (dead_app (dead_app (dead_app (deadP_map h194) (dead_app (deadP_map h195) (deadP_map h196))) (dead_app
    (deadP_map h197) (dead_app (deadP_map h198) (deadP_map h199)))) (dead_app (dead_app (deadP_map h200) (dead_app
    (deadP_map h201) (deadP_map h202))) (dead_app (dead_app (deadP_map h203) (deadP_map h204)) (dead_app
    (deadP_map h205) (deadP_map h206)))))))))

end OreH3

namespace OreH3

/-! ## The walk over the range of this step -/

/-- A chunk of the walk from a sorted triple. -/
theorem cw {E : ℕ × ℕ × ℕ} {n a b c j : ℕ} (hw : walkF E n a b c (List.drop j d0_trips) = true)
    (h : (Nat.ble 2 a && Nat.ble a b && Nat.ble b c) = true) : DeadFrom E a b c := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact chunk_dead d0_trips_dead hw h.1.1 h.1.2 h.2

set_option maxHeartbeats 0 in
/-- Every sorted triple from (2, 2, 2) to (2, 80, 135) in lex order is dead. The walk runs in chunks, checked
one after another as `have`s, each by its own `decide +kernel`. -/
theorem walk_dead : DeadFrom (2, 80, 135) 2 2 2 := by
  have wc0 : walkF (2, 5, 99) 1005 2 2 2 (List.drop 0 d0_trips) = true := by decide +kernel
  have wc1 : walkF (2, 9, 27) 1005 2 5 100 (List.drop 547 d0_trips) = true := by decide +kernel
  have wc2 : walkF (2, 12, 227) 1005 2 9 28 (List.drop 1074 d0_trips) = true := by decide +kernel
  have wc3 : walkF (2, 16, 163) 1005 2 12 228 (List.drop 1603 d0_trips) = true := by decide +kernel
  have wc4 : walkF (2, 20, 109) 1005 2 16 164 (List.drop 2126 d0_trips) = true := by decide +kernel
  have wc5 : walkF (2, 24, 73) 1005 2 20 110 (List.drop 2634 d0_trips) = true := by decide +kernel
  have wc6 : walkF (2, 28, 59) 1005 2 24 74 (List.drop 3005 d0_trips) = true := by decide +kernel
  have wc7 : walkF (2, 32, 69) 1005 2 28 60 (List.drop 3500 d0_trips) = true := by decide +kernel
  have wc8 : walkF (2, 36, 106) 1005 2 32 70 (List.drop 3873 d0_trips) = true := by decide +kernel
  have wc9 : walkF (2, 40, 170) 1005 2 36 107 (List.drop 4250 d0_trips) = true := by decide +kernel
  have wc10 : walkF (2, 44, 265) 1005 2 40 171 (List.drop 4629 d0_trips) = true := by decide +kernel
  have wc11 : walkF (2, 49, 175) 1005 2 44 266 (List.drop 4893 d0_trips) = true := by decide +kernel
  have wc12 : walkF (2, 54, 135) 1005 2 49 176 (List.drop 5281 d0_trips) = true := by decide +kernel
  have wc13 : walkF (2, 59, 149) 1005 2 54 136 (List.drop 5569 d0_trips) = true := by decide +kernel
  have wc14 : walkF (2, 64, 215) 1005 2 59 150 (List.drop 5907 d0_trips) = true := by decide +kernel
  have wc15 : walkF (2, 70, 166) 1005 2 64 216 (List.drop 6256 d0_trips) = true := by decide +kernel
  have wc16 : walkF (2, 76, 196) 1005 2 70 167 (List.drop 6496 d0_trips) = true := by decide +kernel
  have wc17 : walkF (2, 80, 135) 546 2 76 197 (List.drop 6818 d0_trips) = true := by decide +kernel
  exact deadFrom_glue (cw wc0 rfl) <| deadFrom_glue (cw wc1 rfl) <| deadFrom_glue (cw wc2 rfl) <|
    deadFrom_glue (cw wc3 rfl) <| deadFrom_glue (cw wc4 rfl) <| deadFrom_glue (cw wc5 rfl) <|
    deadFrom_glue (cw wc6 rfl) <| deadFrom_glue (cw wc7 rfl) <| deadFrom_glue (cw wc8 rfl) <|
    deadFrom_glue (cw wc9 rfl) <| deadFrom_glue (cw wc10 rfl) <| deadFrom_glue (cw wc11 rfl) <|
    deadFrom_glue (cw wc12 rfl) <| deadFrom_glue (cw wc13 rfl) <| deadFrom_glue (cw wc14 rfl) <|
    deadFrom_glue (cw wc15 rfl) <| deadFrom_glue (cw wc16 rfl) <| cw wc17 rfl

theorem step_H1 : OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro p q r b c hp hq hr hpq hpr hqr hb hbc hk hodd hn
  obtain ⟨H, t⟩ := ctx_of_harmonic hp hq hr hpq hpr hqr le_rfl hb (hb.trans hbc) hodd hn
  exact walk_dead 2 b c hb hbc (by unfold LexLE; omega)
    (by show LexLE 2 b c 2 80 135; unfold LexLE; omega) p q r _ H t

end OreH3

theorem OMA.solution : OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H3_R1.H1 := OreH3.step_H1
