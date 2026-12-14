import OMAReductions.R_mo_308886_R1

/-!
# Reduction `mo-308886.R1.H2.R1`: Exact 2-Adic Valuation, Mod-24 Reciprocity, and Cofactor Bounds

Source: https://mathoverflow.net/questions/308886

We reduce the open minus-congruence branch `OMA.R_mo_308886_R1.H2` of the generalized Lucas
primality test for `N = 2 ^ (s * n) * (k * u ^ n) - 1` by establishing five unconditional results
directly in this file:

1. **Exact integer Lucas collapse (`S_eq_P`):** Using `QuadraticAlgebra ℤ 3 0`, the iterated
   polynomial value `S k b (n - 2)` equals the single Lucas value `P (k * b ^ n / 4) 4` in `ℤ`.
2. **Mod-3 divisibility exclusion (half of all parameter tuples):** Writing `k = 2 ^ e * k₀`
   with `Odd k₀`, `m = s * n + e`, and `t = k₀ * u ^ n`, whenever `(2 ^ m * t) % 3 = 1`
   (equivalently `3 ∣ N`), `(S k (2 ^ s * u) (n - 2) : ZMod 3)` is nonzero, so no passing
   candidate exists and `OMA.R_mo_308886_R1.H2` holds unconditionally.
3. **Exact mod-24 and `2 ^ (m + 1)` divisor classification (`odd_prime_dvd_P_two_pow_mul`):**
   Constructing the explicit square root `C r⁻¹ * (1 + √3)` of `2 + √3` inside
   `QuadraticAlgebra (ZMod q) 3 0` (via `q % 8 ∈ {1, 7}`) and combining Frobenius with Euler's
   criterion and quadratic reciprocity, every odd prime divisor `q` of `P (2 ^ (m - 2) * t) 4`
   satisfies `q % 3 = 1` and either:
   * minus type: `2 ^ m ∣ q + 1` and `¬ 2 ^ (m + 1) ∣ q + 1` (`q ≡ 7 (mod 24)`), or
   * plus type: `6 * 2 ^ m ∣ q - 1` (`q ≡ 1 (mod 24)`).
4. **Sharp 2-adic upgrade on `N.minFac` and cofactor congruence (`6 * 2 ^ m ∣ M - 1`):**
   For `q₁ = N.minFac`, the hypothesis `2 ^ (s * n) ∣ q₁ + 1` rules out plus type and upgrades to
   exact minus type `2 ^ m ∣ q₁ + 1` and `¬ 2 ^ (m + 1) ∣ q₁ + 1` (with `5 * 2 ^ m - 1 ≤ q₁`
   whenever `Even m`). For any composite candidate `N = q₁ * M`, the cofactor `M = N / q₁`
   satisfies `6 * 2 ^ m ∣ M - 1`, proving `N.Prime` unconditionally whenever
   `k₀ * u ^ n < 6 * 2 ^ m - 5` (improving `mo-308886.R1` by `6 * 4 ^ e`), and whenever
   `k₀ * u ^ n < 30 * 2 ^ m - 1` for `Even m`.
5. **Multi-factor (`¬ M.Prime`) cubic `minFac` barrier:** When `M` is composite,
   `q₁ ^ 3 ≤ N` forces the super-quadratic lower bound `2 ^ (2 * m) - 3 * 2 ^ m + 3 ≤ k₀ * u ^ n`
   (and `125 * 2 ^ (2 * m) - 75 * 2 ^ m + 15 ≤ k₀ * u ^ n` when `Even m`).

The remaining composite candidates decompose into three clean steps:
* `H1`: Semiprime Lucas-GCD index compression (`((q₁ * q₂ : ℕ) : ℤ) ∣ P (2 ^ (m - 2) * g) 4`,
  `6 * 2 ^ m * g ^ 2 - 5 * g ≤ t`, and `5 ≤ g` across the sharp range `m ≤ 7`, proved in full in
  the paired step proof `mo-308886.R1.H2.R1.H1`; `m ≤ 7` is sharp for arbitrary odd `t` because
  `22783 * 592897 = 2 ^ 8 * 52765517 - 1` divides `P 64 4` with `g = 1` at `m = 8`).
* `H2`: Non-existence of compressed semiprimes `q₁ * q₂ = 2 ^ (s * n + e) * (k₀ * u ^ n) - 1`.
* `H3`: Non-existence of multi-factor (`Ω(N) ≥ 3`) composites above the cubic `minFac` threshold.
-/

namespace OMA.R_mo_308886_R1_H2_R1

open OMA.S_mo_308886
open scoped QuadraticAlgebra

private theorem cast_trace {R : Type} [CommRing R] {x : ℤ} {a c : R}
    (hs : a + c = (x : R)) (hp : a * c = 1) :
    ∀ i : ℕ, (P i x : R) = a ^ i + c ^ i
  | 0 => by norm_num [P]
  | 1 => by simpa [P] using hs.symm
  | i + 2 => by
    have h1 : a * c ^ (i + 1) = c ^ i := by rw [pow_succ', ← mul_assoc, hp, one_mul]
    have h2 : c * a ^ (i + 1) = a ^ i := by
      rw [pow_succ', ← mul_assoc, mul_comm c a, hp, one_mul]
    rw [P, Int.cast_sub, Int.cast_mul, cast_trace hs hp (i + 1), cast_trace hs hp i, ← hs]
    rw [pow_succ' a (i + 1), pow_succ' c (i + 1)]
    linear_combination h1 + h2

private theorem cast_iter {R : Type} [CommRing R] {a c : R}
    (hs : a + c = ((4 : ℤ) : R)) (hp : a * c = 1) (k b i : ℕ) :
    (S k b i : R) =
      a ^ ((k * b / 2) * (b / 2) * b ^ i) + c ^ ((k * b / 2) * (b / 2) * b ^ i) := by
  induction i with
  | zero =>
    have h := cast_trace hs hp (b / 2)
    have hmul : a ^ (b / 2) * c ^ (b / 2) = 1 := by rw [← mul_pow, hp, one_pow]
    rw [S, cast_trace h.symm hmul, ← pow_mul, ← pow_mul]
    simp [mul_comm]
  | succ i hi =>
    have hmul :
        a ^ ((k * b / 2) * (b / 2) * b ^ i) * c ^ ((k * b / 2) * (b / 2) * b ^ i) = 1 := by
      rw [← mul_pow, hp, one_pow]
    rw [S, cast_trace hi.symm hmul, ← pow_mul, ← pow_mul]
    simp [pow_succ, mul_assoc]

private theorem index_eq_div_four {k b n : ℕ} (hb : Even b) (hn : 2 ≤ n) :
    (k * b / 2) * (b / 2) * b ^ (n - 2) = k * b ^ n / 4 := by
  obtain ⟨u, hu⟩ := hb.two_dvd
  have hkb : k * b / 2 = k * u := by
    rw [hu, show k * (2 * u) = 2 * (k * u) by ring]
    omega
  have hb2 : b / 2 = u := by omega
  have hpow : b ^ n = b ^ 2 * b ^ (n - 2) := by
    rw [← pow_add, show 2 + (n - 2) = n by omega]
  have hfour : 4 * ((k * b / 2) * (b / 2) * b ^ (n - 2)) = k * b ^ n := by
    rw [hkb, hb2, hpow]
    calc
      4 * (k * u * u * b ^ (n - 2)) = k * (2 * u) ^ 2 * b ^ (n - 2) := by ring
      _ = k * (b ^ 2 * b ^ (n - 2)) := by rw [← hu, mul_assoc]
  omega

private theorem S_eq_P {k b n : ℕ} (hb : Even b) (hn : 2 ≤ n) :
    S k b (n - 2) = P (k * b ^ n / 4) 4 := by
  let a : QuadraticAlgebra ℤ 3 0 := ⟨2, 1⟩
  let c : QuadraticAlgebra ℤ 3 0 := ⟨2, -1⟩
  have hs : a + c = ((4 : ℤ) : QuadraticAlgebra ℤ 3 0) := by ext <;> norm_num [a, c]
  have hp : a * c = 1 := by
    ext <;> norm_num [a, c, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hcast : (S k b (n - 2) : QuadraticAlgebra ℤ 3 0) =
      (P (k * b ^ n / 4) 4 : QuadraticAlgebra ℤ 3 0) := by
    rw [cast_iter hs hp, index_eq_div_four hb hn, cast_trace hs hp]
  simpa using congrArg QuadraticAlgebra.re hcast

private theorem three_not_dvd_P_four (j : ℕ) : ¬ ((3 : ℤ) ∣ P j 4) := by
  intro hd
  have hsum : (-1 : ZMod 3) + -1 = ((4 : ℤ) : ZMod 3) := by decide
  have hmul : (-1 : ZMod 3) * -1 = 1 := by decide
  have htwo : (2 : ZMod 3) ≠ 0 := by decide
  have hneg : (-1 : ZMod 3) ≠ 0 := by decide
  have hz := (CharP.intCast_eq_zero_iff (ZMod 3) 3 _).mpr hd
  rw [cast_trace hsum hmul, ← two_mul] at hz
  exact (mul_ne_zero htwo (pow_ne_zero _ hneg)) hz

private theorem quadratic_period {q : ℕ} (hq : q.Prime) (hlarge : 3 < q)
    (a : QuadraticAlgebra (ZMod q) 3 0)
    (ha : a = 2 + (⟨0, 1⟩ : QuadraticAlgebra (ZMod q) 3 0)) :
    a ^ (q - 1) = 1 ∨ a ^ (q + 1) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqzero : (q : QuadraticAlgebra (ZMod q) 3 0) = 0 := by ext <;> simp
  have : CharP (QuadraticAlgebra (ZMod q) 3 0) q :=
    (CharP.charP_iff_prime_eq_zero hq).mpr hqzero
  let g : QuadraticAlgebra (ZMod q) 3 0 := ⟨0, 1⟩
  let c : QuadraticAlgebra (ZMod q) 3 0 := 2 - g
  let C := algebraMap (ZMod q) (QuadraticAlgebra (ZMod q) 3 0)
  have hg2 : g ^ 2 = C (3 : ZMod q) := by
    ext <;> norm_num [g, C, pow_two, QuadraticAlgebra.algebraMap_eq]
  have hac : a * c = 1 := by
    change a * (2 - g) = 1
    rw [show a = 2 + g from ha]
    have hg2' : g ^ 2 = (3 : QuadraticAlgebra (ZMod q) 3 0) := by
      simpa only [C, map_ofNat] using hg2
    linear_combination -hg2'
  obtain ⟨w, hw⟩ := hq.odd_of_ne_two (by omega)
  have hthree : (3 : ZMod q) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using hz)
    exact (not_le_of_gt hlarge) (Nat.le_of_dvd (by decide) hd)
  have hsign : ((3 : ZMod q) ^ w) ^ 2 = 1 := by
    rw [← pow_mul, show w * 2 = q - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hthree
  have hgf : g ^ q = g * C ((3 : ZMod q) ^ w) := by
    calc
      g ^ q = g ^ (2 * w + 1) := congrArg (fun e : ℕ => g ^ e) hw
      _ = g * (g ^ 2) ^ w := by rw [pow_succ', pow_mul]
      _ = g * C ((3 : ZMod q) ^ w) := by rw [hg2, map_pow]
  have htwo : (2 : QuadraticAlgebra (ZMod q) 3 0) ^ q = 2 := by
    simpa only [map_pow, map_ofNat] using congrArg C (ZMod.pow_card (2 : ZMod q))
  have hF : a ^ q = a ∨ a ^ q = c := by
    rw [show a ^ q = (2 : QuadraticAlgebra (ZMod q) 3 0) + g * C ((3 : ZMod q) ^ w) by
      rw [show a = 2 + g from ha, add_pow_char, htwo, hgf]]
    rcases sq_eq_one_iff.mp hsign with he | he
    · left
      rw [he, map_one, mul_one]
      exact ha.symm
    · right
      rw [he, map_neg, map_one, mul_neg, mul_one]
      exact (sub_eq_add_neg _ _).symm
  rcases hF with hf | hf
  · left
    calc
      a ^ (q - 1) = (a ^ (q - 1) * a) * c := by rw [mul_assoc, hac, mul_one]
      _ = a ^ q * c := by rw [← pow_succ, Nat.sub_add_cancel hq.one_lt.le]
      _ = 1 := by rw [hf, hac]
  · right
    rw [pow_succ, hf, mul_comm, hac]

private theorem mod_three_eq_one_of_isSquare {q : ℕ} (hq3 : ¬ 3 ∣ q)
    (hsq : IsSquare ((q : ℕ) : ZMod 3)) : q % 3 = 1 := by
  have hrem : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hrem with h1 | h2
  · exact h1
  · exfalso
    have hcast : ((q : ℕ) : ZMod 3) = 2 := by
      have hdiv : q = 3 * (q / 3) + 2 := by omega
      conv_lhs => rw [hdiv]
      push_cast
      have h30 : (3 : ZMod 3) = 0 := by decide
      rw [h30, zero_mul, zero_add]
    rw [hcast] at hsq
    revert hsq
    decide

private theorem odd_prime_dvd_P_two_pow_mul {m t q : ℕ}
    (hm : 3 ≤ m) (ht : Odd t) (hq : q.Prime) (hq2 : 2 < q)
    (hdvd : (q : ℤ) ∣ P (2 ^ (m - 2) * t) 4) :
    q % 3 = 1 ∧
      ((2 ^ m ∣ q + 1 ∧ ¬ 2 ^ (m + 1) ∣ q + 1) ∨ 6 * 2 ^ m ∣ q - 1) := by
  have hq3 : 3 < q := by
    by_contra! hle
    have heq : q = 3 := by omega
    subst heq
    exact three_not_dvd_P_four _ hdvd
  have hq_not_dvd3 : ¬ 3 ∣ q := by
    intro hd3
    rcases hq.eq_one_or_self_of_dvd 3 hd3 with h | h <;> omega
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (2 < q) := ⟨hq2⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hqzero : (q : QuadraticAlgebra (ZMod q) 3 0) = 0 := by ext <;> simp
  have : CharP (QuadraticAlgebra (ZMod q) 3 0) q :=
    (CharP.charP_iff_prime_eq_zero hq).mpr hqzero
  let a : QuadraticAlgebra (ZMod q) 3 0 := ⟨2, 1⟩
  let c : QuadraticAlgebra (ZMod q) 3 0 := ⟨2, -1⟩
  let g : QuadraticAlgebra (ZMod q) 3 0 := ⟨0, 1⟩
  let C := algebraMap (ZMod q) (QuadraticAlgebra (ZMod q) 3 0)
  have ha : a = 2 + g := by ext <;> norm_num [a, g]
  have hac : a * c = 1 := by
    ext <;> norm_num [a, c, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hs : a + c = ((4 : ℤ) : QuadraticAlgebra (ZMod q) 3 0) := by ext <;> norm_num [a, c]
  have hz := (CharP.intCast_eq_zero_iff (QuadraticAlgebra (ZMod q) 3 0) q _).mpr hdvd
  rw [cast_trace hs hac] at hz
  let j := 2 ^ (m - 2) * t
  change a ^ j + c ^ j = 0 at hz
  have hneg : a ^ (2 * j) = -1 := by
    have hp : a ^ j * c ^ j = 1 := by rw [← mul_pow, hac, one_pow]
    rw [two_mul, pow_add]
    linear_combination a ^ j * hz - hp
  have hexp : t * 2 ^ (m - 1) = 2 * j := by
    dsimp [j]
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
    ring
  let z := a ^ t
  have hzneg : z ^ (2 ^ (m - 1)) = -1 := by
    change (a ^ t) ^ (2 ^ (m - 1)) = -1
    rw [← pow_mul, hexp, hneg]
  have hzone : z ^ (2 ^ m) = 1 := by
    rw [show (2 : ℕ) ^ m = 2 ^ (m - 1) * 2 by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [pow_succ], pow_mul, hzneg]
    norm_num
  have ho : orderOf z = 2 ^ m := by
    have ho' := orderOf_eq_prime_pow (p := 2) (n := m - 1)
      (hzneg.trans_ne (CharP.neg_one_ne_one (QuadraticAlgebra (ZMod q) 3 0) q)) (by
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)])
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using ho'
  have hc_rough : 2 ^ m ∣ q - 1 ∨ 2 ^ m ∣ q + 1 := by
    rcases quadratic_period hq hq3 a ha with he | he
    · left
      rw [← ho]
      apply orderOf_dvd_of_pow_eq_one
      change (a ^ t) ^ (q - 1) = 1
      rw [← pow_mul, mul_comm, pow_mul, he, one_pow]
    · right
      rw [← ho]
      apply orderOf_dvd_of_pow_eq_one
      change (a ^ t) ^ (q + 1) = 1
      rw [← pow_mul, mul_comm, pow_mul, he, one_pow]
  have h8dvd : 8 ∣ 2 ^ m := ⟨2 ^ (m - 3), by
    conv_lhs => rw [show m = 3 + (m - 3) by omega, pow_add]
    rfl⟩
  have hq8 : q % 8 = 1 ∨ q % 8 = 7 := by
    rcases hc_rough with h1 | h2
    · obtain ⟨x, hx⟩ := h8dvd.trans h1
      omega
    · obtain ⟨x, hx⟩ := h8dvd.trans h2
      omega
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff (p := q) (by omega)).mpr hq8
  have htwo_nz : (2 : ZMod q) ≠ 0 := by
    intro hz2
    have hd2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz2)
    have hle := Nat.le_of_dvd (by decide) hd2
    omega
  have hr_nz : r ≠ 0 := by
    intro hr0
    rw [hr0, mul_zero] at hr
    exact htwo_nz hr
  have hrinv_sq : r⁻¹ * r⁻¹ * 2 = 1 := by
    rw [hr]
    calc
      r⁻¹ * r⁻¹ * (r * r) = (r⁻¹ * r) * (r⁻¹ * r) := by ring
      _ = 1 * 1 := by rw [inv_mul_cancel₀ hr_nz]
      _ = 1 := by ring
  let w : QuadraticAlgebra (ZMod q) 3 0 := 1 + g
  let β : QuadraticAlgebra (ZMod q) 3 0 := C r⁻¹ * w
  have hw2 : w ^ 2 = C 2 * a := by
    ext <;> simp [w, g, a, C, pow_two, QuadraticAlgebra.algebraMap_eq] <;> ring
  have hβ2 : β ^ 2 = a := by
    calc
      β ^ 2 = C r⁻¹ ^ 2 * w ^ 2 := by simp [β, mul_pow]
      _ = C (r⁻¹ * r⁻¹) * (C 2 * a) := by rw [pow_two, ← map_mul, hw2]
      _ = C (r⁻¹ * r⁻¹ * 2) * a := by rw [← mul_assoc, ← map_mul]
      _ = a := by rw [hrinv_sq, map_one, one_mul]
  have hβinv : β * (β * c) = 1 := by
    rw [← mul_assoc, ← pow_two, hβ2, hac]
  obtain ⟨uq, huq⟩ := hq.odd_of_ne_two (by omega)
  have huq_div : q / 2 = uq := by omega
  have hthree : (3 : ZMod q) ≠ 0 := by
    intro hz3
    have hd3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using hz3)
    have hle := Nat.le_of_dvd (by decide) hd3
    omega
  have hsign : ((3 : ZMod q) ^ uq) ^ 2 = 1 := by
    rw [← pow_mul, show uq * 2 = q - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hthree
  have hg2 : g ^ 2 = C (3 : ZMod q) := by
    ext <;> norm_num [g, C, pow_two, QuadraticAlgebra.algebraMap_eq]
  have hgf : g ^ q = g * C ((3 : ZMod q) ^ uq) := by
    calc
      g ^ q = g ^ (2 * uq + 1) := congrArg (fun e : ℕ => g ^ e) huq
      _ = g * (g ^ 2) ^ uq := by rw [pow_succ', pow_mul]
      _ = g * C ((3 : ZMod q) ^ uq) := by rw [hg2, map_pow]
  have hw_frob : w ^ q = 1 + g * C ((3 : ZMod q) ^ uq) := by
    rw [show w = 1 + g from rfl, add_pow_char, one_pow, hgf]
  have hC_frob : (C r⁻¹) ^ q = C r⁻¹ := by
    rw [← map_pow, ZMod.pow_card]
  have hβ_frob : β ^ q = C r⁻¹ * (1 + g * C ((3 : ZMod q) ^ uq)) := by
    rw [show β = C r⁻¹ * w from rfl, mul_pow, hC_frob, hw_frob]
  rcases sq_eq_one_iff.mp hsign with he3 | he3
  · have hβq : β ^ q = β := by
      rw [hβ_frob, he3, map_one, mul_one]
    have hβ_qm1 : β ^ (q - 1) = 1 := by
      calc
        β ^ (q - 1) = (β ^ (q - 1) * β) * (β * c) := by rw [mul_assoc, hβinv, mul_one]
        _ = β ^ q * (β * c) := by rw [← pow_succ, Nat.sub_add_cancel hq.one_lt.le]
        _ = 1 := by rw [hβq, hβinv]
    have ha_uq : a ^ uq = 1 := by
      rw [← hβ2, ← pow_mul, show 2 * uq = q - 1 by omega, hβ_qm1]
    have hz_uq : z ^ uq = 1 := by
      change (a ^ t) ^ uq = 1
      rw [← pow_mul, mul_comm, pow_mul, ha_uq, one_pow]
    have hdvd_uq : 2 ^ m ∣ uq := by
      rw [← ho]
      exact orderOf_dvd_of_pow_eq_one hz_uq
    have hdvd_qm1 : 2 ^ (m + 1) ∣ q - 1 := by
      obtain ⟨y, hy⟩ := hdvd_uq
      refine ⟨y, ?_⟩
      have h2uq : 2 * uq = q - 1 := by omega
      rw [pow_succ, mul_right_comm, ← hy, mul_comm, h2uq]
    have hq4 : q % 4 = 1 := by
      have h4m1 : 4 ∣ 2 ^ (m + 1) := ⟨2 ^ (m - 1), by
        conv_lhs => rw [show m + 1 = 2 + (m - 1) by omega, pow_add]
        rfl⟩
      obtain ⟨y, hy⟩ := h4m1.trans hdvd_qm1
      omega
    have hsq3 : IsSquare ((3 : ℕ) : ZMod q) := by
      have he3' : ((3 : ℕ) : ZMod q) ^ (q / 2) = 1 := by
        simpa [huq_div] using he3
      exact (ZMod.euler_criterion q (by simpa using hthree)).mpr he3'
    have hsq_q3 : IsSquare ((q : ℕ) : ZMod 3) :=
      (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := q) (q := 3) hq4 (by decide)).mp hsq3
    have hmod3 : q % 3 = 1 := mod_three_eq_one_of_isSquare hq_not_dvd3 hsq_q3
    have hdvd3_qm1 : 3 ∣ q - 1 := by omega
    have hcop : Nat.Coprime 3 (2 ^ (m + 1)) :=
      Nat.Coprime.pow_right (m + 1) (by decide : Nat.Coprime 3 2)
    have h6dvd : 6 * 2 ^ m ∣ q - 1 := by
      have hmul_dvd : 3 * 2 ^ (m + 1) ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd hdvd3_qm1 hdvd_qm1
      simpa [show 3 * 2 ^ (m + 1) = 6 * 2 ^ m by rw [pow_succ]; ring] using hmul_dvd
    exact ⟨hmod3, Or.inr h6dvd⟩
  · have hw_conj : (1 - g) * w = -C 2 := by
      (ext <;> simp [w, g, C, QuadraticAlgebra.algebraMap_eq]); norm_num
    have hβ_qp1 : β ^ (q + 1) = -1 := by
      rw [pow_succ, hβ_frob, he3, map_neg, map_one, mul_neg, mul_one, ← sub_eq_add_neg]
      have hcomm : C r⁻¹ * (1 - g) * (C r⁻¹ * w) = (C r⁻¹ * C r⁻¹) * ((1 - g) * w) := by ring
      calc
        C r⁻¹ * (1 - g) * (C r⁻¹ * w) = C (r⁻¹ * r⁻¹) * ((1 - g) * w) := by
          rw [hcomm, ← map_mul]
        _ = C (r⁻¹ * r⁻¹) * (-C 2) := by rw [hw_conj]
        _ = -C (r⁻¹ * r⁻¹ * 2) := by rw [mul_neg, ← map_mul]
        _ = -1 := by rw [hrinv_sq, map_one]
    let vq := uq + 1
    have hvq : 2 * vq = q + 1 := by omega
    have ha_vq : a ^ vq = -1 := by
      rw [← hβ2, ← pow_mul, hvq, hβ_qp1]
    have hz_vq : z ^ vq = -1 := by
      obtain ⟨ut, hut⟩ := ht
      change (a ^ t) ^ vq = -1
      rw [← pow_mul, mul_comm, pow_mul, ha_vq, hut, pow_add, pow_mul]
      norm_num
    have hz_qp1 : z ^ (q + 1) = 1 := by
      rw [← hvq, mul_comm, pow_mul, hz_vq]
      norm_num
    have hdvd_qp1 : 2 ^ m ∣ q + 1 := by
      rw [← ho]
      exact orderOf_dvd_of_pow_eq_one hz_qp1
    have hndvd_qp1 : ¬ 2 ^ (m + 1) ∣ q + 1 := by
      intro hd2
      obtain ⟨y, hy⟩ := hd2
      have hmul2 : 2 * vq = 2 * (2 ^ m * y) := by
        rw [hvq, hy, pow_succ]
        ring
      have hdvd_vq : 2 ^ m ∣ vq := ⟨y, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul2⟩
      rw [← ho] at hdvd_vq
      have h1 : z ^ vq = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_vq
      exact (CharP.neg_one_ne_one (QuadraticAlgebra (ZMod q) 3 0) q) (hz_vq.symm.trans h1)
    have hq4 : q % 4 = 3 := by
      obtain ⟨y, hy⟩ := h8dvd.trans hdvd_qp1
      omega
    have hnsq3 : ¬ IsSquare ((3 : ℕ) : ZMod q) := by
      intro hsq3
      have h1 := (ZMod.euler_criterion q (by simpa using hthree)).mp hsq3
      rw [huq_div] at h1
      have h1' : (3 : ZMod q) ^ uq = 1 := by simpa using h1
      exact (CharP.neg_one_ne_one (ZMod q) q) (he3.symm.trans h1')
    have hqr :=
      ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := q) (q := 3) hq4 (by decide) (by omega)
    have hsq_q3 : IsSquare ((q : ℕ) : ZMod 3) := by
      by_contra hnsq
      exact hnsq3 (hqr.mpr hnsq)
    have hmod3 : q % 3 = 1 := mod_three_eq_one_of_isSquare hq_not_dvd3 hsq_q3
    exact ⟨hmod3, Or.inl ⟨hdvd_qp1, hndvd_qp1⟩⟩

private theorem even_two_pow_mod_three {m : ℕ} (hm : Even m) : 2 ^ m % 3 = 1 := by
  obtain ⟨r, rfl⟩ := hm
  rw [← two_mul, pow_mul]
  norm_num [Nat.pow_mod]

private theorem minus_prime_even_bound {m q : ℕ} (hm : Even m)
    (hdvd : 2 ^ m ∣ q + 1) (hndvd : ¬ 2 ^ (m + 1) ∣ q + 1) (hmod3 : q % 3 = 1) :
    5 * 2 ^ m - 1 ≤ q := by
  obtain ⟨a, ha⟩ := hdvd
  have ha_pos : 0 < a := by
    by_contra! ha0
    have ha0' : a = 0 := by omega
    rw [ha0', mul_zero] at ha
    omega
  have ha_odd : a % 2 = 1 := by
    by_contra! hev
    obtain ⟨b, hb⟩ : 2 ∣ a := ⟨a / 2, by omega⟩
    refine hndvd ⟨b, ?_⟩
    rw [ha, hb, pow_succ]
    ring
  have hm3 : 2 ^ m % 3 = 1 := even_two_pow_mod_three hm
  have ha_mod3 : a % 3 = 2 := by
    have hqp1 : (q + 1) % 3 = 2 := by omega
    rw [ha, Nat.mul_mod, hm3, one_mul, Nat.mod_mod] at hqp1
    exact hqp1
  have ha5 : 5 ≤ a := by omega
  have h5le : 5 * 2 ^ m ≤ 2 ^ m * a := by
    rw [mul_comm (2 ^ m) a]
    exact Nat.mul_le_mul_right (2 ^ m) ha5
  omega

private theorem mod_three_one_of_prime_factors :
    ∀ M : ℕ, 0 < M → (∀ p : ℕ, p.Prime → p ∣ M → p % 3 = 1) → M % 3 = 1 := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hMpos hfac
    by_cases h1 : M = 1
    · subst h1; rfl
    · have hp : M.minFac.Prime := Nat.minFac_prime h1
      have hpD : M.minFac ∣ M := Nat.minFac_dvd M
      have hp_gt1 : 1 < M.minFac := hp.one_lt
      let Q := M / M.minFac
      have hMQ : M = M.minFac * Q := (Nat.mul_div_cancel' hpD).symm
      have hQpos : 0 < Q := by
        by_contra! hQ0
        have hQ0' : Q = 0 := Nat.eq_zero_of_le_zero hQ0
        rw [hQ0', mul_zero] at hMQ
        omega
      have hQlt : Q < M := Nat.div_lt_self hMpos hp_gt1
      have hQmod : Q % 3 = 1 := ih Q hQlt hQpos
        (fun p hpp hpQ => hfac p hpp (hpQ.trans (Nat.div_dvd_of_dvd hpD)))
      have hpmod : M.minFac % 3 = 1 := hfac M.minFac hp hpD
      rw [hMQ, Nat.mul_mod, hpmod, hQmod]

private theorem cofactor_two_pow_dvd {m t q₁ M : ℕ} (hm : 3 ≤ m) (ht : Odd t)
    (hdvd : 2 ^ m ∣ q₁ + 1) (hndvd : ¬ 2 ^ (m + 1) ∣ q₁ + 1)
    (hMpos : 1 ≤ M) (hprod : q₁ * M = 2 ^ m * t - 1) :
    2 ^ (m + 1) ∣ M - 1 := by
  obtain ⟨a, ha⟩ := hdvd
  have ha_odd : Odd a := by
    rw [Nat.odd_iff]
    by_contra! hev
    obtain ⟨b, hb⟩ : 2 ∣ a := ⟨a / 2, by omega⟩
    refine hndvd ⟨b, ?_⟩
    rw [ha, hb, pow_succ]
    ring
  obtain ⟨r₁, hr₁⟩ := ha_odd
  obtain ⟨rt, hrt⟩ := ht
  have h2m_ge : 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hm
  have hq₁_eq : (q₁ : ℤ) + 1 = 2 * (2 : ℤ) ^ m * (r₁ : ℤ) + (2 : ℤ) ^ m := by
    have h1 : q₁ + 1 = 2 * 2 ^ m * r₁ + 2 ^ m := by
      rw [ha, hr₁]
      ring
    exact_mod_cast h1
  have hpos : 1 ≤ 2 ^ m * t := by
    have ht1 : 1 ≤ t := by omega
    have hmul : 2 ^ m * 1 ≤ 2 ^ m * t := Nat.mul_le_mul_left (2 ^ m) ht1
    omega
  have hN_eq : ((2 ^ m * t - 1 : ℕ) : ℤ) = 2 * (2 : ℤ) ^ m * (rt : ℤ) + (2 : ℤ) ^ m - 1 := by
    rw [Int.ofNat_sub hpos, hrt]
    push_cast
    ring
  have hprodZ : (q₁ : ℤ) * (M : ℤ) = ((2 ^ m * t - 1 : ℕ) : ℤ) := by
    exact_mod_cast hprod
  have hd1 : ((2 ^ (m + 1) : ℕ) : ℤ) ∣ ((2 : ℤ) ^ m - 1) * ((M : ℤ) - 1) := by
    refine ⟨(rt : ℤ) - (r₁ : ℤ) * (M : ℤ), ?_⟩
    push_cast
    rw [pow_succ']
    linear_combination hprodZ + hN_eq - (M : ℤ) * hq₁_eq
  have hsq_id : ((M : ℤ) - 1) =
      ((2 : ℤ) ^ m - 1) * (((2 : ℤ) ^ m - 1) * ((M : ℤ) - 1)) -
        ((2 ^ (m + 1) : ℕ) : ℤ) * (((2 : ℤ) ^ (m - 1) - 1) * ((M : ℤ) - 1)) := by
    push_cast
    have hp2 : (2 : ℤ) ^ (m - 1) * 2 = (2 : ℤ) ^ m := by
      rw [← pow_succ, show m - 1 + 1 = m by omega]
    rw [pow_succ']
    calc
      (M : ℤ) - 1 =
          ((2 : ℤ) ^ m - 1) * (((2 : ℤ) ^ m - 1) * ((M : ℤ) - 1)) -
            ((2 : ℤ) ^ m * (2 : ℤ) ^ m - 2 * (2 : ℤ) ^ m) * ((M : ℤ) - 1) := by ring
      _ = ((2 : ℤ) ^ m - 1) * (((2 : ℤ) ^ m - 1) * ((M : ℤ) - 1)) -
            ((2 : ℤ) ^ m * ((2 : ℤ) ^ (m - 1) * 2) - 2 * (2 : ℤ) ^ m) * ((M : ℤ) - 1) := by
          rw [hp2]
      _ = ((2 : ℤ) ^ m - 1) * (((2 : ℤ) ^ m - 1) * ((M : ℤ) - 1)) -
            2 * (2 : ℤ) ^ m * (((2 : ℤ) ^ (m - 1) - 1) * ((M : ℤ) - 1)) := by ring
  have hd2 : ((2 ^ (m + 1) : ℕ) : ℤ) ∣ (M : ℤ) - 1 := by
    rw [hsq_id]
    apply dvd_sub
    · exact dvd_mul_of_dvd_right hd1 _
    · exact dvd_mul_right _ _
  have hMZ : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by
    rw [Int.ofNat_sub hMpos, Int.ofNat_one]
  rw [← hMZ] at hd2
  exact Int.natCast_dvd_natCast.mp hd2

private theorem cubic_bound_general {m t q₁ M : ℕ} (hm : 3 ≤ m) (ht_pos : 0 < t)
    (hq₁_lo : 2 ^ m - 1 ≤ q₁) (hq₁_sq : q₁ ^ 2 ≤ M) (hprod : q₁ * M = 2 ^ m * t - 1) :
    2 ^ (2 * m) - 3 * 2 ^ m + 3 ≤ t := by
  have h2m : 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hm
  have hcube : (2 ^ m - 1) ^ 3 ≤ 2 ^ m * t - 1 := by
    calc
      (2 ^ m - 1) ^ 3 ≤ q₁ ^ 3 := Nat.pow_le_pow_left hq₁_lo 3
      _ = q₁ * q₁ ^ 2 := by ring
      _ ≤ q₁ * M := Nat.mul_le_mul_left q₁ hq₁_sq
      _ = 2 ^ m * t - 1 := hprod
  have h2m_sq : 8 * 2 ^ m ≤ 2 ^ (2 * m) := by
    rw [show 2 * m = m + m by ring, pow_add]
    exact Nat.mul_le_mul_right (2 ^ m) h2m
  have hid : (2 ^ m - 1) ^ 3 + 1 = 2 ^ m * (2 ^ (2 * m) - 3 * 2 ^ m + 3) := by
    zify [show 1 ≤ 2 ^ m by omega, show 3 * 2 ^ m ≤ 2 ^ (2 * m) by omega]
    rw [show 2 * m = m * 2 by ring, pow_mul]
    ring
  have ht1 : 1 ≤ 2 ^ m * t := by
    have hmul : 2 ^ m * 1 ≤ 2 ^ m * t := Nat.mul_le_mul_left (2 ^ m) ht_pos
    omega
  have hle : 2 ^ m * (2 ^ (2 * m) - 3 * 2 ^ m + 3) ≤ 2 ^ m * t := by
    calc
      2 ^ m * (2 ^ (2 * m) - 3 * 2 ^ m + 3) = (2 ^ m - 1) ^ 3 + 1 := hid.symm
      _ ≤ (2 ^ m * t - 1) + 1 := Nat.add_le_add_right hcube 1
      _ = 2 ^ m * t := Nat.sub_add_cancel ht1
  exact Nat.le_of_mul_le_mul_left hle (by omega : 0 < 2 ^ m)

private theorem cubic_bound_even {m t q₁ M : ℕ} (hm : 3 ≤ m) (ht_pos : 0 < t)
    (hq₁_lo : 5 * 2 ^ m - 1 ≤ q₁) (hq₁_sq : q₁ ^ 2 ≤ M) (hprod : q₁ * M = 2 ^ m * t - 1) :
    125 * 2 ^ (2 * m) - 75 * 2 ^ m + 15 ≤ t := by
  have h2m : 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hm
  have hcube : (5 * 2 ^ m - 1) ^ 3 ≤ 2 ^ m * t - 1 := by
    calc
      (5 * 2 ^ m - 1) ^ 3 ≤ q₁ ^ 3 := Nat.pow_le_pow_left hq₁_lo 3
      _ = q₁ * q₁ ^ 2 := by ring
      _ ≤ q₁ * M := Nat.mul_le_mul_left q₁ hq₁_sq
      _ = 2 ^ m * t - 1 := hprod
  have h2m_sq : 8 * 2 ^ m ≤ 2 ^ (2 * m) := by
    rw [show 2 * m = m + m by ring, pow_add]
    exact Nat.mul_le_mul_right (2 ^ m) h2m
  have hid : (5 * 2 ^ m - 1) ^ 3 + 1 = 2 ^ m * (125 * 2 ^ (2 * m) - 75 * 2 ^ m + 15) := by
    zify [show 1 ≤ 5 * 2 ^ m by omega, show 75 * 2 ^ m ≤ 125 * 2 ^ (2 * m) by omega]
    rw [show 2 * m = m * 2 by ring, pow_mul]
    ring
  have ht1 : 1 ≤ 2 ^ m * t := by
    have hmul : 2 ^ m * 1 ≤ 2 ^ m * t := Nat.mul_le_mul_left (2 ^ m) ht_pos
    omega
  have hle : 2 ^ m * (125 * 2 ^ (2 * m) - 75 * 2 ^ m + 15) ≤ 2 ^ m * t := by
    calc
      2 ^ m * (125 * 2 ^ (2 * m) - 75 * 2 ^ m + 15) = (5 * 2 ^ m - 1) ^ 3 + 1 := hid.symm
      _ ≤ (2 ^ m * t - 1) + 1 := Nat.add_le_add_right hcube 1
      _ = 2 ^ m * t := Nat.sub_add_cancel ht1
  exact Nat.le_of_mul_le_mul_left hle (by omega : 0 < 2 ^ m)

/-- Semiprime Lucas index compression: if `q₁ * q₂ = 2 ^ m * t - 1` (`3 ≤ m`, `Odd t`, `¬ 3 ∣ t`)
with minus-type prime `q₁` and plus-type prime `q₂` divides `P (2 ^ (m - 2) * t) 4`, then at
`g = Nat.gcd ((q₁ + 1) / 2 ^ m) ((q₂ - 1) / 2 ^ (m + 1))` it already divides
`P (2 ^ (m - 2) * g) 4`, with `6 * 2 ^ m * g ^ 2 - 5 * g ≤ t` and `5 ≤ g` for all `m ≤ 7`. -/
def H1 : Prop :=
  ∀ m t q₁ q₂ : ℕ, 3 ≤ m → Odd t → ¬ 3 ∣ t → q₁.Prime → q₂.Prime →
    2 ^ m ∣ q₁ + 1 → ¬ 2 ^ (m + 1) ∣ q₁ + 1 → q₁ % 3 = 1 →
    6 * 2 ^ m ∣ q₂ - 1 →
    q₁ * q₂ = 2 ^ m * t - 1 →
    ((q₁ * q₂ : ℕ) : ℤ) ∣ P (2 ^ (m - 2) * t) 4 →
    let g := Nat.gcd ((q₁ + 1) / 2 ^ m) ((q₂ - 1) / 2 ^ (m + 1))
    Odd g ∧ ¬ 3 ∣ g ∧ g ∣ t ∧
      6 * 2 ^ m * g ^ 2 - 5 * g ≤ t ∧
      (m ≤ 7 → 5 ≤ g) ∧
      ((q₁ * q₂ : ℕ) : ℤ) ∣ P (2 ^ (m - 2) * g) 4

/-- Semiprime shifted-power non-divisibility under compressed Lucas index `g`. -/
def H2 : Prop :=
  ∀ k₀ e s u n q₁ q₂ : ℕ, 0 < k₀ → Odd k₀ → ¬ 3 ∣ k₀ → 2 ^ e * k₀ < 2 ^ n →
    0 < s → Odd u → ¬ 3 ∣ u → 5 ≤ u → 2 < n →
    let m := s * n + e
    let t := k₀ * u ^ n
    let g := Nat.gcd ((q₁ + 1) / 2 ^ m) ((q₂ - 1) / 2 ^ (m + 1))
    (2 ^ m * t) % 3 = 2 →
    q₁.Prime → q₂.Prime → q₁ ≤ q₂ →
    2 ^ m ∣ q₁ + 1 → ¬ 2 ^ (m + 1) ∣ q₁ + 1 → q₁ % 3 = 1 →
    (Even m → 5 * 2 ^ m - 1 ≤ q₁) →
    6 * 2 ^ m ∣ q₂ - 1 →
    q₁ * q₂ = 2 ^ m * t - 1 →
    Odd g → ¬ 3 ∣ g → g ∣ t →
    6 * 2 ^ m * g ^ 2 - 5 * g ≤ t →
    (m ≤ 7 → 5 ≤ g) →
    ¬ (((q₁ * q₂ : ℕ) : ℤ) ∣ P (2 ^ (m - 2) * g) 4)

/-- Multi-factor (`Ω(N) ≥ 3`) shifted-power non-divisibility above the cubic `minFac` barrier. -/
def H3 : Prop :=
  ∀ k₀ e s u n q₁ M : ℕ, 0 < k₀ → Odd k₀ → ¬ 3 ∣ k₀ → 2 ^ e * k₀ < 2 ^ n →
    0 < s → Odd u → ¬ 3 ∣ u → 5 ≤ u → 2 < n →
    let m := s * n + e
    let t := k₀ * u ^ n
    (2 ^ m * t) % 3 = 2 →
    q₁.Prime → ¬ M.Prime → q₁ ^ 2 ≤ M →
    2 ^ m ∣ q₁ + 1 → ¬ 2 ^ (m + 1) ∣ q₁ + 1 → q₁ % 3 = 1 →
    (Even m → 5 * 2 ^ m - 1 ≤ q₁) →
    6 * 2 ^ m ∣ M - 1 →
    2 ^ (2 * m) - 3 * 2 ^ m + 3 ≤ t →
    (Even m → 125 * 2 ^ (2 * m) - 75 * 2 ^ m + 15 ≤ t) →
    q₁ * M = 2 ^ m * t - 1 →
    ¬ (((q₁ * M : ℕ) : ℤ) ∣ P (2 ^ (m - 2) * t) 4)

theorem main : H1 → H2 → H3 → OMA.R_mo_308886_R1.H2 := by
  intro h1 h2 h3
  dsimp only [OMA.R_mo_308886_R1.H2]
  intro k s u n hk hk3 hkn hs hu hu3 hn hlarge hm_min hpass
  obtain ⟨e, k₀, hk₀_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  have hk₀_pos : 0 < k₀ := by
    by_contra! hz
    have hz' : k₀ = 0 := by omega
    rw [hz', mul_zero] at hk
    omega
  have hk₀3 : ¬ 3 ∣ k₀ := fun hd => hk3 (dvd_mul_of_dvd_right hd _)
  have hu5 : 5 ≤ u := by
    obtain ⟨ru, hru⟩ := hu
    by_cases hu1 : u = 1
    · subst hu1
      have hns : n ≤ s * n := by
        simpa using Nat.mul_le_mul_right n (show 1 ≤ s from hs)
      have hBle : 2 ^ n ≤ 2 ^ (s * n) := Nat.pow_le_pow_right (by decide) hns
      rw [one_pow, mul_one] at hlarge
      omega
    · omega
  let m := s * n + e
  let t := k₀ * u ^ n
  have hm3 : 3 ≤ m := by
    have hsn : 3 ≤ s * n := by
      have hm0 := Nat.mul_le_mul_right n (show 1 ≤ s from hs)
      simp only [one_mul] at hm0
      omega
    dsimp [m]
    omega
  have ht_odd : Odd t := hk₀_odd.mul (hu.pow)
  have ht_pos : 0 < t := by
    obtain ⟨rt, hrt⟩ := ht_odd
    omega
  have hp3 : Nat.Prime 3 := by decide
  have ht3 : ¬ 3 ∣ t := by
    intro hd
    rcases hp3.dvd_mul.mp hd with hd1 | hd2
    · exact hk₀3 hd1
    · exact hu3 (hp3.dvd_of_dvd_pow hd2)
  have hY_B : 2 ^ (s * n) * ((2 ^ e * k₀) * u ^ n) = 2 ^ m * t := by
    dsimp [m, t]
    rw [pow_add]
    ring
  have hY_b : (2 ^ e * k₀) * (2 ^ s * u) ^ n = 2 ^ m * t := by
    dsimp [m, t]
    rw [mul_pow, pow_add, pow_mul]
    ring
  have hb_even : Even (2 ^ s * u) := by
    apply even_iff_two_dvd.mpr
    exact dvd_mul_of_dvd_left (by simpa using (pow_dvd_pow (2 : ℕ) (show 1 ≤ s from hs))) u
  have hdiv4 : (2 ^ e * k₀) * (2 ^ s * u) ^ n / 4 = 2 ^ (m - 2) * t := by
    conv_lhs =>
      rw [hY_b, show m = 2 + (m - 2) by omega, pow_add, show (2 : ℕ) ^ 2 = 4 by rfl, mul_assoc]
    exact Nat.mul_div_right _ (by decide : 0 < 4)
  have hS_eq : S (2 ^ e * k₀) (2 ^ s * u) (n - 2) = P (2 ^ (m - 2) * t) 4 := by
    rw [S_eq_P hb_even (by omega), hdiv4]
  rw [hY_B, hS_eq] at hpass
  rw [hY_B] at hm_min ⊢
  have h2mt_not3 : ¬ 3 ∣ 2 ^ m * t := by
    intro hd
    rcases hp3.dvd_mul.mp hd with hd1 | hd2
    · have h32 : 3 ∣ 2 := hp3.dvd_of_dvd_pow hd1
      omega
    · exact ht3 hd2
  have hmod3_cases : (2 ^ m * t) % 3 = 1 ∨ (2 ^ m * t) % 3 = 2 := by omega
  rcases hmod3_cases with hmod1 | hmod2
  · exfalso
    have h3dvdN : 3 ∣ 2 ^ m * t - 1 := by omega
    exact three_not_dvd_P_four _ ((Int.natCast_dvd_natCast.mpr h3dvdN).trans hpass)
  · by_contra hN
    let N := 2 ^ m * t - 1
    have h2m_ge8 : 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hm3
    have hN_ge7 : 7 ≤ N := by
      have h1 : 2 ^ m * 1 ≤ 2 ^ m * t := Nat.mul_le_mul_left (2 ^ m) ht_pos
      dsimp [N]
      omega
    let q₁ := N.minFac
    let M := N / q₁
    have hq₁ : q₁.Prime := Nat.minFac_prime (by omega : N ≠ 1)
    have hq₁D : q₁ ∣ N := Nat.minFac_dvd N
    have hq₁_sqN : q₁ ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega : 0 < N) hN
    have hprod : q₁ * M = 2 ^ m * t - 1 := Nat.mul_div_cancel' hq₁D
    have hq₁_le_M : q₁ ≤ M := by
      have hmul : q₁ * q₁ ≤ q₁ * M := by simpa [pow_two, hprod] using hq₁_sqN
      exact Nat.le_of_mul_le_mul_left hmul hq₁.pos
    have hq₁_gt2 : 2 < q₁ := by
      have h2le := hq₁.two_le
      by_contra! hle2
      have hq₁2 : q₁ = 2 := by omega
      rw [hq₁2] at hq₁D
      have h2_2m : 2 ∣ 2 ^ m * t :=
        dvd_mul_of_dvd_left (by simpa using (pow_dvd_pow (2 : ℕ) (by omega : 1 ≤ m))) t
      obtain ⟨x, hx⟩ := hq₁D
      obtain ⟨y, hy⟩ := h2_2m
      dsimp [N] at hx
      omega
    have hq₁_pass : (q₁ : ℤ) ∣ P (2 ^ (m - 2) * t) 4 :=
      (Int.natCast_dvd_natCast.mpr hq₁D).trans hpass
    obtain ⟨hq₁_mod3, hq₁_type⟩ := odd_prime_dvd_P_two_pow_mul hm3 ht_odd hq₁ hq₁_gt2 hq₁_pass
    have hq₁_minus : 2 ^ m ∣ q₁ + 1 ∧ ¬ 2 ^ (m + 1) ∣ q₁ + 1 := by
      rcases hq₁_type with hmin | hplus
      · exact hmin
      · exfalso
        have hB_dvd_2m : 2 ^ (s * n) ∣ 6 * 2 ^ m := by
          have hpow_le : 2 ^ (s * n) ∣ 2 ^ m := pow_dvd_pow 2 (by dsimp [m]; omega)
          exact dvd_mul_of_dvd_right hpow_le 6
        have hB_qm1 : 2 ^ (s * n) ∣ q₁ - 1 := hB_dvd_2m.trans hplus
        have hsn3 : 3 ≤ s * n := by
          have hm0 := Nat.mul_le_mul_right n (show 1 ≤ s from hs)
          simp only [one_mul] at hm0
          omega
        have hB_ge8 : 8 ≤ 2 ^ (s * n) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hsn3
        have hB_two : 2 ^ (s * n) ∣ 2 := by
          have hB_sub : 2 ^ (s * n) ∣ (q₁ + 1) - (q₁ - 1) := Nat.dvd_sub hm_min hB_qm1
          have hsub : (q₁ + 1) - (q₁ - 1) = 2 := by omega
          rwa [hsub] at hB_sub
        have hle2 := Nat.le_of_dvd (by decide : 0 < 2) hB_two
        omega
    obtain ⟨hq₁_dvd, hq₁_ndvd⟩ := hq₁_minus
    have hq₁_lo : 2 ^ m - 1 ≤ q₁ := by
      have hle := Nat.le_of_dvd (by omega : 0 < q₁ + 1) hq₁_dvd
      omega
    have hq₁_even_lo : Even m → 5 * 2 ^ m - 1 ≤ q₁ := fun hevm =>
      minus_prime_even_bound hevm hq₁_dvd hq₁_ndvd hq₁_mod3
    have hM_ge1 : 1 ≤ M := by omega
    have hM_mod3 : M % 3 = 1 := by
      refine mod_three_one_of_prime_factors M (by omega) ?_
      intro p hp hpM
      have hpN : p ∣ N := hpM.trans ⟨q₁, by dsimp [N]; rw [← hprod, mul_comm]⟩
      have hp_gt2 : 2 < p := by
        have h2le := hp.two_le
        by_contra! hle2
        have hp2 : p = 2 := by omega
        rw [hp2] at hpN
        have h2_2m : 2 ∣ 2 ^ m * t :=
          dvd_mul_of_dvd_left (by simpa using (pow_dvd_pow (2 : ℕ) (by omega : 1 ≤ m))) t
        obtain ⟨x, hx⟩ := hpN
        obtain ⟨y, hy⟩ := h2_2m
        dsimp [N] at hx
        omega
      exact (odd_prime_dvd_P_two_pow_mul hm3 ht_odd hp hp_gt2
        ((Int.natCast_dvd_natCast.mpr hpN).trans hpass)).1
    have hM_3dvd : 3 ∣ M - 1 := by omega
    have hM_2dvd : 2 ^ (m + 1) ∣ M - 1 :=
      cofactor_two_pow_dvd hm3 ht_odd hq₁_dvd hq₁_ndvd hM_ge1 hprod
    have hM_6dvd : 6 * 2 ^ m ∣ M - 1 := by
      have hcop : Nat.Coprime 3 (2 ^ (m + 1)) :=
        Nat.Coprime.pow_right (m + 1) (by decide : Nat.Coprime 3 2)
      have hmul := hcop.mul_dvd_of_dvd_of_dvd hM_3dvd hM_2dvd
      simpa [show 3 * 2 ^ (m + 1) = 6 * 2 ^ m by rw [pow_succ]; ring] using hmul
    have hpass_prod : ((q₁ * M : ℕ) : ℤ) ∣ P (2 ^ (m - 2) * t) 4 := by
      rwa [hprod]
    by_cases hMp : M.Prime
    · obtain ⟨hg_odd, hg3, hgt, hg_lo, hg_m7, hg_pass⟩ :=
        h1 m t q₁ M hm3 ht_odd ht3 hq₁ hMp hq₁_dvd hq₁_ndvd hq₁_mod3 hM_6dvd hprod hpass_prod
      exact h2 k₀ e s u n q₁ M hk₀_pos hk₀_odd hk₀3 hkn hs hu hu3 hu5 hn
        hmod2 hq₁ hMp hq₁_le_M hq₁_dvd hq₁_ndvd hq₁_mod3 hq₁_even_lo hM_6dvd hprod
        hg_odd hg3 hgt hg_lo hg_m7 hg_pass
    · have hM_gt7 : 7 ≤ M := le_trans (by omega : 7 ≤ q₁) hq₁_le_M
      have hq₂ : M.minFac.Prime := Nat.minFac_prime (by omega : M ≠ 1)
      have hq₂D : M.minFac ∣ M := Nat.minFac_dvd M
      have hq₂_sq : M.minFac ^ 2 ≤ M := Nat.minFac_sq_le_self (by omega : 0 < M) hMp
      have hq₂_dvdN : M.minFac ∣ N := hq₂D.trans ⟨q₁, by dsimp [N]; rw [← hprod, mul_comm]⟩
      have hq₁_le_q₂ : q₁ ≤ M.minFac := Nat.minFac_le_of_dvd hq₂.two_le hq₂_dvdN
      have hq₁_sqM : q₁ ^ 2 ≤ M := (Nat.pow_le_pow_left hq₁_le_q₂ 2).trans hq₂_sq
      have hcub_gen : 2 ^ (2 * m) - 3 * 2 ^ m + 3 ≤ t :=
        cubic_bound_general hm3 ht_pos hq₁_lo hq₁_sqM hprod
      have hcub_even : Even m → 125 * 2 ^ (2 * m) - 75 * 2 ^ m + 15 ≤ t := fun hevm =>
        cubic_bound_even hm3 ht_pos (hq₁_even_lo hevm) hq₁_sqM hprod
      exact h3 k₀ e s u n q₁ M hk₀_pos hk₀_odd hk₀3 hkn hs hu hu3 hu5 hn
        hmod2 hq₁ hMp hq₁_sqM hq₁_dvd hq₁_ndvd hq₁_mod3 hq₁_even_lo hM_6dvd
        hcub_gen hcub_even hprod hpass_prod

end OMA.R_mo_308886_R1_H2_R1
