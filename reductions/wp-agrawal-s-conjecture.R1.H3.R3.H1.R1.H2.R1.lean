import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R3_H1_R1

/-!
# Wall–Sun–Sun primes: from the Fibonacci entry point to the Lucas form

Step `wp-agrawal-s-conjecture.R1.H3.R3.H1.R1.H2` states that no odd prime `q ≠ 5` has both
`q^2 ∣ F(α(q))`, where `α(q)` is the least `z > 0` with `q ∣ F(z)` (the Fibonacci entry point), and
`5^(q-1) ≡ 1 (mod q^2)`. Here the first condition is replaced by the Lucas form `L_q ≡ 1 (mod q^2)`, with
`L_q = F(q - 1) + F(q + 1)`. Formal Conjectures defines a Wall–Sun–Sun prime (`IsWallSunSunPrime`) by
`lucasNumber q ≡ 1 (mod q^2)`, with `lucasNumber` the Lucas sequence `V(1, -1)`; the two agree through the
classical identity `L_n = F(n - 1) + F(n + 1)`, which this file does not prove.

`main` proves, for every prime `q ≠ 2, 5`, that `q^2 ∣ F(α(q))` implies `L_q ≡ 1 (mod q^2)`. Write
`ε = (5/q) = ±1`. Then `α(q) ∣ q - ε`, so `q^2 ∣ F(q - ε)`. Cassini's identity
`F(q-1) F(q+1) - F(q)^2 = -1` then gives `F(q)^2 ≡ 1`, so `F(q) ≡ ε (mod q^2)`, since `F(q) ≡ ε (mod q)`. Finally
`L_q = F(q) + 2 F(q-1)` (for `ε = 1`) or `L_q = 2F(q+1) - F(q)` (for `ε = -1`), and in both cases `L_q ≡ 1 (mod q^2)`.

The hypotheses split by `q mod 5`, that is by `ε`:

* `H1`: `q ≡ ±1 (mod 5)`;
* `H2`: `q ≡ ±2 (mod 5)`.

Together they say that no prime other than 5 with `L_q ≡ 1 (mod q^2)` is a base-5 Wieferich prime (5 itself is not
Wall–Sun–Sun: `L_5 = 11`). Through the identity above this is the open leaf
`AgrawalConjecture.agrawal_conjecture.R2.H2.R1.H1` of the Formal Conjectures tree, written without the
`IsWallSunSunPrime` structure (this tree imports Mathlib only).

The congruences `F(q) ≡ (5/q)` and `2 F(q+1) ≡ (5/q) + 1 (mod q)` are proved by Binet's formula in `ZMod q`
adjoined a root of `X^2 - X - 1`, with Euler's criterion and quadratic reciprocity for `(5/q)`. Helper lemmas are
adapted from the parent reduction `wp-agrawal-s-conjecture.R1.H3.R3.H1.R1` (the Legendre-symbol lemmas, and the
entry-point divisibility argument through `Nat.fib_gcd`) and from an earlier unpublished proof of
`q ∣ F(q + 1)` for `q ≡ ±2 (mod 5)` (the Frobenius computation in `AdjoinRoot`).
-/

open Polynomial

namespace OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H1_R1_H2_R1

/-- Cassini's identity in the form `F(n+1)^2 - F(n) F(n+2) = (-1)^n`. -/
private lemma cassini_nat (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 - (Nat.fib n : ℤ) * (Nat.fib (n + 2) : ℤ) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (Nat.fib (k + 2) : ℤ) = (Nat.fib k : ℤ) + (Nat.fib (k + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two
    have h2 : (Nat.fib (k + 3) : ℤ) = (Nat.fib (k + 1) : ℤ) + (Nat.fib (k + 2) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := k + 1))
    show (Nat.fib (k + 2) : ℤ) ^ 2 - (Nat.fib (k + 1) : ℤ) * (Nat.fib (k + 3) : ℤ) =
      (-1 : ℤ) ^ (k + 1)
    rw [h2, pow_succ]
    linear_combination (-1 : ℤ) * ih + (Nat.fib (k + 2) : ℤ) * h1

/-- If `m ∣ F(k)` with `k > 0`, then the least `z > 0` with `m ∣ F(z)` divides `k`. -/
private lemma entry_dvd (m k : ℕ) (hk : 0 < k) (hmk : m ∣ Nat.fib k) :
    sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z } ∣ k := by
  have hz : sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z } ∈ { z : ℕ | 0 < z ∧ m ∣ Nat.fib z } :=
    Nat.sInf_mem ⟨k, hk, hmk⟩
  obtain ⟨hz1, hz2⟩ := hz
  have hgcd : m ∣ Nat.fib (Nat.gcd k (sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z })) := by
    rw [Nat.fib_gcd]; exact Nat.dvd_gcd hmk hz2
  have hpos : 0 < Nat.gcd k (sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z }) := Nat.gcd_pos_of_pos_left _ hk
  have hle : sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z } ≤
      Nat.gcd k (sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z }) := Nat.sInf_le ⟨hpos, hgcd⟩
  have hge : Nat.gcd k (sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z }) ≤
      sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z } := Nat.gcd_le_right _ hz1
  have heq : Nat.gcd k (sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z }) =
      sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z } := le_antisymm hge hle
  rw [← heq]; exact Nat.gcd_dvd_left _ _

/-- `of` is injective on constants, for a monic modulus of positive degree. -/
private lemma of_eq_zero {R : Type*} [CommRing R] [Nontrivial R] {f : R[X]}
    (hf : f.Monic) (hdeg : 0 < f.natDegree) {a : R} (h : AdjoinRoot.of f a = 0) : a = 0 := by
  have h1 : AdjoinRoot.mk f (C a) = 0 := by
    rw [AdjoinRoot.mk_C]; exact h
  have hdvd : f ∣ C a := AdjoinRoot.mk_eq_zero.mp h1
  by_contra hc
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hc (C_eq_zero.mp hq)
  have hmul := hf.natDegree_mul' hq0
  rw [← hq, natDegree_C] at hmul
  omega

/-- Binet modulo a prime: `F(q) ≡ 5^((q-1)/2)` and `2 F(q+1) ≡ 5^((q-1)/2) + 1 (mod q)`, for a prime
`q ≠ 2, 5`, computed in `ZMod q` adjoined a root of `X^2 - X - 1`. -/
private lemma fib_law (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hq5 : q ≠ 5) :
    (Nat.fib q : ZMod q) = 5 ^ (q / 2) ∧ 2 * (Nat.fib (q + 1) : ZMod q) = 5 ^ (q / 2) + 1 := by
  have hqp : Nat.Prime q := Fact.out
  have : Fact (1 < q) := ⟨hqp.one_lt⟩
  have hqodd : Odd q := hqp.odd_of_ne_two hq2
  set f : (ZMod q)[X] := X ^ 2 - X - 1 with hf
  have hfmonic : f.Monic := by
    rw [hf, show (X ^ 2 - X - (1 : (ZMod q)[X])) = X ^ 2 - (X + C 1) by rw [sub_sub, C_1]]
    refine Monic.sub_of_left (monic_X_pow 2) ?_
    rw [degree_X_add_C, degree_X_pow]; norm_num
  have hfdeg : 0 < f.natDegree := by
    rw [hf, show (X ^ 2 - X - (1 : (ZMod q)[X])) = X ^ 2 - (X + C 1) by rw [sub_sub, C_1]]
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    · norm_num
    · rw [natDegree_X_add_C, natDegree_X_pow]; norm_num
  set α : AdjoinRoot f := AdjoinRoot.root f with hα
  have hα2 : α ^ 2 = α + 1 := by
    have h0 : AdjoinRoot.mk f (X ^ 2 - X - 1) = 0 := AdjoinRoot.mk_self
    have h1 : AdjoinRoot.mk f (X ^ 2 - X - 1) = α ^ 2 - α - 1 := by
      simp only [map_sub, map_pow, AdjoinRoot.mk_X, map_one, hα]
    rw [h1] at h0
    linear_combination h0
  have hβ2 : (1 - α) ^ 2 = (1 - α) + 1 := by
    have h : (1 - α) ^ 2 = 1 - 2 * α + α ^ 2 := by ring
    rw [h, hα2]; ring
  have hsq5 : (2 * α - 1) ^ 2 = 5 := by
    linear_combination 4 * hα2
  have h5u : IsUnit (5 : AdjoinRoot f) := by
    have hqd : ¬ 5 ∣ q := fun hd =>
      hq5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqp).mp hd).symm
    have h5q : Nat.Coprime 5 q :=
      (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).mpr hqd
    have h := IsUnit.map (AdjoinRoot.of f) ((ZMod.isUnit_iff_coprime 5 q).mpr h5q)
    rwa [show (AdjoinRoot.of f) ((5 : ℕ)) = (5 : AdjoinRoot f) from map_natCast _ 5] at h
  have hu : IsUnit (2 * α - 1) :=
    (isUnit_pow_iff (n := 2) (by norm_num)).mp (by rw [hsq5]; exact h5u)
  -- `a ^ n = (a ^ 2) ^ (n / 2) * a` for odd `n`, with `n` a variable so that rewriting the
  -- exponent never touches `q`
  have hpowq : ∀ (a : AdjoinRoot f) (n : ℕ), n % 2 = 1 → a ^ n = (a ^ 2) ^ (n / 2) * a := by
    intro a n hn
    have h1 : n = 2 * (n / 2) + 1 := by omega
    calc a ^ n = a ^ (2 * (n / 2) + 1) := by
          conv_lhs => rw [h1]
      _ = (a ^ 2) ^ (n / 2) * a := by rw [pow_succ, pow_mul]
  have hfrob_add : ∀ x y : AdjoinRoot f, (x + y) ^ q = x ^ q + y ^ q := by
    intro x y
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective (g := f) x
    obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective (g := f) y
    rw [← map_add, ← map_pow, add_pow_char, map_add, map_pow, map_pow]
  have hfrob : (2 * α - 1) ^ q = 2 * α ^ q - 1 := by
    have h1 : (2 : AdjoinRoot f) ^ q = 2 := by
      rw [show (2 : AdjoinRoot f) = AdjoinRoot.of f 2 from (map_natCast _ 2).symm,
        ← map_pow, ZMod.pow_card]
    rw [sub_eq_add_neg, hfrob_add, mul_pow, h1, hqodd.neg_pow (1 : AdjoinRoot f), one_pow]
    ring
  have hneg : (1 - α) ^ q = 1 - α ^ q := by
    rw [sub_eq_add_neg, hfrob_add, one_pow, hqodd.neg_pow α]
    ring
  have hkey : 2 * α ^ q - 1 = AdjoinRoot.of f ((5 : ZMod q) ^ (q / 2)) * (2 * α - 1) := by
    rw [← hfrob, hpowq (2 * α - 1) q (Nat.odd_iff.mp hqodd), hsq5, map_pow]
    congr 2
  have hbinet : ∀ n : ℕ,
      α ^ n - (1 - α) ^ n = (Nat.fib n : AdjoinRoot f) * (α - (1 - α)) := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more n ih1 ih2 =>
      calc α ^ (n + 2) - (1 - α) ^ (n + 2)
          = (α ^ (n + 1) - (1 - α) ^ (n + 1)) + (α ^ n - (1 - α) ^ n) := by
            rw [pow_add α n 2, pow_add (1 - α) n 2, hα2, hβ2, pow_succ' α n, pow_succ' (1 - α) n]
            ring
        _ = ((Nat.fib (n + 1) : AdjoinRoot f) + (Nat.fib n : AdjoinRoot f))
              * (α - (1 - α)) := by
            rw [ih1, ih2]; ring
        _ = (Nat.fib (n + 2) : AdjoinRoot f) * (α - (1 - α)) := by
            rw [Nat.fib_add_two]; push_cast; ring
  have hA : (Nat.fib q : AdjoinRoot f) = AdjoinRoot.of f ((5 : ZMod q) ^ (q / 2)) := by
    have h := hbinet q
    rw [hneg] at h
    have h' : (Nat.fib q : AdjoinRoot f) * (2 * α - 1) =
        AdjoinRoot.of f ((5 : ZMod q) ^ (q / 2)) * (2 * α - 1) := by
      rw [← hkey]; linear_combination (-1 : AdjoinRoot f) * h
    exact hu.mul_left_inj.mp h'
  have hB : 2 * (Nat.fib (q + 1) : AdjoinRoot f) =
      AdjoinRoot.of f ((5 : ZMod q) ^ (q / 2)) + 1 := by
    have h := hbinet (q + 1)
    rw [pow_succ α q, pow_succ (1 - α) q, hneg] at h
    have h' : 2 * (Nat.fib (q + 1) : AdjoinRoot f) * (2 * α - 1) =
        (AdjoinRoot.of f ((5 : ZMod q) ^ (q / 2)) + 1) * (2 * α - 1) := by
      linear_combination (-2 : AdjoinRoot f) * h + hkey
    exact hu.mul_left_inj.mp h'
  constructor
  · have h0 : AdjoinRoot.of f ((Nat.fib q : ZMod q) - 5 ^ (q / 2)) = 0 := by
      rw [map_sub, map_natCast, hA, sub_self]
    exact sub_eq_zero.mp (of_eq_zero hfmonic hfdeg h0)
  · have h0 : AdjoinRoot.of f (2 * (Nat.fib (q + 1) : ZMod q) - (5 ^ (q / 2) + 1)) = 0 := by
      rw [map_sub, map_mul, map_natCast, map_add, map_one,
        show AdjoinRoot.of f (2 : ZMod q) = 2 from map_ofNat _ 2, hB, sub_self]
    exact sub_eq_zero.mp (of_eq_zero hfmonic hfdeg h0)

/-- Euler's criterion with quadratic reciprocity: `5^((q-1)/2) ≡ (5/q) = (q/5) (mod q)`. -/
private lemma five_pow_half_eq (q : ℕ) [Fact q.Prime] [Fact (Nat.Prime 5)] (hq2 : q ≠ 2) :
    (5 : ZMod q) ^ (q / 2) = ((legendreSym 5 q : ℤ) : ZMod q) := by
  rw [← legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := q) (by norm_num) hq2,
    legendreSym.eq_pow]
  simp

private lemma natCast_zmod_of_mod {n s c : ℕ} (hs : s < c) (h : n % c = s) :
    (n : ZMod c) = ((s : ℕ) : ZMod c) :=
  (ZMod.natCast_eq_natCast_iff n s c).mpr (by show n % c = s % c; rw [h, Nat.mod_eq_of_lt hs])

private lemma zmod_five_facts :
    ((1 : ℕ) : ZMod 5) ≠ 0 ∧ ((4 : ℕ) : ZMod 5) ≠ 0 ∧ IsSquare ((1 : ℕ) : ZMod 5) ∧
      IsSquare ((4 : ℕ) : ZMod 5) ∧ ¬ IsSquare ((2 : ℕ) : ZMod 5) ∧ ¬ IsSquare ((3 : ℕ) : ZMod 5) :=
  ⟨by decide, by decide, ⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide⟩

private lemma legendreSym_five_one {n : ℕ} [Fact (Nat.Prime 5)] (h : n % 5 = 1 ∨ n % 5 = 4) :
    legendreSym 5 n = 1 := by
  obtain ⟨h1, h4, s1, s4, -, -⟩ := zmod_five_facts
  rcases h with h | h
  · have hn : (n : ZMod 5) = ((1 : ℕ) : ZMod 5) := natCast_zmod_of_mod (by norm_num) h
    have hkey := legendreSym.eq_one_iff' 5 (a := n) (by rw [hn]; exact h1)
    rw [hkey, hn]
    exact s1
  · have hn : (n : ZMod 5) = ((4 : ℕ) : ZMod 5) := natCast_zmod_of_mod (by norm_num) h
    have hkey := legendreSym.eq_one_iff' 5 (a := n) (by rw [hn]; exact h4)
    rw [hkey, hn]
    exact s4

private lemma legendreSym_five_neg_one {n : ℕ} [Fact (Nat.Prime 5)] (h : n % 5 = 2 ∨ n % 5 = 3) :
    legendreSym 5 n = -1 := by
  obtain ⟨-, -, -, -, s2, s3⟩ := zmod_five_facts
  rcases h with h | h
  · have hn : (n : ZMod 5) = ((2 : ℕ) : ZMod 5) := natCast_zmod_of_mod (by norm_num) h
    have hkey := legendreSym.eq_neg_one_iff' 5 (a := n)
    rw [hkey, hn]
    exact s2
  · have hn : (n : ZMod 5) = ((3 : ℕ) : ZMod 5) := natCast_zmod_of_mod (by norm_num) h
    have hkey := legendreSym.eq_neg_one_iff' 5 (a := n)
    rw [hkey, hn]
    exact s3

/-- If `q ∣ F(q) - s` with `s = ±1` and `q^2 ∣ F(q)^2 - 1`, then `q^2 ∣ F(q) - s` (`q` an odd prime). -/
private lemma sq_lift {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (b s : ℤ) (hs : s = 1 ∨ s = -1)
    (hd : (q : ℤ) ∣ b - s) (hd2 : (q : ℤ) ^ 2 ∣ b ^ 2 - 1) : (q : ℤ) ^ 2 ∣ b - s := by
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hnd2 : ¬ (q : ℤ) ∣ 2 := by
    intro h
    have h' : q ∣ 2 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) h'
    have := hq.two_le
    omega
  have hfac : b ^ 2 - 1 = (b - s) * (b + s) := by rcases hs with rfl | rfl <;> ring
  have hnd : ¬ (q : ℤ) ∣ (b + s) := by
    intro h
    apply hnd2
    have h3 := dvd_sub h hd
    rcases hs with rfl | rfl
    · rwa [show b + 1 - (b - 1) = (2 : ℤ) by ring] at h3
    · rw [show b + -1 - (b - -1) = -(2 : ℤ) by ring] at h3
      exact (dvd_neg).mp h3
  have hcop : IsCoprime ((q : ℤ) ^ 2) (b + s) :=
    ((Irreducible.coprime_iff_not_dvd hqZ.irreducible).mpr hnd).pow_left
  rw [hfac] at hd2
  exact hcop.dvd_of_dvd_mul_right hd2

/-- A prime `q ≡ ±1 (mod 5)` with `L_q ≡ 1 (mod q^2)` is not a base-5 Wieferich prime. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → (q % 5 = 1 ∨ q % 5 = 4) →
    Nat.fib (q - 1) + Nat.fib (q + 1) ≡ 1 [MOD q ^ 2] → ¬ 5 ^ (q - 1) ≡ 1 [MOD q ^ 2]

/-- A prime `q ≡ ±2 (mod 5)` with `L_q ≡ 1 (mod q^2)` is not a base-5 Wieferich prime. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → (q % 5 = 2 ∨ q % 5 = 3) →
    Nat.fib (q - 1) + Nat.fib (q + 1) ≡ 1 [MOD q ^ 2] → ¬ 5 ^ (q - 1) ≡ 1 [MOD q ^ 2]

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H1_R1.H2 := by
  intro h1 h2 q hq hq2 hq5 hboth
  obtain ⟨hw, hwief⟩ := hboth
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  obtain ⟨hlawA, hlawB⟩ := fib_law q hq2 hq5
  rw [five_pow_half_eq q hq2] at hlawA hlawB
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hsumN : Nat.fib (q + 1) = Nat.fib (q - 1) + Nat.fib q := Nat.fib_add_one (by omega)
  have hsum : (Nat.fib (q + 1) : ℤ) = (Nat.fib (q - 1) : ℤ) + (Nat.fib q : ℤ) := by
    exact_mod_cast hsumN
  have hsumZ : (Nat.fib (q + 1) : ZMod q) = (Nat.fib (q - 1) : ZMod q) + (Nat.fib q : ZMod q) := by
    rw [hsumN, Nat.cast_add]
  have hcas : (Nat.fib q : ℤ) ^ 2 - (Nat.fib (q - 1) : ℤ) * (Nat.fib (q + 1) : ℤ) = 1 := by
    have h := cassini_nat (q - 1)
    rw [show q - 1 + 1 = q by omega, show q - 1 + 2 = q + 1 by omega] at h
    rw [h]
    exact Even.neg_one_pow ⟨q / 2, by omega⟩
  by_cases hcase : q % 5 = 1 ∨ q % 5 = 4
  · rw [legendreSym_five_one hcase] at hlawA hlawB
    push_cast at hlawA hlawB
    have hc1 : (Nat.fib (q + 1) : ZMod q) = 1 :=
      mul_left_cancel₀ h2ne (by rw [hlawB]; ring)
    have ha0 : (Nat.fib (q - 1) : ZMod q) = 0 := by
      rw [hc1, hlawA] at hsumZ
      linear_combination (-1 : ZMod q) * hsumZ
    have hqa : q ∣ Nat.fib (q - 1) := (ZMod.natCast_eq_zero_iff _ q).mp ha0
    have hent := entry_dvd q (q - 1) (by omega) hqa
    have hq2a : q ^ 2 ∣ Nat.fib (q - 1) := dvd_trans hw (Nat.fib_dvd _ _ hent)
    have hq2aZ : (q : ℤ) ^ 2 ∣ (Nat.fib (q - 1) : ℤ) := by exact_mod_cast hq2a
    have hqb : (q : ℤ) ∣ (Nat.fib q : ℤ) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hlawA, sub_self]
    have hb2 : (q : ℤ) ^ 2 ∣ (Nat.fib q : ℤ) ^ 2 - 1 := by
      have e : (Nat.fib q : ℤ) ^ 2 - 1 = (Nat.fib (q - 1) : ℤ) * (Nat.fib (q + 1) : ℤ) := by
        linear_combination hcas
      rw [e]
      exact dvd_mul_of_dvd_left hq2aZ _
    have hb := sq_lift hq hq2 (Nat.fib q : ℤ) 1 (Or.inl rfl) hqb hb2
    apply h1 q hq hcase _ hwief
    rw [Nat.modEq_iff_dvd]
    push_cast
    obtain ⟨x, hx⟩ := hb
    obtain ⟨y, hy⟩ := hq2aZ
    exact ⟨-x - 2 * y, by linear_combination (-1 : ℤ) * hsum - hx - 2 * hy⟩
  · have hcase' : q % 5 = 2 ∨ q % 5 = 3 := by
      have h0 : q % 5 ≠ 0 := by
        intro h0
        exact hq5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp
          (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    rw [legendreSym_five_neg_one hcase'] at hlawA hlawB
    push_cast at hlawA hlawB
    have hc0 : (Nat.fib (q + 1) : ZMod q) = 0 :=
      mul_left_cancel₀ h2ne (by rw [hlawB]; ring)
    have hqc : q ∣ Nat.fib (q + 1) := (ZMod.natCast_eq_zero_iff _ q).mp hc0
    have hent := entry_dvd q (q + 1) (by omega) hqc
    have hq2c : q ^ 2 ∣ Nat.fib (q + 1) := dvd_trans hw (Nat.fib_dvd _ _ hent)
    have hq2cZ : (q : ℤ) ^ 2 ∣ (Nat.fib (q + 1) : ℤ) := by exact_mod_cast hq2c
    have hqb : (q : ℤ) ∣ (Nat.fib q : ℤ) - -1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp [hlawA]
    have hb2 : (q : ℤ) ^ 2 ∣ (Nat.fib q : ℤ) ^ 2 - 1 := by
      have e : (Nat.fib q : ℤ) ^ 2 - 1 = (Nat.fib (q - 1) : ℤ) * (Nat.fib (q + 1) : ℤ) := by
        linear_combination hcas
      rw [e]
      exact dvd_mul_of_dvd_right hq2cZ _
    have hb := sq_lift hq hq2 (Nat.fib q : ℤ) (-1) (Or.inr rfl) hqb hb2
    apply h2 q hq hcase' _ hwief
    rw [Nat.modEq_iff_dvd]
    push_cast
    obtain ⟨x, hx⟩ := hb
    obtain ⟨y, hy⟩ := hq2cZ
    exact ⟨x - 2 * y, by linear_combination hsum + hx - 2 * hy⟩

end OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H1_R1_H2_R1
