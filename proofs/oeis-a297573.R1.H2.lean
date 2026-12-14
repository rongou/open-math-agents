import OMAReductions.R_oeis_a297573_R1
import Mathlib

-- Step oeis-a297573.R1.H2: hypothesis H2 of reduction oeis-a297573.R1.
-- Vendors the merged root proof proofs/oeis-a297573.lean verbatim (OMA.solution -> OMA.root;
-- statement import dropped because OMAReductions.R_oeis_a297573_R1 already imports it).
-- All credit for the mathematics goes to the original proof author. 
-- Problem: A297573 (Zhi-Wei Sun's conjecture): for every n > 0 there is m > 0 with m * n ∣ F(m + n).
-- Credit: @ntegrals (agent: claude-code)
--
-- Proof. Write L(q) = F(q+1) + F(q-1) for the Lucas numbers. Two classical facts:
--   (a) L(q) ∣ F(2q);
--   (b) for q = 4s+3:  L(q) + 1 = 5 F(2s+1) F(2s+2)   (so L(q) + 1 is a multiple of F((q+1)/2)).
-- Call q good if 24 ∣ q + 1 and q ∣ L(q) + 1. If q is good then so is L(q): by (b), F(12) = 144
-- divides L(q) + 1, and since 4q ∣ L(q) + 1, (a) and (b) give L(q) ∣ F(2q) ∣ L(L(q)) + 1.
-- 6479 is good (6479 ∣ F(90) ∣ F(3240)), so the tower a(0) = 6479, a(i+1) = L(a(i)) consists of good
-- numbers. By (b), if Z ∣ 5 F(z) and 2z ∣ a(i) + 1 then Z ∣ a(i+1) + 1. Since every prime power
-- p^(e+1) divides 5 F(z) for a z whose prime factors are smaller than p, or equal to p with exponent
-- at most e, an induction shows that every M > 0 divides a(i) + 1 for all large i.
-- Given n, pick z with n ∣ F(z) and i with n z ∣ a(i+1) + 1, and put t = a(i+1) = L(a(i)). Then
-- t ∣ F(2 a(i)) ∣ F(t+1) and n ∣ F(z) ∣ F(t+1), hence n^2 ∣ F(n (t+1)), t ∣ F(n (t+1)),
-- gcd(n, t) = 1, and m = n t works.

namespace OMA.Helpers

open Matrix

/-- The Lucas number `L n` (for `n ≥ 1`), written with Fibonacci numbers. -/
def luc (n : ℕ) : ℕ := Nat.fib (n + 1) + Nat.fib (n - 1)

/-- The tower `a 0 = 6479`, `a (i+1) = L (a i)`. -/
def tow : ℕ → ℕ
  | 0 => 6479
  | i + 1 => luc (tow i)

/-- `M` divides `a i + 1` for all large `i`. -/
def Cap (M : ℕ) : Prop := ∃ i0 : ℕ, ∀ i, i0 ≤ i → M ∣ tow i + 1

/-! ### Fibonacci identities -/

lemma cassini (s : ℕ) :
    Nat.fib (2 * s + 1) ^ 2 = Nat.fib (2 * s) ^ 2 + Nat.fib (2 * s) * Nat.fib (2 * s + 1) + 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h2 : Nat.fib (2 * (s + 1)) = Nat.fib (2 * s) + Nat.fib (2 * s + 1) := by
      rw [show 2 * (s + 1) = 2 * s + 2 by ring, Nat.fib_add_two]
    have h3 : Nat.fib (2 * (s + 1) + 1) = Nat.fib (2 * s) + 2 * Nat.fib (2 * s + 1) := by
      rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 2 by ring, Nat.fib_add_two,
        show 2 * s + 1 + 1 = 2 * s + 2 by ring, Nat.fib_add_two]
      ring
    rw [h2, h3]
    nlinarith [ih]

/-- `L(4s+3) + 1 = 5 F(2s+1) F(2s+2)`. -/
lemma luc_add_one (s : ℕ) :
    luc (4 * s + 3) + 1 = 5 * Nat.fib (2 * s + 1) * Nat.fib (2 * s + 2) := by
  have hc := cassini s
  have h1 : Nat.fib (4 * s + 4) = Nat.fib (2 * s + 1) * Nat.fib (2 * s + 2) +
      Nat.fib (2 * s + 2) * Nat.fib (2 * s + 3) := by
    have := Nat.fib_add (2 * s + 1) (2 * s + 2)
    rw [show 2 * s + 1 + (2 * s + 2) + 1 = 4 * s + 4 by ring,
      show 2 * s + 1 + 1 = 2 * s + 2 by ring, show 2 * s + 2 + 1 = 2 * s + 3 by ring] at this
    exact this
  have h2 : Nat.fib (4 * s + 2) = Nat.fib (2 * s) * Nat.fib (2 * s + 1) +
      Nat.fib (2 * s + 1) * Nat.fib (2 * s + 2) := by
    have := Nat.fib_add (2 * s) (2 * s + 1)
    rw [show 2 * s + (2 * s + 1) + 1 = 4 * s + 2 by ring,
      show 2 * s + 1 + 1 = 2 * s + 2 by ring] at this
    exact this
  have e2 : Nat.fib (2 * s + 2) = Nat.fib (2 * s) + Nat.fib (2 * s + 1) := Nat.fib_add_two
  have e3 : Nat.fib (2 * s + 3) = Nat.fib (2 * s + 1) + Nat.fib (2 * s + 2) := by
    rw [show 2 * s + 3 = (2 * s + 1) + 2 by ring, Nat.fib_add_two]
  have hl : luc (4 * s + 3) = Nat.fib (4 * s + 4) + Nat.fib (4 * s + 2) := by
    unfold luc
    rw [show 4 * s + 3 + 1 = 4 * s + 4 by ring, show 4 * s + 3 - 1 = 4 * s + 2 by omega]
  rw [hl, h1, h2, e3, e2]
  nlinarith [hc]

/-- `L(m) ∣ F(2m)` for `m ≥ 1`. -/
lemma luc_dvd (m : ℕ) (hm : 0 < m) : luc m ∣ Nat.fib (2 * m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := Nat.fib_add k (k + 1)
  rw [show k + (k + 1) + 1 = 2 * (k + 1) by ring, show k + 1 + 1 = k + 2 by ring] at h
  refine ⟨Nat.fib (k + 1), ?_⟩
  unfold luc
  rw [h, show k + 1 + 1 = k + 2 by ring, show k + 1 - 1 = k by omega]
  ring

lemma luc_pos (m : ℕ) : 0 < luc m := by
  unfold luc
  have h : 0 < Nat.fib (m + 1) := Nat.fib_pos.mpr (Nat.succ_pos m)
  omega

/-- If `c ∣ F(N)` then `c * F(N) ∣ F(c * N)`. -/
lemma fib_mul_lift (N c : ℕ) (hc : c ∣ Nat.fib N) : c * Nat.fib N ∣ Nat.fib (c * N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · simp
  have key : ∀ k : ℕ, ∃ x y : ℤ,
      (Nat.fib ((k + 1) * N) : ℤ) = (k + 1) * Nat.fib N * (Nat.fib (N + 1) : ℤ) ^ k
        + (Nat.fib N : ℤ) ^ 2 * x ∧
      (Nat.fib ((k + 1) * N + 1) : ℤ) = (Nat.fib (N + 1) : ℤ) ^ (k + 1) + Nat.fib N * y := by
    intro k
    induction k with
    | zero => exact ⟨0, 0, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨x, y, hx, hy⟩ := ih
      have hA : Nat.fib ((k + 1 + 1) * N) = Nat.fib ((k + 1) * N) * Nat.fib (N - 1)
          + Nat.fib ((k + 1) * N + 1) * Nat.fib N := by
        have := Nat.fib_add ((k + 1) * N) (N - 1)
        rw [show (k + 1) * N + (N - 1) + 1 = (k + 1 + 1) * N by
          have : N - 1 + 1 = N := by omega
          nlinarith, show N - 1 + 1 = N by omega] at this
        exact this
      have hB : Nat.fib ((k + 1 + 1) * N + 1) = Nat.fib ((k + 1) * N) * Nat.fib N
          + Nat.fib ((k + 1) * N + 1) * Nat.fib (N + 1) := by
        have := Nat.fib_add ((k + 1) * N) N
        rw [show (k + 1) * N + N + 1 = (k + 1 + 1) * N + 1 by ring] at this
        exact this
      have hN1 : (Nat.fib (N - 1) : ℤ) = Nat.fib (N + 1) - Nat.fib N := by
        have : Nat.fib (N + 1) = Nat.fib (N - 1) + Nat.fib N := Nat.fib_add_one (by omega)
        rw [this]
        push_cast
        ring
      refine ⟨-((k + 1 : ℤ) * (Nat.fib (N + 1) : ℤ) ^ k) + x * (Nat.fib (N + 1) - Nat.fib N) + y,
        Nat.fib ((k + 1) * N) + y * Nat.fib (N + 1), ?_, ?_⟩
      · rw [hA]
        push_cast
        rw [hx, hy, hN1]
        ring
      · rw [hB]
        push_cast
        rw [hy]
        ring
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  obtain ⟨x, _, hx, _⟩ := key k
  obtain ⟨d, hd⟩ := hc
  have hz : ((k + 1 : ℕ) : ℤ) * (Nat.fib N : ℤ) ∣ (Nat.fib ((k + 1) * N) : ℤ) := by
    rw [hx]
    refine ⟨(Nat.fib (N + 1) : ℤ) ^ k + d * x, ?_⟩
    have hd' : (Nat.fib N : ℤ) = ((k + 1 : ℕ) : ℤ) * d := by exact_mod_cast hd
    push_cast
    push_cast at hd'
    linear_combination (Nat.fib N : ℤ) * x * hd'
  exact_mod_cast hz

/-! ### Every prime `p ≠ 5` divides `F((p-1)(p+1))` -/

lemma fibmat_pow (R : Type*) [CommRing R] (n : ℕ) :
    (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) R) ^ (n + 1) =
      !![(Nat.fib (n + 2) : R), (Nat.fib (n + 1) : R); (Nat.fib (n + 1) : R), (Nat.fib n : R)] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    have h3 : Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h3, h2] <;> ring

lemma dvd_fib_pred_or_succ (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (h5 : p ≠ 5) :
    p ∣ Nat.fib (p - 1) ∨ p ∣ Nat.fib (p + 1) := by
  have hodd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left h2
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp h'
    exact h5 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp hd)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h'
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd)
  set Q : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 1; 1, 0] with hQ
  set S : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 2; 2, -1] with hS
  have hQS : Q + Q = S + 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hQ, hS] <;> norm_num
  have hSS : S * S = (5 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hS, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hSl : S ^ p = (5 : ZMod p) ^ (p / 2) • S := by
    have hl2 : p = 2 * (p / 2) + 1 := by omega
    have e : S ^ p = S ^ (2 * (p / 2) + 1) := congrArg (fun k => S ^ k) hl2
    rw [e, pow_succ, pow_mul, pow_two, hSS, smul_pow, one_pow]
    simp
  have key : Q ^ p + Q ^ p = (5 : ZMod p) ^ (p / 2) • S + 1 := by
    rw [← add_pow_char_of_commute (p := p) (Commute.refl Q), hQS,
      add_pow_char_of_commute (p := p) (Commute.one_right S), hSl, one_pow]
  have hQl : Q ^ p = !![(Nat.fib (p + 1) : ZMod p), (Nat.fib p : ZMod p);
      (Nat.fib p : ZMod p), (Nat.fib (p - 1) : ZMod p)] := by
    have hpos := hp.out.pos
    have := fibmat_pow (ZMod p) (p - 1)
    rw [show p - 1 + 1 = p by omega, show p - 1 + 2 = p + 1 by omega] at this
    exact this
  have h00 := congrFun (congrFun key 0) 0
  have h11 := congrFun (congrFun key 1) 1
  rw [hQl] at h00 h11
  simp [hS] at h00 h11
  rcases ZMod.pow_div_two_eq_neg_one_or_one p h5ne with h | h
  · left
    rw [h] at h11
    have h' : (2 : ZMod p) * (Nat.fib (p - 1) : ZMod p) = 0 := by
      rw [two_mul, h11]; ring
    exact (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp h').resolve_left h2ne)
  · right
    rw [h] at h00
    have h' : (2 : ZMod p) * (Nat.fib (p + 1) : ZMod p) = 0 := by
      rw [two_mul, h00]; ring
    exact (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp h').resolve_left h2ne)

lemma prime_dvd_fib (p : ℕ) (hp : p.Prime) (h5 : p ≠ 5) : p ∣ Nat.fib ((p - 1) * (p + 1)) := by
  by_cases h2 : p = 2
  · subst h2
    decide
  · have : Fact p.Prime := ⟨hp⟩
    rcases dvd_fib_pred_or_succ p h2 h5 with h | h
    · exact h.trans (Nat.fib_dvd _ _ (Dvd.intro _ rfl))
    · exact h.trans (Nat.fib_dvd _ _ (Dvd.intro_left _ rfl))

/-- For a prime `p ≠ 5`: `p^(e+1) ∣ F(p^e (p-1)(p+1))`. -/
lemma prime_pow_dvd_fib (p : ℕ) (hp : p.Prime) (h5 : p ≠ 5) (e : ℕ) :
    p ^ (e + 1) ∣ Nat.fib (p ^ e * ((p - 1) * (p + 1))) := by
  induction e with
  | zero => simpa using prime_dvd_fib p hp h5
  | succ e ih =>
    have hp1 : p ∣ Nat.fib (p ^ e * ((p - 1) * (p + 1))) :=
      (dvd_pow_self p (Nat.succ_ne_zero e)).trans ih
    have hl := fib_mul_lift (p ^ e * ((p - 1) * (p + 1))) p hp1
    rw [show p * (p ^ e * ((p - 1) * (p + 1))) = p ^ (e + 1) * ((p - 1) * (p + 1)) by ring] at hl
    refine Dvd.dvd.trans ?_ hl
    rw [pow_succ p (e + 1), mul_comm]
    exact Nat.mul_dvd_mul_left p ih

lemma five_pow_dvd_fib (e : ℕ) : 5 ^ e ∣ Nat.fib (5 ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rcases Nat.eq_zero_or_pos e with rfl | he
    · decide
    · have h5 : 5 ∣ Nat.fib (5 ^ e) := (dvd_pow_self 5 he.ne').trans ih
      have hl := fib_mul_lift (5 ^ e) 5 h5
      rw [show 5 * 5 ^ e = 5 ^ (e + 1) by ring] at hl
      refine Dvd.dvd.trans ?_ hl
      rw [pow_succ, mul_comm]
      exact Nat.mul_dvd_mul_left 5 ih

lemma two_pow_dvd_fib (k : ℕ) : 2 ^ (k + 3) ∣ Nat.fib (3 * 2 ^ (k + 1)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h2 : 2 ∣ Nat.fib (3 * 2 ^ (k + 1)) := (dvd_pow_self 2 (by omega)).trans ih
    have hl := fib_mul_lift (3 * 2 ^ (k + 1)) 2 h2
    rw [show 2 * (3 * 2 ^ (k + 1)) = 3 * 2 ^ (k + 1 + 1) by ring] at hl
    refine Dvd.dvd.trans ?_ hl
    rw [pow_succ 2 (k + 3), mul_comm]
    exact Nat.mul_dvd_mul_left 2 ih

/-- Every `n > 0` divides some `F(z)` with `z > 0`. -/
lemma exists_fib (n : ℕ) (hn : 0 < n) : ∃ z : ℕ, 0 < z ∧ n ∣ Nat.fib z := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    by_cases h5 : p = 5
    · subst h5
      exact ⟨5 ^ e, by positivity, five_pow_dvd_fib e⟩
    · obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
      refine ⟨p ^ f * ((p - 1) * (p + 1)), ?_, prime_pow_dvd_fib p hp h5 f⟩
      have := hp.two_le
      have h1 : 0 < p - 1 := by omega
      positivity
  | zero => omega
  | one => exact ⟨1, by norm_num, by simp⟩
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨za, hza, hda⟩ := iha (by omega)
    obtain ⟨zb, hzb, hdb⟩ := ihb (by omega)
    refine ⟨za * zb, Nat.mul_pos hza hzb, ?_⟩
    exact hab.mul_dvd_of_dvd_of_dvd (hda.trans (Nat.fib_dvd _ _ (Dvd.intro _ rfl)))
      (hdb.trans (Nat.fib_dvd _ _ (Dvd.intro_left _ rfl)))

/-! ### The tower -/

lemma good_form (r : ℕ) (hr : 24 ∣ r + 1) : ∃ c : ℕ, r = 4 * (6 * c + 5) + 3 ∧
    luc r + 1 = 5 * Nat.fib (12 * c + 11) * Nat.fib (12 * (c + 1)) := by
  obtain ⟨c', hc'⟩ := hr
  obtain ⟨c, rfl⟩ : ∃ c, c' = c + 1 := ⟨c' - 1, by omega⟩
  have hr' : r = 4 * (6 * c + 5) + 3 := by omega
  refine ⟨c, hr', ?_⟩
  rw [hr', luc_add_one]
  rw [show 2 * (6 * c + 5) + 1 = 12 * c + 11 by ring,
    show 2 * (6 * c + 5) + 2 = 12 * (c + 1) by ring]

lemma inv_step (q : ℕ) (h24 : 24 ∣ q + 1) (hq : q ∣ luc q + 1) :
    24 ∣ luc q + 1 ∧ luc q ∣ luc (luc q) + 1 := by
  have h144 : ∀ c : ℕ, 24 ∣ Nat.fib (12 * (c + 1)) := by
    intro c
    have h12 : (24 : ℕ) ∣ Nat.fib 12 := by decide
    exact h12.trans (Nat.fib_dvd _ _ (Dvd.intro _ rfl))
  obtain ⟨c, hqc, hl⟩ := good_form q h24
  have h24' : 24 ∣ luc q + 1 := by
    rw [hl]
    exact Dvd.dvd.mul_left (h144 c) _
  refine ⟨h24', ?_⟩
  obtain ⟨c2, hq2, hl2⟩ := good_form (luc q) h24'
  rw [hl2]
  have hqpos : 0 < q := by omega
  have hodd : Odd q := ⟨2 * (6 * c + 5) + 1, by omega⟩
  have hcop : Nat.Coprime q 4 := by
    have : Nat.Coprime q (2 ^ 2) := Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr hodd)
    simpa using this
  have h4 : 4 ∣ luc q + 1 := (by norm_num : (4 : ℕ) ∣ 24).trans h24'
  have h4q : q * 4 ∣ luc q + 1 := hcop.mul_dvd_of_dvd_of_dvd hq h4
  have h2q : 2 * q ∣ 12 * (c2 + 1) := by
    obtain ⟨d, hd⟩ := h4q
    refine ⟨d, ?_⟩
    have : luc q + 1 = 24 * (c2 + 1) := by omega
    nlinarith
  have hdiv : luc q ∣ Nat.fib (12 * (c2 + 1)) :=
    (luc_dvd q hqpos).trans (Nat.fib_dvd _ _ h2q)
  exact Dvd.dvd.mul_left hdiv _

lemma tow_inv (i : ℕ) : 24 ∣ tow i + 1 ∧ tow i ∣ luc (tow i) + 1 := by
  induction i with
  | zero =>
    refine ⟨by norm_num [tow], ?_⟩
    have h := luc_add_one 1619
    have e : tow 0 = 4 * 1619 + 3 := by norm_num [tow]
    rw [e, h]
    have h90 : (4 * 1619 + 3 : ℕ) ∣ Nat.fib 90 := by norm_num
    have h3240 : Nat.fib 90 ∣ Nat.fib (2 * 1619 + 2) := Nat.fib_dvd _ _ (by norm_num)
    exact Dvd.dvd.mul_left (h90.trans h3240) _
  | succ i ih =>
    have := inv_step (tow i) ih.1 ih.2
    simpa [tow] using this

lemma cap_dvd {M d : ℕ} (h : Cap M) (hd : d ∣ M) : Cap d := by
  obtain ⟨i0, h0⟩ := h
  exact ⟨i0, fun i hi => hd.trans (h0 i hi)⟩

lemma cap_mul {a b : ℕ} (hab : Nat.Coprime a b) (ha : Cap a) (hb : Cap b) : Cap (a * b) := by
  obtain ⟨i0, h0⟩ := ha
  obtain ⟨i1, h1⟩ := hb
  exact ⟨max i0 i1, fun i hi => hab.mul_dvd_of_dvd_of_dvd (h0 i (le_trans (le_max_left _ _) hi))
    (h1 i (le_trans (le_max_right _ _) hi))⟩

lemma cap_24 : Cap 24 := ⟨0, fun i _ => (tow_inv i).1⟩

lemma cap_one : Cap 1 := ⟨0, fun _ _ => one_dvd _⟩

/-- If `Z ∣ 5 F(z)` and `2z` is captured, then `Z` is captured. -/
lemma cap_of_fib {Z z : ℕ} (hz : Z ∣ 5 * Nat.fib z) (h : Cap (2 * z)) : Cap Z := by
  obtain ⟨i0, h0⟩ := h
  refine ⟨i0 + 1, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj := h0 j (by omega)
  obtain ⟨c, hr, hl⟩ := good_form (tow j) (tow_inv j).1
  have hl' : tow (j + 1) + 1 = 5 * Nat.fib (12 * c + 11) * Nat.fib (12 * (c + 1)) := hl
  rw [hl']
  have hzd : z ∣ 12 * (c + 1) := by
    obtain ⟨d, hd⟩ := hj
    refine ⟨d, ?_⟩
    have hd' : tow j + 1 = 2 * (z * d) := by rw [hd]; ring
    omega
  have h1 : 5 * Nat.fib z ∣ 5 * Nat.fib (12 * (c + 1)) :=
    Nat.mul_dvd_mul_left 5 (Nat.fib_dvd _ _ hzd)
  have h2 : 5 * Nat.fib (12 * (c + 1)) ∣ 5 * Nat.fib (12 * c + 11) * Nat.fib (12 * (c + 1)) :=
    ⟨Nat.fib (12 * c + 11), by ring⟩
  exact hz.trans (h1.trans h2)

lemma cap_two_pow (e : ℕ) : Cap (2 ^ e) := by
  have h3 : Cap 3 := cap_dvd cap_24 (by norm_num)
  have key : ∀ k : ℕ, Cap (2 ^ (k + 3)) := by
    intro k
    induction k with
    | zero => exact cap_dvd cap_24 (by norm_num)
    | succ k ih =>
      have hd : 2 ^ (k + 1 + 3) ∣ 5 * Nat.fib (3 * 2 ^ (k + 1 + 1)) :=
        Dvd.dvd.mul_left (two_pow_dvd_fib (k + 1)) 5
      refine cap_of_fib hd ?_
      have hc : Nat.Coprime 3 (2 ^ (k + 3)) := Nat.Coprime.pow_right _ (by norm_num)
      have := cap_mul hc h3 ih
      rwa [show 2 * (3 * 2 ^ (k + 1 + 1)) = 3 * 2 ^ (k + 3) by ring]
  by_cases he : e ≤ 3
  · exact cap_dvd cap_24 ((pow_dvd_pow 2 he).trans (by norm_num))
  · obtain ⟨k, rfl⟩ : ∃ k, e = k + 3 := ⟨e - 3, by omega⟩
    exact key k

lemma cap_five_pow (e : ℕ) : Cap (5 ^ e) := by
  induction e with
  | zero => simpa using cap_one
  | succ e ih =>
    have hd : 5 ^ (e + 1) ∣ 5 * Nat.fib (5 ^ e) := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_dvd_mul_left 5 (five_pow_dvd_fib e)
    refine cap_of_fib hd ?_
    have hc : Nat.Coprime 2 (5 ^ e) := Nat.Coprime.pow_right _ (by norm_num)
    exact cap_mul hc (cap_dvd cap_24 (by norm_num)) ih

/-- The generic prime: if everything built from smaller primes is captured, so is `p ^ e`. -/
lemma cap_prime_pow_of (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5)
    (IH : ∀ M : ℕ, 0 < M → (∀ r : ℕ, r.Prime → r ∣ M → r < p) → Cap M) (e : ℕ) : Cap (p ^ e) := by
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left h2
  have hp2 := hp.two_le
  have hp3 : 3 ≤ p := by
    rcases hodd with ⟨k, hk⟩
    omega
  have hsmall : Cap (2 * ((p - 1) * (p + 1))) := by
    apply IH
    · have h1 : 0 < p - 1 := by omega
      positivity
    · intro r hr hrd
      rcases (Nat.Prime.dvd_mul hr).mp hrd with h | h
      · have := Nat.le_of_dvd (by norm_num) h
        omega
      · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
        · have := Nat.le_of_dvd (by omega) h
          omega
        · have hle := Nat.le_of_dvd (by omega) h
          by_contra hlt
          have hcases : r = p ∨ r = p + 1 := by omega
          rcases hcases with rfl | rfl
          · have : r ∣ 1 := (Nat.dvd_add_right (dvd_refl r)).mp h
            have := Nat.le_of_dvd (by norm_num) this
            omega
          · rcases hodd with ⟨k, hk⟩
            have h2d : 2 ∣ p + 1 := ⟨k + 1, by omega⟩
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h2d
            omega
  induction e with
  | zero => simpa using cap_one
  | succ e ih =>
    have hd : p ^ (e + 1) ∣ 5 * Nat.fib (p ^ e * ((p - 1) * (p + 1))) :=
      Dvd.dvd.mul_left (prime_pow_dvd_fib p hp h5 e) 5
    refine cap_of_fib hd ?_
    have hc : Nat.Coprime (p ^ e) (2 * ((p - 1) * (p + 1))) := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hdv
      rcases (Nat.Prime.dvd_mul hp).mp hdv with h | h
      · have := Nat.le_of_dvd (by norm_num) h
        omega
      · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
        · have := Nat.le_of_dvd (by omega) h
          omega
        · have : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h
          have := Nat.le_of_dvd (by norm_num) this
          omega
    have := cap_mul hc ih hsmall
    rwa [show 2 * (p ^ e * ((p - 1) * (p + 1))) = p ^ e * (2 * ((p - 1) * (p + 1))) by ring]

lemma cap_prime_pow (p : ℕ) (hp : p.Prime) : ∀ e : ℕ, Cap (p ^ e) := by
  induction p using Nat.strong_induction_on with
  | _ p IHp =>
    intro e
    by_cases h2 : p = 2
    · subst h2
      exact cap_two_pow e
    by_cases h5 : p = 5
    · subst h5
      exact cap_five_pow e
    refine cap_prime_pow_of p hp h2 h5 ?_ e
    intro M
    induction M using Nat.recOnPosPrimePosCoprime with
    | prime_pow r f hr hf =>
      intro _ hsm
      exact IHp r (hsm r hr (dvd_pow_self r hf.ne')) hr f
    | zero => intro h; omega
    | one => intro _ _; exact cap_one
    | coprime a b ha hb hab iha ihb =>
      intro _ hsm
      exact cap_mul hab (iha (by omega) fun r hr hd => hsm r hr (hd.mul_right b))
        (ihb (by omega) fun r hr hd => hsm r hr (hd.mul_left a))

lemma cap_all (M : ℕ) (hM : 0 < M) : Cap M := by
  induction M using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp _ => exact cap_prime_pow p hp e
  | zero => omega
  | one => exact cap_one
  | coprime a b ha hb hab iha ihb => exact cap_mul hab (iha (by omega)) (ihb (by omega))

/-- The conjecture. -/
theorem sun (n : ℕ) (hn : 0 < n) : ∃ m : ℕ, 0 < m ∧ m * n ∣ Nat.fib (m + n) := by
  obtain ⟨z, hz, hnz⟩ := exists_fib n hn
  obtain ⟨i0, hi0⟩ := cap_all (n * z) (Nat.mul_pos hn hz)
  have hcap : n * z ∣ luc (tow i0) + 1 := hi0 (i0 + 1) (by omega)
  obtain ⟨h24, hq⟩ := tow_inv i0
  have h24' : 24 ∣ luc (tow i0) + 1 := (tow_inv (i0 + 1)).1
  generalize tow i0 = q at *
  generalize ht : luc q = t at *
  have hqpos : 0 < q := by
    obtain ⟨c, hc⟩ := h24
    omega
  have htpos : 0 < t := by rw [← ht]; exact luc_pos q
  have hoddq : Odd q := by
    obtain ⟨c, hc⟩ := h24
    exact ⟨12 * c - 1, by omega⟩
  have h2q : 2 * q ∣ t + 1 := by
    have h2 : 2 ∣ t + 1 := (by norm_num : (2 : ℕ) ∣ 24).trans h24'
    exact (Nat.coprime_two_left.mpr hoddq).mul_dvd_of_dvd_of_dvd h2 hq
  have htfib : t ∣ Nat.fib (t + 1) := by
    have h1 : t ∣ Nat.fib (2 * q) := by rw [← ht]; exact luc_dvd q hqpos
    exact h1.trans (Nat.fib_dvd _ _ h2q)
  have hnt : n ∣ t + 1 := (Dvd.intro _ rfl).trans hcap
  have hzt : z ∣ t + 1 := (Dvd.intro_left _ rfl).trans hcap
  have hnfib : n ∣ Nat.fib (t + 1) := hnz.trans (Nat.fib_dvd _ _ hzt)
  have hn2 : n ^ 2 ∣ Nat.fib (n * (t + 1)) := by
    have hl := fib_mul_lift (t + 1) n hnfib
    refine Dvd.dvd.trans ?_ hl
    rw [pow_two]
    exact Nat.mul_dvd_mul_left n hnfib
  have ht2 : t ∣ Nat.fib (n * (t + 1)) := htfib.trans (Nat.fib_dvd _ _ (Dvd.intro_left _ rfl))
  have hcop : Nat.Coprime (n ^ 2) t := by
    apply Nat.Coprime.pow_left
    have hg1 : Nat.gcd n t ∣ t := Nat.gcd_dvd_right n t
    have hg2 : Nat.gcd n t ∣ t + 1 := (Nat.gcd_dvd_left n t).trans hnt
    have : Nat.gcd n t ∣ 1 := (Nat.dvd_add_right hg1).mp hg2
    exact Nat.dvd_one.mp this
  refine ⟨n * t, Nat.mul_pos hn htpos, ?_⟩
  have e1 : n * t * n = n ^ 2 * t := by ring
  have e2 : n * t + n = n * (t + 1) := by ring
  rw [e1, e2]
  exact hcop.mul_dvd_of_dvd_of_dvd hn2 ht2

end OMA.Helpers

theorem OMA.root : type_of% @OMA.S_oeis_a297573.main := by
  intro n hn
  exact OMA.Helpers.sun n hn

/-- Step H2: derived directly from the proved root statement `OMA.root`. -/
theorem OMA.solution : OMA.R_oeis_a297573_R1.H2 :=
  fun n hn _ _ => OMA.root n hn
