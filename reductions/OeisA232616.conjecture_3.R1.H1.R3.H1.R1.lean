import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R3
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Multiplicity

/-
# Square values of x^n + n in the coprime odd-index case

For n = t² the base must be even. Halving z - t and z + t leaves coprime
factors. Moving the entire factor four onto the even side gives a pair of
n-th powers with |v^n - 4u^n| = 4t. The binomial estimate bounds the gap
between their bases. An auxiliary prime sieve eliminates all odd t from
3 to 15 and restricts larger t using the divisors of t². Lifting the
exponent and applying Euler's theorem also determines the exact valuation
of t at each prime p dividing it, namely the valuation of 2^(p-1) - 1.

For nonsquare n, write n = d + 2k with d the first odd exponent for which
x^d ≥ n². Then z² - x^d (x^k)² = n. Its primitive solution yields a
continued fraction convergent of √(x^d) by Legendre's criterion. There
is room for k ≥ 1 after checking the few small exceptions directly.
The large-base branch has d = 1. Both branches retain local obstructions.
-/

-- Credit: @Eloitor

namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R3_H1_R1

lemma no_square_base (x z n : ℕ) (hx : 1 < x) (hn : 1 < n) (hs : IsSquare x) :
    x ^ n + n ≠ z ^ 2 := by
  obtain ⟨a, rfl⟩ := hs
  have ha : 1 < a := by
    by_contra! h
    exact hx.not_ge (by simpa using Nat.mul_le_mul h h)
  intro he
  rw [mul_pow, ← pow_two] at he
  have hg : n < a ^ n := Nat.lt_pow_self ha
  have hz : a ^ n < z := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have := Nat.pow_le_pow_left (show a ^ n + 1 ≤ z from hz) 2
  nlinarith

lemma split_power (a b x n : ℕ) (hc : Nat.Coprime a b) (ha : Odd a)
    (h : 4 * (a*b) = x^n) : ∃ u v : ℕ, a = u^n ∧ 4*b = v^n := by
  have hp : a * (4*b) = x^n := by rw [← h]; ring
  have hc4 : Nat.Coprime a (4*b) := (ha.coprime_two_right.pow_right 2).mul_right hc
  have hu : IsUnit (gcd a (4*b)) := Nat.isUnit_iff.mpr hc4.gcd_eq_one
  obtain ⟨u, h₁⟩ := exists_eq_pow_of_mul_eq_pow hu hp
  obtain ⟨v, h₂⟩ := exists_eq_pow_of_mul_eq_pow
    (by rwa [gcd_comm]) (by rwa [mul_comm] : 4*b*a = x^n)
  exact ⟨u,v,h₁,h₂⟩

lemma thue {x z t n : ℕ} (hx : 1 < x) (ht : Odd t) (hxe : Even x)
    (hn : 1 < n) (hc : Nat.Coprime x t) (he : x^n + t*t = z^2) :
    ∃ u v : ℕ, Odd u ∧ Nat.Coprime u v ∧ u * v = x ∧
      (v^n = 4*u^n + 4*t ∨ 4*u^n = v^n + 4*t) := by
  have hxp : 0 < x ^ n := pow_pos (by omega) _
  have htz : t < z := by
    by_contra! h
    have := Nat.mul_self_le_mul_self h
    rw [sq] at he
    omega
  have hz : Odd z := by
    have heven := hxe.pow_of_ne_zero (show n ≠ 0 by omega)
    have hodd : Odd (z^2) := he ▸ heven.add_odd (ht.mul ht)
    exact (Nat.odd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hodd
  obtain ⟨a, ha⟩ := hz.tsub_odd ht
  have hza : z = 2*a + t := by omega
  have hp : 4*(a*(a+t)) = x^n := by
    rw [hza] at he
    nlinarith
  have hat : Nat.Coprime a t := (hc.pow_left n).coprime_dvd_left
    (by rw [← hp]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have hab : Nat.Coprime a (a+t) := Nat.coprime_self_add_right.mpr hat
  have finish (u v : ℕ) (hu : Odd (u^n)) (huv : Nat.Coprime (u^n) (v^n))
      (hm : 4*(a*(a+t)) = u^n * v^n) : Odd u ∧ Nat.Coprime u v ∧ u*v = x := by
    rw [Nat.coprime_pow_left_iff (by omega), Nat.coprime_pow_right_iff (by omega)] at huv
    rw [hp, ← mul_pow] at hm
    exact ⟨(Nat.odd_pow_iff (by omega : n ≠ 0)).mp hu, huv, Nat.pow_left_injective (by omega : n ≠ 0) hm.symm⟩
  rcases Nat.even_or_odd a with ha₂ | ha₂
  · have hb := ha₂.add_odd ht
    obtain ⟨u,v,hu,hv⟩ := split_power (a+t) a x n hab.symm hb (by rw [mul_comm (a+t),hp])
    obtain ⟨huo,hco,hxv⟩ := finish u v (hu ▸ hb) (by
      rw [← hu, ← hv]
      exact (hb.coprime_two_right.pow_right 2).mul_right hab.symm) (by rw [← hu, ← hv]; ring)
    exact ⟨u,v,huo,hco,hxv,Or.inr (by omega)⟩
  · obtain ⟨u,v,hu,hv⟩ := split_power a (a+t) x n hab ha₂ hp
    obtain ⟨huo,hco,hxv⟩ := finish u v (hu ▸ ha₂) (by
      rw [← hu, ← hv]
      exact (ha₂.coprime_two_right.pow_right 2).mul_right hab) (by rw [← hu, ← hv]; ring)
    exact ⟨u,v,huo,hco,hxv,Or.inl (by omega)⟩

/-- The first two terms of the binomial expansion, with denominators cleared. -/
lemma binomial_bound (u a m : ℕ) :
    (u + m*a) * u^m ≤ u * (u+a)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    have h := Nat.mul_le_mul_right (u+a) ih
    nlinarith [Nat.zero_le (m * a^2 * u^m)]

/-- Applying the bound at half the exponent makes the coefficient four a square. -/
lemma close_bases {t u v : ℕ} (ht : 15 < t) (ho : Odd t) (hv : Even v)
    (hx : 1 < u*v)
    (h : v^(t*t) = 4*u^(t*t) + 4*t ∨ 4*u^(t*t) = v^(t*t) + 4*t) :
    u < v ∧ (t*t/2)*(v-u) < u := by
  let m := t*t/2
  have hn : t*t = 2*m+1 := by
    have := Nat.odd_iff.mp (ho.mul ho)
    dsimp [m]
    omega
  have ht2 : 4+4*t < t*t := by nlinarith
  have hv2 : 1 < v := by
    rw [Nat.even_iff] at hv
    have : v ≠ 0 := by intro e; simp [e] at hx
    omega
  have hpow : t*t < v^(t*t) := Nat.lt_pow_self hv2
  have hu2 : 1 < u := by
    by_contra! hle
    have hsmall := Nat.pow_le_pow_left hle (t*t)
    rw [one_pow] at hsmall
    omega
  have huv : u < v := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle (t*t)
    omega
  refine ⟨huv, ?_⟩
  by_contra! hlarge
  have hb : 2*u^m ≤ v^m := by
    have h₁ := binomial_bound u (v-u) m
    rw [Nat.add_sub_of_le huv.le] at h₁
    have h₂ := Nat.mul_le_mul_right (u^m) (show 2*u ≤ u + m*(v-u) by change u ≤ m*(v-u) at hlarge; omega)
    apply le_of_mul_le_mul_left _ (show 0 < u by omega)
    nlinarith
  have hsq := Nat.pow_le_pow_left hb 2
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2] at hsq
  have hl : 4 * u^(2*m) * (u+1) ≤ v^(2*m) * v :=
    Nat.mul_le_mul hsq huv
  have hm : 4*t < 2*m := by omega
  have hg : 2*m < u^(2*m) := Nat.lt_pow_self hu2
  have hbig : 4 * u^(2*m+1) + 4*t < v^(2*m+1) := by
    rw [pow_succ, pow_succ]
    nlinarith
  rw [← hn] at hbig
  omega

/-- On one nonzero residue class, powering by an exponent prime to p
preserves congruences in both directions at every higher power of p. -/
lemma lift_iff {p a b j : ℕ} (hp : p.Prime) (ho : Odd p) (hj : ¬ p ∣ j)
    (ha : Nat.Coprime a p) (hb : Nat.Coprime b p) (h : a ≡ b [MOD p]) (k : ℕ) :
    a^j ≡ b^j [MOD p^k] ↔ a ≡ b [MOD p^k] := by
  have aux {x y : ℕ} (hle : x ≤ y) (hy : Nat.Coprime y p) (he : x ≡ y [MOD p]) :
      x^j ≡ y^j [MOD p^k] ↔ x ≡ y [MOD p^k] := by
    have hd := (Nat.modEq_iff_dvd' hle).mp he
    have hny := hp.coprime_iff_not_dvd.mp hy.symm
    rw [Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hle j), Nat.modEq_iff_dvd' hle,
      pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity,
      Nat.emultiplicity_pow_sub_pow hp ho hd hny j, emultiplicity_eq_zero.mpr hj, add_zero]
  rcases le_total a b with hl | hl
  · exact aux hl hb h
  · exact ⟨fun h' => ((aux hl ha h.symm).mp h'.symm).symm, fun h' => h'.pow j⟩

lemma euler_lift {p u e t : ℕ} (hp : p.Prime) (hu : Nat.Coprime u p) (hd : p^e ∣ t) :
    (u^(t*t))^(p-1) ≡ 1 [MOD p^(e+1)] := by
  have hf := Nat.ModEq.pow_totient (hu.pow_right (e+1))
  rw [Nat.totient_prime_pow_succ hp] at hf
  obtain ⟨k,hk⟩ := hd.trans (dvd_mul_right t t)
  rw [← pow_mul, show t*t*(p-1) = (p^e*(p-1))*k by rw [hk]; ring, pow_mul]
  simpa only [one_pow] using hf.pow k

lemma gap_dvd {a b t q : ℕ} (h : b = a + 4*t ∨ a = b + 4*t)
    (hq : Nat.Coprime q 4) : a ≡ b [MOD q] ↔ q ∣ t := by
  have aux : q ∣ 4*t ↔ q ∣ t :=
    ⟨hq.dvd_of_dvd_mul_left, fun hd => dvd_mul_of_dvd_right hd _⟩
  rcases h with rfl | rfl
  · rw [Nat.modEq_iff_dvd' (Nat.le_add_right _ _), Nat.add_sub_cancel_left, aux]
  · rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.le_add_right _ _), Nat.add_sub_cancel_left, aux]

/-- At every prime of t, its exponent is forced by the Fermat quotient of two. -/
lemma exact_lift {t u v p e : ℕ} (ht : Odd t) (hct : Nat.Coprime (u*v) t)
    (h : v^(t*t) = 4*u^(t*t) + 4*t ∨ 4*u^(t*t) = v^(t*t) + 4*t)
    (hp : p.Prime) (hd : p ∣ t) (he : p^e ∣ t) :
    p^(e+1) ∣ t ↔ p^(e+1) ∣ 2^(p-1)-1 := by
  have ho : Odd p := by
    obtain ⟨r, hr⟩ := hd
    rw [hr] at ht
    exact (Nat.odd_mul.mp ht).1
  have h2 := ho.coprime_two_right
  have h4 : Nat.Coprime p 4 := h2.pow_right 2
  obtain ⟨hu,hv⟩ := Nat.coprime_mul_iff_left.mp (hct.coprime_dvd_right hd)
  have hj : ¬ p ∣ p-1 := by
    intro hd'
    have hlt := hp.one_lt
    have := Nat.le_of_dvd (by omega : 0 < p-1) hd'
    omega
  have hgap := (gap_dvd h h4).mpr hd
  have hi := lift_iff hp ho hj (h4.symm.mul_left (hu.pow_left (t*t)))
    (hv.pow_left (t*t)) hgap (e+1)
  rw [mul_pow, gap_dvd h (h4.pow_left (e+1))] at hi
  have hc : 4^(p-1) * (u^(t*t))^(p-1) ≡ 4^(p-1) [MOD p^(e+1)] := by
    simpa only [mul_one] using (euler_lift hp hu he).mul_left (4^(p-1))
  have hb := euler_lift hp hv he
  have ht4 : p^(e+1) ∣ t ↔ 4^(p-1) ≡ 1 [MOD p^(e+1)] := by
    rw [← hi]
    exact ⟨fun h' => hc.symm.trans (h'.trans hb), fun h' => hc.trans (h'.trans hb.symm)⟩
  have hfer := Nat.ModEq.pow_card_sub_one_eq_one hp h2.symm
  have hsq := lift_iff hp ho (hp.coprime_iff_not_dvd.mp h2)
    (h2.symm.pow_left (p-1)) (Nat.coprime_one_left p) hfer (e+1)
  rw [← pow_mul, mul_comm (p-1) 2, pow_mul, one_pow, show (2 : ℕ)^2 = 4 by decide] at hsq
  rw [ht4, hsq, Nat.ModEq.comm, Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)))]

lemma forced_exponent {t u v p : ℕ} (ht : Odd t) (hct : Nat.Coprime (u*v) t)
    (h : v^(t*t) = 4*u^(t*t) + 4*t ∨ 4*u^(t*t) = v^(t*t) + 4*t)
    (hp : p.Prime) (hd : p ∣ t) :
    t.factorization p = (2^(p-1)-1).factorization p := by
  have ht0 : t ≠ 0 := by rw [Nat.odd_iff] at ht; omega
  have hf0 : 2^(p-1)-1 ≠ (0 : ℕ) := by
    have := hp.one_lt
    have : 1 < (2 : ℕ)^(p-1) := one_lt_pow₀ (by decide) (by omega)
    omega
  have hdiv {k : ℕ} : p^k ∣ t ↔ k ≤ t.factorization p := hp.pow_dvd_iff_le_factorization ht0
  have hfer {k : ℕ} : p^k ∣ 2^(p-1)-1 ↔ k ≤ (2^(p-1)-1).factorization p := hp.pow_dvd_iff_le_factorization hf0
  have htop : p^(t.factorization p) ∣ t := hdiv.mpr le_rfl
  have hpos : 1 ≤ t.factorization p := (hp.dvd_iff_one_le_factorization ht0).mp hd
  apply le_antisymm
  · apply hfer.mp
    have hlow := (pow_dvd_pow p (Nat.sub_le (t.factorization p) 1)).trans htop
    have hi := exact_lift ht hct h hp hd hlow
    rw [Nat.sub_add_cancel hpos] at hi
    exact hi.mp htop
  · by_contra! hbig
    have hi := exact_lift ht hct h hp hd htop
    have := hdiv.mp (hi.mpr (hfer.mpr (Nat.succ_le_of_lt hbig)))
    omega

lemma fixed_power {p n m : ℕ} [Fact p.Prime] (hd : p-1 ∣ m*n) (a : ZMod p) :
    (a^n)^(m+1) = a^n := by
  by_cases ha : a = 0
  · subst a
    cases n <;> simp
  obtain ⟨k, hk⟩ := hd
  rw [← pow_mul, show n*(m+1) = (p-1)*k+n by rw [← hk]; ring, pow_add, pow_mul,
    ZMod.pow_card_sub_one_eq_one ha, one_pow, one_mul]

lemma sieve {u v t : ℕ}
    (h : v^(t*t) = 4*u^(t*t) + 4*t ∨ 4*u^(t*t) = v^(t*t) + 4*t)
    (m : ℕ) (hm : Odd (m+1)) (p : ℕ) [Fact p.Prime] (hd : p-1 ∣ m*(t*t)) :
    ∃ a : ZMod p, a^(m+1) = a ∧ (4*(a+t))^(m+1) = 4*(a+t) := by
  have hu := fixed_power hd (u : ZMod p)
  have hv := fixed_power hd (v : ZMod p)
  rcases h with h | h
  · have e := congrArg (Nat.cast : ℕ → ZMod p) h
    push_cast at e
    refine ⟨(u : ZMod p)^(t*t), hu, ?_⟩
    rwa [mul_add, ← e]
  · have e := congrArg (Nat.cast : ℕ → ZMod p) h
    push_cast at e
    refine ⟨-(u : ZMod p)^(t*t), by rw [hm.neg_pow, hu], ?_⟩
    have e' : 4 * (-(u : ZMod p)^(t*t) + t) = -(v : ZMod p)^(t*t) := by
      linear_combination -e
    rw [e', hm.neg_pow, hv]

lemma cubic_rep {p : ℕ} [Fact p.Prime] (a : ZMod p) (h : a^3 = a) :
    ∃ A : ℕ, A ≤ 2 ∧ (A : ZMod p) = a + 1 := by
  have he : a * (a-1) * (a+1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp he with h' | h'
  · rcases mul_eq_zero.mp h' with ha | ha
    · exact ⟨1, by decide, by simp [ha]⟩
    · exact ⟨2, le_rfl, by rw [sub_eq_zero.mp ha]; norm_num⟩
  · exact ⟨0, by decide, by simp [h']⟩

lemma lift_small {p a b : ℕ} (ha : a < p) (hb : b < p) (he : (a : ZMod p) = b) : a = b := by
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val he

/-- Two families of prime divisors of the auxiliary modulus are impossible. -/
lemma auxiliary {u v t d : ℕ} (ht : Odd t) (ht' : 1 < t)
    (h : v^(t*t) = 4*u^(t*t) + 4*t ∨ 4*u^(t*t) = v^(t*t) + 4*t)
    (hd : d ∣ t*t) (hp : (2*d+1).Prime) :
    d ≤ 2*t + 4 ∧ ∀ r : ℕ, t = d*r → d ≤ r+2 := by
  let p := 2*d+1
  let _ : Fact p.Prime := ⟨hp⟩
  have hdiv : p-1 ∣ 2*(t*t) := by
    rw [show p-1 = 2*d by simp [p]]
    exact mul_dvd_mul_left 2 hd
  obtain ⟨a, ha, hb⟩ := sieve h 2 (by decide) p hdiv
  obtain ⟨A,hA,hA'⟩ := cubic_rep a ha
  obtain ⟨B,hB,hB'⟩ := cubic_rep _ hb
  constructor
  · by_contra! hbig
    have e : 4*A+4*t = B+3 := by
      apply lift_small (p := p) (by dsimp [p]; omega) (by dsimp [p]; omega)
      push_cast
      rw [hA', hB']
      ring
    omega
  · intro r hr
    by_contra! hbig
    have hr' : Odd r := by rw [hr] at ht; exact (Nat.odd_mul.mp ht).2
    rw [Nat.odd_iff] at hr'
    have hzero : (2 : ZMod p)*d+1 = 0 := by
      simpa only [p, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using (ZMod.natCast_self p)
    have e : 4*A = B+3+2*r := by
      apply lift_small (p := p) (by dsimp [p]; omega) (by dsimp [p]; omega)
      push_cast
      rw [hA', hB', hr, Nat.cast_mul]
      linear_combination -(2*(r : ZMod p)) * hzero
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
lemma sieve_small {t : ℕ} (ht : Odd t) (ht' : 1 < t)
    (hs : ∀ p : ℕ, ∀ [Fact p.Prime], p-1 ∣ 4*(t*t) →
      ∃ a : ZMod p, a^5 = a ∧ (4*(a+t))^5 = 4*(a+t)) : 15 < t := by
  by_contra! h
  rw [Nat.odd_iff] at ht
  have cases : t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9 ∨ t = 11 ∨ t = 13 ∨ t = 15 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    exact (by decide +kernel : ¬ ∃ a : ZMod 19, a^5 = a ∧ (4*(a+(3 : ℕ)))^5 = 4*(a+(3 : ℕ))) (hs 19 (by decide))
  · let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    exact (by decide +kernel : ¬ ∃ a : ZMod 11, a^5 = a ∧ (4*(a+(5 : ℕ)))^5 = 4*(a+(5 : ℕ))) (hs 11 (by decide))
  · let _ : Fact (Nat.Prime 197) := ⟨by norm_num⟩
    exact (by decide +kernel : ¬ ∃ a : ZMod 197, a^5 = a ∧ (4*(a+(7 : ℕ)))^5 = 4*(a+(7 : ℕ))) (hs 197 (by decide))
  · let _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    exact (by decide +kernel : ¬ ∃ a : ZMod 19, a^5 = a ∧ (4*(a+(9 : ℕ)))^5 = 4*(a+(9 : ℕ))) (hs 19 (by decide))
  · let _ : Fact (Nat.Prime 23) := ⟨by norm_num⟩
    exact (by decide +kernel : ¬ ∃ a : ZMod 23, a^5 = a ∧ (4*(a+(11 : ℕ)))^5 = 4*(a+(11 : ℕ))) (hs 23 (by decide))
  · let _ : Fact (Nat.Prime 677) := ⟨by norm_num⟩
    exact (by decide +kernel : ¬ ∃ a : ZMod 677, a^5 = a ∧ (4*(a+(13 : ℕ)))^5 = 4*(a+(13 : ℕ))) (hs 677 (by decide))
  · let _ : Fact (Nat.Prime 31) := ⟨by norm_num⟩
    exact (by decide +kernel : ¬ ∃ a : ZMod 31, a^5 = a ∧ (4*(a+(15 : ℕ)))^5 = 4*(a+(15 : ℕ))) (hs 31 (by decide))

/-- For these primes every n-th power is zero or a sign, so one of three
consecutive residues must be a square, independently of the base. -/
lemma three_residues {x z n : ℕ} (he : x^n + n = z^2)
    (p : ℕ) [Fact p.Prime] (hd : p-1 ∣ 2*n) :
    ∃ b : ZMod p, b^2 + 1 = n ∨ b^2 = n ∨ b^2 = n + 1 := by
  have e := congrArg (Nat.cast : ℕ → ZMod p) he
  push_cast at e
  have hf := fixed_power hd (x : ZMod p)
  obtain ⟨A,hA,hA'⟩ := cubic_rep _ hf
  refine ⟨z, ?_⟩
  rw [← e]
  interval_cases A
  · left
    push_cast at hA'
    linear_combination -hA'
  · right; left
    push_cast at hA'
    linear_combination -hA'
  · right; right
    push_cast at hA'
    linear_combination -hA'

lemma excluded_progression {x z n : ℕ} (he : x^n + n = z^2) : n % 55 ≠ 40 := by
  intro hn
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  obtain ⟨b,hb⟩ := three_residues he 11 (by omega)
  have hc : (n : ZMod 11) = 7 := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast]
    exact (show n % 11 = 7 by omega).trans (by decide)
  rw [hc] at hb
  exact (by decide +kernel : ¬ ∃ b : ZMod 11, b^2 + 1 = 7 ∨ b^2 = 7 ∨ b^2 = 7 + 1) ⟨b,hb⟩

lemma local_squares {x n z : ℕ} (ho : ¬ 2 ∣ n) (hc : Nat.Coprime x n)
    (he : x^n + n = z^2) : IsSquare (n : ZMod x) ∧ IsSquare (x : ZMod n) := by
  constructor
  · have h := congrArg (Nat.cast : ℕ → ZMod x) he
    push_cast at h
    rw [ZMod.natCast_self, zero_pow (by omega : n ≠ 0), zero_add, sq] at h
    exact ⟨z, h⟩
  · have h := congrArg (Nat.cast : ℕ → ZMod n) he
    push_cast at h
    rw [ZMod.natCast_self, add_zero] at h
    let k := n/2
    have hu := ZMod.coe_mul_inv_eq_one (x^k) (hc.pow_left k)
    refine ⟨(z : ZMod n) * (↑(x^k : ℕ) : ZMod n)⁻¹, ?_⟩
    have hp : (x : ZMod n)^n = (x : ZMod n) * (↑(x^k : ℕ) : ZMod n)^2 := by
      rw [Nat.cast_pow, ← pow_mul, ← pow_succ', show k*2+1 = n by dsimp [k]; omega]
    rw [← sq, mul_pow, ← h, hp, mul_assoc, ← mul_pow, hu, one_pow, mul_one]

lemma pell_convergent {D z y n : ℕ} (hy : 0 < y) (hn : 0 < n) (hD : n^2 ≤ D)
    (hc : Nat.Coprime z y) (he : D * y^2 + n = z^2) :
    ∃ i : ℕ, (Real.convergent (Real.sqrt D) i).num = z ∧
      (Real.convergent (Real.sqrt D) i).den = y := by
  let q : ℚ := z / (y : ℚ)
  have hyi : 0 < (y : ℤ) := by exact_mod_cast hy
  have hnum : q.num = z := by
    simpa [q] using Rat.num_div_eq_of_coprime (a := (z : ℤ)) hyi (by simpa using hc)
  have hden : q.den = y := by
    simpa [q] using Rat.den_div_eq_of_coprime (a := (z : ℤ)) hyi (by simpa using hc)
  have hsq : (q : ℝ)^2 = (D : ℝ) + n / (y : ℝ)^2 := by
    have e : (D : ℝ) * (y : ℝ)^2 + n = (z : ℝ)^2 := by exact_mod_cast he
    simp only [q, Rat.cast_div, Rat.cast_natCast, div_pow]
    rw [← e, add_div, mul_div_cancel_right₀ _ (by positivity)]
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) D)
  have hle : (n : ℝ) ≤ Real.sqrt D := by
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hD)
  have hlt : Real.sqrt D < (q : ℝ) := by
    have hp : (0 : ℝ) ≤ q := by unfold q; positivity
    have hpos : 0 < (n : ℝ) / (y : ℝ)^2 := by positivity
    nlinarith
  have happrox : |Real.sqrt D - (q : ℝ)| < 1 / (2 * (q.den : ℝ)^2) := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt), hden]
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (q : ℝ) + Real.sqrt D by linarith)
    rw [mul_comm (_ - _), ← sq_sub_sq]
    have hb : (n : ℝ) / (y : ℝ)^2 < (1 / (2 * (y : ℝ)^2)) * ((q : ℝ) + Real.sqrt D) := by
      field_simp
      linarith
    nlinarith
  obtain ⟨i, hi⟩ := Real.exists_rat_eq_convergent happrox
  exact ⟨i, hi ▸ hnum, hi ▸ hden⟩

lemma exponential (m : ℕ) (hm : 7 ≤ m) : (m+2)^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 2 m]
    nlinarith

lemma enough_room {x z n : ℕ} (hx : 1 < x) (hn : 1 < n) (ho : ¬ 2 ∣ n)
    (he : x^n + n = z^2) : n^2 ≤ x^(n-2) := by
  by_cases h : 9 ≤ n
  · have hg := exponential (n-2) (by omega)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at hg
    exact hg.trans (Nat.pow_le_pow_left hx _)
  have he' : (x^n + n).sqrt ^ 2 = x^n + n := by rw [he, Nat.sqrt_eq']
  by_contra! hsmall
  have hn' : n = 3 ∨ n = 5 ∨ n = 7 := by omega
  rcases hn' with rfl | rfl | rfl
  · have hx' : x < 9 := by simpa using hsmall
    interval_cases x <;> (revert he'; decide +kernel)
  · have hx' : x < 3 := by
      by_contra! h
      exact hsmall.not_ge (le_trans (by decide : 5^2 ≤ 3^(5-2)) (Nat.pow_le_pow_left h _))
    interval_cases x; revert he'; decide +kernel
  · have hx' : x < 3 := by
      by_contra! h
      exact hsmall.not_ge (le_trans (by decide : 7^2 ≤ 3^(7-2)) (Nat.pow_le_pow_left h _))
    interval_cases x; revert he'; decide +kernel

lemma choose_scale {x z n : ℕ} (hx : 1 < x) (hn : 1 < n) (ho : ¬ 2 ∣ n)
    (he : x^n + n = z^2) :
    ∃ d k : ℕ, Odd d ∧ 0 < k ∧ n = d + 2*k ∧ n^2 ≤ x^d ∧ (d = 1 ∨ x^(d-2) < n^2) := by
  have hr := enough_room hx hn ho he
  have hn' : 2*((n-3)/2)+1 = n-2 := by omega
  have h : ∃ j : ℕ, n^2 ≤ x^(2*j+1) := ⟨(n-3)/2, by rwa [hn']⟩
  let j := Nat.find h
  have hle : j ≤ (n-3)/2 := Nat.find_min' h (by rwa [hn'])
  refine ⟨2*j+1, (n-1)/2-j, ⟨j,rfl⟩, by omega, by omega, Nat.find_spec h, ?_⟩
  by_cases hj : j = 0
  · left; omega
  right
  rw [show 2*j+1-2 = 2*(j-1)+1 by omega]
  exact lt_of_not_ge (Nat.find_min h (show j-1 < j by omega))

lemma convergent_witness {x z n d k : ℕ} (hx : 1 < x) (hn : 1 < n)
    (hc : Nat.Coprime x n) (he : x^n + n = z^2) (hk : n = d + 2*k) (hd : n^2 ≤ x^d) :
    ∃ i : ℕ, let q := Real.convergent (Real.sqrt (x^d : ℕ)) i
             q.den = x^k ∧ q.num.natAbs^2 = x^d * q.den^2 + n := by
  have hcop : Nat.Coprime x (z^2) := by
    rw [← he, Nat.coprime_add_iff_right (dvd_pow_self x (by omega : n ≠ 0))]
    exact hc
  have hz : Nat.Coprime z (x^k) :=
    ((Nat.coprime_pow_right_iff (by decide : 0 < 2) x z).mp hcop).symm.pow_right k
  have hnorm : x^d * (x^k)^2 + n = z^2 := by
    rw [← pow_mul, ← pow_add, mul_comm k 2, ← hk, he]
  obtain ⟨i, hi, hi'⟩ := pell_convergent (pow_pos (by omega) _) (by omega) hd hz hnorm
  refine ⟨i, hi', ?_⟩
  rw [hi, hi', Int.natAbs_natCast, hnorm]

/-- The binomial equations left by the square exponent case. -/
def H1 : Prop :=
  ∀ t u v : ℕ, 15 < t → Odd t → Odd u → Even v → Nat.Coprime u v →
    Nat.Coprime (u*v) t → u < v → (t*t/2)*(v-u) < u →
    (∀ p : ℕ, p.Prime → p ∣ t → t.factorization p = (2^(p-1)-1).factorization p) →
    (∀ d : ℕ, d ∣ t*t → (2*d+1).Prime → d ≤ 2*t+4 ∧ ∀ r : ℕ, t = d*r → d ≤ r+2) →
    ¬ (v^(t*t) = 4*u^(t*t) + 4*t ∨ 4*u^(t*t) = v^(t*t) + 4*t)

/-- Large bases. Test only convergents of the square root of the base. -/
def H2 : Prop :=
  ∀ x n k i : ℕ, 0 < k → n = 1+2*k → n^2 ≤ x →
    Nat.Coprime x n → ¬ IsSquare x → ¬ IsSquare n →
    IsSquare (n : ZMod x) → IsSquare (x : ZMod n) →
    n % 55 ≠ 40 →
    (∀ p : ℕ, ∀ [Fact p.Prime], p-1 ∣ 2*n →
      ∃ b : ZMod p, b^2 + 1 = n ∨ b^2 = n ∨ b^2 = n + 1) →
    let q := Real.convergent (Real.sqrt x) i
    q.den = x^k → q.num.natAbs^2 ≠ x * q.den^2 + n

/-- Smaller bases. The odd scaling exponent is fixed by the two inequalities. -/
def H3 : Prop :=
  ∀ x n d k i : ℕ, 1 < x → 1 < d → Odd d → 0 < k → n = d+2*k →
    x^(d-2) < n^2 → n^2 ≤ x^d →
    Nat.Coprime x n → ¬ IsSquare x → ¬ IsSquare n →
    IsSquare (n : ZMod x) → IsSquare (x : ZMod n) →
    n % 55 ≠ 40 →
    (∀ p : ℕ, ∀ [Fact p.Prime], p-1 ∣ 2*n →
      ∃ b : ZMod p, b^2 + 1 = n ∨ b^2 = n ∨ b^2 = n + 1) →
    let q := Real.convergent (Real.sqrt (x^d : ℕ)) i
    q.den = x^k → q.num.natAbs^2 ≠ x^d * q.den^2 + n

theorem main : H1 → H2 → H3 → OMA.R_OeisA232616_conjecture_3_R1_H1_R3.H1 := by
  intro h1 h2 h3 x z n hx _ hn ho hc hex he
  have hxs : ¬ IsSquare x := fun hs => no_square_base x z n hx hn hs he
  by_cases hs : IsSquare n
  · have hxe : Even x := Nat.not_odd_iff_even.mp (fun h => hex ⟨h,hs⟩)
    obtain ⟨t, rfl⟩ := hs
    have ht : Odd t := by
      rw [Nat.odd_iff]
      by_contra! h
      exact ho (dvd_mul_of_dvd_left (show 2 ∣ t by omega) t)
    have ht' : 1 < t := by
      by_contra! h
      exact hn.not_ge (by simpa using Nat.mul_le_mul h h)
    have hct := hc.coprime_dvd_right (dvd_mul_right t t)
    obtain ⟨u,v,hu,hcuv,hxv,hgap⟩ := thue hx ht hxe hn hct he
    have hv : Even v := by
      rw [← hxv] at hxe
      exact Nat.not_odd_iff_even.mp (fun hv => (Nat.not_odd_iff_even.mpr hxe) (hu.mul hv))
    have ht15 := sieve_small ht ht' (sieve hgap 4 (by decide))
    obtain ⟨huv, hclose⟩ := close_bases (u := u) ht15 ht hv (by rwa [hxv]) hgap
    have hcprod : Nat.Coprime (u*v) t := hxv.symm ▸ hct
    exact h1 t u v ht15 ht hu hv hcuv hcprod huv hclose
      (fun _ => forced_exponent ht hcprod hgap)
      (fun _ => auxiliary ht ht' hgap) hgap
  obtain ⟨hnx, hxn⟩ := local_squares ho hc he
  obtain ⟨d,k,hd,hk,hnk,hD,hmin⟩ := choose_scale hx hn ho he
  obtain ⟨i, hi⟩ := convergent_witness hx hn hc he hnk hD
  by_cases h : d = 1
  · subst d
    simp only [pow_one] at hD hi
    exact h2 x n k i hk hnk hD hc hxs hs hnx hxn
      (excluded_progression he) (three_residues he) hi.1 hi.2
  have hd' : 1 < d := by rw [Nat.odd_iff] at hd; omega
  exact h3 x n d k i hx hd' hd hk hnk (hmin.resolve_left h) hD hc hxs hs hnx hxn
      (excluded_progression he) (three_residues he) hi.1 hi.2

end OMA.R_OeisA232616_conjecture_3_R1_H1_R3_H1_R1
