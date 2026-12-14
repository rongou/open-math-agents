import OMAReductions.R_oeis_a234451_R1_H2_R1
import Mathlib

-- Zhi-Wei Sun reported the numerical check through 50000 in OEIS A234451.
-- This certificate gives explicit witnesses for 5001 through 15000.
namespace TotientPowers

private def modPow (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | d + 1, e =>
    ((modPow b m d (e/2))^2 * (if e%2=0 then 1 else b)) % m

private lemma modPow_spec (b m : ℕ) : ∀ d e, e < 2^d →
    modPow b m d e = b^e % m := by
  intro d
  induction d with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    simp [this,modPow]
  | succ d ih =>
    intro e he
    have hsmall : e/2 < 2^d := by rw [pow_succ] at he; omega
    rw [modPow,ih _ hsmall]
    by_cases h : e%2=0
    · rw [if_pos h,mul_one,← Nat.pow_mod,← pow_mul, Nat.div_mul_cancel (by omega : 2 ∣ e)]
    · rw [if_neg h,Nat.mul_mod,← Nat.pow_mod,← Nat.mul_mod,← pow_mul,← pow_succ]
      congr 2
      omega

private lemma cubicPrime {n F S P t : ℕ} (hn : 2 ≤ n) (hF : 1 < F)
    (hs : S < F) (hP : P + 1 < F) (ht : 0 < t)
    (hnval : n = (F * P + S) * F + 1)
    (hforbid : ∀ a b : Fin t, (a.val + b.val) % t = S % t →
      (a.val * b.val) % t = P % t → False)
    (hall : ∀ p, p.Prime → p ∣ n → F ∣ p - 1) : n.Prime := by
  have residue (x : ℕ) : x ∣ n → x ≡ 1 [MOD F] := by
    induction x using Nat.recOnMul with
    | zero => intro h; simp at h; omega
    | one => intro _; rfl
    | prime p hp =>
      intro h
      rcases hall p hp h with ⟨k, hk⟩
      have hpe : p = F*k + 1 := by have := hp.one_lt; omega
      rw [hpe]
      simp [Nat.ModEq]
    | mul x y hx hy =>
      intro h
      exact one_mul (1 : ℕ) ▸ (hx (dvd_trans (dvd_mul_right x y) h)).mul
        (hy (dvd_trans (dvd_mul_left y x) h))
  by_contra hnot
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ n := Nat.minFac_dvd n
  obtain ⟨q, hpq⟩ := hpd
  have hp1 := hp.one_lt
  have hq1 : 1 < q := by
    by_contra! hq
    interval_cases q <;> simp_all
  have hq : q ∣ n := ⟨p, by rwa [mul_comm]⟩
  obtain ⟨a, ha⟩ := hall p hp ⟨q,hpq⟩
  have hpr : p = F*a+1 := by omega
  have hqrmod : q % F = 1 := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hF] using residue q hq
  let b := q / F
  have hqr : q = F*b+1 := by dsimp [b]; have := Nat.div_add_mod q F; omega
  have ha0 : a ≠ 0 := by rintro rfl; simp_all
  have hb0 : b ≠ 0 := by intro h; simp [h] at hqr; omega
  have hx : F*(a*b)+(a+b) = F*P+S := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < F)
    nlinarith only [hnval,hpq,hpr,hqr,show n = (F*a+1)*(F*b+1) by rw [← hpr,← hqr,hpq]]
  have hprod : a*b ≤ P := by
    by_contra! he
    have := Nat.mul_le_mul_left F he
    nlinarith
  have hab : a+b ≤ a*b+1 := by
    obtain ⟨a',rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
    obtain ⟨b',hbb⟩ := Nat.exists_eq_succ_of_ne_zero hb0
    rw [hbb]
    nlinarith
  have hsum : a+b = S := by
    have h := congrArg (· % F) hx
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (show a+b < F by omega),Nat.mod_eq_of_lt hs] using h
  have hPR : a*b = P := by
    rw [hsum] at hx
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < F) (by omega)
  apply hforbid ⟨a%t,Nat.mod_lt _ ht⟩ ⟨b%t,Nat.mod_lt _ ht⟩
  · dsimp; rw [← Nat.add_mod, hsum]
  · dsimp; rw [← Nat.mul_mod, hPR]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249019 (Pocklington order argument).
private lemma pocklington_step {n q k a r u v p : ℕ}
    (hn : 2 ≤ n) (hq : q.Prime) (hk : 1 ≤ k) (hqk : q ^ k ∣ n - 1)
    (ht1 : a ^ (n - 1) % n = 1)
    (ht2 : a ^ ((n - 1) / q) % n = r)
    (h2a : 0 < r)
    (h2b : u * (r - 1) = v * n + 1)
    (hp : p.Prime) (hpn : p ∣ n) : q ^ k ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn_pos : 0 < n := by omega
  have hpow1 : (a : ZMod p) ^ (n - 1) = 1 := by
    have hmodn : a ^ (n - 1) ≡ 1 [MOD n] := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < n)]
      exact ht1
    have hmodp : a ^ (n - 1) ≡ 1 [MOD p] := hmodn.of_dvd hpn
    have hcast := (ZMod.natCast_eq_natCast_iff (a ^ (n - 1)) 1 p).mpr hmodp
    simpa using hcast
  have hpow2 : (a : ZMod p) ^ ((n - 1) / q) ≠ 1 := by
    intro heq
    have hr_lt : r < n := by rw [← ht2]; exact Nat.mod_lt _ hn_pos
    have hr_mod : a ^ ((n - 1) / q) ≡ r [MOD n] := by
      rw [Nat.ModEq, ht2, Nat.mod_eq_of_lt hr_lt]
    have h1p : a ^ ((n - 1) / q) ≡ 1 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff (a ^ ((n - 1) / q)) 1 p).mp (by simpa using heq)
    have hr_p : r ≡ 1 [MOD p] := (hr_mod.of_dvd hpn).symm.trans h1p
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hr_p
    have hpdvd : p ∣ r - 1 := ⟨r / p, by have hdm := Nat.div_add_mod r p; omega⟩
    have hp_lhs : p ∣ u * (r - 1) := dvd_mul_of_dvd_right hpdvd u
    rw [h2b] at hp_lhs
    have hp1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpn v)).mp hp_lhs
    exact hp.not_dvd_one hp1
  have ha_ne0 : (a : ZMod p) ≠ 0 := by
    intro h0
    have hn1_ne : n - 1 ≠ 0 := by omega
    rw [h0, zero_pow hn1_ne] at hpow1
    exact zero_ne_one hpow1
  have hdvd_n1 : orderOf (a : ZMod p) ∣ n - 1 := orderOf_dvd_of_pow_eq_one hpow1
  have hndvd_q : ¬ orderOf (a : ZMod p) ∣ (n - 1) / q := by
    intro hd
    exact hpow2 (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hdvd_p1 : orderOf (a : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)
  have hd_ne0 : orderOf (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hdvd_p1
    have := hp.two_le
    omega
  have hn1_ne0 : n - 1 ≠ 0 := by omega
  have hqn1 : q ∣ n - 1 := dvd_trans (dvd_pow_self q (by omega)) hqk
  have hdiv_ne0 : (n - 1) / q ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hq.ne_zero, Nat.le_of_dvd (by omega) hqn1⟩
  have hfac_ge : (n - 1).factorization q ≤ (orderOf (a : ZMod p)).factorization q := by
    by_contra hlt
    have hle_div : (orderOf (a : ZMod p)).factorization ≤ ((n - 1) / q).factorization := by
      intro r
      rw [Nat.factorization_div hqn1, Finsupp.tsub_apply, hq.factorization, Finsupp.single_apply]
      by_cases hrq : q = r
      · subst hrq; simp only [ite_true]; omega
      · simp only [if_neg hrq, Nat.sub_zero]
        exact (Nat.factorization_le_iff_dvd hd_ne0 hn1_ne0).mpr hdvd_n1 r
    exact hndvd_q ((Nat.factorization_le_iff_dvd hd_ne0 hdiv_ne0).mp hle_div)
  have hk_le : k ≤ (n - 1).factorization q := (hq.pow_dvd_iff_le_factorization hn1_ne0).mp hqk
  have hqk_ord : q ^ k ∣ orderOf (a : ZMod p) :=
    (hq.pow_dvd_iff_le_factorization hd_ne0).mpr (le_trans hk_le hfac_ge)
  exact dvd_trans hqk_ord hdvd_p1

private lemma coprime_of_bezout {a b u v : ℕ} (h : u * a = v * b + 1) : Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 : Nat.gcd a b ∣ u * a := dvd_mul_of_dvd_right (Nat.gcd_dvd_left a b) u
  have hd2 : Nat.gcd a b ∣ v * b := dvd_mul_of_dvd_right (Nat.gcd_dvd_right a b) v
  rw [h] at hd1
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd2).mp hd1)

private lemma prime_of_all_dvd_sub_one {n F : ℕ} (hn : 2 ≤ n) (hF : n < F * F)
    (hall : ∀ p, p.Prime → p ∣ n → F ∣ p - 1) : n.Prime := by
  by_contra hnotp
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hpn : n.minFac ∣ n := Nat.minFac_dvd n
  have hF_dvd : F ∣ n.minFac - 1 := hall n.minFac hp hpn
  have hF_lt : F < n.minFac := by
    have hpos : 0 < n.minFac - 1 := by have := hp.two_le; omega
    have hle := Nat.le_of_dvd hpos hF_dvd
    omega
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnotp
  nlinarith


private lemma evalModPow {b n e d r : ℕ} (hd : e < 2^d)
    (h : modPow b n d e = r) : b^e % n = r :=
  (modPow_spec b n d e hd).symm.trans h

private lemma certPrime0 : Nat.Prime 2 := by norm_num
private lemma certPrime1 : Nat.Prime 3 := by norm_num
private lemma certPrime2 : Nat.Prime 17 := by norm_num
private lemma certPrime3 : Nat.Prime 19 := by norm_num
private lemma certPrime4 : Nat.Prime 29 := by norm_num
private lemma certPrime5 : Nat.Prime 31 := by norm_num
private lemma certPrime6 : Nat.Prime 37 := by norm_num
private lemma certPrime7 : Nat.Prime 97 := by norm_num
private lemma certPrime8 : Nat.Prime 109 := by norm_num
private lemma certPrime9 : Nat.Prime 151 := by norm_num
private lemma certPrime10 : Nat.Prime 163 := by norm_num
private lemma certPrime11 : Nat.Prime 179 := by norm_num
private lemma certPrime12 : Nat.Prime 181 := by norm_num
private lemma certPrime13 : Nat.Prime 223 := by norm_num
private lemma certPrime14 : Nat.Prime 293 := by norm_num
private lemma certPrime15 : Nat.Prime 307 := by norm_num
private lemma certPrime16 : Nat.Prime 347 := by norm_num
private lemma certPrime17 : Nat.Prime 449 := by norm_num
private lemma certPrime18 : Nat.Prime 811 := by norm_num
private lemma certPrime19 : Nat.Prime 857 := by norm_num
private lemma certPrime20 : Nat.Prime 881 := by norm_num
private lemma certPrime21 : Nat.Prime 1013 := by norm_num
private lemma certPrime22 : Nat.Prime 1373 := by norm_num
private lemma certPrime23 : Nat.Prime 2179 := by norm_num
private lemma certPrime24 : Nat.Prime 2281 := by norm_num
private lemma certPrime25 : Nat.Prime 3257 := by norm_num
private lemma certPrime26 : Nat.Prime 6971 := by norm_num
private lemma certPrime27 : Nat.Prime 8963 := by norm_num
private lemma certPrime28 : Nat.Prime 10559 := by norm_num
private lemma certPrime29 : Nat.Prime 11317 := by norm_num
private lemma certPrime30 : Nat.Prime 13799 := by norm_num
private lemma certPrime31 : Nat.Prime 14561 := by norm_num
private lemma certPrime32 : Nat.Prime 15121 := by norm_num
private lemma certPrime33 : Nat.Prime 22153 := by norm_num
private lemma certPrime34 : Nat.Prime 27017 := by norm_num
private lemma certPrime35 : Nat.Prime 29501 := by norm_num
private lemma certPrime36 : Nat.Prime 33751 := by norm_num
private lemma certPrime37 : Nat.Prime 68713 := by norm_num
private lemma certPrime38 : Nat.Prime 78137 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime39 : Nat.Prime 159403 := by
  refine prime_of_all_dvd_sub_one (F := 857) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (159403 - 1) % 159403 = 1 := evalModPow (d := 18) (by decide +kernel) (by decide +kernel)
  have factor0 : 857 ^ 1 ∣ p-1 :=
    pocklington_step (n := 159403) (a := 2) (r := 102428) (u := 15228) (v := 9785)
      (by decide +kernel) certPrime19 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 8) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 857 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime40 : Nat.Prime 177007 := by
  refine prime_of_all_dvd_sub_one (F := 29501) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (177007 - 1) % 177007 = 1 := evalModPow (d := 18) (by decide +kernel) (by decide +kernel)
  have factor0 : 29501 ^ 1 ∣ p-1 :=
    pocklington_step (n := 177007) (a := 2) (r := 64) (u := 30906) (v := 11)
      (by decide +kernel) certPrime35 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 3) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 29501 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime41 : Nat.Prime 205951 := by
  refine prime_of_all_dvd_sub_one (F := 1373) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (205951 - 1) % 205951 = 1 := evalModPow (d := 18) (by decide +kernel) (by decide +kernel)
  have factor0 : 1373 ^ 1 ∣ p-1 :=
    pocklington_step (n := 205951) (a := 2) (r := 129614) (u := 151532) (v := 95365)
      (by decide +kernel) certPrime22 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 8) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1373 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime42 : Nat.Prime 247531 := by
  refine prime_of_all_dvd_sub_one (F := 8251) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (247531 - 1) % 247531 = 1 := evalModPow (d := 18) (by decide +kernel) (by decide +kernel)
  have factor0 : 223 ^ 1 ∣ p-1 :=
    pocklington_step (n := 247531) (a := 2) (r := 13394) (u := 117306) (v := 6347)
      (by decide +kernel) certPrime13 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 11) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 223 ∣ p-1 := factor0
  have fermat3 : 3 ^ (247531 - 1) % 247531 = 1 := evalModPow (d := 18) (by decide +kernel) (by decide +kernel)
  have factor1 : 37 ^ 1 ∣ p-1 :=
    pocklington_step (n := 247531) (a := 3) (r := 208276) (u := 185705) (v := 156254)
      (by decide +kernel) certPrime6 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 13) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 223 37 := coprime_of_bezout (u := 1) (v := 6) (by decide +kernel)
  have product1 : 8251 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime43 : Nat.Prime 268771 := by
  refine prime_of_all_dvd_sub_one (F := 8959) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (268771 - 1) % 268771 = 1 := evalModPow (d := 19) (by decide +kernel) (by decide +kernel)
  have factor0 : 17 ^ 2 ∣ p-1 :=
    pocklington_step (n := 268771) (a := 2) (r := 124172) (u := 157863) (v := 72932)
      (by decide +kernel) certPrime2 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 289 ∣ p-1 := factor0
  have factor1 : 31 ^ 1 ∣ p-1 :=
    pocklington_step (n := 268771) (a := 2) (r := 242201) (u := 21161) (v := 19069)
      (by decide +kernel) certPrime5 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 289 31 := coprime_of_bezout (u := 28) (v := 261) (by decide +kernel)
  have product1 : 8959 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime44 : Nat.Prime 277427 := by
  refine prime_of_all_dvd_sub_one (F := 6031) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (277427 - 1) % 277427 = 1 := evalModPow (d := 19) (by decide +kernel) (by decide +kernel)
  have factor0 : 163 ^ 1 ∣ p-1 :=
    pocklington_step (n := 277427) (a := 2) (r := 251027) (u := 231296) (v := 209285)
      (by decide +kernel) certPrime10 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 11) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 163 ∣ p-1 := factor0
  have factor1 : 37 ^ 1 ∣ p-1 :=
    pocklington_step (n := 277427) (a := 2) (r := 111845) (u := 206577) (v := 83281)
      (by decide +kernel) certPrime6 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 13) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 163 37 := coprime_of_bezout (u := 5) (v := 22) (by decide +kernel)
  have product1 : 6031 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime45 : Nat.Prime 335567 := by
  refine prime_of_all_dvd_sub_one (F := 2179) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (335567 - 1) % 335567 = 1 := evalModPow (d := 19) (by decide +kernel) (by decide +kernel)
  have factor0 : 2179 ^ 1 ∣ p-1 :=
    pocklington_step (n := 335567) (a := 2) (r := 100770) (u := 292476) (v := 87829)
      (by decide +kernel) certPrime23 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 8) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 2179 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime46 : Nat.Prime 380629 := by
  refine prime_of_all_dvd_sub_one (F := 10573) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (380629 - 1) % 380629 = 1 := evalModPow (d := 19) (by decide +kernel) (by decide +kernel)
  have factor0 : 109 ^ 1 ∣ p-1 :=
    pocklington_step (n := 380629) (a := 2) (r := 350378) (u := 32474) (v := 29893)
      (by decide +kernel) certPrime8 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 12) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 109 ∣ p-1 := factor0
  have factor1 : 97 ^ 1 ∣ p-1 :=
    pocklington_step (n := 380629) (a := 2) (r := 262179) (u := 257161) (v := 177133)
      (by decide +kernel) certPrime7 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 12) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 109 97 := coprime_of_bezout (u := 89) (v := 100) (by decide +kernel)
  have product1 : 10573 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime47 : Nat.Prime 441569 := by
  refine prime_of_all_dvd_sub_one (F := 13799) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (441569 - 1) % 441569 = 1 := evalModPow (d := 19) (by decide +kernel) (by decide +kernel)
  have factor0 : 13799 ^ 1 ∣ p-1 :=
    pocklington_step (n := 441569) (a := 2) (r := 267202) (u := 327796) (v := 198355)
      (by decide +kernel) certPrime30 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 6) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 13799 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime48 : Nat.Prime 486307 := by
  refine prime_of_all_dvd_sub_one (F := 27017) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (486307 - 1) % 486307 = 1 := evalModPow (d := 19) (by decide +kernel) (by decide +kernel)
  have factor0 : 27017 ^ 1 ∣ p-1 :=
    pocklington_step (n := 486307) (a := 2) (r := 262144) (u := 283264) (v := 152693)
      (by decide +kernel) certPrime34 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 5) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 27017 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime49 : Nat.Prime 840943 := by
  refine prime_of_all_dvd_sub_one (F := 14499) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (840943 - 1) % 840943 = 1 := evalModPow (d := 20) (by decide +kernel) (by decide +kernel)
  have factor0 : 179 ^ 1 ∣ p-1 :=
    pocklington_step (n := 840943) (a := 2) (r := 600906) (u := 753215) (v := 538218)
      (by decide +kernel) certPrime11 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 13) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 179 ∣ p-1 := factor0
  have factor1 : 3 ^ 4 ∣ p-1 :=
    pocklington_step (n := 840943) (a := 2) (r := 381368) (u := 153191) (v := 69472)
      (by decide +kernel) certPrime1 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 19) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 179 81 := coprime_of_bezout (u := 62) (v := 137) (by decide +kernel)
  have product1 : 14499 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime50 : Nat.Prime 1602827 := by
  refine prime_of_all_dvd_sub_one (F := 15121) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1602827 - 1) % 1602827 = 1 := evalModPow (d := 21) (by decide +kernel) (by decide +kernel)
  have factor0 : 15121 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1602827) (a := 2) (r := 1600099) (u := 565600) (v := 564637)
      (by decide +kernel) certPrime32 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 7) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 15121 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime51 : Nat.Prime 1664563 := by
  refine prime_of_all_dvd_sub_one (F := 277427) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1664563 - 1) % 1664563 = 1 := evalModPow (d := 21) (by decide +kernel) (by decide +kernel)
  have factor0 : 277427 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1664563) (a := 2) (r := 64) (u := 290638) (v := 11)
      (by decide +kernel) certPrime44 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 3) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 277427 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime52 : Nat.Prime 1770071 := by
  refine prime_of_all_dvd_sub_one (F := 177007) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1770071 - 1) % 1770071 = 1 := evalModPow (d := 21) (by decide +kernel) (by decide +kernel)
  have factor0 : 177007 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1770071) (a := 2) (r := 1024) (u := 1366917) (v := 790)
      (by decide +kernel) certPrime40 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 4) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 177007 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime53 : Nat.Prime 1963127 := by
  refine prime_of_all_dvd_sub_one (F := 5249) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1963127 - 1) % 1963127 = 1 := evalModPow (d := 21) (by decide +kernel) (by decide +kernel)
  have factor0 : 181 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1963127) (a := 2) (r := 1624163) (u := 1228083) (v := 1016035)
      (by decide +kernel) certPrime12 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 181 ∣ p-1 := factor0
  have factor1 : 29 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1963127) (a := 2) (r := 917275) (u := 761836) (v := 355969)
      (by decide +kernel) certPrime4 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 17) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 181 29 := coprime_of_bezout (u := 25) (v := 156) (by decide +kernel)
  have product1 : 5249 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime54 : Nat.Prime 2031563 := by
  refine prime_of_all_dvd_sub_one (F := 78137) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (2031563 - 1) % 2031563 = 1 := evalModPow (d := 21) (by decide +kernel) (by decide +kernel)
  have factor0 : 78137 ^ 1 ∣ p-1 :=
    pocklington_step (n := 2031563) (a := 2) (r := 67285) (u := 636275) (v := 21073)
      (by decide +kernel) certPrime38 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 5) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 78137 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime55 : Nat.Prime 2059511 := by
  refine prime_of_all_dvd_sub_one (F := 205951) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (2059511 - 1) % 2059511 = 1 := evalModPow (d := 21) (by decide +kernel) (by decide +kernel)
  have factor0 : 205951 ^ 1 ∣ p-1 :=
    pocklington_step (n := 2059511) (a := 2) (r := 1024) (u := 612015) (v := 304)
      (by decide +kernel) certPrime41 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 4) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 205951 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime56 : Nat.Prime 2342257 := by
  refine prime_of_all_dvd_sub_one (F := 6971) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (2342257 - 1) % 2342257 = 1 := evalModPow (d := 22) (by decide +kernel) (by decide +kernel)
  have factor0 : 6971 ^ 1 ∣ p-1 :=
    pocklington_step (n := 2342257) (a := 2) (r := 1838917) (u := 235947) (v := 185243)
      (by decide +kernel) certPrime26 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 9) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 6971 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime57 : Nat.Prime 4051709 := by
  refine prime_of_all_dvd_sub_one (F := 3257) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (4051709 - 1) % 4051709 = 1 := evalModPow (d := 22) (by decide +kernel) (by decide +kernel)
  have factor0 : 3257 ^ 1 ∣ p-1 :=
    pocklington_step (n := 4051709) (a := 2) (r := 2444789) (u := 1842355) (v := 1111671)
      (by decide +kernel) certPrime25 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 11) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 3257 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime58 : Nat.Prime 4837879 := by
  refine prime_of_all_dvd_sub_one (F := 268771) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (4837879 - 1) % 4837879 = 1 := evalModPow (d := 23) (by decide +kernel) (by decide +kernel)
  have factor0 : 268771 ^ 1 ∣ p-1 :=
    pocklington_step (n := 4837879) (a := 2) (r := 262144) (u := 4593035) (v := 248876)
      (by decide +kernel) certPrime43 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 5) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 268771 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime59 : Nat.Prime 9658709 := by
  refine prime_of_all_dvd_sub_one (F := 22153) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (9658709 - 1) % 9658709 = 1 := evalModPow (d := 24) (by decide +kernel) (by decide +kernel)
  have factor0 : 22153 ^ 1 ∣ p-1 :=
    pocklington_step (n := 9658709) (a := 2) (r := 2143143) (u := 3454132) (v := 766427)
      (by decide +kernel) certPrime33 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 9) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 22153 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime60 : Nat.Prime 9858517 := by
  refine prime_of_all_dvd_sub_one (F := 821543) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (9858517 - 1) % 9858517 = 1 := evalModPow (d := 24) (by decide +kernel) (by decide +kernel)
  have factor0 : 1013 ^ 1 ∣ p-1 :=
    pocklington_step (n := 9858517) (a := 2) (r := 9603584) (u := 1533957) (v := 1494290)
      (by decide +kernel) certPrime21 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1013 ∣ p-1 := factor0
  have factor1 : 811 ^ 1 ∣ p-1 :=
    pocklington_step (n := 9858517) (a := 2) (r := 6717486) (u := 4141668) (v := 2822087)
      (by decide +kernel) certPrime18 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 1013 811 := coprime_of_bezout (u := 269) (v := 336) (by decide +kernel)
  have product1 : 821543 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime61 : Nat.Prime 15705017 := by
  refine prime_of_all_dvd_sub_one (F := 1963127) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (15705017 - 1) % 15705017 = 1 := evalModPow (d := 24) (by decide +kernel) (by decide +kernel)
  have factor0 : 1963127 ^ 1 ∣ p-1 :=
    pocklington_step (n := 15705017) (a := 2) (r := 256) (u := 12440837) (v := 202)
      (by decide +kernel) certPrime53 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 4) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1963127 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime62 : Nat.Prime 73215361 := by
  refine prime_of_all_dvd_sub_one (F := 28544) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (73215361 - 1) % 73215361 = 1 := evalModPow (d := 27) (by decide +kernel) (by decide +kernel)
  have factor0 : 223 ^ 1 ∣ p-1 :=
    pocklington_step (n := 73215361) (a := 2) (r := 60794668) (u := 65041641) (v := 54007586)
      (by decide +kernel) certPrime13 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 19) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 223 ∣ p-1 := factor0
  have fermat11 : 11 ^ (73215361 - 1) % 73215361 = 1 := evalModPow (d := 27) (by decide +kernel) (by decide +kernel)
  have factor1 : 2 ^ 7 ∣ p-1 :=
    pocklington_step (n := 73215361) (a := 11) (r := 73215360) (u := 36607680) (v := 36607679)
      (by decide +kernel) certPrime0 (by decide +kernel) (by decide +kernel) fermat11 (evalModPow (d := 26) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 223 128 := coprime_of_bezout (u := 31) (v := 54) (by decide +kernel)
  have product1 : 28544 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime63 : Nat.Prime 109227967 := by
  refine prime_of_all_dvd_sub_one (F := 791507) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (109227967 - 1) % 109227967 = 1 := evalModPow (d := 27) (by decide +kernel) (by decide +kernel)
  have factor0 : 2281 ^ 1 ∣ p-1 :=
    pocklington_step (n := 109227967) (a := 2) (r := 42737312) (u := 63013620) (v := 24655157)
      (by decide +kernel) certPrime24 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 16) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 2281 ∣ p-1 := factor0
  have factor1 : 347 ^ 1 ∣ p-1 :=
    pocklington_step (n := 109227967) (a := 2) (r := 54346043) (u := 73708286) (v := 36673333)
      (by decide +kernel) certPrime16 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 19) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 2281 347 := coprime_of_bezout (u := 279) (v := 1834) (by decide +kernel)
  have product1 : 791507 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime64 : Nat.Prime 144877933 := by
  refine prime_of_all_dvd_sub_one (F := 4024387) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (144877933 - 1) % 144877933 = 1 := evalModPow (d := 28) (by decide +kernel) (by decide +kernel)
  have factor0 : 8963 ^ 1 ∣ p-1 :=
    pocklington_step (n := 144877933) (a := 2) (r := 103710266) (u := 34300539) (v := 24553898)
      (by decide +kernel) certPrime27 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 8963 ∣ p-1 := factor0
  have factor1 : 449 ^ 1 ∣ p-1 :=
    pocklington_step (n := 144877933) (a := 2) (r := 18355184) (u := 82636965) (v := 10469618)
      (by decide +kernel) certPrime17 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 19) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 8963 449 := coprime_of_bezout (u := 132) (v := 2635) (by decide +kernel)
  have product1 : 4024387 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime65 : Nat.Prime 223259497 := by
  refine prime_of_all_dvd_sub_one (F := 9302479) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (223259497 - 1) % 223259497 = 1 := evalModPow (d := 28) (by decide +kernel) (by decide +kernel)
  have factor0 : 10559 ^ 1 ∣ p-1 :=
    pocklington_step (n := 223259497) (a := 2) (r := 188394336) (u := 117413593) (v := 99077782)
      (by decide +kernel) certPrime28 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 15) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 10559 ∣ p-1 := factor0
  have factor1 : 881 ^ 1 ∣ p-1 :=
    pocklington_step (n := 223259497) (a := 2) (r := 216423263) (u := 181143511) (v := 175596873)
      (by decide +kernel) certPrime20 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 18) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 10559 881 := coprime_of_bezout (u := 271) (v := 3248) (by decide +kernel)
  have product1 : 9302479 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime66 : Nat.Prime 232218193 := by
  refine prime_of_all_dvd_sub_one (F := 4837879) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (232218193 - 1) % 232218193 = 1 := evalModPow (d := 28) (by decide +kernel) (by decide +kernel)
  have factor0 : 4837879 ^ 1 ∣ p-1 :=
    pocklington_step (n := 232218193) (a := 2) (r := 53920654) (u := 67063634) (v := 15572057)
      (by decide +kernel) certPrime58 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 6) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 4837879 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime67 : Nat.Prime 1164598319 := by
  refine prime_of_all_dvd_sub_one (F := 159403) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1164598319 - 1) % 1164598319 = 1 := evalModPow (d := 31) (by decide +kernel) (by decide +kernel)
  have factor0 : 159403 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1164598319) (a := 2) (r := 396476622) (u := 826794586) (v := 281474495)
      (by decide +kernel) certPrime39 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 13) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 159403 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime68 : Nat.Prime 1363396283 := by
  refine prime_of_all_dvd_sub_one (F := 2059511) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1363396283 - 1) % 1363396283 = 1 := evalModPow (d := 31) (by decide +kernel) (by decide +kernel)
  have factor0 : 2059511 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1363396283) (a := 2) (r := 1126788932) (u := 1263258681) (v := 1044029470)
      (by decide +kernel) certPrime55 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 10) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 2059511 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime69 : Nat.Prime 1564303511 := by
  refine prime_of_all_dvd_sub_one (F := 2031563) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1564303511 - 1) % 1564303511 = 1 := evalModPow (d := 31) (by decide +kernel) (by decide +kernel)
  have factor0 : 2031563 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1564303511) (a := 2) (r := 302151372) (u := 950813866) (v := 183653435)
      (by decide +kernel) certPrime54 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 10) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 2031563 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime70 : Nat.Prime 3715491089 := by
  refine prime_of_all_dvd_sub_one (F := 232218193) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (3715491089 - 1) % 3715491089 = 1 := evalModPow (d := 32) (by decide +kernel) (by decide +kernel)
  have factor0 : 232218193 ^ 1 ∣ p-1 :=
    pocklington_step (n := 3715491089) (a := 2) (r := 65536) (u := 3500391170) (v := 61741)
      (by decide +kernel) certPrime66 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 5) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 232218193 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime71 : Nat.Prime 11389322981 := by
  refine prime_of_all_dvd_sub_one (F := 2198711) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (11389322981 - 1) % 11389322981 = 1 := evalModPow (d := 34) (by decide +kernel) (by decide +kernel)
  have factor0 : 14561 ^ 1 ∣ p-1 :=
    pocklington_step (n := 11389322981) (a := 2) (r := 6047044770) (u := 11032590519) (v := 5857641310)
      (by decide +kernel) certPrime31 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 20) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 14561 ∣ p-1 := factor0
  have factor1 : 151 ^ 1 ∣ p-1 :=
    pocklington_step (n := 11389322981) (a := 2) (r := 10157922391) (u := 1840942544) (v := 1641901939)
      (by decide +kernel) certPrime9 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 27) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 14561 151 := coprime_of_bezout (u := 79) (v := 7618) (by decide +kernel)
  have product1 : 2198711 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime72 : Nat.Prime 49106713081 := by
  refine prime_of_all_dvd_sub_one (F := 4051709) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (49106713081 - 1) % 49106713081 = 1 := evalModPow (d := 36) (by decide +kernel) (by decide +kernel)
  have factor0 : 4051709 ^ 1 ∣ p-1 :=
    pocklington_step (n := 49106713081) (a := 2) (r := 14774077134) (u := 43224878912) (v := 13004488695)
      (by decide +kernel) certPrime57 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 4051709 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime73 : Nat.Prime 219256122131 := by
  refine prime_of_all_dvd_sub_one (F := 98321131) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (219256122131 - 1) % 219256122131 = 1 := evalModPow (d := 38) (by decide +kernel) (by decide +kernel)
  have factor0 : 335567 ^ 1 ∣ p-1 :=
    pocklington_step (n := 219256122131) (a := 3) (r := 208399723861) (u := 134624397269) (v := 127958512369)
      (by decide +kernel) certPrime45 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 20) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 335567 ∣ p-1 := factor0
  have factor1 : 293 ^ 1 ∣ p-1 :=
    pocklington_step (n := 219256122131) (a := 3) (r := 198591088661) (u := 161694753801) (v := 146454917089)
      (by decide +kernel) certPrime14 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 30) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 335567 293 := coprime_of_bezout (u := 268) (v := 306935) (by decide +kernel)
  have product1 : 98321131 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime74 : Nat.Prime 1091227530649 := by
  refine prime_of_all_dvd_sub_one (F := 1770071) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1091227530649 - 1) % 1091227530649 = 1 := evalModPow (d := 40) (by decide +kernel) (by decide +kernel)
  have factor0 : 1770071 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1091227530649) (a := 2) (r := 232621136507) (u := 431676625652) (v := 92022153439)
      (by decide +kernel) certPrime52 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 20) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1770071 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime75 : Nat.Prime 1396623274121 := by
  refine prime_of_all_dvd_sub_one (F := 144877933) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1396623274121 - 1) % 1396623274121 = 1 := evalModPow (d := 41) (by decide +kernel) (by decide +kernel)
  have factor0 : 144877933 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1396623274121) (a := 2) (r := 158340112123) (u := 245487368518) (v := 27831769795)
      (by decide +kernel) certPrime64 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 144877933 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime76 : Nat.Prime 2873676471761 := by
  refine prime_of_all_dvd_sub_one (F := 492067889) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (2873676471761 - 1) % 2873676471761 = 1 := evalModPow (d := 42) (by decide +kernel) (by decide +kernel)
  have factor0 : 1602827 ^ 1 ∣ p-1 :=
    pocklington_step (n := 2873676471761) (a := 2) (r := 506108048048) (u := 1980880652742) (v := 348870045193)
      (by decide +kernel) certPrime50 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 21) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1602827 ∣ p-1 := factor0
  have factor1 : 307 ^ 1 ∣ p-1 :=
    pocklington_step (n := 2873676471761) (a := 2) (r := 2810179443775) (u := 2271713722569) (v := 2221517720605)
      (by decide +kernel) certPrime15 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 34) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 1602827 307 := coprime_of_bezout (u := 46) (v := 240163) (by decide +kernel)
  have product1 : 492067889 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime77 : Nat.Prime 10276957080911 := by
  refine prime_of_all_dvd_sub_one (F := 79053516007) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (10276957080911 - 1) % 10276957080911 = 1 := evalModPow (d := 44) (by decide +kernel) (by decide +kernel)
  have factor0 : 2342257 ^ 1 ∣ p-1 :=
    pocklington_step (n := 10276957080911) (a := 2) (r := 3719467033736) (u := 1427250087195) (v := 516554618884)
      (by decide +kernel) certPrime56 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 23) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 2342257 ∣ p-1 := factor0
  have factor1 : 33751 ^ 1 ∣ p-1 :=
    pocklington_step (n := 10276957080911) (a := 2) (r := 6551375806010) (u := 2266373892421) (v := 1444772705508)
      (by decide +kernel) certPrime36 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 29) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 2342257 33751 := coprime_of_bezout (u := 24556) (v := 1704141) (by decide +kernel)
  have product1 : 79053516007 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime78 : Nat.Prime 27620616419603 := by
  refine prime_of_all_dvd_sub_one (F := 57783716359) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (27620616419603 - 1) % 27620616419603 = 1 := evalModPow (d := 45) (by decide +kernel) (by decide +kernel)
  have factor0 : 840943 ^ 1 ∣ p-1 :=
    pocklington_step (n := 27620616419603) (a := 2) (r := 22177257177883) (u := 17970621272562) (v := 14429043999361)
      (by decide +kernel) certPrime49 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 25) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 840943 ∣ p-1 := factor0
  have factor1 : 68713 ^ 1 ∣ p-1 :=
    pocklington_step (n := 27620616419603) (a := 2) (r := 25977053895222) (u := 14503557759704) (v := 13640524739661)
      (by decide +kernel) certPrime37 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 29) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 840943 68713 := coprime_of_bezout (u := 66390) (v := 812513) (by decide +kernel)
  have product1 : 57783716359 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime79 : Nat.Prime 288261499551551 := by
  refine prime_of_all_dvd_sub_one (F := 223259497) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (288261499551551 - 1) % 288261499551551 = 1 := evalModPow (d := 49) (by decide +kernel) (by decide +kernel)
  have factor0 : 223259497 ^ 1 ∣ p-1 :=
    pocklington_step (n := 288261499551551) (a := 2) (r := 72431615721676) (u := 72294500843979) (v := 18165476527624)
      (by decide +kernel) certPrime65 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 21) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 223259497 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime80 : Nat.Prime 3411949750862453 := by
  refine prime_of_all_dvd_sub_one (F := 10276957080911) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (3411949750862453 - 1) % 3411949750862453 = 1 := evalModPow (d := 52) (by decide +kernel) (by decide +kernel)
  have factor0 : 10276957080911 ^ 1 ∣ p-1 :=
    pocklington_step (n := 3411949750862453) (a := 2) (r := 1637665319748601) (u := 476734370060969) (v := 228822638546683)
      (by decide +kernel) certPrime77 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 9) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 10276957080911 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime81 : Nat.Prime 2394738056271424697 := by
  refine prime_of_all_dvd_sub_one (F := 2873676471761) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (2394738056271424697 - 1) % 2394738056271424697 = 1 := evalModPow (d := 62) (by decide +kernel) (by decide +kernel)
  have factor0 : 2873676471761 ^ 1 ∣ p-1 :=
    pocklington_step (n := 2394738056271424697) (a := 2) (r := 1529522526853547141) (u := 2269469337986712718) (v := 1449513222276470127)
      (by decide +kernel) certPrime76 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 20) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 2873676471761 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime82 : Nat.Prime 9298550656100294243 := by
  refine prime_of_all_dvd_sub_one (F := 3715491089) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (9298550656100294243 - 1) % 9298550656100294243 = 1 := evalModPow (d := 64) (by decide +kernel) (by decide +kernel)
  have factor0 : 3715491089 ^ 1 ∣ p-1 :=
    pocklington_step (n := 9298550656100294243) (a := 2) (r := 4006883473574209095) (u := 2720222774460056184) (v := 1172184363191430565)
      (by decide +kernel) certPrime70 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 32) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 3715491089 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime83 : Nat.Prime 11524858912584067291 := by
  refine prime_of_all_dvd_sub_one (F := 49106713081) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (11524858912584067291 - 1) % 11524858912584067291 = 1 := evalModPow (d := 64) (by decide +kernel) (by decide +kernel)
  have factor0 : 49106713081 ^ 1 ∣ p-1 :=
    pocklington_step (n := 11524858912584067291) (a := 2) (r := 6406128475729991047) (u := 1091425579062017161) (v := 606672284164353455)
      (by decide +kernel) certPrime72 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 28) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 49106713081 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime84 : Nat.Prime 17183116922032061537 := by
  refine prime_of_all_dvd_sub_one (F := 27620616419603) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (17183116922032061537 - 1) % 17183116922032061537 = 1 := evalModPow (d := 64) (by decide +kernel) (by decide +kernel)
  have factor0 : 27620616419603 ^ 1 ∣ p-1 :=
    pocklington_step (n := 17183116922032061537) (a := 2) (r := 16716276838556049359) (u := 16480439161658702868) (v := 16032689802281112439)
      (by decide +kernel) certPrime78 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 20) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 27620616419603 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime85 : Nat.Prime 19630869465715458191 := by
  refine prime_of_all_dvd_sub_one (F := 15429555734711) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (19630869465715458191 - 1) % 19630869465715458191 = 1 := evalModPow (d := 65) (by decide +kernel) (by decide +kernel)
  have factor0 : 1363396283 ^ 1 ∣ p-1 :=
    pocklington_step (n := 19630869465715458191) (a := 2) (r := 6860691680500048191) (u := 8331160162753115985) (v := 2911614348887454739)
      (by decide +kernel) certPrime68 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 34) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1363396283 ∣ p-1 := factor0
  have factor1 : 11317 ^ 1 ∣ p-1 :=
    pocklington_step (n := 19630869465715458191) (a := 2) (r := 17130661357639988157) (u := 12518869750036898850) (v := 10924453379042897689)
      (by decide +kernel) certPrime29 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 51) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 1363396283 11317 := coprime_of_bezout (u := 3410) (v := 410813937) (by decide +kernel)
  have product1 : 15429555734711 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime86 : Nat.Prime 85993956971263322921 := by
  refine prime_of_all_dvd_sub_one (F := 1938547271669597) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (85993956971263322921 - 1) % 85993956971263322921 = 1 := evalModPow (d := 67) (by decide +kernel) (by decide +kernel)
  have factor0 : 1164598319 ^ 1 ∣ p-1 :=
    pocklington_step (n := 85993956971263322921) (a := 2) (r := 44281693821229083802) (u := 77698157545017752421) (v := 40009858181451597820)
      (by decide +kernel) certPrime67 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 37) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1164598319 ∣ p-1 := factor0
  have factor1 : 1664563 ^ 1 ∣ p-1 :=
    pocklington_step (n := 85993956971263322921) (a := 2) (r := 76106340835428135230) (u := 352054152154656666) (v := 311574838978087753)
      (by decide +kernel) certPrime51 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 46) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 1164598319 1664563 := coprime_of_bezout (u := 1330254) (v := 930701675) (by decide +kernel)
  have product1 : 1938547271669597 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime87 : Nat.Prime 95793901205214230429 := by
  refine prime_of_all_dvd_sub_one (F := 3411949750862453) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (95793901205214230429 - 1) % 95793901205214230429 = 1 := evalModPow (d := 67) (by decide +kernel) (by decide +kernel)
  have factor0 : 3411949750862453 ^ 1 ∣ p-1 :=
    pocklington_step (n := 95793901205214230429) (a := 2) (r := 24258301651725852655) (u := 86481534559280257983) (v := 21900090989602400389)
      (by decide +kernel) certPrime80 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 15) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 3411949750862453 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime88 : Nat.Prime 137464935376256492297 := by
  refine prime_of_all_dvd_sub_one (F := 17183116922032061537) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (137464935376256492297 - 1) % 137464935376256492297 = 1 := evalModPow (d := 67) (by decide +kernel) (by decide +kernel)
  have factor0 : 17183116922032061537 ^ 1 ∣ p-1 :=
    pocklington_step (n := 137464935376256492297) (a := 2) (r := 256) (u := 52290583260772077462) (v := 97)
      (by decide +kernel) certPrime84 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 4) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 17183116922032061537 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime89 : Nat.Prime 433609232242339480009 := by
  refine prime_of_all_dvd_sub_one (F := 95220546874553) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (433609232242339480009 - 1) % 433609232242339480009 = 1 := evalModPow (d := 69) (by decide +kernel) (by decide +kernel)
  have factor0 : 9858517 ^ 1 ∣ p-1 :=
    pocklington_step (n := 433609232242339480009) (a := 2) (r := 177558716777101748255) (u := 97989857372659032602) (v := 40125883026716726323)
      (by decide +kernel) certPrime60 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 46) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 9858517 ∣ p-1 := factor0
  have factor1 : 9658709 ^ 1 ∣ p-1 :=
    pocklington_step (n := 433609232242339480009) (a := 2) (r := 361972384371385184423) (u := 100261703676729847556) (v := 83697405964640516959)
      (by decide +kernel) certPrime59 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 46) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 9858517 9658709 := coprime_of_bezout (u := 4034404) (v := 4117863) (by decide +kernel)
  have product1 : 95220546874553 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime90 : Nat.Prime 4340301546362831119363 := by
  refine prime_of_all_dvd_sub_one (F := 1715427078610439) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (4340301546362831119363 - 1) % 4340301546362831119363 = 1 := evalModPow (d := 72) (by decide +kernel) (by decide +kernel)
  have factor0 : 109227967 ^ 1 ∣ p-1 :=
    pocklington_step (n := 4340301546362831119363) (a := 3) (r := 359341501279321609189) (u := 4167252119055976632541) (v := 345014422771128571889)
      (by decide +kernel) certPrime63 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 46) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 109227967 ∣ p-1 := factor0
  have factor1 : 15705017 ^ 1 ∣ p-1 :=
    pocklington_step (n := 4340301546362831119363) (a := 3) (r := 898530431684408315914) (u := 1515642159410140573759) (v := 313768660823834238482)
      (by decide +kernel) certPrime61 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 48) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 109227967 15705017 := coprime_of_bezout (u := 5515096) (v := 38357343) (by decide +kernel)
  have product1 : 1715427078610439 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime91 : Nat.Prime 359536923665754964581979 := by
  refine prime_of_all_dvd_sub_one (F := 1091227530649) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (359536923665754964581979 - 1) % 359536923665754964581979 = 1 := evalModPow (d := 79) (by decide +kernel) (by decide +kernel)
  have factor0 : 1091227530649 ^ 1 ∣ p-1 :=
    pocklington_step (n := 359536923665754964581979) (a := 2) (r := 265766100456942419478026) (u := 201100783676781477741333) (v := 148651689322177773613556)
      (by decide +kernel) certPrime74 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 39) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1091227530649 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime92 : Nat.Prime 1276677770900412638227817 := by
  refine prime_of_all_dvd_sub_one (F := 11524858912584067291) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1276677770900412638227817 - 1) % 1276677770900412638227817 = 1 := evalModPow (d := 81) (by decide +kernel) (by decide +kernel)
  have factor0 : 11524858912584067291 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1276677770900412638227817) (a := 2) (r := 423278011871776960172133) (u := 763919676653148694929205) (v := 253274874313370077892027)
      (by decide +kernel) certPrime83 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 17) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 11524858912584067291 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime93 : Nat.Prime 3179222890800833067425989 := by
  refine prime_of_all_dvd_sub_one (F := 433609232242339480009) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (3179222890800833067425989 - 1) % 3179222890800833067425989 = 1 := evalModPow (d := 82) (by decide +kernel) (by decide +kernel)
  have factor0 : 433609232242339480009 ^ 1 ∣ p-1 :=
    pocklington_step (n := 3179222890800833067425989) (a := 2) (r := 696355349596526808422552) (u := 994888649391957260679262) (v := 217913640236290679785149)
      (by decide +kernel) certPrime89 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 13) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 433609232242339480009 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime94 : Nat.Prime 38334890459707300578029411 := by
  refine prime_of_all_dvd_sub_one (F := 15906593551745767874701) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (38334890459707300578029411 - 1) % 38334890459707300578029411 = 1 := evalModPow (d := 85) (by decide +kernel) (by decide +kernel)
  have factor0 : 1396623274121 ^ 1 ∣ p-1 :=
    pocklington_step (n := 38334890459707300578029411) (a := 2) (r := 22296835838975184657211615) (u := 604274716304565786872832) (v := 351466092364284238884277)
      (by decide +kernel) certPrime75 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 45) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1396623274121 ∣ p-1 := factor0
  have factor1 : 11389322981 ^ 1 ∣ p-1 :=
    pocklington_step (n := 38334890459707300578029411) (a := 2) (r := 29155160854030892596022808) (u := 10803459013204106194689340) (v := 8216446728625933894021889)
      (by decide +kernel) certPrime71 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 52) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 1396623274121 11389322981 := coprime_of_bezout (u := 10783560260) (v := 1322341219239) (by decide +kernel)
  have product1 : 15906593551745767874701 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime95 : Nat.Prime 5437119521861678005855981879 := by
  refine prime_of_all_dvd_sub_one (F := 137464935376256492297) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (5437119521861678005855981879 - 1) % 5437119521861678005855981879 = 1 := evalModPow (d := 93) (by decide +kernel) (by decide +kernel)
  have factor0 : 137464935376256492297 ^ 1 ∣ p-1 :=
    pocklington_step (n := 5437119521861678005855981879) (a := 2) (r := 866346988592579437249419113) (u := 536119258134893083963679158) (v := 85424884066668216529917705)
      (by decide +kernel) certPrime88 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 26) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 137464935376256492297 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime96 : Nat.Prime 36731771956182287320471535173 := by
  refine prime_of_all_dvd_sub_one (F := 81735546621724607) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (36731771956182287320471535173 - 1) % 36731771956182287320471535173 = 1 := evalModPow (d := 95) (by decide +kernel) (by decide +kernel)
  have factor0 : 486307 ^ 1 ∣ p-1 :=
    pocklington_step (n := 36731771956182287320471535173) (a := 2) (r := 32043531107543072507417769948) (u := 29408800355466772824166048340) (v := 25655223226096375189727173023)
      (by decide +kernel) certPrime48 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 76) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 486307 ∣ p-1 := factor0
  have factor1 : 441569 ^ 1 ∣ p-1 :=
    pocklington_step (n := 36731771956182287320471535173) (a := 2) (r := 28035408979210374529946190935) (u := 16135756888983951731664106945) (v := 12315565503113115521270453073)
      (by decide +kernel) certPrime47 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 77) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 486307 441569 := coprime_of_bezout (u := 52736) (v := 58079) (by decide +kernel)
  have product1 : 214738095683 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  have factor2 : 380629 ^ 1 ∣ p-1 :=
    pocklington_step (n := 36731771956182287320471535173) (a := 2) (r := 11134321864734456860675442379) (u := 22953056748184871438952457380) (v := 6957647507957791576406016443)
      (by decide +kernel) certPrime46 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 77) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop2 : Nat.Coprime 214738095683 380629 := coprime_of_bezout (u := 288392) (v := 162701078715) (by decide +kernel)
  have product2 : 81735546621724607 ∣ p-1 := cop2.mul_dvd_of_dvd_of_dvd product1 factor2
  exact product2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime97 : Nat.Prime 511804017852681310526505413177 := by
  refine prime_of_all_dvd_sub_one (F := 3179222890800833067425989) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (511804017852681310526505413177 - 1) % 511804017852681310526505413177 = 1 := evalModPow (d := 99) (by decide +kernel) (by decide +kernel)
  have factor0 : 3179222890800833067425989 ^ 1 ∣ p-1 :=
    pocklington_step (n := 511804017852681310526505413177) (a := 2) (r := 242777917707098240527582042755) (u := 336540322856595338203237914503) (v := 159640323165881787343253045493)
      (by decide +kernel) certPrime93 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 18) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 3179222890800833067425989 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime98 : Nat.Prime 1887648956206005770950101697123 := by
  refine prime_of_all_dvd_sub_one (F := 2394738056271424697) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1887648956206005770950101697123 - 1) % 1887648956206005770950101697123 = 1 := evalModPow (d := 101) (by decide +kernel) (by decide +kernel)
  have factor0 : 2394738056271424697 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1887648956206005770950101697123) (a := 2) (r := 1814003244438751130782392864850) (u := 1420737589041448698924734880227) (v := 1365308198616149710627456347014)
      (by decide +kernel) certPrime81 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 40) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 2394738056271424697 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime99 : Nat.Prime 25865330291713695951513306330987067 := by
  refine prime_of_all_dvd_sub_one (F := 450928475834616154795561) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (25865330291713695951513306330987067 - 1) % 25865330291713695951513306330987067 = 1 := evalModPow (d := 115) (by decide +kernel) (by decide +kernel)
  have factor0 : 288261499551551 ^ 1 ∣ p-1 :=
    pocklington_step (n := 25865330291713695951513306330987067) (a := 2) (r := 5630490385223044959487431112753695) (u := 23650430206119747185608657323015276) (v := 5148340205986336320871806093853829)
      (by decide +kernel) certPrime79 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 67) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 288261499551551 ∣ p-1 := factor0
  have factor1 : 1564303511 ^ 1 ∣ p-1 :=
    pocklington_step (n := 25865330291713695951513306330987067) (a := 2) (r := 19718805293138608002647360688939696) (u := 6327054569826589256980747142283657) (v := 4823520741254269858501215710743442)
      (by decide +kernel) certPrime69 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 84) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 288261499551551 1564303511 := coprime_of_bezout (u := 1545085331) (v := 284720075942580) (by decide +kernel)
  have product1 : 450928475834616154795561 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime100 : Nat.Prime 4765574867890684735636926678881432124028499 := by
  refine prime_of_all_dvd_sub_one (F := 38334890459707300578029411) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (4765574867890684735636926678881432124028499 - 1) % 4765574867890684735636926678881432124028499 = 1 := evalModPow (d := 142) (by decide +kernel) (by decide +kernel)
  have factor0 : 38334890459707300578029411 ^ 1 ∣ p-1 :=
    pocklington_step (n := 4765574867890684735636926678881432124028499) (a := 2) (r := 1272757019022647948535931068481707406603849) (u := 4500495709545960519104918714872935614672563) (v := 1201961497237215639905117536073877776372077)
      (by decide +kernel) certPrime94 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 57) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 38334890459707300578029411 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime101 : Nat.Prime 69982170658265444713117545258712031103399659 := by
  refine prime_of_all_dvd_sub_one (F := 36731771956182287320471535173) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (69982170658265444713117545258712031103399659 - 1) % 69982170658265444713117545258712031103399659 = 1 := evalModPow (d := 146) (by decide +kernel) (by decide +kernel)
  have factor0 : 36731771956182287320471535173 ^ 1 ∣ p-1 :=
    pocklington_step (n := 69982170658265444713117545258712031103399659) (a := 3) (r := 27786590139875906335543893754527485318202717) (u := 1880535397128472464237370868426919772264205) (v := 746671128260667430868706480635760084207681)
      (by decide +kernel) certPrime96 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 51) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 36731771956182287320471535173 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime102 : Nat.Prime 103024048370501198337324673288399958339713137079 := by
  refine prime_of_all_dvd_sub_one (F := 25865330291713695951513306330987067) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (103024048370501198337324673288399958339713137079 - 1) % 103024048370501198337324673288399958339713137079 = 1 := evalModPow (d := 157) (by decide +kernel) (by decide +kernel)
  have factor0 : 25865330291713695951513306330987067 ^ 1 ∣ p-1 :=
    pocklington_step (n := 103024048370501198337324673288399958339713137079) (a := 2) (r := 12603631178531504365671384922591406508718746289) (u := 21350125516779325205450074748595893586386353197) (v := 2611905782047379152023524924059764983641379465)
      (by decide +kernel) certPrime99 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 42) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 25865330291713695951513306330987067 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime103 : Nat.Prime 194614606364733053559750134140563751878025070579 := by
  refine prime_of_all_dvd_sub_one (F := 182538634150247706463759369628664494413) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (194614606364733053559750134140563751878025070579 - 1) % 194614606364733053559750134140563751878025070579 = 1 := evalModPow (d := 158) (by decide +kernel) (by decide +kernel)
  have factor0 : 19630869465715458191 ^ 1 ∣ p-1 :=
    pocklington_step (n := 194614606364733053559750134140563751878025070579) (a := 2) (r := 98259579441259153001704458625039868353680055311) (u := 31970919242354761526405955918937675435215123708) (v := 16141897762888130403171877962378842006484059101)
      (by decide +kernel) certPrime85 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 94) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 19630869465715458191 ∣ p-1 := factor0
  have factor1 : 9298550656100294243 ^ 1 ∣ p-1 :=
    pocklington_step (n := 194614606364733053559750134140563751878025070579) (a := 2) (r := 50655187865432637734953770508226953317547205566) (u := 69475447531210364203501342838821374438249402731) (v := 18083390103478970425601987708274604785655856266)
      (by decide +kernel) certPrime82 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 95) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 19630869465715458191 9298550656100294243 := coprime_of_bezout (u := 8563764707889181868) (v := 18079607600500888209) (by decide +kernel)
  have product1 : 182538634150247706463759369628664494413 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime104 : Nat.Prime 20493495920905043950407650450918171260318303154708405513 := by
  refine prime_of_all_dvd_sub_one (F := 5437119521861678005855981879) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (20493495920905043950407650450918171260318303154708405513 - 1) % 20493495920905043950407650450918171260318303154708405513 = 1 := evalModPow (d := 184) (by decide +kernel) (by decide +kernel)
  have factor0 : 5437119521861678005855981879 ^ 1 ∣ p-1 :=
    pocklington_step (n := 20493495920905043950407650450918171260318303154708405513) (a := 3) (r := 20108234473857587406278122985643141773316312859316962320) (u := 15269242703567776281102827719101844630959696655935075684) (v := 14982193067819950855595045708695048220080546469360024515)
      (by decide +kernel) certPrime95 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 92) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 5437119521861678005855981879 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime105 : Nat.Prime 44367700674110561467213850972770293767462491307345678065875601 := by
  refine prime_of_all_dvd_sub_one (F := 194614606364733053559750134140563751878025070579) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (44367700674110561467213850972770293767462491307345678065875601 - 1) % 44367700674110561467213850972770293767462491307345678065875601 = 1 := evalModPow (d := 205) (by decide +kernel) (by decide +kernel)
  have factor0 : 194614606364733053559750134140563751878025070579 ^ 1 ∣ p-1 :=
    pocklington_step (n := 44367700674110561467213850972770293767462491307345678065875601) (a := 3) (r := 17896151157755705736752252218116729556045086189276247976912167) (u := 18738811388818047612471532081021047611716823786113285723590359) (v := 7558485024820022741451740421872982380644473301817115994456793)
      (by decide +kernel) certPrime103 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 48) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 194614606364733053559750134140563751878025070579 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime106 : Nat.Prime 431359146674410236714672241392314090778194310760649159697657763987459 := by
  refine prime_of_all_dvd_sub_one (F := 69982170658265444713117545258712031103399659) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (431359146674410236714672241392314090778194310760649159697657763987459 - 1) % 431359146674410236714672241392314090778194310760649159697657763987459 = 1 := evalModPow (d := 229) (by decide +kernel) (by decide +kernel)
  have factor0 : 69982170658265444713117545258712031103399659 ^ 1 ∣ p-1 :=
    pocklington_step (n := 431359146674410236714672241392314090778194310760649159697657763987459) (a := 2) (r := 287357524132132176539375833842687460147415018207947899171858712926223) (u := 160519711633879931449767341441898407201835991715391243230211301842638) (v := 106933044691716842621881061917197417744471768330664067989386143203265)
      (by decide +kernel) certPrime101 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 83) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 69982170658265444713117545258712031103399659 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime107 : Nat.Prime 2522512421313900716825536885489682816398657256409435781861122280937381761 := by
  refine prime_of_all_dvd_sub_one (F := 4765574867890684735636926678881432124028499) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (2522512421313900716825536885489682816398657256409435781861122280937381761 - 1) % 2522512421313900716825536885489682816398657256409435781861122280937381761 = 1 := evalModPow (d := 241) (by decide +kernel) (by decide +kernel)
  have factor0 : 4765574867890684735636926678881432124028499 ^ 1 ∣ p-1 :=
    pocklington_step (n := 2522512421313900716825536885489682816398657256409435781861122280937381761) (a := 2) (r := 862039222199042640192350054156661195453117818323528989964494520915492798) (u := 283036647662610931983727598248436938875823442447063270781301075247565483) (v := 96724475781893375119041630432473300708754119188734169105143767515173950)
      (by decide +kernel) certPrime100 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 99) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 4765574867890684735636926678881432124028499 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime108 : Nat.Prime 104172271624747746548384503060864377451510556358244794631358260793846207851 := by
  refine prime_of_all_dvd_sub_one (F := 162326403116829384915831493647818774218566485656283) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (104172271624747746548384503060864377451510556358244794631358260793846207851 - 1) % 104172271624747746548384503060864377451510556358244794631358260793846207851 = 1 := evalModPow (d := 246) (by decide +kernel) (by decide +kernel)
  have factor0 : 1887648956206005770950101697123 ^ 1 ∣ p-1 :=
    pocklington_step (n := 104172271624747746548384503060864377451510556358244794631358260793846207851) (a := 3) (r := 33981468301337489525423437503017955819758740200191572540386985613195322965) (u := 34329961602590388296553013199282156532165566460416954690352795569245845850) (v := 11198589449857197780749768063429430465709089610206434219760549549762769749)
      (by decide +kernel) certPrime98 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 146) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1887648956206005770950101697123 ∣ p-1 := factor0
  have factor1 : 85993956971263322921 ^ 1 ∣ p-1 :=
    pocklington_step (n := 104172271624747746548384503060864377451510556358244794631358260793846207851) (a := 3) (r := 15223428679461177306441753093154723424622700790757430218852614360247192614) (u := 56709800386729429422737123682710055562902340560341926549544410715760933852) (v := 8287403050244714157186904257891341253633216391217093986575789277807189025)
      (by decide +kernel) certPrime86 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 180) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 1887648956206005770950101697123 85993956971263322921 := coprime_of_bezout (u := 50621607447041609085) (v := 1111192318906899897487149590374) (by decide +kernel)
  have product1 : 162326403116829384915831493647818774218566485656283 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime109 : Nat.Prime 263795137141972062662153089796643209248594977992548695676123709277694006006523 := by
  refine prime_of_all_dvd_sub_one (F := 103024048370501198337324673288399958339713137079) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (263795137141972062662153089796643209248594977992548695676123709277694006006523 - 1) % 263795137141972062662153089796643209248594977992548695676123709277694006006523 = 1 := evalModPow (d := 258) (by decide +kernel) (by decide +kernel)
  have factor0 : 103024048370501198337324673288399958339713137079 ^ 1 ∣ p-1 :=
    pocklington_step (n := 263795137141972062662153089796643209248594977992548695676123709277694006006523) (a := 2) (r := 218171112078115766551478538521009488412270806732176844886009371671484652161923) (u := 176869336361287595223262215576395073434957684265794516379159456563839958582894) (v := 146279344738992864351078971426191167273159860995261814358385760500280811309729)
      (by decide +kernel) certPrime102 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 102) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 103024048370501198337324673288399958339713137079 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime110 : Nat.Prime 293871382506952011533037035969518970427204683596378965535499016882750133696091 := by
  refine prime_of_all_dvd_sub_one (F := 459012798261987863527145613166447577416774709843) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (293871382506952011533037035969518970427204683596378965535499016882750133696091 - 1) % 293871382506952011533037035969518970427204683596378965535499016882750133696091 = 1 := evalModPow (d := 258) (by decide +kernel) (by decide +kernel)
  have factor0 : 1276677770900412638227817 ^ 1 ∣ p-1 :=
    pocklington_step (n := 293871382506952011533037035969518970427204683596378965535499016882750133696091) (a := 2) (r := 89127770386749693189651014081419317092657466115615272558407227602567248055604) (u := 252190889666131352268101356973004075821280461400298007836396854305537220323668) (v := 76486561964778403346029297976265312477079267260371967494841043445782036748833)
      (by decide +kernel) certPrime92 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 178) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1276677770900412638227817 ∣ p-1 := factor0
  have factor1 : 359536923665754964581979 ^ 1 ∣ p-1 :=
    pocklington_step (n := 293871382506952011533037035969518970427204683596378965535499016882750133696091) (a := 2) (r := 112196440272530255380181203108959096591253801932887616006293942548297852534033) (u := 46356547012249839152910195995034424705912633679834927084666872903731890274619) (v := 17698353319509056935572734647283167525145429426069448214588369132092316482877)
      (by decide +kernel) certPrime91 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 180) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 1276677770900412638227817 359536923665754964581979 := coprime_of_bezout (u := 203483059788558457525525) (v := 722546926580369600183956) (by decide +kernel)
  have product1 : 459012798261987863527145613166447577416774709843 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime111 : Nat.Prime 1582770822851832375972918538779859255491569867955292174056742255666164036039139 := by
  refine prime_of_all_dvd_sub_one (F := 263795137141972062662153089796643209248594977992548695676123709277694006006523) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1582770822851832375972918538779859255491569867955292174056742255666164036039139 - 1) % 1582770822851832375972918538779859255491569867955292174056742255666164036039139 = 1 := evalModPow (d := 260) (by decide +kernel) (by decide +kernel)
  have factor0 : 263795137141972062662153089796643209248594977992548695676123709277694006006523 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1582770822851832375972918538779859255491569867955292174056742255666164036039139) (a := 2) (r := 64) (u := 728577045439732363543089486105014577924690891598467826153103578005059635637064) (v := 29)
      (by decide +kernel) certPrime109 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 3) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 263795137141972062662153089796643209248594977992548695676123709277694006006523 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime112 : Nat.Prime 6569219371254732517358520700675274065542933944782036355798878299758337821064139 := by
  refine prime_of_all_dvd_sub_one (F := 49027703522611453699234489659729618648820730962933) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (6569219371254732517358520700675274065542933944782036355798878299758337821064139 - 1) % 6569219371254732517358520700675274065542933944782036355798878299758337821064139 = 1 := evalModPow (d := 262) (by decide +kernel) (by decide +kernel)
  have factor0 : 511804017852681310526505413177 ^ 1 ∣ p-1 :=
    pocklington_step (n := 6569219371254732517358520700675274065542933944782036355798878299758337821064139) (a := 2) (r := 4333058935131626866590117711030894899000733202921320804562994190061724700296102) (u := 141192768209099500244848482330965482382014387910348721772378529279343104570729) (v := 93130789411825208945981392506798510690885345804752932667065424073370702731652)
      (by decide +kernel) certPrime97 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 164) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 511804017852681310526505413177 ∣ p-1 := factor0
  have factor1 : 95793901205214230429 ^ 1 ∣ p-1 :=
    pocklington_step (n := 6569219371254732517358520700675274065542933944782036355798878299758337821064139) (a := 2) (r := 4920389543668153839286335830761425773319162593363833952429438091070508362892908) (u := 6499634975880903115580113434460777825511134702888993262162802376784881256758488) (v := 4868270362978582010524195845332795112933897335775485970009266869284191706935285)
      (by decide +kernel) certPrime87 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 196) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 511804017852681310526505413177 95793901205214230429 := coprime_of_bezout (u := 15556610171192913059) (v := 83115266103715579588674991698) (by decide +kernel)
  have product1 : 49027703522611453699234489659729618648820730962933 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime113 : Nat.Prime 92795427326706862163193643806041725736672663017751811620361610403349054728021467 := by
  refine prime_of_all_dvd_sub_one (F := 2522512421313900716825536885489682816398657256409435781861122280937381761) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (92795427326706862163193643806041725736672663017751811620361610403349054728021467 - 1) % 92795427326706862163193643806041725736672663017751811620361610403349054728021467 = 1 := evalModPow (d := 266) (by decide +kernel) (by decide +kernel)
  have factor0 : 2522512421313900716825536885489682816398657256409435781861122280937381761 ^ 1 ∣ p-1 :=
    pocklington_step (n := 92795427326706862163193643806041725736672663017751811620361610403349054728021467) (a := 3) (r := 5857777727213679984637027153093120027266018947015109556174827655789799658006152) (u := 3619019373295407139066641399710424433477313965629846299125650070792171020219481) (v := 228453186649029836065319131937358422007370244916203338419828464377606816366890)
      (by decide +kernel) certPrime107 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 26) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 2522512421313900716825536885489682816398657256409435781861122280937381761 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime114 : Nat.Prime 4169018347391726478312667431146149278964795032194239586465459101424676070927092127 := by
  refine prime_of_all_dvd_sub_one (F := 1582770822851832375972918538779859255491569867955292174056742255666164036039139) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (4169018347391726478312667431146149278964795032194239586465459101424676070927092127 - 1) % 4169018347391726478312667431146149278964795032194239586465459101424676070927092127 = 1 := evalModPow (d := 272) (by decide +kernel) (by decide +kernel)
  have factor0 : 1582770822851832375972918538779859255491569867955292174056742255666164036039139 ^ 1 ∣ p-1 :=
    pocklington_step (n := 4169018347391726478312667431146149278964795032194239586465459101424676070927092127) (a := 2) (r := 3412812436338047594539080937965619824762051823540516614808543508678529229238573548) (u := 3866828561758746457418010753452480583186798810538840447606033715866428232357471002) (v := 3165435962404372444362321681555980510569899105936544172022369296774492503208761859)
      (by decide +kernel) certPrime111 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 12) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1582770822851832375972918538779859255491569867955292174056742255666164036039139 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime115 : Nat.Prime 2889240211072989375512673181459500295640951834328894128226139921032517282281006227428433 := by
  refine prime_of_all_dvd_sub_one (F := 293871382506952011533037035969518970427204683596378965535499016882750133696091) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (2889240211072989375512673181459500295640951834328894128226139921032517282281006227428433 - 1) % 2889240211072989375512673181459500295640951834328894128226139921032517282281006227428433 = 1 := evalModPow (d := 291) (by decide +kernel) (by decide +kernel)
  have factor0 : 293871382506952011533037035969518970427204683596378965535499016882750133696091 ^ 1 ∣ p-1 :=
    pocklington_step (n := 2889240211072989375512673181459500295640951834328894128226139921032517282281006227428433) (a := 3) (r := 198668085196032217249862218983938345455646333835723341699277048780004894641045136573954) (u := 2801019207092064737517714812268970945751456419919563470183959147177392915510904381132804) (v := 192601889014838660717582765452320561300328306650443245634011631919538682115488588072467)
      (by decide +kernel) certPrime110 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 34) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 293871382506952011533037035969518970427204683596378965535499016882750133696091 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime116 : Nat.Prime 56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923 := by
  refine prime_of_all_dvd_sub_one (F := 6569219371254732517358520700675274065542933944782036355798878299758337821064139) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923 - 1) % 56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923 = 1 := evalModPow (d := 355) (by decide +kernel) (by decide +kernel)
  have factor0 : 6569219371254732517358520700675274065542933944782036355798878299758337821064139 ^ 1 ∣ p-1 :=
    pocklington_step (n := 56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923) (a := 3) (r := 5465733634504192081504079559566732416310369235433477735619852796780500974361345055556852196144159724770205) (u := 38687452455137935999310954147980999015247977784599059980878813009060808530943905819147639944688173285487200) (v := 3750690981569607856270947896686469048672861561213554597327732015669420328919929116751882433965957941687613)
      (by decide +kernel) certPrime112 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 93) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 6569219371254732517358520700675274065542933944782036355798878299758337821064139 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime117 : Nat.Prime 2521728396569246669585858566409191283525103313309788586748690777871726193375821479130513040312634601011624191379636227 := by
  refine prime_of_all_dvd_sub_one (F := 104172271624747746548384503060864377451510556358244794631358260793846207851) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (2521728396569246669585858566409191283525103313309788586748690777871726193375821479130513040312634601011624191379636227 - 1) % 2521728396569246669585858566409191283525103313309788586748690777871726193375821479130513040312634601011624191379636227 = 1 := evalModPow (d := 391) (by decide +kernel) (by decide +kernel)
  have factor0 : 104172271624747746548384503060864377451510556358244794631358260793846207851 ^ 1 ∣ p-1 :=
    pocklington_step (n := 2521728396569246669585858566409191283525103313309788586748690777871726193375821479130513040312634601011624191379636227) (a := 2) (r := 861954409422957100324584869606236633138772568119659694684983528529106834277342106117988964611218260409904008409226754) (u := 1419503234799423177806693853204864128384151211660011445409259496359413373441186101753307982047196340825286635938434769) (v := 485201766411530118350011189492530464959749979160863413272844161285998689839054307814766229250236928002378116488294128)
      (by decide +kernel) certPrime108 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 145) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 104172271624747746548384503060864377451510556358244794631358260793846207851 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime118 : Nat.Prime 43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817 := by
  refine prime_of_all_dvd_sub_one (F := 4169018347391726478312667431146149278964795032194239586465459101424676070927092127) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817 - 1) % 43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817 = 1 := evalModPow (d := 454) (by decide +kernel) (by decide +kernel)
  have factor0 : 4169018347391726478312667431146149278964795032194239586465459101424676070927092127 ^ 1 ∣ p-1 :=
    pocklington_step (n := 43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817) (a := 3) (r := 1870332782038426811293124355621312769392908975661560220064429311491230633411037659362808709892045107300096879817915124105344431224700168) (u := 6781275061492639730815388289433164805094968192139769534708548495313097840679839276175942304736123136068827994628150468493568643104847187) (v := 289793484910353555318254867574049190441371345669956614356737092575978594566410867951566032841877580897926299929971324052000575023346884)
      (by decide +kernel) certPrime114 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 183) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 4169018347391726478312667431146149278964795032194239586465459101424676070927092127 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime119 : Nat.Prime 101745825697019260773923519755878567461315282017759829107608914364075275235254395622580447400994175578963163918967182013639660669771108475957692810857098847138903161308502419410142185759152435680068435915159402496058513611411689167650819 := by
  refine prime_of_all_dvd_sub_one (F := 4117119743557509665194328719648014246254816124563349631402755300175542248302634052048904569932711464447400061861787183985631766659931679526667) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (101745825697019260773923519755878567461315282017759829107608914364075275235254395622580447400994175578963163918967182013639660669771108475957692810857098847138903161308502419410142185759152435680068435915159402496058513611411689167650819 - 1) % 101745825697019260773923519755878567461315282017759829107608914364075275235254395622580447400994175578963163918967182013639660669771108475957692810857098847138903161308502419410142185759152435680068435915159402496058513611411689167650819 = 1 := evalModPow (d := 785) (by decide +kernel) (by decide +kernel)
  have factor0 : 92795427326706862163193643806041725736672663017751811620361610403349054728021467 ^ 1 ∣ p-1 :=
    pocklington_step (n := 101745825697019260773923519755878567461315282017759829107608914364075275235254395622580447400994175578963163918967182013639660669771108475957692810857098847138903161308502419410142185759152435680068435915159402496058513611411689167650819) (a := 2) (r := 56491261167300955508131541611088509982933977681477655445679435902249125301772307661963943007442266596732290744306964655826656591315333588505000568007075957033850825724526607247048790567406505610219758114955120679462259669325623925330695) (u := 95040333400223927825336820739932750504553236603064644747949181501427603798119778801935393201684332448896404942711735208989265359019476615626514712394651662304174656306466061037503797083347346928532409496733801020594119130976748972096780) (v := 52768241436529954093596346623633265803392605941588813871130299880295108780831531834252527592131867142236299656415170869865237411484385741876324943124025628771048336048902877520408321598849621806988955868006789529707094135666647674395501)
      (by decide +kernel) certPrime113 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 519) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 92795427326706862163193643806041725736672663017751811620361610403349054728021467 ∣ p-1 := factor0
  have factor1 : 44367700674110561467213850972770293767462491307345678065875601 ^ 1 ∣ p-1 :=
    pocklington_step (n := 101745825697019260773923519755878567461315282017759829107608914364075275235254395622580447400994175578963163918967182013639660669771108475957692810857098847138903161308502419410142185759152435680068435915159402496058513611411689167650819) (a := 2) (r := 23174260350401878906393410094908190858837120563648967331757200828144877951534088191529805869358666084039189585903195144421473024448704346583365076099285944510697927883097539929195628044980746716119565487080593256354367410767627144242750) (u := 48134040495252919877112031126433853838142868835662797409680229260582785621404283190345338471532261283604622435352510540406504928253066623201462250116717045882961465940604143249010411300881477199539350896687242045627045729586438333638826) (v := 10963307619866875000007916218306945373321802372989120689592135383849278501218586168909725151660080984934989308833848934490814512201584337027875573368181810562814196928500971147794120932903058256863591347657695743503081212515653150516267)
      (by decide +kernel) certPrime105 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 580) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 92795427326706862163193643806041725736672663017751811620361610403349054728021467 44367700674110561467213850972770293767462491307345678065875601 := coprime_of_bezout (u := 35872451374138204718250795124735904708035674601565555210111489) (v := 75027540394088720168652415683116206559275425121320122219665692159057730886287162) (by decide +kernel)
  have product1 : 4117119743557509665194328719648014246254816124563349631402755300175542248302634052048904569932711464447400061861787183985631766659931679526667 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime120 : Nat.Prime 13908976937465711096600078626398891812899776992581064189424841418012806069803436530898321493204542046513744141264739720678439654956272568290463281503027843811211021823392143699745652883624633068305241252378852532749105598230661075510635812896975954309914377965895883760737161220166774910038167424447676066270684312523561526010025345027 := by
  refine prime_of_all_dvd_sub_one (F := 126451876805119252959661548967232013601866431183534308908427174011662073024932261126233275630388431500884665768427172907593022873289431612806891303891687570778305960728323476541491713906981621716831593952842244282430058291761) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (13908976937465711096600078626398891812899776992581064189424841418012806069803436530898321493204542046513744141264739720678439654956272568290463281503027843811211021823392143699745652883624633068305241252378852532749105598230661075510635812896975954309914377965895883760737161220166774910038167424447676066270684312523561526010025345027 - 1) % 13908976937465711096600078626398891812899776992581064189424841418012806069803436530898321493204542046513744141264739720678439654956272568290463281503027843811211021823392143699745652883624633068305241252378852532749105598230661075510635812896975954309914377965895883760737161220166774910038167424447676066270684312523561526010025345027 = 1 := evalModPow (d := 1111) (by decide +kernel) (by decide +kernel)
  have factor0 : 43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817 ^ 1 ∣ p-1 :=
    pocklington_step (n := 13908976937465711096600078626398891812899776992581064189424841418012806069803436530898321493204542046513744141264739720678439654956272568290463281503027843811211021823392143699745652883624633068305241252378852532749105598230661075510635812896975954309914377965895883760737161220166774910038167424447676066270684312523561526010025345027) (a := 2) (r := 11151576495520225175866499632548209141437907054632446301303425327946656239581216045075592776883434224514527220029767837937505588135455221978326312484856284771981374426513575375625833120423487728038789576782093747126864269335870278898814480780134922840313852403862230365460453346371602760573885692052536377560380217731144678745537721671) (u := 7068177184731031908100198546289291826456079031624178829152442088964652246870977004408745375548763890744972785143759065703354458105194823254627403172643743830103374007036422311433278314054648486897783011829210932332886397008804971405790169357959161547017631998549809261368274637134204271069959998752772337957569247150250894115011399360) (v := 5666938619123237377453006942802281378199906479291381365441033355145014874133339010810454386094559372193491355878304753216447477262285671586841642285092521992377087981173658595131152898935197549972883515837132431233627239348015834510139513714707041986177390319416131158172102594835886091241974401484044912712826902022830800327842087637)
      (by decide +kernel) certPrime118 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 657) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817 ∣ p-1 := factor0
  have factor1 : 2889240211072989375512673181459500295640951834328894128226139921032517282281006227428433 ^ 1 ∣ p-1 :=
    pocklington_step (n := 13908976937465711096600078626398891812899776992581064189424841418012806069803436530898321493204542046513744141264739720678439654956272568290463281503027843811211021823392143699745652883624633068305241252378852532749105598230661075510635812896975954309914377965895883760737161220166774910038167424447676066270684312523561526010025345027) (a := 2) (r := 7430918623005182418515583027485739340355381694937419033250460074674749466846513029427788630510933488978536458873200777099964256314186141352335102313983482467714794239364801134037995970653246179854382379067630883161019559155418117140365942043254533674086466486981016982783470647104267827156393664716836665227546880402505310865124539698) (u := 1320295827828435410541449555668883820683828669845537772690591792975200283264737736249371157079272136337017513258215050908552188175818279274716365897093224953585425116766434484922810777552364331957108652146111843225608381685920529543223446808766690897501377651109636119903657399877398173709127400792213515317337609259512171031073202200) (v := 705372573338523527098734303233938604427768624610856594196269675670388287175137440423516680498493331115880301874635395846964900355317192346779829844256021441868181885805319109801956974852602897626584979812182881627431874700703754110334298844159159017981457990750394975927384127982334043017860655323713491486014581480554740493360406237)
      (by decide +kernel) certPrime115 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 820) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817 2889240211072989375512673181459500295640951834328894128226139921032517282281006227428433 := coprime_of_bezout (u := 2660264163979542514006227466875745985522712218641986157647109633295148897633196782936604) (v := 40297930419254076813276201561708055584614541370972611616689380983518492880239453307993341728632117797843806224074943112604868258427520299) (by decide +kernel)
  have product1 : 126451876805119252959661548967232013601866431183534308908427174011662073024932261126233275630388431500884665768427172907593022873289431612806891303891687570778305960728323476541491713906981621716831593952842244282430058291761 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime121 : Nat.Prime 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259 := by
  refine cubicPrime (F := 20444390074939191007840126502819109129308568651949006242183041913679097082356552590915976160922501586342997576410360803400290004476996345839416198629645026028372474471379646911873341282619801524257812853563474802) (S := 19027763696753342491613645119532955159090297323293832766699848681326428338928722994097776482797114201308337077760417805765522699475662280060031515451357249970448432978144040681662237948569203453937954625359531203) (P := 70320666129279363798834439620255268218903612873401537437030044542596585393342710609935915751603363671966850330382216695574632112398761798339737112346041609858764624598357189985955963) (t := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259 - 1) % 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259 = 1 := evalModPow (d := 2009) (by decide +kernel) (by decide +kernel)
  have factor0 : 56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 1441625551620946207457047248965470564389409402762599425351899271770152486754603572858292749407121294799521382886109218432483724841735885920951358771024074388875133195838728359133394904816598365487713957814579248102010938727242778940239768140272732049115017023904043303944787151704207238698653386395562539715004896670726405043813324961545705362881081240218020580890563808812339613362097391705622103753096981189750689463763295609245995676947875873602296241889696917032013083832737239149601214606532040530530249816043864749923789142830956448547370731158089349992504331483805366992267219257895847114418377784) (u := 20894149654554867941497326125550504800888459659703966097970092028120759756736666601015894183302634471538015356937106681711297368168485171009077596285583134356556800906351811431892683723626811323863147144470730381443650366524204592539608657308179498049666878587538194160623750372693796457132489610202256081004802907642174406083068641301950010498353652588746769487977290312887670569498142150752233942093429210608896532194821900913198063176326945603995410979461764852168550337761593364027957812534281022812862715597901282433970777304177816146722385920722086587462654750239068143077128143488422956377801572870) (v := 1024815956867009186935229203120017744836232750260080976914730176703489897481836640192175338003493279570083143387496164835586869427203095560347659558482503197534706283398077393483492060528814199542922667317741122058322458630238962224811625636495151140031031194920514057184085443510999651736600025256498634059321455110315422108197755803665720747396637259310015445845476651759025059372902565803142683335020355397949518735414576957882055238635971861276109970176323052636840712432776018598994798463127403506074330691965009394590772594493042356502338163565067563305831761311163432424658776575469249076569946051)
      (by decide +kernel) certPrime116 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 1654) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923 ∣ p-1 := factor0
  have factor1 : 20493495920905043950407650450918171260318303154708405513 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 8435892936387385179319295601882251813105136151422319521059317123109426183261715351528212396734815309247116230718475785277411449802991529425966912577832823498923356340632358444596595496884512550087830013484921554078832159027958823524074148566893340105104496429580549858459445737708769513591495662908655896163652580586219213100312254320393270627519767109889378719782650534773687170600683422352282634918296269596348348753120073071116748390371006048132327708496267100787110965866603156572759480030280786823689127865267082759785407102566324695435146972914063018219807828325271000001972757446067937091582982484) (u := 22757483286861533082765019282176132321777413081718744133238300862912288408386542906189767930627806977086918384614556102659731410509770413330993972024646603765004260848424014341330093632434456553067183528544179748887781163357411735686599038273099255112911115265451414001132513769090917704733324632730604303414249700088506752532015212670763268385748636606230947520006959159628003862383425242201522928041514151663128751188696245653396265583956410922043494101143281884688205771264649375197230416382666628929398701063293957518479379920931283822561446085441326279044830017047692068139317738055022356013711269915) (v := 6531666446618682449905741903201152709663969449098548961273846184869403937878327687999651927925404489058282654623046039781340531901977810066986392563175097384099940036736428519671533883302228024434350528168001882583045122914658046597735588950457022139788684107155297076404056552630561123986991545025757445454301187662660290561726827812841315468194273918083216176430716009049659667933462488647519504168552979254329509610667996971585040691459339634568406523150369536242767418963996159893433515525487959379858072985861914814122728888247359572171316319399284653954241223408041841617438562619990583486559697216)
      (by decide +kernel) certPrime104 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 1825) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923 20493495920905043950407650450918171260318303154708405513 := coprime_of_bezout (u := 1074359182072737949807042753) (v := 2955566679549013542297149911198397867886749769743320614609755429233124809255386) (by decide +kernel)
  have product1 : 1155376051142904261753892129723354230062378263993303232441221485043851055318416425942907969362355972577059823664520523378614464310612642696580239797827048176610499 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  have factor2 : 4340301546362831119363 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 17634439250482862941618659688439874220070103199513121254120781701904362095350875268997577054658529471582439405654112076360244020771209297087665815634057374727552989736563816433621309427125128260367394540621105354201108400246397906769471711980990196894803550981482943557673006551698126887012141781076510014981182456734382591167988305339440467743744618428843398412734389589309861857469190102355344029545280802780755046287427298236756075793914883422397320276668143799489089979810527818210419977714968983668814007229378570852706125106251239123647974890084877259321397885100239407688813376462139560936851396348) (u := 2955746628310978633977961578222175826613091866082665483031425851273666951906802745874299914960352158343044519182952331627535796629012638831611894922744119259192735677538699187222497883019053594695267884513812085947822077424497792417655014913635946275187428761379108692210640421500524147950624157974164000901721894618696614843786930151957579824822625928665044900862669417622270875758406688624329408078930723544823278969479522871487152375194987361796855238979407379950436445832520890643309353317072463586697691259338526381408966376925219027299947746685241037867243511383923125966887503183829808401083045242) (v := 1773362676994674362372229687254741970355443477195241456577889813513085047379442606828089701506334801988816891293304983893533574643733171141469549281376125806641769178432977168709514181470373592978523074956641204588005567407311470393548431035464717566210587401736432344090184291710133398835241676434808887780719983100097849665809094292274721869444845772067312613601855489161561697423933374512582398461710759714769848439599045474903904208269248345139087118035885350283132091509109309162019190300878821667495366781659320965930215875888464232109360612500572532942980816825932530226733462334711054848666753247)
      (by decide +kernel) certPrime90 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 1937) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop2 : Nat.Coprime 1155376051142904261753892129723354230062378263993303232441221485043851055318416425942907969362355972577059823664520523378614464310612642696580239797827048176610499 4340301546362831119363 := coprime_of_bezout (u := 623835163204443913852) (v := 166063163982520843637811695260930125629854005873366075783522876660135357695289547705571499826222319194993646861373185586280286820036746411063136923468409231234769) (by decide +kernel)
  have product2 : 5014680461406128820141789370922414748094860674463423884250041895826777179713719977333227833372585353233583283670608960564542880871463174044955022977459239819551578554529169467427992137 ∣ p-1 := cop2.mul_dvd_of_dvd_of_dvd product1 factor2
  have factor3 : 219256122131 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 6217680253633683185046488846187729112322229654351786987569528560018523323624800710154870783760065139566607189592064344347110784115154189281317105181488221737694999594778812229339821602130801220882511096436670599746385719425907478711105365755575347856509669868736577406022704922429385596033750133946963929507614317488225021502689189378342664841689967962545925516043380166229889699378780552243690508776380368097860570063569362065070321517279448253529846644126083046538402665649444985053318056586060815473303480744096227439305495736489121044336369794449683100245414700979871837336849617279588913177849278273) (u := 5347930048711328732858544336294954891441051379581518921011513220298037090308656584501050827493194456106856545949382362681451038191714373563197799689397440681576753435356238252522631211388748865108193825636254789949104127634847283638010375481030098630420662466296902351265303043766875781054980797977483456677379338568332838530013116142351813651108025664752066245939543951503469740293777611507519586648369510662349169735289635652800894394865765178390485559668176977121502580192664092011595837481735751778067008955974376681209099316077620417908668329097391419515444167368593243175765107492605238289261991765) (v := 1131313082381154384704292503053364277465739531004603093299921052702176876130761644977565850877000095293113321590943088736713383246945651449159128265906629137258593627464769265763495919286004649702462767184085497608018337649738910037763133772197656427586462746455677106621455618959121206059601048110843313514603865895884421309767397204242799814306667696943908524173244000970360059624236161069463624122931111844391331813027792861212244026541352385804800320418986541605361677575747332332697219031639638476142247514572418451737161410584581494351043169924559646248330980302772224857823585891237821006687784981)
      (by decide +kernel) certPrime73 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 1971) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop3 : Nat.Coprime 5014680461406128820141789370922414748094860674463423884250041895826777179713719977333227833372585353233583283670608960564542880871463174044955022977459239819551578554529169467427992137 219256122131 := coprime_of_bezout (u := 144295919526) (v := 3300240473446537611446363809521310715480956440379580381078004081186524773636511879111822160963447169874453211972797957708105658310617268297632755517107287012063885458715900508355351031) (by decide +kernel)
  have product3 : 1099499391694001612580927103047842628133722371613581500057549593253262636535435122966508753518388091835804312215243056232682376596540113401069567802347714345950019309205688023952388070438179683947 ∣ p-1 := cop3.mul_dvd_of_dvd_of_dvd product2 factor3
  have factor4 : 73215361 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 27669607196603404761161220830627702999434913457789490242259036833898899249665127280433174248159264865102606612222099902891735566560930812117463617618578415152976965267250289065588930231494968095157695184027390815846080182026834171971519998582248055783218677755205626475598662905289128366042679604228012526605516007239110354387481211705679241845134868068398859825189326307578019743911164967906757337276404329877845474621504386443927314768298998058347230197004104581466338523973129435816123238116530592502144469978164593838444658667064531405310763737837124014393178149465334162396411282905969685270223637804) (u := 25170812133607069553204325832702403854942695413433904916540724466231686874759881874095201462006496395003044403779706695876213099727816551195281222972525111910175389498375713340374409120020156912363119815356353896720895905536044659754329819241331581647383210185737542322050968110569011799147972931747911609728052577052807998118685520494374356572779854660285063102538936205527362746353749813395603568940048534258008412515162415392263911113867269800500192604461981450707948432462519710133593994147671768939316992014108206157590452834391608899178584020624101463993974958590295723011717703907720889150703758799) (v := 23695666499436272026969160156666336028733373025106627428505488126625606143199803275909954739882810583200256123443684333147181629884371870565026983345647879964223908504397463684798896987764068380992091246935735697621262029444652787488097591263175522039686036321507621028988504001979082346706407892201193100640752674385995771977670530301066207337000961724924262571937033369881535174920029413279913877172480754532496618167751362894642562758816916314789399052768387983219545123985835089163736134720502719074709128023122931379068318131757550859469436781838694153874415258781684554284553349308768185985318020844)
      (by decide +kernel) certPrime62 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 1982) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop4 : Nat.Coprime 1099499391694001612580927103047842628133722371613581500057549593253262636535435122966508753518388091835804312215243056232682376596540113401069567802347714345950019309205688023952388070438179683947 73215361 := coprime_of_bezout (u := 57842221) (v := 868635842739749731607037570700267214003514740185695563637804043490481818337620608246280106703907825732565721282274199635869328704154051425215639887343870530711601242222144354905350043251835582926) (by decide +kernel)
  have product4 : 80500244882156729599694719564331998289999239711464522029635014245440788361753671820072329298508804281859565444195730064819140200853635753640246192762864553363609551680465071927050739389224753743045509867 ∣ p-1 := cop4.mul_dvd_of_dvd_of_dvd product3 factor4
  have factor5 : 247531 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 8989751889918580198826813035728684300868329612776968802871439572003205339087059025955955167148998377674842093649859477785717369864938525692167832943019979120041367612930386632272877366510863346830297970670900156772559305927017778667164185443637363025800977853509683788000132232937633292173042924157947116825442241383364768966466466584745445071994564284921331597499475251664874951472825540644114049611078918056862405525358138606871759595495896093623384108475840054598261140886306941635441130108951916165259321333990287278715890840848752646690657122763087138198143564888777654830324884326896223446412853135) (u := 3543910548179129768668738585809776893984740984737455126992352890933816268618881419011709686506727994647787314208858450445029949228309498149509579871018557428540281665215919702240378849749664425588084026118272922500379740481499751624784933772836725933882855692278071860849879412822537826869367555051424341415626490132247976949128235748365163475944129681707487980530115796640000204676449406612131848273192913329036436419054925866189272619255657892440530516150803224411757820904444089651943652015618369500057879912651463348854793189457123120319495406157563068571596673103891367756283649650447478747081352084) (v := 1083924826926279640807944065684631359849148664253183355186994445008093170260145935948624445915170941440108668377474535520146533282746058446277973903019632142217768287277982699022546885486768941740760665852882435858168198589790462784271439300066792096859100312034222314157657919392948208247457541018734168286024373172907680746811112796461582725640643607326641712087572430544544938667003434563795606967333339838873584314747086947436035751876568980561567844092108915618457083070957982630207793128232020664324314190663454086418833140593437262227906576827200095982195230059982725595196167759594920570049924445)
      (by decide +kernel) certPrime42 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 1991) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop5 : Nat.Coprime 80500244882156729599694719564331998289999239711464522029635014245440788361753671820072329298508804281859565444195730064819140200853635753640246192762864553363609551680465071927050739389224753743045509867 247531 := coprime_of_bezout (u := 11368) (v := 3697018893877363651782320485140552724954496030961490425170547696822502563704811685205417662698603759028887452357955405088106078847918568774748692969075567272937585124705701256273811382722596363893578405) (by decide +kernel)
  have product5 : 19926306115925137434542033628478663868721801805018524602517584711188203783973248139294323743589182832692980093967213258674746593057501311734323780340784625758647635937017199719174796571754192518769798102888377 ∣ p-1 := cop5.mul_dvd_of_dvd_of_dvd product4 factor5
  have factor6 : 3 ^ 3 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 14696072899510457910180264975074329395485666586735298566113827031369808145822340017365241424851280254956108347379039523500123122699047108242251921358933160773008638610599971840088163730974725743542902654728126239332046779346737710585256579333179693308275839559444787047544912589519783891140629020412202497491365045448625012843100649255268154626934714949366316847707378478222727046036444549475137033395952237097577337268512772850252862011337719579576636258941036289288836002451594652415649991554593690959231470102917061332098505471546829652789586683833659452883926194167982591226046357086464963301731205121) (u := 24493454832517429850300441625123882325809444311225497610189711718949680243037233362275402374752133758260180578965065872500205204498411847070419868931555267955014397684333286400146939551624542905904837757880210398886744632244562850975427632221966155513793065932407978412574854315866306485234381700687004333926985558883813039819842265025736614202994397800987719079574436719872725066507006494199172233663887476976962370617679984693667147455809841719202255608765256768565790525115091157886430983862592865532300232248461506197891120832858996070019115039396065560616853308287986885587383703800964334126907785218) (v := 12246727416258714925150220812561941162904722155612748805094855859474840121518616681137701187376066879130090289482532936250102602249205923535209934465777633977507198842166643200073469775812271452952418878940105199443372316122281425487713816110983077756896532966203989206287427157933153242617190850343502095529585633690751790014917861846080936341176418531586696623094660336532954204178670367207665070441401898843620015099051646537147860906968680962417296480550602153831063101017642771779181742790350579738269095814397529219337111091312436931383250339278602305665242077196209039928147501071236585692333430101)
      (by decide +kernel) certPrime1 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 2007) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop6 : Nat.Coprime 19926306115925137434542033628478663868721801805018524602517584711188203783973248139294323743589182832692980093967213258674746593057501311734323780340784625758647635937017199719174796571754192518769798102888377 27 := coprime_of_bezout (u := 4) (v := 2952045350507427768080301278293135387958785452595336978150753290546400560588629353969529443494693752991552606513661223507369865638148342479159078569005129742021871990669214773211080973593213706484414533761241) (by decide +kernel)
  have product6 : 538010265129978710732634907968923924455488648735500164267974787202081502167277699760946741076907936482710462537114757984218158012552535416826742069201184895483486170299464392417719507437363198006784548777986179 ∣ p-1 := cop6.mul_dvd_of_dvd_of_dvd product5 factor6
  have factor7 : 19 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 13220594280759395902582527113687078220003989995821286510457923358722782529041733194329531760363735240257695322970134344071044039083002406994096095565862802801726857654889487825493102126653986362521705360865827985748463249626655545258521397519066373420674714560650677766231760966202963880018221039081717774599435830717754536101528950386358977096009874540035250958374308436005178279727773432031274534571486916610174673801349716133780582287046999557098904901356557406168923276752444989788473595746697343185161498022805981587760866073528500258923658836774095413904901484609037602951702810459970614652436230602) (u := 19330826068479991663206955143723850532183056699797988857406300245958492820983104565503648235680742529397556765389052128636878647609383477623053815865438946412880628210846920909397041685179407813775599896855331054060721237504029193585853760653972524818267021720671726528464612720799059032965546974783633062238712320124181812720869387712521798417314696845361117356798998422714070062368555649485793668538359858629944532177271236353327426116882603976807493769340487878399099087736874911260094883922198100530440950278955725997549879384203203697910951259237280386262279242309342184049419849721374898643138551128) (v := 8695010235415148326811817898461936758098235287356222018749670733413916954107129434380779994537969671148665931046740819073069803829472963052203828967347875442272931575632130715953744810416938412911249334887128146167620304998526354649065640012745398708460208934563390218211898553539071465972064628489655677701312946208903951421443661282305917352926556281155327915012667555429344393160526801751439330427498879139860756971965198447897476862170272633713882038627185313066811758289125479032696642764286577614529389278249197018373187274830464479234633836410130173728639646147145731472461943120423014451406293853)
      (by decide +kernel) certPrime3 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 2004) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop7 : Nat.Coprime 538010265129978710732634907968923924455488648735500164267974787202081502167277699760946741076907936482710462537114757984218158012552535416826742069201184895483486170299464392417719507437363198006784548777986179 19 := coprime_of_bezout (u := 12) (v := 339795956924197080462716783980373004919255988675052735327141970864472527684596441954282152259099749357501344760283005042664099797401601315890573938442853618200096528610188037316454425749913598741127083438728113) (by decide +kernel)
  have product7 : 10222195037469595503920063251409554564654284325974503121091520956839548541178276295457988080461250793171498788205180401700145002238498172919708099314822513014186237235689823455936670641309900762128906426781737401 ∣ p-1 := cop7.mul_dvd_of_dvd_of_dvd product6 factor7
  have factor8 : 2 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520258) (u := 14696072899510457910180264975074329395485666586735298566113827031369808145822340017365241424851280254956108347379039523500123122699047108242251921358933160773008638610599971840088163730974725743542902654728126239332046779346737710585256579333179693308275839559444787047544912589519783891140629020412202583212053620350010688717104574055412999539319651392054912347738448106306817040926244005345442289064602444671410741520258787821875717396461207456197233847539467765831034596299478021012490490523728714592688694474716929987628644661687302977141155300336976022455747686505323874664699578081559660947075760129) (v := 14696072899510457910180264975074329395485666586735298566113827031369808145822340017365241424851280254956108347379039523500123122699047108242251921358933160773008638610599971840088163730974725743542902654728126239332046779346737710585256579333179693308275839559444787047544912589519783891140629020412202583212053620350010688717104574055412999539319651392054912347738448106306817040926244005345442289064602444671410741520258787821875717396461207456197233847539467765831034596299478021012490490523728714592688694474716929987628644661687302977141155300336976022455747686505323874664699578081559660947075760128)
      (by decide +kernel) certPrime0 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 2008) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop8 : Nat.Coprime 10222195037469595503920063251409554564654284325974503121091520956839548541178276295457988080461250793171498788205180401700145002238498172919708099314822513014186237235689823455936670641309900762128906426781737401 2 := coprime_of_bezout (u := 1) (v := 5111097518734797751960031625704777282327142162987251560545760478419774270589138147728994040230625396585749394102590200850072501119249086459854049657411256507093118617844911727968335320654950381064453213390868700) (by decide +kernel)
  have product8 : 20444390074939191007840126502819109129308568651949006242183041913679097082356552590915976160922501586342997576410360803400290004476996345839416198629645026028372474471379646911873341282619801524257812853563474802 ∣ p-1 := cop8.mul_dvd_of_dvd_of_dvd product7 factor8
  exact product8

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249019 (totient recurrence and finite witness reflection).
private def eList : List ℕ := [228, 390, 784, 1110, 2008]
private def eVal (i : ℕ) := eList.getD i 0

private def SMALL_PRIMES : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
private lemma small_primes_prime : ∀ p ∈ SMALL_PRIMES, p.Prime := by
  intro p hp
  exact (List.all_eq_true.mp (show (SMALL_PRIMES.all (fun q => decide q.Prime)) = true by decide +kernel) p hp |> of_decide_eq_true)

private lemma prime_le_122_mem (p : ℕ) (hp : p.Prime) (hle : p ≤ 122) : p ∈ SMALL_PRIMES := by
  have h : ∀ x : Fin 123, x.val.Prime → x.val ∈ SMALL_PRIMES := by decide +kernel
  exact h ⟨p,by omega⟩ hp

private def phiChunks : Array ℕ := #[
  0x20007e037004803e80640290078036005002a0078028806e03c004003b8060027007402e004803a007001e00580390048038807001e006003780480300050024006c02d004802a006a0230068034803002d00600210066028004002a00640210050031803c03100540180060030004002f804801b005c028003c024005801e004802d003002c805801d005001e003802b005401b00400270030029805201400500288036021004001a004e027003001e003c018004802580280250048015004801c003001e00460170030022802c0220040012004201b00280208030015004001f8024019003c014003c01b8020018003a0120038016002401c0030012002801b002401a803400c00300198020019002800f002a0180020012002e00f002c0120018016002800e002a0100018014802800d8020013801800f002400a00240120018011801800b0020010801400c0020009001e00f001000e801c009001800a001200d0018008001400a801000b8016006001400a800c00a00100060012009000c006001000500100078008007000c004800c0050008005800a00300080048006004000800200060030004002800400180040018002001000200080010004000,
  0x6c008007f00fc04e00dc064009007d80fa05300c807c80a406900f003c00d807000a007a80a805100f007980a206000dc04200f006c008007780ee04e00c005a009c06900e804e00b8063009007480e803c00e0073807807300b004800e4072009004800e204b00e0064007807000c004a00de058009006e80c003f00a006d809006300d803800b406c009006b80a803c00d405a008c05000d004500d2069006006880b404500c0052008405700cc04400a0066008005a00a803600c805a008406400a003600c6063007804e00c404100a8058006006100c003f00c003c008005f80be03f009005e806c05400b803200a005d007804e009003c00b005b8078048009003700b4055806005980b203000b0046007405800a00360078057007005680ac02c00a8049806c04b0080038009c054006004200a603600a4052805004500a003600a203c006c04800840350080046006804f009c024009c04e006004d8078033007804c806003c0090032009603f0050042009402d009003a005404900900300070044006003c0078024008c046805c046006002d008a0450058032008802400800438048043008402c006c0340050041808202a006003600540400080,
  0xae017e060017c0a200fc0be012006e017a0bd00d8096015007d01700bb80c809f014007b017409400f00b9813806c01200b880f00a50160054016e0b700f00a8012007981200b580dc08c0168078015609900c00b38166077016407800c00a5016007501180b100e8096016005c01400a200d80af00f0074015c0a000e008a015a05a01580ac80b009c0150072012608800d80aa812c071010009000e00a9013805a01500a800c0096010806f014c09a00d806c0148060014a0a500a00a4811406c014008200d80a3014405a00f009100d80a1812005401080a080d40a00100069011807e00d007e013c069013809d8090090013805a013807d00c0084013606300f009a80cc09a00f0050013209900c008a00f0054012009780c806e012c06300fc09600a00958108063012806000b4094012006200e808700a80928124048012008200c007b00e0060011009000c006e00f005f00f008e809008e0118051011a07000b808c811805000c007e00b408b0114048011407500b007e00c805a0110088809006c010005a010e0870090069010c059010806a00b007800d805700d007e80a0078010603c010408280a808200c005600d807300a806601000510100,
  0x9601b00ff01000fe81fc0a801f80a801380fd01b80a801900fc01200ea01f608401f40e8014c0b401900a201f20f901480c601a40a501e00f780f00e701b008a01c00c401400f581ea0a201500dc01440f401e007801e60cf01440f2818009001b80f181080c001e009f01b00e881000cc01de08c01dc0be01380ee018009e01680d801380ec81a406c01d00dc01380eb017009c018c0ea01200a001d209b01d00bd00f00e801c009901ce0b400f00d201cc09901600e581200c301c807801c80cd01200e3812009601c40e2812c0b401c007e01900d000f00d201c008401800b201280cf01bc08701600bd01200dd81ba07401800dc80fc0dc014009201b60db0120096018c09001b00c600e00c3016808801b00ac01200d781ae07801500d680f00d601a806c01680d501180c6014008d01a00a5011409c01a408c01a40cb00c00d181a208701680a601140a8018008a01480cf01080ce815c06401980cd81100cd014006c01980bd01000a2016808701500ca80d80ca0190086016808401080b4019008401400b800d80c7018c068018c0b400f00a8013808301880c4810409c015007e01600af00c00b4018406c018009600fc0c1018008000f00c00100,
  0x13f81a413f02300a001f812901a012c01f80cf027810e01a40dc02700d20276120012013a82400d102700fa016810b02700cf01f4138018012602100a4026c118018c12001e00ae026a13501980d802680cc01e0133814013302640cc02640d2018013182280b401e011e015013002400a2025e12f019010201b80b40258118018c0f001f80c8025812c014010e02560a202100ee018c12a02500c601801180168128825009c02400ea018812701d00c3021c10901500e6024a0b0024812481200f902400c202080e8018012281ec0bd01c010e018010802200780240120018011f81b80bf01e010e017c0e401e00bd023a0f3012010802380bd02300e201440ff02340a801c011a01700e702320960230118814010501800ba01f811701680de022c09c02280fa012011502280b401d40c0016011381f80b701900ea016811202200900222111012011081b00a5020010f81680b4021c0ab021c0fd01200f601a40b302180d201640fc021009001a810b01600f001e008c01b0109815c10901a00b001fa0e101400d201e00a2020c10680f010602080ae020a0b401500de02080ad018010381580f001b008401cc1020150101819809302000ea01440c80200,
  0x13202b80d802fc17e818015902f80fe028812c01f817c82f80ea024013b01b816802f40c802f416001b017982580fb02a015401f40fc02e00f902ee15f0190176827c0f9028010801ec17502e80d2025017401e017382e60b4027017281b017202400e002e213b01e012202940f502c016f815015002dc0f302dc12401e010e02a00f3024016c81e615902400c002d616b01b816a82300c602d016981e011002ac0d80264145018016782ce0ef02cc0f001dc16602c80ea01e0165018016482940b402c016381d412602300d202c414401d011a02580ea02c0148017016002800c6028811801b014a02bc0e901e015d81d013b02b80b4028012901c013e02280e702b4144016811402b00e602b2159016012602700d802a00fa01c8157024c0e4022014d01b015582aa090025814201c415402000e1024013f01c010e02a40c80270120016813b02a00e002a010c018013802580de021013201bc11d02980b0026813b01b012e81b00dd029014b818010402940bd029414a014014982920db022810601b012c02800c602080f001b0146828c0a80288145816814501e00d8024414401b00d802860d70240142815014202100b4028210001a814082800b40200,
  0x12902c81bf02501be833c0c003781bd821c19802c012802f41bc024015e0376126037414a01d01a4030010e037216001f81a4037012502801b78248177036c0d8036c1b60240198025810403181b4824015c03600f603181b301c019e030c12002d015a02201b1036012002b01440240186035e0dc035c1ae81e01ae02a011d035a19001e0126035811d035019601b01ab02d011c035412c023018603180f302801a882341a803400e002941a7022818c02701190348168023015003480f0032c19a018018c03460fc034414a021c16502d011602981a102281a082a00d8030019f822817702900ea033c19e021014a033a0fc02b817a0190180033010e033611402201860334111028017201b019903300d802f4181020015c028810e02d0196821c12c02a010e032a19501b019483280d20320120021819302d010b0210192021019182d00d40320156021019002800f002e018f01b0118031c105031817a01a015303180fd02d013c01e018b82a00f0027018a820c17103100b4031214a0208188827010502a018781f813802c010402bc14d018018582d0102030813601b018403000e6025818301f812003040cc0300181820016b01e00f3030016c0200,
  0x1e40258198036015303fc1d402001fd83fa12003f816802a01dd03f015202a01fb02701fa83f410e037019802a01e3032015003f01f8024016803a812c03ec1f682101a403e814d03a019002981f482d013403201f382881f303e40d803e41f202901c2031812003481f0829418c03c014a03de1a701e01ee839c149036018602281ed038014403101bd02801a403d610403d41c202881d402a014603701cb028816003d010e03c01e781e01e703cc122033c18402881ce03ca143030019e02401bc03700fc03c61e302101e2830014103c01cc027c12c036014003a21c002001c2033013b03bc17e02301de03b80fc02f81c302701dc83b80fc03001ae02781db02d013b0360195027017a03b213b03481c201b01d803a01200370150027019203ac10e02e01d582701d503180fa03a81d402401d3828010803a41d2826c17403a012902f41d101e018603a0135038013802641b0039c13402d01c381e01cd83480f003981b0026418902c0132039619f024016e030c11403901c981e01b303900fc033416802401c7838e12f02401a802581ad03880dc038a17a02581c482d0129038019e01f8156032012c03401c201e0180034812b038016602101950300,
  0x1e3047e15c03701ef02fc23e03c0120043823d02f8222039014403c023b82f41c8047417c03cc23a0240222042014a047016802f4238046017a0388237028823683fc12c046821c02a01b00380177046821c02e0190039c17704642328258204046013e04621c002802308414171030022f82e822f03f0128045c1a402d02100378173045820802701b8045014403e822b02401da045417104501ba02d022903a814a030021c82c0227844e0fc03f022682dc20d032016e03a81fb02d01b6044815004401d402401ef044416c844418c024020a044216b036022082941d10400118043e20802d01f202d016804381ea02ac1b0043813203f421c02401f803d816703481ae02cc21a043016503481cb02c81f803f00f004202178240217035014a042c21602c016803c015f03c021482302140360162042619002b81e0042412c03401e602c01f803f41140384210028020f834814403c01b902881a4041815e041a1db01e020c841815c04101a202b818c041414002d020a02a02098378114041020882b4208030010e040e1ef02b019a03c015903601e602102050398138040815c02a0203840615603301ea024c1b8040011003a820102881b603201550400,
  0x1aa04fe27f03481b004fc18c046027d828027d03f01a704a41fc034027b84b014a03f027a833c26104f01380438250034827883701a404e020103481f404ec1960480276024023a04ea1a304801f6034421904e019503e824002d0252042c14c04e0271833c25803e815004e023503001f2049819e0420256029024904d819e04601a4031823a048019d03c025202b826b04d412c04d426a0330210036019b04d026883301c003c019a04ce247028026684cc14404c81ea033022b04c817a0348249030026384c6144045020a02d026203c0195047826102a01e604c019504801e0028820704bc19404bc1e0032025d8408192037024402d025c04b01080460237031825a83c016803f023e03201b004b018c04b02028280257843817004ac1de0288256042018e03b825503181c204a813804a025383182530300168046025202d01c204a215004a02508270231048018903a81a40310228049c18903a01f8030c24d0438138042421c02a024b839817a049424a82c018c049015e0492249024024883e416804801d20308247041014403a02200300216048a12c03d822602f420d038018204381ef03001ce0420180044024181e0241048018004801cc0300,
  0x23203182a005101d404602b10360258052814005782bc83a42bc03c01d105762bb03a01f804ec17a05702b982d02b905001d004a422c038025d04f81cb0450252039c2b60568168051029b02d028804501a405602b383981d405641cb056427102c029404981cb04e01f803602b0054018603e82af0390294055c168049827603902ad044019a0534210036022205561c705542aa82402aa04b01c2050821c038824605501c504002a7838421c048016804fc2a603802a5843817a05482a4832021c04e01a0048028802d02a284ec1a405401a403802a1054018c04302a0030029f84e016404b029e837823d042019e04c829d03782120474195053029b82c027004d017a04ec1e0036029984ba1bb03602988374298052015c052e237030025804101b9052829582f41fa05281b8052826d02801f805261b605241e0036c29204501b60418253036027604b012c0500276031828f04101b003c028e036020a051a18c051822e02a028c0510186051620802d0264051419803c0268036022204881580510288036028783601af050c252035c1cc0480168050a26802a028485081ad04201fe02d026705041ac040022503502580502144050024402d024c0400,
  0x2e204c81c205702fe836026405f81fe05fa2fd030025205641fd05f022803f82df05101f804b02fa03f02b205f215005f02c803a82f804801fa04ec2f7037025e05a01f805e828803202b805e81f8058022603602f385e61d404b02f283ec285054018c05502cb03e82f083f01d005c02d003e425805dc168057c2ee03202ed85da1e604f825603e42d005001f2042027603d82ca05d418c05d02be03482a304a01ef05d02ac03c01e005ce1ef05cc2e682d02e604e01ce05ca25003602e485c819e048029e03802e305c418804ec2e203c02a604881eb052827603d421c05801e605be2b002a02de85401b805b824a03cc27305b81e804902bc03c02db843816805402be03cc2b5048019e05b22d903cc20805641e504802bc03002d705ac1b005ac1ec03702d585aa1e3046029a03182d405a018005a628f03c026104401dd05582d1836024004c81d105142b503002cf859e198059c22603bc27005981a403c02a303b82b2059817c059026403a82cb03c01dc05942ca030023a05921da05282c882d021c05801b0058e23803a82c684981d9046029803482c5058814405102c403a029a04681b804b028003a823005801d6052021c02e02c085801d40500,
  0x22a067e21c045033e85dc21c052033d83a831b0678180067833c04202760528227067433a83f0294057022505e8339032033886001d406602920438318066c2240450294044030606181b006682b50444300050022205c8310036028a0664221066033183602bb05e81ef060428c04002ee057021f051032e843832e05a0168065a32d043832c84b020105402f8043824406541fa06542b5036030c06521ec0650286034830c0640219048032704302b2064c1a405a02da042c32504201f80648324042028206461b005a02be035032206402160558280042032086401e005002ac03c02f705c01a4063c2fd036031d8460213063831c84141f8063021205e831b03402a8054c210063027603f42eb05a01c204f031803c0317862e1a4054031683c02f404e01e6062a258041827605c420d06202ec02d02f7062420c052824004102a0062220a04e02f404143100540168061e2d003f02ee04e01bc05802f204102710578207053430c030030b861620705a021004082c106101e004d830903602ca061018c06002e6039829704b0204060c2d903f026a048020306082bc033030406001b90606268040030285ac1d403c030183cc2d0060019005b02910400,
  0x37f84a437f059025406fc2f404a025806fa252067837c830035d06f023006f629404382fa0660251058037984a037905e81d406f02d0048035a05781d406ec37684982c406e824e052837503a037486902490600258043837306e4212058037203f037186901cc06e032a04942f1050021006de36f049028805dc24906d836d836030206d81f206d82bc0480348066024604b036a841032406301d006d22eb0480368857024506c031603d8280063023706cc35783802df067821c06182b2048033905a02100568363044036286c416806c036184803610560240051036004802b2061823f06bc2a0037035e06b823d06ba27003c030c06b821c054032a04742df06b41c8064035a03c033c049823706b032e04742a806a01e60658307036031206ac21005a02aa047035506a823704b02d9046035386181c4063033403cc32105001fe06a2333046824006a01f8068034f838034f0528234069c2a4045031806301ce04e032a04642fd06901c205a034b046034a8540231069028803c02a0065820a06683480300347863022e068c25803f02cd068822e0528310043834485941bc05a0343845830005301d40684325045026806821f4054034083603400600,
  0x366070827f06602b804ec3be077827e05f8333046039c07781e007703bb83f03bb05f0252070c36104e02880772258077039603f036c060026d06b82f804f03b6876c21c05a038e04ec3b506c01b806543b404e037805e8276076432a04ec2f40690240070837b03603b0876027507402ee04802df06e027305403ae04e03ad86481f4075838e04383ac05c0216075633004e02ee075426d063033903e837b0750270075027c0480372074e24c05003a6842038407481ec074a3a504d82d005d023007403a384a42e405e8240074439303c03a1861820a07402e604d4381070026a04e039f04c834806c01b007382f704d039d05a0264070e39c03c02e20736267069039a83c02d0073026606c029404c83720624264058034e04c8397072c1a4067c396048039585b8263061836004502dc072021c072630f03c039286cc23c07202a003f0348066826005a0370048030c071e1e6071c38e84bc339048025e06a038d04b02d606b4204071038b8370357071421c05e82bc04b0389871223005a02b204a438807001e0067838703f035a0558258064038584b02640680258070833c03c0366060021c06902ce04ac38207001e60598360042034806541dc0600,
  0x1b007903ff04b03fe866028406c03de054c2f407f82a8075030c04003fb87f62a307f432a04803fa07f027e05a03a8054035d077421c07e03b805483cf054025807ec3f604e032a07ea24007e83f484383f406e0276066032805403a2078c2a00640360054039307e021807e03cc04803c605a027007503ee84b029407d829a07da3ed04203ec869026407d02d005343eb074023a06403b105303e987d221005a03e884d03e8064027607ce35705102e007cc25d07c839603603e507c829707c831c0520354070829706303b204803c0069020807c23b80528357063023707803df85282d007bc294069c3a003c03ba07ba29307382a005243bd06c0291061837f04503da87b420c07003d9851034b062025806f43b10500312069025207ac3d684103d607a81e0070830c05103d4875028d05403d385183d306e01f8072c2f405103d1858028b07a03d084382bc078028a079e3af03c0342079c28807982d00488390067828806103cc051035a07381b00794370050c3ca060028506783c904802ee06f028506e033303f03a8078c284078c30404203c5878a21c060038805042f4078020007303c304f83c284b028106c03c18500300074421c07003910400,
  0x402046043f087c252082030c05a041a07c82d305a043c85a043c087022007a839f055841a06c0288087043984c835c07e828a087040c048039c07e02cf07b035e059c3f906902cd06b840b059841408681e008603de059437006902cc072c432059035a07e02be07e039603c043008402ca085e358048042e885c2c906a03ca052833c085821c085842c058042b85a02c707803e8057c354078024c08524290460428885027606c03180588427084c288064038d05703fc0780234084842484b042406802be07983e7058029407e029007e8421845042107082c0084030c05003fc083e252069041e851041e078023006e43bb051041c86902940830384057832c08342bb076c41a03c036008322bb08303460570381082027606883f705703f6063021c08283f405003f005a02520828414054033e082627c06f03f004503b108202b508222a005683de0820288060040f843840f081c22807bc40e056037806682b20780348056433c06c02b207983e8042040a881424c073033a04e0409081028805704080540407880e1f4080c32a05583b406602ae07a83d3049833606e02ac0800403844036f075029a080433405103a206d82ab064040085543c00800,
  0x438078c26408fc47e857045906e028807bc47d05f839608f82fd078047b848042008702b208f430c05f047988882fa07204380510441078025808ee43005e83d207202f908e847585f033407982be08e847404804500888276084038e052844408e02d005a047105e847088e025808c036605e842f07102c008dc414051038a08da2f307f843604b03c908d02f10870384054046a86c02a8070046985dc46908d01f8087046805c040e06402eb073846685dc34008c82be08ca3c304b03fc08102ed08c034804f846308c42eb070045185003c008c2210082846085c446006002ea08be3de05d037a08bc27607e041804a043808b82e8069033c05a045b88402e706f037205cc45a08b021c082043804e045886e02e508a045785102f407d02e408ac456048042007682a008a837605c438408a027606e842f05a041408a42440750451852845106002df08723b10580372089e2df089c3e803f044e07e02a0089a37005b836008342d9064042a05b844b075024807ec41505a044986d821c0890424054036c08802d907503f0048041a07bc2d908882ee05b244508882b2063040004803de0828240088444285ac39c06c02d60882441052831807442d50800,
  0x32a07804bf0510498081c32909783ca06504830978276078045c06404920976240081048a064849506e0326091040b05a03c6097032109604b7842044708c032408dc3c006303a8096a323078049205a04b407e027c08f84b3064046806c02ac09603de06303a20960320080a4b005004af895e2d0087033005c04ae095831e07784ad05104ac895823008404ab86383ff077030f095446006303b607082f4095044a04e046509402a6094e3b80630438094c2f706004a585a048308c027809483f005a04a38708317094447e054036009402d0094243304e03f608c431509003b2062449f07502e2069049e062046e08a021c093849c862449c074029407e04780618370093431108703f004e0450084830f08703ac0540497892e30f073046e05e83840928270092a4020580494863030c092046e05783a8092429a09244650480491892230b07c832005a04900900306074839c0610432091c26c082048d851046b0740308088048c06002f408582b2091448a84b048a07b030608983a005e8488883424007004878608487087026407bc460060041a073830308403de060038408802d6090648303c045609042d9090034806003db09002d807304150600,
  0x4ff86a83f009fc25809fc4fe06904b606c030c09f84fc86303fc08c02d909f64fb05004fa89f435107e03fa069c483094835007f044106804f789ee2a0096042005284f607e034e09ea4f50678348098431809e047e04e04c8087034b09403f406904ce09e22d006e04f0869048c09c02a008044bf06904ee87d02d009d842f06583f0090033409d84da84804eb88e831809d43a8068c43509002f407d84c30688474086429409c04e786544e707d02ca09004b405a03a0094834208584e485304e409c034209c62d006784e2896034107d04e1854049b09c028808d44e006003de07c833f09304de86783e408402ee0958490052047a09242be09b03de06784db08c033c06904da06304d988e82940900426067444c07802f409484d705703de09ac2f409a84d584b041a09a830009a839c06604d3884032a06c0460066c4d209a022809a24d106604d0870030c078046e06683d4099c333091c3cc05004cd899a2e409983d60510484099033207a84cb066041a08ac28809904c985e8444069030209244a50600370098e2b8098c4a405104c608a032a08283d005a0480098832d07803c006544c308f0258098445105404c1879832a0980492065433c0900,
  0x41a0a7e37b09c05140590414096037e0a7a3f006f050a08f437d08404fc06784bf09902400a7451406f0539884837b08e8538865442c0a603300a6e46e05804ec09c037809a03c005e853509d8378078052206c04740a662bc097453286ec4e006c03720a624c806e84260a602940a40508057052f0a5c34808dc424060052d896032a082046e06e452c0a502c00a5650705e843807e83480a504d806e03840a5036f09b4528050052787e036f0a4c41a06d85260a482ee07804ab06d84e60a4828808a04da06d8523083036c094c46506c041a09d833009604fc04b04ec0a0030c09d841806304590a3c369082049206c051d07802b80a3851c06c051b88282e20a3451a86303840a3036608b84db05404c80a3033c0a2037806184b00a2c360082051605a04ec09902b40a284830660459078036209a051306c040e088836009104de05605110a202880a203c006c04ec0a1e30c06c050e86bc4dd0a18294094845306b850c873035d090050b85a04080a1435c09a04a405403de0a123570a1040606b4508084032007f84bf05a0506899c24c0a084da06b04e00800357089448d06a03a8096032c0a0444a05104c50a0035609103e805a04da09303540800,
  0x3aa08c851006305280a802ee0a2057d875043808c03a80ac455006c046209603a70a5054605005550af03180af2414074850a0af03a507804f607445400aec2e80aec450074057587e037b09d854605e845c0ae03a20ae657305a04aa0ae430c0a004560740571094839f08b05700700522097427009f056e872c54908a0360094856d07383e80ad839c0ad043805a05370a203870a6c45405a05280a2039b08a053206904980ac02d00ace4e7073056687503600ac8565872c3c00ac831209c456405805638a50396093044e072c53409c033e07e049b06c05608ac02dc0a8055f861855f07d033c0abc51d07203a80a503930ab84c805a04dd093036609d8448072055a8ab42f4088055986685590a682d008404ec06c0557888838f0aac41a071c4440aa838d0aaa52b048052e0aa8350096044207084380a1035a087055207104e609182940aa0550871455008002f40a9e54f070843e0870389090054d85a052809f837b0a9838407004600a9633c087054a85e854a0a902ac0a925490640486087038409c054786803f409003840a204c905a05458a8a30009d83d806905440a8038106904f007005428a842cc0a804800630541086032a0a804f50600,
  0x4c207984240b7c3a80ac05be05405bd8b7a3d20a8047e06e04e90b7039609285bb07985ba89cc2c00b704b007a05b9092032a0af05b807804920b6e3cf08705b685a05b60a803ce0af83e407985b48ad436609005b386785400b643080b645610798498082039c0ac85b0879448809003c90af05af06004f10b5c33c0b5848a06c05ad0b5837807b057c06e05ab8b562f40b544da078c5aa08c03c60a684b006304380b503c50b405a786004d70b4c3c30a3c42007805a5898439808805a4877457c0ab02580b4655f06c056a09003c0099057c07444800a283800ad44d1060052e0b3e3840b3c47e06605190b383b1089859d07784ce09c02fc0b3059b869059b07803bc0a8c59a07704380ac82f40b3051405f05400b20386099047407505700b2c3b9078046e07705950b282f40b2855c060059388e835c0b2452207683cc0a503b60b2259105a056408703b10b0042006c058f0b1c32a08e058e07504f10b1a2f4093058c87644a408c03b10a604bf069046a0b143840b1056205105890a203b00b103fc07404bc0a6836008d058686e058609602a00a00585075058488c03240b0058387584680a4032a087058205c05818b023ab0b0039c07505550a00,
  0x5ff8b883c8099052207085580ae03300bfa5fd06c05fc89903f90bf056e07f841a0bf43a80bf45fa06005be09483fb0ac84c607f45f80be036008a05c807f05be0b7c2d00a2059807e05f509603ba0be84a407e04780ac83f60be45f285405f20be03f60b204c007504920be03f509005ef87e85c709d832a0bdc5ee06e057609783300b405ec87e04bc0bd03c60a204ec06405c40ae03f00bd040807e05e90b003f008985a106c05e78bce2d00bcc5e6875050d09603840bca5e507d84600a143ed0a805b206305e30aa03480b2c4b007d058e0bc23e707e056a07405550b803200b4050707c85de89603e90bb85dd85a04b00af839c0bb858006405040bb63e70bb4438079856409f03e609585b007c85d88b402880a005a007c85d708403e409d85a907b04a60b283840ba84fe06305a90ba03600af84a806905ac0a8c3e109405aa07bc4a40ba03180ab05d0078054607803de0b9c57c07bc4600b9834e0b9a55805a05cc8b983dd09c04a207385700b943db094048306c05c98b9230c0b905c8867859109003da0a785a007003a80b8c3cc0b88580062057309d837a0b8849c07805c38a98348091056807ac5c20a5030c09d859b07a859408703840b00,
  0x41d0ab063f07804fe0bdc4290b804ce069063d0c784280bf44fc06c05be0c7642608c063a884c5550c703200c7263908285ee07e03c00c6063788484a40bd03840c6c63606806358aa03cc0a984b008406340c603f009d854f07e85a00bac33c0b4063187085d009e04200c6063007804380c5e41f0c5c5b2069062e0a803cc0c5a44c078062c8bd037209c0604079862b0c543480960601083062989d841a0b884e008344800c403b60bb062705a06268bdc4190c484ea08304ec0a5041409005cd08206238a803440c445fa082859109c03180bd062108284e20c403c00a8061f85a061f0c3c4140b4042c07e061d8bb841309c058c06f061c0b0033c0bc857c08204da09c44110af0619881c4e00a684100c3060486005b80c2e32a0c2c498081c5cd0b403de0840615081059a0b043340c2052b078061309b040b0c2461206c04600b283cc0c2061086305310c0040a0b98480073060e8a5c3a8096060d881060d0c182b80b6457d07e05dc09a840709005c2080c4d40c104020af052b06605d60c103d40c0043806e46070c0c37009a05cd08005280c0a3300b5860487505dc07804020c065d707984ce0b4036c0c0060186404ec0b603ff0a444cc0800,
  0x4ba08a867f0cfc453087065408a05d80cfa3740bb8510087063c0a404520cf667b075052e0c6c3de0cf061e060058b0cf04390cf0514084064209d844f0a50676889c5f40ce82f40cea61007e05dc0a5044d0ae067388945280bd041a0ce452806406718ce244a0c0052607506150cc03f60a485d708705820c6036c0cd862e089066d08a03f00a5066c088051e0c183a80c3066a86c066a0cd03de0ad44b008886688c004458a0057c088863f0b903180c4066606c06658a284140cc866488843c00cc04410cc662706c05e20aec4410bd051a07bc6330c083a20a3066008006360bb83480ae05c8087c65e0a204100cba52b08705160cb83e40b405f805a060f0cb44380cb451408705700cb23d4096063008046300a803600be0627087065689103960ca85d607e85100ca84380ad465406c05460c303f00ca443807b06520ca04350a1865106906120c3035c0c8060408644ec09004340c9c5b9086050a0ac842f0c9864c869064c0b403960b6850808585e80c943f0084061c07e06180c902d00c90561084061e0a0842f0c8c64686c05000b4042e0af864506a05550c883de0c8050208585960ab042c0a0054008406120c822d00c805e8078060c0a00,
  0x6bf8ac83c60c306be88fc5640d784140a8069306e06bc8d783de0d7049808f46900d7447c09c06a587806900c303600d706b888705c10a8047a0ca85ee08e84e20b7c4440d686b587206b50c803cc0d6855c07806b38cf0477093065888dc6b20d603900cb852808e85a00aa04740d4067c07985340cb04740c1c6ae06c05b80c484440d5855608406ac0b403de0aa86ab08e06aa8d542d00d506a988dc64b09604700b6464008c05080d4e46e0c305a907106090c6046e0cd055007986a48c8446d0a0061e07f85af0d443840ccc6a208d06a189004380d4060407e04fc0d003600d3e69f070069e8d3c4650a5054608d06180d384380a905a908a06720c603200c6069a873869a09c04650ca865808c84800bf44650d2066607086300b404080d2c4ec08c05fa0d2a3ba0a8064608c46940d203800a2069307806660a804610cb0573082853c0cd04530d20564060068f8d1e45f0c604e008b85940d1845e096068d07e06300b343780d1068b88b868b0a503480c4065408704c80d124200b2868886f06880b404590d0e47408b06540c004100a6068587505eb0d083700c9468408a059409a03cc0d0465807d04ec0a804560d0268106c06808d003b40c00,
  0x4aa0dfe59809485e80dfc3840b206fd89506900df83a80bd06a909406fb89604a70df45fa09485940cf04a60df26c0060063b0d744380de059208c05f70dec4a40a506f608706f58be83840cc068809446f40b003f00de664f094058e0de44a10bd066607506f10de04620b4049809006ef8d6849b0af06ae07506bd0dd83480dda6b809305ee0b104500dd068a09385100a5049b0dd46c007406e98dd23f00d2058209246450c0049a09606e708706ae0dcc3a80dc85e808486930b004380dc86e407e05200dc64970d20640073057c0dc046e0ca858009286e08bc44950a006df884069f0dbc3180dbc65409206b40a2041a0bb86dc89245780db04920db657006c06da8c084910db052807c86d90db04380af06a509004ec0d203a40cc06a609186d6096048e0daa6d508205760c903cc0c606d387406900da44400bac4ec09006d18da242c0ae05d609146d00d803840c5866f07b06ce8a0044c0c606cd88dc4a40d9841a0d5e6cc07006cb8b7c4860cf04f808706600c303de0ac86c909006c88ce439c0b4069a08406270ad04800d8c5cd08805100d8a4830d8868205a06180d804820d86564090056a0d844800ac05a009006c10a203980d806810900,
  0x6ae09a870809c04d40e7c73e09905ca0d204200d8073c86c06f90e704d10bdc5c809a06900e744d10b4062709906a80e1c3800e7073807806d20b884ce0e6c70c099c4ec0d2048e0e6a67207807020b404cd0e605aa09987080d803cc0a5073209907020dc83d40c486f609906c00b004560d3862709905be0e5c46e0e5872d869072d0cf84920e5854009006240e564c70b706f4098c6040c303cc0d8072908a07288b704140e406b808705b40e4c4c40c3c72607806960e4a4bf0d9843808f06f90e404c20a8072307e07228d203cc0cd06f609806120b404bf0dc072009005b20c303c00e3c6ca07986e40e3840e0e3a564097871c8ce44bc09006d609786b70d403c00e3461509606720b584bb0d6866608105ac0e204b60e2e6e806e05a00d5c4880e285aa08707150bd04b80af066d09607138e263180e2471288c06840b4046e0ac871109485a60e204b50e0060c078070f0cf04380e1c55007e06cc0d6847c0ab070c89606090c803600e1670b096070a89904a40d0070989605140e104050cf06a507806b40d984af0c0059e08707060d204500b3857c09587048e083bc0e0065e07986cf0b304ac0d8070208404b00d204aa0ca86d607706d50c00,
  0x66c0d984fe0e105fa09fc77e0cc04fe0ae077d09d86400ef83600ef075009f87470bf04a40ccc65408c05fa0e704fb0ef066607807780ee04fa0eee56407e07768eec4f50be077589486630e183f80d8470009c06de0a204f70ee472a09605dc0ee03de0e5877107e07080db04f50c005f209b47170d704c20be065d09e076d8eda3a80ed876c88706bd0b404a00e3873f09d84ec0ed44f10d8076986e07690ca84ec0ed05a009c07678de04020bd061809d87660ec83e80ca876509d87380bd04c20d205ee09005800e104ec0dec76206c07618ec24740ec05e609d45c40e804e90bb875f090075e8b7c3ec0dc06f609cc75d0a804320eb875c09c05500eb64bf0c906e807d075a0eb04800e384ec08707588eb04a40b8072c08587570eac3e40cc06a909c05e80bb84e30ea875489b457c0c604b00ce46c007d07528dec3f00ea05da09c07230ea046a09f0750090074f8dc83e40e9c642093074e0a004da0e9a74d08405280e104ac0e9070807b05a00e944920e945d409b06d80b404da0ba074888c07480e803480e8e70009487468b904740bd069a09005d00e884d70e4c639078070e0e864a40c305ce08287420e804d60b9863009a86360e043840e00,
  0x3f40f7e7bf0a505fa0b405280f787bd8a5062c0d384da0e807a607807bb8ee83f00f7462e0a4c7800e705220a807030a487b88ef43c00d8069c0a447b70c305240dfc78408a062a0f6a5220f6871a08306510e004a60f665c40a207b28d2c4ec0c407b189607b10de83840ec47b00a007380c484ec0d207ae89485280f5851e0f5a69308207620f585100f5062207807ab0e1051c0c307750a2061e0f524140ea06720a347a80a804a40f4e7300a3061e0f4c45c0dc076c07e07a50e585180bd06180a207a38f464920b0068a0a2c7a20f404100f4270808707740af04c80f007620a285340f3c4c80ebc75407806ea0d084d00f386160a2079c0f304440b4079b09107020e404080cf07620a207530c205100f305dc0a2060e0d6850f0e7072c06c07200f2850d0dc06100a1867e0f284a40c007938a147930cf03980f2479209007380bb84380de07620a1460c0dc04d00ccc78f07e07620ea05090f184800a106540f185070c1075d084078b8f163fc0f1478a88706750c004ce0e207890a086060bd05040f006d608006f00e6044a0f0c5ac09f07858f0a4b009607848a0474d0d803cc0f066660a007828c004880e8878188705b00e004980e447800800,
  0x7ff86c078f0f205540ffc66409606cf0ffa5460cc07fc8a106c00d804380f7873f0a987fa8bd048c0ff07f98aa06040ea054f0c307f808007bc0fee54f0fec5700a8c7ad0fe84380ca87a809007f48fe84380fe077809f86cf0b4054c0ea07c50a8065a0d7454b0ee87ba08707350fc046e0ee05dc0a907ee8f3c5490a8079009607ed0fd84380fd865409c07eb8ca84e00fd471709006540fd05100fd27e908706300fd05450dc065209d87e70cc04ec0ca07e60a807e58e883480f187b40a807e40c805420d807a80a805a00e4c4a40fc06c008607e10fc05400f3064c09007260f1853f0b407de89c06bd0ea042c0fba7dd09607b00a5053d0fb073e0a686480fb447a0fb469008407d98fb24da0d20646099078c0fa053a0b406540a6877a0fac4240e807a808e87380c804bf0ec47d40a605580fa65370fa47d288407d20b404e00fa264009a079e0fa046e0c8076209d87170f9c3c00d5c7ce0a2079e0b805330f986a5097463c0f905310e5876f06c079e0f945310f905780a5c6300f905300c7072c0a407800d504140e107c68a5c7590c6046e0ec879809005e80f004b00d207c388207c30f8452b0ee054c0a507020d5c52b0c6074808dc7c00f00,
  0x83f8ff0464107c83e89487dd0d20540107a6cc0a205a0107857c0f0083b88c083b0dc85620eec6900a2083990724b00d208388a507c510603c00e107ff0af07920cb057910687080aec6680ed857810687e907807f20d8057310646300aec65410605760d188310ae08308e043f0104080209d87700d1046e0fdc82e0ae06720fd85730c6076c087082c10505720fd05940a0082a8fc05700b4078609487f8105045810508280a806fc0cf84ba104c7a809f06840de05610fc07b308a07da0ec44a410406820ad4780104456c0a808220ad07620f7843810406900a207ec0c00536103e81f087067e103c510103881d88a06f30f784ec10385dc0ac07590de05670cd07e00ac881a0f003a80d208190ac88188cf05610d808178ac86780f304e20fa06660840798102a528102867209308140e605610ce881309c06ea10243f010208118a207530ae056010207b10a805e8101e492101c7ce07d07e0101855e0ca86000ab080c8ed05280cc06360ab880b0f504380f4c80a09308098cd84ec0dc07980ab0564100055a100e80708808068dbc4ce0ea06180a687cb10084200cd08040a207b60e884440db07620aac7d10c8055510026db0aa85c80f005551000,
  0x5a9100869008c087e90fc53410f8678094887d10405a80c3087c0b406c010684800f908040b4c87a0b4051e10f28790b406c210f04c210e073808808770f505970e7c6c40ab087590685a30d8073e0a207ad10e048010e67f009908340d705730fd08718a2851010e056a1030870090083a0e7059f0fc06180b3c8400f604c80d7886d0b3886c8fe444c0d2086b8b348280d704e0102c7350b306ba10504ec10d083a078086810c05460f786b80b287320dc05640d208658b308650e5847410c87bc0b207850d684c80fc08160af86400fc05960e5886107807fe10c059410805be0b2885f10bc5940d6070809007b610ba47410b885c8b247290d4058e0f2881f0a506580cf059110b07d8087082b10b043810b06ac0b0085790ae5100b408568b1c8560f004700fa06b40af87e00d5058d0f0085389305dc10a458b10a485208c072010a253010a061809d88500d8058a0c6081f0b10816109c3cc109878a0a2084d0c805880e347fc0ae06a20ff05340f0071a08d07a4109052810926a009607c810905000d008160af870e0f304600f9c8040b0080a0a505820fc08448a4069c0fd0438108684308a078010845810e106300b00813108057c0c306900a00,
  0x7f80ba87ec117c4a40f7877d0ba08bd8de857c117885609d86fc0fc054610608bb094077a10e05cd11706fa0ba08b90d205580cf08b80b40888116e3c010808b68b9c7e90de05cd0dc88700b986f611685cd11606f6087087f10405cc10e066009c085e116256a0dc07e40b9470811404a0115e8af0a208280bd05c90fa08ad8b906f011584da115887d09007fe108053c0ed06d60a8083111505c60dd87620b888a88e1049811408a789d88a70dd05c410bc8200b40528105054c114886e09108a40ea05c111466900a5085e11444ec0c008a18b7c8a110e44380ec47bc0b0089f8dc85b2113c6c00b7c6e011385600fa089d07e089c91385bd0fc06900a8075f11345280dc08350b708998d8049410688988b647ec0c804e610a881f0b706de112c5b80ea086209207300fd857810545dc0b4089391265b70db08928870861112043810908430a8074d0db057c11007c60b646d80ea056a0fc088e090081610684da0f786600b6488c11105b20bb87e00b6488a911441011107500ac88890c605af100088809006d20f78578105088689006e411085ae110a6cc0b587080e705100d808838b5881f11043d811048820a508340c605ab0e888808b546cc1000,
  0x6c010e05c40f188ca09908fe11f854611fa6240ae08fc91645fd0dc08fb8a208700f784c811f48a40bf07080e585fa11f08f88bf467c0f005fa11ee8f709008c410804a410e07260ac88f511e85f70c308bc0be08c411e645011106900be88f20e405be10e08f10a2072611045e80f008ef89607a711dc5f410c06cc0bd08ac0f485640e407980be48ec11d03f011d68eb0be08820cd05900f308e98af870811d05f011d07a1090081611405ee111071e09d883410805ee0e388e50a5079e11104bc11c08e38b408670b405e811c48110bd06a011c251011c08e089608ac11805700d986b40bd088e10bc5e80e207980b0088811b844c105089d0a208a00e285e711b48da8bcc5e80ff057c10d878009608d88f245e511a07120bc480710e050a0e108d60a808a611aa4a40d808d48aa08d40e0059611a678f0bb867811a45e111a080207e08d110e057011a06ae0b8078c10385a00c8087a0bac89d0e704b0119a8cd0bb88cc8d0043811908cb8af870811945dc0f0c8ca09608c98ff05db10206000bb47e811805b20d2089809f0762118c4ac11888160bac7830e005a011468890a006fe0f005d611848c288408c210504ec11826540b888c091805940c00,
  0x4b00ec88b00c4893e927c4ec0ea093d8b8893d0d2062712787e00c4070811b85d81140882087086112705ee12727600c4876212706240e809378a509370fc048011e09360c309358dc0540126885c0c4469010e061e0fc093309c093291405e810906480c3c93110e06200eb09180a808c4125e438125c92e8c3c7500e605a011b892d0bd07560e105dc125092b89c08e8125453410087540b0085212525e40c608f80c3092812404e211b872c0af09268ea061512487e00a68750124861811947bc09007cb1246617124474e0c2c8e50f906150c809210b4086a1240420120091f8c1891f0e905820e7091e0c2074a10c85a0123876209b089d104061212367440a2091a91ac5940e809198c2071711004a412308e50c009178bd05cc10b08d40ac8744122852e122a8e30960888122860c0f606180c1891311305b20e807c50bd08ca12224d4106891089009100e00609121e90f0c10618121c57810e08dc09907bc0f7860811806c00c008d6106852b0e708ce0c0c90a10804d00f7888b0c007ee0e1060511007bc0b5870e120c57c120c9060780905915860312087360b647b912005a00d2082f0c009028f6c4b012008980b609010e60522105484c0c00,
  0x94c0ca87940f0056a12fc97e0a2097d926061810387380ca489d12f05c40f287980ca08e8120c50c12f092409d89480f0061811709780c80678124864b12ec8980900976102064e12286f00c9090612545640dc09738c9897312204ec102c8e00b408ee0f185b412e08160c8478c12c064a12de96f08408b2111c5e8118078a0c9080a11b86480f0096c0c6088e0ea050412d496a8c8c9150f0051012488fb0b4073012d057c0fc096789f096711f064412cc5dc0c8096591a06420d809648ab092d12c05000f789630c6080a0e8864112c08a60c8070010145a012c09600a0090612be55812bc7080b4092410e05ee0cc091b0b8095c92b84ec12b07ce0c787bc0ef05fa12b49240a2077612b263b12b08c808c0801108063912ae7780c709240ffc6390ee08610c3c8d312a83f011809100c609538ed86360e109528bd070c12a0636112878c09c0950919455012807720a9894f129c6300ee08940c607f810e04ec129891c0bdc94c0c005d612968f70b406b8120c546118094989e090012906300fc076c0b407e0128e62f0e1077a0c5c94612884ec11f886b0a809448d8062d128090a0b4065412845e810cc8c109c09418fd85b211887620c549401200,
  0x98a0f7867e0f909280cfc8d91260438137a9bd0cf08d60f9067d10809bb8bb87c812b065412408550a4094811e867b12487080af896c13606360f789b70cf080a136c480118097e0cf09b50d20678136892d0c607c213664ec11d09b28a509b2120067510987bc0ce89b091306750f007980bd096f1290528135c93d0ae08200f7866f13589ac8bd069c135067213569ab0960924106867113507ba0c008e8135057c0e708340cc09a7934e52410809a68ca89600d8063011807b00cd879e134866c13409a388a096f134452813447b40cc0840134260c0e009a08c309a00f0051011b89670cd099e8f5056a133895a0ccc6f412386000f308dc0a0099b933666613346900b9099a13306200f589990a20942121051413208160cc87bc0f50663132c9960cc0708106866311589948a20900132057613267500bd099291105cd0d2094c0c08960124851812948310c0098f8dc05dc131c98e8ae072c131865d129098d0a20762131865d11406e00ca8930105065c0f4098a0b40989920043813108ca0cb49450f0065a0f008a70ca879e130c65911e081f09609851308603114479c0a8098393065f00f309828ca8774130048812489810ca89360cf05ee1200,
  0x6aa13fe9a00d507900fc06a513f893609609c013f85b213f87f80d209fb92d86a70d809100c3096013f054c13f288b0c609f88ff066811809be0b6475013ec64213ec9dd0a0081613ea5fa13e87f60d449f40fc06660fe897f0d389ba120c48012909580d409f10fe05e811049f00d0070813de69f13dc8820a809ee12c069e10807740a509ec93d869c0fc09eb8d3887f13d454813d48340cf09e98d2063013089b40c607ec13c056a11f89e709c09e6932065410e07ea0d2c9e512805fa0fd08790d20870133854613c49a60b409840dc069613c29ab0d20660123069513809df8a808f7100869312fc78c0d209dd93ba5100fa09dc8b4096913b054010bc9db0cb09da8fc061e120079e0cd07e013b0690136a94009009d793ae68f11d07080c6086d13a868a0ea09d50d189d490d44b012009760bd09d30fb059a130c9a00d107da11d068a10c88e50a5090c1380620139e6900ca88cf139c6890fa09cd8b289cd120053412d09990b408640e80687129097e0d087d010b060013928e30a60984139057c13807d20d08870138c64a0b409c60cf09c5938a4d012c085e0d049900fa05dc13869000a807ce126c68113809900a2085b11a868013807cc0c00,
  0x8320c308c713b064810609a00c60a3d9164570147894c0da49f910405d61248a3b0d8082a14746d10f009ea0ae095a14706cf14706300d80a37946e62c1050a368b88a361468500146aa350c608be0e106a514609d80d9882811706af136c9f40a8087013205be14608260cf0a3014406540de0a2f0c30a2e92c056414588b80d809901040672145893d0b4082213b063013209ca0ad08b514506c6120c8200cc09f611646c50f00a278d889d81340438144c9990d80a2590386c311108a00d807bc12206c213788af0ac09f014446c014408020a2089814406c00f00a200d808ac13b0564143c9d80c309540d806bd143aa1d0d787981374540143092e0a509e712906bc114c8140d70a1994326b70e6089d0d74a1812004e0142ea170b40a16902061814289a00d706cc13406541290a140a809780f78654142480e0d5ca1214205be10189240d6892414205581080a0f8c80a0f0ff06b412fc89d0b407a8141a67813389c40930a0c14106a513686e00d607e0138065c100097e0d5c9c311285501234a080d40a078ea05b212c0a068cb0804140860e11289ab0a20a04931462414006d80d58a0312206300fa09b40b40a0193685541260a008d507621000,
  0x9ae10686ff14fc9880dec72c13806fe1450a030b20a7c90506fc12c07e00df8a7b14f45e80fc0a7a0de09d814284b011e8a788df4a4110806f613f08f70cf085e12fc6f91320a758900a7514e86ba145085c0de081614e669010909a20dec9e111d052814e29900ca8a7090b05f414c0a6f8cc085814dc6f311b89790b00a3213b06f313807080de099c13406f20f00a270bd0a6a94d457c13b0a698de08eb0f005a01488a680d8085211d06b414cca668af09ed12e857c14ca8500dd8a0213806ed0d80a638dc896f14c4588132089d0dd0a6190986ea14c0a608a507d014806ea14208dc0ae087014bc6e914b87800d20a5d11b86db1090a428c00a5b94b64b012c09e20ca8a5a10406e611b8a590dc879814b063614a08400b00a5714ac6e4141c7e00bd09c610e06e30fd0a1e0d208d914a05641360a200dc09150e1065414a0a518dbc84013685e214a0a150a00a4f949e6300fc083e0dbca1414986de10687f80db0a0e1498510149097e0bb8a170f006db12aca000db06e413986db1490a488a20a48114060413688340db09a8148c5d61060a0e0db097812985781194a440d809cc106869013b083a0cc076c12c06d213f0a410960a4093b06d51400,
  0x729157e8340c30abe957c6c00fa0a180cf093315785b81474abc0e40a560ea065414a0aba8e4c7ec157061e1320a830b40ab89374725126088e0d98ab713b06b4112092d0e409ba156a5401568a200bd0a8011006901566ab30cd0750156472014d0a6c0b40ab110806e013b07bc0d80a50155e6181110aae8e3caae15585b210689840e38a08111071d155091b0e347bc155467214aca710900a6e14b871a15508280d4092112c071a1108aa70e109d210e05ac1420aa58d689ab10e060c1548a000e2088213987171230aa28a50aa215406ae15427440e28aa0954065410009060bd0a68153c578153ca690e1091810f871310e0a9c8e2482012006901536a9b0b40a9a94a056413f07c80deca9915307100e10a050e00a9791805a0152c9120cf0a4410e070e152aa950bd07a815286b41520a938ab07e0152470815248700c80a5c121870b10e0a320e10a2c13804c8151e9970d009fc0fd07081200a5a0e10870144067813249090b40a8b95166cc15147e00c00a4113b06540f60a890d20882151059c1500a3c0e04a870d2070413c09b40e00866150a5b21508a848b3097415006c012008680c60a3e150469010c08880ca8a23150059413d4a800c00,
  0x96c0ea8aff11907471440afe0c608ca14a06721500afc8bb896914406f615f68100ea0afa90e07501180af98ea0a5015884f81540ab10d809f611886e412c0ac20e9c8c014a06e4151895a0a00a1a155474d15e08c20c60af315e470810509f10e9096014285c415e0a480e94a710f0074a13d8aef0e888be15005a015d8a050ba0ab315d869011408bc0e80aaa15d67470fc095a0decaea13b05c81518ae90bd0ae891706c015c0a0e0e8869015cc72615ccae60b40ae592a874315c88400c30a4d140061e1158ae30e80aaa15c45cc12909e20e7ca08116070215c08dc0e00820148873e12e8ade89c0a7d13e073e15ba8980e5894515246901140adb8d80adb129051015b4ada0e70a8c0fa05ee15b0a720e708ac15a073a10e0a300b409d814dc72c14407680e1cad514d873811509fc0b40ad394a05c41440ad28e6c945114073514c89240d208a212607351580acf8b40acf159c5a0139c8a40e60948159a7320ea0acc8d80acc1590528159693f0e58a800f006e41590ac98c48872138872c1590a8c0b008a6158e69c14a089e0e58910126072e1138a780e58ac494d04ec1380a8c0cf8a8f0fc072c126ca450d8089a158272b15807bc0b70a8c1500,
  0xb3f94b86cc167c78c0e10ad4167877d11f8a900cc0ae614645701670b3b8ec4924113077c1674b3a0ef07bc133877a1380b388bf0b381660666166e8f80d20b36966c7380f00a560ef0ab315185a016688ac0ee0b3390e07771590b328bd08f416607761450af80be099615006f616408880e18a5013206c211d0b138ea0b2d95c05101658b2c8ee4a800f0070811b8b2b0ee08ee165472c16509060bd0a2316506d815708e80c00b27964e74711d0a8c0d7098416485f01488af00ed0b248f3076d14a09600ed88e816446541644a440b40b21959071c10e08880ec4b20160076a10809870d80ae0163c5281638b1d8ca8a8311c07681638ab90ea070813c46f01634ae40bd0b1a126076216328e00ec8a1412906541180ac20ec4ac814c05e812fcb160d20b1591a86c0162897e0e108dc16206f61588a0f0a209a0162476114408da0ec097b162075f0ff0b100e80ac812f05dc14d0a0e0d80b0e11a05be161ab0d0dc0870161875912c0b0b8a80abf140075c16146c00ea0ad4161275b1180b088c9092416005dc160ea870eb097211a071c1480b058ca887010e07581608a9c0b80b03960664216047d00eacb0216006600e70ac30ea0a6815545dc1400,
  0x6181308b400f30b4610907a916f899c0ea087015807a716f8add0a80a6e16f67a716f492e0f4894815007a611f8b130dc0ac813a45e816e0b778e58b3712505e816eca500f3092a16ea7a31398b748b00b1c16e07a112c07bc0f40ad416e47a11240b718ca8b7115e057816e09c00f009c3124879e16dcaea0f3c92410e075e16dab6d0b40b6c96d868415009220f38a5f15f07980f90b6a0f309d816d25a015a89c60d98b68120072016ceb670cf091a150079816c8a5a0c209c316c8798158491c0f30b2e12606b41040b2c0e70b62159051016c2b130f28b2212206e01200ac20f2488015e079416bc9bd0c00b2813c478f16b88580cf0b5c16b07921228af00d808ca16b45dc16b0b1a0de0b590f6078f15f0b580dc089816ae66616acaa80bd09b416a875013688340f18b0416a878c11809b40f18b5314d060812c0b520c60b1610e078b16a0b508f147bc1680654169eaf80c00b4e935c71016989060f0cb1314785e81080ac90f00afe16966001308ae60e60a41110078616928dc0ee890615f07851560b478960b47168c783157c9040d8090015a87831200a3c0f00b0d132060015f0aa70e88a6212006541450b418e008fc15a87221344af00c00,
  0xb7a0c80b371680762141c8700f90aaa177a7d312c09600fa4b7c17706301776b680b40bba92c07d115f0bb98e7080a17707d01600aa50c80aaa1410762176c95e0f9cb7917686ae10e0b130f30bb495905c013e0b2c0f98bb312b071716c09840f90956176272c1680bb08a20bb014007ca16809580f90a02175c7c51080bad8f90a9b13b063816a4bac0f60a2012986a81650ac20e1095417507c513f8ba90c60ba896a476417407080d80ba715f078012a0b6d0d20ba596b06181518ba48f84924128077016a8af00f7894e12906ae1740b520c60ba115606a5174094c0f00b9f95187bf0f00b640f78b9e17385a015f09f30f789e211807bc1730b9b8d3894817347401560b7f0b409f0173277417308ca0f74b3113807b9128899c0e70b9695c05401728b958f6cb28128077a120cb590d8094217267b317249ea0c30aa017206fe17228c40cf0aaa16447b51200b8f8f6894814f06241680b8e0e00b8d8ea07b31718b8c8f3083417106961600b8b0c40b4615cc70813b08a00de8b89171076212709d80f00b87970e62415309d80d20b8612206f615a0b3b0f587e017087ad14a0a9e0c30b8313b07ac166c9340f50b8196505a010e0b808e10b801600,
  0xae617fe5101710bc20f20bfe13207fe1488bfd0e1099215607fd15c0a440cc0bfb17f478c17f48ac0d80bf997f27bc1320a500fe499017e05e815b8bf70ff0bf690687f817e8b9a0ea092417e861817e8bf40c00bf396f87f7129098e0fecb0415907e91318a3b0fe8bf097e065417c0b380d80abe11407f41720b490fe082816f877a16f8bec8b40b7c144075016609880fc0bea97d46ba12c0ad20ee8be917d06541290bb00fc0bac11e07701590a320fd898417c879e17caaf80a80b4017c870817c097e0fd89b416407ec1300b910ea0b5d924865417c0be08fd4be012006c017bebdf0fd0780171c7e913b0b6e0ca8bdd17b87e817b881c0dc0bdb95d876212f0b9a0cc0b94168065017b2ac30fc0a2612f074417a0b9a0f1896014407e013b0a500c80bd597106c015c09760fc0bd417a07261020bd30fc0bd297a464816008dc0fc0bd111307981684bd00d80910179e78c179cb980b409241798750179a9700ea0b7c14347dd12c0b800e10ae017945281794bca0fb0bc991807ce1428ab40fb48dc15007da16c8a170c60b5e178c7d9154096a0d20b10165872c12c0bc40fa0a1416385a01784bc28f9cbc20fc07d615a8bc10e808f815546ae1700,
  0x7e0187ec3f0b40c3e987c6f618789481050c03168082810b0a500fc0c3b987667c1770a7a104cb9113807741630c390de09c618707e01600c378cf0a77179076215f09601040c35936881f1388bc21044c3415e05401866ae61038c3293807bc14d0c3190408d418607981812a710c00c2f96e081f185c9ba0ca8c2e185881e1260bd0103899017346781680af50f78b70108081c1854c2a102095816686f01608c288cd0be5184081614ac9240f00b9a184c6901360a68102cc2518486781848c240d80bb811808161650b280f3083418407d01842c210c60b0414c481518008e81028c1f17306e41200c1e0e60b76183a67414b8be20ea0c1c12c08121836906102094818347981830c198ae0b2816c881015f49ac0fc09d8177080f1350c16901cc1612005dc1708c151018bdc13506541820bda10089a815e076814acbc50cc0b58175880a18208400f50af518007a610e0bc80dc8c0e981c66c1818c0d8dc09d813408041734af810009a214a08071814a320cc0c0a16b06de18128c00ea0c0897707ce0f00bd01008bd0180c668175ca4d0f30b1613387441680b9a0db091c18008011806c030c80a4113b080116c099a0ffcb5b14887801330c001000,
  0xc7f9074c3f15606a818fcb590f00c7d93f86e417b8bd010a49fc17008521338c7b0d20b8218f485118f087010a0c3017e876213f0c5c0d80bb816f863018ecc769098aad118084e18eac7510989f6155479818e0c1c0c80a8c18e471a18e49f41050c7197b87f80fc0c708f00c2118c069c18de9f01090bfa129084917a0a500e109ec18d884818d8c6c0d00a0e18d683a15409ee0f30c6a15307ce12c0c2b1080c3018d052818c0c678fc0b7013b07b0153cc660fd09ea16808431758a560cf0c64168084218c69840e10b40174084013c0bf41080a9b18c061818c0ad40f00c5f90e07f818bcc16107c94018b86f616c8b3b0d20c5c98b883d15009e20f30c5b18b483c11309b40f00c5998b269017a0c0a0dc8c5813807761810c570f3080418ac83918a8b980d20c1812c07bc18049c41060b5e18a670813b0c529068a8c17106581380c511068c5092008311880a8c0ed89d81760834189cc4e0b40bfa189a6c017b88e81064a80189083113a8c4b1060bf413b068c14a0c499050bbb12007021734c4810409ce188e7621500b520d10c4618887ee17e88641050b8816447ec1380b9a0c60bd017a06541884c42105097e13887e81880c408f009001500,
  0x8b818d88041770c4e0d20cbe15c087e1720a3010f8cbc99786f61440ae01040cbb197461814accba10e0c7e14588341970ae60f90a28168087917e0c400b40c66183c879196899010e092419688781450cb410e0cb395c06601964cb28f50cb212c073e18c0c5810089a018c08341500b860d80c3f17c0798189c88810e0cad995a8731220cac8e58bfd19506b81758cab0fd0a20144079e1950ca990e0a2015a88181950bac0d80ca795187381860a1e0fc0ca6194886d10e0c130f60b6319486bc1940a9510d4ca314307f21944be00d2094818488671860c600d70ad1190081618108fc10c8c9e93b08281200c9d90d0c9d19385a016e4c3c10c0c9b94287bc1590c9a90bc9a019306e01932a200d20c9899308641680a120e58c9716d08641420c9610b0abf17a06b41928b9a0fc0b6d108083a1870c570fc09f6186072c1920c4e0b40bd01920860158499c1080be2187885e14109ba10bcad419186b0191ac8d0d80c4e140085d1680c1610b889415f085b1914c8a0d40c2a155479419109600f78c3019006781408c8710b0c4e16586541560c8590b0c8514008581500ab9108091018488571904bf20b40c82190085517a09300f00a3218307d01400,
  0x7e012e8cff1150b2219fc6ec19f8cb2114ccab10e07081950cfc1140a62176076219f4cfa8dd0cc0177085e1440a6010e0c9618f08281480b131148af019ec6cc19ecbf40ea0c6014b88a318d8cf48f788dc19e08a21878cb80c00cf2962c89d19e096010e4c7819e07621450cf01080bee19086e413b0b40113ccee14a089d19daa8c1138a5617d07d019d0cb20bd0ceb19d489c18409e20fc0b1017707e014a0ce89134ce815c06e019ceca81128bb814a06c017a0c9410689b419c888b14a0c8d0c80ca219c685419c47e01128ca518008961498b9a0ea0ce098546d81980cdf8fd8afe149082a175ccde10e0960160889318c0cdc8db0bdc19b065418b8a481120cda99b48481140cd98fc0c9314a06d819b0b011100cd7947888b1830cd68ea094c18607e019aac100d80afe19a883419a09d80f78c3f15a888b12c0c211110cd199a25dc1800ba41116cd0140088a15f0bd011109d818fc8161720af80c60ccd18808001998a3c0d80ccb99967bc1450cca9050af519906c01992cc91108af80f008851980c341104a38198c738189cc8d0d80af0178888215d8a321104c0017a08821468aef0f78c8418cc6301810cc18e88c60146087f1980b951000,
  0xd3f8d80a981a7c7f81a7ccfd0e00a681a7a8d31a78a961194d3c14a08d21518c7011a0b9a18605e81a70cbe10e0c0315208d016a4d381140a9219c881c18c0b520c80cf918c08c11a6aa8c0e70d349a688cd1380bfe1194b4f19506801960d321190cea120083a17e8c2a1194a201a407861998c970e10d2e98c07f81680a8a1020cf31a588c713b0ac81180d2b97e86901a54cf00ee8b4015008c61918d2911888341a508c11a40c720e00d2714408a31a4ca840f00d2599987801500ccc1184d24196063015ccbef1050d2294f08c119a0a80114ca801a408c01590d200c00ce41a3e8be1a3ca7e117ca8c18c07bc1380c181170ca216506f41a30ca81178d1b12c07621a34d1a0fc0a7a18c08301668d188de0b2c1a208701a2e8f41170c121a2c8b814a0d158d20d1518806781950ccd10e0b3413208b71a24be01080a7416508b51a22d110de0c481a206e41680a5a1164cb71a1c8b411d0c941160d0d99506541800a921040c9914c08701a16c060ea0a6e17ac8b11a10be20dc0b2b19288af1a109c01140bd616508af1340d068f30d061a085e81960cc30fa0d0493b08ac1500d0391589601a048ac1a04a140d80c4e1a028401a00a660ed0d001800,
  0xce41afe8701590c720f18d20186072c1afacc311f8b8e15908fd1af0d7b90509c415008b21a4cd140dc0d799af27981af0a500f78c6c1ae08fa1260d7711e8ca81a4072c1ae8a6e11f0d7513808f71a96cd90f009d81a408f71860d1e0d80b7c1ae08401ae2ac010e0d7097048161500d6f91e8d6f195061817b8ca011d0d6d93888f316f8d241110abc1ad08ee1ad6a8c0e40c301ad48701900a500f30cf31ad08821570d680f00af81ace70819e0d6691dcd6612608601962b7c11b89d81ac87a41ac0d638e40d6319708eb14a0ab411d0d2016808eb1540ac211d0d601a8066819f0d5f0f30d5e94d083a1960d5d91d084018388e81ab8d5c0d80d5b96e08a01890aaa1110c081ab07621558d591080d1a1ab071c1680c4e0f78c9f15508881aacb6d11c0aaa1aaa8701aa8b400b40d541aa08e21aa6aa811b8b6a192c8e112c0cb811c0c4816c87081900d501180cf614206cc1a9cd4e91b8a8c186085e16a4d000e20d4c982484018c091811b8d4b19a08281540cd50f30c121a927141908d0211b4ad414008d91878d470ff0a9e16bc86c1a88d458e10d0b19987921a8887011a0c381a868d31200cde10e0d421a807081810b520fc0ce413f08d51a00,
  0x8041b7ebc71080afa1a7c9291b78dbd8c60c7b1b789241950a801240b7c1ad08dc1440ce81068dba17707501b72bdc1248db895e07ce1b60c761248ac41b6c8ca15c0cf90d80d7a1b6a92318109601244db41b6092114a0db30f90c7e1b646401b60d4a10e0bbb15e09201a94d751200af213b09121a40dae8e90dae19807381a98af01230b9a1b5886412c0dab9238dab1b547441b54bb51040cd815d891b1920d660f30aec18c08d61b4ebb80e80bb21a409181b489d81100d68175891813b0d5c1200da39b465e81b44da290b0d0515c08161758cd01228ae61b409151b00bac0e10bd018b091419bcae40f60d5c1b3a9121400d4e1130a8c18c07401b36d9b11b8d9a92909111b30cde1068adc1abc6c01b30d980e00d201b2e90f16f89741218d9619e090e13e0ba310e0d94998072c1860d938f78d9315908c01b24c8412009481b2283419c8d120e70bd016809091a68ad81080d8e989c7bc15a0d8d9200d8d1b187081734d8c1100b4014408821b14b91120ca6c1b109061a08d4b0b40d8898608ac1b00a201208b971b0c88b1590c491200d3e15a86901b08d4a1200d8415807b61680d481200ace1b048881440d818e60d811b0082a1a049241200,
  0xac812a8cb71bfc8c01660b581290dfd97a076c1bf8dfc8e10dfc16408dc1bf6dbf12a09901a408941bf0cb20ea0d9817a08ca1aa4b2c1280df79bee7f212c0db6129ccb01be877017e8df51290d7a165087019e0af81298b281be48e51b00df20c00db618ec94b1ae8b2210e0bf11bc09061648d2f1180ca817dc7681bd8d181290cd814a07e01bd8d9c10e0b221bd694717d0dea8e10dea19809451a208701288de89bd08fc1600d660fc0d471bcc6c0193cd891280b2e16388701bc8d841284b1817a08661998de30ea0d981bc47ec1bc0b1a1188d98168093f1260ccc1200ddf9bbe7641ad0be2126cc9915e093e1ab8ddd0ea0a601af48a61bb0d3c0d20bdf1bb493c1ae0b141260cc617b88dc1620c941140dd81ba06541a28dd71270d6e144093914a0d5c126cb101ba89381b00b280e80dd39ba67bc1ba4a680fc0dd21a408f01608dd11248b5219146e01800dcf9268d8f12c09331b9cd8910e0a001ab87e01b98cba0ea0d891b908a017a0af01090d4a1a4c92d1600bd010e0d0b1b907581b90c850fc0d8c148092f1b8cdc6925c8701a4092d1900d7b0e60d2615f08dc1b80b0211b8cf019507081600d801250dc19b827501788dc09254dc01400,
  0xe3f96c897e1860dba0f00b641c7897e1b28c330f30df21b909301c70a281038c3c1c7497b1590d6012f0c301c7279419c8e3892f0e3812009061b58e3712f0af01adc7621a80e358f00e351c688b81854b5c12c0e3399c892416b0b9a12ece321ad06c01998e311020ce416b09141c40dec12d899c1c5c92a1ba0d140dc0e2d96809721ab8b561220d891c5081616a8cdf10e0dec1c5478c17a0e2992e0d5015e096319b4b6412c0a681c4e96f1c4cdc80c60e261c4888e1c4ab501180c1e1a1096c1680e2391b8da715907801c44dc01290d9e16987501c40c6012d4a3c1c009691830e1f0f00d5c1c3c92419e098410e0de01c389681540e1c0fc0e1b9b307741ad0bb811f0c1515609661c32e1912c0b4618248d01900e178d80dbf1c2c8041c2cb4012c0e159c2a7bc1320e149290cfc1a007441c26b7c12c0e1294509601c20e119014ad419e09601a94e100f00a501ad095f1b30b3e12bcda418008701678e0d10e0e0c9c186601a40d4a1140dc8167095c15f0cc112b0abe1c1295a1c10c060ef0e081c0095a19789c00f30db61b3c9591660dc612b0bfa1b006901c08d891080dc812c09571a40e0292a8a8c19507fe1b58e010ee0cea1b5492d1800,
  0x8341ab8b981350e7e9c209001380c4e1350e101cf87381cf8b641320e7b97289a71a40e7a9080b901b0097e1cf2e790d80bd01be48c01ce0b921344e7717b89a41720e291340c601a406781ce8e381344d5c16809a2189ce731320a781aa09a11c38c600e00dcb1ce09241ce0b8c0f00e6f9b488dc1710e6e9338c5d1cd87a81c30c301338e6c93b09991a40e6b9238b881cd479819c8de40f00e699c0899b1680a981334e681cc08ac16a8c0f1330e669c207ac1b00dc00f30e6514a09081cc8e6413209d81c089961b90e628f50bf418909961bd8a8c1320e609b008341600dfc1158e5f1a70798189ce5e1320e0416f89931cb8b2211b8ac01cb08881cb6e100d20e5a9cb490619f0b7a1248c4b1cb094a1500dec1200d9218906e01cace56931ce0416e08281bd0d381318b7218109481860d780f30e531b0098c1ca49cc1140c4e1ca297e16e0e141050e501c807a01ae0e4f10e0ad416d09001c98e101310af018789871c98cff8f00e4b9a587801c94b6e12fce4a1b3098610e0e4911e0e489be47081c80c3c1308e4715008a21c8cded0fc0af81c8a9831a40d800f30c3919a097e1bd8ad41300d6818489241680d2612fccf31b806781c80e401200,
  0xfa0e521d4a9c31bd8bb60fc0c941d409361768d801380c8a1c8c7981d40ea191a8e5b13e09c01d40dc01200bae1d3e7bc1b90d480f90e9e1d389bd1908b401260d7a1d389bd1400c841368e9b1d347c81d34dd11080e9994a08ca1c20e9892b09d81d209201c20e4f0f60e9696808f41d28b281248e581d2883a1750e941360c761b607bc1680e929368e3117409b61d22c7b1180af81d209b41d00ca80d20db01d1c9b41c00a8c1290c781d1a9b31720e3211d0e8c17a07bc1a68e381200e8a974084c1d10e89935cab01c9889818e4de10f00e879c388dc1d0c9601290e4918609ae1738e851050e849d087bc1d00e441358b4017308dc18c0e411350b9a18d89ab1c08e808e10e011c00]
private def factorChunks : Array ℕ := #[
  0x60858200081821a08282060800200081820a0800206080020008182000868206083820a08182000858206082820e081820008002060800200081821608282060800200081820a0800206086820008182000838206080020a08182000800206082821608182000800206083820008182000828206085820e081820a0800206080020008182000800206080020a081820e08002060828200081820008382060800200081820008282060800200081820a0800206083820008182000800206080020a0818200080020608282000818200080020608002000818200080020000000,
  0xe08002060828200081820008382060888200081820008282060868200081820a0858206083820008182000800206080020a081821608002060828200081820008982060800200081820e08282060800200081820a08382060800216081821a0800206080020a08182220800206082820008182000868206080020e081820008282060898200081820a08002060800200081820e0858206080020a08182000838206082822208182160800206080020008182000828206083821a081820a0800206088820e08182000800206080020a081820008002060828200081820e08002,
  0x1a081820e0800206080020a081820008382060828200081820008582060800222081820008282060838200081820a08b8206080020e08182260800206088820a081820008682060828200081820e08002060800216081822e08282060800200081820a0800206085820008182000800206083820a08182000888206082820e08182000800206080021a081820008282060800200081820a0800206089820008182160838206080020a081820008002060828200081821a0800206083822608182000828206080020e081820a086820608b822208182000800206085820a08182,
  0x60800200081820a0800206080022608182220838206080020a081820008b820608282000818216080020608382000818200082820608f820e081820a08002060868200081822e0800206080020a081820e0800206082821a08182000838206085820008182000828206088823a081820a0898206083820008182000800206080020a081821a0858206082820008182000800206080022e081820e082820608e8200081820a0838206080020008182000800206089820a08182000800206082821608182220800206086820e081820008282060858226081820a080020608002,
  0x800206089823e081820e08282060868200081820a0838206080023a08182160888206080020a081820008002060828200081822e0800206080020e081822208282060800216081820a080020608e8200081820e0800206085820a081820008382060828200081822608682060800200081823e08282060838222081820a0858206080020e08182000898206080020a081821608002060828200081820e080020608002000818200082820608b821a081820a08e8206080021608182000800206083820a08182000800206082820e081820008882060800200081821a08282,
  0xa081820008582060828200081820e09282060888200081821608282060898200081820a0800206080020008182000800206083820a08182000868206082820e081820008f82060800200081820008282060858200081820a0800206080020008182000838206086820a08182220800206082822e08182000858206083821a08182260828206080020e081820a08002060928200081823a080020608b820a081820e08982060828222081821a083820608f8216081820008282060800200081820a0868206083820008182000800206080020a08182000800206082820008182,
  0x6080020008182000868206080020a081820e08e8206082825208182000838206080022208182000828206080024a081820a0800206083821608182000800206088820a081823a0800206082821a081820008002060800226081820e0828206094822e081820a0838206080020008182000858206080020a081821a0888206082823e0818216080020608b820e081820008282060800200081820a08002060800200081820e0800206080020a081824a08382060828200081820008982060858200081820008282060838200081820a0800206080020e081820008b820608e82,
  0x2e08282060868200081820a08982060800200081820e0958206080020a081820008382060828200081820008002060800216081820008282060838200081820a0800206085820e081821a0928206089820a08182000800206082823a081820e08682060800200081825208282060888226081820a080020608b820008182160800206083820a081823e0800206082820e081820008002060800200081820008282060800216081820a0888206095820008182260838206085820a081820008f82060828200081822208b82060838200081821a0828206080020e081820a08582,
  0xe08182160800206080023a081820008282060800256081820a08002060800200081823e0838206092820a08182000868206082820008182000800206083822e08182220828206080020e081820a08002060978200081820008f8206086820a081820e0858206082824a08182000838206094821a081821608282060800222081820a0800206083822608182000800206080020a081820008002060828216081821a08e82060800200081820e08282060858200081820a083820608002000818200080020608f820a081822608002060828200081823a0858206080020e08182,
  0x6080020a081820008002060828200081820009582060888200081820e08282060800216081820a0838206086822e08182000948206085820a081825e0898206082821a081824a0800206080020e0818200082820608b8200081820a085820608f8200081820e0800206080020a081821608382060828200081825208002060898200081823a08282060838200081820a0800206080020e08182000800206080020a081820008b82060828222081820e08002060868200081820008282060800200081820a0800206088821a081822e0858206083820a0818200080020608282,
  0xa08e820609a820e08182000800206080020a081820008002060828216081820e0800206097822208182000828206085823e081820a08002060800252081821a0800206083820a08182000800206082820e081820008582060800200081820008282060928200081820a0800206080020008182000838206080020a08182000888206082820008182000800206083821608182000828206089820e081820a0800206085824a08182560800206080020a081820e08002060828226081822e08382060800200081821a082820608e8200081820a08f82060838222081821608682,
  0x4a08182000828206080020e081820a0958206080021608182220800206080020a081820e086820608282000818200083820608b8200081823e08282060800200081820a0948206083823a08182260858206086820a08182000800206082820008182160800206080021a081820e08282060888200081820a083820608e8200081824a08b8206080020a081825208002060828200081821a0800206085820e081820008282060958200081820a0868206089825e081820e0800206080020a08182000838206082820008182220800206080022608182160828206083820008182,
  0x60828200081820008f8206080020e081820008282060800200081820a09282060858226081820e088820608e820a08182000838206082821a081820008002060800200081822208282060838252081820a09a8206080020e08182160800206080020a081821a08002060828200081820e08b820608f8200081820008282060800216081820a08982060800200081820008e8206083820a081822e0978206082820e08182560800206086823e081826a08282060800200081820a0858206080021a081823a0838206089820a0818216080020608282000818200088820608382,
  0x800206083820a08182000958206082820e08182000800206085826a081820008282060800200081820a08002060800200081821a0838206080020a08182000858206082823e0818200086820608382000818216082820609d820e081820a08b8206080020008182000800206080020a081820e0800206082821608182260838206080025e081822e0828206085821a081820a0800206083820008182520898206095820a081820008002060828222081823e08582060800200081820e08282060800200081820a0838206088820008182000868206097820a081820008002,
  0x16081820a0800206083825608182000800206085820a081824a08682060828200081823a08002060800222081820e08282060898200081820a08382060800200081826a0800206086820a081821608b8206082822608182000928206080020e0818200082820609e8200081820a09782060800216081820e0800206080020a08182000838206082823a081821a08002060800200081822608282060838200081820a0868206094820e08182000858206080020a081820008982060828200081820e0800206080022e081820008282060868276081820a0800206092822208182,
  0x60800200081827a08282060838200081820a0800206086820e081822208f8206080020a08182000800206082821a081820e0858206092823a081820008282060800200081820a0800206089820008182000800206083820a081821a0800206082820e081822e094820608e821608182000828206088824a081820a09d820608582000818200083820608f820a08182000800206082820008182000800206083820008182000828206097820e081820a0888206080021a08182160800206080020a081820e09a820608282000818222083820608002000818200082820608b82,
  0x260800206082825608182000800206083827a0818200082820608e820e081820a089820608f8276081821a0858206080020a081820e08002060828200081821608382060800200081822208282060800200081820a0800206083823e08182000800206089820a081820008002060828252081820008002060858200081820e0828206080021a081820a083820609d826a081825e0928206080020a08182560858206082822e08182000800206080020e081821608282060948200081820a08002060800200081820e086820608b820a081820008382060828216081820008882,
  0x2208182000958206080020a081820008682060828200081822608b8206088820e08182000828206080025e081820a08e82060800200081820e0898206086820a081822e0838206082820008182000800206080021a081820008282060838216081820a08002060a1820e08182000800206085820a081822209482060828200081820e080020609e820008182000828206080022e081820a0858206095822608182000800206083820a08182160800206082820e081826a080020608b820008182520828206086823a081820a0800206088821608182000838206080020a08182,
  0x60800256081820a08b8206086824a081823a0978206083820a08182000858206082820e081827a08002060800222081821608282060800200081820a0800206080020008182000838206088820a081821a0898206082821608182000a182060838200081825e0828206085820e081820a0800206080023a0818200080020609a820a081820e08882060828200081824a083820608682000818256082820608f8200081820a0800206083821a081820009d8206080020a081820008002060828200081820008002060948216081820e0828206080023e081820a083820608582,
  0x8382060800226081820008282060800200081820a08582060838200081821a0800206080020a08182160928206082827a0818200086820608f8200081820e08282060a38200081820a083820609782160818200080020608e820a08182000800206082820008182000898206080020e08182000828206088821a081820a08002060800200081820e0858206080020a081820008382060828200081821608002060800200081821a08282060838200081820a0888206080020e0818200086820609d820a081828608002060828226081820e08002060858200081823e08282,
  0xa08182520838206082823e081822e085820609a8200081820008282060838226081820a08002060a4820e08182000888206086820a081825e08002060828200081820e08002060a18216081822208282060800200081820a0800206085822e08182260800206083820a081827608e8206082820e081821a080020608002000818200082820608b8222081820a0868206080025208182160838206080020a081823a0800206082828e081820008f8206083820008182000828206086820e081820a08002060898200081824a09a8206085820a081820e08b8206082825e08182,
  0x6086822208182000838206094820a081823e0a38206082821a081821608e82060838200081824a0828206080020e081820a0800206080022608182000a18206080020a081820e08f8206082822e081823a08382060858200081820008282060800200081820a092820608382000818200080020608b820a081822208582060828200081820008002060868200081820e0828206095826a081820a0838206080021a08182000800206080020a081820009e8206082821608182000800206080020e081820008282060858200081820a08002060888200081820e080020608982,
  0xe08282060800200081820a0838206080020008182160800206080020a08182000800206082820008182000868206089820e081820008282060800216081820a08002060928200081820e0800206085820a081820008382060828200081820009a820608b823a08182920828206083821a081820a0858206080020e08182000800206080020a081821608882060828276081820e080020608e8200081821a08282060800252081820a0800206080021608182000868206083820a081826a0800206082820e081820008002060800200081820008282060800200081820a09582,
  0x81820e0888206080020008182160828206080023a081820a0800206094823e08182220800206083820a08182000800206082820e081820009d8206080021a081820008282060858292081820a080020608b820008182000838206080020a081824a08002060828226081821a0858206083820008182000828206088820e081820a086820609a8200081823e0800206095820a081820e09782060828286081827608382060800216081822608282060868200081820a08882060838200081820008f820609e820a081822e08982060828200081822208002060a3825608182,
  0x6080020a081820e0800206082821a08182000838206080022e081820008282060800200081820a0800206083821608182000888206080020a081821a08002060828200081828e080020609d8200081820e08282060800200081820a08382060898200081827a0858206080020a08182000800206082820008182160800206086820e081820008282060a78222081820a08b8206080021a081820e0800206080020a081820008382060828200081820008002060858252081822e0828206083824a081820a080020608f820e081820009e8206097820a0818200085820608282,
  0xa080020609e8222081820e08e8206080020a08182260838206082824a081820008682060888216081820008282060838200081820a0898206085820e081823a0800206080020a081820008002060828200081820e0a7820608002000818200082820608f821a081820a0978206080027a08182160800206083820a081822208b8206082820e08182860a482060958200081821a08282060800216081820a0800206080023a081822e0838206085820a081820008002060828222081825e0948206083827608182000828206080020e081820a08582060868256081822609282,
  0x81820008282060a18200081820a09e82060a9828e08182000838206086820a08182000800206082820008182260800206083821a08182520828206080020e081820a0800206080020008182000898206088820a081820e08582060828200081821a08382060800200081821608282060800200081820a086820608382860818200080020608e820a081825608882060828216081822e0800206080026a081820e08282060858200081820a0838206080022608182000800206092820a08182000800206082825208182000858206080020e08182760828206080020008182,
  0x6082821a0818200088820608b8200081820e08282060928216081820a0838206080020008182220800206085820a081821a08002060828200081823e0978206094820e081822608282060a48200081820a0858206080024a081820e08b8206080020a081821608382060828200081820008f8206086829e081820008282060838200081820a0800206095820e081825e0800206080020a081820008e82060828200081820e08002060898200081820008282060800200081820a08882060800200081826a0858206083820a081823a0868206082820e0818216080020608f82,
  0x1a0948206080020a081820008f82060828216081820e0868206080022608182a60828206085825e081820a0a48206080026a081824a0888206083820a08182000800206082820e08182520858206080020008182220828206080021a081820a0a38206080020008182860838206080020a081822e09282060828200081823a08982060838216081821a082820609a820e081820a0800206085820008182000868206080020a081820e0800206082823e08182000838206080020008182000828206089822e081820a0800206083820008182160958206080020a081828e0a182,
  0xe081820a08002060800216081829e0978206086820a081820e0800206082820008182000838206088821a081823a08282060800226081820a08b82060838200081820008582060a3820a081820008002060828200081821608002060800286081820e08282060800200081820a0838206080020008182260800206080020a08182220800206082820008182920800206085820e081820008282060868200081820a09d82060800200081820e0800206080020a081823e083820608282220818200080020608e8200081821608282060838256081820a0800206088820e08182,
  0x6080020e081820008282060ac8200081820a09482060858200081820e080020609a820a081821a0838206082820008182000800206080022208182000828206083823a081820a0800206097820e08182160800206088820a081825208002060828200081820e08002060868292081824a082820608e8216081820a0800206080021a081825608f8206083820a08182260888206082820e08182000800206080022e081827a0828206080028e081820a085820609d820008182000838206080020a0818216086820608282000818200095820608382000818200082820608002,
  0x898206082820e081820008682060858200081820008282060800252081820a08f820608e8200081822208382060a7820a081825e08582060828200081822e0800206083820008182160828206080020e081820a0800206080020008182760800206094820a081820e080020608282160818200083820608002a6081821a08282060858200081820a08e8206083822e081828e0868206080020a08182000800206082826a08182260858206080027a081820e082820608b829e081820a0838206086823e081820008982060a4820a08182000800206082821a081822208002,
  0x81820008b8206085820a08182000800206082820008182000898206097821a081820e082820608f824a081820a0838206080020008182a60888206080020a081821608002060828200081821a09e8206080020e08182220828206089823e081820a08682060800216081820e09a8206080020a081820008382060828226081825608002060800200081820008282060838222081820a0800206080020e0818200085820608b820a081824a0a482060828200081820e08002060800200081822608282060800200081820a0958206080023a081821a09d8206083820a08182,
  0x60838200081820a0800206080020e08182260800206080020a081821a08002060828200081820e0858206088825208182000828206080026a081820a0ac8206080020008182000928206083820a081829e0800206082820e081820008002060868216081823e0828206080022e081820a0800206085821a08182000838206095820a08182220a98206082820008182000800206083822608182000828206080020e081820a08002060a1825e0818216080020608e820a081820e08682060828222081827a08382060928256081820008282060800216081820a0a7820608382,
  0x2208682060838200081822e0828206080020e081820a0800206080029e08182000858206092820a081820e09d8206082823a081821608382060800222081820008282060a9821a081820a0898206083820008182000800206088820a081826a0800206082824a081820008002060858200081820e08282060800200081820a083820608b820008182000868206089820a08182760858206082820008182000a1820608f820e081821608282060800226081820a08002060868200081820e0800206080020a081820008382060828216081820008b8206080023e081820008282,
  0xa081827a080020608282000818200088820608e820e081820008282060800286081820a080020609a82b2081820e0800206080020a081820008382060828252081821a0800206080022e081820008282060838216081820a0868206080020e08182000898206085820a081820009e8206082823e081820e08e8206095825e081820008282060868200081820a085820608002a608182000800206083820a08182160800206082820e081823a0a382060800200081820008282060800200081820a08882060ac8216081821a0838206097820a08182000800206082820008182,
  0x6088820008182000800206083820a081821a0858206082820e081820008002060800200081821608282060800200081820a08002060b0822e08182000838206080020a08182000948206082821608182a60800206083820008182220828206085820e081820a0978206080021a08182000800206080020a081820e08982060828200081820008382060a18200081825208282060a38222081820a0800206083824a08182000800206080020a081829208682060828276081825e08002060898216081820e08282060800200081820a08382060858200081822e080020608682,
  0x8e08282060800200081820a08582060838222081823e0ac8206080020a08182160800206082822e081820008002060888226081820e0828206080021a081820a08382060800216081820008f820608b820a081820008002060828200081820009d8206080020e081821a0828206080023a081820a09a82060958200081820e085820609e820a081822208382060828292081821608982060948200081820008282060838200081820a0800206086820e08182b2080020608f820a08182000928206082821a081820e08002060858200081826a08282060898200081820a08002,
  0x8608182220858206080021a08182000828206083822e081820a0928206080020e081827a0800206089820a081820008002060828200081820e097820608b8216081820008282060800226081820a0868206085820008182000948206083820a08182000a38206082820e0818200080020609d8200081825608282060868200081820a0800206080023e08182160838206080020a08182000888206082820008182520b08206083820008182000828206080020e081820a08e82060800200081821a0958206085820a081820e0800206082820008182000838206080024a08182,
  0x608e820a081821a09a82060828200081821608882060838200081827608282060b2820e081820a080020608b827a08182220800206080020a081820e08002060828200081820008382060858200081829208282060800200081820a0800206083821a081826a08e82060a1820a081820008582060828200081820008b82060800200081820e08282060888200081820a08382060800200081823a08002060ac820a081822608682060828216081820008002060a7820e081824a08282060858256081820a08882060800200081820e0a48206086820a08182c2083820608282,
  0xa0838206088820008182160978206080020a081824a0898206082820008182000800206080020e081823e082820609a8216081820a08002060800200081820e0888206085820a081823a083820608282ca081820009282060898200081821a082820608382c2081820a0858206080020e08182560868206080020a08182160a782060828200081820e08002060800200081822e08282060800222081820a0800206086821608182000800206083820a08182520800206082820e0818226095820608002000818200082820608f8200081820a08002060928200081820008382,
  0x1a0818216082820608b8200081820a0800206080022208182000a38206083820a08182000800206082820e081821a08982060888200081820008282060858276081820a0868206097820008182000838206080020a081820008b8206082823a08182000858206083820008182000828206086820e081820a08002060b38200081822e0800206080020a081820e08002060828226081828e08382060b082160818200082820609d8200081820a09e8206083826a081821a0a98206094820a08182000800206082822208182860868206080022e081820e0828206080020008182,
  0x6082820008182220838206080023a081820008282060a78200081820a0800206083821608182260b08206080020a081825e0800206082823e081820008002060868222081820e08282060a1827a081820a0838206080021a08182000858206088820a08182000800206082820008182160a482060a9820e081820008282060800200081820a08002060898200081820e0928206080020a08182000838206082829e081823e08e8206085822608182ca08282060838200081820a0958206080020e08182520800206086820a08182000858206082825e081820e08f820608002,
  0xe0800206080020a08182000838206082820008182000888206097821608182ce0828206083821a081820a0800206085820e081822208b8206080020a08182260a18206082826a081820e08002060800200081821a08282060800200081820a0898206080028e08182160868206083820a081820008f8206082820e081820008002060800252081823a08282060888216081820a0800206086820008182000838206085820a08182000800206082821a0818200080020608382560818200082820609e820e081820a0858206094820008182920b3820608b820a081820e0b282,
  0x81820a08e8206088824a08182000838206080020a081820008002060828200081821a08b82060838200081820008282060a4820e081820a08682060b5820008182000888206080020a081820e08582060828200081822608382060b28200081821608282060868200081820a080020608382760818200089820608f820a08182a608002060828216081824a09482060800200081820e08282060858222081820a0838206080025e081821a0800206080020a0818200095820608282b20818200085820608b820e0818200082820608e8200081820a080020609d822608182,
  0x609e829e081820e08282060898216081820a083820608f8222081820009d8206085820a08182000928206082822608182000800206086820e081822e08282060800200081820a0858206080021a081820e0800206080020a0818216083820608282d608182b20800206095827a0818226082820608382ce081820a080020608e820e08182760800206080020a081822208682060828252081820e08002060800286081820008282060928200081820a0a3820608b8256081823e0858206083820a08182000800206082820e08182160a98206089821a0818200082820609482,
  0x6a08b82060828216081820e09e8206094820008182000828206085821a081820a0a182060898200081822e0800206083820a08182000800206082820e081820008582060800222081821a08282060800200081820a08002060a7820008182000838206088820a081825608002060828200081829208002060838216081820008282060b6820e081820a08f82060858200081820008e82060a3820a081820e0888206082821a08182000838206080020008182000828206080026a081820a0800206083820008182160800206097820a081821a08002060828200081820008002,
  0x16081828e0800206080020a081820e08002060828200081821a08382060800200081824a08282060800200081820a0868206083820008182220858206089820a081820008e82060828200081821608002060ac8292081820e08282060868226081820a0838206095822e08182000800206080020a081823a08002060828200081827a09a8206085820e081828608282060888200081820a08002060800200081820e0800206080020a08182d608382060828256081825e0868206080020008182160828206083823e081820a0888206080020e08182000800206080020a08182,
  0x60800200081820a0a982060858200081820e0898206080020a081820008382060828200081823a08002060868200081820008282060838200081820a0800206092820e08182160888206080020a081820009d8206082822e081820e0800206080023e081822208282060800216081820a08002060800226081829e0800206083820a08182000868206082820e0818200080020608002b208182a608282060978222081820a085820609a820008182000838206086820a08182160800206082820008182c20b68206083821a081823e0828206080020e081820a089820608002,
  0xa18206085820008182260828206080021a081820a09a82060b8822208182000838206080020a08182520858206082820008182000978206083823a08182160828206080020e081820a08002060a382c208182000868206080020a081820e08002060828216081823e08382060898200081826a08282060858200081820a08002060838200081825e0800206080020a08182220a48206082821a081820008582060800200081820e08282060800256081820a08382060800252081820008b8206080020a081821a08002060828222081822608e8206080020e081820008282,
  0xa081823e08002060828200081821a080020608002a6081820e082820608e825e081820a0838206080020008182000800206094820a081821608f8206082820008182000898206080020e081820008282060868200081820a080020608b8216081820e0800206088820a081828608382060828200081820008002060928200081820008282060838200081820a0800206080020e081821a08582060a7820a081827a08882060828226081820e0868206080028e081823a0828206080024a081820a094820608002ca08182000800206083820a081822e0800206082820e08182,
  0x6080020e081826a0978206080020a08182000b08206082824a081820e0858206086822e081820008282060ac8200081820a08e8206080021a08182220800206083820a08182ca0800206082820e081820008002060a48216081825e08282060958286081820a0a78206085820008182000838206080020a081820008682060828200081820009d8206083820008182000828206088820e081820a08b8206089820008182160800206086820a081820e0800206082820008182000838206080021a081822e08282060b38216081820a088820608382920818200092820608582,
  0x8282060a3820e081820a08002060888226081823a0858206080020a081820e0a982060828200081821608382060800276081821a082820608b8200081820a0b38206083820008182c20868206080020a081822608002060828200081825608002060858200081820e082820608002b2081820a0838206086823a081823e0800206080020a08182000858206082821a0818200080020609d820e081821608282060800222081820a095820608e8200081820e08f8206089820a081821a08382060828216081820008002060a18200081820008282060838226081820a08002,
  0x2e081821a0948206089820e081820008282060928200081820a08682060800222081820e080020608b820a081825e08382060828200081820008002060888200081827608282060838216081820a08f8206080020e08182000800206085820a08182000800206082828e081820e08002060800200081820008282060800200081820a0858206080029e081821a0898206083820a08182160800206082820e081822e086820608002560818200082820609a8200081820a080020608f8216081827a0838206080020a08182000b582060828222081824a0800206083825208182,
  0x6083820a08182000858206082820e0818222080020608682000818216082820608982ca081820a0800206080021a081824a08382060b5820a081820008002060828216081820008002060838222081828e0828206085820e081820a0ac820609e8200081820008b8206088820a081820e08682060828292081826a0838206080020008182260828206080023e081820a0800206083820008182000800206086820a081823a08882060828200081820008002060800216081820e08282060a98200081820a0838206085827a08182da08002060b2820a0818200080020608282,
  0xa08582060838200081820008002060b3820a081821609482060828200081829e0888206080023e081820e082820608002da081820a083820608982160818222086820609a820a081820008002060828200081823a08b8206095820e081825208282060800276081820a09e82060868200081820e0858206080020a081822e0838206082821a08182160800206080024a081823e08282060838200081820a0800206080020e08182000a782060a1820a081821a0a38206082823a081820e089820608582ce0818200082820609d822e081820a08882060a48200081820008002,
  0x81823a0828206083827a081820a0868206088820e08182000800206080020a081820008002060828200081820e08002060800216081829208282060868200081820a08b820608582b208182000888206083820a08182560800206082820e081820008f8206094823a081822208282060800226081820a0b08206080020008182160838206080020a08182000978206082820008182000868206083820008182000828206080020e081820a0928206080020008182260a48206085820a081820e0800206082826a08182a6083820608f82e208182000828206080021a08182,
  0x6082820008182160928206083820008182000828206080020e081820a080020609d821a08182e20898206080020a081820e08b820608282000818200083820608582000818200082820608e8200081820a08002060838200081822e0800206080020a08182000858206082820008182520800206080025e081820e082820609e8200081820a08382060928226081820009a8206086820a08182220800206082821608182d60800206080020e08182c208282060858200081820a08002060800200081820e0800206097820a081822608382060828222081821a085820608002,
  0x26a081820a0858206086820e08182000a38206088820a08182160800206082821a081820e08002060898200081820008282060a18200081820a0b68206080021608182000958206083820a081821a0888206082820e081825e080020609a82000818200082820608b8200081820a0b58206080020008182b208382060a9820a081820008f82]
private def phiTab (x : ℕ) : ℕ :=
  (phiChunks[x/256]?.getD 0 >>> (14 * (x%256) + 0)) &&& 16383
private def lpfTab (x : ℕ) : ℕ :=
  (factorChunks[x/256]?.getD 0 >>> (7 * (x%256) + 0)) &&& 127
private def checkPhiEntry (x : ℕ) : Bool :=
  if x == 0 || 15000 < x then true
  else if x == 1 then phiTab 1 == 1
  else
    let p := lpfTab x
    if p == 0 then
      2 ≤ x && !(SMALL_PRIMES.any fun d => d < x && x % d == 0) && phiTab x == x - 1
    else
      p ∈ SMALL_PRIMES && p < x && x % p == 0 &&
        let q := x / p
        phiTab x == (if q % p == 0 then p * phiTab q else (p - 1) * phiTab q)

private def checkTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => checkTree f d lo && checkTree f d (lo + 2 ^ d)

private lemma checkTree_sound (f : ℕ → Bool) (d lo : ℕ) (h : checkTree f d lo = true) :
    ∀ x, lo ≤ x → x < lo + 2 ^ d → f x = true := by
  induction d generalizing lo with
  | zero =>
    intro x h1 h2
    have heq : x = lo := by omega
    subst heq
    exact h
  | succ d ih =>
    intro x h1 h2
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hlt : x < lo + 2 ^ d
    · exact ih lo h.1 x h1 hlt
    · exact ih (lo + 2 ^ d) h.2 x (by omega) (by rw [pow_succ] at h2; omega)

private lemma bothTrue {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by simp [ha, hb]

private lemma checkPhiTile_8_0 : checkTree checkPhiEntry 8 0 = true := by decide +kernel
private lemma checkPhiTile_8_1 : checkTree checkPhiEntry 8 256 = true := by decide +kernel
private lemma checkPhiTile_8_2 : checkTree checkPhiEntry 8 512 = true := by decide +kernel
private lemma checkPhiTile_8_3 : checkTree checkPhiEntry 8 768 = true := by decide +kernel
private lemma checkPhiTile_8_4 : checkTree checkPhiEntry 8 1024 = true := by decide +kernel
private lemma checkPhiTile_8_5 : checkTree checkPhiEntry 8 1280 = true := by decide +kernel
private lemma checkPhiTile_8_6 : checkTree checkPhiEntry 8 1536 = true := by decide +kernel
private lemma checkPhiTile_8_7 : checkTree checkPhiEntry 8 1792 = true := by decide +kernel
private lemma checkPhiTile_8_8 : checkTree checkPhiEntry 8 2048 = true := by decide +kernel
private lemma checkPhiTile_8_9 : checkTree checkPhiEntry 8 2304 = true := by decide +kernel
private lemma checkPhiTile_8_10 : checkTree checkPhiEntry 8 2560 = true := by decide +kernel
private lemma checkPhiTile_8_11 : checkTree checkPhiEntry 8 2816 = true := by decide +kernel
private lemma checkPhiTile_8_12 : checkTree checkPhiEntry 8 3072 = true := by decide +kernel
private lemma checkPhiTile_8_13 : checkTree checkPhiEntry 8 3328 = true := by decide +kernel
private lemma checkPhiTile_8_14 : checkTree checkPhiEntry 8 3584 = true := by decide +kernel
private lemma checkPhiTile_8_15 : checkTree checkPhiEntry 8 3840 = true := by decide +kernel
private lemma checkPhiTile_8_16 : checkTree checkPhiEntry 8 4096 = true := by decide +kernel
private lemma checkPhiTile_8_17 : checkTree checkPhiEntry 8 4352 = true := by decide +kernel
private lemma checkPhiTile_8_18 : checkTree checkPhiEntry 8 4608 = true := by decide +kernel
private lemma checkPhiTile_8_19 : checkTree checkPhiEntry 8 4864 = true := by decide +kernel
private lemma checkPhiTile_8_20 : checkTree checkPhiEntry 8 5120 = true := by decide +kernel
private lemma checkPhiTile_8_21 : checkTree checkPhiEntry 8 5376 = true := by decide +kernel
private lemma checkPhiTile_8_22 : checkTree checkPhiEntry 8 5632 = true := by decide +kernel
private lemma checkPhiTile_8_23 : checkTree checkPhiEntry 8 5888 = true := by decide +kernel
private lemma checkPhiTile_8_24 : checkTree checkPhiEntry 8 6144 = true := by decide +kernel
private lemma checkPhiTile_8_25 : checkTree checkPhiEntry 8 6400 = true := by decide +kernel
private lemma checkPhiTile_8_26 : checkTree checkPhiEntry 8 6656 = true := by decide +kernel
private lemma checkPhiTile_8_27 : checkTree checkPhiEntry 8 6912 = true := by decide +kernel
private lemma checkPhiTile_8_28 : checkTree checkPhiEntry 8 7168 = true := by decide +kernel
private lemma checkPhiTile_8_29 : checkTree checkPhiEntry 8 7424 = true := by decide +kernel
private lemma checkPhiTile_8_30 : checkTree checkPhiEntry 8 7680 = true := by decide +kernel
private lemma checkPhiTile_8_31 : checkTree checkPhiEntry 8 7936 = true := by decide +kernel
private lemma checkPhiTile_8_32 : checkTree checkPhiEntry 8 8192 = true := by decide +kernel
private lemma checkPhiTile_8_33 : checkTree checkPhiEntry 8 8448 = true := by decide +kernel
private lemma checkPhiTile_8_34 : checkTree checkPhiEntry 8 8704 = true := by decide +kernel
private lemma checkPhiTile_8_35 : checkTree checkPhiEntry 8 8960 = true := by decide +kernel
private lemma checkPhiTile_8_36 : checkTree checkPhiEntry 8 9216 = true := by decide +kernel
private lemma checkPhiTile_8_37 : checkTree checkPhiEntry 8 9472 = true := by decide +kernel
private lemma checkPhiTile_8_38 : checkTree checkPhiEntry 8 9728 = true := by decide +kernel
private lemma checkPhiTile_8_39 : checkTree checkPhiEntry 8 9984 = true := by decide +kernel
private lemma checkPhiTile_8_40 : checkTree checkPhiEntry 8 10240 = true := by decide +kernel
private lemma checkPhiTile_8_41 : checkTree checkPhiEntry 8 10496 = true := by decide +kernel
private lemma checkPhiTile_8_42 : checkTree checkPhiEntry 8 10752 = true := by decide +kernel
private lemma checkPhiTile_8_43 : checkTree checkPhiEntry 8 11008 = true := by decide +kernel
private lemma checkPhiTile_8_44 : checkTree checkPhiEntry 8 11264 = true := by decide +kernel
private lemma checkPhiTile_8_45 : checkTree checkPhiEntry 8 11520 = true := by decide +kernel
private lemma checkPhiTile_8_46 : checkTree checkPhiEntry 8 11776 = true := by decide +kernel
private lemma checkPhiTile_8_47 : checkTree checkPhiEntry 8 12032 = true := by decide +kernel
private lemma checkPhiTile_8_48 : checkTree checkPhiEntry 8 12288 = true := by decide +kernel
private lemma checkPhiTile_8_49 : checkTree checkPhiEntry 8 12544 = true := by decide +kernel
private lemma checkPhiTile_8_50 : checkTree checkPhiEntry 8 12800 = true := by decide +kernel
private lemma checkPhiTile_8_51 : checkTree checkPhiEntry 8 13056 = true := by decide +kernel
private lemma checkPhiTile_8_52 : checkTree checkPhiEntry 8 13312 = true := by decide +kernel
private lemma checkPhiTile_8_53 : checkTree checkPhiEntry 8 13568 = true := by decide +kernel
private lemma checkPhiTile_8_54 : checkTree checkPhiEntry 8 13824 = true := by decide +kernel
private lemma checkPhiTile_8_55 : checkTree checkPhiEntry 8 14080 = true := by decide +kernel
private lemma checkPhiTile_8_56 : checkTree checkPhiEntry 8 14336 = true := by decide +kernel
private lemma checkPhiTile_8_57 : checkTree checkPhiEntry 8 14592 = true := by decide +kernel
private lemma checkPhiTile_8_58 : checkTree checkPhiEntry 8 14848 = true := by decide +kernel
private lemma checkPhiTile_8_59 : checkTree checkPhiEntry 8 15104 = true := by decide +kernel
private lemma checkPhiTile_8_60 : checkTree checkPhiEntry 8 15360 = true := by decide +kernel
private lemma checkPhiTile_8_61 : checkTree checkPhiEntry 8 15616 = true := by decide +kernel
private lemma checkPhiTile_8_62 : checkTree checkPhiEntry 8 15872 = true := by decide +kernel
private lemma checkPhiTile_8_63 : checkTree checkPhiEntry 8 16128 = true := by decide +kernel
private lemma checkPhiTile_9_0 : checkTree checkPhiEntry 9 0 = true := bothTrue checkPhiTile_8_0 checkPhiTile_8_1
private lemma checkPhiTile_9_1 : checkTree checkPhiEntry 9 512 = true := bothTrue checkPhiTile_8_2 checkPhiTile_8_3
private lemma checkPhiTile_9_2 : checkTree checkPhiEntry 9 1024 = true := bothTrue checkPhiTile_8_4 checkPhiTile_8_5
private lemma checkPhiTile_9_3 : checkTree checkPhiEntry 9 1536 = true := bothTrue checkPhiTile_8_6 checkPhiTile_8_7
private lemma checkPhiTile_9_4 : checkTree checkPhiEntry 9 2048 = true := bothTrue checkPhiTile_8_8 checkPhiTile_8_9
private lemma checkPhiTile_9_5 : checkTree checkPhiEntry 9 2560 = true := bothTrue checkPhiTile_8_10 checkPhiTile_8_11
private lemma checkPhiTile_9_6 : checkTree checkPhiEntry 9 3072 = true := bothTrue checkPhiTile_8_12 checkPhiTile_8_13
private lemma checkPhiTile_9_7 : checkTree checkPhiEntry 9 3584 = true := bothTrue checkPhiTile_8_14 checkPhiTile_8_15
private lemma checkPhiTile_9_8 : checkTree checkPhiEntry 9 4096 = true := bothTrue checkPhiTile_8_16 checkPhiTile_8_17
private lemma checkPhiTile_9_9 : checkTree checkPhiEntry 9 4608 = true := bothTrue checkPhiTile_8_18 checkPhiTile_8_19
private lemma checkPhiTile_9_10 : checkTree checkPhiEntry 9 5120 = true := bothTrue checkPhiTile_8_20 checkPhiTile_8_21
private lemma checkPhiTile_9_11 : checkTree checkPhiEntry 9 5632 = true := bothTrue checkPhiTile_8_22 checkPhiTile_8_23
private lemma checkPhiTile_9_12 : checkTree checkPhiEntry 9 6144 = true := bothTrue checkPhiTile_8_24 checkPhiTile_8_25
private lemma checkPhiTile_9_13 : checkTree checkPhiEntry 9 6656 = true := bothTrue checkPhiTile_8_26 checkPhiTile_8_27
private lemma checkPhiTile_9_14 : checkTree checkPhiEntry 9 7168 = true := bothTrue checkPhiTile_8_28 checkPhiTile_8_29
private lemma checkPhiTile_9_15 : checkTree checkPhiEntry 9 7680 = true := bothTrue checkPhiTile_8_30 checkPhiTile_8_31
private lemma checkPhiTile_9_16 : checkTree checkPhiEntry 9 8192 = true := bothTrue checkPhiTile_8_32 checkPhiTile_8_33
private lemma checkPhiTile_9_17 : checkTree checkPhiEntry 9 8704 = true := bothTrue checkPhiTile_8_34 checkPhiTile_8_35
private lemma checkPhiTile_9_18 : checkTree checkPhiEntry 9 9216 = true := bothTrue checkPhiTile_8_36 checkPhiTile_8_37
private lemma checkPhiTile_9_19 : checkTree checkPhiEntry 9 9728 = true := bothTrue checkPhiTile_8_38 checkPhiTile_8_39
private lemma checkPhiTile_9_20 : checkTree checkPhiEntry 9 10240 = true := bothTrue checkPhiTile_8_40 checkPhiTile_8_41
private lemma checkPhiTile_9_21 : checkTree checkPhiEntry 9 10752 = true := bothTrue checkPhiTile_8_42 checkPhiTile_8_43
private lemma checkPhiTile_9_22 : checkTree checkPhiEntry 9 11264 = true := bothTrue checkPhiTile_8_44 checkPhiTile_8_45
private lemma checkPhiTile_9_23 : checkTree checkPhiEntry 9 11776 = true := bothTrue checkPhiTile_8_46 checkPhiTile_8_47
private lemma checkPhiTile_9_24 : checkTree checkPhiEntry 9 12288 = true := bothTrue checkPhiTile_8_48 checkPhiTile_8_49
private lemma checkPhiTile_9_25 : checkTree checkPhiEntry 9 12800 = true := bothTrue checkPhiTile_8_50 checkPhiTile_8_51
private lemma checkPhiTile_9_26 : checkTree checkPhiEntry 9 13312 = true := bothTrue checkPhiTile_8_52 checkPhiTile_8_53
private lemma checkPhiTile_9_27 : checkTree checkPhiEntry 9 13824 = true := bothTrue checkPhiTile_8_54 checkPhiTile_8_55
private lemma checkPhiTile_9_28 : checkTree checkPhiEntry 9 14336 = true := bothTrue checkPhiTile_8_56 checkPhiTile_8_57
private lemma checkPhiTile_9_29 : checkTree checkPhiEntry 9 14848 = true := bothTrue checkPhiTile_8_58 checkPhiTile_8_59
private lemma checkPhiTile_9_30 : checkTree checkPhiEntry 9 15360 = true := bothTrue checkPhiTile_8_60 checkPhiTile_8_61
private lemma checkPhiTile_9_31 : checkTree checkPhiEntry 9 15872 = true := bothTrue checkPhiTile_8_62 checkPhiTile_8_63
private lemma checkPhiTile_10_0 : checkTree checkPhiEntry 10 0 = true := bothTrue checkPhiTile_9_0 checkPhiTile_9_1
private lemma checkPhiTile_10_1 : checkTree checkPhiEntry 10 1024 = true := bothTrue checkPhiTile_9_2 checkPhiTile_9_3
private lemma checkPhiTile_10_2 : checkTree checkPhiEntry 10 2048 = true := bothTrue checkPhiTile_9_4 checkPhiTile_9_5
private lemma checkPhiTile_10_3 : checkTree checkPhiEntry 10 3072 = true := bothTrue checkPhiTile_9_6 checkPhiTile_9_7
private lemma checkPhiTile_10_4 : checkTree checkPhiEntry 10 4096 = true := bothTrue checkPhiTile_9_8 checkPhiTile_9_9
private lemma checkPhiTile_10_5 : checkTree checkPhiEntry 10 5120 = true := bothTrue checkPhiTile_9_10 checkPhiTile_9_11
private lemma checkPhiTile_10_6 : checkTree checkPhiEntry 10 6144 = true := bothTrue checkPhiTile_9_12 checkPhiTile_9_13
private lemma checkPhiTile_10_7 : checkTree checkPhiEntry 10 7168 = true := bothTrue checkPhiTile_9_14 checkPhiTile_9_15
private lemma checkPhiTile_10_8 : checkTree checkPhiEntry 10 8192 = true := bothTrue checkPhiTile_9_16 checkPhiTile_9_17
private lemma checkPhiTile_10_9 : checkTree checkPhiEntry 10 9216 = true := bothTrue checkPhiTile_9_18 checkPhiTile_9_19
private lemma checkPhiTile_10_10 : checkTree checkPhiEntry 10 10240 = true := bothTrue checkPhiTile_9_20 checkPhiTile_9_21
private lemma checkPhiTile_10_11 : checkTree checkPhiEntry 10 11264 = true := bothTrue checkPhiTile_9_22 checkPhiTile_9_23
private lemma checkPhiTile_10_12 : checkTree checkPhiEntry 10 12288 = true := bothTrue checkPhiTile_9_24 checkPhiTile_9_25
private lemma checkPhiTile_10_13 : checkTree checkPhiEntry 10 13312 = true := bothTrue checkPhiTile_9_26 checkPhiTile_9_27
private lemma checkPhiTile_10_14 : checkTree checkPhiEntry 10 14336 = true := bothTrue checkPhiTile_9_28 checkPhiTile_9_29
private lemma checkPhiTile_10_15 : checkTree checkPhiEntry 10 15360 = true := bothTrue checkPhiTile_9_30 checkPhiTile_9_31
private lemma checkPhiTile_11_0 : checkTree checkPhiEntry 11 0 = true := bothTrue checkPhiTile_10_0 checkPhiTile_10_1
private lemma checkPhiTile_11_1 : checkTree checkPhiEntry 11 2048 = true := bothTrue checkPhiTile_10_2 checkPhiTile_10_3
private lemma checkPhiTile_11_2 : checkTree checkPhiEntry 11 4096 = true := bothTrue checkPhiTile_10_4 checkPhiTile_10_5
private lemma checkPhiTile_11_3 : checkTree checkPhiEntry 11 6144 = true := bothTrue checkPhiTile_10_6 checkPhiTile_10_7
private lemma checkPhiTile_11_4 : checkTree checkPhiEntry 11 8192 = true := bothTrue checkPhiTile_10_8 checkPhiTile_10_9
private lemma checkPhiTile_11_5 : checkTree checkPhiEntry 11 10240 = true := bothTrue checkPhiTile_10_10 checkPhiTile_10_11
private lemma checkPhiTile_11_6 : checkTree checkPhiEntry 11 12288 = true := bothTrue checkPhiTile_10_12 checkPhiTile_10_13
private lemma checkPhiTile_11_7 : checkTree checkPhiEntry 11 14336 = true := bothTrue checkPhiTile_10_14 checkPhiTile_10_15
private lemma checkPhiTile_12_0 : checkTree checkPhiEntry 12 0 = true := bothTrue checkPhiTile_11_0 checkPhiTile_11_1
private lemma checkPhiTile_12_1 : checkTree checkPhiEntry 12 4096 = true := bothTrue checkPhiTile_11_2 checkPhiTile_11_3
private lemma checkPhiTile_12_2 : checkTree checkPhiEntry 12 8192 = true := bothTrue checkPhiTile_11_4 checkPhiTile_11_5
private lemma checkPhiTile_12_3 : checkTree checkPhiEntry 12 12288 = true := bothTrue checkPhiTile_11_6 checkPhiTile_11_7
private lemma checkPhiTile_13_0 : checkTree checkPhiEntry 13 0 = true := bothTrue checkPhiTile_12_0 checkPhiTile_12_1
private lemma checkPhiTile_13_1 : checkTree checkPhiEntry 13 8192 = true := bothTrue checkPhiTile_12_2 checkPhiTile_12_3
private lemma checkPhi_all : checkTree checkPhiEntry 14 0 = true := bothTrue checkPhiTile_13_0 checkPhiTile_13_1

private lemma phiTab_eq (x : ℕ) (hx1 : 1 ≤ x) (hxhi : x ≤ 15000) : Nat.totient x = phiTab x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have hchk := checkTree_sound checkPhiEntry 14 0 checkPhi_all x (Nat.zero_le x) (by omega)
    unfold checkPhiEntry at hchk
    have hne0 : (x == 0 || 15000 < x) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      omega
    rw [hne0, if_neg Bool.false_ne_true] at hchk
    by_cases hx1_eq : x = 1
    · subst hx1_eq
      simp only [beq_self_eq_true, ite_true, beq_iff_eq] at hchk
      rw [Nat.totient_one, hchk]
    · have hne1 : (x == 1) = false := beq_false_of_ne hx1_eq
      rw [hne1, if_neg Bool.false_ne_true] at hchk
      dsimp only at hchk
      set p := lpfTab x
      by_cases hp0 : p = 0
      · rw [hp0] at hchk
        simp only [beq_self_eq_true, ite_true, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, beq_iff_eq] at hchk
        obtain ⟨⟨hx2, hnodiv⟩, hphi⟩ := hchk
        have hxpr : x.Prime := by
          by_contra hnotp
          have hmf : x.minFac.Prime := Nat.minFac_prime (by omega)
          have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnotp
          have hmf_le : x.minFac ≤ 122 := by nlinarith
          have hmf_lt : x.minFac < x := by
            have := hmf.two_le; nlinarith
          have hmf_mem : x.minFac ∈ SMALL_PRIMES := prime_le_122_mem x.minFac hmf hmf_le
          have hmf_mod : x % x.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x)
          have hany : (SMALL_PRIMES.any fun d => d < x && x % d == 0) = true := by
            rw [List.any_eq_true]
            exact ⟨x.minFac, hmf_mem, by simp [hmf_lt, hmf_mod]⟩
          rw [hany] at hnodiv
          exact absurd hnodiv (by decide)
        rw [Nat.totient_prime hxpr, hphi]
      · have hpne0 : (p == 0) = false := beq_false_of_ne hp0
        rw [hpne0, if_neg Bool.false_ne_true] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        obtain ⟨⟨⟨hp_mem, hpx⟩, hpmod⟩, hphi⟩ := hchk
        have hp_pr : p.Prime := small_primes_prime p hp_mem
        have hpdvd : p ∣ x := Nat.dvd_of_mod_eq_zero hpmod
        set q := x / p
        have hxq : x = p * q := (Nat.mul_div_cancel' hpdvd).symm
        have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp_pr.pos
        have hq_lt : q < x := by
          have := hp_pr.two_le
          nlinarith
        have ihq : Nat.totient q = phiTab q := ih q hq_lt hq_pos (by omega)
        by_cases hqp : q % p = 0
        · simp only [hqp, ite_true] at hphi
          have hpdvdq : p ∣ q := Nat.dvd_of_mod_eq_zero hqp
          rw [hphi, hxq, Nat.totient_mul_of_prime_of_dvd hp_pr hpdvdq, ihq]
        · simp only [hqp, ite_false] at hphi
          have hndvdq : ¬ p ∣ q := fun h => hqp (Nat.mod_eq_zero_of_dvd h)
          have hcop : Nat.Coprime p q := hp_pr.coprime_iff_not_dvd.mpr hndvdq
          rw [hphi, hxq, Nat.totient_mul hcop, Nat.totient_prime hp_pr, ihq]

private def witnessChunks : Array ℕ := #[
  0x6c20040817483dc211510194003c40c32061100d48354851e000c101a480d0829e000a105748ac880d200080003c840040e5226110524017c4085216320ac881d84155412c903f4016c835c002d20930818041b921631039400a84085208e1060c8054415d00271026483b4406d2012101040090419d002321a00845485ee200e202a080344183004c10514003c4015004a105f40070860e000c104c40068400d000a104548c30415500080003c85c840772255103a400c8002720d11018c884c0023208e1060c8110405d229d1055400b00075213f217488100411f0029001bd064a41d5009f208108238004b20812151c007840d520a2201c08218415d20b50017c822880e8217d0016c0060403d20f91071482340037005721ba0005041a741ab903c489b441b50011106840040004920b5000a48554421340f6903c50cc680302021108f4845480ae228b000448458802820bd20428879840d54020a008884c080202019207808054822c20e120500805841cd201210a74863440cf2339103548054408a200e100848034816820121069c00e8401540e09006487d441a1200e107548034400d204b23548804840152273203c102a680c820e1104a48038400d200d1096c01a883662273100548108005720592044081b4409320211003483184117000f10170811441f541e2a062000308138215510924002885882019102040020000f21d51057480588390217320e38805440bd002d107148354426d,
  0x469a100f483d04063221310555040a413520f1101748600805a21551065484d8404d206d100f484d0418f45ff103048600413520811013484d88066208e1035484d0403d40f790574868441b52131105ac805480ae4265900f501ae41c52012102f48a5040c52183200d083948900200e103148018808220052046880104015211f10014847840ab41f9a01008054400d20c32058887e082be20121050482ac418d227f2064884348260200e201a08034820a213510534818840150057208108078414720a210424869c400d417d905ac808440d5419f90214806041b9212d1060483f4829a20a21083480508700207d20cf08064402a201120fc88040828e20161009080a882a621a7101b4835483e82027100708684401a41159004480904093200aa0d3883e04019214e20d1086a885082006a0ce000e840fd425fa0d08807041ef20991020480684155202e1060c835441032065100b5045e417d203f105148214402720b1107448240402341b4a2a0103960057203920fa88230404521171074480d88428227f104c5216041a72205210c886f085fa437c90684816840fd226d212d8820881964137903f4021c411f2117106b4815040e52285106748524426d203520620809885be2025106b481388158007e20911013e41c520d520e188c30403f20cf1096c812086a821fb100e48118425520d5101f401d4413d20c910715017640bd0072102ac818c41b9217e103c401bc410d406a9009487548206,
  0x43a4103b480f840cb203d105f50e8440ab002d100f50542416b20d52048800a8416b20fe104a5010e80a40027105248380813643b01008400904063002320b008418817021ad1006483f8411720ce10604021c40cb206d2204c0070817c21ad10214006841f540da90134807440cb219d000b483408378007e2186100be0027212d21e7886e4002340a9900f51390836c40b6901b4811480e820d51045401d486ae44b12038900e6401d007210274830841b920c1104b401bc40ab416fa03d0811487e6006c20601031a8352214510364863040ad20c5106e4853881d621c510344831441c54070a2400863040ad20bd10594881440d9202e104c4017c81302063103f4858840d120ce10214016c8128221320be084d04135205d102d48954411f20631060d023a404543b3104f48354417d45b420d9885d04149205d101b4818c40b5217121ea082384183004c1045485b84045004a105f40124826c204d21950828841c545632056085b88456205d0021c8478835020ce2168084f44123204d1039485f482f841b0a143d225081a0218321110857800752035207b080f8410d203d001bc83f44115217d210e085784135204d20440887085102149208f880f8823c203d0017c8238818440d98016c8660406320f2108348358412d203e1017480f44135214e215c0866080d220f220d4880f80049203d22d00836881a821271013485f482862093100d4833884d2208e1018c83e041ef2145202b88870405d,
  0x208e2052083c8830143621057485a0847720f51060c80f881a4203d20d29148441a720cd20440813440a120951068482748430218321de8832040db2145103f4845c40a120d72040082a44063217d200e9042e8352212d101750642410d40e3a0e2087548408203e209d880f4817020a91033485408ca220bd10134827484744205902e4805440ed20a920661003a81ea201220cd0831040bb21d1100f4827888be200e217208034405d20d71071518ec401541999022482788451209d2034907da400d20ab213f10212404d220d20940829040ed44fa20e5084e0415520cb2092083108444220d105248288403d436e20e68003c839c44f62080082b080b4000c208588398416b000a204c904da41b500080003d0dc440a9218f10554845840ed20bd20fc0896c4155205d107148054409d21232006083c881002012200508480811820d1103b483648090200e201988034808c44e11045505ca40152012103b4846040a92085102548344400d200e20450803480ea211620ca482784015209d2039082b441ef206320b0085ac400d218e1068482888044226d1055482b48040205d219090702854e45aa1041480f840a9203d218488410413520b5202a8863040d520151074482e0409d206d103d4804840f94137902a4873880d040d9a0df480384063200d20a9903968154218110054873881bc406190415053240bb216b1003503da41354107902f4870840d720211013483b88080441e103d484b84183,
  0x4142903b514f081ec21d120781035a40ab206d104b483248040209b102ac826882e4216b215d882188990437120fa0833c8462209b102f4826840a921a1101f484348684204520e40832481fe208f102f50d28409d40d0a0a7081b440ab208e1021483248380208f20afc8054408540e59019483c840ab201220840837883aa4078a1b6081d840fd200e20780803486d240a7901b48360401520a120c7c81f0406d21ad2066080b8400d41379021483b4852b46d21032481f083f02213102ac81e840e7208e1021507da819020ce1038483f4843021a710115051e40e720cd101b50e0c860e215510385028a834021a120ee0828440b1416a901b483b4838620f2102c482f882282183102848218408540a490394849883a420b921f388354878f217d2066082d840b720bb20858869081602086206e102da40af2159207f90582406d435021ae083b484ac4337104d4805440af000f2060082c040d52012205000030409b208620e0000288248200e200600020000f43a12005084984015208620041001e412d20ed206408290400d40a1a108083d8408f20631032501e284ec21051067482604135408ca0c708618831a205d1033c82508378220d20c68824840c9208e10395076281cc434c1047482a481fe434a10435059642554118a093083e484ce20f51033c818c8360212910284857840c9204d20a9884084155209e1033c8174858621052106884b840c943682078084a440a120ce2134082a48549,
  0x43b92142082ac825a215510594813081b4408ba0cd8812840cf2049102d48228828440f69024d047e818820a220551192040874065904b48228410d433122640819081fe4106902148054408120a920b69032a81ba2012101d5175884d840c7a07291118406f200e211e0803484d0406da12d881b4401520bd101b4818884aa2073207c082f4400d2062102948148405b216b207a101b24123207321381025e81e220ce107148214846021c520988815840bd43ef1012487148488205620441062e829420ab20611177c4135416aa07f082ac827e4508102ad0226854420bd204008170407b439b211108288807820591024c82a483c520a2208f881704117205e20ff1028e821820591020481b4842a20ab2019904a64081439b2066085ac8060209e103b482f4408520ab1037503da41c54490208688288410d42f5215788178805041baa0a6c855440bd20a9206008288822a207d20dc10be4406d40dca104101ea408d20851030482c4832c40c0902ac8214407340f1a1130827840c9209d10364831882484081905f503824073211d103450246835220a220fc0831881f020ce1023513b4831020b11016486d481e82015102a482e883d12065105ac8048408520b71016513f040ed206d10274803840a1200d2050081b4821020b71005503a282a220af20198871481fe20fe100351d7c406d20cf219288434864820af20960842083da4642102f513b483b820c921c70821440bd206d20908833c4155,
  0x217d205f080984033202520c40818c84ec4165902ac81f0817220ab203b08098403f2025205b080f8404d203d100e50dd081f840cda156880f8403f203d102a48138822420d1100e48208403d21232044101e2416b402c900948120406320bd20a388118408521831017481344063202e1009501fe811c204110174846081d420cf2053101fe849840e390135027684ce42a11071481c0406d20c91013480e040454362204c0818c8176203e100f480f440af42a5204a081a0833c2085100f4817481884192a15c1042a81b0205721248828840c32061204a88174409b21551018c823881fe4088a06c900f2405d208e209c08174408f4702205510d888645202e1010480d4834e410aa06888198404d203520bb1041e87e4437ca05c081348342206d205008180815843791026483b8403d2087208288134817c456d103f482f44155203e104a480f482462085205c91830836020552090081f8816c203e102f480f4821440cda059081404117208e2085112d04035203e1018c80f483102075100d484b8405d208e2044081c8820640e19018d042a8233206f209b08110405d405c9018481b0404d411a9018c81008262206d207b88218405d4329103f507da404d409da0f9113b4403d20932082117d083cc20d91021482f4404d205f20bcd13e8403d416fa065083088128205b102f483b4812420d1206b901ea403d207b10345023a40d5214e1015484d482bc205621e91012a40ab208120a4083f840d5,
  0x207d10175000a81602012102b511448054439b2004080908462200e20138803481ae20a2101351830401544f1201188054827d425c201988070400d2012201408068806020a9100f4801880382005100b48010803440f79001480f84015203d2010084d440232065202710352400d20e72062082788090209d200e88054410d425f2024100e280402012202308338406344f52019103a28260200e1017480348082217d210810c7c4015406e90364805440a120ce10715003a400d201210135024240ab20fd201c080488068200e20870803482ec2012201a080384015200d100f4806081d0200e100548034400d2027209088050401520a91003480908074201120d988040400d40a6901f481888366201610214808481704340103b4807083ac202d1004480684021209d20d2c80a88164212e100b480644019202710194815840272016101b48090402320232058914d085aa20c320f690bc8402120af2031081748260405d902ac8070401940d9a01e080684093444c210190852847040a1900b50a0480b44046a0d7118fc4027202e203e880f0402343eb102050b6c80a821b910554807441352063102a4854081fe209b2094882684085203f202f083384045205d1027480c0851e2015103b481b480902039205008048808c40e3a011080d8401d203e201008038406d200d2020883c8416b212d1005480d880d440f6a08b8808840a9204d10034808040bd408fa07a884e08070204d1018d0e00409d,
  0x422420fe51c68401540dea07f90bd880be409da1dc51144400d434120e1c835480b640309017513a881304061a0308813481fe44c8102a484d4812843eb20ab081b4812442241013513e081e0438310274818c853c40b1a2a01113882d520cf20260843482e8421e100f481748092203e20b8880f4828120c920909030e40bd406ba0e81010e86f9449c20a210a70862e4311214a10afc83604065a10a90b0c8290409f9018d09d4858c403aa07708134405d451020e20833c822420ad207b509d482bc44513145908b083a8403ba0d2c8324404d4431214a100be81c1406da0ec100b6819842a22070085ac8549203e102c480f4403d21352122100c2815c20d920e390f1482b44024a066101ae83d3216b21b09168c8180208e2070484d4820520a11018d0172406d20bd201d11d4c405d4477209108354846a4090a06010a7c8260206320e850b984135208e210748054404d447a207f512cc83d0201220ad113f8825042482061100ae81b8200e21b188034403d20ab2048882844015424820989090484ac4340208111378400d216b212c0821884ce20b52055082888206204d20f6118a880e840b2a066923dc40d54115a038884d482d84343218908298819021b92050103f2826f42db208f882f4823c424a2085910408370206320c7c80f840d5203d217210f28838d20862083d0dd080e8205d205d90e1486ba425420389204c81104576201e109448244202d20e190bec406320852002880548008,
  0x41d220694821883d841e220bc500d2806843d8205a10860836320a2205010ab4820440e0a02e10d04822442f220781086080b241f0215e084b840d544c8209fc805481c442aa202b881b48279201220d8d01d6821c41e8207a90ee081f9200e216988034840b205d20f6913d8401541e220e4d08bc81d520a1204e11998400d41df20441138040bd4540216bd0b6c828f446010324821482992015200510f5481f8208e20040804883a8204d102ad0ab8815442f82070c803885be200d204608114807443cc100550b00851443d420e59091c82ca452e1003484d481404408208a0817881ea20631028480f88168203d20d2d08c8824243101035481b44085205d21a01095881c820a92065882f4837820ce206350c5c80ee42da20b4482784063202e20d490fdc8188428c101750a04406d21c520380827840bd209d213ed0672410d204d102350fcc835d40cd9013508c840454062a034082ac84d04489102ad114081ae2063212cd156c40cf4480100f4805480c242f2103250dd0832720122050080f8801e203d2136111808158200e200608034811820b12005109644015424220041001e817c4477203f11098400d42f2201d10ba4406343d4205c909348104204d101750d70816c2129102850d8480ea428120fcc8054825443eb103b50b78406d201210135123041354417203b8818c82bb200e20360803482ec4241a099480f840152012100f4817480e0446820d9900ee400d200e208c080348318,
  0x44c8101750644811241ee20a4080f840bd203d20d24835484ec439620111023e85192063101350cb482a6433620780805483a14390102ad026281cc2012205d900664063426c100f50336c03c200e1017480344085426820e610fe04015408fa05e504ce82c04256203490d08400d42621013506a08354433f301b10d4881d6204d20a990a10406d40e5a0fcd0778863040e3900f4835481514378220a10b188148423e208d507b480b441a620d0503968350437820545038e406d209320b4c80f880a8203d20660818c8290436c104d50908854340cda12490da4416b426f306d88174832141ed20781136c860420cf2061d0da4406343f6206010cd0808c41b4101750fd88317208120c9506c48336423c2020882f481644360206ad12988161416f901348134821b208e20f2902b2815d4238215310dbc8070430e207b511448161208e100f500d280684090a034902da824420d52055111ac40d541fd2083c82ac824f203e201e080f48681421820ccd0bec81c140b6a096c84d48444464820451070482b020a22095481888066438a20e808354843840909018d0082816741c120b19019a405d40a1a1ea10c5c832120a12069108548604201520140815840d5208e103f48048404d405da16e10286818a20cf20110803840d5200d201008054808c40f6900550f50403d2012207410a78409340d490035006683ed200e209bc8034834120ed2040101fe401541e82055082ac82e541cf102050dac400d,
  0x2019208f5065c81404151103548058874e20a220d8d064c81ed41dc208f9083c823c42dc100850fcc80dc4229204fd0abc83d8206d1006500ae81fb415a21c5d1284820f4106a0a1507b4824143812050c811480c841c020455035283ab202d319c907e4813e4164203a080a88110411a902f5058480e2202720775168040d541f4207c0809080b02023224c082148100407fa07a10ae440ab433020e20805480a441f021c988070838220122054480688414202e2102c82ac8194200e100b4803481f040e8a08d501824015438a20cd10754402320ce22ca1086c400d20a2207888134404544141021482ac81d044802114081b481e9403da0c810dec84e042eb311d103a28242416f20d990aa0837020a22102d085c821041a0101b50d048401203e21c2080f4818b40d9a0a8d121840bd43a720aed070c83d44618210b108fc8286206320351070c81a9467220d49035a824242441018c82148173205d20a2d0f24405d4038a0bb10e60826040c0a1c990cf083f94244212990f248528428a20fb50a04404d421421ae88214825020632089108d48228418220b5504928248204d223a10c00403d205d208d5030241354312209408354832043401035481b4846b4124a09210ffc848020fd201e102e281b84235200790c90406d4115a0b4c80f88018203d20aed0a848014204d20b2c81b4801021c5208a483c840bd418e201810456846a418d21e31064481fe419420668833840634098b01f8835483ed,
  0x20632090d04488aaa45be2114508d481644130205b500e281c1205d214010568851f419a20a0502b28145411520c610b948208411c30319118880ae411c20a14818c8145412421339046483ff4190210750bdc413541c4324e881748302204d20079070480e320d52120d09b48018426d2128501b6801442462039502da80104007a072d090c84b042242047d05f881dc42402047d12fcc57440a9a0c0880f882e2203d214dd0a88815141cc20b71093c82974176201d1096c8325405ca0eed08b082d3425e21429074081c04085a06f50954406340a1a06e8835480f1203e1017480f4c6ca419620f5506f48030421b20af100ae80f1424420e590710802820bd1013506588390208e2008906f48020426a1018d09bcc6dc416021b6d0e1c405d4188100f48054819b445620979002282bc201220f1483388378432420e3484d4404d200e202108034818420ab2060904f0401542242071d04e8828a41392052905e4400d41ed2120d09e48198429a225308288806e414820db104f481a82015212b5111c85a042b82019080488207415d20570823883214235209b0803840d5200d20161058282df42b8100550b6c80524226207e50cf0849842881003482f48074422621e790ae083db4085a099d061c8151414c2099c8054826c42562067d07408268201220f3d006e8108208520989061cc0cc200e2058c8034823e2021208f105384015208e2052482ac812242e8104d50710400d20d5201d10c908294,
  0x41aa2066104c4400d407fa092103da860641b0205510910812143de20b6d0930c4902063310990ae0830c42ca2058104c0c482439f207e1047c8285205d2048d07b480ae202e20a19047c80d9201d203ad047c848d411e317b50f3c80d1426f20521049083bd416c210690d5c835d40e8210bd0a984045412820ef505e4828f204d2075105c08195412410075067c822842ee2063c818c80b542ee2072109cc820d40e32044107c082d04213206cc8174820d40e5104d50590820d4199201d080f881b6203d2040101fe824844ec206c1076880dd431720d8d10a081a940f8203748114819b41ec20f791c5c826f40f4207bc8134406340f8207bd00ae815f40f4101750cccc6ac40f42099d03c480c143d42055103c48247417220305038e81d1204510135058c83a242522051d058c81d1203e20e7080f480e84235205f109a88109202e100f501fe8393450a2297108108172428a204410e4c80c74191205b119d4811040669018d068081ad41492054d0c48405d41792040101fe81ad4279204fc80b881ad407fa06c50176826442162072d0520404d20ce20435081c82df213520441084c8384427020e810938813f4216101150c24403d41b82040d04fc835a422e204010276818142c720919086081194107203dd0a98824040b6a04c1050c81814121204850894817140d9a04a1012287cb42192049083548230426220d6904348171408eb1a29085c851342f420c7d09108170415720bb90d04840b,
  0x4092100f50248811d442e207f90480811d40d72047506b481e540e62120c835481114118103550254811140952044504608390415f2050d032c82db41b620961036882a121352054d03a0807840b0204008054c72b40c4215250558816d2012217ad031040d5421c20d851040843d200e20198803480d541042050103ac401540a420654805481b340eb201e106f8400d20122036d051c8360418c2036c80488050200e202a0803482a141602042480384015200d2050d0604804440ac100550344400d206320e0502b080b441d4100350604c49a40ee20241028680b9205d2014103b880a8448d202251d3481d0417421189072c808240b22011105c4809c41742010101fe81c4416e2078105c4815940e02042505c48090416e201c10066808c204d207b108c081474034a01a1042486db417c2020902d4c50c42b2212cd0f50842340bc2075508108276208e20bdc805480f340d030971840680702012320f480f88095203d2025500d28068200e216bc80348154416c204150ce440154020b0c1908f080cd42a1207811be4400d40c2206e103044063410a203d50308814040c1101750ad4828643c5202ed0bf4c47541e22042d051481034103207810082812941f9101350514823a41192035d0514819a40c72060107d080d740ca20595044840d54261100f48054838940f7207650a8c80cb201220980833880a3413420c3481148110200e208708034c46c413420f1511ac40154134205dd04c48176,
  0x205d201bd044481ed40ae2030d01848341407021110821482b941282033504f8804340cc2017d03108159415f2016d039881c140682035502c48181405c20bf5017080bb204d20a990164828640592030d0184804940fc20bed0310817140fc2108d03f0809940e82040d02bc8474418620bb1024481ff414d3097081b4c3dc20d5203dc80f886f9203d2040102b08339414720781083482a14109209810834849540ea2035d06e0809940ea201dd019483a040aa207850b28406340e42032c8354812f409a10175039082bf4124a01cd0354807340de2072d1908806140de102ad036c813141a910135036c84384074201dd023c840140d830f9501c4811320632054507bc80594165100f501c48341426720c9507bc8244205d206c507bc806142b820565066882b9420a2066105f0408540762072d01d88495423a204150c9484fb407c20781050cc1aa407a2094d06cc807d41502102d05c881ed204d203d50540406d40be2039d04a480f140f320414805480e141142168d02e4c94c201220d050744806540b6203fd02d88341200e203d48034838e40a4206cc80f84015203d203fd03d4809141ce20b2c8238400d40dc202c5045c809141382055105d8840b41c220de104e0810b4124202dd0b7c4063413230e090396831741c21017504c881c14089204ed07208071208e204ed0334813b42312050d0d508071409810135072c856140982026d026081d0409420601048c8244409220f15025083a8,
  0x403c20ea1072c8093401120e05004081fe403c20b4501c0810b4013205b501d0c5da40b82045500cc83964069200451c8c801b40302016500cc838e201520e9d012c8013403f208e4804880cd405a20781033080c3402820e9c80388091200d203fd040c850f40421005500748017401d202ed02ec814320851003503d48311402220db10150845140202048d011481fe403ba00cd00dc8110404820d81013880714046200cd0408801d4032200750098c1e4402520fcd0104810040462042501188091402c20881047c803f40b42078100a482bb4041200e5015cc648206d2012d02a88488450a206610b7c8069403430e010c04807740382042d00e0c34440a82009501988069402f200dd00d0c624406021144805481c3416c102f501d48045201220185072c8029407220e15032c820d200e211ac8034c27a403530fc901544015406c2056482f481b3405520a650200400d4044209a50a78804140d7201050140834140402066101ec802f40f8207bd04ec8723408c20551017c840140f4206450264c46c4044207d5016c849240cb10214805480ff40402060102288451201220501010083f94090200d5031081d1200e20fcc803482da20a220b61023840154582101b5050c8281404c211d101dc400d404a20fcd012480cd412820ef51b54821740822067d0474814d40702021d04748055411d2051d01cc81ad4073201550ee082fd20632044103288456406820fdd01dc807540ae205e5044483f7,
  0x4089205f502b08099204d3184908ac820340922074106548151417620ce504248075403c30d510bc8845140cd201bd046881a440a420a5d04c0811142442144d0320836143412143c80f885af203d2017d00e8c28a40302016d0330848d4190209d503fc851940c0209250490832f4118201e102a8810140282061d019a4063405720a2512308105417a1017506b4805740222066d034880664020213ed02808260405da018102c080f540801013509908168208e200cd0334c40a4063207f907b8816d41042014100e8816140ae100f504928248405d203d5029082fb414820111042c815041f82010102a881ab4093210e1054c80b940eb20c8500e881e040d42032d00668057429420c010a8481a74115a0bcd02d08138404d2068502a6819340ee204c9020080ff407330ae9092480cb403c2099d14888057408121525057082df45e820fb502a040d5410830d31065883c5408820ead00cc8118403d202ed051c812b4030207050374c8ea414421255120c81cb4080203fd027081c741743236907b48104402820fc10170806341482056503c08198405920175020080ff402221be5072c823120bd2099d024081e541b6203b8805482514006201350014c5592012200cd003c8005400c2105501c480e0200e205248034835740082003d0304401540082003d0208c27e421c315c10078400d20ab311e903d883f940aa20a15023880bb40dc20fcd006083854061a0309095883c3401b20a0082888073,
  0x40882029500c083a8409f20c0514b881b3412c210150444c3e341643126d04988465403c202f500a08153429120e59030cc09440f420c5d034881ec41a420e390089164840cc20ae1008080ab412d20d8d003c86cc403030af51a34807b400c307510cf08033400a20dd50180819840082003d040482d5402820da50414814741ba321690d0480c54102208750220c10a4022206a505a8826f4020202150328818040a820fdd050881b8410820fcd014081ad411c200cd02d0c25240ea2054d03d480cd414a213ed05e48249403a201b5082886db400f20ad5086081774130214dd0030c6a542ec202ed0028c20440de20b7d0020800f40f620ffd021c819040a0467910b4083ff40902015d0a1081814124200750834834b2015300910270c318407e307a8804880f7400f207b50c0481714302205d8803884cb200d205e500290c4f4082100550020800f44e0201550240868140721003505b0809f413e309a901bc816040dc20fb5001884a14005304310010812f40be2001503fc82f84088303190828c2e84080203fd02088145407020f0107bc814840b6302e903d8c2dc400f203fc835482e44317213ed0030810040683149500288131407720b690020800f41fe213ed0a98c29220632030d018482ad41b82072d01c0c1d641082047d03c08179205d2146504f8838d423a20a9d02ec82bb404c20e3501a081e3404a204ed012484594138208950370c1b2421c214a1074480c340612021d07b48495,
  0x41d420105057081592012200cd08e880d7405a3114d094c81cb200e30b14803481544022310d503fc401540202072d0fccc0da41082071d071c400d409130561010880cd404e200cd04888140416e2050d0264814341cc2099d099c8519404820415030482df4046202ed072c82fb4037206cd08888078409020fdd0104c3eb40f6203d500c8c77d408c209bd087083bd415e2091d06f4c34a403c2019900b0816540383145501cc806040292042d17ac806940342115901d0804b4588308a900cc80d740572091d0560805040302050d099c8100407fa07410d0480cb41b0205b501dc80374151310990428804020452071103c08294448030971051482f34070200a5025880414019a0b7d099c833f4020300290164813f417d20d2d003c8267406820a150288c02a400c200cd0334c014400a20c950338814340082003d00e886f940c83007117a0820942582050c80b8c022420830081038884bf42a620b050cb081ed43a2203ad066c82ad41582024506488258407b44fe902ec805742611011504ec82ad414043645033083f040aa208c5120080994285201cd047cc43c4085301b903fc83c940b020c0501b8829f414a201c5036882ad40a030129030080dd429b301610688828540f020f250d74805940e8307e90190c15040a4201dd02a6838940f020fe5079481a940e2301a100f081e041c72065505b480c1416c304e10474820d406d302d90160806140d2204d50898826140332101502a8c06a,
  0x40f62071d0fccc23c428b20335050c834340c83036904c0818141c430c45168cc3e14150206010704c10c43d8202c5092480bb412830b5904a0817142ca20c55050c824941242092502ec836f4366204ed11acc49b4105300a90218c5c5413030ae9040883814098315950224834140dc20c0d0924c01c4094300690484855540922055106a4822b41382071d054c811d413f20355042c807840cb20d850520c4e24132215550ba4811140a420515033481ed4128209c50310c1e841952019901a4813140c820c5d07448060411a208ad0fccc54541ce204c5053080cf45fa20b55048c83ff43072032517e8805040693081108ac826743d5301e902ec811f405a208ad0f48804441c220ae106e080404118204410a5c81e0401d2036d02b0834141ea20d2d047083254019a0925016882a6404e2040101ff1b6a414a202850a188249412420b6d015080f140482072d199881cb404620075127081c740a4203c5013880b9403c208c50104822b43c220c550570c0fa440820c5d012084b940d2208ad011910f941f820c5500cc8089403830f9503ac84ec40302072d1200806940342050d08d0c13c441420fb5007880cd43ed31469064083a140282150d00cc82a140ee30b15006084294030201a500d0c61a4022202ed0050834b40202066d02b88180401131095004084014028203d501a4804140b8200cd00ccc22e40b420911071082274022200450374c5a44020318690510816d43ca205b48054836b,
  0x40a4208c50514c0c6408d206cd0dbc806141b0211ad06c081234074317bd072cc0ba40f02020501c4c11c41bc20b4d071c80a54052310e9037085af433620b2d1440c33d413620705018881ed4134206cd027cc156446b3067104c4c2ba41b020b4d04d0c09a416c3105507c0c34f409f20b2d056081c140cd305110158815344c230c090444c3fd412c201ed03208109410e20b35066d146041c7305a9072cc5e2426120e75047c81c1411e20375071c809344e0310e90b5485af414a308b50478c34f40bb20b4d06f11760438a20a150178809140b1202050e2882d540fc305e906d881b344c22030506a884bf40d520c0502c0c10a41b6216bd06c0c6ca40ca318e5082480cd400f20fdd1680820d412420fcd00308071417220985002884954108208350020800f40ea202ed05b4c5cd406a20235049881fe412c205dd1650826f40cf213ed098482ad40f8207bd01a885cd42f82072512ccc03240c92102d03e081ef401d300b1036c842940f630ce903d0c295403c2078105b4c44140f120d750bf4c5454128301f1064081d14276309050c40824941242073500cc83ed424c20075126081ed403030b8505b48153416c20a050840836642b020fdd1200809f410520bc5105082a140282083d01d8840b4108204bd05f081ad40dc214dd050c8451402231dc50594c9c34020206b511ac821542a2217ad02e4c31c4080203fd044881c140a1200cd0fe484014263206610828c72a41632072d03348543,
  0x40282108d00f08267432d315d50854c14441c230f0d0070821b4022202e50068c4e54020433e9070884294033200b5146483c540542050d00c0802740eb200cd05dc802340422071d02b0c49a404e20d8d0410c43b44ce20e9d00a086f941c42085d1be4826f404820f3d06b480ff4046207c500dc83754108208c5008081cb41ad20dd5010481c74032304290150c31d42493140505d8803340903204d0488c2c3402c204150138c32f40383055900a48159421c206610fdc806940342012d0120851940f6203d50118825d41d420f3d08e88235408220885015c86f9404120a850d2c82214093200dd0380c29f4390303690294c77d4057204150e58805741c83031900e0802943ff208fd06308041422b201a500d0c43a42f3203d50a3c80cb20154334d0604835d42c8207fc804884834096313950888c369418130da480388453200d2055108f0823f41b6100550870c41f403a2042d052080d7417410035018483a741b020105030881e140c12050100e880cb416e317d50de10a84408420aed8c20829b40c83126905b882af422f2015d03a0c2bf4093206a50420814344c2301e901ecc22e4301205950388805742273036901888099415e304290244835d41cb206c5062081c141c820aed057881b341c7204410a10c552406e20c950d80c67b408120c850158c63340b0209a504ed1394654b2040101fec507416c201dd03fcc4534064207b5072c82bb46f944989144cc21d41b621a0503508093,
  0x42c8208d50311071e408831a29049880cb4122202ed037882bb4128312f5033481cb40db20b4d084081c74080203fd036083f340c82072d01f0826f42762071d01e882a14088208e50618c2054261207b502e0840141b32168d06c480e7416d30c690498835740802038502ec8297408820d5d0924c3e3433c309350e1880914262205650fe4c24d41303031907410f924080202450e9cc34e40b0207b502f881534281302e90408c45d41282070503c0833340b9311750e288249412420ccd02d880714672209bd05a0851940a420405050c80af4165201c50c9481f940f5208550e608375423e205b50c84820f410532335083481f94528208ad0408809b42202075516f8c545420d20c2509d8c43c414320c6d0704808f41142041511b88243413020fcd8bb4813b44f8206d50540849540f52072d0d8d0ae4423a203d5026081434128206cd0330c04243252070d02508249403c2050d0248c36b40d73072904c0827f4310204750580c03242a8209e507bc81c343f0300b100cc80d7414a204448054820340302144d0b04c2452012208ad04e080cb401e2063506e08191200e20bdc8034c09a402820d0504c84015401820c7d13ec8191413e21be50828400d40142072d09250b5040202071d004480cd4010458e902a8c34540e620645030c82f740cb200cd8f34c07a402d2140500cc801143f9202ed00a881fe40304431103108299402720a4508e8c32d44b02054d00908291402331b710460c2ea,
  0x408c2067505b0840b41f044fd501a082d5409c20a5d01b8c27a40dc434a90264c19241c82061d013080c3407320f3d0128c26f40492015502208143429b30cd50190c30f409020a5d0748808740d73017106388339408c2054d01dc80ff4194216bd08d4823542dc309c503fc833940c8201d501608161407020ce50a84806f4082202650498829741b0202950170c21d40e720fcd03fcc22c4059308a90310805f41a82094d02ec805b40e120e4d01dc82b941432030d01850b0841c8206ad071c82d540cc2090d050c80774070201250400846b40b02094d838ac02c42a620c850b2c807b42e22065d0300c25d40682064d1998c19940c020185072081ed41724182902b8c22140a42030d018480994105208f505b482534130309350318807341b03097104a08281411d20e0506f082534762209250490824340c03043113090670410831bd902a88249412430ea902e8824340f520165186081c140b74202106c08099417c20c5d024481c140cc30cb50280822b40c020fb509e882cb409120855914c806142bc208ad11d081e540f63196907b4c4bf40aa30e35061085af40c0310d905b4c235416c201dd0398c34b45be2041503f085fd42313102d0c0c81e540a0209b5050c83f7430030b35038883b1409b203d5026880616331209b50c60c36b407420b6d0690825b436120c9501c481b3428a2095501d080ff40dc2079503a8825b4071203fd115880cd41d020955056480d741302079503908537,
  0x41dc2071d0990c07c4080203fd00f084294226205e50520c4e540e8207d500cc823542be3076d8c34c1db4030209250490c5af403330df501688247450a209bd00c0851940aa30e350d508231402820d8d0150c39a427f206cd077082c140572067d00a0c2af4022205450138822b40202094505e08393405a30aa50088c54541d4203350080c2924282200cd01188423405430d5d0d74c52b43c2311b502a880334041318d502e080bb404e317150a69158e41c82081d071c81ed429a2082502c8816d40483013100e082d5404620a8d0600c09a4088201a500d08207421c208c50104c53f412c2081d02d0c44d428e316a5074082bb40d2203fd0a20c3a541b620a2d06c0c21a4038316d501e0840b4175301f10fe4806940342050d02a1098c42b82054d07d0821342a1201050220c21d4060209cd030c81cb42b831095074081c741d530629102cc345408720fb5027080ff42b8315d5019882fd409920d850154817941a8308750300804140e8205e501f883cf405020ab51230810b4108214650240c0c440e230f85030c82fd432531015023083c54075208650888c42d40554128901c883f94044206cd13b108a4406f20fcd0140815140403151501b0c6b143042054502a8c40540b420bf5070c81bd433620c6d02108225409c30a490500c1f941592087d0110c47b40773119502808393405f304310100c63540a8205b5095881bd405b311d501c082d34090314950aec805541b0313f90b0882cb,
  0x41cc305690280c57340223197503fd13544020205b50a04838141592072d029082d541882071d0520c2ed4246200cd0621042a41cc20075090c811943862099d03d8c15a419a204650330810140f030aa90ccc81a9644130ff506e082a74366307a505e48231425330ded0220814341092099d054cc2b5432a30ad5030082674253317bd0b4cc4dc423020b7d020080ff436630831893482df424930a8d0c78c2a3434120ef5076cc1f5431e307e9037082314325306a5090101d8423030e558884819b4243208e598f0c395415a30a2d0900c28b419d20c6d02a883254130309690a28816d40cc2050d14b881a9403c208c50670c25c426d3140503fc83bd4128309cd0320c27342a240f1105448249412430d1500ccc0c640c03079105b0826f403020335061cc5c5425b307e908ac8237403c2090507b4c24d40bb2050d0450c21b402830cb506b080bb4297208ad0351025c40ff20a1500ccc1e440224188909b084fb40204263102c0c205400f20c6d06acc09a40aa21005003084294276200cd002881a9402820dd50020800f42e5307e503c0826141a2307c50290c1c34022209850820c1fc4020308950924853741d0301f10bdcc07a4164212550820828f44ad200cd054c82bb414330765058081a940cc207a5064cc04c438420b55070485af415d3026909a8c545423a20d2d07e0c3b143a22099d0584c23f437030971039881a94088306450a84c2454384206a507a083cf403c2072d04c0c1bd,
  0x416c2071d046480cd40c0204b507c8c189411920f250a60c19c420a2074506a482494124306710828c21341b8202ed04c101ee420420d050888c3ad43f7407090811104541d440ce90404c6ca41002050d04a083bd62c3310b5050cc0f14176208ad0490c2bd40aa206b5072c831b4210204850b40c12d40cc30bb5071c82ad4423207950d04c19d414830df50b28831740a02066d0420c457422820b5506a4822b41ea206650b28814f40c030dc9050cc1a1433c30bad0658c6e74160309711230816d41b6206058650c14f41283107503c081a7419030ded081c824941242068503d881214216205c507e0c175621e401c90620812b408820e050528823541303126d0840c6e740aa30ce58a108215435c2102d0640c12b4080203fd0b54c20f4128306750a5cc53942c02072d067c812140a02071d0c5cc2d643ac3099d0bb8c2674176205150ae4c10d438131015037082314160313d50ae082df4203206fd08c8c149422e30f55033081cb419f204c50ba081c741762099d04b0c1b54121405c907508303635120a850895008e40cd30c190ab4811f4088204350300c10f41ae308f50320c4dc41cb30be904f8c2314366308c50720c13f403c203fd0448c4bb43d420c850b208163435730a1503c0c11541602067d0d5c840140bb210a500cd080c41722072d06f0823140302071d0a98816d4290203c502a8831f416c31df506d8c15541962045502c1013040282099d0420813f401d20a1506c0831b,
  0x414f2074505b880f74618304b589ccc7fb41302030d0184826f4179302e988048181434820465098081ad4121300e906c0812340dc2066d0330c1cb428530da5060881714124208c50578c4bb4180206b582aac25c4348205e50704826742942054d108c81c141d420aed0300809942b230a550334835d41bc208d508c5052263252072d067c818140c82071d050cc15641b62071d0d990150412b302e90484814542b2301e90560817141b0206050d20c1094145201dd07b4c525423720b5502ec817141512037502a88131417c205c50ca083f74261306958a3083f3411220c050d98806141b630a35058cc1ad40b02047d04d8834b41633055504d0c18d4149203050810814541313151505b482494124203950840c1db422220d8d03fc814540a4301e90758829741122051509308131403c3063505c88121451c409f10ad0834b6026b11350ad48131416d2072d048480f1411f2047d00cc820740f0401110bf4c0fd4030206a586a4c17141ec2047d07a881834190409d90200811f410d205f504fcc4e740284055109f8819b413f417290a8cc0da419b20b4d0528c2d340222050d06a485eb40202050d07b0c1e3417220b0587d080f142c12083503fc834b4112200cd05b48101416c3188508d480f142fd31269045882434115203c50ce48203400f31d6588f4c17d41f2206a50030840b40cc31571002881ef40f02066d0020800f417230f4503d101964130305550ce4816d40f12072d04b10206,
  0x40d7202d5008880dd4030210a50080c08341b0206a50460812f40f7306710f7880cd415e2120d08208033402830e950578c71d40cb20c951278c345418820a15092480c14022202ed06e0823140202050d0310811340d2206cd07a8c5c54183303f504c4c08b4154200cd0410c0ed416c206cd0514c11f417d310ed0368812f414a208d5087080dd41a9209850514c159432430565030cc5d6414530625020080ff4212204d508e0812141bc312d5047d0680411e20c9502b08113413420655070880c141b63039503b8818f4136302550678c3ef40b42065504d8c10541b0303f504c4818f422241f2908c4c42b4131206cd0484c4054294309fd083c8375412c306e50380c27940a821555038907f840dd20c5d047c820d411e207b5050cc129623d2054d0544c1294354304a5047c815f411e3042d0580c10b409c2054d00f0c26d41f23045d0264815f40e5302691260c11740f8207bd06b88109439320f1505d88147403320415066c81a940902053500c0c18341d4207058684820d408c305f50308c21d403c203d50a78823541a72097500a081d1410841de9066c8249412420835063081634082306850088826141a8206cd0080826f4030207bd03c0c28b425820595040480d740f43007113ec803340f8207bd01dcc0d14028208ad03e080cb40f63034506a8c54541c72054d03c481034022405a105b481d1402041f210960c1354198210a505d080f741b030bf50f1481d14068200cd06f0c0b5,
  0x43692025506a4c04f40d93074505e8c387413020565020080ff41c2310ed0860c0e540b23067508acc08d40d1316ed07b480cd41e0205b502f8815940b2302ad0744824940e02072d02e0c09940b92071d0374815960db202ed02d882154317211ad0619130841ce2083d0840823141902033506b4c1fa42d5204150c40c25b41c2208ad80da810540d0309550334814340bc2054d03e880bb41c2203d50860826740b530071070880f541d020fb5079082cb414d306050b18810b41ea301f50990813b40c2301850304c3ad4147308750374819b4163305c5026080d741762042d05a0c59b41472035d0250840b416530195024880cb42d52042d03e8c48a418c20475071c816540b0207e5066c816d428a208c5845cc1a1422220445845c810b61173110509d8820f4242204a50604c06b41bc305150620c24540a441aa9054cc06d40c22099d03050c2c41b62072d8e94811741b62071d0900c13b410520fcd0328c32d41742050d0408c071413f310ed05c4c1c5417931dad033081c3416e414898250816542c231175063080db426c2048d0604c08f41b93033d08c0817740f530f950924c0c9415c3185504e0c53544203044500f082314181203ad072cc1b9415e2066d04c9054e4174314e50428c14962392036505c50216403320c0d06e0c09a416e2034500c0c2454103203ad05c506e8403c2099d05e0c0a1416e4217904708177412331a9500a1066641192048d0480816d41b641d1100cc8303,
  0x409820d7502ecc15542c12023d02d883934094300750931037e409220a5d81e0c2674168206cd05b4811d416c308b503d8816d40b041d5103a082ad4276300e581748111413b3012d0a14816d42123019504c081ed41ec30d6503c080cf40dc307158554c0d540a4203250238c0694105300dd04a0813b418a30d150408c2af40982072d0298c08f41502050d0260819b4094207b580d502924092203550250c22d41682050d0248811d40b82094d059481c140c82036d0581071041142028503d48111411d30ff5042cc05c41a9204450c110852412941b01050c815940cd20ae5042c80cd409520b4d02ecc36d41382054d0320c22d411120b2d083480b9417620355043880cd4132202ed0668819b60e730325054c808940b020c6d0520c1b9411730175030082d340bb202ed05b4c2af40d72036d064082cb423a30745035c80db403c30135048c816d40a43055503f0c535412020a0502c082494124421090835004040cb300f500cc80cd413840b11032c82674030414c107bc80b940e62042d0310c36d4132202e5029081cb40c4202ed06cc81c74028208ad03a8c17d41952050d039882d34222308350280c0d94022306a5039082cb402030369074082c1421c30269048cc3dd4104318b50378c0474120200cd1004c6a540db30ff507bcc07b4122206cd0360c1ef45fa302750710c63f411830bad0744c0b540f630e290690c07c41ce301e987e0c6a541a82048505e8c0c343f22099d03acc59b,
  0x40903122903c0c26d42002023507488073408c30cd5050cc02a415c201050444c32d4080203fd03c080f740b1300f508548483406a30071033080d74082314950244c26d40ba20165083c814341302060502dc80cb4108305590244c0db4294438b905b4c5c740ca3050501dcc0634128205c502bc806140fc30175822882494124311d507b081c14070314f50b08c13541d43069505b48249412430135044502b240f62027d09a0c0654068443e184a4810b407930cf50438c0bd4074208ad0330c0d540cf2030d0184809f409a20515030081c14074208ad04c0823540c9201f501c50ed840e8414310528c17541e820f3d0280c3a540de204c5023c830340a030c75036c83a740aa2092501d8c09a40d820195050c81b341f943909099c80996004206cd01d8c00540f63038502a883cf40dc459c90840c1c542a8204bd8054c0ad40ea41001050c822b407c3003d03a8c00f407a203fd0220c01540e430369048882fd40c8201dd0390c00d416d2039d0334809140de2044d020080e140be203c5036cc00d40a1202c50448809140d82071d02e4806140dc311050360c04540b6202c585ad090c419b2071d07a083936026a01e5056480714080203fd02ecc0214108405890788824940b041281071c8071601ea02dd03348235415942a31020080ff4280202bd0c6cc0e740b02054d0484c203601d30385021882bb40be30ed5042080ff40e6204ed02f9048240f62026d022481cb41b6208d50ae081c7,
  0x4072302ad071c8057403c302ad01bc81a940f5303460e56c3c3406c437c90938809940dc20305030cc31d40444110900ccc1cd40a830eb50705020c40302092501ecc0da428130735056880554084302d5017c84fb408830ce51260c0854028206cd016cc12f409c201dd83a9022c63eb300fd0264c2134022203fd04d8822b402030e9504d0c06d40aa408910888c06d40d731585017880554090200cd00f0c113404c2048506f0c025404a3180d012481c340a030c750368c1cd41ed208d506d881a940332021d0388c05d409c301b500c102ec4082302ad02290bec40b031dad0310c2aa4429431c98714807540522033500a0c3ad4140201bd0568c0ab4090422b101dc818f406930ce50088c03d408c20dd5008080bb40882017d018880a540702016d072cc03f417c2054d09a0803340c0300650398c5134073203fd07e0c50f4068201ed0168804941b630215015881c74172207b503fcc06d414a2030d0150c0ad419b309c501dc815f416c30675027cc29741c1201ed0138c03f414a301b503e080934070300e504ecc13540aa205350120c32d409f309350118814740f130f35039cc17540592020509a0823540412070505f0809940a8446e10384c06341102030d0184c07c40f03017507948483605d4370900e0c23d412c30bb505c8819f40ae201a500d1031c409c3013511d0c0cf407d204150264823540ae201dd0404c1aa40ff301750474c34541c7206b502c880cd413b203d5050c8099,
  0x4020200b500a0c19c403c20b5506c0802741a83031500cc802341c1200cd008882ad403040d390080c639424440c49012cc57540dd20c6d89a8c015403030e5512988033402830cf500ccc00d401d2072d00a0c42d40422071d02a88231402243ccd01a4c11540202054d008912c4404b414890080c7654022305b503fc81794020200cd00dc812140482007505d880334022202450108c5454032200cd04490704405a30d950104830340c1413e10168c365402c200cd82ac80cd40543087500a4c5bb403730915015081e540382012d02808109404e201c500c880694034202ed0138c3e360a2205950220c05d40482070500b0c5254046200dd0120c4674029407010118c0d5414730d950104804b403a30db501208029404142715011902064078303358288c38a40b820245015c804140383138d00b8803741f83100500e0806940343117509d8c0bd4122201a500d101ee4057200a500e080ff4082408f1049906d260bd201a500d10b284066201c50320812342b9304a508ac81a940f03051185acc087406041b0101dcc76560f242a1905d0804164b54229107b4c11740d2201050c5c8267403a301d50294c20560a22054d0154c06f4066201050de8819b431030671021cc0154050304f500e90b2e40603102902c0c00d414330cb5030cc05b40aa2015d00e8c177407e308150578c06d82e3c18090408c0bd40442042d0154c0bd40d220375029080574040407a101d4c3534050208c5094cc349,
  0x603e30bad05a0c4e540a43126d00e8c42d41653092506a482c14172314d508408101422b3051505450636410842a1905b4c49b416c3018d0e4cc27f603d20415048481bd61432071d088880574088304c5003cc22b419a20bf502e08163400c203d508708285400a307350540c06340082003d02c8c11f40f6301758d9904304112206f581b4c03d4122205650dc0c42d40c0202e58114819b634630135056480d743d4315250808813f403c30ded0800826161cd2061d07b080cb641320d8d042482ad43363092506a505c063c330e4500ccc08563ce20c6d89c0c0e7403040b41050cc76b40dc302ad015cc28b40aa2066d84a4818743932046507e0c4a74028411910018816d4005436b1001080cd403c200160b130548402230de5003cc1cb4020309350334c045400c404c99118810b400a202ed0030c08540082003d0028c0b7401e205850020800f41603069d03c0c0af4128319450460c1a140182050d084882494028307c50528c06d401420a5d02ed003c427c304710044c09b401030db5977cc2eb40203087508d4c0d541b330cd50750c08f40e22048502b8801140b0200cd8090c5c5403c308f50410c1cd414830cc519c9016e41cb206cd88788253402d308950721005c41c742f9100a8c1cb40a420ce582f4c1c74027300b50c8082434190305b50090c027402331d959360812140334118901d1007c40282094d00c1024640712099d0070c2f5403c409010068c1494022208d500f102e2,
  0x41f8427f10aa0c00d417230c3501f8c46740cb3126d9a950f48441a30e25023081ad40a0420a9808ac2bd41642054d02ecc36d407530575058510f463913018d01c909de41d631dad0208c05d406f304d58814c765600e30e7501b106f440b03153d86f0c0158ed8308f5050cc04d4208305ad0390c00d4077416a906a08181410830e25821103c2408840f090378c03d405f4202d01c1032040db3083595148171405b422890360c23d4080203fd0220c42d40f030af501a1058c4130308f5072cc37b411930316092ac19c40f6404e1020080c3406140f690d98c1ef4128313d50131099262d24345101288249404930a750450c32340d7311dd08c8814541bc4048109d88087603f30c650960c37d60e73182502f8c1c5410b307458bb8c22d413030b150690813140b9201d58054c09a403c30d1502d8806f40dc30b158160c3234128204150310c04540cc2047d8034824941213029500cc805f418820d8d0700805b4030203d50710c00d6385301f18098807741c120b050334c36d40c030715818d038840282012506ccc03f40c8208ad044880cd43cf300e50200813b402220185061880d740203149502b080f14057205e50260c57f41ba202ed09f080cb4249200cd025100c241ec415d10248c7cb417843dc1054d094240aa2047581351a4a40f0305c5068104fc4112405c11069088e40b0204458f71108a413e2071d08e8c15540a02054596d50ad2417c308158cf4c37b43a2305d584b0c51f,
  0x415e3057502ec80c1400f2050d8780c1cd60ce307a50030c3ad63bf312e50028c295403c406d10020800f40a030a550a5d04f840b03138d06590120424c303b6033703928082c192900cd01184122208c503890b04403041909071cc2056475207b50330c1f5403c30bb5051505c0412c41aa1062081b34028445790240c3ad624d42ddd8630c1c540cc310ed00ccc45340224442103010420402020b058da881214057403b90b18c5b5413640789049881a94134200cd0208c24540282070504c4c02a60ce304d50924c36562a93009106f4c213402243169084882df402030071a05881a940773027503a0c13540f041e2902a8c4536171200cd17e908a46006b04f501c106a8410820315047cc64b411e310550348c02140aa4225900e8c43b413b300e501a081b3623d41a59099d01a84140309a986f91872410530bad056080c34061300850408c117621d30095094d024840c3300658e788057412131055090102b2635330935091080cd419b206a58eb4820d6225310550c6d033640f5206cd02210488414a42399818cc5af60f2202ed02d10442417c202650448c135411d43351020080ff408830865033110ac40f8207bd061cc3fd40c030fa58c50c52b40dc411a902a109184080203fd03c4c0ad411130fa505b4c44d416c30345043880774230209858054c475415930e5584d881d14187307350270c2ff40d7470990334c30d4087400a18034c5df63cd2018508c4c01540c820c6d8750c23d,
  0x4124314d506ccc0b740e030185836102be409c30f750374c0af402830715026501804176301b5052082ad400f2010581f0c4d74022204850031020a4020208ad0028c09b4090205b50020800f4073436fd0924c0e7408c200cd0484c08f42fd303859394c77d60ed40c0903c0c1c5630d316450640c10d41c24172982f8810b408230ae50811029a40c22072d0304c2eb40cc205b58d94c5734112435090bf481434080203fd90b4c37b41e040b890170c57340e22048503fcc0b740593180d8554c34f40c030d9507588165407042d7906b480ff637d206cd89d90180405730cd505d8c1b5414840889837081434068208c507a8812140f0304558e0101ae61ef30a350330c13b847ba030d0184c08f421c2071d8dd1195c41483033d0571036040aa300a98cc4c0c940f6429b98250830362b530e450300c18d64012099d058080734153300690848c41140a030cb5802a816d65392048d00e8c155418c3044504888099612e40a290a14c13560192099d0ab480eb403c201658058c0a161d130b150348c0d540c5314050604c23740cc3008502a8805740dc3067500ccc2e165452054d052101c84030201dd85ac8231408830f350858c205609d2066d0281016840c3413518d94c4174028406d905c4816d4080203fd03348061416e30b2591d882314022208d503c080dd40203025506b8c42d652530cd58d94826761353080502d105104212200cd82b5023c414a206a50488c52561ad302e50c6d055e,
  0x40a8315160a42c56d419030d3d00cd019840aa2066d8378c36d403030d9591308249]
private def witK (x : ℕ) : ℕ :=
  (witnessChunks[x/256]?.getD 0 >>> (17 * (x%256) + 0)) &&& 16383
private def witEIdx (x : ℕ) : ℕ :=
  (witnessChunks[x/256]?.getD 0 >>> (17 * (x%256) + 14)) &&& 7
private def checkWit (i : ℕ) : Bool :=
  if 10000 ≤ i then true
  else
    let n := i + 5001
    let k := witK i
    let ei := witEIdx i
    0 < k && k < n && ei < 5 && 3 * phiTab k + phiTab (n - k) == 6 * eVal ei

private lemma checkWitTile_8_0 : checkTree checkWit 8 0 = true := by decide +kernel
private lemma checkWitTile_8_1 : checkTree checkWit 8 256 = true := by decide +kernel
private lemma checkWitTile_8_2 : checkTree checkWit 8 512 = true := by decide +kernel
private lemma checkWitTile_8_3 : checkTree checkWit 8 768 = true := by decide +kernel
private lemma checkWitTile_8_4 : checkTree checkWit 8 1024 = true := by decide +kernel
private lemma checkWitTile_8_5 : checkTree checkWit 8 1280 = true := by decide +kernel
private lemma checkWitTile_8_6 : checkTree checkWit 8 1536 = true := by decide +kernel
private lemma checkWitTile_8_7 : checkTree checkWit 8 1792 = true := by decide +kernel
private lemma checkWitTile_8_8 : checkTree checkWit 8 2048 = true := by decide +kernel
private lemma checkWitTile_8_9 : checkTree checkWit 8 2304 = true := by decide +kernel
private lemma checkWitTile_8_10 : checkTree checkWit 8 2560 = true := by decide +kernel
private lemma checkWitTile_8_11 : checkTree checkWit 8 2816 = true := by decide +kernel
private lemma checkWitTile_8_12 : checkTree checkWit 8 3072 = true := by decide +kernel
private lemma checkWitTile_8_13 : checkTree checkWit 8 3328 = true := by decide +kernel
private lemma checkWitTile_8_14 : checkTree checkWit 8 3584 = true := by decide +kernel
private lemma checkWitTile_8_15 : checkTree checkWit 8 3840 = true := by decide +kernel
private lemma checkWitTile_8_16 : checkTree checkWit 8 4096 = true := by decide +kernel
private lemma checkWitTile_8_17 : checkTree checkWit 8 4352 = true := by decide +kernel
private lemma checkWitTile_8_18 : checkTree checkWit 8 4608 = true := by decide +kernel
private lemma checkWitTile_8_19 : checkTree checkWit 8 4864 = true := by decide +kernel
private lemma checkWitTile_8_20 : checkTree checkWit 8 5120 = true := by decide +kernel
private lemma checkWitTile_8_21 : checkTree checkWit 8 5376 = true := by decide +kernel
private lemma checkWitTile_8_22 : checkTree checkWit 8 5632 = true := by decide +kernel
private lemma checkWitTile_8_23 : checkTree checkWit 8 5888 = true := by decide +kernel
private lemma checkWitTile_8_24 : checkTree checkWit 8 6144 = true := by decide +kernel
private lemma checkWitTile_8_25 : checkTree checkWit 8 6400 = true := by decide +kernel
private lemma checkWitTile_8_26 : checkTree checkWit 8 6656 = true := by decide +kernel
private lemma checkWitTile_8_27 : checkTree checkWit 8 6912 = true := by decide +kernel
private lemma checkWitTile_8_28 : checkTree checkWit 8 7168 = true := by decide +kernel
private lemma checkWitTile_8_29 : checkTree checkWit 8 7424 = true := by decide +kernel
private lemma checkWitTile_8_30 : checkTree checkWit 8 7680 = true := by decide +kernel
private lemma checkWitTile_8_31 : checkTree checkWit 8 7936 = true := by decide +kernel
private lemma checkWitTile_8_32 : checkTree checkWit 8 8192 = true := by decide +kernel
private lemma checkWitTile_8_33 : checkTree checkWit 8 8448 = true := by decide +kernel
private lemma checkWitTile_8_34 : checkTree checkWit 8 8704 = true := by decide +kernel
private lemma checkWitTile_8_35 : checkTree checkWit 8 8960 = true := by decide +kernel
private lemma checkWitTile_8_36 : checkTree checkWit 8 9216 = true := by decide +kernel
private lemma checkWitTile_8_37 : checkTree checkWit 8 9472 = true := by decide +kernel
private lemma checkWitTile_8_38 : checkTree checkWit 8 9728 = true := by decide +kernel
private lemma checkWitTile_8_39 : checkTree checkWit 8 9984 = true := by decide +kernel
private lemma checkWitTile_8_40 : checkTree checkWit 8 10240 = true := by decide +kernel
private lemma checkWitTile_8_41 : checkTree checkWit 8 10496 = true := by decide +kernel
private lemma checkWitTile_8_42 : checkTree checkWit 8 10752 = true := by decide +kernel
private lemma checkWitTile_8_43 : checkTree checkWit 8 11008 = true := by decide +kernel
private lemma checkWitTile_8_44 : checkTree checkWit 8 11264 = true := by decide +kernel
private lemma checkWitTile_8_45 : checkTree checkWit 8 11520 = true := by decide +kernel
private lemma checkWitTile_8_46 : checkTree checkWit 8 11776 = true := by decide +kernel
private lemma checkWitTile_8_47 : checkTree checkWit 8 12032 = true := by decide +kernel
private lemma checkWitTile_8_48 : checkTree checkWit 8 12288 = true := by decide +kernel
private lemma checkWitTile_8_49 : checkTree checkWit 8 12544 = true := by decide +kernel
private lemma checkWitTile_8_50 : checkTree checkWit 8 12800 = true := by decide +kernel
private lemma checkWitTile_8_51 : checkTree checkWit 8 13056 = true := by decide +kernel
private lemma checkWitTile_8_52 : checkTree checkWit 8 13312 = true := by decide +kernel
private lemma checkWitTile_8_53 : checkTree checkWit 8 13568 = true := by decide +kernel
private lemma checkWitTile_8_54 : checkTree checkWit 8 13824 = true := by decide +kernel
private lemma checkWitTile_8_55 : checkTree checkWit 8 14080 = true := by decide +kernel
private lemma checkWitTile_8_56 : checkTree checkWit 8 14336 = true := by decide +kernel
private lemma checkWitTile_8_57 : checkTree checkWit 8 14592 = true := by decide +kernel
private lemma checkWitTile_8_58 : checkTree checkWit 8 14848 = true := by decide +kernel
private lemma checkWitTile_8_59 : checkTree checkWit 8 15104 = true := by decide +kernel
private lemma checkWitTile_8_60 : checkTree checkWit 8 15360 = true := by decide +kernel
private lemma checkWitTile_8_61 : checkTree checkWit 8 15616 = true := by decide +kernel
private lemma checkWitTile_8_62 : checkTree checkWit 8 15872 = true := by decide +kernel
private lemma checkWitTile_8_63 : checkTree checkWit 8 16128 = true := by decide +kernel
private lemma checkWitTile_9_0 : checkTree checkWit 9 0 = true := bothTrue checkWitTile_8_0 checkWitTile_8_1
private lemma checkWitTile_9_1 : checkTree checkWit 9 512 = true := bothTrue checkWitTile_8_2 checkWitTile_8_3
private lemma checkWitTile_9_2 : checkTree checkWit 9 1024 = true := bothTrue checkWitTile_8_4 checkWitTile_8_5
private lemma checkWitTile_9_3 : checkTree checkWit 9 1536 = true := bothTrue checkWitTile_8_6 checkWitTile_8_7
private lemma checkWitTile_9_4 : checkTree checkWit 9 2048 = true := bothTrue checkWitTile_8_8 checkWitTile_8_9
private lemma checkWitTile_9_5 : checkTree checkWit 9 2560 = true := bothTrue checkWitTile_8_10 checkWitTile_8_11
private lemma checkWitTile_9_6 : checkTree checkWit 9 3072 = true := bothTrue checkWitTile_8_12 checkWitTile_8_13
private lemma checkWitTile_9_7 : checkTree checkWit 9 3584 = true := bothTrue checkWitTile_8_14 checkWitTile_8_15
private lemma checkWitTile_9_8 : checkTree checkWit 9 4096 = true := bothTrue checkWitTile_8_16 checkWitTile_8_17
private lemma checkWitTile_9_9 : checkTree checkWit 9 4608 = true := bothTrue checkWitTile_8_18 checkWitTile_8_19
private lemma checkWitTile_9_10 : checkTree checkWit 9 5120 = true := bothTrue checkWitTile_8_20 checkWitTile_8_21
private lemma checkWitTile_9_11 : checkTree checkWit 9 5632 = true := bothTrue checkWitTile_8_22 checkWitTile_8_23
private lemma checkWitTile_9_12 : checkTree checkWit 9 6144 = true := bothTrue checkWitTile_8_24 checkWitTile_8_25
private lemma checkWitTile_9_13 : checkTree checkWit 9 6656 = true := bothTrue checkWitTile_8_26 checkWitTile_8_27
private lemma checkWitTile_9_14 : checkTree checkWit 9 7168 = true := bothTrue checkWitTile_8_28 checkWitTile_8_29
private lemma checkWitTile_9_15 : checkTree checkWit 9 7680 = true := bothTrue checkWitTile_8_30 checkWitTile_8_31
private lemma checkWitTile_9_16 : checkTree checkWit 9 8192 = true := bothTrue checkWitTile_8_32 checkWitTile_8_33
private lemma checkWitTile_9_17 : checkTree checkWit 9 8704 = true := bothTrue checkWitTile_8_34 checkWitTile_8_35
private lemma checkWitTile_9_18 : checkTree checkWit 9 9216 = true := bothTrue checkWitTile_8_36 checkWitTile_8_37
private lemma checkWitTile_9_19 : checkTree checkWit 9 9728 = true := bothTrue checkWitTile_8_38 checkWitTile_8_39
private lemma checkWitTile_9_20 : checkTree checkWit 9 10240 = true := bothTrue checkWitTile_8_40 checkWitTile_8_41
private lemma checkWitTile_9_21 : checkTree checkWit 9 10752 = true := bothTrue checkWitTile_8_42 checkWitTile_8_43
private lemma checkWitTile_9_22 : checkTree checkWit 9 11264 = true := bothTrue checkWitTile_8_44 checkWitTile_8_45
private lemma checkWitTile_9_23 : checkTree checkWit 9 11776 = true := bothTrue checkWitTile_8_46 checkWitTile_8_47
private lemma checkWitTile_9_24 : checkTree checkWit 9 12288 = true := bothTrue checkWitTile_8_48 checkWitTile_8_49
private lemma checkWitTile_9_25 : checkTree checkWit 9 12800 = true := bothTrue checkWitTile_8_50 checkWitTile_8_51
private lemma checkWitTile_9_26 : checkTree checkWit 9 13312 = true := bothTrue checkWitTile_8_52 checkWitTile_8_53
private lemma checkWitTile_9_27 : checkTree checkWit 9 13824 = true := bothTrue checkWitTile_8_54 checkWitTile_8_55
private lemma checkWitTile_9_28 : checkTree checkWit 9 14336 = true := bothTrue checkWitTile_8_56 checkWitTile_8_57
private lemma checkWitTile_9_29 : checkTree checkWit 9 14848 = true := bothTrue checkWitTile_8_58 checkWitTile_8_59
private lemma checkWitTile_9_30 : checkTree checkWit 9 15360 = true := bothTrue checkWitTile_8_60 checkWitTile_8_61
private lemma checkWitTile_9_31 : checkTree checkWit 9 15872 = true := bothTrue checkWitTile_8_62 checkWitTile_8_63
private lemma checkWitTile_10_0 : checkTree checkWit 10 0 = true := bothTrue checkWitTile_9_0 checkWitTile_9_1
private lemma checkWitTile_10_1 : checkTree checkWit 10 1024 = true := bothTrue checkWitTile_9_2 checkWitTile_9_3
private lemma checkWitTile_10_2 : checkTree checkWit 10 2048 = true := bothTrue checkWitTile_9_4 checkWitTile_9_5
private lemma checkWitTile_10_3 : checkTree checkWit 10 3072 = true := bothTrue checkWitTile_9_6 checkWitTile_9_7
private lemma checkWitTile_10_4 : checkTree checkWit 10 4096 = true := bothTrue checkWitTile_9_8 checkWitTile_9_9
private lemma checkWitTile_10_5 : checkTree checkWit 10 5120 = true := bothTrue checkWitTile_9_10 checkWitTile_9_11
private lemma checkWitTile_10_6 : checkTree checkWit 10 6144 = true := bothTrue checkWitTile_9_12 checkWitTile_9_13
private lemma checkWitTile_10_7 : checkTree checkWit 10 7168 = true := bothTrue checkWitTile_9_14 checkWitTile_9_15
private lemma checkWitTile_10_8 : checkTree checkWit 10 8192 = true := bothTrue checkWitTile_9_16 checkWitTile_9_17
private lemma checkWitTile_10_9 : checkTree checkWit 10 9216 = true := bothTrue checkWitTile_9_18 checkWitTile_9_19
private lemma checkWitTile_10_10 : checkTree checkWit 10 10240 = true := bothTrue checkWitTile_9_20 checkWitTile_9_21
private lemma checkWitTile_10_11 : checkTree checkWit 10 11264 = true := bothTrue checkWitTile_9_22 checkWitTile_9_23
private lemma checkWitTile_10_12 : checkTree checkWit 10 12288 = true := bothTrue checkWitTile_9_24 checkWitTile_9_25
private lemma checkWitTile_10_13 : checkTree checkWit 10 13312 = true := bothTrue checkWitTile_9_26 checkWitTile_9_27
private lemma checkWitTile_10_14 : checkTree checkWit 10 14336 = true := bothTrue checkWitTile_9_28 checkWitTile_9_29
private lemma checkWitTile_10_15 : checkTree checkWit 10 15360 = true := bothTrue checkWitTile_9_30 checkWitTile_9_31
private lemma checkWitTile_11_0 : checkTree checkWit 11 0 = true := bothTrue checkWitTile_10_0 checkWitTile_10_1
private lemma checkWitTile_11_1 : checkTree checkWit 11 2048 = true := bothTrue checkWitTile_10_2 checkWitTile_10_3
private lemma checkWitTile_11_2 : checkTree checkWit 11 4096 = true := bothTrue checkWitTile_10_4 checkWitTile_10_5
private lemma checkWitTile_11_3 : checkTree checkWit 11 6144 = true := bothTrue checkWitTile_10_6 checkWitTile_10_7
private lemma checkWitTile_11_4 : checkTree checkWit 11 8192 = true := bothTrue checkWitTile_10_8 checkWitTile_10_9
private lemma checkWitTile_11_5 : checkTree checkWit 11 10240 = true := bothTrue checkWitTile_10_10 checkWitTile_10_11
private lemma checkWitTile_11_6 : checkTree checkWit 11 12288 = true := bothTrue checkWitTile_10_12 checkWitTile_10_13
private lemma checkWitTile_11_7 : checkTree checkWit 11 14336 = true := bothTrue checkWitTile_10_14 checkWitTile_10_15
private lemma checkWitTile_12_0 : checkTree checkWit 12 0 = true := bothTrue checkWitTile_11_0 checkWitTile_11_1
private lemma checkWitTile_12_1 : checkTree checkWit 12 4096 = true := bothTrue checkWitTile_11_2 checkWitTile_11_3
private lemma checkWitTile_12_2 : checkTree checkWit 12 8192 = true := bothTrue checkWitTile_11_4 checkWitTile_11_5
private lemma checkWitTile_12_3 : checkTree checkWit 12 12288 = true := bothTrue checkWitTile_11_6 checkWitTile_11_7
private lemma checkWitTile_13_0 : checkTree checkWit 13 0 = true := bothTrue checkWitTile_12_0 checkWitTile_12_1
private lemma checkWitTile_13_1 : checkTree checkWit 13 8192 = true := bothTrue checkWitTile_12_2 checkWitTile_12_3
private lemma checkWit_all : checkTree checkWit 14 0 = true := bothTrue checkWitTile_13_0 checkWitTile_13_1


set_option maxRecDepth 50000 in
private lemma prime_eVal (i : ℕ) (hi : i < 5) : (2 ^ eVal i + 3).Prime := by
  interval_cases i
  · have h : 2 ^ eVal 0 + 3 = 431359146674410236714672241392314090778194310760649159697657763987459 := by decide +kernel
    rw [h]; exact certPrime106
  · have h : 2 ^ eVal 1 + 3 = 2521728396569246669585858566409191283525103313309788586748690777871726193375821479130513040312634601011624191379636227 := by decide +kernel
    rw [h]; exact certPrime117
  · have h : 2 ^ eVal 2 + 3 = 101745825697019260773923519755878567461315282017759829107608914364075275235254395622580447400994175578963163918967182013639660669771108475957692810857098847138903161308502419410142185759152435680068435915159402496058513611411689167650819 := by decide +kernel
    rw [h]; exact certPrime119
  · have h : 2 ^ eVal 3 + 3 = 13908976937465711096600078626398891812899776992581064189424841418012806069803436530898321493204542046513744141264739720678439654956272568290463281503027843811211021823392143699745652883624633068305241252378852532749105598230661075510635812896975954309914377965895883760737161220166774910038167424447676066270684312523561526010025345027 := by decide +kernel
    rw [h]; exact certPrime120
  · have h : 2 ^ eVal 4 + 3 = 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259 := by decide +kernel
    rw [h]; exact certPrime121

end TotientPowers

open TotientPowers in
theorem OMA.solution : OMA.R_oeis_a234451_R1_H2_R1.H3 := by
  intro n hlo hhi
  set i := n - 5001
  have hi_lt : i < 10000 := by omega
  have hchk := checkTree_sound checkWit 14 0 checkWit_all i (Nat.zero_le i) (by omega)
  unfold checkWit at hchk
  have hnotge : ¬ (10000 ≤ i) := by omega
  rw [if_neg (by simpa using hnotge)] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨hk_pos, hk_lt⟩, hei⟩, heq⟩ := hchk
  have hn_eq : i + 5001 = n := by omega
  rw [hn_eq] at hk_lt heq
  set k := witK i
  set m := n - k
  set ei := witEIdx i
  refine ⟨k, m, eVal ei, hk_pos, by omega, by omega, ?_, prime_eVal ei hei⟩
  rw [phiTab_eq k hk_pos (by omega), phiTab_eq m (by omega) (by omega)]
  exact heq
