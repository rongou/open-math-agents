/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit a1dd412fc1a363c50358343ece31bb4882f8cebc).
Proof from @NOELOO6 (PR #164462, commit 00cb30811d8e3ef823c2631dfe3012b9a6708600).
Source: https://github.com/NOELOO6/open-math-agents/blob/00cb30811d8e3ef823c2631dfe3012b9a6708600/proofs/oeis-a180493.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAReductions.R_oeis_a180493_R1
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.Chebyshev

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a180493.lean (author @NOELOO6, filed by @deetilya in PR 239427)
-- The proof below is that merged proof of the full statement, unchanged except that its final theorem is
-- renamed; H2 (the tail n > 1000) is its restriction.

/-!
# Completeness of OEIS A180493

Credit: @NOELOO6, with Codex. Sequence by Carl R. White; conjecture by Robert G. Wilson v.
The reduction proposed by @goldjoshua81-dev split at index 1000. @ehsanmok also submitted
a finite-range step. The proof here uses its own finite certificate and an elementary
prime-interval argument to cover all subsequent primes.

Source and mathematical explanation:
https://github.com/NOELOO6/lean-conjecture-proofs/tree/main/Research/remainder_product
-/

/-!
# Finite part of the completeness proof for OEIS A180493

Every prime below 64 billion satisfies the precise one-based classification in
`finite_root`. Primes below 1000 are checked directly. The remaining primes are
covered by 178 certified intervals across the 16 unit classes modulo 60.
-/
namespace RemainderProduct
open Finset

/- Pairs `(j,m)` giving `p % ((p-m*q)/j) = m*q` when `q ≡ p [MOD 60]`. -/
def witnesses (t : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 t) ×ˢ (Icc 1 t)).filter fun z =>
    z.1 ∣ 60 ∧ z.2 % z.1 = 1 % z.1 ∧ (z.1+1)*z.2 ≤ t

private theorem index_spec {p q t j m : ℕ} (hq : 0 < q) (ht : t*q < p) (hcong : q ≡ p [MOD 60])
    (h : (j,m) ∈ witnesses t) :
    let k := (p-m*q)/j
    2 ≤ k ∧ k < p ∧ p % k = m*q ∧ p = k*j + m*q := by
  simp only [witnesses, mem_filter, mem_product, mem_Icc] at h
  obtain ⟨⟨⟨hj, _⟩, ⟨hm, _⟩⟩, hj60, hmod, hbound⟩ := h
  have hlt : (j+1)*(m*q) < p := by simpa [Nat.mul_assoc] using (lt_of_le_of_lt (Nat.mul_le_mul_right q hbound) ht)
  have hmqp : m*q ≤ p := by nlinarith
  have hmq : m*q ≡ p [MOD j] := by
    have H := (show m ≡ 1 [MOD j] from hmod).mul_right q
    simpa using H.trans (by simpa using hcong.of_dvd hj60 : 1*q ≡ p [MOD j])
  have hd : j ∣ p-m*q := (Nat.modEq_iff_dvd' hmqp).mp hmq
  have he := Nat.div_mul_cancel hd
  let k := (p-m*q)/j
  have hp : p = k*j + m*q := by dsimp [k]; omega
  have hk : m*q < k := by
    by_contra! hle
    have := Nat.mul_le_mul_right j hle
    nlinarith
  have hp' : k < p := by nlinarith
  refine ⟨by dsimp [k] at *; nlinarith, hp', ?_, hp⟩
  exact (congrArg (· % k) hp).trans ((Nat.mul_add_mod k j (m*q)).trans (Nat.mod_eq_of_lt hk))

def wide_obstruction {p q t : ℕ} (hq : q.Prime) (hsq : p < q^2)
    (ht : t*q < p) (hu : p < (t+1)*q) (hcong : q ≡ p [MOD 60])
    (hc : t < (witnesses t).card) : ¬ (∏ k ∈ Ico 2 p, p % k) ∣ p.factorial := by
  let idx (z : ℕ × ℕ) := (p-z.2*q)/z.1
  have spec (z) (hz : z ∈ witnesses t) := index_spec hq.pos ht hcong hz
  have hinj : Set.InjOn idx (witnesses t : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    obtain ⟨hx0,_,hx1,hx2⟩ := spec x hx
    obtain ⟨hy0,_,hy1,hy2⟩ := spec y hy
    change idx x = idx y at he
    change p % idx x = x.2*q at hx1
    change p % idx y = y.2*q at hy1
    rw [he, hy1] at hx1
    have he2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_right hq.pos hx1.symm
    change p = idx x*x.1 + x.2*q at hx2
    change p = idx y*y.1 + y.2*q at hy2
    rw [he,he2] at hx2
    have he1 : idx y * x.1 = idx y * y.1 := by omega
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by dsimp [idx]; omega) he1) he2
  have hsub : (witnesses t).image idx ⊆ Ico 2 p := by
    intro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    exact mem_Ico.mpr ⟨(spec z hz).1,(spec z hz).2.1⟩
  have hd (z) (hz : z ∈ witnesses t) : q ∣ p % idx z := by
    rw [show p % idx z = z.2*q from (spec z hz).2.2.1]; exact dvd_mul_left _ _
  have hprod : q ^ (witnesses t).card ∣ ∏ k ∈ Ico 2 p, p % k := by
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun k => p % k) hsub)
    rw [prod_image hinj]
    simpa using prod_dvd_prod_of_dvd (s := witnesses t) (fun _ => q) (fun z => p % idx z) hd
  intro h
  have hlow := (hq.pow_dvd_iff_le_factorization p.factorial_ne_zero).mp (hprod.trans h)
  rw [Nat.factorization_factorial hq (Nat.log_lt_of_lt_pow (by omega : p ≠ 0) hsq)] at hlow
  have hquot : p / q < t+1 := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hu)
  simp [show Ico 1 2 = {1} by decide] at hlow
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def witness_counts : ∀ t : Fin 35, 6 ≤ t.val → t.val < (witnesses t.val).card := by
  decide +kernel

theorem interval_obstruction {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq35 : 35 ≤ q) (hl : 6*q < p) (hu : p < 35*q) (hcong : q ≡ p [MOD 60]) :
    ¬ (∏ k ∈ Ico 2 p, p % k) ∣ p.factorial := by
  let t := p / q
  have htu : t < 35 := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hu)
  have htl : 6 ≤ t := (Nat.le_div_iff_mul_le hq.pos).mpr hl.le
  have hn : ¬ q ∣ p := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
    omega
  have hne : t*q ≠ p := fun e => hn ⟨t, by simpa [Nat.mul_comm] using e.symm⟩
  exact wide_obstruction hq (by nlinarith) (lt_of_le_of_ne (Nat.div_mul_le_self p q) hne)
    (by have := Nat.mod_lt p hq.pos; have := Nat.mod_add_div p q; change p < (p / q + 1)*q; nlinarith)
    hcong (witness_counts ⟨t, htu⟩ htl)


-- The binary power and Lucas verifier follow the published A078680 and
-- mse-4756846.R1 certificates in lefttosolve2/open-math-agents.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def AllPrime : List ℕ → Prop
  | [] => True
  | q :: qs => q.Prime ∧ AllPrime qs

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem allPrime_mem {qs : List ℕ} (h : AllPrime qs) {q : ℕ} (hq : q ∈ qs) : q.Prime := by
  induction qs with
  | nil => simp at hq
  | cons a xs ih =>
    rcases List.mem_cons.mp hq with rfl | hm
    · exact h.1
    · exact ih h.2 hm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def checkLucas (p g : ℕ) (fs : List ℕ) : Bool :=
  decide (1 < p) && (fs.prod == p-1) && (modPower g (p-1) p == 1) &&
    fs.all (fun r => modPower g ((p-1)/r) p != 1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def certify (p g : ℕ) (fs : List ℕ) (hf : AllPrime fs)
    (hc : checkLucas p g fs = true) : p.Prime := by
  simp only [checkLucas, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, bne_iff_ne] at hc
  exact prime_from_factors p g fs hc.1.1.1 hc.1.1.2 (fun _ hd => allPrime_mem hf hd) hc.1.2 hc.2

-- Each large prime carries a Lucas primality certificate.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_2 : Nat.Prime 2 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_3 : Nat.Prime 3 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_5 : Nat.Prime 5 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_7 : Nat.Prime 7 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_11 : Nat.Prime 11 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_13 : Nat.Prime 13 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_17 : Nat.Prime 17 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_19 : Nat.Prime 19 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_23 : Nat.Prime 23 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_29 : Nat.Prime 29 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_31 : Nat.Prime 31 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_37 : Nat.Prime 37 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_41 : Nat.Prime 41 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_43 : Nat.Prime 43 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_47 : Nat.Prime 47 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_53 : Nat.Prime 53 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_59 : Nat.Prime 59 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_61 : Nat.Prime 61 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_67 : Nat.Prime 67 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_71 : Nat.Prime 71 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_73 : Nat.Prime 73 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_79 : Nat.Prime 79 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_83 : Nat.Prime 83 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_89 : Nat.Prime 89 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_97 : Nat.Prime 97 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_101 : Nat.Prime 101 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_103 : Nat.Prime 103 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_107 : Nat.Prime 107 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_109 : Nat.Prime 109 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_113 : Nat.Prime 113 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_127 : Nat.Prime 127 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_131 : Nat.Prime 131 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_137 : Nat.Prime 137 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_139 : Nat.Prime 139 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_149 : Nat.Prime 149 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_151 : Nat.Prime 151 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_157 : Nat.Prime 157 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_163 : Nat.Prime 163 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_167 : Nat.Prime 167 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_179 : Nat.Prime 179 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_181 : Nat.Prime 181 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_193 : Nat.Prime 193 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_197 : Nat.Prime 197 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_211 : Nat.Prime 211 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_223 : Nat.Prime 223 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_227 : Nat.Prime 227 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_233 : Nat.Prime 233 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_239 : Nat.Prime 239 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_241 : Nat.Prime 241 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_263 : Nat.Prime 263 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_271 : Nat.Prime 271 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_277 : Nat.Prime 277 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_307 : Nat.Prime 307 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_331 : Nat.Prime 331 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_347 : Nat.Prime 347 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_353 : Nat.Prime 353 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_373 : Nat.Prime 373 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_389 : Nat.Prime 389 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_397 : Nat.Prime 397 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_401 : Nat.Prime 401 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_409 : Nat.Prime 409 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_419 : Nat.Prime 419 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_421 : Nat.Prime 421 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_443 : Nat.Prime 443 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_463 : Nat.Prime 463 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_487 : Nat.Prime 487 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_491 : Nat.Prime 491 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_503 : Nat.Prime 503 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_521 : Nat.Prime 521 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_541 : Nat.Prime 541 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_547 : Nat.Prime 547 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_569 : Nat.Prime 569 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_571 : Nat.Prime 571 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_587 : Nat.Prime 587 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_601 : Nat.Prime 601 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_631 : Nat.Prime 631 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_647 : Nat.Prime 647 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_653 : Nat.Prime 653 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_661 : Nat.Prime 661 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_691 : Nat.Prime 691 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_701 : Nat.Prime 701 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_727 : Nat.Prime 727 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_739 : Nat.Prime 739 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_757 : Nat.Prime 757 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_797 : Nat.Prime 797 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_809 : Nat.Prime 809 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_811 : Nat.Prime 811 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_839 : Nat.Prime 839 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_857 : Nat.Prime 857 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_859 : Nat.Prime 859 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_863 : Nat.Prime 863 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_877 : Nat.Prime 877 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_883 : Nat.Prime 883 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_911 : Nat.Prime 911 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_919 : Nat.Prime 919 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_971 : Nat.Prime 971 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_977 : Nat.Prime 977 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_983 : Nat.Prime 983 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_991 : Nat.Prime 991 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1021 : Nat.Prime 1021 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1031 : Nat.Prime 1031 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1051 : Nat.Prime 1051 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1063 : Nat.Prime 1063 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1117 : Nat.Prime 1117 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1171 : Nat.Prime 1171 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1181 : Nat.Prime 1181 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1187 : Nat.Prime 1187 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1193 : Nat.Prime 1193 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1213 : Nat.Prime 1213 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1279 : Nat.Prime 1279 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1283 : Nat.Prime 1283 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1289 : Nat.Prime 1289 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1319 : Nat.Prime 1319 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1361 : Nat.Prime 1361 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1381 : Nat.Prime 1381 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1409 : Nat.Prime 1409 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1447 : Nat.Prime 1447 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1459 : Nat.Prime 1459 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1483 : Nat.Prime 1483 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1489 : Nat.Prime 1489 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1493 : Nat.Prime 1493 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1579 : Nat.Prime 1579 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1613 : Nat.Prime 1613 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1693 : Nat.Prime 1693 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1783 : Nat.Prime 1783 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1787 : Nat.Prime 1787 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1801 : Nat.Prime 1801 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1901 : Nat.Prime 1901 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1993 : Nat.Prime 1993 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_1997 : Nat.Prime 1997 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_2039 : Nat.Prime 2039 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_2081 : Nat.Prime 2081 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_2087 : Nat.Prime 2087 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_2113 : Nat.Prime 2113 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_2131 : Nat.Prime 2131 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_2207 : Nat.Prime 2207 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_2269 : Nat.Prime 2269 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_2309 : Nat.Prime 2309 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_2389 : Nat.Prime 2389 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_2417 : Nat.Prime 2417 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_2531 : Nat.Prime 2531 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_2543 : Nat.Prime 2543 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_2609 : Nat.Prime 2609 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_2711 : Nat.Prime 2711 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_2741 : Nat.Prime 2741 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_2861 : Nat.Prime 2861 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_3079 : Nat.Prime 3079 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_3191 : Nat.Prime 3191 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_3257 : Nat.Prime 3257 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_3307 : Nat.Prime 3307 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_3407 : Nat.Prime 3407 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_3593 : Nat.Prime 3593 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_3643 : Nat.Prime 3643 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_3779 : Nat.Prime 3779 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_3833 : Nat.Prime 3833 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_4027 : Nat.Prime 4027 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_4051 : Nat.Prime 4051 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_4093 : Nat.Prime 4093 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_4219 : Nat.Prime 4219 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_4597 : Nat.Prime 4597 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_4637 : Nat.Prime 4637 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_4649 : Nat.Prime 4649 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_4651 : Nat.Prime 4651 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem p_4871 : Nat.Prime 4871 := by norm_num
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_5023 : Nat.Prime 5023 :=
  certify 5023 3 [2, 3, 3, 3, 3, 31] ⟨p_2, p_3, p_3, p_3, p_3, p_31, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_5077 : Nat.Prime 5077 :=
  certify 5077 2 [2, 2, 3, 3, 3, 47] ⟨p_2, p_2, p_3, p_3, p_3, p_47, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_5179 : Nat.Prime 5179 :=
  certify 5179 2 [2, 3, 863] ⟨p_2, p_3, p_863, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_5261 : Nat.Prime 5261 :=
  certify 5261 2 [2, 2, 5, 263] ⟨p_2, p_2, p_5, p_263, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_5477 : Nat.Prime 5477 :=
  certify 5477 2 [2, 2, 37, 37] ⟨p_2, p_2, p_37, p_37, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_5557 : Nat.Prime 5557 :=
  certify 5557 2 [2, 2, 3, 463] ⟨p_2, p_2, p_3, p_463, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_5581 : Nat.Prime 5581 :=
  certify 5581 6 [2, 2, 3, 3, 5, 31] ⟨p_2, p_2, p_3, p_3, p_5, p_31, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_6451 : Nat.Prime 6451 :=
  certify 6451 3 [2, 3, 5, 5, 43] ⟨p_2, p_3, p_5, p_5, p_43, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_6703 : Nat.Prime 6703 :=
  certify 6703 5 [2, 3, 1117] ⟨p_2, p_3, p_1117, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_7559 : Nat.Prime 7559 :=
  certify 7559 13 [2, 3779] ⟨p_2, p_3779, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_7741 : Nat.Prime 7741 :=
  certify 7741 7 [2, 2, 3, 3, 5, 43] ⟨p_2, p_2, p_3, p_3, p_5, p_43, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_8179 : Nat.Prime 8179 :=
  certify 8179 2 [2, 3, 29, 47] ⟨p_2, p_3, p_29, p_47, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_8219 : Nat.Prime 8219 :=
  certify 8219 2 [2, 7, 587] ⟨p_2, p_7, p_587, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_8287 : Nat.Prime 8287 :=
  certify 8287 3 [2, 3, 1381] ⟨p_2, p_3, p_1381, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_8581 : Nat.Prime 8581 :=
  certify 8581 6 [2, 2, 3, 5, 11, 13] ⟨p_2, p_2, p_3, p_5, p_11, p_13, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_9007 : Nat.Prime 9007 :=
  certify 9007 3 [2, 3, 19, 79] ⟨p_2, p_3, p_19, p_79, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_9613 : Nat.Prime 9613 :=
  certify 9613 2 [2, 2, 3, 3, 3, 89] ⟨p_2, p_2, p_3, p_3, p_3, p_89, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_10039 : Nat.Prime 10039 :=
  certify 10039 3 [2, 3, 7, 239] ⟨p_2, p_3, p_7, p_239, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_10159 : Nat.Prime 10159 :=
  certify 10159 3 [2, 3, 1693] ⟨p_2, p_3, p_1693, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_10259 : Nat.Prime 10259 :=
  certify 10259 2 [2, 23, 223] ⟨p_2, p_23, p_223, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_10723 : Nat.Prime 10723 :=
  certify 10723 2 [2, 3, 1787] ⟨p_2, p_3, p_1787, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_11273 : Nat.Prime 11273 :=
  certify 11273 3 [2, 2, 2, 1409] ⟨p_2, p_2, p_2, p_1409, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_11519 : Nat.Prime 11519 :=
  certify 11519 7 [2, 13, 443] ⟨p_2, p_13, p_443, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_12253 : Nat.Prime 12253 :=
  certify 12253 2 [2, 2, 3, 1021] ⟨p_2, p_2, p_3, p_1021, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_13009 : Nat.Prime 13009 :=
  certify 13009 7 [2, 2, 2, 2, 3, 271] ⟨p_2, p_2, p_2, p_2, p_3, p_271, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_13229 : Nat.Prime 13229 :=
  certify 13229 2 [2, 2, 3307] ⟨p_2, p_2, p_3307, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_13903 : Nat.Prime 13903 :=
  certify 13903 3 [2, 3, 7, 331] ⟨p_2, p_3, p_7, p_331, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_14629 : Nat.Prime 14629 :=
  certify 14629 2 [2, 2, 3, 23, 53] ⟨p_2, p_2, p_3, p_23, p_53, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_14783 : Nat.Prime 14783 :=
  certify 14783 5 [2, 19, 389] ⟨p_2, p_19, p_389, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_15091 : Nat.Prime 15091 :=
  certify 15091 2 [2, 3, 5, 503] ⟨p_2, p_3, p_5, p_503, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_15791 : Nat.Prime 15791 :=
  certify 15791 29 [2, 5, 1579] ⟨p_2, p_5, p_1579, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_16447 : Nat.Prime 16447 :=
  certify 16447 3 [2, 3, 2741] ⟨p_2, p_3, p_2741, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_16661 : Nat.Prime 16661 :=
  certify 16661 10 [2, 2, 5, 7, 7, 17] ⟨p_2, p_2, p_5, p_7, p_7, p_17, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_19541 : Nat.Prime 19541 :=
  certify 19541 2 [2, 2, 5, 977] ⟨p_2, p_2, p_5, p_977, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_19727 : Nat.Prime 19727 :=
  certify 19727 5 [2, 7, 1409] ⟨p_2, p_7, p_1409, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_20717 : Nat.Prime 20717 :=
  certify 20717 2 [2, 2, 5179] ⟨p_2, p_2, p_5179, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_20873 : Nat.Prime 20873 :=
  certify 20873 3 [2, 2, 2, 2609] ⟨p_2, p_2, p_2, p_2609, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_22571 : Nat.Prime 22571 :=
  certify 22571 6 [2, 5, 37, 61] ⟨p_2, p_5, p_37, p_61, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_23227 : Nat.Prime 23227 :=
  certify 23227 3 [2, 3, 7, 7, 79] ⟨p_2, p_3, p_7, p_7, p_79, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_24499 : Nat.Prime 24499 :=
  certify 24499 2 [2, 3, 3, 1361] ⟨p_2, p_3, p_3, p_1361, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_25733 : Nat.Prime 25733 :=
  certify 25733 2 [2, 2, 7, 919] ⟨p_2, p_2, p_7, p_919, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_26111 : Nat.Prime 26111 :=
  certify 26111 7 [2, 5, 7, 373] ⟨p_2, p_5, p_7, p_373, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_26849 : Nat.Prime 26849 :=
  certify 26849 3 [2, 2, 2, 2, 2, 839] ⟨p_2, p_2, p_2, p_2, p_2, p_839, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_27017 : Nat.Prime 27017 :=
  certify 27017 5 [2, 2, 2, 11, 307] ⟨p_2, p_2, p_2, p_11, p_307, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_27091 : Nat.Prime 27091 :=
  certify 27091 2 [2, 3, 3, 5, 7, 43] ⟨p_2, p_3, p_3, p_5, p_7, p_43, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_28283 : Nat.Prime 28283 :=
  certify 28283 2 [2, 79, 179] ⟨p_2, p_79, p_179, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_28703 : Nat.Prime 28703 :=
  certify 28703 5 [2, 113, 127] ⟨p_2, p_113, p_127, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_29023 : Nat.Prime 29023 :=
  certify 29023 3 [2, 3, 7, 691] ⟨p_2, p_3, p_7, p_691, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_29437 : Nat.Prime 29437 :=
  certify 29437 2 [2, 2, 3, 11, 223] ⟨p_2, p_2, p_3, p_11, p_223, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_29537 : Nat.Prime 29537 :=
  certify 29537 3 [2, 2, 2, 2, 2, 13, 71] ⟨p_2, p_2, p_2, p_2, p_2, p_13, p_71, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_32261 : Nat.Prime 32261 :=
  certify 32261 2 [2, 2, 5, 1613] ⟨p_2, p_2, p_5, p_1613, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_32717 : Nat.Prime 32717 :=
  certify 32717 2 [2, 2, 8179] ⟨p_2, p_2, p_8179, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_36779 : Nat.Prime 36779 :=
  certify 36779 2 [2, 7, 37, 71] ⟨p_2, p_7, p_37, p_71, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_38953 : Nat.Prime 38953 :=
  certify 38953 5 [2, 2, 2, 3, 3, 541] ⟨p_2, p_2, p_2, p_3, p_3, p_541, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_43499 : Nat.Prime 43499 :=
  certify 43499 2 [2, 7, 13, 239] ⟨p_2, p_7, p_13, p_239, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_45013 : Nat.Prime 45013 :=
  certify 45013 2 [2, 2, 3, 11, 11, 31] ⟨p_2, p_2, p_3, p_11, p_11, p_31, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_45121 : Nat.Prime 45121 :=
  certify 45121 7 [2, 2, 2, 2, 2, 2, 3, 5, 47] ⟨p_2, p_2, p_2, p_2, p_2, p_2, p_3, p_5, p_47, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_49603 : Nat.Prime 49603 :=
  certify 49603 3 [2, 3, 7, 1181] ⟨p_2, p_3, p_7, p_1181, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_53719 : Nat.Prime 53719 :=
  certify 53719 6 [2, 3, 7, 1279] ⟨p_2, p_3, p_7, p_1279, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_59077 : Nat.Prime 59077 :=
  certify 59077 5 [2, 2, 3, 3, 3, 547] ⟨p_2, p_2, p_3, p_3, p_3, p_547, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_63419 : Nat.Prime 63419 :=
  certify 63419 2 [2, 37, 857] ⟨p_2, p_37, p_857, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_70627 : Nat.Prime 70627 :=
  certify 70627 7 [2, 3, 79, 149] ⟨p_2, p_3, p_79, p_149, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_71473 : Nat.Prime 71473 :=
  certify 71473 5 [2, 2, 2, 2, 3, 1489] ⟨p_2, p_2, p_2, p_2, p_3, p_1489, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_73141 : Nat.Prime 73141 :=
  certify 73141 7 [2, 2, 3, 5, 23, 53] ⟨p_2, p_2, p_3, p_5, p_23, p_53, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_75709 : Nat.Prime 75709 :=
  certify 75709 2 [2, 2, 3, 3, 3, 701] ⟨p_2, p_2, p_3, p_3, p_3, p_701, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_76679 : Nat.Prime 76679 :=
  certify 76679 7 [2, 7, 5477] ⟨p_2, p_7, p_5477, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_86183 : Nat.Prime 86183 :=
  certify 86183 5 [2, 41, 1051] ⟨p_2, p_41, p_1051, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_87679 : Nat.Prime 87679 :=
  certify 87679 3 [2, 3, 3, 4871] ⟨p_2, p_3, p_3, p_4871, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_92111 : Nat.Prime 92111 :=
  certify 92111 13 [2, 5, 61, 151] ⟨p_2, p_5, p_61, p_151, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_94561 : Nat.Prime 94561 :=
  certify 94561 14 [2, 2, 2, 2, 2, 3, 5, 197] ⟨p_2, p_2, p_2, p_2, p_2, p_3, p_5, p_197, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_97001 : Nat.Prime 97001 :=
  certify 97001 3 [2, 2, 2, 5, 5, 5, 97] ⟨p_2, p_2, p_2, p_5, p_5, p_5, p_97, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_106303 : Nat.Prime 106303 :=
  certify 106303 3 [2, 3, 7, 2531] ⟨p_2, p_3, p_7, p_2531, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_114001 : Nat.Prime 114001 :=
  certify 114001 7 [2, 2, 2, 2, 3, 5, 5, 5, 19] ⟨p_2, p_2, p_2, p_2, p_3, p_5, p_5, p_5, p_19, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_115067 : Nat.Prime 115067 :=
  certify 115067 2 [2, 7, 8219] ⟨p_2, p_7, p_8219, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_121553 : Nat.Prime 121553 :=
  certify 121553 3 [2, 2, 2, 2, 71, 107] ⟨p_2, p_2, p_2, p_2, p_71, p_107, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_126839 : Nat.Prime 126839 :=
  certify 126839 11 [2, 63419] ⟨p_2, p_63419, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_128377 : Nat.Prime 128377 :=
  certify 128377 5 [2, 2, 2, 3, 3, 1783] ⟨p_2, p_2, p_2, p_3, p_3, p_1783, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_133571 : Nat.Prime 133571 :=
  certify 133571 2 [2, 5, 19, 19, 37] ⟨p_2, p_5, p_19, p_19, p_37, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_135427 : Nat.Prime 135427 :=
  certify 135427 2 [2, 3, 22571] ⟨p_2, p_3, p_22571, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_137029 : Nat.Prime 137029 :=
  certify 137029 10 [2, 2, 3, 19, 601] ⟨p_2, p_2, p_3, p_19, p_601, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_137743 : Nat.Prime 137743 :=
  certify 137743 3 [2, 3, 11, 2087] ⟨p_2, p_3, p_11, p_2087, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_141551 : Nat.Prime 141551 :=
  certify 141551 7 [2, 5, 5, 19, 149] ⟨p_2, p_5, p_5, p_19, p_149, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_142759 : Nat.Prime 142759 :=
  certify 142759 6 [2, 3, 3, 7, 11, 103] ⟨p_2, p_3, p_3, p_7, p_11, p_103, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_145721 : Nat.Prime 145721 :=
  certify 145721 3 [2, 2, 2, 5, 3643] ⟨p_2, p_2, p_2, p_5, p_3643, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_156329 : Nat.Prime 156329 :=
  certify 156329 3 [2, 2, 2, 19541] ⟨p_2, p_2, p_2, p_19541, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_157457 : Nat.Prime 157457 :=
  certify 157457 3 [2, 2, 2, 2, 13, 757] ⟨p_2, p_2, p_2, p_2, p_13, p_757, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_157951 : Nat.Prime 157951 :=
  certify 157951 3 [2, 3, 3, 3, 3, 3, 5, 5, 13] ⟨p_2, p_3, p_3, p_3, p_3, p_3, p_5, p_5, p_13, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_169243 : Nat.Prime 169243 :=
  certify 169243 2 [2, 3, 67, 421] ⟨p_2, p_3, p_67, p_421, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_171697 : Nat.Prime 171697 :=
  certify 171697 15 [2, 2, 2, 2, 3, 7, 7, 73] ⟨p_2, p_2, p_2, p_2, p_3, p_7, p_7, p_73, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_177223 : Nat.Prime 177223 :=
  certify 177223 3 [2, 3, 29537] ⟨p_2, p_3, p_29537, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_186343 : Nat.Prime 186343 :=
  certify 186343 5 [2, 3, 13, 2389] ⟨p_2, p_3, p_13, p_2389, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_198413 : Nat.Prime 198413 :=
  certify 198413 2 [2, 2, 49603] ⟨p_2, p_2, p_49603, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_202621 : Nat.Prime 202621 :=
  certify 202621 10 [2, 2, 3, 5, 11, 307] ⟨p_2, p_2, p_3, p_5, p_11, p_307, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_235789 : Nat.Prime 235789 :=
  certify 235789 2 [2, 2, 3, 7, 7, 401] ⟨p_2, p_2, p_3, p_7, p_7, p_401, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_253679 : Nat.Prime 253679 :=
  certify 253679 17 [2, 126839] ⟨p_2, p_126839, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_263101 : Nat.Prime 263101 :=
  certify 263101 2 [2, 2, 3, 5, 5, 877] ⟨p_2, p_2, p_3, p_5, p_5, p_877, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_264101 : Nat.Prime 264101 :=
  certify 264101 2 [2, 2, 5, 5, 19, 139] ⟨p_2, p_2, p_5, p_5, p_19, p_139, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_267143 : Nat.Prime 267143 :=
  certify 267143 5 [2, 133571] ⟨p_2, p_133571, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_271363 : Nat.Prime 271363 :=
  certify 271363 2 [2, 3, 7, 7, 13, 71] ⟨p_2, p_3, p_7, p_7, p_13, p_71, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_290041 : Nat.Prime 290041 :=
  certify 290041 35 [2, 2, 2, 3, 5, 2417] ⟨p_2, p_2, p_2, p_3, p_5, p_2417, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_313333 : Nat.Prime 313333 :=
  certify 313333 2 [2, 2, 3, 26111] ⟨p_2, p_2, p_3, p_26111, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_332687 : Nat.Prime 332687 :=
  certify 332687 5 [2, 397, 419] ⟨p_2, p_397, p_419, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_334861 : Nat.Prime 334861 :=
  certify 334861 10 [2, 2, 3, 5, 5581] ⟨p_2, p_2, p_3, p_5, p_5581, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_379679 : Nat.Prime 379679 :=
  certify 379679 11 [2, 13, 17, 859] ⟨p_2, p_13, p_17, p_859, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_389531 : Nat.Prime 389531 :=
  certify 389531 6 [2, 5, 38953] ⟨p_2, p_5, p_38953, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_406361 : Nat.Prime 406361 :=
  certify 406361 3 [2, 2, 2, 5, 10159] ⟨p_2, p_2, p_2, p_5, p_10159, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_416833 : Nat.Prime 416833 :=
  certify 416833 5 [2, 2, 2, 2, 2, 2, 3, 13, 167] ⟨p_2, p_2, p_2, p_2, p_2, p_2, p_3, p_13, p_167, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_421639 : Nat.Prime 421639 :=
  certify 421639 7 [2, 3, 7, 10039] ⟨p_2, p_3, p_7, p_10039, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_441349 : Nat.Prime 441349 :=
  certify 441349 6 [2, 2, 3, 36779] ⟨p_2, p_2, p_3, p_36779, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_502703 : Nat.Prime 502703 :=
  certify 502703 5 [2, 19, 13229] ⟨p_2, p_19, p_13229, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_531163 : Nat.Prime 531163 :=
  certify 531163 2 [2, 3, 3, 23, 1283] ⟨p_2, p_3, p_3, p_23, p_1283, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_537191 : Nat.Prime 537191 :=
  certify 537191 7 [2, 5, 53719] ⟨p_2, p_5, p_53719, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_547171 : Nat.Prime 547171 :=
  certify 547171 3 [2, 3, 5, 13, 23, 61] ⟨p_2, p_3, p_5, p_13, p_23, p_61, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_565661 : Nat.Prime 565661 :=
  certify 565661 2 [2, 2, 5, 28283] ⟨p_2, p_2, p_5, p_28283, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_671087 : Nat.Prime 671087 :=
  certify 671087 5 [2, 13, 53, 487] ⟨p_2, p_13, p_53, p_487, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_708893 : Nat.Prime 708893 :=
  certify 708893 2 [2, 2, 177223] ⟨p_2, p_2, p_177223, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_759359 : Nat.Prime 759359 :=
  certify 759359 17 [2, 379679] ⟨p_2, p_379679, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_789967 : Nat.Prime 789967 :=
  certify 789967 5 [2, 3, 3, 3, 14629] ⟨p_2, p_3, p_3, p_3, p_14629, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_832639 : Nat.Prime 832639 :=
  certify 832639 3 [2, 3, 73, 1901] ⟨p_2, p_3, p_73, p_1901, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_911549 : Nat.Prime 911549 :=
  certify 911549 2 [2, 2, 11, 20717] ⟨p_2, p_2, p_11, p_20717, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_918497 : Nat.Prime 918497 :=
  certify 918497 3 [2, 2, 2, 2, 2, 28703] ⟨p_2, p_2, p_2, p_2, p_2, p_28703, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_921331 : Nat.Prime 921331 :=
  certify 921331 2 [2, 3, 3, 5, 29, 353] ⟨p_2, p_3, p_3, p_5, p_29, p_353, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_987043 : Nat.Prime 987043 :=
  certify 987043 2 [2, 3, 7, 71, 331] ⟨p_2, p_3, p_7, p_71, p_331, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_1001197 : Nat.Prime 1001197 :=
  certify 1001197 2 [2, 2, 3, 3, 7, 29, 137] ⟨p_2, p_2, p_3, p_3, p_7, p_29, p_137, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_1026799 : Nat.Prime 1026799 :=
  certify 1026799 3 [2, 3, 19, 9007] ⟨p_2, p_3, p_19, p_9007, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_1033603 : Nat.Prime 1033603 :=
  certify 1033603 2 [2, 3, 31, 5557] ⟨p_2, p_3, p_31, p_5557, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_1056371 : Nat.Prime 1056371 :=
  certify 1056371 2 [2, 5, 7, 15091] ⟨p_2, p_5, p_7, p_15091, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_1132409 : Nat.Prime 1132409 :=
  certify 1132409 3 [2, 2, 2, 141551] ⟨p_2, p_2, p_2, p_141551, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_1136227 : Nat.Prime 1136227 :=
  certify 1136227 3 [2, 3, 7, 13, 2081] ⟨p_2, p_3, p_7, p_13, p_2081, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_1479539 : Nat.Prime 1479539 :=
  certify 1479539 2 [2, 193, 3833] ⟨p_2, p_193, p_3833, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_1534321 : Nat.Prime 1534321 :=
  certify 1534321 7 [2, 2, 2, 2, 3, 3, 5, 2131] ⟨p_2, p_2, p_2, p_2, p_3, p_3, p_5, p_2131, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_2269441 : Nat.Prime 2269441 :=
  certify 2269441 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 197] ⟨p_2, p_2, p_2, p_2, p_2, p_2, p_2, p_2, p_3, p_3, p_5, p_197, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_2380957 : Nat.Prime 2380957 :=
  certify 2380957 5 [2, 2, 3, 198413] ⟨p_2, p_2, p_3, p_198413, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_2431453 : Nat.Prime 2431453 :=
  certify 2431453 5 [2, 2, 3, 202621] ⟨p_2, p_2, p_3, p_202621, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_2574529 : Nat.Prime 2574529 :=
  certify 2574529 7 [2, 2, 2, 2, 2, 2, 3, 11, 23, 53] ⟨p_2, p_2, p_2, p_2, p_2, p_2, p_3, p_11, p_23, p_53, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_2932343 : Nat.Prime 2932343 :=
  certify 2932343 7 [2, 7, 43, 4871] ⟨p_2, p_7, p_43, p_4871, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_3014639 : Nat.Prime 3014639 :=
  certify 3014639 11 [2, 11, 137029] ⟨p_2, p_11, p_137029, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_3133331 : Nat.Prime 3133331 :=
  certify 3133331 2 [2, 5, 313333] ⟨p_2, p_5, p_313333, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_3299201 : Nat.Prime 3299201 :=
  certify 3299201 3 [2, 2, 2, 2, 2, 2, 2, 5, 5, 1031] ⟨p_2, p_2, p_2, p_2, p_2, p_2, p_2, p_5, p_5, p_1031, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_3914387 : Nat.Prime 3914387 :=
  certify 3914387 2 [2, 7, 17, 16447] ⟨p_2, p_7, p_17, p_16447, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_3968177 : Nat.Prime 3968177 :=
  certify 3968177 3 [2, 2, 2, 2, 37, 6703] ⟨p_2, p_2, p_2, p_2, p_37, p_6703, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_4134413 : Nat.Prime 4134413 :=
  certify 4134413 2 [2, 2, 1033603] ⟨p_2, p_2, p_1033603, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_4608007 : Nat.Prime 4608007 :=
  certify 4608007 3 [2, 3, 13, 59077] ⟨p_2, p_3, p_13, p_59077, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_4721933 : Nat.Prime 4721933 :=
  certify 4721933 2 [2, 2, 73, 103, 157] ⟨p_2, p_2, p_73, p_103, p_157, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_4856899 : Nat.Prime 4856899 :=
  certify 4856899 2 [2, 3, 397, 2039] ⟨p_2, p_3, p_397, p_2039, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_4932559 : Nat.Prime 4932559 :=
  certify 4932559 3 [2, 3, 3, 89, 3079] ⟨p_2, p_3, p_3, p_89, p_3079, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_5317049 : Nat.Prime 5317049 :=
  certify 5317049 3 [2, 2, 2, 11, 23, 37, 71] ⟨p_2, p_2, p_2, p_11, p_23, p_37, p_71, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_5357777 : Nat.Prime 5357777 :=
  certify 5357777 3 [2, 2, 2, 2, 334861] ⟨p_2, p_2, p_2, p_2, p_334861, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_5373931 : Nat.Prime 5373931 :=
  certify 5373931 2 [2, 3, 5, 271, 661] ⟨p_2, p_3, p_5, p_271, p_661, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_5757523 : Nat.Prime 5757523 :=
  certify 5757523 2 [2, 3, 197, 4871] ⟨p_2, p_3, p_197, p_4871, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_5840257 : Nat.Prime 5840257 :=
  certify 5840257 5 [2, 2, 2, 2, 2, 2, 2, 3, 67, 227] ⟨p_2, p_2, p_2, p_2, p_2, p_2, p_2, p_3, p_67, p_227, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_7079069 : Nat.Prime 7079069 :=
  certify 7079069 2 [2, 2, 1213, 1459] ⟨p_2, p_2, p_1213, p_1459, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_8552471 : Nat.Prime 8552471 :=
  certify 8552471 7 [2, 5, 19, 45013] ⟨p_2, p_5, p_19, p_45013, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_8630639 : Nat.Prime 8630639 :=
  certify 8630639 17 [2, 59, 73141] ⟨p_2, p_59, p_73141, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_8949961 : Nat.Prime 8949961 :=
  certify 8949961 13 [2, 2, 2, 3, 3, 3, 5, 8287] ⟨p_2, p_2, p_2, p_3, p_3, p_3, p_5, p_8287, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_9181511 : Nat.Prime 9181511 :=
  certify 9181511 22 [2, 5, 13, 70627] ⟨p_2, p_5, p_13, p_70627, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_9325579 : Nat.Prime 9325579 :=
  certify 9325579 3 [2, 3, 863, 1801] ⟨p_2, p_3, p_863, p_1801, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_10499549 : Nat.Prime 10499549 :=
  certify 10499549 2 [2, 2, 571, 4597] ⟨p_2, p_2, p_571, p_4597, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_11307913 : Nat.Prime 11307913 :=
  certify 11307913 15 [2, 2, 2, 3, 7, 11, 29, 211] ⟨p_2, p_2, p_2, p_3, p_7, p_11, p_29, p_211, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_11868509 : Nat.Prime 11868509 :=
  certify 11868509 2 [2, 2, 911, 3257] ⟨p_2, p_2, p_911, p_3257, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_14183413 : Nat.Prime 14183413 :=
  certify 14183413 2 [2, 2, 3, 797, 1483] ⟨p_2, p_2, p_3, p_797, p_1483, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_15017929 : Nat.Prime 15017929 :=
  certify 15017929 7 [2, 2, 2, 3, 97, 6451] ⟨p_2, p_2, p_2, p_3, p_97, p_6451, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_16371769 : Nat.Prime 16371769 :=
  certify 16371769 11 [2, 2, 2, 3, 7, 19, 23, 223] ⟨p_2, p_2, p_2, p_3, p_7, p_19, p_23, p_223, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_17104943 : Nat.Prime 17104943 :=
  certify 17104943 5 [2, 8552471] ⟨p_2, p_8552471, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_18277751 : Nat.Prime 18277751 :=
  certify 18277751 7 [2, 5, 5, 5, 113, 647] ⟨p_2, p_5, p_5, p_5, p_113, p_647, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_19245221 : Nat.Prime 19245221 :=
  certify 19245221 2 [2, 2, 5, 971, 991] ⟨p_2, p_2, p_5, p_971, p_991, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_22833347 : Nat.Prime 22833347 :=
  certify 22833347 2 [2, 17, 521, 1289] ⟨p_2, p_17, p_521, p_1289, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_24117113 : Nat.Prime 24117113 :=
  certify 24117113 3 [2, 2, 2, 3014639] ⟨p_2, p_2, p_2, p_3014639, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_26879947 : Nat.Prime 26879947 :=
  certify 26879947 2 [2, 3, 19, 235789] ⟨p_2, p_3, p_19, p_235789, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_28331599 : Nat.Prime 28331599 :=
  certify 28331599 3 [2, 3, 4721933] ⟨p_2, p_3, p_4721933, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_31016009 : Nat.Prime 31016009 :=
  certify 31016009 3 [2, 2, 2, 41, 94561] ⟨p_2, p_2, p_2, p_41, p_94561, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_31253597 : Nat.Prime 31253597 :=
  certify 31253597 2 [2, 2, 11, 23, 89, 347] ⟨p_2, p_2, p_11, p_23, p_89, p_347, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_31347871 : Nat.Prime 31347871 :=
  certify 31347871 7 [2, 3, 5, 983, 1063] ⟨p_2, p_3, p_5, p_983, p_1063, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_33585403 : Nat.Prime 33585403 :=
  certify 33585403 2 [2, 3, 73, 76679] ⟨p_2, p_3, p_73, p_76679, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_34067617 : Nat.Prime 34067617 :=
  certify 34067617 5 [2, 2, 2, 2, 2, 3, 11, 32261] ⟨p_2, p_2, p_2, p_2, p_2, p_3, p_11, p_32261, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_35170783 : Nat.Prime 35170783 :=
  certify 35170783 3 [2, 3, 1447, 4051] ⟨p_2, p_3, p_1447, p_4051, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_38313433 : Nat.Prime 38313433 :=
  certify 38313433 5 [2, 2, 2, 3, 3, 3, 89, 1993] ⟨p_2, p_2, p_2, p_3, p_3, p_3, p_89, p_1993, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_50345219 : Nat.Prime 50345219 :=
  certify 50345219 6 [2, 7, 11, 29, 11273] ⟨p_2, p_7, p_11, p_29, p_11273, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_52207381 : Nat.Prime 52207381 :=
  certify 52207381 11 [2, 2, 3, 3, 5, 290041] ⟨p_2, p_2, p_3, p_3, p_5, p_290041, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_73420079 : Nat.Prime 73420079 :=
  certify 73420079 13 [2, 139, 264101] ⟨p_2, p_139, p_264101, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_82736293 : Nat.Prime 82736293 :=
  certify 82736293 2 [2, 2, 3, 37, 186343] ⟨p_2, p_2, p_3, p_37, p_186343, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_87604549 : Nat.Prime 87604549 :=
  certify 87604549 6 [2, 2, 3, 53, 137743] ⟨p_2, p_2, p_3, p_53, p_137743, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_99778703 : Nat.Prime 99778703 :=
  certify 99778703 5 [2, 569, 87679] ⟨p_2, p_569, p_87679, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_106620071 : Nat.Prime 106620071 :=
  certify 106620071 23 [2, 5, 61, 277, 631] ⟨p_2, p_5, p_61, p_277, p_631, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_112263581 : Nat.Prime 112263581 :=
  certify 112263581 7 [2, 2, 5, 11, 13, 17, 2309] ⟨p_2, p_2, p_5, p_11, p_13, p_17, p_2309, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_133194407 : Nat.Prime 133194407 :=
  certify 133194407 5 [2, 53, 307, 4093] ⟨p_2, p_53, p_307, p_4093, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_140683133 : Nat.Prime 140683133 :=
  certify 140683133 2 [2, 2, 35170783] ⟨p_2, p_2, p_35170783, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_146840159 : Nat.Prime 146840159 :=
  certify 146840159 7 [2, 73420079] ⟨p_2, p_73420079, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_156799327 : Nat.Prime 156799327 :=
  certify 156799327 11 [2, 3, 23, 1136227] ⟨p_2, p_3, p_23, p_1136227, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_165267199 : Nat.Prime 165267199 :=
  certify 165267199 6 [2, 3, 3, 9181511] ⟨p_2, p_3, p_3, p_9181511, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_180926609 : Nat.Prime 180926609 :=
  certify 180926609 3 [2, 2, 2, 2, 11307913] ⟨p_2, p_2, p_2, p_2, p_11307913, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_182312477 : Nat.Prime 182312477 :=
  certify 182312477 2 [2, 2, 137, 332687] ⟨p_2, p_2, p_137, p_332687, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_182862451 : Nat.Prime 182862451 :=
  certify 182862451 2 [2, 3, 3, 5, 5, 406361] ⟨p_2, p_3, p_3, p_5, p_5, p_406361, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_190472497 : Nat.Prime 190472497 :=
  certify 190472497 7 [2, 2, 2, 2, 3, 3968177] ⟨p_2, p_2, p_2, p_2, p_3, p_3968177, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_195914623 : Nat.Prime 195914623 :=
  certify 195914623 3 [2, 3, 43, 759359] ⟨p_2, p_3, p_43, p_759359, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_198727597 : Nat.Prime 198727597 :=
  certify 198727597 2 [2, 2, 3, 3, 43, 128377] ⟨p_2, p_2, p_3, p_3, p_43, p_128377, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_207413399 : Nat.Prime 207413399 :=
  certify 207413399 7 [2, 101, 1026799] ⟨p_2, p_101, p_1026799, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_293680319 : Nat.Prime 293680319 :=
  certify 293680319 7 [2, 146840159] ⟨p_2, p_146840159, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_304543021 : Nat.Prime 304543021 :=
  certify 304543021 2 [2, 2, 3, 5, 19, 267143] ⟨p_2, p_2, p_3, p_5, p_19, p_267143, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_482627953 : Nat.Prime 482627953 :=
  certify 482627953 7 [2, 2, 2, 2, 3, 3, 23, 145721] ⟨p_2, p_2, p_2, p_2, p_3, p_3, p_23, p_145721, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_511026469 : Nat.Prime 511026469 :=
  certify 511026469 2 [2, 2, 3, 101, 421639] ⟨p_2, p_2, p_3, p_101, p_421639, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_582041963 : Nat.Prime 582041963 :=
  certify 582041963 2 [2, 59, 4932559] ⟨p_2, p_59, p_4932559, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_621950171 : Nat.Prime 621950171 :=
  certify 621950171 2 [2, 5, 1901, 32717] ⟨p_2, p_5, p_1901, p_32717, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_654870761 : Nat.Prime 654870761 :=
  certify 654870761 3 [2, 2, 2, 5, 16371769] ⟨p_2, p_2, p_2, p_5, p_16371769, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_776966627 : Nat.Prime 776966627 :=
  certify 776966627 2 [2, 37, 10499549] ⟨p_2, p_37, p_10499549, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_820650953 : Nat.Prime 820650953 :=
  certify 820650953 5 [2, 2, 2, 11, 9325579] ⟨p_2, p_2, p_2, p_11, p_9325579, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_914662687 : Nat.Prime 914662687 :=
  certify 914662687 5 [2, 3, 7, 41, 531163] ⟨p_2, p_3, p_7, p_41, p_531163, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_964058539 : Nat.Prime 964058539 :=
  certify 964058539 2 [2, 3, 43, 1171, 3191] ⟨p_2, p_3, p_43, p_1171, p_3191, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_1055405189 : Nat.Prime 1055405189 :=
  certify 1055405189 2 [2, 2, 233, 1132409] ⟨p_2, p_2, p_233, p_1132409, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_1063488977 : Nat.Prime 1063488977 :=
  certify 1063488977 3 [2, 2, 2, 2, 11, 19, 31, 10259] ⟨p_2, p_2, p_2, p_2, p_11, p_19, p_31, p_10259, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_1066697551 : Nat.Prime 1066697551 :=
  certify 1066697551 3 [2, 3, 3, 5, 5, 1187, 1997] ⟨p_2, p_3, p_3, p_5, p_5, p_1187, p_1997, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_1142834983 : Nat.Prime 1142834983 :=
  certify 1142834983 3 [2, 3, 190472497] ⟨p_2, p_3, p_190472497, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_1159244257 : Nat.Prime 1159244257 :=
  certify 1159244257 5 [2, 2, 2, 2, 2, 3, 31, 389531] ⟨p_2, p_2, p_2, p_2, p_2, p_3, p_31, p_389531, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_1713134699 : Nat.Prime 1713134699 :=
  certify 1713134699 2 [2, 11, 11, 7079069] ⟨p_2, p_11, p_11, p_7079069, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_1776500881 : Nat.Prime 1776500881 :=
  certify 1776500881 17 [2, 2, 2, 2, 3, 5, 7, 7, 11, 31, 443] ⟨p_2, p_2, p_2, p_2, p_3, p_5, p_7, p_7, p_11, p_31, p_443, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_2815328653 : Nat.Prime 2815328653 :=
  certify 2815328653 14 [2, 2, 3, 2207, 106303] ⟨p_2, p_2, p_3, p_2207, p_106303, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_2980987609 : Nat.Prime 2980987609 :=
  certify 2980987609 13 [2, 2, 2, 3, 227, 547171] ⟨p_2, p_2, p_2, p_3, p_227, p_547171, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_3395244683 : Nat.Prime 3395244683 :=
  certify 3395244683 2 [2, 23, 31, 2380957] ⟨p_2, p_23, p_31, p_2380957, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_3628042331 : Nat.Prime 3628042331 :=
  certify 3628042331 2 [2, 5, 11, 47, 73, 9613] ⟨p_2, p_5, p_11, p_47, p_73, p_9613, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_3820079381 : Nat.Prime 3820079381 :=
  certify 3820079381 2 [2, 2, 5, 13, 13, 757, 1493] ⟨p_2, p_2, p_5, p_13, p_13, p_757, p_1493, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_4532304827 : Nat.Prime 4532304827 :=
  certify 4532304827 2 [2, 7, 1193, 271363] ⟨p_2, p_7, p_1193, p_271363, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_4787129993 : Nat.Prime 4787129993 :=
  certify 4787129993 3 [2, 2, 2, 29, 181, 114001] ⟨p_2, p_2, p_2, p_29, p_181, p_114001, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_5335531687 : Nat.Prime 5335531687 :=
  certify 5335531687 5 [2, 3, 3, 11519, 25733] ⟨p_2, p_3, p_3, p_11519, p_25733, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_5623674799 : Nat.Prime 5623674799 :=
  certify 5623674799 3 [2, 3, 7, 59, 2269441] ⟨p_2, p_3, p_7, p_59, p_2269441, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_6156530189 : Nat.Prime 6156530189 :=
  certify 6156530189 2 [2, 2, 31, 47, 1056371] ⟨p_2, p_2, p_31, p_47, p_1056371, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_6203685437 : Nat.Prime 6203685437 :=
  certify 6203685437 3 [2, 2, 13, 8581, 13903] ⟨p_2, p_2, p_13, p_8581, p_13903, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_6222401971 : Nat.Prime 6222401971 :=
  certify 6222401971 3 [2, 3, 5, 207413399] ⟨p_2, p_3, p_5, p_207413399, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_6666537343 : Nat.Prime 6666537343 :=
  certify 6666537343 6 [2, 3, 29, 38313433] ⟨p_2, p_3, p_29, p_38313433, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_6762257917 : Nat.Prime 6762257917 :=
  certify 6762257917 2 [2, 2, 3, 43, 47, 53, 5261] ⟨p_2, p_2, p_3, p_43, p_47, p_53, p_5261, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_9993284579 : Nat.Prime 9993284579 :=
  certify 9993284579 2 [2, 421, 11868509] ⟨p_2, p_421, p_11868509, trivial⟩ (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def p_10362921661 : Nat.Prime 10362921661 :=
  certify 10362921661 10 [2, 2, 3, 3, 5, 7, 13, 59, 10723] ⟨p_2, p_2, p_3, p_3, p_5, p_7, p_13, p_59, p_10723, trivial⟩ (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def intervals : ℕ → {qs : List ℕ // AllPrime qs}
  | 1 => ⟨[61, 241, 1381, 7741, 45121, 263101, 1534321, 8949961, 52207381, 304543021, 1776500881, 10362921661], ⟨p_61, p_241, p_1381, p_7741, p_45121, p_263101, p_1534321, p_8949961, p_52207381, p_304543021, p_1776500881, p_10362921661, trivial⟩⟩
  | 7 => ⟨[127, 727, 4027, 23227, 135427, 789967, 4608007, 26879947, 156799327, 914662687, 5335531687], ⟨p_127, p_727, p_4027, p_23227, p_135427, p_789967, p_4608007, p_26879947, p_156799327, p_914662687, p_5335531687, trivial⟩⟩
  | 11 => ⟨[131, 491, 2711, 15791, 92111, 537191, 3133331, 18277751, 106620071, 621950171, 3628042331], ⟨p_131, p_491, p_2711, p_15791, p_92111, p_537191, p_3133331, p_18277751, p_106620071, p_621950171, p_3628042331, trivial⟩⟩
  | 13 => ⟨[73, 373, 2113, 12253, 71473, 416833, 2431453, 14183413, 82736293, 482627953, 2815328653], ⟨p_73, p_373, p_2113, p_12253, p_71473, p_416833, p_2431453, p_14183413, p_82736293, p_482627953, p_2815328653, trivial⟩⟩
  | 17 => ⟨[137, 797, 4637, 27017, 157457, 918497, 5357777, 31253597, 182312477, 1063488977, 6203685437], ⟨p_137, p_797, p_4637, p_27017, p_157457, p_918497, p_5357777, p_31253597, p_182312477, p_1063488977, p_6203685437, trivial⟩⟩
  | 19 => ⟨[139, 739, 4219, 24499, 142759, 832639, 4856899, 28331599, 165267199, 964058539, 5623674799], ⟨p_139, p_739, p_4219, p_24499, p_142759, p_832639, p_4856899, p_28331599, p_165267199, p_964058539, p_5623674799, trivial⟩⟩
  | 23 => ⟨[83, 443, 2543, 14783, 86183, 502703, 2932343, 17104943, 99778703, 582041963, 3395244683], ⟨p_83, p_443, p_2543, p_14783, p_86183, p_502703, p_2932343, p_17104943, p_99778703, p_582041963, p_3395244683, trivial⟩⟩
  | 29 => ⟨[149, 809, 4649, 26849, 156329, 911549, 5317049, 31016009, 180926609, 1055405189, 6156530189], ⟨p_149, p_809, p_4649, p_26849, p_156329, p_911549, p_5317049, p_31016009, p_180926609, p_1055405189, p_6156530189, trivial⟩⟩
  | 31 => ⟨[151, 811, 4651, 27091, 157951, 921331, 5373931, 31347871, 182862451, 1066697551, 6222401971], ⟨p_151, p_811, p_4651, p_27091, p_157951, p_921331, p_5373931, p_31347871, p_182862451, p_1066697551, p_6222401971, trivial⟩⟩
  | 37 => ⟨[157, 877, 5077, 29437, 171697, 1001197, 5840257, 34067617, 198727597, 1159244257, 6762257917], ⟨p_157, p_877, p_5077, p_29437, p_171697, p_1001197, p_5840257, p_34067617, p_198727597, p_1159244257, p_6762257917, trivial⟩⟩
  | 41 => ⟨[101, 521, 2861, 16661, 97001, 565661, 3299201, 19245221, 112263581, 654870761, 3820079381], ⟨p_101, p_521, p_2861, p_16661, p_97001, p_565661, p_3299201, p_19245221, p_112263581, p_654870761, p_3820079381, trivial⟩⟩
  | 43 => ⟨[163, 883, 5023, 29023, 169243, 987043, 5757523, 33585403, 195914623, 1142834983, 6666537343], ⟨p_163, p_883, p_5023, p_29023, p_169243, p_987043, p_5757523, p_33585403, p_195914623, p_1142834983, p_6666537343, trivial⟩⟩
  | 47 => ⟨[107, 587, 3407, 19727, 115067, 671087, 3914387, 22833347, 133194407, 776966627, 4532304827], ⟨p_107, p_587, p_3407, p_19727, p_115067, p_671087, p_3914387, p_22833347, p_133194407, p_776966627, p_4532304827, trivial⟩⟩
  | 49 => ⟨[109, 409, 2269, 13009, 75709, 441349, 2574529, 15017929, 87604549, 511026469, 2980987609], ⟨p_109, p_409, p_2269, p_13009, p_75709, p_441349, p_2574529, p_15017929, p_87604549, p_511026469, p_2980987609, trivial⟩⟩
  | 53 => ⟨[113, 653, 3593, 20873, 121553, 708893, 4134413, 24117113, 140683133, 820650953, 4787129993], ⟨p_113, p_653, p_3593, p_20873, p_121553, p_708893, p_4134413, p_24117113, p_140683133, p_820650953, p_4787129993, trivial⟩⟩
  | 59 => ⟨[59, 239, 1319, 7559, 43499, 253679, 1479539, 8630639, 50345219, 293680319, 1713134699, 9993284579], ⟨p_59, p_239, p_1319, p_7559, p_43499, p_253679, p_1479539, p_8630639, p_50345219, p_293680319, p_1713134699, p_9993284579, trivial⟩⟩
  | _ => ⟨[], trivial⟩

/- The next certified prime covers the interval from `lo` up to `35*q`. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def checkCover (a bound lo : ℕ) : List ℕ → Bool
  | [] => decide (bound ≤ lo)
  | q :: qs => decide (35 ≤ q ∧ q % 60 = a ∧ 6*q < lo ∧ lo < 35*q) &&
      checkCover a bound (35*q) qs

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def cover_sound {a bound lo p : ℕ} (qs : List ℕ) (hqs : AllPrime qs)
    (hc : checkCover a bound lo qs = true) (hp : p.Prime) (ha : p % 60 = a)
    (hlo : lo ≤ p) (hhi : p < bound) : ¬ (∏ k ∈ Ico 2 p, p % k) ∣ p.factorial := by
  induction qs generalizing lo with
  | nil => simp [checkCover] at hc; omega
  | cons q qs ih =>
    simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases h : p < 35*q
    · exact interval_obstruction hp hqs.1 hc.1.1 (lt_of_lt_of_le hc.1.2.2.1 hlo) h
        (hc.1.2.1.trans ha.symm)
    · exact ih hqs.2 hc.2 (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def rows_cover : ∀ a : Fin 60, a.val.Coprime 60 →
    checkCover a.val 64000000000 1000 (intervals a.val).val = true := by decide +kernel

/- The complete finite certificate for primes above the direct computation. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def large_finite {p : ℕ} (hp : p.Prime) (hlo : 1000 ≤ p) (hhi : p < 64000000000) :
    ¬ (∏ k ∈ Ico 2 p, p % k) ∣ p.factorial := by
  let a : Fin 60 := ⟨p % 60, Nat.mod_lt _ (by decide)⟩
  have hcop : p.Coprime 60 := hp.coprime_iff_not_dvd.mpr fun h =>
    (by have := Nat.le_of_dvd (by decide : 0 < 60) h; omega)
  have hcop' : a.val.Coprime 60 := by
    change (p % 60).gcd 60 = 1
    rw [← Nat.gcd_rec 60 p, Nat.gcd_comm]
    exact hcop
  exact cover_sound (intervals a.val).val (intervals a.val).property
    (rows_cover a hcop') hp rfl hlo hhi

/- The exact one-based set of indices in the registered root. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
def listedIndices : Finset ℕ := Icc 1 19 ∪ Icc 21 27 ∪ {29, 30, 35, 38, 39, 40, 53}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private abbrev dividesFactorial (p : ℕ) := (∏ k ∈ Ico 2 p, p % k) ∣ p.factorial

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_0 : ∀ i : Fin 48, let p := 0 + i.val; p.Prime → (dividesFactorial p ↔ p.primeCounting' + 1 ∈ listedIndices) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_48 : ∀ i : Fin 48, let p := 48 + i.val; p.Prime → (dividesFactorial p ↔ p.primeCounting' + 1 ∈ listedIndices) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_96 : ∀ i : Fin 48, let p := 96 + i.val; p.Prime → (dividesFactorial p ↔ p.primeCounting' + 1 ∈ listedIndices) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_144 : ∀ i : Fin 48, let p := 144 + i.val; p.Prime → (dividesFactorial p ↔ p.primeCounting' + 1 ∈ listedIndices) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_192 : ∀ i : Fin 48, let p := 192 + i.val; p.Prime → (dividesFactorial p ↔ p.primeCounting' + 1 ∈ listedIndices) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_240 : ∀ i : Fin 11, let p := 240 + i.val; p.Prime → (dividesFactorial p ↔ p.primeCounting' + 1 ∈ listedIndices) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem small_0 (p : ℕ) (hp : p.Prime) (hl : 0 ≤ p) (hu : p < 251) :
    (dividesFactorial p ↔ p.primeCounting' + 1 ∈ listedIndices) := by
  by_cases h_48 : p < 48
  · have h := block_0 ⟨p-0, by omega⟩
    have hval : 0 + (p-0) = p := by omega
    simp only [hval] at h
    exact h hp
  by_cases h_96 : p < 96
  · have h := block_48 ⟨p-48, by omega⟩
    have hval : 48 + (p-48) = p := by omega
    simp only [hval] at h
    exact h hp
  by_cases h_144 : p < 144
  · have h := block_96 ⟨p-96, by omega⟩
    have hval : 96 + (p-96) = p := by omega
    simp only [hval] at h
    exact h hp
  by_cases h_192 : p < 192
  · have h := block_144 ⟨p-144, by omega⟩
    have hval : 144 + (p-144) = p := by omega
    simp only [hval] at h
    exact h hp
  by_cases h_240 : p < 240
  · have h := block_192 ⟨p-192, by omega⟩
    have hval : 192 + (p-192) = p := by omega
    simp only [hval] at h
    exact h hp
  have h := block_240 ⟨p-240, by omega⟩
  have hval : 240 + (p-240) = p := by omega
  simp only [hval] at h
  exact h hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_251 : ∀ i : Fin 48, let p := 251 + i.val; p.Prime → ¬ dividesFactorial p := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_299 : ∀ i : Fin 48, let p := 299 + i.val; p.Prime → ¬ dividesFactorial p := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_347 : ∀ i : Fin 48, let p := 347 + i.val; p.Prime → ¬ dividesFactorial p := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_395 : ∀ i : Fin 48, let p := 395 + i.val; p.Prime → ¬ dividesFactorial p := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_443 : ∀ i : Fin 48, let p := 443 + i.val; p.Prime → ¬ dividesFactorial p := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_491 : ∀ i : Fin 48, let p := 491 + i.val; p.Prime → ¬ dividesFactorial p := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_539 : ∀ i : Fin 48, let p := 539 + i.val; p.Prime → ¬ dividesFactorial p := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_587 : ∀ i : Fin 48, let p := 587 + i.val; p.Prime → ¬ dividesFactorial p := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_635 : ∀ i : Fin 48, let p := 635 + i.val; p.Prime → ¬ dividesFactorial p := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_683 : ∀ i : Fin 48, let p := 683 + i.val; p.Prime → ¬ dividesFactorial p := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_731 : ∀ i : Fin 48, let p := 731 + i.val; p.Prime → ¬ dividesFactorial p := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_779 : ∀ i : Fin 48, let p := 779 + i.val; p.Prime → ¬ dividesFactorial p := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_827 : ∀ i : Fin 48, let p := 827 + i.val; p.Prime → ¬ dividesFactorial p := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_875 : ∀ i : Fin 48, let p := 875 + i.val; p.Prime → ¬ dividesFactorial p := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_923 : ∀ i : Fin 48, let p := 923 + i.val; p.Prime → ¬ dividesFactorial p := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block_971 : ∀ i : Fin 29, let p := 971 + i.val; p.Prime → ¬ dividesFactorial p := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem small_251 (p : ℕ) (hp : p.Prime) (hl : 251 ≤ p) (hu : p < 1000) :
    ¬ dividesFactorial p := by
  by_cases h_299 : p < 299
  · have h := block_251 ⟨p-251, by omega⟩
    have hval : 251 + (p-251) = p := by omega
    simp only [hval] at h
    exact h hp
  by_cases h_347 : p < 347
  · have h := block_299 ⟨p-299, by omega⟩
    have hval : 299 + (p-299) = p := by omega
    simp only [hval] at h
    exact h hp
  by_cases h_395 : p < 395
  · have h := block_347 ⟨p-347, by omega⟩
    have hval : 347 + (p-347) = p := by omega
    simp only [hval] at h
    exact h hp
  by_cases h_443 : p < 443
  · have h := block_395 ⟨p-395, by omega⟩
    have hval : 395 + (p-395) = p := by omega
    simp only [hval] at h
    exact h hp
  by_cases h_491 : p < 491
  · have h := block_443 ⟨p-443, by omega⟩
    have hval : 443 + (p-443) = p := by omega
    simp only [hval] at h
    exact h hp
  by_cases h_539 : p < 539
  · have h := block_491 ⟨p-491, by omega⟩
    have hval : 491 + (p-491) = p := by omega
    simp only [hval] at h
    exact h hp
  by_cases h_587 : p < 587
  · have h := block_539 ⟨p-539, by omega⟩
    have hval : 539 + (p-539) = p := by omega
    simp only [hval] at h
    exact h hp
  by_cases h_635 : p < 635
  · have h := block_587 ⟨p-587, by omega⟩
    have hval : 587 + (p-587) = p := by omega
    simp only [hval] at h
    exact h hp
  by_cases h_683 : p < 683
  · have h := block_635 ⟨p-635, by omega⟩
    have hval : 635 + (p-635) = p := by omega
    simp only [hval] at h
    exact h hp
  by_cases h_731 : p < 731
  · have h := block_683 ⟨p-683, by omega⟩
    have hval : 683 + (p-683) = p := by omega
    simp only [hval] at h
    exact h hp
  by_cases h_779 : p < 779
  · have h := block_731 ⟨p-731, by omega⟩
    have hval : 731 + (p-731) = p := by omega
    simp only [hval] at h
    exact h hp
  by_cases h_827 : p < 827
  · have h := block_779 ⟨p-779, by omega⟩
    have hval : 779 + (p-779) = p := by omega
    simp only [hval] at h
    exact h hp
  by_cases h_875 : p < 875
  · have h := block_827 ⟨p-827, by omega⟩
    have hval : 827 + (p-827) = p := by omega
    simp only [hval] at h
    exact h hp
  by_cases h_923 : p < 923
  · have h := block_875 ⟨p-875, by omega⟩
    have hval : 875 + (p-875) = p := by omega
    simp only [hval] at h
    exact h hp
  by_cases h_971 : p < 971
  · have h := block_923 ⟨p-923, by omega⟩
    have hval : 923 + (p-923) = p := by omega
    simp only [hval] at h
    exact h hp
  have h := block_971 ⟨p-971, by omega⟩
  have hval : 971 + (p-971) = p := by omega
  simp only [hval] at h
  exact h hp

/- The registered equivalence holds for every prime below the analytic cutoff. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
def finite_classification {p : ℕ} (hp : p.Prime) (hhi : p < 64000000000) :
    ((∏ k ∈ Ico 2 p, p % k) ∣ p.factorial ↔ p.primeCounting' + 1 ∈ listedIndices) := by
  by_cases h : p < 251
  · exact small_0 p hp (Nat.zero_le _) h
  · have hnot : ¬ dividesFactorial p := by
      by_cases h' : p < 1000
      · exact small_251 p hp (by omega) h'
      · exact large_finite hp (by omega) hhi
    have hl := Nat.monotone_primeCounting' (show 251 ≤ p by omega)
    have he : (251 : ℕ).primeCounting' = 53 := by decide +kernel
    rw [he] at hl
    change dividesFactorial p ↔ _
    simp [listedIndices, hnot] ; omega

/- Exact one-based indexing, as in `OMA.S_oeis_a180493.main`. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem finite_root (n : ℕ) (hn : 1 ≤ n) (hhi : Nat.nth Nat.Prime (n-1) < 64000000000) :
    let p := Nat.nth Nat.Prime (n-1)
    ((∏ k ∈ Ico 2 p, p % k) ∣ p.factorial ↔ n ∈ listedIndices) := by
  have h := finite_classification (Nat.prime_nth_prime (n-1)) hhi
  rwa [Nat.primeCounting'_nth_eq, Nat.sub_add_cancel hn] at h

end RemainderProduct

open Finset Real
namespace ProgressionEstimate
noncomputable section

def H (x : ℝ) : ℝ := x * Real.log x - x

theorem H_increment {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) * Real.log x ≤ H y - H x ∧ H y - H x ≤ (y - x) * Real.log y := by
  have hy : 0 < y := hx.trans_le hxy
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at h₁
  rw [Real.log_div hy.ne' hx.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₁ hy.le
  have h₄ := mul_le_mul_of_nonneg_right h₂ hx.le
  field_simp [hx.ne', hy.ne'] at h₃ h₄
  dsimp [H]
  constructor <;> nlinarith

def logAP (q r k : ℕ) : ℝ := ∑ j ∈ range k, Real.log (r + q*j : ℕ)

theorem logAP_bracket (q r k : ℕ) (hq : 0 < q) (hr : 0 < r) :
    let E : ℝ := (r:ℝ) + q*k
    H E - H r - (q:ℝ) * (Real.log E - Real.log r) ≤ q * logAP q r k ∧
    q * logAP q r k ≤ H E - H r := by
  induction k with
  | zero => simp [logAP]
  | succ k ih =>
    let x : ℝ := (r:ℝ) + q*k
    have hx : 0 < x := by dsimp [x]; positivity
    have hq' : 0 ≤ (q:ℝ) := by positivity
    have hi := H_increment hx (show x ≤ x + q by linarith)
    change H x - H r - (q:ℝ)*(Real.log x - Real.log r) ≤ _ ∧ _ ≤ H x - H r at ih
    have hs : logAP q r (k+1) = logAP q r k + Real.log x := by
      simp [logAP, sum_range_succ, x]
    dsimp only
    rw [hs, Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    change _ ≤ (q:ℝ)*(_ + Real.log x) ∧ (q:ℝ)*(_ + Real.log x) ≤ _
    change (x+q-x)*Real.log x ≤ _ ∧ _ ≤ (x+q-x)*Real.log (x+q) at hi
    have hxe : (r:ℝ)+q*k+q = x+q := rfl
    rw [hxe]
    constructor <;> nlinarith [hi.1, hi.2, ih.1, ih.2]
end
end ProgressionEstimate

open Finset Real
namespace ProgressionEstimate
noncomputable section

/- Number of terms in the class represented by s in 1,...,60 at most N. -/
def count (N s : ℕ) : ℕ := (N + 60 - s) / 60

theorem count_endpoint {N s : ℕ} (hs : 1 ≤ s) (hu : s ≤ 60) :
    N < s + 60 * count N s ∧ s + 60 * count N s ≤ N + 60 := by
  dsimp [count]
  omega

theorem log_le_two_sqrt {y : ℝ} (hy : 0 ≤ y) : Real.log y ≤ 2 * √y := by
  have hh := Real.log_sqrt hy
  by_cases hz : y = 0
  · simp [hz]
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (lt_of_le_of_ne hy (Ne.symm hz)))
  linarith

/- Uniform error in the logarithmic product of a single residue class. -/
def progression_error {X t : ℝ} {N s : ℕ} (hX : 10000 ≤ X)
    (ht : 1 ≤ t) (htX : t ≤ X) (hN₁ : (N:ℝ) ≤ t) (hN₂ : t < (N:ℝ)+1)
    (hs : 1 ≤ s) (hu : s ≤ 60) :
    |logAP 60 s (count N s) - H t / 60| ≤ 9 * √X := by
  let k := count N s
  let E : ℝ := s + 60*(k:ℝ)
  have he := count_endpoint (N:=N) hs hu
  have het : t ≤ E := by
    have hh : (N:ℝ)+1 ≤ E := by
      dsimp [E, k]; exact_mod_cast (Nat.succ_le_of_lt he.1)
    linarith
  have he' : E ≤ (N:ℝ) + 60 := by
    dsimp [E, k]; exact_mod_cast he.2
  have heX : E ≤ 4*X := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hE0 : 0 < E := by linarith
  have hspos : 0 < (s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have hs60 : (s:ℝ) ≤ 60 := by exact_mod_cast hu
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hslog := Real.log_nonneg hs1
  have hel := Real.log_nonneg (ht.trans het)
  have hlog : Real.log E ≤ 4 * √X := by
    have hm := Real.sqrt_le_sqrt heX
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num) |>.mpr (by norm_num : (4:ℝ)=2^2)] at hm
    linarith [log_le_two_sqrt hE0.le]
  have hrX : 100 ≤ √X := (Real.le_sqrt (by norm_num) hX0).2 (by linarith)
  have hsr : H s ≤ 60 * √X := by
    have hh := Real.log_le_sub_one_of_pos hspos
    dsimp [H]
    nlinarith [mul_le_mul_of_nonneg_left hh hspos.le,
      mul_nonneg (sub_nonneg.mpr hs60) (sub_nonneg.mpr hs60), mul_nonneg hspos.le (sub_nonneg.mpr hs60)]
  have hsrl : -(60:ℝ) ≤ H s := by
    dsimp [H]; nlinarith [mul_nonneg hspos.le hslog]
  have hi := H_increment (show 0<t by linarith) het
  have hb := logAP_bracket 60 s k (by decide) (by omega)
  change H E - H s - 60 * (Real.log E - Real.log s) ≤ 60 * logAP 60 s k ∧
    60 * logAP 60 s k ≤ H E - H s at hb
  have hdiff : H E - H t ≤ 60 * Real.log E := by
    apply hi.2.trans; apply mul_le_mul_of_nonneg_right _ hel; linarith
  have hinc : 0 ≤ H E - H t := (mul_nonneg (sub_nonneg.mpr het) (Real.log_nonneg ht)).trans hi.1
  change |logAP 60 s k - H t / 60| ≤ _
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2]
end
end ProgressionEstimate

open Finset Real ArithmeticFunction
namespace ProgressionEstimate
noncomputable section

def unitsTo (X : ℕ) := (Ioc 0 X).filter (fun d => d.Coprime 60)
def terms (N s : ℕ) := (Ioc 0 N).filter (fun m => m % 60 = s)
def inv60 (d : ℕ) := (d % 60)^3 % 60

theorem cop_mod (n : ℕ) : (n%60).Coprime 60 ↔ n.Coprime 60 := by
  change Nat.gcd (n % 60) 60 = 1 ↔ Nat.gcd n 60 = 1
  rw [← Nat.gcd_rec, Nat.gcd_comm]

theorem unit_pos {s : ℕ} (h : s.Coprime 60) : 0 < s := by
  by_contra! h0
  have : s = 0 := by omega
  simp [this] at h

def inv60_mul (d : ℕ) (hd : d.Coprime 60) : inv60 d * d ≡ 1 [MOD 60] := by
  have hh : ∀ a : Fin 60, a.val.Coprime 60 → a.val^3%60*a.val%60=1 := by decide +kernel
  have h := hh ⟨d%60, Nat.mod_lt _ (by decide)⟩ ((cop_mod d).2 hd)
  simpa only [Nat.ModEq, inv60, Nat.mul_mod, Nat.mod_mod] using h

theorem unit_shift {d m s : ℕ} (hd : d.Coprime 60) :
    d*m ≡ s [MOD 60] ↔ m ≡ inv60 d*s [MOD 60] := by
  have h₁ := inv60_mul d hd
  constructor
  · intro hm
    have H := hm.mul_left (inv60 d)
    rw [← Nat.mul_assoc] at H
    exact (by simpa using (h₁.mul_right m).symm : m ≡ inv60 d * d * m [MOD 60]).trans H
  · intro hm
    have H := hm.mul_left d
    rw [← Nat.mul_assoc, Nat.mul_comm d (inv60 d)] at H
    exact H.trans (by simpa using h₁.mul_right s)

theorem inv60_unit {d : ℕ} (hd : d.Coprime 60) : (inv60 d).Coprime 60 :=
  Nat.coprime_of_mul_modEq_one d (inv60_mul d hd)

theorem terms_image {N s : ℕ} (hs : 0<s) (hu : s<60) :
    (range (count N s)).image (fun j => s+60*j) = terms N s := by
  ext m
  simp only [terms, mem_image, mem_range, mem_filter, mem_Ioc, count]
  constructor
  · rintro ⟨j,hj,rfl⟩
    constructor
    · constructor <;> omega
    · omega
  · rintro ⟨⟨hm,hmN⟩,hmod⟩
    exact ⟨m/60, by omega, by omega⟩

theorem card_terms {N s : ℕ} (hs : 0<s) (hu : s<60) : (terms N s).card = count N s := by
  rw [← terms_image hs hu, card_image_of_injective]
  · simp
  · intro a b h; dsimp at h; omega

theorem logAP_terms {N s : ℕ} (hs : 0<s) (hu : s<60) :
    logAP 60 s (count N s) = ∑ n ∈ terms N s, Real.log n := by
  rw [← terms_image hs hu, sum_image]
  · rfl
  · intro x hx y hy he; dsimp at he; omega

theorem terms_multiples {N s d : ℕ} (hd0 : 0<d) (hd : d.Coprime 60) (hu : s<60) :
    (terms N s).filter (fun m => d ∣ m) =
    (terms (N/d) ((inv60 d*s)%60)).image (fun j => d*j) := by
  ext m
  simp only [terms, mem_filter, mem_Ioc, mem_image]
  constructor
  · rintro ⟨⟨⟨hm,hmN⟩,hms⟩,j,rfl⟩
    have hj0 : 0 < j := by
      by_contra! h
      have hz : j = 0 := by omega
      simp [hz] at hm
    refine ⟨j, ⟨⟨hj0, (Nat.le_div_iff_mul_le hd0).2 (by simpa [Nat.mul_comm] using hmN)⟩, ?_⟩, rfl⟩
    exact (unit_shift hd).1 (show d*j ≡ s [MOD 60] by simpa [Nat.ModEq,Nat.mod_eq_of_lt hu] using hms)
  · rintro ⟨j,⟨⟨hj,hjN⟩,hjs⟩,rfl⟩
    refine ⟨⟨⟨Nat.mul_pos hd0 hj, ?_⟩,?_⟩, dvd_mul_right d j⟩
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd0).1 hjN
    · have h := (unit_shift hd).2 (show j ≡ inv60 d*s [MOD 60] from hjs)
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hu] using h

/- Decompose every log in the progression into its von Mangoldt divisor sum. -/
def convolution {N X s : ℕ} (hNX : N ≤ X) (hs : s.Coprime 60) (hu : s<60) :
    logAP 60 s (count N s) =
      ∑ d ∈ unitsTo X, vonMangoldt d * (count (N/d) ((inv60 d*s)%60) : ℕ) := by
  classical
  rw [logAP_terms (unit_pos hs) hu]
  have hdiv (n : ℕ) (hn : n ∈ terms N s) :
      n.divisors = (unitsTo X).filter (fun d => d ∣ n) := by
    obtain ⟨⟨hn0,hnN⟩,hns⟩ := (show (0<n ∧ n≤N) ∧ n%60=s from by simpa [terms] using hn)
    have hnc : n.Coprime 60 := (cop_mod n).1 (hns.symm ▸ hs)
    ext d
    simp only [Nat.mem_divisors, unitsTo, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hd,_⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd hn0,(Nat.le_of_dvd hn0 hd).trans (hnN.trans hNX)⟩,
        hnc.coprime_dvd_left hd⟩, hd⟩
    · exact fun h => ⟨h.2, hn0.ne'⟩
  calc
    _ = ∑ n ∈ terms N s, ∑ d ∈ unitsTo X, if d ∣ n then vonMangoldt d else 0 := by
      apply sum_congr rfl; intro n hn
      rw [← vonMangoldt_sum, hdiv n hn, sum_filter]
    _ = ∑ d ∈ unitsTo X, ∑ n ∈ terms N s, if d ∣ n then vonMangoldt d else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl; intro d hd
      obtain ⟨⟨hd0,_⟩,hdc⟩ := (show (0<d ∧ d≤X) ∧ d.Coprime 60 from by simpa [unitsTo] using hd)
      have hc := (cop_mod _).2 (Nat.Coprime.mul_left (inv60_unit hdc) hs)
      rw [← sum_filter, sum_const, terms_multiples hd0 hdc hu, card_image_of_injective, card_terms (unit_pos hc) (Nat.mod_lt _ (by decide)), nsmul_eq_mul, mul_comm]
      intro x y he; exact Nat.eq_of_mul_eq_mul_left hd0 he
end
end ProgressionEstimate

open Finset Real ArithmeticFunction
namespace ProgressionEstimate
noncomputable section

def scale (j : Fin 25) : ℕ := match j.val with
  | 0 => 5
  | 1 => 7
  | 2 => 11
  | 3 => 13
  | 4 => 17
  | 5 => 19
  | 6 => 23
  | 7 => 29
  | 8 => 31
  | 9 => 37
  | 10 => 41
  | 11 => 43
  | 12 => 47
  | 13 => 53
  | 14 => 53
  | 15 => 59
  | 16 => 61
  | 17 => 67
  | 18 => 71
  | 19 => 73
  | 20 => 79
  | 21 => 83
  | 22 => 89
  | 23 => 97
  | _ => 101

def shift (j : Fin 25) : ℕ := match j.val with
  | 0 => 1
  | 1 => 43
  | 2 => 11
  | 3 => 37
  | 4 => 53
  | 5 => 19
  | 6 => 47
  | 7 => 29
  | 8 => 31
  | 9 => 13
  | 10 => 41
  | 11 => 7
  | 12 => 23
  | 13 => 17
  | 14 => 17
  | 15 => 59
  | 16 => 1
  | 17 => 43
  | 18 => 11
  | 19 => 37
  | 20 => 19
  | 21 => 47
  | 22 => 29
  | 23 => 13
  | _ => 41

def expLower (j : Fin 25) : ℕ := match j.val with
  | 0 => 148
  | 1 => 179
  | 2 => 221
  | 3 => 236
  | 4 => 261
  | 5 => 271
  | 6 => 289
  | 7 => 310
  | 8 => 317
  | 9 => 333
  | 10 => 342
  | 11 => 347
  | 12 => 355
  | 13 => 366
  | 14 => 366
  | 15 => 376
  | 16 => 379
  | 17 => 388
  | 18 => 393
  | 19 => 396
  | 20 => 403
  | 21 => 408
  | 22 => 414
  | 23 => 422
  | _ => 426

def gate (j : Fin 26) : ℕ := match j.val with
  | 0 => 103
  | 1 => 163
  | 2 => 227
  | 3 => 1297
  | 4 => 2267
  | 5 => 2753
  | _ => 4001

def scale_spec : ∀ j : Fin 25, 1 ≤ scale j ∧ scale j ≤ 101 ∧
    (shift j).Coprime 60 ∧ shift j < 60 ∧ 2^(expLower j) ≤ (scale j)^64 := by decide +kernel

def gate_spec : ∀ j : Fin 26, 100 ≤ gate j ∧ gate j ≤ 4001 := by decide +kernel

def negCount (R w : ℕ) : ℕ := ∑ j : Fin 25, count (R/scale j) (w*shift j%60)
def budget (R : ℕ) : ℕ := ∑ j : Fin 26, if gate j ≤ R then 1 else 0
def wanted (R w : ℕ) : ℕ := if w=1 ∧ R<5 then 1 else 0

def rawBound (R w : ℕ) := count R w ≤ negCount R w + wanted R w + budget R
instance (R w : ℕ) : Decidable (rawBound R w) := inferInstanceAs (Decidable (count R w ≤ negCount R w + wanted R w + budget R))
end
end ProgressionEstimate

open Finset Real ArithmeticFunction
namespace ProgressionEstimate
noncomputable section
def alpha : ℝ := ∑ j : Fin 25, 1/(scale j : ℝ)
def mainCoeff : ℝ := ∑ j : Fin 25, Real.log (scale j) / (60*(scale j:ℝ))
def gateMass : ℝ := ∑ j : Fin 26, 1/(gate j : ℝ)

theorem alpha_nonneg : 0 ≤ alpha := sum_nonneg (fun _ _ => by positivity)

def alpha_le_one : alpha ≤ 1 := by
  have h : (∑ j : Fin 25, 1/(scale j : ℚ)) ≤ 1 := by decide +kernel
  unfold alpha
  simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
    ((Rat.cast_le (K:=ℝ)).2 h)

def gateMass_bound : gateMass ≤ 27/1000 := by
  have h : (∑ j : Fin 26, 1/(gate j : ℚ)) ≤ 27/1000 := by decide +kernel
  unfold gateMass
  simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat] using
    ((Rat.cast_le (K:=ℝ)).2 h)

theorem log_two_lower : (69/100:ℝ) ≤ Real.log 2 := by
  have hn : (1/2:ℝ) ≤ (9931/10000:ℝ)^100 := by norm_num
  have hh := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hn
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, Real.log_pow] at hh
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9931/10000)]

theorem log_four_upper : Real.log 4 ≤ (7/5:ℝ) := by
  have hn : (4:ℝ) ≤ (1007/1000:ℝ)^200 := by norm_num
  have hh := Real.log_le_log (by norm_num : (0:ℝ)<4) hn
  rw [Real.log_pow] at hh
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1007/1000)]

def mainCoeff_bound : (459/10000:ℝ) ≤ mainCoeff := by
  have hh (j : Fin 25) : (expLower j : ℝ) * (69/100) / 64 ≤ Real.log (scale j) := by
    have hc : (2:ℝ)^expLower j ≤ ((scale j:ℕ):ℝ)^64 := by exact_mod_cast (scale_spec j).2.2.2.2
    have hl := Real.log_le_log (show (0:ℝ) < 2 ^ expLower j by positivity) hc
    rw [Real.log_pow, Real.log_pow] at hl
    have h2 : (69/100:ℝ) ≤ Real.log 2 := log_two_lower
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<64)).2
    calc
      _ ≤ (expLower j:ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := by simpa [mul_comm] using hl
  have he : (459/10000:ℝ) ≤ ∑ j : Fin 25, ((expLower j:ℝ)*(69/100)/64)/(60*(scale j:ℝ)) := by
    have h : (459/10000:ℚ) ≤ ∑ j : Fin 25, ((expLower j:ℚ)*(69/100)/64)/(60*(scale j:ℚ)) := by decide +kernel
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using
      ((Rat.cast_le (K:=ℝ)).2 h)
  exact he.trans (sum_le_sum (fun j _ => div_le_div_of_nonneg_right (hh j) (by positivity)))

end
end ProgressionEstimate

open Finset Real ArithmeticFunction
namespace ProgressionEstimate
noncomputable section

def prodLog (N s : ℕ) : ℝ := logAP 60 s (count N s)
def form (X a : ℕ) : ℝ := alpha * prodLog X a -
  ∑ j : Fin 25, prodLog (X / scale j) (a * shift j % 60)

theorem shifted_unit {a : ℕ} (ha : a.Coprime 60) (j : Fin 25) :
    (a*shift j%60).Coprime 60 := (cop_mod _).2 (ha.mul_left (scale_spec j).2.2.1)

theorem scaled_error {X i s : ℕ} (hX : 10000000000 ≤ X) (hi : 1 ≤ i) (hiX : i ≤ X)
    (hs : 0 < s) (hu : s<60) :
    |prodLog (X/i) s - H ((X:ℝ)/i)/60| ≤ 9 * √(X:ℝ) := by
  have hi1 : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hi0 : (0:ℝ) < i := by linarith
  have hix : (i:ℝ) ≤ X := by exact_mod_cast hiX
  have hnon : 0 ≤ (X:ℝ)/i := by positivity
  have he : ⌊(X:ℝ)/i⌋₊ = X/i := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
  apply progression_error (s:=s)
  · exact_mod_cast (show 10000 ≤ X by omega)
  · exact (one_le_div hi0).2 hix
  · exact div_le_self (by positivity) hi1
  · simpa only [he] using Nat.floor_le hnon
  · simpa only [he] using Nat.lt_floor_add_one ((X:ℝ)/i)
  · omega
  · omega

theorem H_scaled {x i : ℝ} (hx : 0 < x) (hi : 0 < i) :
    H (x/i)/60 = (1/i)*(H x/60) - x*(Real.log i/(60*i)) := by
  unfold H
  rw [Real.log_div hx.ne' hi.ne']
  field_simp
  ; ring

def lower_estimate {X a : ℕ} (hX : 10000000000 ≤ X) (ha : a.Coprime 60) (hu : a<60) :
    (459/10000 : ℝ)*X - 234*√(X:ℝ) ≤ form X a := by
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have he (j : Fin 25) := scaled_error (X:=X) (i:=scale j) hX (scale_spec j).1
    (by have := (scale_spec j).2.1; omega) (unit_pos (shifted_unit ha j)) (Nat.mod_lt _ (by decide))
  have h0 := scaled_error (i:=1) hX (by decide) (by omega) (unit_pos ha) hu
  simp only [Nat.div_one, Nat.cast_one, div_one, abs_le] at h0
  have hs : ∑ j : Fin 25, prodLog (X/scale j) (a*shift j%60) ≤
      ∑ j : Fin 25, (H ((X:ℝ)/scale j)/60 + 9*√(X:ℝ)) := by
    apply sum_le_sum; intro j _
    linarith [(abs_le.mp (he j)).2]
  have hid : (∑ j : Fin 25, H ((X:ℝ)/scale j)/60) = alpha*(H X/60) - X*mainCoeff := by
    have hh j : (0:ℝ)<scale j := by exact_mod_cast (scale_spec j).1
    simp_rw [fun j => H_scaled hx (hh j)]
    rw [sum_sub_distrib, ← sum_mul, ← mul_sum]; rfl
  rw [sum_add_distrib,hid,sum_const] at hs
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
  have ha0 := mul_le_mul_of_nonneg_left h0.1 alpha_nonneg
  have ha1 := mul_le_mul_of_nonneg_right alpha_le_one (show 0≤9*√(X:ℝ) by positivity)
  have hm := mul_le_mul_of_nonneg_right mainCoeff_bound hx.le
  unfold form
  linarith only [hs, ha0, ha1, hm]

end
end ProgressionEstimate

open Finset Real ArithmeticFunction
namespace ProgressionEstimate
noncomputable section

def kernel (R w : ℕ) : ℝ := alpha * (count R w : ℝ) - (negCount R w : ℝ)
def unitIndex (d a : ℕ) := inv60 d * a % 60

theorem unitIndex_unit {d a : ℕ} (hd : d.Coprime 60) (ha : a.Coprime 60) :
    (unitIndex d a).Coprime 60 := (cop_mod _).2 ((inv60_unit hd).mul_left ha)

theorem shift_twice (d a r : ℕ) : inv60 d*(a*r%60)%60 = (unitIndex d a*r)%60 := by
  dsimp [unitIndex]
  rw [Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc]

def expansion {X a : ℕ} (ha : a.Coprime 60) (hu : a<60) :
    form X a = ∑ d ∈ unitsTo X, vonMangoldt d * kernel (X/d) (unitIndex d a) := by
  have h0 := convolution (N:=X) (le_refl X) ha hu
  have hj (j : Fin 25) := convolution (N:=X/scale j) (X:=X) (Nat.div_le_self _ _)
    (shifted_unit ha j) (Nat.mod_lt _ (by decide))
  unfold form prodLog
  rw [h0]
  simp_rw [hj]
  rw [mul_sum, sum_comm (s:=univ) (t:=unitsTo X), ← sum_sub_distrib]
  apply sum_congr rfl; intro d _
  have eqd j : X/scale j/d = X/d/scale j := by simp [Nat.div_div_eq_div_mul, Nat.mul_comm]
  simp only [eqd, shift_twice, kernel, negCount, Nat.cast_sum, mul_sub, mul_sum, unitIndex]
  ring

theorem count_scaled {R i s : ℕ} (hi : 0 < i) (hs : 0<s) (hu : s<60) :
    (R:ℝ)/(60*i) - 1 ≤ (count (R/i) s : ℝ) ∧ (count (R/i) s : ℝ) ≤ (R:ℝ)/(60*i)+1 := by
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hfloor : ⌊(R:ℝ)/i⌋₊ = R/i := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
  have low := Nat.floor_le (show (0:ℝ) ≤ (R:ℝ)/i by positivity)
  have high := Nat.lt_floor_add_one ((R:ℝ)/i)
  rw [hfloor] at low high
  have ends := count_endpoint (N:=R/i) (s:=s) hs (by omega)
  have h1 : (R/i:ℕ)+1 ≤ s + 60 * count (R/i) s := ends.1
  have he1 : (R/i:ℕ)+(1:ℝ) ≤ s + 60*(count (R/i) s:ℝ) := by exact_mod_cast h1
  have he2 : (s:ℝ)+60*(count (R/i) s:ℝ) ≤ (R/i:ℕ)+(60:ℝ) := by exact_mod_cast ends.2
  have hs60 : (s:ℝ) ≤ 60 := by exact_mod_cast hu.le
  have hs0 : 0 ≤ (s:ℝ) := by positivity
  rw [mul_comm (60:ℝ), ← div_div]
  constructor <;> linarith

def far_kernel {R w : ℕ} (hw : w.Coprime 60) (hu : w<60) : kernel R w ≤ 26 := by
  have h0 := (count_scaled (R:=R) (i:=1) (by decide) (unit_pos hw) hu).2
  simp only [Nat.div_one, Nat.cast_one, mul_one] at h0
  have h1 (j : Fin 25) := (count_scaled (R:=R) (i:=scale j) (scale_spec j).1
    (unit_pos (shifted_unit hw j)) (Nat.mod_lt _ (by decide))).1
  have hs := sum_le_sum (s:=univ) (fun j (_ : j∈(univ : Finset (Fin 25))) => h1 j)
  have add (j : Fin 25) : (R:ℝ)/(60*scale j) = (R/60:ℝ)*(1/(scale j:ℝ)) := by ring
  simp_rw [add] at hs
  rw [sum_sub_distrib, ← mul_sum, sum_const] at hs
  unfold kernel negCount
  rw [Nat.cast_sum]
  change (R/60:ℝ)*alpha - _ ≤ _ at hs
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hs
  have ha := mul_le_mul_of_nonneg_left h0 alpha_nonneg
  linarith only [hs, ha, alpha_le_one]

end
end ProgressionEstimate

open Finset
namespace ProgressionEstimate
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def row_1 : ∀ j : Fin 67, rawBound (1+60*j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def row_7 : ∀ j : Fin 67, rawBound (7+60*j.val) 7 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def row_11 : ∀ j : Fin 67, rawBound (11+60*j.val) 11 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def row_13 : ∀ j : Fin 67, rawBound (13+60*j.val) 13 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def row_17 : ∀ j : Fin 67, rawBound (17+60*j.val) 17 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def row_19 : ∀ j : Fin 67, rawBound (19+60*j.val) 19 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def row_23 : ∀ j : Fin 67, rawBound (23+60*j.val) 23 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def row_29 : ∀ j : Fin 67, rawBound (29+60*j.val) 29 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def row_31 : ∀ j : Fin 67, rawBound (31+60*j.val) 31 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def row_37 : ∀ j : Fin 67, rawBound (37+60*j.val) 37 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def row_41 : ∀ j : Fin 67, rawBound (41+60*j.val) 41 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def row_43 : ∀ j : Fin 67, rawBound (43+60*j.val) 43 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def row_47 : ∀ j : Fin 67, rawBound (47+60*j.val) 47 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def row_49 : ∀ j : Fin 67, rawBound (49+60*j.val) 49 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def row_53 : ∀ j : Fin 67, rawBound (53+60*j.val) 53 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def row_59 : ∀ j : Fin 67, rawBound (59+60*j.val) 59 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def row_five : rawBound 5 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def endpoint {w : ℕ} (hw : w.Coprime 60) (hu : w < 60) (j : Fin 67) :
    rawBound (w+60*j.val) w := by
  have hc : ∀ u : Fin 60, u.val.Coprime 60 → u.val = 1 ∨ u.val = 7 ∨ u.val = 11 ∨ u.val = 13 ∨ u.val = 17 ∨ u.val = 19 ∨ u.val = 23 ∨ u.val = 29 ∨ u.val = 31 ∨ u.val = 37 ∨ u.val = 41 ∨ u.val = 43 ∨ u.val = 47 ∨ u.val = 49 ∨ u.val = 53 ∨ u.val = 59 := by decide +kernel
  rcases hc ⟨w,hu⟩ hw with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · change w = 1 at h; subst w; exact row_1 j
  · change w = 7 at h; subst w; exact row_7 j
  · change w = 11 at h; subst w; exact row_11 j
  · change w = 13 at h; subst w; exact row_13 j
  · change w = 17 at h; subst w; exact row_17 j
  · change w = 19 at h; subst w; exact row_19 j
  · change w = 23 at h; subst w; exact row_23 j
  · change w = 29 at h; subst w; exact row_29 j
  · change w = 31 at h; subst w; exact row_31 j
  · change w = 37 at h; subst w; exact row_37 j
  · change w = 41 at h; subst w; exact row_41 j
  · change w = 43 at h; subst w; exact row_43 j
  · change w = 47 at h; subst w; exact row_47 j
  · change w = 49 at h; subst w; exact row_49 j
  · change w = 53 at h; subst w; exact row_53 j
  · change w = 59 at h; subst w; exact row_59 j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem count_mono {n m s : ℕ} (h : n ≤ m) : count n s ≤ count m s := by unfold count; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem negCount_mono {n m w : ℕ} (h : n ≤ m) : negCount n w ≤ negCount m w := by
  exact sum_le_sum (fun j _ => count_mono (Nat.div_le_div_right h))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem budget_mono {n m : ℕ} (h : n ≤ m) : budget n ≤ budget m := by
  unfold budget
  apply sum_le_sum; intro j _
  split_ifs <;> omega

/- It is enough to check where the positive count jumps, together with the end of the desired window. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem finite_majorant {R w : ℕ} (hR : R ≤ 4000) (hw : w.Coprime 60) (hu : w<60) :
    rawBound R w := by
  have hw0 := unit_pos hw
  by_cases h0 : R < w
  · have hc : count R w = 0 := by unfold count; omega
    unfold rawBound; rw [hc]; omega
  let j := (R-w)/60
  have hj : j < 67 := by dsimp [j]; omega
  let b := w+60*j
  have hb : b ≤ R := by dsimp [b,j]; omega
  have he : count b w = count R w := by dsimp [count,b,j]; omega
  have hr := endpoint hw hu ⟨j,hj⟩
  change rawBound b w at hr
  unfold rawBound at hr ⊢
  by_cases hcross : w=1 ∧ b<5 ∧ 5≤R
  · obtain ⟨rfl,hb5,hR5⟩ := hcross
    have hc : count R 1 = count 5 1 := by dsimp [count,b,j] at *; omega
    have h5 := row_five
    unfold rawBound at h5
    have ht : wanted 5 1 = wanted R 1 := by simp [wanted,show ¬R<5 by omega]
    have hn := negCount_mono (w:=1) hR5
    have hg := budget_mono hR5
    omega
  · have ht : wanted b w = wanted R w := by unfold wanted; split_ifs <;> omega
    have hn := negCount_mono (w:=w) hb
    have hg := budget_mono hb
    omega
end
end ProgressionEstimate

open Finset Real ArithmeticFunction
open scoped Chebyshev
namespace ProgressionEstimate
noncomputable section

/- Explicit constant in Mathlib's elementary square-root bound. The proof follows
Alastair Irving, Terry Tao and Ruben Van de Velde, Mathlib.NumberTheory.Chebyshev. -/
theorem psi_error {x : ℝ} (hl : Real.log 4 ≤ 7/5) : ψ x - θ x ≤ 17 * √x := by
  rcases le_total x 1 with h | h
  · rw [Chebyshev.theta_eq_zero_of_le_one h, Chebyshev.psi_eq_zero_of_le_one h, sub_self]
    positivity
  have hh (n : ℕ) (hn : 2 ≤ n) : ψ (x ^ (1 / (n : ℝ))) ≤ (Real.log 4 + 4) * x.sqrt := by
    grw [Chebyshev.psi_le_const_mul_self (by positivity), Real.sqrt_eq_rpow x]
    gcongr
    norm_cast
  have he : ψ x - θ x ≤ ((Real.log 4 + 4)*3)*√x := by
    linarith [Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x, hh 2 (le_refl _), hh 3 (by norm_num),
      hh 5 (by norm_num)]
  exact he.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end
end ProgressionEstimate

open Finset Real ArithmeticFunction
namespace ProgressionEstimate
noncomputable section

def FiniteKernelCertificate := ∀ {R w : ℕ}, R ≤ 4000 → w.Coprime 60 → w<60 → rawBound R w

set_option maxHeartbeats 800000 in
theorem kernel_upper (cert : FiniteKernelCertificate) {R w : ℕ} (hw : w.Coprime 60) (hu : w<60) :
    kernel R w ≤ (wanted R w:ℝ) + (budget R:ℝ) := by
  by_cases h : R ≤ 4000
  · have hraw := cert h hw hu
    change count R w ≤ negCount R w + wanted R w + budget R at hraw
    have hr : (count R w:ℝ) ≤ (negCount R w:ℝ) + (wanted R w:ℝ) + (budget R:ℝ) := by
      simpa only [Nat.cast_add] using (Nat.cast_le (α:=ℝ)).2 hraw
    have hα := mul_le_mul_of_nonneg_right alpha_le_one (Nat.cast_nonneg (α:=ℝ) (count R w))
    unfold kernel
    linarith only [hα, hr]
  · have hg (j : Fin 26) : gate j ≤ R := by have := (gate_spec j).2; omega
    have he : budget R = 26 := by simp [budget, hg]
    rw [he]; norm_num only [Nat.cast_ofNat]
    have hn : (0:ℝ) ≤ wanted R w := Nat.cast_nonneg _
    exact (far_kernel (R:=R) hw hu).trans (le_add_of_nonneg_left hn)

def HasPrime (X a : ℕ) := ∃ d : ℕ, d.Prime ∧ d % 60 = a ∧ d ≤ X ∧ X < 5*d

theorem kernel_wanted {d X a : ℕ} (h : ¬ HasPrime X a) (hu : a<60) (hd : d ∈ unitsTo X) :
    vonMangoldt d * (wanted (X/d) (unitIndex d a) : ℝ) ≤
      if ¬d.Prime then vonMangoldt d else 0 := by
  obtain ⟨⟨hd0,hdX⟩,hdc⟩ := (show (0<d ∧ d≤X) ∧ d.Coprime 60 from by simpa [unitsTo] using hd)
  by_cases hw : unitIndex d a = 1 ∧ X/d<5
  · have he : d % 60 = a := by
      have hh : 1 ≡ inv60 d*a [MOD 60] := by
        change 1%60 = unitIndex d a
        simpa using hw.1.symm
      have hr := (unit_shift (m:=1) hdc).2 hh
      simpa only [Nat.ModEq, mul_one, Nat.mod_eq_of_lt hu] using hr
    have hn : ¬d.Prime := fun hp => h ⟨d,hp,he,hdX,(Nat.div_lt_iff_lt_mul hd0).1 hw.2⟩
    simp [wanted,hw,hn]
  · simp only [wanted, if_neg hw, Nat.cast_zero, mul_zero]
    split_ifs <;> simp

def finite_upper (cert : FiniteKernelCertificate) {X a : ℕ} (ha : a.Coprime 60) (hu : a<60)
    (h : ¬ HasPrime X a) : form X a ≤
    (∑ d ∈ (Ioc 0 X).filter (fun d => ¬d.Prime), vonMangoldt d) +
    ∑ j : Fin 26, ∑ d ∈ Ioc 0 (X / gate j), vonMangoldt d := by
  classical
  rw [expansion ha hu]
  have hform : (∑ d ∈ unitsTo X, vonMangoldt d*kernel (X/d) (unitIndex d a)) ≤
      ∑ d ∈ unitsTo X, (vonMangoldt d*(wanted (X/d) (unitIndex d a) : ℝ) + vonMangoldt d*(budget (X/d):ℝ)) := by
    apply sum_le_sum; intro d hd
    have hdc : d.Coprime 60 := (mem_filter.mp hd).2
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (kernel_upper cert (unitIndex_unit hdc ha) (Nat.mod_lt _ (by decide)))
      vonMangoldt_nonneg
  rw [sum_add_distrib] at hform
  apply hform.trans
  apply add_le_add
  · calc
      _ ≤ ∑ d ∈ unitsTo X, if ¬d.Prime then vonMangoldt d else 0 :=
        sum_le_sum fun d hd => kernel_wanted h hu hd
      _ ≤ ∑ d ∈ Ioc 0 X, if ¬d.Prime then vonMangoldt d else 0 := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro d _ _; split_ifs <;> simp
      _ = _ := by rw [sum_filter]
  · have expb (d : ℕ) : vonMangoldt d*(budget (X/d):ℝ) =
        ∑ j : Fin 26, if gate j ≤ X/d then vonMangoldt d else 0 := by
      unfold budget
      push_cast
      rw [mul_sum]
      apply sum_congr rfl; intro j _
      split_ifs <;> simp
    simp_rw [expb]
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
    intro d hd
    obtain ⟨hd,hh⟩ := mem_filter.mp hd
    obtain ⟨hdI,_⟩ := mem_filter.mp hd
    obtain ⟨hd0,_⟩ := mem_Ioc.mp hdI
    have hg : 0 < gate j := by have := (gate_spec j).1; omega
    exact mem_Ioc.mpr ⟨hd0,(Nat.le_div_iff_mul_le hg).2
      (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd0).1 hh)⟩

end
end ProgressionEstimate

open Finset Real ArithmeticFunction
open scoped Chebyshev
namespace ProgressionEstimate
noncomputable section

theorem upper_estimate (cert : FiniteKernelCertificate) {X a : ℕ} (ha : a.Coprime 60) (hu : a<60)
    (h : ¬ HasPrime X a) :
    form X a ≤ (7/5:ℝ)*(X:ℝ)*(27/1000) + 459*√(X:ℝ) := by
  have hf := finite_upper cert ha hu h
  have hnon : (∑ d ∈ (Ioc 0 X).filter (fun d => ¬d.Prime), vonMangoldt d) =
      ψ (X:ℝ) - θ (X:ℝ) := by rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  rw [hnon] at hf
  have hp (j : Fin 26) : (∑ d ∈ Ioc 0 (X/gate j), vonMangoldt d) =
      ψ ((X:ℝ)/gate j) := by rw [Chebyshev.psi, Nat.floor_div_natCast, Nat.floor_natCast]
  simp_rw [hp] at hf
  have hj (j : Fin 26) : ψ ((X:ℝ)/gate j) ≤ (7/5:ℝ)*X*(1/(gate j:ℝ)) + 17*√(X:ℝ) := by
    have hg : (1:ℝ) ≤ gate j := by exact_mod_cast (show 1 ≤ gate j by have := (gate_spec j).1; omega)
    have hnn : (0:ℝ) ≤ (X:ℝ)/gate j := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hψ := psi_error (x:=(X:ℝ)/gate j) log_four_upper
    have hθ := (Chebyshev.theta_le_log4_mul_x hnn).trans (mul_le_mul_of_nonneg_right log_four_upper hnn)
    have hr := Real.sqrt_le_sqrt (div_le_self (Nat.cast_nonneg X) hg)
    calc
      _ ≤ (7/5:ℝ)*((X:ℝ)/gate j) + 17*√(X:ℝ) := by linarith only [hψ,hθ,hr]
      _ = _ := by ring
  have hgs := sum_le_sum (s:=univ) (fun j (_ : j∈(univ : Finset (Fin 26))) => hj j)
  rw [sum_add_distrib, ← mul_sum, sum_const] at hgs
  change _ ≤ (7/5:ℝ)*X*gateMass + _ at hgs
  simp only [card_univ, Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hgs
  have hgm := mul_le_mul_of_nonneg_left gateMass_bound (show (0:ℝ) ≤ (7/5:ℝ)*X by positivity)
  linarith only [hf,hgs,hgm,psi_error (x:=(X:ℝ)) log_four_upper]

theorem prime_interval_of_certificate (cert : FiniteKernelCertificate) {X a : ℕ}
    (hX : 10000000000 ≤ X) (ha : a.Coprime 60) (hu : a<60) : HasPrime X a := by
  by_contra h
  have hl := lower_estimate hX ha hu
  have hh := upper_estimate cert ha hu h
  have hx : (10000000000:ℝ) ≤ X := by exact_mod_cast hX
  have hr : (100000:ℝ) ≤ √(X:ℝ) := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).2 (by linarith)
  have he := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) X)
  nlinarith only [hl,hh, mul_nonneg (sub_nonneg.mpr hr) (Real.sqrt_nonneg (X:ℝ)), he, hr]

end
end ProgressionEstimate

namespace RemainderProduct
open Finset ProgressionEstimate

def full_classification {p : ℕ} (hp : p.Prime) :
    ((∏ k ∈ Ico 2 p, p % k) ∣ p.factorial ↔ p.primeCounting' + 1 ∈ listedIndices) := by
  by_cases hhi : p < 64000000000
  · exact finite_classification hp hhi
  have hc : p.Coprime 60 := hp.coprime_iff_not_dvd.mpr fun h =>
    (by have := Nat.le_of_dvd (by decide : 0 < 60) h; omega)
  have hX : 10000000000 ≤ p/6 := by omega
  have hcert : FiniteKernelCertificate := by
    intro R w hR hw hu; exact finite_majorant hR hw hu
  obtain ⟨q,hq,hqa,hqX,hXq⟩ := prime_interval_of_certificate hcert hX ((cop_mod p).2 hc)
    (Nat.mod_lt _ (by decide))
  have hle : 6*q ≤ p := by omega
  have hne : 6*q ≠ p := by
    intro he
    have hd : 2 ∣ p := ⟨3*q, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have hnot := interval_obstruction hp hq (by omega) (lt_of_le_of_ne hle hne) (by omega) hqa
  have hl := Nat.monotone_primeCounting' (show 251 ≤ p by omega)
  have he : (251:ℕ).primeCounting' = 53 := by decide +kernel
  rw [he] at hl
  simp [listedIndices, hnot] ; omega

end RemainderProduct

theorem A180493Full.solution : type_of% @OMA.S_oeis_a180493.main := by
  intro n hn
  change ((∏ k ∈ Finset.Ico 2 (Nat.nth Nat.Prime (n-1)), (Nat.nth Nat.Prime (n-1)) % k) ∣
    (Nat.nth Nat.Prime (n-1)).factorial ↔ n ∈ RemainderProduct.listedIndices)
  have h := RemainderProduct.full_classification (Nat.prime_nth_prime (n-1))
  rwa [Nat.primeCounting'_nth_eq, Nat.sub_add_cancel hn] at h

theorem OMA.solution : OMA.R_oeis_a180493_R1.H2 := fun n hn => A180493Full.solution n (by omega)
