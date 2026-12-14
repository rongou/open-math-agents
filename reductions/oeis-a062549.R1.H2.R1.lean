import OMAReductions.R_oeis_a062549_R1
import Mathlib

/-!
# Prime powers obstructing Irvine's conjecture

Write `S(n)=0!+⋯+n!` and let `P` be its largest prime factor. For every
`n ≥ 3`, no prime at most 251 has its square dividing `S(n)`. A finite
certificate covers all indices for each such prime because the factorial
sum stabilizes modulo its square. Miodrag Živković derived this stabilization
and tabulated repeated factors in Table 3 of his paper. In particular,
`54503² ∣ S(26540)`, so it matters which repeated primes can defeat the
factorial. We verify both his example and that its largest prime factor
exceeds 109006, so the known repeated factor is absorbed in full.
See https://poincare.matf.bg.ac.rs/~ezivkovm/publications/kurepa.pdf.

If `S(n)` fails to divide `P!`, either `P²` divides `S(n)` or a smaller
prime `q` contributes a power exceeding its exponent in `P!`. In the
latter case `P³ < 2 S(n)`: setting `e = v_q(P!) + 1` gives `P < qe`,
`(qe)² ≤ 4q^e`, and `2Pq^e` divides `S(n)`. Both obstructions can be
tested at indices bounded in terms of the prime and exponent. The two
remaining exclusions are together equivalent to the parent step.

Sean A. Irvine proposed the conjecture in OEIS A062549. The parent
reduction to factorial divisibility is due to @j4c0bdodd-ship-it.
-/

namespace OMA.R_oeis_a062549_R1_H2_R1
open OMA.S_oeis_a062549 (S largestPrimeFactor)
open Finset

theorem S_succ (n : ℕ) : S (n+1) = S n + (n+1).factorial := Finset.sum_range_succ _ _

theorem S_stable {m t n : ℕ} (ht : t ≤ n) (hf : m ∣ (t+1).factorial) :
    S n ≡ S t [MOD m] := by
  induction n, ht using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have d := hf.trans (Nat.factorial_dvd_factorial (Nat.succ_le_succ hn))
    rw [S_succ, Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd d, Nat.add_zero, Nat.mod_mod]
    exact ih

theorem S_even {n : ℕ} (hn : 3 ≤ n) : 2 ∣ S n := by
  have h : S n ≡ S 3 [MOD 2] := S_stable hn (by decide)
  change S n % 2 = S 3 % 2 at h
  exact Nat.dvd_of_mod_eq_zero (h.trans (by decide))

theorem S_positive (n : ℕ) : 0 < S n := by
  induction n with
  | zero => decide
  | succ n h => rw [S_succ]; omega

theorem largest_spec {N : ℕ} (hN : 2 ≤ N) :
    (largestPrimeFactor N).Prime ∧ largestPrimeFactor N ∣ N ∧
      ∀ q, q.Prime → q ∣ N → q ≤ largestPrimeFactor N := by
  let s := N.primeFactors
  have ne : s.Nonempty := Nat.nonempty_primeFactors.mpr hN
  have eq : {p : ℕ | p.Prime ∧ p ∣ N} = (s : Set ℕ) := by
    ext p
    simp [s,Nat.mem_primeFactors,show N ≠ 0 by omega]
  have hv : largestPrimeFactor N = s.max' ne := by
    change sSup {p : ℕ | p.Prime ∧ p ∣ N} = _
    rw [eq,ne.csSup_eq_max']
  rw [hv]
  have mem := Nat.mem_primeFactors.mp (s.max'_mem ne)
  exact ⟨mem.1,mem.2.1,fun q hp hd => s.le_max' q (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)⟩

theorem pow_dvd_block_factorial {q : ℕ} (hq : 0 < q) (e : ℕ) : q^e ∣ (q*e).factorial := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,Nat.mul_succ]
    exact (Nat.mul_dvd_mul ih (Nat.dvd_factorial hq le_rfl)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem prime_power_growth {q e : ℕ} (q3 : 3 ≤ q) (e2 : 2 ≤ e) :
    (q*e)^2 ≤ 4*q^e := by
  induction e, e2 using Nat.le_induction with
  | base => ring_nf; omega
  | succ e he ih =>
    have hstep : (e+1)^2 ≤ 3*e^2 := by nlinarith [Nat.zero_le ((e-2)^2)]
    have ge : (q*e.succ)^2 ≤ (q*e)^2*3 := by
      simpa only [mul_pow, Nat.succ_eq_add_one, mul_assoc, mul_comm, mul_left_comm]
        using Nat.mul_le_mul_left (q^2) hstep
    calc
      _ ≤ _ := ge
      _ ≤ (4*q^e)*q := Nat.mul_le_mul ih q3
      _ = _ := by rw [pow_succ]; ring

theorem scan_sound (m : ℕ) (scan : ℕ → ℕ → ℕ → ℕ → Bool)
    (step : ∀ i j f s, scan (i+1) j f s =
      ((s != 0) && scan i (j+1) (f*(j+1)%m) ((s + f*(j+1))%m))) :
    ∀ len k : ℕ, scan len k (k.factorial%m) (S k%m) = true →
      ∀ n < len, ¬m ∣ S (k+n) := by
  intro len
  induction len with
  | zero => intro k h n hn; omega
  | succ len ih =>
    intro k h n hn
    rw [step,Bool.and_eq_true] at h
    obtain ⟨now,next⟩ := h
    cases n with
    | zero =>
      simpa only [Nat.add_zero,Nat.dvd_iff_mod_eq_zero, bne_iff_ne] using now
    | succ n =>
      have f : (k.factorial%m)*(k+1)%m = (k+1).factorial%m := by
        rw [Nat.factorial_succ,mul_comm (k+1),Nat.mod_mul_mod]
      have s : (S k%m + (k.factorial%m)*(k+1))%m = S (k+1)%m := by
        rw [S_succ,Nat.factorial_succ,mul_comm (k+1)]
        simp only [Nat.add_mod,Nat.mod_mul_mod,Nat.mod_mod]
      rw [f,s] at next
      simpa only [Nat.add_succ,Nat.succ_add] using ih (k+1) next n (by omega)

theorem no_small_square {n q : ℕ} (hn : 3 ≤ n) (hp : q.Prime) (hq : q ≤ 251) :
    ¬ q^2 ∣ S n := by
  let scan (m : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec
    (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun _ prev j f s => (s != 0) && prev (j+1) (f*(j+1)%m) ((s+f*(j+1))%m))
  have check : ∀ q : Fin 252, q.val.Prime → 3 ≤ q.val →
      scan (q.val^2) (2*q.val) 0 1 1 = true := by decide +kernel
  by_cases eq : q=2
  · subst q
    have h : S n ≡ S 3 [MOD 2^2] := S_stable hn (by decide)
    rw [Nat.dvd_iff_mod_eq_zero]
    change S n % 4 = S 3 % 4 at h
    change ¬ S n % 4 = 0
    rw [h]; decide
  · have q3 : 3 ≤ q := by have := hp.two_le; omega
    have h := check ⟨q,by omega⟩ hp q3
    have ini : S 0 = 1 := by decide
    have m1 : 1 < q^2 := one_lt_pow₀ hp.one_lt (by decide)
    have hscan : scan (q^2) (2*q) 0 (Nat.factorial 0 % q^2) (S 0 % q^2) = true := by
      simpa only [ini,Nat.factorial_zero,Nat.mod_eq_of_lt m1] using h
    have small := scan_sound (q^2) (scan (q^2)) (fun _ _ _ _ => rfl) (2*q) 0 hscan
    simp only [Nat.zero_add] at small
    by_cases early : n < 2*q
    · exact small n early
    · have endlt : 2*q-1 < 2*q := by omega
      have modEq : S n ≡ S (2*q-1) [MOD q^2] := by
        apply S_stable (by omega)
        simpa only [show 2*q-1+1 = q*2 by omega] using pow_dvd_block_factorial hp.pos 2
      change S n % q^2 = S (2*q-1) % q^2 at modEq
      exact fun dvd => small _ endlt (Nat.dvd_of_mod_eq_zero (modEq.symm.trans (Nat.mod_eq_zero_of_dvd dvd)))

theorem sum_power_truncation {q e : ℕ} (hq : 0 < q) (he : 0 < e) (n : ℕ) :
    q^e ∣ S n ↔ q^e ∣ S (min n (q*e-1)) := by
  by_cases h : n ≤ q*e-1
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega : q*e-1 ≤ n)]
    have hprod := Nat.mul_pos hq he
    have d : q^e ∣ (q*e-1+1).factorial := by
      simpa only [show q*e-1+1=q*e by omega] using pow_dvd_block_factorial hq e
    have st := S_stable (by omega : q*e-1 ≤ n) d
    simp only [Nat.dvd_iff_mod_eq_zero]
    rw [show S n % q^e = _ from st]

theorem defect_prime {N P : ℕ} (hn : 0 < N) (bad : ¬ N ∣ P.factorial) :
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q^(P.factorial.factorization q + 1) ∣ N := by
  have neq : ¬ N.factorization ≤ P.factorial.factorization := fun h =>
    bad ((Nat.factorization_le_iff_dvd hn.ne' (Nat.factorial_ne_zero _)).mp h)
  rw [Finsupp.le_def] at neq
  push Not at neq
  obtain ⟨q,less⟩ := neq
  have nz : N.factorization q ≠ 0 := by omega
  have hp : q.Prime := Not.imp_symm (Nat.factorization_eq_zero_of_not_prime N) nz
  exact ⟨q,hp,Nat.dvd_of_factorization_pos nz,(hp.pow_dvd_iff_le_factorization hn.ne').mpr less⟩

theorem prime_factorial_val {p : ℕ} (hp : p.Prime) : p.factorial.factorization p = 1 := by
  simpa using Nat.factorization_factorial_mul (n:=1) hp

theorem cube_of_smaller_defect {N P q : ℕ} (hn : 0 < N) (two : 2 ∣ N)
    (hP : P.Prime) (dP : P ∣ N) (hq : q.Prime) (q3 : 3 ≤ q) (lt : q < P)
    (dv : q^(P.factorial.factorization q + 1) ∣ N) : P^3 < 2*N := by
  let e := P.factorial.factorization q + 1
  have e2 : 2 ≤ e := by
    have h := hq.factorization_pos_of_dvd (Nat.factorial_ne_zero P) ((hq.dvd_factorial).mpr lt.le)
    dsimp [e]; omega
  have d : q^e ∣ N := dv
  have size : P < q*e := by
    by_contra! le
    have ds := (pow_dvd_block_factorial hq.pos e).trans (Nat.factorial_dvd_factorial le)
    have b := (hq.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp ds
    dsimp [e] at b; omega
  have hg := prime_power_growth q3 e2
  have sq : P^2 < 4*q^e := (Nat.pow_lt_pow_left size (by decide : 2 ≠ 0)).trans_le hg
  have cp : Nat.Coprime 2 P := (Nat.coprime_primes Nat.prime_two hP).mpr (by omega)
  have cq : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  have cpq : Nat.Coprime P q := (Nat.coprime_primes hP hq).mpr (by omega)
  have cop : Nat.Coprime (2*P) (q^e) := (Nat.coprime_mul_iff_left.mpr ⟨cq,cpq⟩).pow_right e
  have allD : 2*P*q^e ∣ N := cop.mul_dvd_of_dvd_of_dvd (cp.mul_dvd_of_dvd_of_dvd two dP) d
  have hi := Nat.le_of_dvd hn allD
  have lo := Nat.mul_lt_mul_of_pos_right sq hP.pos
  nlinarith only [hi,lo]

/-- A block stores the multiplier for the running factorial and the increment to
the sum, divided by the factorial at the start of the block. -/
theorem block_correct (N : ℕ) (block : ℕ → ℕ → ℕ × ℕ)
    (leaf : ∀ k, block 0 k = if k ≤ N then (k,k) else (1,0))
    (join : ∀ d k, block (d+1) k =
      let l := block d k
      let r := block d (k+2^d)
      (l.1*r.1,l.2+l.1*r.2)) :
    ∀ d j, (min j N).factorial * (block d (j+1)).1 = (min (j+2^d) N).factorial ∧
      S (min j N) + (min j N).factorial * (block d (j+1)).2 = S (min (j+2^d) N) := by
  intro d
  induction d with
  | zero =>
    intro j
    rw [leaf]
    by_cases le : j+1 ≤ N
    · simp [le,min_eq_left (by omega : j ≤ N),S_succ,Nat.factorial_succ,mul_comm]
    · simp [le,min_eq_right (by omega : N ≤ j),min_eq_right (by omega : N ≤ j+1)]
  | succ d ih =>
    intro j
    have ⟨lf,ls⟩ := ih j
    have ⟨rf,rs⟩ := ih (j+2^d)
    rw [join]
    dsimp only
    rw [show j+1+2^d=j+2^d+1 by omega]
    rw [show j+2^(d+1)=j+2^d+2^d by rw [pow_succ]; omega]
    constructor
    · rw [←mul_assoc,lf,rf]
    · rw [mul_add,← add_assoc,ls,←mul_assoc,lf,rs]

set_option maxHeartbeats 4000000 in
/-- Živković's repeated factor is exactly squared. After removing twice this
square, the cofactor is greater than one and coprime to 109006 factorial. -/
theorem zivkovic_certificate :
    (2*54503^2) ∣ S 26540 ∧ ¬54503^3 ∣ S 26540 ∧
    1 < S 26540 / (2*54503^2) ∧ (S 26540 / (2*54503^2)).Coprime (109006).factorial := by
  let blocks (N : ℕ) : ℕ → ℕ → ℕ × ℕ := Nat.rec
    (motive := fun _ => ℕ → ℕ × ℕ)
    (fun k => if k ≤ N then (k,k) else (1,0))
    (fun d prev k =>
      let l := prev k
      let r := prev (k+2^d)
      (l.1*r.1,l.2+l.1*r.2))
  have spec (N d j : ℕ) := block_correct N (blocks N) (fun _ => rfl) (fun _ _ => rfl) d j
  have hS : S 26540 = 1 + (blocks 26540 15 1).2 := by
    simpa only [Nat.zero_add, Nat.factorial_zero, Nat.one_mul,
      show min 0 26540 = 0 by decide,show min (2^15) 26540 = 26540 by decide,
      show S 0 = 1 by decide] using (spec 26540 15 0).2.symm
  have hF : (109006).factorial = (blocks 109006 17 1).1 := by
    simpa only [Nat.zero_add,Nat.factorial_zero,Nat.one_mul,
      show min 0 109006 = 0 by decide,show min (2^17) 109006 = 109006 by decide] using
        (spec 109006 17 0).1.symm
  rw [hS,hF]
  decide +kernel

/-- The largest prime factor at Živković's index absorbs the full power of
54503 occurring in that term. -/
theorem zivkovic_absorbed :
    Nat.factorization (S 26540) 54503 = 2 ∧ 109006 < largestPrimeFactor (S 26540) ∧
      54503^2 ∣ (largestPrimeFactor (S 26540)).factorial := by
  obtain ⟨d,nd,gt,cop⟩ := zivkovic_certificate
  let co := S 26540 / (2*54503^2)
  have prime : Nat.Prime 54503 := by norm_num
  have n0 := S_positive 26540
  have p0 : co.minFac.Prime := Nat.minFac_prime (ne_of_gt gt)
  have cd := Nat.minFac_dvd co
  have fact : ¬co.minFac ∣ (109006).factorial := by
    intro fd
    have h := Nat.dvd_gcd cd fd
    have gcd_one : Nat.gcd co (109006).factorial = 1 := cop
    rw [gcd_one] at h
    exact p0.not_dvd_one h
  have far : 109006 < co.minFac := by
    by_contra! le
    exact fact (p0.dvd_factorial.mpr le)
  have dn : co ∣ S 26540 := Nat.div_dvd_of_dvd d
  have lp := (largest_spec (Nat.le_of_dvd n0 (S_even (by decide : 3 ≤ 26540)))).2.2 _ p0 (cd.trans dn)
  have bound := lt_of_lt_of_le far lp
  have square : 54503^2 ∣ S 26540 := (dvd_mul_left _ _).trans d
  have lo := (prime.pow_dvd_iff_le_factorization n0.ne').mp square
  have hi := (prime.pow_dvd_iff_le_factorization n0.ne').not.mp nd
  refine ⟨Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hi)) lo,bound,?_⟩
  exact (pow_dvd_block_factorial prime.pos 2).trans (Nat.factorial_dvd_factorial bound.le)

/-- A repeated largest prime would already defeat the factorial. Only primes above 251 remain. -/
def H1 : Prop := ∀ n : ℕ, 2 < n →
    let P := largestPrimeFactor (S n)
    251 < P → ¬ P^2 ∣ S (min n (2*P-1))

/-- A smaller prime can defeat the factorial only in the cubic range and at the
first prime power exceeding its multiplicity in the factorial. -/
def H2 : Prop := ∀ n : ℕ, 2 < n →
    let P := largestPrimeFactor (S n)
    P^3 < 2*S n → ∀ q : ℕ, q.Prime → 251 < q → q < P → (n ≠ 26540 ∨ q ≠ 54503) →
    let e := P.factorial.factorization q + 1
    ¬ q^e ∣ S (min n (q*e-1))

theorem main : H1 → H2 → OMA.R_oeis_a062549_R1.H2 := by
  intro h1 h2 n hn
  let P := largestPrimeFactor (S n)
  change S n ∣ P.factorial
  have hpos := S_positive n
  have even := S_even hn
  have htwo := Nat.le_of_dvd hpos even
  obtain ⟨hp,hpD,hmax⟩ := largest_spec htwo
  change P.Prime at hp
  change P ∣ S n at hpD
  change ∀ q, q.Prime → q ∣ S n → q ≤ P at hmax
  by_contra hbad
  obtain ⟨q,hq,dq,div⟩ := defect_prime hpos hbad
  have le := hmax q hq dq
  have val := hq.factorization_pos_of_dvd (Nat.factorial_ne_zero P) (hq.dvd_factorial.mpr le)
  have square : q^2 ∣ S n := (pow_dvd_pow q (by omega : 2 ≤ P.factorial.factorization q+1)).trans div
  have large : 251 < q := by
    by_contra! h
    exact no_small_square hn hq h square
  rcases eq_or_lt_of_le le with rfl|lt
  · apply h1 n hn large
    change P^2 ∣ S (min n (2*P-1))
    simpa only [Nat.mul_comm 2 P] using (sum_power_truncation hq.pos (by decide : 0 < 2) n).mp square
  · have cube := cube_of_smaller_defect hpos even hp hpD hq (by omega) lt div
    have other : n ≠ 26540 ∨ q ≠ 54503 := by
      by_contra! eq
      obtain ⟨rfl,rfl⟩ := eq
      obtain ⟨exactVal,_,fits⟩ := zivkovic_absorbed
      change 54503^2 ∣ P.factorial at fits
      have saved := (hq.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero P)).mp fits
      have need := (hq.pow_dvd_iff_le_factorization hpos.ne').mp div
      exact Nat.not_succ_le_self 2 ((Nat.succ_le_succ saved).trans (need.trans exactVal.le))
    exact h2 n hn cube q hq large lt other ((sum_power_truncation hq.pos (Nat.succ_pos _) n).mp div)

/-- Both restricted conditions are necessary as well as sufficient. -/
theorem lossless : OMA.R_oeis_a062549_R1.H2 ↔ H1 ∧ H2 := by
  refine ⟨fun all => ⟨?_,?_⟩,fun h => main h.1 h.2⟩
  · intro n hn
    let P := largestPrimeFactor (S n)
    change 251 < P → ¬ P^2 ∣ S (min n (2*P-1))
    intro _ hit
    have hp : P.Prime := (largest_spec (Nat.le_of_dvd (S_positive n) (S_even hn))).1
    have sq : P^2 ∣ S n := (sum_power_truncation hp.pos (by decide : 0 < 2) n).mpr
      (by simpa only [Nat.mul_comm 2 P] using hit)
    have val := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero P)).mp (sq.trans (all n hn))
    rw [prime_factorial_val hp] at val
    omega
  · intro n hn
    let P := largestPrimeFactor (S n)
    change P^3 < 2*S n → ∀ q, q.Prime → 251 < q → q < P → (n ≠ 26540 ∨ q ≠ 54503) →
      ¬ q^(P.factorial.factorization q+1) ∣ S (min n (q*(P.factorial.factorization q+1)-1))
    intro _ q hq _ _ _ hit
    have full := (sum_power_truncation hq.pos (Nat.succ_pos _) n).mpr hit
    have val := (hq.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero P)).mp (full.trans (all n hn))
    omega

end OMA.R_oeis_a062549_R1_H2_R1
