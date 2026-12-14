import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Logic.Relation
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R4.H1.R1.H2.lean (author @julianibarz)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_Erdos1052_R4H1R1H2), followed by this step's proof.


/-!
Mason Hargrave, Unitary perfect numbers with nearly squarefree odd part,
archive snapshot 6, https://doi.org/10.5281/zenodo.24734755 (CC BY 4.0).
Hargrave’s classification proof is adapted to one file with narrower imports,
an updated coprimality API, and product-gcd certificates at indices 14 and 16.
The adaptation, seed certificates, and adapter to Left to Solve PR #54978
were prepared by @Payday1sNTtomorr0wX with Codex and the small-prime scout.
The single-core balance uses the product decomposition from PR #71280.
-/

section HargraveSourceThmAStatement

/-!
# Theorem A: statement

A *closed squarefree configuration* is a finite set `Q` of odd primes such that, writing
`m = ∏ p` and `σ*(m) = ∏ (p+1)` (the unitary divisor sum of the squarefree number `m`),
the odd part of `σ*(m)` divides `m`.  Equivalently: `σ*(m) ∣ 2^B * m` for some `B`.

`rho Q = ∏ (1 + 1/p) = σ*(m)/m`.

Theorem A: `rho Q` is never `2`, and stays away from `2` by explicit amounts on both sides.
(If `2^a * m` is unitary perfect with `m` odd squarefree, then the prime set of `m` is closed
and `rho = 2 - 2/(2^a+1)`.)
-/

namespace ThmA

open Finset

/-- `Q` is a set of odd primes and the odd part of `∏ (p+1)` divides `∏ p`. -/
def Closed (Q : Finset ℕ) : Prop :=
  (∀ p ∈ Q, p.Prime ∧ p ≠ 2) ∧ ∃ B : ℕ, (∏ p ∈ Q, (p + 1)) ∣ 2 ^ B * ∏ p ∈ Q, p

/-- `σ*(m)/m` for `m = ∏_{p ∈ Q} p`. -/
def rho (Q : Finset ℕ) : ℚ := ∏ p ∈ Q, (1 + 1 / (p : ℚ))

/-- Theorem A. -/
def TheoremA : Prop :=
  ∀ Q : Finset ℕ, Closed Q →
    rho Q ≠ 2 ∧
    (rho Q < 2 → 2 - rho Q > 1 / 17645000000) ∧
    (rho Q > 2 → rho Q - 2 ≥
      3279440713572311808638054941250 / 10889035739830310474041831533497555295967)

end ThmA

end HargraveSourceThmAStatement

section HargraveSourceThmAChecker

/-!
# Theorem A: the certificate checker (no Mathlib; only core `Nat` and `List` operations)

A certificate is a binary tree.  A node is checked against a state `(rts, n, d, L)`:
`rts` = roots of the truncated configuration `Q ∩ [1, L)`, `n = ∏ (p+1)`, `d = ∏ p` over it.

* `U`  : `n/d > 2` and `n/d - 2 ≥ UN/UD`.
* `T`  : the tail bound certifies `rho < 2 - 1/NN`.
* `A L' ws t` : every candidate prime `2^b * ∏ S - 1` (`S ⊆ rts`) in `[L, L')` has a nontrivial
  divisor listed in `ws`; continue with `t` at level `L'`.
* `K S b t1 t2` : `L = 2^b * ∏ S - 1` is a candidate; `t1` handles `L ∈ Q`, `t2` handles `L ∉ Q`.
-/

namespace ThmA

inductive Cert where
  | U : Cert
  | T : Cert
  | A (L' : Nat) (ws : List Nat) (t : Cert) : Cert
  | K (S : List Nat) (b : Nat) (t1 t2 : Cert) : Cert

def lprod : List Nat → Nat
  | [] => 1
  | a :: l => a * lprod l

def subl : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => subl l ++ (subl l).map (fun s => a :: s)

def NN : Nat := 17645000000
def UN : Nat := 3279440713572311808638054941250
def UD : Nat := 10889035739830310474041831533497555295967

def TnOf (rts : List Nat) (L : Nat) : Nat := lprod (rts.map (fun r => max L (2 * r - 1) + 1))
def TdOf (rts : List Nat) (L : Nat) : Nat := lprod (rts.map (fun r => max L (2 * r - 1) - 1))

def tailOk (rts : List Nat) (n d L : Nat) : Bool :=
  decide (4 ≤ L) &&
  decide (n * (2 ^ (Nat.log2 L + 1) * TnOf rts L) * NN
      < (2 * NN - 1) * d * ((2 ^ (Nat.log2 L + 1) - 4) * TdOf rts L))

def candTest (y L L' : Nat) (ws : List Nat) : Bool :=
  !(decide (L ≤ y) && decide (y < L')) ||
    ws.any fun f => decide (1 < f) && decide (f < y) && (y % f == 0)

/-- tests the candidates `2^b * D - 1` for `b = B, B-1, …`, stopping once `2^b * D ≤ L`. -/
def candLoop (D L L' : Nat) (ws : List Nat) : Nat → Bool
  | 0 => candTest (2 ^ 0 * D - 1) L L' ws
  | b + 1 => decide (2 ^ (b + 1) * D ≤ L) ||
      (candTest (2 ^ (b + 1) * D - 1) L L' ws && candLoop D L L' ws b)

def candOk (rts : List Nat) (L L' : Nat) (ws : List Nat) : Bool :=
  (subl rts).all fun S => candLoop (lprod S) L L' ws (Nat.log2 (L' / lprod S) + 1)

def check : Cert → List Nat → Nat → Nat → Nat → Bool
  | .U, _, n, d, _ => decide (2 * d < n) && decide (UN * d ≤ (n - 2 * d) * UD)
  | .T, rts, n, d, L => tailOk rts n d L
  | .A L' ws t, rts, n, d, L => decide (L ≤ L') && candOk rts L L' ws && check t rts n d L'
  | .K S b t1 t2, rts, n, d, L =>
      (2 ^ b * lprod S == L + 1) && S.all (fun s => rts.contains s) &&
      check t1 (rts.filter (fun r => !S.contains r) ++ [L]) (n * (L + 1)) (d * L) (L + 1) &&
      check t2 rts n d (L + 1)

end ThmA

end HargraveSourceThmAChecker

section HargraveSourceThmASound

/-!
# Theorem A (squarefree closed configurations stay away from 2): soundness of the certificate checker

`Closed Q`  : Q is a finite set of odd primes and the odd part of ∏(p+1) divides ∏ p
              (stated as: ∏(p+1) ∣ 2^B * ∏ p for some B).
`rho Q`     : ∏ (1 + 1/p) = σ*(m)/m for m = ∏ p.
`Good Q`    : the conclusion of Theorem A.
`check_sound` : a certificate accepted by `check` proves `Good Q` for every closed `Q`.
-/


namespace ThmA

open Finset

/-! ## Conclusion of Theorem A for one configuration -/

set_option maxRecDepth 100000 in
def Good (Q : Finset ℕ) : Prop :=
  rho Q ≠ 2 ∧ (rho Q < 2 → 2 - rho Q > 1 / 17645000000) ∧
  (rho Q > 2 → rho Q - 2 ≥
    3279440713572311808638054941250 / 10889035739830310474041831533497555295967)

/-! ## Structure of closed configurations (L1-type facts) -/

set_option maxRecDepth 100000 in
theorem not_sq_dvd_prod_primes {q : ℕ} (hq : q.Prime) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    ¬ q ^ 2 ∣ ∏ p ∈ Q, p := by
  induction Q using Finset.induction_on with
  | empty =>
    intro h
    rw [Finset.prod_empty, Nat.dvd_one] at h
    have h4 : 2 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq.two_le 2
    omega
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro h
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hQ p (Finset.mem_insert_of_mem hp)
    have hap : a.Prime := hQ a (Finset.mem_insert_self a s)
    by_cases hqa : q ∣ a
    · have hqa' : q = a := (Nat.prime_dvd_prime_iff_eq hq hap).1 hqa
      subst hqa'
      rw [pow_two] at h
      have h2 : q ∣ ∏ p ∈ s, p := Nat.dvd_of_mul_dvd_mul_left hq.pos h
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h2
      have h3 : q = r := (Nat.prime_dvd_prime_iff_eq hq (hs r hr)).1 hqr
      exact ha (h3 ▸ hr)
    · have hc : Nat.Coprime (q ^ 2) a :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hq).2 hqa)
      exact ih hs (hc.dvd_of_dvd_mul_left h)

variable {Q : Finset ℕ}

set_option maxRecDepth 100000 in
theorem Closed.prime (h : Closed Q) {p : ℕ} (hp : p ∈ Q) : p.Prime := (h.1 p hp).1

set_option maxRecDepth 100000 in
theorem Closed.ne_two (h : Closed Q) {p : ℕ} (hp : p ∈ Q) : p ≠ 2 := (h.1 p hp).2

set_option maxRecDepth 100000 in
theorem Closed.odd (h : Closed Q) {p : ℕ} (hp : p ∈ Q) : Odd p :=
  (h.prime hp).odd_of_ne_two (h.ne_two hp)

set_option maxRecDepth 100000 in
theorem Closed.not_sq_dvd (h : Closed Q) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ q ^ 2 ∣ ∏ p ∈ Q, (p + 1) := by
  obtain ⟨hpr, B, hB⟩ := h
  intro hd
  have h2 : q ^ 2 ∣ 2 ^ B * ∏ p ∈ Q, p := hd.trans hB
  have hc : Nat.Coprime (q ^ 2) (2 ^ B) :=
    Nat.Coprime.pow 2 B ((Nat.coprime_primes hq Nat.prime_two).2 hq2)
  exact not_sq_dvd_prod_primes hq Q (fun p hp => (hpr p hp).1) (hc.dvd_of_dvd_mul_left h2)

/- every odd prime factor of `p+1` (`p ∈ Q`) lies in `Q` -/
set_option maxRecDepth 100000 in
theorem Closed.mem (h : Closed Q) {p q : ℕ} (hp : p ∈ Q) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ p + 1) : q ∈ Q := by
  obtain ⟨hpr, B, hB⟩ := h
  have h1 : q ∣ ∏ p ∈ Q, (p + 1) := hd.trans (Finset.dvd_prod_of_mem _ hp)
  have h2 : q ∣ 2 ^ B * ∏ p ∈ Q, p := h1.trans hB
  rcases (Nat.Prime.dvd_mul hq).1 h2 with h3 | h3
  · have h4 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h3)
    exact absurd h4 hq2
  · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h3
    have h4 : q = r := (Nat.prime_dvd_prime_iff_eq hq (hpr r hr).1).1 hqr
    exact h4 ▸ hr

/- unique supply: an odd prime divides at most one `p+1` -/
set_option maxRecDepth 100000 in
theorem Closed.parent_unique (h : Closed Q) {q p p' : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : p ∈ Q) (hp' : p' ∈ Q) (hd : q ∣ p + 1) (hd' : q ∣ p' + 1) : p = p' := by
  by_contra hne
  apply h.not_sq_dvd hq hq2
  have hsub : ({p, p'} : Finset ℕ) ⊆ Q := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have h1 : ∏ y ∈ ({p, p'} : Finset ℕ), (y + 1) ∣ ∏ y ∈ Q, (y + 1) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [Finset.prod_pair hne] at h1
  have h2 : q ^ 2 ∣ (p + 1) * (p' + 1) := by rw [pow_two]; exact mul_dvd_mul hd hd'
  exact h2.trans h1

set_option maxRecDepth 100000 in
theorem Closed.not_sq_dvd_succ (h : Closed Q) {q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : p ∈ Q) : ¬ q ^ 2 ∣ p + 1 :=
  fun hd => h.not_sq_dvd hq hq2 (hd.trans (Finset.dvd_prod_of_mem _ hp))

/-! ## Truncations, roots, children (L3, L4) -/

set_option maxRecDepth 100000 in
def below (Q : Finset ℕ) (L : ℕ) : Finset ℕ := Q.filter (· < L)

set_option maxRecDepth 100000 in
def roots (Q : Finset ℕ) (L : ℕ) : Finset ℕ :=
  (below Q L).filter (fun r => ∀ p ∈ below Q L, ¬ r ∣ p + 1)

set_option maxRecDepth 100000 in
def kids (Q : Finset ℕ) (x : ℕ) : Finset ℕ := Q.filter (· ∣ x + 1)

set_option maxRecDepth 100000 in
theorem mem_below {L y : ℕ} : y ∈ below Q L ↔ y ∈ Q ∧ y < L := by
  simp [below]

set_option maxRecDepth 100000 in
theorem mem_roots {L r : ℕ} :
    r ∈ roots Q L ↔ (r ∈ Q ∧ r < L) ∧ ∀ p, p ∈ Q → p < L → ¬ r ∣ p + 1 := by
  unfold roots
  rw [Finset.mem_filter, mem_below]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp hpL => h2 p (mem_below.2 ⟨hp, hpL⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp => h2 p (mem_below.1 hp).1 (mem_below.1 hp).2⟩

set_option maxRecDepth 100000 in
theorem mem_kids {x q : ℕ} : q ∈ kids Q x ↔ q ∈ Q ∧ q ∣ x + 1 := by
  simp [kids]

section step
variable {L x : ℕ} (h : Closed Q) (hx : x ∈ Q) (hLx : L ≤ x) (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y)
include h hx hLx hmin

set_option maxRecDepth 100000 in
theorem kids_lt {q : ℕ} (hq : q ∈ kids Q x) : q < L := by
  rw [mem_kids] at hq
  by_contra hcon
  have h1 : x ≤ q := hmin q hq.1 (not_lt.1 hcon)
  have h2 : q ≤ x + 1 := Nat.le_of_dvd (Nat.succ_pos x) hq.2
  obtain ⟨a, ha⟩ := h.odd hx
  obtain ⟨b, hb⟩ := h.odd hq.1
  have hxq : q = x := by omega
  subst hxq
  have h3 : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).1 hq.2
  have h4 := (h.prime hx).two_le
  have h5 := Nat.le_of_dvd one_pos h3
  omega

set_option maxRecDepth 100000 in
theorem kids_sub_roots {q : ℕ} (hq : q ∈ kids Q x) : q ∈ roots Q L := by
  have hlt := kids_lt h hx hLx hmin hq
  rw [mem_kids] at hq
  rw [mem_roots]
  refine ⟨⟨hq.1, hlt⟩, fun p hp hpL hd => ?_⟩
  have h1 := h.parent_unique (h.prime hq.1) (h.ne_two hq.1) hp hx hd hq.2
  omega

set_option maxRecDepth 100000 in
theorem below_succ : below Q (x + 1) = insert x (below Q L) := by
  ext y
  simp only [mem_below, Finset.mem_insert]
  constructor
  · rintro ⟨hy, hyx⟩
    by_cases hyL : y < L
    · exact Or.inr ⟨hy, hyL⟩
    · left
      have h1 := hmin y hy (not_lt.1 hyL)
      omega
  · rintro (hyx | ⟨hy, hyL⟩)
    · rw [hyx]; exact ⟨hx, Nat.lt_succ_self _⟩
    · exact ⟨hy, by omega⟩

set_option maxRecDepth 100000 in
theorem roots_succ : roots Q (x + 1) = insert x (roots Q L \ kids Q x) := by
  ext r
  simp only [mem_roots, Finset.mem_insert, Finset.mem_sdiff, mem_kids]
  constructor
  · rintro ⟨⟨hr, hrx⟩, hroot⟩
    by_cases hrL : r < L
    · right
      refine ⟨⟨⟨hr, hrL⟩, fun p hp hpL => hroot p hp (by omega)⟩, ?_⟩
      rintro ⟨_, hd⟩
      exact hroot x hx (Nat.lt_succ_self x) hd
    · left
      have h1 := hmin r hr (not_lt.1 hrL)
      omega
  · rintro (hrx | ⟨⟨⟨hr, hrL⟩, hroot⟩, hnk⟩)
    · rw [hrx]
      refine ⟨⟨hx, Nat.lt_succ_self _⟩, fun p hp hpx hd => ?_⟩
      have h1 : x ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hd
      obtain ⟨a, ha⟩ := h.odd hx
      obtain ⟨b, hb⟩ := h.odd hp
      have hpx' : p = x := by omega
      rw [hpx'] at hd
      have h3 : x ∣ 1 := (Nat.dvd_add_right (dvd_refl x)).1 hd
      have h4 := (h.prime hx).two_le
      have h5 := Nat.le_of_dvd one_pos h3
      omega
    · refine ⟨⟨hr, by omega⟩, fun p hp hpx hd => ?_⟩
      by_cases hpL : p < L
      · exact hroot p hp hpL hd
      · have h1 := hmin p hp (not_lt.1 hpL)
        have hpx' : p = x := by omega
        rw [hpx'] at hd
        exact hnk ⟨hr, hd⟩

end step

/- L4: `x+1 = 2^b * ∏ (children of x)` -/
set_option maxRecDepth 100000 in
theorem succ_eq (h : Closed Q) {x : ℕ} (hx : x ∈ Q) :
    ∃ b, x + 1 = 2 ^ b * ∏ q ∈ kids Q x, q := by
  obtain ⟨b, m, hm, hxm0⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero x)
  have hxm : x + 1 = 2 ^ b * m := hxm0
  refine ⟨b, ?_⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have hodd : ¬ 2 ∣ m := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.2 hm
  have hsq : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact hodd ((dvd_mul_right 2 2).trans hqq)
    apply h.not_sq_dvd_succ hq hq2 hx
    rw [pow_two, hxm]
    exact hqq.trans (dvd_mul_left _ _)
  have hk : m.primeFactors = kids Q x := by
    ext q
    rw [Nat.mem_primeFactors, mem_kids]
    constructor
    · rintro ⟨hq, hqm, _⟩
      have hq2 : q ≠ 2 := by
        rintro rfl
        exact hodd hqm
      have hd : q ∣ x + 1 := by
        rw [hxm]
        exact hqm.trans (dvd_mul_left _ _)
      exact ⟨h.mem hx hq hq2 hd, hd⟩
    · rintro ⟨hqQ, hd⟩
      have hq := h.prime hqQ
      refine ⟨hq, ?_, hm0⟩
      have hd' : q ∣ 2 ^ b * m := by
        rw [← hxm]
        exact hd
      rcases (Nat.Prime.dvd_mul hq).1 hd' with h3 | h3
      · have h4 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h3)
        exact absurd h4 (h.ne_two hqQ)
      · exact h3
  rw [← hk, Nat.prod_primeFactors_of_squarefree hsq]
  exact hxm

/-! ## The potential (L1, L2, L5 in potential-function form) -/

set_option maxRecDepth 100000 in
def hh (a : ℚ) : ℚ := (a + 1) / (a - 1)

set_option maxRecDepth 100000 in
def aa (L r : ℕ) : ℕ := max L (2 * r - 1)

set_option maxRecDepth 100000 in
def g (L r : ℕ) : ℚ := hh (aa L r)

set_option maxRecDepth 100000 in
def PP (L : ℕ) : ℕ := 2 ^ (Nat.log2 L + 1)

set_option maxRecDepth 100000 in
def mf (P : ℚ) : ℚ := P / (P - 4)

set_option maxRecDepth 100000 in
def mm (L : ℕ) : ℚ := mf (PP L)

set_option maxRecDepth 100000 in
theorem hh_anti {a a' : ℚ} (ha : 1 < a) (h : a ≤ a') : hh a' ≤ hh a := by
  unfold hh
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

set_option maxRecDepth 100000 in
theorem one_le_hh {a : ℚ} (ha : 1 < a) : 1 ≤ hh a := by
  unfold hh
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxRecDepth 100000 in
theorem hh_step {x : ℚ} (hx : 1 < x) : (1 + 1 / x) * hh (2 * x - 1) = hh x := by
  unfold hh
  have h1 : x ≠ 0 := by linarith
  have h2 : x - 1 ≠ 0 := by linarith
  have h3 : 2 * x - 1 - 1 ≠ 0 := by linarith
  have e1 : (2 * x - 1 + 1) / (2 * x - 1 - 1) = x / (x - 1) := by
    rw [div_eq_div_iff h3 h2]
    ring
  rw [e1, ← mul_div_assoc, div_left_inj' h2, add_mul, one_mul, one_div, inv_mul_cancel₀ h1]

set_option maxRecDepth 100000 in
theorem mf_anti {P P' : ℚ} (hP : 4 < P) (h : P ≤ P') : mf P' ≤ mf P := by
  unfold mf
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

set_option maxRecDepth 100000 in
theorem one_le_mf {P : ℚ} (hP : 4 < P) : 1 ≤ mf P := by
  unfold mf
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxRecDepth 100000 in
theorem mers_ineq {y : ℚ} (hy : 4 < y) : (y / (y - 2)) * mf (2 * y) ≤ mf y := by
  unfold mf
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith

set_option maxRecDepth 100000 in
theorem aa_cast_gt {L : ℕ} (hL : 4 ≤ L) (r : ℕ) : (1 : ℚ) < (aa L r : ℚ) := by
  have h1 : 4 ≤ aa L r := le_trans hL (le_max_left _ _)
  have h2 : (4 : ℚ) ≤ (aa L r : ℚ) := by exact_mod_cast h1
  linarith

set_option maxRecDepth 100000 in
theorem one_le_g {L : ℕ} (hL : 4 ≤ L) (r : ℕ) : 1 ≤ g L r := one_le_hh (aa_cast_gt hL r)

set_option maxRecDepth 100000 in
theorem g_anti {L L' : ℕ} (hL : 4 ≤ L) (hLL : L ≤ L') (r : ℕ) : g L' r ≤ g L r := by
  unfold g
  apply hh_anti (aa_cast_gt hL r)
  have h1 : aa L r ≤ aa L' r := max_le_max hLL le_rfl
  exact_mod_cast h1

set_option maxRecDepth 100000 in
theorem g_step_eq {x : ℕ} (hx : 2 ≤ x) : (1 + 1 / (x : ℚ)) * g (x + 1) x = hh x := by
  have h1 : aa (x + 1) x = 2 * x - 1 := by
    unfold aa
    exact max_eq_right (by omega)
  have h2 : ((2 * x - 1 : ℕ) : ℚ) = 2 * (x : ℚ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ 2 * x by omega)]
    norm_num
  unfold g
  rw [h1, h2]
  apply hh_step
  have h3 : (2 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
  linarith

set_option maxRecDepth 100000 in
theorem g_step {L x s : ℕ} (hL : 4 ≤ L) (hLx : L ≤ x) (hs : 2 * s - 1 ≤ x) :
    (1 + 1 / (x : ℚ)) * g (x + 1) x ≤ g L s := by
  rw [g_step_eq (show 2 ≤ x by omega)]
  unfold g
  apply hh_anti (aa_cast_gt hL s)
  have h1 : aa L s ≤ x := max_le hLx hs
  exact_mod_cast h1

set_option maxRecDepth 100000 in
theorem PP_gt (L : ℕ) : L < PP L := Nat.lt_log2_self

set_option maxRecDepth 100000 in
theorem PP_cast_gt {L : ℕ} (hL : 4 ≤ L) : (4 : ℚ) < (PP L : ℚ) := by
  have h1 := PP_gt L
  have h2 : 4 < PP L := by omega
  exact_mod_cast h2

set_option maxRecDepth 100000 in
theorem PP_mono {L L' : ℕ} (hL : L ≠ 0) (hLL : L ≤ L') : PP L ≤ PP L' := by
  unfold PP
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 : 2 ^ L.log2 ≤ L := Nat.log2_self_le hL
  have h2 : L' < 2 ^ (L'.log2 + 1) := Nat.lt_log2_self
  have h3 : 2 ^ L.log2 < 2 ^ (L'.log2 + 1) := by omega
  have h4 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h3
  omega

set_option maxRecDepth 100000 in
theorem one_le_mm {L : ℕ} (hL : 4 ≤ L) : 1 ≤ mm L := one_le_mf (PP_cast_gt hL)

set_option maxRecDepth 100000 in
theorem mm_anti {L L' : ℕ} (hL : 4 ≤ L) (hLL : L ≤ L') : mm L' ≤ mm L := by
  unfold mm
  apply mf_anti (PP_cast_gt hL)
  have h1 := PP_mono (by omega : L ≠ 0) hLL
  exact_mod_cast h1

set_option maxRecDepth 100000 in
theorem mm_step {L x b : ℕ} (hL : 4 ≤ L) (hLx : L ≤ x) (hb : x + 1 = 2 ^ b) :
    hh x * mm (x + 1) ≤ mm L := by
  have h1 : PP (x + 1) = 2 * 2 ^ b := by
    unfold PP
    rw [hb, Nat.log2_two_pow, pow_succ]
    ring
  have h2 : PP L ≤ 2 ^ b := by
    unfold PP
    apply Nat.pow_le_pow_right (by norm_num)
    have h3 : 2 ^ L.log2 ≤ L := Nat.log2_self_le (by omega)
    have h4 : 2 ^ L.log2 < 2 ^ b := by omega
    have h5 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h4
    omega
  have hy : ((2 ^ b : ℕ) : ℚ) = (x : ℚ) + 1 := by
    rw [← hb]
    norm_num
  have hx4 : (4 : ℚ) ≤ (x : ℚ) := by exact_mod_cast (le_trans hL hLx)
  have hy4 : (4 : ℚ) < ((2 ^ b : ℕ) : ℚ) := by rw [hy]; linarith
  have e1 : hh x = ((2 ^ b : ℕ) : ℚ) / (((2 ^ b : ℕ) : ℚ) - 2) := by
    unfold hh
    rw [hy]
    congr 1
    ring
  have e2 : mm (x + 1) = mf (2 * ((2 ^ b : ℕ) : ℚ)) := by
    unfold mm
    rw [h1, Nat.cast_mul, Nat.cast_ofNat]
  rw [e1, e2]
  refine le_trans (mers_ineq hy4) ?_
  show mf _ ≤ mf (PP L)
  apply mf_anti (PP_cast_gt hL)
  exact_mod_cast h2

/-! ## rho and the tail bound (L5) -/

set_option maxRecDepth 100000 in
theorem one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  calc (1 : ℚ) = ∏ _i ∈ s, (1 : ℚ) := by simp
    _ ≤ ∏ i ∈ s, f i := Finset.prod_le_prod (fun _ _ => zero_le_one) h

set_option maxRecDepth 100000 in
theorem rho_nonneg (s : Finset ℕ) : 0 ≤ rho s :=
  Finset.prod_nonneg (fun p _ => by positivity)

set_option maxRecDepth 100000 in
theorem rho_mono {s t : Finset ℕ} (h : s ⊆ t) : rho s ≤ rho t := by
  have h1 : 1 ≤ ∏ p ∈ t \ s, (1 + 1 / (p : ℚ)) :=
    one_le_prod _ _ (fun p _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith)
  have h0 := rho_nonneg s
  have h2 : (∏ p ∈ t \ s, (1 + 1 / (p : ℚ))) * rho s = rho t := Finset.prod_sdiff h
  nlinarith [mul_nonneg (sub_nonneg.2 h1) h0]

set_option maxRecDepth 100000 in
theorem tail_base (h : Closed Q) {L : ℕ} (hL : 4 ≤ L) (he : Q.filter (L ≤ ·) = ∅) :
    rho Q ≤ rho (below Q L) * (∏ r ∈ roots Q L, g L r) * mm L := by
  have hb : below Q L = Q := by
    ext y
    rw [mem_below]
    constructor
    · exact fun hy => hy.1
    · intro hy
      refine ⟨hy, ?_⟩
      by_contra hc
      have : y ∈ Q.filter (L ≤ ·) := Finset.mem_filter.2 ⟨hy, not_lt.1 hc⟩
      rw [he] at this
      simp at this
  rw [hb]
  have h1 := one_le_prod (roots Q L) (g L) (fun r _ => one_le_g hL r)
  have h2 := one_le_mm hL
  have h0 := rho_nonneg Q
  have h3 : rho Q * 1 ≤ rho Q * ∏ r ∈ roots Q L, g L r := mul_le_mul_of_nonneg_left h1 h0
  have h4 : rho Q * (∏ r ∈ roots Q L, g L r) * 1 ≤ rho Q * (∏ r ∈ roots Q L, g L r) * mm L :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 (le_trans zero_le_one h1))
  linarith

set_option maxRecDepth 100000 in
theorem tail_key (h : Closed Q) {L x : ℕ} (hL : 4 ≤ L) (hx : x ∈ Q) (hLx : L ≤ x)
    (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y) :
    (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1) ≤ (∏ r ∈ kids Q x, g L r) * mm L := by
  have hm0 : 0 ≤ mm (x + 1) := le_trans zero_le_one (one_le_mm (by omega))
  by_cases he : kids Q x = ∅
  · rw [he, Finset.prod_empty, one_mul, g_step_eq (show 2 ≤ x by omega)]
    obtain ⟨b, hb⟩ := succ_eq h hx
    rw [he, Finset.prod_empty, mul_one] at hb
    exact mm_step hL hLx hb
  · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 he
    have hs' := mem_kids.1 hs
    have h2s : 2 * s - 1 ≤ x := by
      obtain ⟨t, ht⟩ := hs'.2
      obtain ⟨a, ha⟩ := h.odd hx
      obtain ⟨c, hc⟩ := h.odd hs'.1
      have ht2 : 2 ≤ t := by
        by_contra hcon
        have ht' : t = 0 ∨ t = 1 := by omega
        rcases ht' with rfl | rfl
        · omega
        · omega
      have h3 : s * 2 ≤ s * t := Nat.mul_le_mul_left s ht2
      omega
    have h1 := g_step hL hLx h2s
    have h2 : g L s ≤ ∏ r ∈ kids Q x, g L r := by
      rw [← Finset.mul_prod_erase _ _ hs]
      have h3 := one_le_prod ((kids Q x).erase s) (g L) (fun r _ => one_le_g hL r)
      have h4 : 0 ≤ g L s := le_trans zero_le_one (one_le_g hL s)
      nlinarith [mul_nonneg h4 (sub_nonneg.2 h3)]
    have h5 := mm_anti hL (by omega : L ≤ x + 1)
    have h6 : 0 ≤ g L s := le_trans zero_le_one (one_le_g hL s)
    calc (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1)
        ≤ g L s * mm (x + 1) := mul_le_mul_of_nonneg_right h1 hm0
      _ ≤ g L s * mm L := mul_le_mul_of_nonneg_left h5 h6
      _ ≤ (∏ r ∈ kids Q x, g L r) * mm L :=
          mul_le_mul_of_nonneg_right h2 (le_trans zero_le_one (one_le_mm hL))

set_option maxRecDepth 100000 in
theorem tail_bound (h : Closed Q) : ∀ (k L : ℕ), 4 ≤ L → (Q.filter (L ≤ ·)).card ≤ k →
    rho Q ≤ rho (below Q L) * (∏ r ∈ roots Q L, g L r) * mm L := by
  intro k
  induction k with
  | zero =>
    intro L hL hc
    exact tail_base h hL (Finset.card_eq_zero.1 (Nat.le_zero.1 hc))
  | succ k ih =>
    intro L hL hc
    by_cases he : Q.filter (L ≤ ·) = ∅
    · exact tail_base h hL he
    · have hne : (Q.filter (L ≤ ·)).Nonempty := Finset.nonempty_iff_ne_empty.2 he
      have hxF := Finset.min'_mem _ hne
      set x := (Q.filter (L ≤ ·)).min' hne with hxdef
      have hx : x ∈ Q := (Finset.mem_filter.1 hxF).1
      have hLx : L ≤ x := (Finset.mem_filter.1 hxF).2
      have hmin : ∀ y ∈ Q, L ≤ y → x ≤ y := fun y hy hLy =>
        Finset.min'_le _ y (Finset.mem_filter.2 ⟨hy, hLy⟩)
      have hcard : (Q.filter (x + 1 ≤ ·)).card ≤ k := by
        have hss : Q.filter (x + 1 ≤ ·) ⊂ Q.filter (L ≤ ·) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨x, hxF, ?_⟩
            intro hmem
            have := (Finset.mem_filter.1 hmem).2
            omega
          · intro y hy
            rw [Finset.mem_filter] at hy ⊢
            exact ⟨hy.1, by omega⟩
        have := Finset.card_lt_card hss
        omega
      have IH := ih (x + 1) (by omega) hcard
      have hxnb : x ∉ below Q L := fun hm => by
        have := (mem_below.1 hm).2
        omega
      have hxnr : x ∉ roots Q L \ kids Q x := fun hm => by
        have := (mem_roots.1 (Finset.mem_sdiff.1 hm).1).1.2
        omega
      have hksub : kids Q x ⊆ roots Q L := fun q hq => kids_sub_roots h hx hLx hmin hq
      rw [below_succ h hx hLx hmin, roots_succ h hx hLx hmin, Finset.prod_insert hxnr] at IH
      have hrho : rho (insert x (below Q L)) = (1 + 1 / (x : ℚ)) * rho (below Q L) := by
        unfold rho
        rw [Finset.prod_insert hxnb]
      rw [hrho] at IH
      have hsplit : (∏ r ∈ roots Q L \ kids Q x, g L r) * (∏ r ∈ kids Q x, g L r)
          = ∏ r ∈ roots Q L, g L r := Finset.prod_sdiff hksub
      have hC0 : 0 ≤ ∏ r ∈ roots Q L \ kids Q x, g (x + 1) r :=
        Finset.prod_nonneg (fun r _ => le_trans zero_le_one (one_le_g (by omega) r))
      have hCC : ∏ r ∈ roots Q L \ kids Q x, g (x + 1) r ≤ ∏ r ∈ roots Q L \ kids Q x, g L r :=
        Finset.prod_le_prod (fun r _ => le_trans zero_le_one (one_le_g (by omega) r))
          (fun r _ => g_anti hL (by omega) r)
      have key := tail_key h hL hx hLx hmin
      have hA := rho_nonneg (below Q L)
      have hx0 : (0 : ℚ) ≤ 1 + 1 / (x : ℚ) := by positivity
      have hg0 : 0 ≤ g (x + 1) x := le_trans zero_le_one (one_le_g (by omega) x)
      have hm0 : 0 ≤ mm (x + 1) := le_trans zero_le_one (one_le_mm (by omega))
      have hK0 : 0 ≤ (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1) :=
        mul_nonneg (mul_nonneg hx0 hg0) hm0
      have hC0' : 0 ≤ ∏ r ∈ roots Q L \ kids Q x, g L r := le_trans hC0 hCC
      calc rho Q ≤ (1 + 1 / (x : ℚ)) * rho (below Q L) *
              (g (x + 1) x * ∏ r ∈ roots Q L \ kids Q x, g (x + 1) r) * mm (x + 1) := IH
        _ = rho (below Q L) * (∏ r ∈ roots Q L \ kids Q x, g (x + 1) r) *
              ((1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1)) := by ring
        _ ≤ rho (below Q L) * (∏ r ∈ roots Q L \ kids Q x, g L r) *
              ((∏ r ∈ kids Q x, g L r) * mm L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hCC hA) key hK0 (mul_nonneg hA hC0')
        _ = rho (below Q L) * ((∏ r ∈ roots Q L \ kids Q x, g L r) * (∏ r ∈ kids Q x, g L r)) *
              mm L := by ring
        _ = rho (below Q L) * (∏ r ∈ roots Q L, g L r) * mm L := by rw [hsplit]

/-! ## Link between the Mathlib-free checker and Mathlib -/

set_option maxRecDepth 100000 in
theorem lprod_eq (l : List ℕ) : lprod l = l.prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [lprod, ih]

set_option maxRecDepth 100000 in
theorem mem_subl_filter (p : ℕ → Bool) (l : List ℕ) : l.filter p ∈ subl l := by
  induction l with
  | nil => simp [subl]
  | cons a l ih =>
    rw [List.filter_cons]
    split
    · simp only [subl, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, ih, rfl⟩
    · simp only [subl, List.mem_append]
      exact Or.inl ih

set_option maxRecDepth 100000 in
theorem candLoop_sound {D L L' : ℕ} {ws : List ℕ} (hD : 0 < D) : ∀ (B : ℕ),
    candLoop D L L' ws B = true → ∀ b, b ≤ B → L ≤ 2 ^ b * D - 1 →
    candTest (2 ^ b * D - 1) L L' ws = true := by
  intro B
  induction B with
  | zero =>
    intro hl b hb _
    have hb0 : b = 0 := by omega
    rw [hb0]
    exact hl
  | succ B ih =>
    intro hl b hb hLb
    have hpos : 0 < 2 ^ b * D := Nat.mul_pos (by positivity) hD
    have hmono : 2 ^ b * D ≤ 2 ^ (B + 1) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by norm_num) hb)
    simp only [candLoop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    rcases hl with hl | ⟨ht, hl⟩
    · omega
    · by_cases hbB : b = B + 1
      · rw [hbB]
        exact ht
      · exact ih hl b (by omega) hLb

/-! ## Invariant and soundness -/

set_option maxRecDepth 100000 in
structure Inv (Q : Finset ℕ) (L : ℕ) (rts : List ℕ) (n d : ℕ) : Prop where
  nodup : rts.Nodup
  mem : ∀ r, r ∈ rts ↔ r ∈ roots Q L
  hn : n = ∏ p ∈ below Q L, (p + 1)
  hd : d = ∏ p ∈ below Q L, p

set_option maxRecDepth 100000 in
theorem Inv.rho_eq (h : Closed Q) {L n d : ℕ} {rts : List ℕ} (i : Inv Q L rts n d) :
    rho (below Q L) = (n : ℚ) / d ∧ 0 < d := by
  have hpos : ∀ p ∈ below Q L, 0 < p := fun p hp => (h.prime (mem_below.1 hp).1).pos
  refine ⟨?_, ?_⟩
  · rw [i.hn, i.hd]
    push_cast
    unfold rho
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have h1 : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
    rw [eq_div_iff h1, add_mul, one_mul, one_div, inv_mul_cancel₀ h1]
  · rw [i.hd]
    exact Finset.prod_pos hpos

set_option maxRecDepth 100000 in
theorem Inv.advance {L L' n d : ℕ} {rts : List ℕ} (i : Inv Q L rts n d) (hLL : L ≤ L')
    (hno : ∀ y ∈ Q, L ≤ y → L' ≤ y) : Inv Q L' rts n d := by
  have hb : below Q L' = below Q L := by
    ext y
    simp only [mem_below]
    constructor
    · rintro ⟨hy, hyL⟩
      refine ⟨hy, ?_⟩
      by_contra hc
      have := hno y hy (not_lt.1 hc)
      omega
    · rintro ⟨hy, hyL⟩
      exact ⟨hy, by omega⟩
  have hr : roots Q L' = roots Q L := by
    unfold roots
    rw [hb]
  exact ⟨i.nodup, by rw [hr]; exact i.mem, by rw [hb]; exact i.hn, by rw [hb]; exact i.hd⟩

set_option maxRecDepth 100000 in
theorem Inv.take (h : Closed Q) {L n d : ℕ} {rts : List ℕ} (i : Inv Q L rts n d) (hx : L ∈ Q)
    (S : List ℕ) (b : ℕ) (hS0 : 2 ^ b * lprod S = L + 1) (hsub : ∀ s ∈ S, s ∈ rts) :
    Inv Q (L + 1) (rts.filter (fun r => !S.contains r) ++ [L]) (n * (L + 1)) (d * L) := by
  have hS : 2 ^ b * S.prod = L + 1 := by rw [← lprod_eq]; exact hS0
  have hmin : ∀ y ∈ Q, L ≤ y → L ≤ y := fun _ _ hy => hy
  have hbs := below_succ h hx le_rfl hmin
  have hrs := roots_succ h hx le_rfl hmin
  have hnb : L ∉ below Q L := fun hm => by
    have := (mem_below.1 hm).2
    omega
  have hQ_of_rts : ∀ r, r ∈ rts → r ∈ Q := fun r hr => (mem_roots.1 ((i.mem r).1 hr)).1.1
  have hkS : ∀ r, r ∈ kids Q L ↔ r ∈ S := by
    intro r
    rw [mem_kids]
    constructor
    · rintro ⟨hrQ, hd⟩
      have hr := h.prime hrQ
      rw [← hS] at hd
      rcases (Nat.Prime.dvd_mul hr).1 hd with h3 | h3
      · have h4 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h3)
        exact absurd h4 (h.ne_two hrQ)
      · obtain ⟨a, haS, hra⟩ := (Prime.dvd_prod_iff hr.prime).1 h3
        have ha := h.prime (hQ_of_rts a (hsub a haS))
        have hra' : r = a := (Nat.prime_dvd_prime_iff_eq hr ha).1 hra
        exact hra' ▸ haS
    · intro hrS
      refine ⟨hQ_of_rts r (hsub r hrS), ?_⟩
      rw [← hS]
      exact (List.dvd_prod hrS).trans (dvd_mul_left _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← List.concat_eq_append]
    apply List.Nodup.concat
    · intro hmem
      have h1 := (List.mem_filter.1 hmem).1
      have h2 := (mem_roots.1 ((i.mem L).1 h1)).1.2
      omega
    · exact i.nodup.filter _
  · intro r
    rw [hrs, List.mem_append, List.mem_singleton, Finset.mem_insert, Finset.mem_sdiff,
      List.mem_filter, hkS r, ← i.mem r]
    simp <;> tauto
  · rw [hbs, Finset.prod_insert hnb, i.hn]
    ring
  · rw [hbs, Finset.prod_insert hnb, i.hd]
    ring

set_option maxRecDepth 100000 in
theorem list_g {L : ℕ} (hL : 4 ≤ L) (rts : List ℕ) :
    (rts.map (g L)).prod = (TnOf rts L : ℚ) / (TdOf rts L : ℚ) := by
  unfold TnOf TdOf
  induction rts with
  | nil => simp [lprod]
  | cons r t ih =>
    simp only [List.map_cons, List.prod_cons, lprod, Nat.cast_mul]
    rw [ih]
    have h1 : 1 ≤ max L (2 * r - 1) := le_trans (by omega) (le_max_left _ _)
    have h2 : g L r = ((max L (2 * r - 1) + 1 : ℕ) : ℚ) / ((max L (2 * r - 1) - 1 : ℕ) : ℚ) := by
      unfold g hh aa
      rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
    rw [h2, div_mul_div_comm]

set_option maxRecDepth 100000 in
theorem TdOf_pos {L : ℕ} (hL : 4 ≤ L) (rts : List ℕ) : 0 < TdOf rts L := by
  unfold TdOf
  rw [lprod_eq]
  apply List.prod_pos
  intro a ha
  rw [List.mem_map] at ha
  obtain ⟨r, _, rfl⟩ := ha
  have h1 : 4 ≤ max L (2 * r - 1) := le_trans hL (le_max_left _ _)
  omega

set_option maxRecDepth 100000 in
theorem final_ineq {n d A B P4 P N : ℚ} (hd : 0 < d) (hB : 0 < B) (hP : 0 < P4) (hN : 0 < N)
    (h : n * (P * A) * N < (2 * N - 1) * d * (P4 * B)) :
    n / d * (A / B) * (P / P4) < 2 - 1 / N := by
  have e2 : (2 : ℚ) - 1 / N = (2 * N - 1) / N := by
    rw [eq_div_iff hN.ne', sub_mul, one_div, inv_mul_cancel₀ hN.ne']
  rw [div_mul_div_comm, div_mul_div_comm, e2, div_lt_div_iff₀ (by positivity) hN]
  have e3 : n * A * P * N = n * (P * A) * N := by ring
  have e4 : (2 * N - 1) * (d * B * P4) = (2 * N - 1) * d * (P4 * B) := by ring
  rw [e3, e4]
  exact h

set_option maxRecDepth 100000 in
theorem check_sound : ∀ (c : Cert) (rts : List ℕ) (n d L : ℕ), check c rts n d L = true →
    ∀ Q : Finset ℕ, Closed Q → Inv Q L rts n d → Good Q := by
  intro c
  induction c with
  | U =>
    intro rts n d L hc Q h i
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨hre, hd⟩ := i.rho_eq h
    have hmono : rho (below Q L) ≤ rho Q := rho_mono (Finset.filter_subset _ _)
    have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    have h1q : (2 : ℚ) * d < n := by exact_mod_cast h1
    have h2q : (UN : ℚ) * d ≤ ((n : ℚ) - 2 * d) * UD := by
      have h3 := (Nat.cast_le (α := ℚ)).2 h2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1.le] at h3
      push_cast at h3
      exact h3
    have hUD : (0 : ℚ) < (UD : ℚ) := by norm_num [UD]
    have hgt : 2 < (n : ℚ) / d := by
      rw [lt_div_iff₀ hdq]
      linarith
    have hge : (UN : ℚ) / UD ≤ (n : ℚ) / d - 2 := by
      have e : (n : ℚ) / d - 2 = ((n : ℚ) - 2 * d) / d := by
        rw [sub_div, mul_div_assoc, div_self hdq.ne', mul_one]
      rw [e, div_le_div_iff₀ hUD hdq]
      exact h2q
    have hconst : (UN : ℚ) / UD =
        3279440713572311808638054941250 / 10889035739830310474041831533497555295967 := by
      norm_num [UN, UD]
    unfold Good
    refine ⟨?_, ?_, ?_⟩
    · rw [hre] at hmono
      intro heq
      linarith
    · intro hlt
      rw [hre] at hmono
      linarith
    · intro _
      rw [hre] at hmono
      rw [← hconst]
      linarith
  | T =>
    intro rts n d L hc Q h i
    simp only [check, tailOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hL, hlt⟩ := hc
    obtain ⟨hre, hd⟩ := i.rho_eq h
    have tb := tail_bound h _ L hL le_rfl
    have hroots : roots Q L = rts.toFinset := by
      ext r
      rw [List.mem_toFinset]
      exact (i.mem r).symm
    rw [hroots, List.prod_toFinset _ i.nodup, list_g hL, hre] at tb
    have hP4 : 4 ≤ 2 ^ (Nat.log2 L + 1) := by
      have := PP_gt L
      unfold PP at this
      omega
    have hNN : 1 ≤ 2 * NN := by norm_num [NN]
    have hltq := (Nat.cast_lt (α := ℚ)).2 hlt
    push_cast [Nat.cast_sub hNN, Nat.cast_sub hP4] at hltq
    have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    have hB : (0 : ℚ) < (TdOf rts L : ℚ) := by exact_mod_cast TdOf_pos hL rts
    have hP : (0 : ℚ) < (2 : ℚ) ^ (Nat.log2 L + 1) - 4 := by
      have h5 : 4 < 2 ^ (Nat.log2 L + 1) := by
        have := PP_gt L
        unfold PP at this
        omega
      have h6 : (4 : ℚ) < ((2 ^ (Nat.log2 L + 1) : ℕ) : ℚ) := by exact_mod_cast h5
      push_cast at h6
      linarith
    have hN : (0 : ℚ) < (NN : ℚ) := by norm_num [NN]
    have fin := final_ineq hdq hB hP hN hltq
    have hmm : mm L = (2 : ℚ) ^ (Nat.log2 L + 1) / ((2 : ℚ) ^ (Nat.log2 L + 1) - 4) := by
      unfold mm mf PP
      rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hmm] at tb
    have hlt2 : rho Q < 2 - 1 / (NN : ℚ) := lt_of_le_of_lt tb fin
    have hNc : (NN : ℚ) = 17645000000 := by norm_num [NN]
    rw [hNc] at hlt2
    have hpos : (0 : ℚ) < 1 / 17645000000 := by norm_num
    unfold Good
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      linarith
    · intro _
      linarith
    · intro hgt
      linarith
  | A L' ws t ih =>
    intro rts n d L hc Q h i
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hLL, hcand⟩, hrec⟩ := hc
    apply ih rts n d L' hrec Q h
    apply i.advance hLL
    intro y hy hLy
    by_contra hcon
    have hyL' : y < L' := not_le.1 hcon
    have hne : (Q.filter (L ≤ ·)).Nonempty := ⟨y, Finset.mem_filter.2 ⟨hy, hLy⟩⟩
    have hxF := Finset.min'_mem _ hne
    set x := (Q.filter (L ≤ ·)).min' hne with hxdef
    have hx : x ∈ Q := (Finset.mem_filter.1 hxF).1
    have hLx : L ≤ x := (Finset.mem_filter.1 hxF).2
    have hmin : ∀ z ∈ Q, L ≤ z → x ≤ z := fun z hz hLz =>
      Finset.min'_le _ z (Finset.mem_filter.2 ⟨hz, hLz⟩)
    have hxL' : x < L' := lt_of_le_of_lt (hmin y hy hLy) hyL'
    obtain ⟨b, hb⟩ := succ_eq h hx
    have hk : ∀ q ∈ kids Q x, q ∈ rts := fun q hq =>
      (i.mem q).2 (kids_sub_roots h hx hLx hmin hq)
    have hslf : (rts.filter (fun r => decide (r ∈ kids Q x))).toFinset = kids Q x := by
      ext q
      rw [List.mem_toFinset, List.mem_filter]
      simp only [decide_eq_true_eq]
      exact ⟨fun hq => hq.2, fun hq => ⟨hk q hq, hq⟩⟩
    have hprod : lprod (rts.filter (fun r => decide (r ∈ kids Q x))) = ∏ q ∈ kids Q x, q := by
      rw [lprod_eq]
      have e : ∏ q ∈ kids Q x, q
          = ∏ q ∈ (rts.filter (fun r => decide (r ∈ kids Q x))).toFinset, q := by rw [hslf]
      rw [e, List.prod_toFinset _ (i.nodup.filter _)]
      simp
    have hsl : rts.filter (fun r => decide (r ∈ kids Q x)) ∈ subl rts := mem_subl_filter _ _
    have hppos : 0 < ∏ q ∈ kids Q x, q := by
      rcases Nat.eq_zero_or_pos (∏ q ∈ kids Q x, q) with h0 | h0
      · rw [h0] at hb
        omega
      · exact h0
    have hb2 : 2 ^ b * (∏ q ∈ kids Q x, q) ≤ L' := by omega
    have hbr : b ≤ Nat.log2 (L' / ∏ q ∈ kids Q x, q) + 1 := by
      have h1 : 2 ^ b ≤ L' / ∏ q ∈ kids Q x, q := (Nat.le_div_iff_mul_le hppos).2 hb2
      have h3 := (Nat.le_log2 (by
        have : 0 < 2 ^ b := by positivity
        omega)).2 h1
      omega
    unfold candOk at hcand
    have h1 := List.all_eq_true.1 hcand _ hsl
    rw [hprod] at h1
    have hxe : 2 ^ b * (∏ q ∈ kids Q x, q) - 1 = x := by
      rw [← hb]
      rfl
    have h2 := candLoop_sound hppos _ h1 b hbr (by rw [hxe]; exact hLx)
    rw [hxe] at h2
    unfold candTest at h2
    have h3 : (ws.any fun f => decide (1 < f) && decide (f < x) && (x % f == 0)) = true := by
      simp only [Bool.or_eq_true] at h2
      rcases h2 with h4 | h4
      · exfalso
        simp at h4
        omega
      · exact h4
    obtain ⟨f, _, hf⟩ := List.any_eq_true.1 h3
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    obtain ⟨⟨hf1, hf2⟩, hf3⟩ := hf
    have hfd : f ∣ x := Nat.dvd_of_mod_eq_zero hf3
    rcases (Nat.dvd_prime (h.prime hx)).1 hfd with h5 | h5 <;> omega
  | K S b t1 t2 ih1 ih2 =>
    intro rts n d L hc Q h i
    simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨hS, hsub⟩, h1⟩, h2⟩ := hc
    have hsub' : ∀ s ∈ S, s ∈ rts := fun s hs => by simpa using hsub s hs
    by_cases hx : L ∈ Q
    · exact ih1 _ _ _ _ h1 Q h (i.take h hx S b hS hsub')
    · apply ih2 _ _ _ _ h2 Q h
      apply i.advance (Nat.le_succ L)
      intro y hy hLy
      have hne : y ≠ L := fun he => hx (he ▸ hy)
      omega

set_option maxRecDepth 100000 in
theorem inv0 (h : Closed Q) : Inv Q 3 [] 1 1 := by
  have hb : below Q 3 = ∅ := by
    ext y
    constructor
    · intro hm
      have h0 := mem_below.1 hm
      have h1 := (h.prime h0.1).two_le
      have h2 := h.ne_two h0.1
      omega
    · intro hm
      simp at hm
  have hr : roots Q 3 = ∅ := by
    unfold roots
    rw [hb]
    simp
  exact ⟨List.nodup_nil, by intro r; rw [hr]; simp, by rw [hb]; simp, by rw [hb]; simp⟩

end ThmA

end HargraveSourceThmASound

section HargraveSourceThmACert

/-! # The certificate (generated by gen_cert.py) and its kernel-checked verification -/


namespace ThmA

set_option maxRecDepth 1000000 in
def cert : Cert :=
  (.K [] 2 (.A 5 [] (.K [3] 1 (.A 7 [] (.K [] 3 (.A 13 [3] (.K [7] 1 (.A 19 [3] (.K [5] 2 .U (.A 28 [5] (.A 31 [] (.K [] 5 .U (.A 56 [3] (.A 79 [2,3] (.K [5] 4 (.A 103 [] (.K [13] 3 .U (.A 127 [] (.K [] 7 .U (.A 157 [] (.K [79] 1 .U (.A 160 [] (.A 320 [3] (.A 631 [5,7] (.K [79] 3 (.A 1264 [3,13] (.A 1663 [] (.K [13] 7 (.A 3328 [3,5,23] (.A 6656 [3,7] (.A 8191 [] (.K [] 13 (.A 16381 [3,53] (.K [8191] 1 .T (.A 16384 [3] .T))) (.A 13312 [3,53] .T))))) (.A 2528 [3,23] (.A 5056 [3,7] .T))))) (.A 640 [] (.A 1280 [2,3] (.A 1663 [] (.K [13] 7 (.A 3328 [5,7,23] .T) (.A 2053 [23] (.K [13,79] 1 .T (.A 2560 [7] .T))))))))))))))))) (.A 103 [] (.K [13] 3 (.A 127 [] (.K [] 7 .U (.A 208 [3,5] (.A 416 [3,11] (.A 823 [2,3,7] (.K [103] 3 (.A 1279 [3] (.K [5] 8 (.A 2557 [5,23] (.K [1279] 1 .T (.A 2560 [] .T))) (.A 1648 [5] .T))) (.A 832 [] (.A 1279 [3] (.K [5] 8 .T (.A 1664 [3] .T)))))))))) (.A 112 [] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 512 [3,5,7,11] (.A 1024 [2,3,5] (.A 1039 [] (.K [5,13] 4 .T (.A 1279 [3] (.K [5] 8 .T (.A 1663 [2] (.K [13] 7 .T (.A 2048 [3,23] .T)))))))))) (.A 224 [3] (.A 448 [3,5,7,11] (.A 896 [3,7] .T)))))))))))))))) (.A 16 [3] (.A 19 [] (.K [5] 2 (.A 31 [3] (.K [] 5 (.A 37 [] (.K [19] 1 .U (.A 61 [5] (.K [31] 1 .U (.A 64 [3] (.A 127 [3] (.K [] 7 .U (.A 128 [] (.A 151 [2] (.K [19] 3 .U (.A 223 [2] (.K [7] 5 (.A 448 [3,5,13] (.A 607 [2,3,7] (.K [19] 5 (.A 991 [3] (.K [31] 5 .U (.A 1213 [3] (.K [607] 1 .U (.A 1216 [] (.A 1783 [] (.K [223] 3 .U (.A 2432 [3,23] (.A 3967 [3] (.K [31] 7 (.A 7933 [3,5] (.K [3967] 1 (.A 8191 [] (.K [] 13 .U (.A 15868 [3,5] (.A 19423 [3] (.K [607] 5 (.A 38848 [3,5,7,17] (.A 63463 [3] (.K [7933] 3 (.A 126928 [3,5] (.A 131071 [] (.K [] 17 .U (.A 155383 [] (.K [19423] 3 .U (.A 253856 [3] (.A 507712 [3,7,13] (.A 524287 [] (.K [] 19 (.A 1048573 [3,5] (.K [524287] 1 (.A 2097148 [3,5] (.A 4194296 [3,7,11] (.A 8388592 [2,3,7,17] .T))) (.A 1048576 [3] (.A 2097152 [3,5,7] (.A 4194304 [3,5,11] .T))))) (.A 1015424 [3,5] (.A 2030848 [3,5] (.A 4061696 [3,7,11] .T)))))))))))) (.A 77696 [3] (.A 131071 [3,5] (.K [] 17 (.A 155383 [] (.K [19423] 3 (.A 310768 [3,5,11] (.A 524287 [3,13] (.K [] 19 (.A 1015423 [3] (.K [7933] 7 (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [3,5,89] (.A 4194271 [3,7] (.K [131071] 5 (.A 8123383 [3,5,17] (.K [1015423] 3 .T (.A 8388544 [7] .T))) (.A 4194296 [3] (.A 8123383 [3,5,17] (.K [1015423] 3 .T (.A 8388592 [3,7] .T))))))) (.A 2030848 [3,5,89] (.A 4061696 [3,7] (.A 4194271 [] (.K [131071] 5 (.A 8123383 [3,5,17] (.K [1015423] 3 .T (.A 8388544 [7] .T))) (.A 8123383 [3,5,17] (.K [1015423] 3 .T (.A 8123392 [] .T))))))))) (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [2,3,5,89] (.A 4194271 [3,5,7,11] (.K [131071] 5 (.A 8388544 [3,5,7,17] .T) (.A 4194296 [3] (.A 8388592 [3,5,7,17] .T))))) (.A 1048576 [3] (.A 2097152 [2,3,5,7,89] (.A 4194271 [3,5,11] (.K [131071] 5 .T (.A 4194304 [3,5] .T))))))))) (.A 621536 [3] (.A 1015423 [3] (.K [7933] 7 (.A 2030848 [3,5,13,89] (.A 4061696 [3,7] .T)) (.A 1243072 [3,13,89] (.A 2486144 [2,3,5,7] .T)))))))) (.A 262144 [3,5,11] (.A 524287 [3,13] (.K [] 19 (.A 1015423 [3,5] (.K [7933] 7 (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [3,5] .T) (.A 2030848 [3,5] .T))) (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [2,3,5] .T) (.A 1048576 [3] (.A 2097152 [2,3,5,7] .T)))))) (.A 524288 [] (.A 1015423 [3,5] (.K [7933] 7 .T (.A 1048576 [3,13] .T))))))))) (.A 155383 [] (.K [19423] 3 (.A 310768 [3,5] (.A 524287 [3,13] (.K [] 19 (.A 1015423 [3] (.K [7933] 7 .T (.A 1048573 [] (.K [524287] 1 .T (.A 1048576 [3] .T))))) (.A 621536 [3] .T)))) (.A 155392 [] (.A 310784 [3,5] (.A 524287 [3,13] (.K [] 19 .T (.A 621568 [5] .T))))))))))))) (.A 31736 [3,17] (.A 63463 [3,7] (.K [7933] 3 (.A 126928 [3,5] (.A 131071 [] (.K [] 17 (.A 262144 [2,3,11] .T) (.A 253856 [2,3] .T)))) (.A 63472 [] (.A 126944 [3,5] (.A 131071 [] (.K [] 17 (.A 262144 [2,3,5,11] .T) (.A 253888 [2,3,5] .T))))))))))))) (.A 7936 [] (.A 8191 [] (.K [] 13 (.A 16381 [3] (.K [8191] 1 (.A 19423 [3] (.K [607] 5 .U (.A 32764 [5,17,181] (.A 65528 [3,7] (.A 126943 [3,5] (.K [3967] 5 (.A 131071 [7] (.K [] 17 .U (.A 253888 [2,3,5] (.A 507776 [3,11,13] (.A 524287 [19] (.K [] 19 (.A 1048573 [3,211] (.K [524287] 1 (.A 2097148 [3,5,13,233] (.A 4194296 [2,3,5,7] .T)) (.A 1048576 [3] (.A 2097152 [3,5,7,13,233] (.A 4194304 [2,3,5] .T))))) (.A 1015552 [3,211] (.A 2031104 [3,5,13] .T)))))))) (.A 131056 [7] (.A 131071 [] (.K [] 17 (.A 262144 [2,3,11] (.A 524287 [3,5,11,13,19] (.K [] 19 (.A 1048573 [2,3,13] (.K [524287] 1 (.A 1769281 [3,5,13] (.K [223,3967] 1 (.A 3538564 [3,5,7,13,233] (.A 4194271 [3] (.K [131071] 5 .T (.A 7077128 [3,29] .T)))) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [2,3,5,7,233] (.A 4194271 [3] (.K [131071] 5 (.A 8388544 [3,5,7,17,29] .T) (.A 8124416 [3,5,7,17,29] .T)))) (.A 2097148 [3,5,233] (.A 4194271 [2,3,7] (.K [131071] 5 .T (.A 4194296 [3] .T)))))))) (.A 1048576 [3] (.A 1769281 [5,13] (.K [223,3967] 1 (.A 3538564 [3,7,13,233] .T) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [2,3,5,7,233] .T) (.A 2097152 [3,7,233] (.A 4194271 [2,3] (.K [131071] 5 .T (.A 4194304 [3,5] .T))))))))))) (.A 524288 [] (.A 1048576 [2,3,13] (.A 1769281 [5,13] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097152 [3,7,233] .T)))))))))) (.A 262112 [2,3] (.A 524224 [3,5,11,13,19] (.A 524287 [] (.K [] 19 (.A 1048573 [2,3] (.K [524287] 1 (.A 1769281 [3,5,13] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [5,233] .T))))) (.A 1048576 [3] .T))) (.A 1048448 [2,3] .T)))))))))))))) (.A 16384 [3] (.A 19423 [] (.K [607] 5 (.A 38848 [3,5,7,17] (.A 77696 [3,7] (.A 126943 [5] (.K [3967] 5 (.A 131071 [3] (.K [] 17 (.A 155383 [] (.K [19423] 3 (.A 262111 [3,5] (.K [8191] 5 .U (.A 310768 [3,5,11] (.A 524287 [3,13] (.K [] 19 (.A 1048447 [3,211] (.K [8191] 7 .U (.A 1048573 [13] (.K [524287] 1 .U (.A 1048576 [3] (.A 2097152 [2,3,5,7,89] (.A 4194271 [3,5,7] (.K [131071] 5 (.A 8388544 [3,5,7,17] (.A 16248703 [3,37,47] (.K [126943] 7 (.A 16777183 [3,1531] (.K [524287] 5 .U (.A 32497408 [3,5,7] (.A 33554167 [3] (.K [4194271] 3 (.A 67108336 [2,3,5,11,17,31] (.A 116916223 [2,3,5,23] (.K [223] 19 .U (.A 134216672 [3,2239] (.A 233803903 [3,7] (.K [223,8191] 7 (.A 467607808 [3,5,7,37] (.A 935215616 [3,5,233] (.A 1073733343 [3] (.K [33554167] 5 (.A 2079833983 [3,5,47] (.K [16248703] 7 .U (.A 2147466688 [5] (.A 2147483647 [3] (.K [] 31 .U (.A 4294933376 [3] (.A 5091590143 [3,59] (.K [155383] 15 .U (.A 8589866752 [5,17] (.A 17179733504 [3,7] (.A 34359467008 [3,5,7] (.A 68718934016 [3,31] (.A 137437868032 [2,3,5,7,20897] (.A 274875736064 [3,7,223] (.A 478830393343 [3,5] (.K [233803903] 11 (.A 957660786688 [3,5,7,11,3697] .T) (.A 549751472128 [5,3697] (.A 1099502944256 [3,7,11] .T)))))))))))))))))) (.A 1870431232 [3,5,47] (.A 2079833983 [] (.K [16248703] 7 (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [3,5,59,9241] (.A 5091590143 [] (.K [155383] 15 .U (.A 8589934592 [3,5,7] (.A 17179869184 [3,5,11,17] (.A 34359738368 [3,5,7,31] (.A 68719476736 [3,5,17,20897] (.A 137438953472 [2,3,5,7,223] (.A 274877906944 [3,5,7,13,79] (.A 478830393343 [3,5] (.K [233803903] 11 (.A 957660786688 [3,5,7,11] (.A 1915321573376 [3,5,7,47] (.A 3830643146752 [3,7,13367,1871621] (.A 4259499997183 [] (.K [2079833983] 11 (.A 8518999994368 [2,3,5,17] (.A 17037999988736 [3,5,7,11,431] (.A 34075999977472 [2,3,5,11,17,67] (.A 68151999954944 [3,7,13,61,67,103] (.A 136303999909888 [3,5,73523] (.A 166840907614207 [3,137,257,2351] (.K [155383,524287] 11 (.A 333681815228416 [3,5,19,23] (.A 667363630456832 [3,7,127] (.A 1334727260913664 [3,5,17,23] .T))) (.A 272607999819776 [3,5] (.A 281474439839743 [3,5] (.K [524287] 29 (.A 562948879679488 [2,3,5,7,19] (.A 1125897759358976 [3,7,17,19,23,127] .T)) (.A 545215999639552 [2,3,7,19] (.A 1090431999279104 [3,7,19,23,127,193] .T)))))))))))) (.A 7661286293504 [2,3,5,17] (.A 15322572587008 [3,5,7,11,431] (.A 30645145174016 [2,3,5,11,17,67] (.A 61290290348032 [3,7,13,61,67,103] .T))))))))) (.A 549755813888 [3,7] (.A 1099511627776 [3,5,7,11] (.A 2199023255552 [3,5,47,13367] (.A 4259499997183 [3,1392851] (.K [2079833983] 11 (.A 7661286293503 [2,3,5,17] (.K [233803903] 15 .T (.A 8518999994368 [5] .T))) (.A 4398046511104 [3,5,17] (.A 7661286293503 [2,3,5] (.K [233803903] 15 .T (.A 8796093022208 [3,431] .T)))))))))))))))))))) (.A 4159667968 [3,5] (.A 5091590143 [3,5,59] (.K [155383] 15 (.A 10183180288 [3,5,7] (.A 20366360576 [3,5,11,17] (.A 40732721152 [3,7,31,281] (.A 81465442304 [3,5,20897] .T)))) (.A 8319335936 [3,5] (.A 16638671872 [3,7,11] (.A 33277343744 [3,5,7,17] .T)))))))) (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [3,5,59,9241] (.A 5091590143 [] (.K [155383] 15 (.A 10183180288 [3,5,7] (.A 20366360576 [3,5,17] (.A 40732721152 [3,7,31,281] (.A 81465442304 [3,5,17,20897] .T)))) (.A 8589934592 [3,5,7] (.A 17179869184 [3,5,17] (.A 34359738368 [3,5,7,31] .T)))))) (.A 3740862464 [3] (.A 5091590143 [3,5,59] (.K [155383] 15 (.A 10183180288 [3,5,7] (.A 20366360576 [3,5,17] .T)) (.A 7481724928 [5] (.A 14963449856 [3,5,7] .T)))))))))))))) (.A 268433344 [3,5,7,13] (.A 536866688 [3,5,7,31,37] (.A 1073733343 [3,5,19,113,233] (.K [33554167] 5 (.A 1108813087 [3,5] (.K [223,155383] 5 (.A 2079833983 [] (.K [16248703] 7 (.A 2147483647 [3,5] (.K [] 31 (.A 4294967296 [2,3,5,7,59,9241,33601] (.A 8589934592 [3,7,17,1447] .T)) (.A 4159667968 [5,7] (.A 8319335936 [2,3,59,33601] .T)))) (.A 2147483647 [3,5] (.K [] 31 (.A 4294967296 [2,3,7,59,9241,33601] (.A 8589934592 [3,5,7,17,1447] .T)) (.A 2217626176 [7] (.A 4435252352 [2,3,59,33601] .T)))))) (.A 2079833983 [2,3,5,13] (.K [16248703] 7 (.A 2147483647 [3,5] (.K [] 31 (.A 4294967296 [2,3,5,13,59,107,9241,33601] (.A 5091590143 [3,19379] (.K [155383] 15 .T (.A 8589934592 [3,5,7,17,1447] .T)))) (.A 4159667968 [3,5,13,107] (.A 5091590143 [2,3,59,19379,33601] (.K [155383] 15 .T (.A 8319335936 [3,5] .T)))))) (.A 2147466688 [3,5] (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,13,59,107,9241,33601] .T) (.A 4294933376 [2,3,5,13,107,33601] .T)))))))) (.A 1073733376 [] (.A 1108813087 [3,5] (.K [223,155383] 5 (.A 2079833983 [] (.K [16248703] 7 (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,7,59,9241,33601] .T) (.A 4159667968 [5,7] .T))) (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,7,59,9241,33601] .T) (.A 2217626176 [7] (.A 4435252352 [2,3,5,59,33601] .T)))))) (.A 2079833983 [2,3,5,13] (.K [16248703] 7 (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,13,59,107,9241,33601] .T) (.A 4159667968 [3,5,13,107] .T))) (.A 2147466752 [3] (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,13,59,107,9241,33601] .T) (.A 4294933504 [2,3,5,13,107,33601] .T))))))))))))))))))) (.A 64994816 [2,3,5,31] (.A 116916223 [2,3,5,11,23] (.K [223] 19 (.A 233832448 [3,5,7,229,2239] (.A 467664896 [3,7,37] (.A 935329792 [3,5,7,17,233] .T))) (.A 129989632 [2239] (.A 233803903 [3,7,229] (.K [223,8191] 7 (.A 467607808 [3,5,7,37] .T) (.A 259979264 [3,13] (.A 519958528 [3,5,7,31,37] .T))))))))))))) (.A 16777088 [3,1531] (.A 16777183 [] (.K [524287] 5 (.A 33554167 [2,3,5,7] (.K [4194271] 3 (.A 67108336 [2,3,5,11,17,31,59] (.A 116916223 [3,5,23] (.K [223] 19 .U (.A 134216672 [3] (.A 233803903 [3,7,19,3041] (.K [223,8191] 7 (.A 259979263 [] (.K [126943] 11 .U (.A 467607808 [3,5,37] (.A 935215616 [3,5,233] (.A 1073733343 [5] (.K [33554167] 5 (.A 2147466688 [3,5,47] (.A 2147483647 [17] (.K [] 31 (.A 4159668223 [3] (.K [126943] 15 (.A 5091590143 [3,9241] (.K [155383] 15 (.A 10183180288 [3,5,7,17] (.A 20366360576 [3,5] .T)) (.A 8319336448 [5] (.A 16638672896 [3,5,7,17] .T)))) (.A 4294967296 [3,9241] (.A 5091590143 [] (.K [155383] 15 (.A 10183180288 [3,5,7,17] (.A 20366360576 [3,5] .T)) (.A 8589934592 [3,5,7,17] (.A 17179869184 [3,5] .T))))))) (.A 4159668223 [3] (.K [126943] 15 (.A 5091590143 [3] (.K [155383] 15 (.A 10183180288 [5,7,17] .T) (.A 8319336448 [5] .T))) (.A 4294933376 [3] (.A 5091590143 [3] (.K [155383] 15 (.A 10183180288 [3,5,7,17] .T) (.A 8589866752 [3,5,17] .T))))))))) (.A 1870431232 [3,5,47] (.A 2147483647 [3,17] (.K [] 31 (.A 4159668223 [3] (.K [126943] 15 (.A 5091590143 [3,5,9241] (.K [155383] 15 (.A 10183180288 [3,5,7] .T) (.A 8319336448 [5] .T))) (.A 4294967296 [3,5,9241] (.A 5091590143 [] (.K [155383] 15 (.A 10183180288 [3,5,7] .T) (.A 8589934592 [3,5,7] .T)))))) (.A 3740862464 [3] (.A 4159668223 [] (.K [126943] 15 (.A 5091590143 [3,5] (.K [155383] 15 .T (.A 8319336448 [5] .T))) (.A 5091590143 [3,5] (.K [155383] 15 .T (.A 7481724928 [5] .T))))))))))))))) (.A 259979263 [3] (.K [126943] 11 (.A 519958528 [3,5,7,31,37] (.A 1039917056 [3,5,233] (.A 1073733343 [19] (.K [33554167] 5 (.A 1108813087 [3] (.K [223,155383] 5 (.A 2147483647 [3,5,17,4021] (.K [] 31 (.A 4294967296 [3,7,9241,33601] (.A 8589934592 [3,5,7,17] (.A 17179869184 [3,5,7] .T))) (.A 2217626176 [7] (.A 4435252352 [3,33601] (.A 8870504704 [3,5,7,17] .T))))) (.A 2147466688 [2,3,5,13,4021] (.A 2147483647 [17] (.K [] 31 (.A 4294967296 [2,3,5,13,9241,33601] (.A 5091590143 [3,19379] (.K [155383] 15 (.A 10183180288 [3,5,7,17] .T) (.A 8589934592 [3,5,7,17] .T)))) (.A 4294933376 [2,3,5,13,33601] (.A 5091590143 [3,19379] (.K [155383] 15 (.A 10183180288 [3,5,7,17] .T) (.A 8589866752 [3,5,7,17] .T))))))))) (.A 1108813087 [3] (.K [223,155383] 5 (.A 2147483647 [3,17,4021] (.K [] 31 (.A 4294967296 [3,5,7,9241,33601] (.A 8589934592 [3,5,7] .T)) (.A 2217626176 [7] (.A 4435252352 [3,5,33601] (.A 8870504704 [3,5,7] .T))))) (.A 2079834112 [2,3,5,13,4021] (.A 2147483647 [3,17] (.K [] 31 (.A 4294967296 [2,3,5,13,9241,33601] (.A 5091590143 [3,19379] (.K [155383] 15 (.A 10183180288 [2,3,5,7] .T) (.A 8589934592 [2,3,5,7] .T)))) (.A 4159668224 [2,3,5,13] (.A 5091590143 [3,5,19379,33601] (.K [155383] 15 .T (.A 8319336448 [2,3,5,7] .T))))))))))))) (.A 268433344 [5,7] (.A 536866688 [3,5,31,37] (.A 1073733343 [2,3,5,7,19,233] (.K [33554167] 5 (.A 1108813087 [3] (.K [223,155383] 5 (.A 2147483647 [3,5,17] (.K [] 31 (.A 4159668223 [3,7] (.K [126943] 15 .T (.A 4294967296 [3,9241,33601] .T))) (.A 2217626176 [7] (.A 4159668223 [3] (.K [126943] 15 .T (.A 4435252352 [3,33601] .T)))))) (.A 2147466688 [2,3,5,13] (.A 2147483647 [17] (.K [] 31 (.A 4159668223 [2,3,5,13,197] (.K [126943] 15 .T (.A 4294967296 [3,9241,33601] .T))) (.A 4159668223 [2,3,5,13,197] (.K [126943] 15 .T (.A 4294933376 [3,33601] .T)))))))) (.A 1073733376 [] (.A 1108813087 [3] (.K [223,155383] 5 (.A 2147483647 [3,5,17] (.K [] 31 (.A 4159668223 [3,7] (.K [126943] 15 .T (.A 4294967296 [3,5,9241,33601] .T))) (.A 2217626176 [7] .T))) (.A 2147466752 [2,3,5,13] (.A 2147483647 [17] (.K [] 31 (.A 4159668223 [2,3,5,13,197] (.K [126943] 15 .T (.A 4294967296 [3,5,9241,33601] .T))) (.A 4159668223 [2,3,5,13,197] (.K [126943] 15 .T (.A 4294933504 [5,33601] .T))))))))))))))))))))) (.A 33554368 [5] (.A 67108736 [2,3,5,11,31,59] (.A 116916223 [3,5,23] (.K [223] 19 (.A 233832448 [3,5,7,19,229] (.A 259979263 [] (.K [126943] 11 (.A 519958528 [3,5,7,37] (.A 1039917056 [3,5,7,17,233] .T)) (.A 467664896 [3,7,37] (.A 935329792 [3,5,7,17,233] .T))))) (.A 134217472 [3,19,229] (.A 233803903 [3,7,3041] (.K [223,8191] 7 (.A 259979263 [] (.K [126943] 11 (.A 519958528 [3,5,37] .T) (.A 467607808 [3,5,37] .T))) (.A 259979263 [3] (.K [126943] 11 (.A 519958528 [3,5,7,31,37] .T) (.A 268434944 [3,7] (.A 536869888 [3,5,7,31,37] .T))))))))))))) (.A 33554167 [2,3,5,7] (.K [4194271] 3 (.A 67108336 [2,3,5,11,17,31,59] (.A 116916223 [2,3,5,23] (.K [223] 19 (.A 233832448 [3,5,7] (.A 259979263 [] (.K [126943] 11 (.A 519958528 [3,5,7,37] .T) (.A 467664896 [3,5,7,37] .T)))) (.A 134216672 [3] (.A 233803903 [3,7,3041] (.K [223,8191] 7 .T (.A 259979263 [3,13] (.K [126943] 11 .T (.A 268433344 [5,7] .T))))))))) (.A 33554176 [] (.A 67108352 [2,3,5,11,31,59] (.A 116916223 [2,3,5,23] (.K [223] 19 (.A 233832448 [3,5,7,229] .T) (.A 134216704 [3,229] (.A 233803903 [3,7,3041] (.K [223,8191] 7 .T (.A 259979263 [3,13] (.K [126943] 11 .T (.A 268433408 [3,7] .T)))))))))))))))))) (.A 4194304 [3,5] (.A 8388608 [3,5,17,47] (.A 16248703 [3,37] (.K [126943] 7 (.A 16777183 [71,1531] (.K [524287] 5 (.A 33554368 [2,3,5,7] (.A 67108351 [2,3,5,11,31] (.K [131071] 9 (.A 116916223 [3,5,23] (.K [223] 19 .T (.A 134216704 [3,31,2239] .T))) (.A 67108736 [3] (.A 116916223 [3,5,23] (.K [223] 19 .T (.A 134217472 [3,19,2239] .T))))))) (.A 32497408 [2,3,5,7] (.A 64994816 [2,3,5,31] .T)))) (.A 16777183 [71,1531] (.K [524287] 5 (.A 33554368 [2,3,5,7] (.A 67108351 [2,3,5,11,31,59] (.K [131071] 9 .T (.A 67108736 [3] .T)))) (.A 16777216 [3] (.A 33554432 [2,3,5,7,31] (.A 67108351 [2,3,5,11,59] (.K [131071] 9 .T (.A 67108864 [3,5] .T))))))))))))))))))) (.A 621536 [3] (.A 1048447 [3,211] (.K [8191] 7 (.A 2096893 [3,5,13,89] (.K [1048447] 1 (.A 4193788 [3,5,7] (.A 4194271 [] (.K [131071] 5 (.A 8388544 [3,5,7,17] (.A 16248703 [3,47] (.K [126943] 7 (.A 32497408 [3,5,7] .T) (.A 16777088 [3,7] (.A 33554167 [2,3,5,7] (.K [4194271] 3 .T (.A 33554176 [] .T))))))) (.A 8387576 [3,5,17] (.A 16248703 [3,47] (.K [126943] 7 (.A 32497408 [2,3,5,7,71] .T) (.A 16775152 [7] (.A 33550304 [2,3,5,7,71] .T)))))))) (.A 2096896 [] (.A 4193792 [3,5,7] (.A 4194271 [] (.K [131071] 5 (.A 8388544 [3,5,7,17] (.A 16248703 [3,47] (.K [126943] 7 .T (.A 16777088 [3] .T)))) (.A 8387584 [3,5,17] (.A 16248703 [3,47] (.K [126943] 7 .T (.A 16775168 [3] .T)))))))))) (.A 1243072 [3,13,89] (.A 2486144 [2,3,5,7] (.A 4194271 [3,5,7] (.K [131071] 5 (.A 8388544 [3,5,7,17] .T) (.A 4972288 [3,5] (.A 9944576 [3,17,47] .T)))))))))))))) (.A 262111 [3,5] (.K [8191] 5 (.A 524221 [3,11,13] (.K [262111] 1 (.A 524287 [3] (.K [] 19 (.A 1048573 [3,5,13,17,211] (.K [524287] 1 (.A 2097148 [3,5] (.A 4194271 [3,5,7,11,41] (.K [131071] 5 .U (.A 4194296 [3] (.A 8388592 [2,3,7,17] (.A 8662657 [47] (.K [223,19423] 1 .U (.A 16248703 [3,5] (.K [126943] 7 (.A 32497408 [2,3,5,71,1447] (.A 64994816 [3,5,31,97,2693] (.A 67108351 [29] (.K [131071] 9 (.A 116916223 [2,3] (.K [223] 19 (.A 233832448 [3,5,7,13,31,2239] (.A 467664896 [3,17] (.A 536866807 [3,5] (.K [67108351] 3 (.A 636452863 [5,233] (.K [19423] 15 (.A 1272905728 [3,5,17,29,43] (.A 2079833983 [3] (.K [16248703] 7 (.A 2147477503 [3] (.K [1048573] 11 (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294955008 [3,5,37] .T))) (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4159667968 [3,5] .T))))) (.A 2147477503 [3] (.K [1048573] 11 (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294955008 [3,5,37] .T))) (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 2545811456 [3] .T)))))))) (.A 1073733616 [3,17,29,43] (.A 2079833983 [3] (.K [16248703] 7 (.A 2147477503 [3] (.K [1048573] 11 (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294955008 [5,37] .T))) (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4159667968 [5] .T))))) (.A 2147467232 [3] (.A 2147477503 [] (.K [1048573] 11 (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294955008 [3,5,37] .T))) (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294934464 [3,5,37] .T))))))))))) (.A 636452863 [5,233] (.K [19423] 15 (.A 1272905728 [3,5,17,43] (.A 2079833983 [3] (.K [16248703] 7 .T (.A 2147477503 [3,7] (.K [1048573] 11 .T (.A 2147483647 [] (.K [] 31 .T (.A 2545811456 [3] .T)))))))) (.A 935329792 [17] (.A 1870659584 [3,43] .T)))))))) (.A 134216704 [3,31,2239] (.A 268433408 [2,3,5,7,13,17] (.A 536866807 [3,5,17] (.K [67108351] 3 (.A 554410111 [5,233] (.K [223,19423] 7 (.A 1108820224 [3,19,29,43] .T) (.A 636452863 [] (.K [19423] 15 (.A 1272905728 [3,5,13,29,43] .T) (.A 1073733616 [3,13,29,43] .T))))) (.A 536866816 [] (.A 554410111 [5,233] (.K [223,19423] 7 (.A 1108820224 [3,19,43] .T) (.A 636452863 [] (.K [19423] 15 (.A 1272905728 [3,5,13,43] .T) (.A 1073733632 [3,13,43] .T)))))))))))) (.A 116916223 [2,3] (.K [223] 19 (.A 233832448 [3,5,7,13,2239] (.A 467664896 [3,11,17] (.A 636452863 [3,5,233] (.K [19423] 15 .T (.A 935329792 [17] .T))))) (.A 129989632 [2239] (.A 259979264 [2,3,5,7,11,13] (.A 519958528 [3,5,11,17] .T))))))))) (.A 16777184 [3,71,1447] (.A 33554368 [2,3,5] (.A 67108351 [3,5,29,31,59,97,2693] (.K [131071] 9 (.A 116916223 [2,3] (.K [223] 19 (.A 233832448 [3,5,7,13,31] .T) (.A 134216704 [3,31] (.A 259979263 [2,3,5,7,13,3041] (.K [126943] 11 .T (.A 268433408 [3,17] .T)))))) (.A 67108736 [3] (.A 116916223 [2,3] (.K [223] 19 (.A 233832448 [3,5,7,13] .T) (.A 134217472 [3,13] (.A 259979263 [2,3,5,7,11,3041] (.K [126943] 11 .T (.A 268434944 [3,11,17] .T)))))))))))))))))))) (.A 1048576 [3] (.A 2097152 [3,5,7] (.A 4194271 [3,5,11,41] (.K [131071] 5 (.A 8388544 [2,3,5,7,17] (.A 8662657 [3,47] (.K [223,19423] 1 (.A 16248703 [] (.K [126943] 7 (.A 16777183 [3,1447] (.K [524287] 5 (.A 17325313 [3] (.K [8662657] 1 (.A 33554167 [3,5] (.K [4194271] 3 .T (.A 34650628 [5,31] .T))) (.A 33554167 [3,5] (.K [4194271] 3 .T (.A 33554368 [5] .T))))) (.A 17325313 [3] (.K [8662657] 1 (.A 33554167 [3,5] (.K [4194271] 3 .T (.A 34650628 [3,5,31] .T))) (.A 32497408 [5] .T))))) (.A 16777183 [3,1447] (.K [524287] 5 (.A 17325313 [3] (.K [8662657] 1 (.A 33554167 [3] (.K [4194271] 3 .T (.A 34650628 [5,31] .T))) (.A 33554167 [3] (.K [4194271] 3 .T (.A 33554368 [5] .T))))) (.A 17325313 [3] (.K [8662657] 1 (.A 33554167 [3] (.K [4194271] 3 .T (.A 34650628 [3,5,31] .T))) (.A 17325316 [] (.A 33554167 [3] (.K [4194271] 3 .T (.A 34650632 [3,31] .T)))))))))) (.A 16248703 [3,5] (.K [126943] 7 (.A 16777183 [3,1447] (.K [524287] 5 (.A 33554167 [3,5] (.K [4194271] 3 .T (.A 33554368 [5] .T))) (.A 32497408 [3,5] .T))) (.A 16777088 [3,1447] (.A 16777183 [] (.K [524287] 5 (.A 33554167 [2,3,5] (.K [4194271] 3 .T (.A 33554368 [5] .T))) (.A 33554167 [2,3,5] (.K [4194271] 3 .T (.A 33554176 [] .T))))))))))) (.A 4194304 [3,5] (.A 8388608 [2,3,17,47] (.A 8662657 [] (.K [223,19423] 1 (.A 16248703 [] (.K [126943] 7 .T (.A 16777183 [71,1447] (.K [524287] 5 .T (.A 17325313 [3] (.K [8662657] 1 .T (.A 17325316 [] .T))))))) (.A 16248703 [3,5] (.K [126943] 7 .T (.A 16777183 [71,1447] (.K [524287] 5 .T (.A 16777216 [3] .T))))))))))))))) (.A 1048444 [3,5,17,211] (.A 2096888 [3,5,13] (.A 4193776 [3,5,7,11,41] (.A 4194271 [] (.K [131071] 5 (.A 8388544 [2,3,7,17] .T) (.A 8387552 [2,3,17] .T)))))))) (.A 524224 [] (.A 524287 [3] (.K [] 19 (.A 1048573 [3,5,13,211] (.K [524287] 1 (.A 2097148 [3,5,13] (.A 4194271 [3,5,7,11] (.K [131071] 5 (.A 8388544 [2,3,7,17,137] (.A 8662657 [7,47] (.K [223,19423] 1 .T (.A 16248703 [3,5] (.K [126943] 7 .T (.A 16777088 [3] .T)))))) (.A 4194296 [3] (.A 8388592 [2,3,7,17,137] .T))))) (.A 1048576 [3] (.A 2097152 [3,5,7,13] (.A 4194271 [3,5,11] (.K [131071] 5 (.A 8388544 [2,3,5,7,17,137] .T) (.A 4194304 [3,5] (.A 8388608 [2,3,17,47,137] .T)))))))) (.A 1048448 [3,5,211] (.A 2096896 [3,5,13] (.A 4193792 [3,5,7,11] .T)))))))) (.A 262144 [3,11] (.A 524287 [3,13] (.K [] 19 (.A 1048447 [3,5,211] (.K [8191] 7 (.A 1048573 [13] (.K [524287] 1 (.A 2096893 [3,5] (.K [1048447] 1 (.A 4193788 [3,5,7,11] .T) (.A 2097148 [3,5] (.A 4194271 [3,5,7,11] (.K [131071] 5 .T (.A 4194296 [3] .T)))))) (.A 2096893 [3,5] (.K [1048447] 1 (.A 4193788 [3,5,7,11] .T) (.A 2096896 [] (.A 4193792 [3,5,7,11] .T)))))) (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [2,3,5] (.A 4194271 [3,5,7,11] (.K [131071] 5 .T (.A 4194296 [3] .T)))) (.A 1048576 [3] (.A 2097152 [2,3,5,7] .T)))))) (.A 524288 [] (.A 1048447 [3,5,211] (.K [8191] 7 (.A 2096893 [3,5,13] (.K [1048447] 1 .T (.A 2096896 [] .T))) (.A 1048576 [3,13] (.A 2097152 [2,3,5,7] .T)))))))))))) (.A 155383 [] (.K [19423] 3 (.A 262111 [3,5] (.K [8191] 5 (.A 524221 [3,5,13] (.K [262111] 1 (.A 524287 [] (.K [] 19 (.A 1048573 [3,17,211] (.K [524287] 1 (.A 2097148 [3,5,89] (.A 4194296 [3,5,7,41] (.A 8388592 [3,5,7,17] (.A 16248703 [3,47] (.K [126943] 7 .T (.A 16777184 [3,1447] .T)))))) (.A 1048576 [3] (.A 2097152 [3,5,7,89] (.A 4194304 [3,5,41] (.A 8388608 [3,5,17,47] .T)))))) (.A 1048444 [3,17,211] (.A 2096888 [3,5,89] (.A 4193776 [3,5,7,41] .T))))) (.A 524224 [] (.A 524287 [] (.K [] 19 (.A 1048573 [3,211] (.K [524287] 1 (.A 2097148 [3,5,13,89] (.A 4194296 [3,5,7] (.A 8388592 [3,5,7,17,137] .T))) (.A 1048576 [3] (.A 2097152 [3,5,7,13,89] (.A 4194304 [3,5] .T))))) (.A 1048448 [3,211] (.A 2096896 [3,5,13,89] .T))))))) (.A 310768 [3,5] (.A 524287 [3,13] (.K [] 19 (.A 1048447 [3,211] (.K [8191] 7 (.A 1048573 [] (.K [524287] 1 (.A 2096893 [3,5,89] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 2097148 [5] (.A 4194296 [3,5,7] .T)))) (.A 2096893 [3,5,89] (.K [1048447] 1 .T (.A 2096896 [] .T))))) (.A 1048573 [] (.K [524287] 1 (.A 2097148 [2,3,5,89] .T) (.A 1048576 [3] (.A 2097152 [2,3,5,7,89] .T)))))) (.A 621536 [3] (.A 1048447 [3,211] (.K [8191] 7 (.A 2096893 [3,5,89] (.K [1048447] 1 .T (.A 2096896 [] .T))) (.A 1243072 [3,89] .T))))))))) (.A 253888 [3,5] (.A 262111 [] (.K [8191] 5 (.A 524221 [3,13] (.K [262111] 1 (.A 524287 [] (.K [] 19 (.A 1048573 [3,5,17,211] (.K [524287] 1 (.A 2097148 [3,5] .T) (.A 1048576 [3] (.A 2097152 [3,5,7] .T)))) (.A 1048444 [3,5,17,211] (.A 2096888 [3,5] .T)))) (.A 524224 [] (.A 524287 [] (.K [] 19 (.A 1048573 [3,5,211] (.K [524287] 1 (.A 2097148 [3,5,13] .T) (.A 1048576 [3] (.A 2097152 [3,5,7,13] .T)))) (.A 1048448 [3,5,211] .T)))))) (.A 507776 [3,13] (.A 524287 [3] (.K [] 19 (.A 1048447 [3,5,211] (.K [8191] 7 .T (.A 1048573 [] (.K [524287] 1 .T (.A 1048576 [3] .T))))) (.A 1015552 [3,5,211] .T))))))))))) (.A 131071 [3] (.K [] 17 (.A 155383 [] (.K [19423] 3 (.A 262111 [3] (.K [8191] 5 (.A 524221 [3,5,11,13] (.K [262111] 1 (.A 524287 [3] (.K [] 19 (.A 1048573 [2,3,13,17] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 (.A 3538564 [3,5,7,13] (.A 4194271 [41] (.K [131071] 5 (.A 8388544 [3,5,7] (.A 14154247 [3,7,47] (.K [1769281] 3 (.A 28308493 [3,7,1447] (.K [14154247] 1 .T (.A 28308496 [] .T))) (.A 16777088 [3,1447] (.A 33554167 [3,7] (.K [4194271] 3 .T (.A 33554176 [] .T))))))) (.A 7077128 [3,5] (.A 14154247 [3,7,47] (.K [1769281] 3 .T (.A 14154256 [] .T))))))) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7] (.A 4194271 [41] (.K [131071] 5 (.A 8388544 [3,5,7,17] (.A 16248823 [3,7,47] (.K [2031103] 3 (.A 32497648 [3,5,7,1447] .T) (.A 16777088 [3,1447] (.A 33554167 [3,5,7] (.K [4194271] 3 .T (.A 33554176 [] .T))))))) (.A 8124416 [3,5,17] (.A 16248823 [3,7,47] (.K [2031103] 3 .T (.A 16248832 [] .T))))))) (.A 2097148 [3,5] (.A 4194271 [3,7,41] (.K [131071] 5 (.A 7077127 [3,5] (.K [223,3967] 3 (.A 14154256 [3,7,47,197] .T) (.A 8388544 [3,5,7,17] (.A 16777088 [3,7,47,1447] .T)))) (.A 4194296 [3] (.A 7077127 [3,5] (.K [223,3967] 3 (.A 14154256 [3,7,47,197] .T) (.A 8388592 [3,5,7,17] (.A 16777184 [3,47,71,1447] .T)))))))))))) (.A 1048576 [3] (.A 1769281 [89] (.K [223,3967] 1 (.A 3538564 [3,7,13] (.A 4194271 [41] (.K [131071] 5 (.A 8388544 [3,5,7] .T) (.A 7077128 [3,5] .T)))) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7] (.A 4194271 [41] (.K [131071] 5 (.A 8388544 [3,5,7,17] (.A 16248823 [3,47] (.K [2031103] 3 .T (.A 16777088 [3,1447] .T)))) (.A 8124416 [3,5,17] .T)))) (.A 2097152 [3,7] (.A 4194271 [3,41] (.K [131071] 5 (.A 7077127 [3,5] (.K [223,3967] 3 .T (.A 8388544 [3,5,7,17] .T))) (.A 4194304 [3,5] (.A 7077127 [5] (.K [223,3967] 3 .T (.A 8388608 [3,5,17,47] .T)))))))))))))) (.A 1048444 [2,3,17] (.A 1769281 [3,13,89] (.K [223,3967] 1 (.A 3538564 [3,7,13] .T) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7] .T) (.A 2096888 [3] (.A 4193776 [3,7,41] .T))))))))) (.A 524224 [] (.A 524287 [3] (.K [] 19 (.A 1048573 [2,3,13] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 (.A 3538564 [3,5,7,13] (.A 4194271 [3] (.K [131071] 5 (.A 8388544 [3,5,7,137] .T) (.A 7077128 [3,5] .T)))) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7,13] (.A 4194271 [3] (.K [131071] 5 (.A 8388544 [3,5,7,17,137] .T) (.A 8124416 [3,5,17] .T)))) (.A 2097148 [3,5,13] (.A 4194271 [3,7] (.K [131071] 5 (.A 7077127 [3,5] (.K [223,3967] 3 .T (.A 8388544 [5,7,17,137] .T))) (.A 4194296 [3] (.A 7077127 [3,5] (.K [223,3967] 3 .T (.A 8388592 [3,5,7,17,137] .T))))))))))) (.A 1048576 [3] (.A 1769281 [89] (.K [223,3967] 1 (.A 3538564 [3,7,13] .T) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7,13] (.A 4194271 [3] (.K [131071] 5 .T (.A 8124416 [3,5,17] .T)))) (.A 2097152 [3,7,13] (.A 4194271 [3] (.K [131071] 5 .T (.A 4194304 [3,5] .T))))))))))) (.A 1048448 [2,3] (.A 1769281 [3,13,89] (.K [223,3967] 1 (.A 3538564 [3,7,13] .T) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7,13] .T) (.A 2096896 [13] (.A 4193792 [3,7] .T)))))))))))) (.A 310768 [3,5,11] (.A 524287 [3,5,13] (.K [] 19 (.A 1048447 [2,3] (.K [8191] 7 (.A 1048573 [13] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7,13] .T) (.A 3538564 [3,5,7,13] .T))) (.A 2031103 [5] (.K [3967] 9 (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 4062208 [3,5,7] .T))) (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 2097148 [3,5] (.A 4194271 [3,7] (.K [131071] 5 .T (.A 4194296 [3] .T)))))))))) (.A 1769281 [3,89] (.K [223,3967] 1 (.A 2096893 [] (.K [1048447] 1 .T (.A 3538564 [3,7,13] .T))) (.A 2031103 [5] (.K [3967] 9 (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 4062208 [3,5,7] .T))) (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 2096896 [] (.A 4193792 [3,7] .T)))))))))) (.A 1048573 [13] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 (.A 3538564 [3,5,7,13] .T) (.A 2031103 [2,5] (.K [3967] 9 (.A 4062208 [3,5,7] .T) (.A 2097148 [3,5] (.A 4194271 [3,5,7] (.K [131071] 5 .T (.A 4194296 [3] .T)))))))) (.A 1048576 [3] (.A 1769281 [89] (.K [223,3967] 1 .T (.A 2031103 [2,5] (.K [3967] 9 .T (.A 2097152 [3,7] .T)))))))))) (.A 621536 [3] (.A 1048447 [2,3] (.K [8191] 7 (.A 1769281 [3,13,89] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096893 [] (.K [1048447] 1 .T (.A 2096896 [] .T))))))) (.A 1243072 [3,13,89] .T))))))))) (.A 262111 [3] (.K [8191] 5 (.A 524221 [3,5,11,13] (.K [262111] 1 (.A 524287 [3] (.K [] 19 (.A 1048573 [2,3,5,13,17] (.K [524287] 1 (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [3,5] .T))))) (.A 1048576 [3] (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097152 [3,7] .T)))))))) (.A 1048444 [2,3,5,17] (.A 1769281 [3,13] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096888 [3] .T)))))))) (.A 524224 [] (.A 524287 [3] (.K [] 19 (.A 1048573 [2,3,5,13] (.K [524287] 1 (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [3,5,13] .T))))) (.A 1048576 [3] (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097152 [3,7,13] .T)))))))) (.A 1048448 [2,3,5] (.A 1769281 [3,13] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096896 [13] .T))))))))))) (.A 262144 [3,11] (.A 524287 [3,5,13] (.K [] 19 (.A 1048447 [2,3,5] (.K [8191] 7 (.A 1048573 [13] (.K [524287] 1 (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096893 [] (.K [1048447] 1 .T (.A 2097148 [3,5] .T))))))) (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096893 [] (.K [1048447] 1 .T (.A 2096896 [] .T))))))))) (.A 1048573 [13] (.K [524287] 1 (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [2,5] (.K [3967] 9 .T (.A 2097148 [3,5] .T))))) (.A 1048576 [3] .T))))) (.A 524288 [] (.A 1048447 [2,3,5] (.K [8191] 7 .T (.A 1048576 [3,13] .T))))))))))) (.A 155383 [] (.K [19423] 3 (.A 262111 [3] (.K [8191] 5 (.A 524221 [3,5,13] (.K [262111] 1 (.A 524287 [] (.K [] 19 (.A 1048573 [2,3,17] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [3,5] .T))))) (.A 1048576 [3] (.A 1769281 [89] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097152 [3,7] .T)))))))) (.A 1048444 [2,3,17] .T))) (.A 524224 [] (.A 524287 [] (.K [] 19 (.A 1048573 [2,3] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [5,13] .T))))) (.A 1048576 [3] .T))) (.A 1048448 [2,3] .T)))))) (.A 310768 [3,5] (.A 524287 [3,5,13] (.K [] 19 (.A 1048447 [2,3] (.K [8191] 7 .T (.A 1048573 [] (.K [524287] 1 .T (.A 1048576 [3] .T))))) (.A 621536 [3] .T)))))) (.A 155392 [] (.A 262111 [3] (.K [8191] 5 (.A 524221 [3,5,13] (.K [262111] 1 (.A 524287 [] (.K [] 19 (.A 1048573 [2,3,5,17] (.K [524287] 1 .T (.A 1048576 [3] .T))) (.A 1048444 [2,3,5,17] .T))) (.A 524224 [] (.A 524287 [] (.K [] 19 (.A 1048573 [2,3,5] (.K [524287] 1 .T (.A 1048576 [3] .T))) (.A 1048448 [2,3,5] .T)))))) (.A 310784 [3] (.A 524287 [3,5,13] (.K [] 19 .T (.A 621568 [5] .T))))))))))))))) (.A 32768 [3,5,7,17] (.A 65536 [3,7] (.A 126943 [5] (.K [3967] 5 (.A 131071 [3] (.K [] 17 (.A 262111 [2,3,5] (.K [8191] 5 .T (.A 262144 [3,11] .T))) (.A 253888 [2,3,5] .T))) (.A 131071 [3] (.K [] 17 (.A 262111 [2,3] (.K [8191] 5 .T (.A 262144 [3,11] .T))) (.A 131072 [] (.A 262111 [2,3] (.K [8191] 5 .T (.A 262144 [3] .T))))))))))))))) (.A 15872 [3] (.A 19423 [3] (.K [607] 5 (.A 38848 [5,7,17] (.A 77696 [3] .T)) (.A 31744 [5,17] (.A 63488 [3,7] .T)))))))))) (.A 4864 [3,5] (.A 8191 [2,3,5] (.K [] 13 (.A 16381 [3,5,59] (.K [8191] 1 (.A 19423 [2,3] (.K [607] 5 (.A 38848 [3,5,7,17,181] (.A 63487 [3,29] (.K [31] 11 .T (.A 77696 [3] .T)))) (.A 32764 [3,17,181] (.A 37633 [7] (.K [31,607] 1 .T (.A 63487 [3,29] (.K [31] 11 .T (.A 65528 [3] .T)))))))) (.A 16384 [3] (.A 19423 [2] (.K [607] 5 (.A 38848 [3,5,7,17] .T) (.A 32768 [3,7,17] .T)))))) (.A 9728 [3] (.A 19423 [2,3,5,59] (.K [607] 5 .T (.A 19456 [] .T))))))))))))))))) (.A 896 [3] (.A 991 [] (.K [31] 5 (.A 1783 [3] (.K [223] 3 (.A 3568 [5,7,11,23] (.A 7136 [3] (.A 7927 [] (.K [991] 3 (.A 8191 [] (.K [] 13 (.A 16381 [17,71,83] (.K [8191] 1 (.A 32764 [3,181] (.A 65528 [2,3,5,7,167] .T)) (.A 16384 [3] (.A 32768 [3,7] (.A 65536 [2,3,5,7,167] .T))))) (.A 15856 [17,71,83] (.A 31712 [3] .T)))) (.A 8191 [] (.K [] 13 (.A 16381 [3,17,71] (.K [8191] 1 (.A 32764 [2,3,19,181] (.A 37657 [2,7] (.K [19,991] 1 .T (.A 65528 [3,5,167] .T)))) (.A 16384 [3] (.A 32768 [2,3,7,19] .T)))) (.A 14272 [17,71] (.A 28544 [2,3] .T)))))))) (.A 1984 [7] (.A 3968 [3,11,23] (.A 7927 [2,3,5] (.K [991] 3 (.A 8191 [] (.K [] 13 (.A 16381 [3,37,71,83] (.K [8191] 1 .T (.A 16384 [3] .T))) (.A 15856 [3,37,71,83] .T))) (.A 7936 [] (.A 8191 [] (.K [] 13 (.A 16381 [3,37,71] (.K [8191] 1 .T (.A 16384 [3] .T))) (.A 15872 [3,37,71] .T)))))))))) (.A 1783 [3,11] (.K [223] 3 (.A 3568 [3,5,11,23] (.A 3967 [] (.K [31] 7 (.A 7933 [3] (.K [3967] 1 .T (.A 7936 [] .T))) (.A 7136 [3,7] .T)))) (.A 1792 [] (.A 3584 [3,11,23] (.A 3967 [] (.K [31] 7 (.A 7933 [2,3,5] (.K [3967] 1 .T (.A 7936 [] .T))) (.A 7168 [2,3,5,7] .T))))))))))))) (.A 256 [3,13] (.A 433 [3,5] (.K [7,31] 1 (.A 607 [7] (.K [19] 5 (.A 1213 [3,5] (.K [607] 1 (.A 2428 [3,5,23] (.A 3463 [] (.K [433] 3 (.A 6928 [3,5] .T) (.A 4856 [3] .T)))) (.A 1216 [] (.A 2432 [3,23] (.A 3463 [] (.K [433] 3 .T (.A 4864 [3,5] .T))))))) (.A 868 [5] (.A 1736 [3] .T)))) (.A 512 [3,7] (.A 607 [2,3] (.K [19] 5 (.A 991 [3,5] (.K [31] 5 (.A 1213 [3] (.K [607] 1 (.A 2428 [3,5,7,23] (.A 3583 [] (.K [7] 9 .T (.A 4856 [3] .T)))) (.A 1984 [3,7] (.A 3583 [3,23] (.K [7] 9 .T (.A 3968 [3] .T)))))) (.A 1213 [3] (.K [607] 1 (.A 2428 [3,5,23] .T) (.A 1216 [] (.A 2432 [3,5,23] .T)))))) (.A 991 [3,5] (.K [31] 5 (.A 1063 [3] (.K [7,19] 3 .T (.A 1984 [3,7] .T))) (.A 1024 [3] (.A 1063 [] (.K [7,19] 3 .T (.A 2048 [3,5,11,23] .T)))))))))))))))))))))))) (.A 37 [] (.K [19] 1 (.A 73 [3,5] (.K [37] 1 .U (.A 76 [] (.A 127 [3] (.K [] 7 (.A 223 [3] (.K [7] 5 .U (.A 256 [3,11] (.A 512 [2,3,5,7] (.A 1024 [2,3,5,11] (.A 1777 [3,7] (.K [7,127] 1 (.A 3556 [3,11,23] .T) (.A 2048 [3,23] (.A 3583 [3,19] (.K [7] 9 .T (.A 4096 [3,17] .T))))))))))) (.A 152 [3] (.A 223 [] (.K [7] 5 (.A 448 [3,5] (.A 896 [3,7] (.A 1783 [3,7] (.K [223] 3 .T (.A 1792 [] .T))))) (.A 304 [2,3,5] (.A 608 [3,7,11] .T)))))))))) (.A 40 [] (.A 80 [3,5] (.A 127 [3] (.K [] 7 (.A 151 [2] (.K [19] 3 (.A 223 [] (.K [7] 5 (.A 448 [3,5,7,11] (.A 896 [3,7] .T)) (.A 304 [3,7,11] (.A 608 [3,7] .T)))) (.A 223 [] (.K [7] 5 (.A 448 [3,5,11] .T) (.A 256 [3,11] (.A 512 [3,5,7] .T)))))) (.A 151 [2] (.K [19] 3 (.A 223 [] (.K [7] 5 .T (.A 304 [3,7] .T))) (.A 160 [] (.A 223 [] (.K [7] 5 .T (.A 320 [3,5] .T)))))))))))))) (.A 31 [3] (.K [] 5 (.A 61 [2,3,5] (.K [31] 1 (.A 79 [3] (.K [5] 4 (.A 127 [3,11] (.K [] 7 (.A 157 [] (.K [79] 1 (.A 223 [] (.K [7] 5 (.A 313 [3,11] (.K [157] 1 (.A 487 [5] (.K [61] 3 (.A 976 [3,5,7] (.A 1783 [3,5] (.K [223] 3 (.A 2503 [3,23] (.K [313] 3 .T (.A 3568 [5] .T))) (.A 1952 [3] (.A 2503 [3,23] (.K [313] 3 .T (.A 3904 [3,5] .T))))))) (.A 628 [3,5,7] (.A 1256 [3,5] (.A 1783 [] (.K [223] 3 .T (.A 1951 [] (.K [61] 5 .T (.A 2503 [3,23] (.K [313] 3 .T (.A 2512 [] .T))))))))))) (.A 448 [5] (.A 487 [] (.K [61] 3 (.A 976 [3,7] (.A 1783 [3,5] (.K [223] 3 .T (.A 1952 [3] .T)))) (.A 896 [3,7] (.A 1783 [3,5] (.K [223] 3 .T (.A 1792 [] .T))))))))) (.A 313 [3,11] (.K [157] 1 (.A 487 [2,3] (.K [61] 3 (.A 976 [2,3,5,7] (.A 1777 [3,5] (.K [7,127] 1 .T (.A 1952 [3] .T)))) (.A 628 [3,5,7] (.A 853 [] (.K [7,61] 1 .T (.A 1256 [2,3,5] .T)))))) (.A 316 [] (.A 487 [2,3] (.K [61] 3 (.A 976 [2,3,5,7] .T) (.A 632 [3,7] (.A 853 [] (.K [7,61] 1 .T (.A 1264 [2,3,5] .T))))))))))) (.A 223 [] (.K [7] 5 (.A 448 [3,5,11] (.A 487 [] (.K [61] 3 (.A 631 [3,7] (.K [79] 3 (.A 1264 [3,5,7,13] .T) (.A 976 [3,7] .T))) (.A 631 [3,7] (.K [79] 3 .T (.A 896 [3] .T)))))) (.A 256 [3,11] (.A 487 [2,3] (.K [61] 3 (.A 631 [2,3,7] (.K [79] 3 .T (.A 976 [2,5,7] .T))) (.A 512 [3,7] .T)))))))) (.A 157 [] (.K [79] 1 (.A 223 [] (.K [7] 5 (.A 313 [3] (.K [157] 1 (.A 487 [5] (.K [61] 3 (.A 976 [3,5,7] .T) (.A 628 [5,7] .T))) (.A 448 [5] (.A 487 [] (.K [61] 3 (.A 976 [3,7] .T) (.A 896 [3,7] .T)))))) (.A 313 [3] (.K [157] 1 (.A 487 [2,3] (.K [61] 3 .T (.A 628 [5,7] .T))) (.A 316 [] (.A 487 [2,3] (.K [61] 3 .T (.A 632 [3,7] .T)))))))) (.A 160 [] (.A 223 [] (.K [7] 5 (.A 448 [3,5] .T) (.A 320 [3] .T)))))))) (.A 124 [3,11] (.A 127 [] (.K [] 7 (.A 139 [] (.K [5,7] 2 (.A 277 [3,11] (.K [139] 1 (.A 487 [] (.K [61] 3 .T (.A 556 [3,7] .T))) (.A 280 [] (.A 487 [] (.K [61] 3 .T (.A 560 [3,7] .T)))))) (.A 223 [3] (.K [7] 5 (.A 448 [2,3,5,11] .T) (.A 256 [3,11] (.A 487 [2,3,11] (.K [61] 3 .T (.A 512 [3,7] .T)))))))) (.A 139 [] (.K [5,7] 2 (.A 277 [3] (.K [139] 1 .T (.A 280 [] .T))) (.A 223 [3] (.K [7] 5 (.A 448 [2,3,5,11] .T) (.A 248 [3] .T)))))))))) (.A 64 [3] (.A 79 [3] (.K [5] 4 (.A 127 [3] (.K [] 7 (.A 157 [] (.K [79] 1 (.A 223 [2] (.K [7] 5 (.A 313 [3,11,13] (.K [157] 1 (.A 628 [3,5,7] .T) (.A 448 [5] .T))) (.A 313 [3,11,13] (.K [157] 1 (.A 433 [] (.K [7,31] 1 .T (.A 628 [3,5,7] .T))) (.A 316 [] (.A 433 [] (.K [7,31] 1 .T (.A 632 [3,7] .T)))))))) (.A 223 [2] (.K [7] 5 (.A 448 [3,5,11,13] .T) (.A 256 [3,11,13] (.A 433 [3] (.K [7,31] 1 .T (.A 512 [3,7] .T)))))))) (.A 157 [] (.K [79] 1 (.A 223 [2] (.K [7] 5 (.A 313 [3,13] (.K [157] 1 .T (.A 448 [5] .T))) (.A 313 [3,13] (.K [157] 1 .T (.A 316 [] .T))))) (.A 160 [] (.A 223 [2] (.K [7] 5 .T (.A 320 [3,13] .T)))))))) (.A 127 [3] (.K [] 7 (.A 139 [] (.K [5,7] 2 (.A 277 [3,11,13] (.K [139] 1 .T (.A 280 [] .T))) (.A 223 [2,3] (.K [7] 5 (.A 448 [3,5,11,13] .T) (.A 256 [3,11,13] .T))))) (.A 128 [] (.A 139 [] (.K [5,7] 2 .T (.A 223 [2,3] (.K [7] 5 .T (.A 256 [3,13] .T))))))))))))) (.A 32 [] (.A 64 [2,3,5] (.A 79 [3] (.K [5] 4 .T (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))))))))) (.A 12 [3] (.A 19 [3] (.K [5] 2 (.A 31 [] (.K [] 5 (.A 37 [] (.K [19] 1 (.A 61 [] (.K [31] 1 (.A 73 [3] (.K [37] 1 .T (.A 124 [11] .T))) (.A 73 [3] (.K [37] 1 .T (.A 76 [] .T))))) (.A 61 [] (.K [31] 1 .T (.A 64 [3] .T))))) (.A 37 [] (.K [19] 1 .T (.A 40 [] .T))))) (.A 24 [] .T)))))) (.A 7 [] (.K [] 3 (.A 11 [] (.K [3] 2 (.A 13 [] (.K [7] 1 (.A 28 [3,5] (.A 31 [] (.K [] 5 (.A 43 [] (.K [11] 2 (.A 61 [3] (.K [31] 1 (.A 103 [3,5] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] (.A 487 [3,7] (.K [61] 3 (.A 823 [3,7] (.K [103] 3 .T (.A 976 [7] .T))) (.A 512 [3,7] .T)))) (.A 208 [3,5] (.A 416 [3,7] .T)))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 487 [5,7] (.K [61] 3 .T (.A 512 [3,7] .T)))) (.A 248 [3] (.A 487 [3,5,7] (.K [61] 3 .T (.A 496 [] .T))))))))) (.A 88 [3,5] (.A 103 [] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] (.A 512 [3,7] .T)) (.A 208 [3,5] .T))) (.A 127 [3] (.K [] 7 (.A 256 [3,11,13] .T) (.A 176 [3] .T)))))))) (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] .T) (.A 208 [5] .T))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [2,3,5,11] .T) (.A 248 [2,3,5] .T)))))) (.A 64 [3] (.A 103 [3] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] .T) (.A 208 [5] .T))) (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))))) (.A 43 [] (.K [11] 2 (.A 88 [3,5] .T) (.A 56 [3] (.A 103 [3] (.K [13] 3 .T (.A 112 [] .T))))))))) (.A 24 [3] (.A 31 [3] (.K [] 5 (.A 43 [] (.K [11] 2 (.A 61 [5] (.K [31] 1 (.A 124 [3,5,11] .T) (.A 88 [3,5] .T))) (.A 61 [5] (.K [31] 1 (.A 124 [2,3,11] .T) (.A 64 [3] .T))))) (.A 43 [] (.K [11] 2 .T (.A 48 [] .T)))))))) (.A 13 [] (.K [7] 1 (.A 23 [3] (.K [3] 3 (.A 31 [5] (.K [] 5 (.A 61 [3] (.K [31] 1 (.A 103 [3,7] (.K [13] 3 .T (.A 124 [11] .T))) (.A 64 [3] (.A 103 [7] (.K [13] 3 .T (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))) (.A 48 [3] .T))) (.A 28 [5] (.A 31 [] (.K [] 5 (.A 47 [2] (.K [3] 4 (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 .T (.A 124 [11] .T))) (.A 96 [3] .T))) (.A 61 [3] (.K [31] 1 .T (.A 64 [3] .T))))) (.A 47 [2] (.K [3] 4 .T (.A 56 [3] .T)))))))) (.A 16 [3] (.A 23 [2] (.K [3] 3 (.A 31 [3] (.K [] 5 (.A 61 [3,5] (.K [31] 1 .T (.A 64 [3] .T))) (.A 48 [3] .T))) (.A 31 [3] (.K [] 5 .T (.A 32 [] .T)))))))))) (.A 8 [] (.A 11 [] (.K [3] 2 (.A 24 [3] .T) (.A 16 [3] .T)))))))) (.A 6 [] (.A 7 [] (.K [] 3 .T (.A 12 [] .T)))))

set_option maxRecDepth 1000000 in
theorem cert_ok : check cert [] 1 1 3 = true := by decide +kernel

end ThmA

end HargraveSourceThmACert

section HargraveSourceThmAMain

/-! # Theorem A, machine-checked -/

namespace ThmA

theorem theoremA : TheoremA := fun Q h =>
  check_sound cert [] 1 1 3 cert_ok Q h (inv0 h)

end ThmA

end HargraveSourceThmAMain

section HargraveSourceThmAGrahamStatement

/-!
# Graham's theorem (1989): statement

Unitary perfect numbers whose odd part is squarefree are exactly 6, 60 and 87360.
The definitions of `properUnitaryDivisors` and `IsUnitaryPerfect` are copied verbatim from
`FormalConjectures/ErdosProblems/1052.lean`.
-/

namespace ThmA

/-- A proper unitary divisor of `n` is a divisor `d` of `n` such that `d` is coprime to `n/d`,
and `d < n`. -/
def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

/-- `n > 0` is unitary perfect if it is the sum of its proper unitary divisors. -/
def IsUnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n

end ThmA

end HargraveSourceThmAGrahamStatement

section HargraveSourceThmAGraham

/-!
# Graham's theorem from Theorem A

`graham_of_theoremA : TheoremA → GrahamTheorem`.

Steps: (1) the unitary divisor sum of `2^a * m` (`m` odd squarefree) is `(2^a+1) * ∏ (p+1)`;
(2) Theorem A bounds `a ≤ 35`; (3) a kernel-checked closure chase settles each `a ≤ 35`.
-/


namespace ThmA

open Finset

/-! ## The unitary divisor sum -/

set_option maxRecDepth 100000 in
def sigmaStar (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d

set_option maxRecDepth 100000 in
theorem sigmaStar_of_perfect {n : ℕ} (h : IsUnitaryPerfect n) : sigmaStar n = 2 * n := by
  obtain ⟨hs, hn⟩ := h
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (properUnitaryDivisors n) := by
    ext d
    simp only [properUnitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      have hle := Nat.le_of_dvd hn hd
      have hpos := Nat.pos_of_dvd_of_pos hd hn
      by_cases hdn : d = n
      · exact Or.inl hdn
      · exact Or.inr ⟨⟨hpos, by omega⟩, hd, hc⟩
    · rintro (hdn | ⟨⟨_, _⟩, hd, hc⟩)
      · rw [hdn]
        refine ⟨⟨dvd_refl _, by omega⟩, ?_⟩
        rw [Nat.div_self hn]
        exact Nat.coprime_one_right _
      · exact ⟨⟨hd, by omega⟩, hc⟩
  have hnot : n ∉ properUnitaryDivisors n := by
    simp [properUnitaryDivisors]
  unfold sigmaStar
  rw [hset, Finset.sum_insert hnot, hs]
  ring

set_option maxRecDepth 100000 in
theorem sigmaStar_mul {u v : ℕ} (huv : Nat.Coprime u v) (hu : 0 < u) (hv : 0 < v) :
    sigmaStar (u * v) = sigmaStar u * sigmaStar v := by
  unfold sigmaStar
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun p _ => p.1 * p.2)
  · rintro ⟨d1, d2⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨⟨h1, _⟩, c1⟩, ⟨⟨h2, _⟩, c2⟩⟩ := hp
    refine ⟨⟨mul_dvd_mul h1 h2, by positivity⟩, ?_⟩
    rw [Nat.mul_div_mul_comm h1 h2]
    have c12 : Nat.Coprime d1 (v / d2) :=
      Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h2) huv)
    have c21 : Nat.Coprime d2 (u / d1) :=
      Nat.Coprime.coprime_dvd_left h2
        (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h1) huv.symm)
    exact Nat.coprime_mul_iff_left.2
      ⟨Nat.coprime_mul_iff_right.2 ⟨c1, c12⟩, Nat.coprime_mul_iff_right.2 ⟨c21, c2⟩⟩
  · rintro ⟨d1, d2⟩ hp ⟨e1, e2⟩ hq heq
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp hq
    obtain ⟨⟨⟨hd1, _⟩, _⟩, ⟨⟨hd2, _⟩, _⟩⟩ := hp
    obtain ⟨⟨⟨he1, _⟩, _⟩, ⟨⟨he2, _⟩, _⟩⟩ := hq
    have heq' : d1 * d2 = e1 * e2 := heq
    have cde : Nat.Coprime d1 e2 :=
      Nat.Coprime.coprime_dvd_left hd1 (Nat.Coprime.coprime_dvd_right he2 huv)
    have ced : Nat.Coprime e1 d2 :=
      Nat.Coprime.coprime_dvd_left he1 (Nat.Coprime.coprime_dvd_right hd2 huv)
    have h1 : d1 ∣ e1 := cde.dvd_of_dvd_mul_right (heq' ▸ dvd_mul_right d1 d2)
    have h2 : e1 ∣ d1 := ced.dvd_of_dvd_mul_right (heq'.symm ▸ dvd_mul_right e1 e2)
    have h3 : d1 = e1 := Nat.dvd_antisymm h1 h2
    have hd1pos : 0 < d1 := Nat.pos_of_dvd_of_pos hd1 hu
    rw [h3] at heq' hd1pos
    have h4 : d2 = e2 := Nat.eq_of_mul_eq_mul_left hd1pos heq'
    rw [h3, h4]
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hd, _⟩, hc⟩ := hd
    obtain ⟨d1, d2, h1, h2, rfl⟩ := (Nat.dvd_mul).1 hd
    rw [Nat.mul_div_mul_comm h1 h2] at hc
    obtain ⟨ca, cb⟩ := Nat.coprime_mul_iff_left.1 hc
    refine ⟨(d1, d2), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨⟨h1, hu.ne'⟩, (Nat.coprime_mul_iff_right.1 ca).1⟩,
      ⟨⟨h2, hv.ne'⟩, (Nat.coprime_mul_iff_right.1 cb).2⟩⟩
  · intro p _
    rfl

set_option maxRecDepth 100000 in
theorem sigmaStar_one : sigmaStar 1 = 1 := by
  decide

set_option maxRecDepth 100000 in
theorem rho_eq_div (Q : Finset ℕ) (hpos : ∀ p ∈ Q, 0 < p) :
    rho Q = ((∏ p ∈ Q, (p + 1) : ℕ) : ℚ) / ((∏ p ∈ Q, p : ℕ) : ℚ) := by
  push_cast
  unfold rho
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have h1 : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
  rw [eq_div_iff h1, add_mul, one_mul, one_div, inv_mul_cancel₀ h1]

/-! ## The closure chase for a fixed exponent `a` -/

set_option maxRecDepth 100000 in
def rbound (q : ℕ) : ℕ := 2 ^ (Nat.log2 q / 2 + 1)

set_option maxRecDepth 100000 in
def isPrimeB (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range (rbound q)).all (fun d => decide (d < 2) || (q % d != 0))

set_option maxRecDepth 100000 in
theorem isPrimeB_sound {q : ℕ} (h : isPrimeB q = true) : q.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hf2 := Nat.minFac_prime (by omega : q ≠ 1)
  have hfd := Nat.minFac_dvd q
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) hnp
  have hlt : Nat.minFac q < rbound q := by
    unfold rbound
    by_contra hc
    have h1 : 2 ^ (Nat.log2 q / 2 + 1) ≤ Nat.minFac q := not_lt.1 hc
    have h2' : (2 ^ (Nat.log2 q / 2 + 1)) ^ 2 ≤ (Nat.minFac q) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : q < 2 ^ (Nat.log2 q + 1) := Nat.lt_log2_self
    have h4 : 2 ^ (Nat.log2 q + 1) ≤ (2 ^ (Nat.log2 q / 2 + 1)) ^ 2 := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by norm_num)
      omega
    omega
  rcases hall _ hlt with h5 | h5
  · have := hf2.two_le
    omega
  · exact h5 (Nat.mod_eq_zero_of_dvd hfd)

set_option maxRecDepth 100000 in
def chase : ℕ → List ℕ → List ℕ → Bool
  | _, _, [] => true
  | acc, P, q :: rest =>
      isPrimeB q && (q != 2) && (acc % q == 0) && !P.contains q &&
      chase (acc * (q + 1)) (q :: P) rest

section chase
variable {a : ℕ} {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2)
  (hE : (2 ^ a + 1) * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * ∏ p ∈ Q, p)
omit hQ hE in
set_option maxRecDepth 100000 in
theorem list_prod_dvd (f : ℕ → ℕ) (P : List ℕ) (hP : P.Nodup) (hPQ : ∀ p ∈ P, p ∈ Q) :
    (P.map f).prod ∣ ∏ p ∈ Q, f p := by
  rw [← List.prod_toFinset f hP]
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  exact hPQ p (List.mem_toFinset.1 hp)

end chase

end ThmA

end HargraveSourceThmAGraham

section HargraveSourceUPNBasic

/-!
# Basic facts about the unitary divisor sum, for general `n`

`UPN.sigmaStar n = ∑ {d ∣ n, gcd(d, n/d) = 1} d`.  For a unitary perfect `n` (definition
`ThmA.IsUnitaryPerfect`, copied from formal-conjectures) `sigmaStar n = 2 n`; `sigmaStar` is
multiplicative on coprime arguments and `sigmaStar (p^e) = p^e + 1`.  Consequently for every
prime `p ∣ n` the "component" `p^(v_p n)` satisfies `p^(v_p n) + 1 ∣ sigmaStar n`, and two distinct
components give `(p^(v_p n) + 1) (q^(v_q n) + 1) ∣ sigmaStar n`.

(The first two lemmas repeat `ThmA.sigmaStar_of_perfect` and `ThmA.sigmaStar_mul` from
`ThmAGraham.lean`, so that this file does not need the whole of Mathlib.)
-/

namespace UPN

open ThmA (IsUnitaryPerfect properUnitaryDivisors)

def sigmaStar (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d

theorem sigmaStar_of_perfect {n : ℕ} (h : IsUnitaryPerfect n) : sigmaStar n = 2 * n := by
  obtain ⟨hs, hn⟩ := h
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (properUnitaryDivisors n) := by
    ext d
    simp only [properUnitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      have hle := Nat.le_of_dvd hn hd
      have hpos := Nat.pos_of_dvd_of_pos hd hn
      by_cases hdn : d = n
      · exact Or.inl hdn
      · exact Or.inr ⟨⟨hpos, by omega⟩, hd, hc⟩
    · rintro (hdn | ⟨⟨_, _⟩, hd, hc⟩)
      · rw [hdn]
        refine ⟨⟨dvd_refl _, by omega⟩, ?_⟩
        rw [Nat.div_self hn]
        exact Nat.coprime_one_right _
      · exact ⟨⟨hd, by omega⟩, hc⟩
  have hnot : n ∉ properUnitaryDivisors n := by
    simp [properUnitaryDivisors]
  unfold sigmaStar
  rw [hset, Finset.sum_insert hnot, hs]
  ring

theorem sigmaStar_mul {u v : ℕ} (huv : Nat.Coprime u v) (hu : 0 < u) (hv : 0 < v) :
    sigmaStar (u * v) = sigmaStar u * sigmaStar v := by
  unfold sigmaStar
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun p _ => p.1 * p.2)
  · rintro ⟨d1, d2⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨⟨h1, _⟩, c1⟩, ⟨⟨h2, _⟩, c2⟩⟩ := hp
    refine ⟨⟨mul_dvd_mul h1 h2, by positivity⟩, ?_⟩
    rw [Nat.mul_div_mul_comm h1 h2]
    have c12 : Nat.Coprime d1 (v / d2) :=
      Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h2) huv)
    have c21 : Nat.Coprime d2 (u / d1) :=
      Nat.Coprime.coprime_dvd_left h2
        (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h1) huv.symm)
    exact Nat.coprime_mul_iff_left.2
      ⟨Nat.coprime_mul_iff_right.2 ⟨c1, c12⟩, Nat.coprime_mul_iff_right.2 ⟨c21, c2⟩⟩
  · rintro ⟨d1, d2⟩ hp ⟨e1, e2⟩ hq heq
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp hq
    obtain ⟨⟨⟨hd1, _⟩, _⟩, ⟨⟨hd2, _⟩, _⟩⟩ := hp
    obtain ⟨⟨⟨he1, _⟩, _⟩, ⟨⟨he2, _⟩, _⟩⟩ := hq
    have heq' : d1 * d2 = e1 * e2 := heq
    have cde : Nat.Coprime d1 e2 :=
      Nat.Coprime.coprime_dvd_left hd1 (Nat.Coprime.coprime_dvd_right he2 huv)
    have ced : Nat.Coprime e1 d2 :=
      Nat.Coprime.coprime_dvd_left he1 (Nat.Coprime.coprime_dvd_right hd2 huv)
    have h1 : d1 ∣ e1 := cde.dvd_of_dvd_mul_right (heq' ▸ dvd_mul_right d1 d2)
    have h2 : e1 ∣ d1 := ced.dvd_of_dvd_mul_right (heq'.symm ▸ dvd_mul_right e1 e2)
    have h3 : d1 = e1 := Nat.dvd_antisymm h1 h2
    have hd1pos : 0 < d1 := Nat.pos_of_dvd_of_pos hd1 hu
    rw [h3] at heq' hd1pos
    have h4 : d2 = e2 := Nat.eq_of_mul_eq_mul_left hd1pos heq'
    rw [h3, h4]
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hd, _⟩, hc⟩ := hd
    obtain ⟨d1, d2, h1, h2, rfl⟩ := (Nat.dvd_mul).1 hd
    rw [Nat.mul_div_mul_comm h1 h2] at hc
    obtain ⟨ca, cb⟩ := Nat.coprime_mul_iff_left.1 hc
    refine ⟨(d1, d2), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨⟨h1, hu.ne'⟩, (Nat.coprime_mul_iff_right.1 ca).1⟩,
      ⟨⟨h2, hv.ne'⟩, (Nat.coprime_mul_iff_right.1 cb).2⟩⟩
  · intro p _
    rfl

theorem sigmaStar_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    sigmaStar (p ^ a) = p ^ a + 1 := by
  have hp2 := hp.two_le
  have h2a : p ≤ p ^ a := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
  have hpa0 : p ^ a ≠ 0 := (pow_pos hp.pos a).ne'
  have hset : (p ^ a).divisors.filter (fun d : ℕ => Nat.Coprime d (p ^ a / d)) = {1, p ^ a} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      obtain ⟨i, hi, hdi⟩ := (Nat.dvd_prime_pow hp).1 hd
      rw [hdi, Nat.pow_div hi hp.pos] at hc
      by_cases h0 : i = 0
      · left; rw [hdi, h0]; rfl
      · by_cases hia : i = a
        · right; rw [hdi, hia]
        · exfalso
          have hx : p ∣ p ^ i := dvd_pow_self p h0
          have hy : p ∣ p ^ (a - i) := dvd_pow_self p (by omega)
          have hg := Nat.dvd_gcd hx hy
          have hc' : Nat.gcd (p ^ i) (p ^ (a - i)) = 1 := hc
          rw [hc'] at hg
          exact hp.one_lt.ne' (Nat.dvd_one.1 hg)
    · rintro (hd | hd)
      · rw [hd]
        exact ⟨⟨one_dvd _, hpa0⟩, Nat.coprime_one_left _⟩
      · rw [hd]
        refine ⟨⟨dvd_refl _, hpa0⟩, ?_⟩
        rw [Nat.div_self (Nat.pos_of_ne_zero hpa0)]
        exact Nat.coprime_one_right _
  unfold sigmaStar
  rw [hset, Finset.sum_pair (by omega)]
  ring

/-- the component `p^(v_p n)` of `n` contributes the factor `p^(v_p n) + 1` to `σ*(n)` -/
theorem comp_dvd {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n) :
    p ^ n.factorization p + 1 ∣ sigmaStar n := by
  have hk : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn.ne' hpn
  have hcop : Nat.Coprime (p ^ n.factorization p) (n / p ^ n.factorization p) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hn.ne')
  have hm : 0 < n / p ^ n.factorization p := Nat.ordCompl_pos p hn.ne'
  have he : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n p
  have hs := sigmaStar_mul hcop (pow_pos hp.pos _) hm
  rw [he, sigmaStar_prime_pow hp hk] at hs
  rw [hs]
  exact dvd_mul_right _ _

/-- two distinct components -/
theorem comp2_dvd {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime) (hpn : p ∣ n)
    (hqn : q ∣ n) (hpq : p ≠ q) :
    (p ^ n.factorization p + 1) * (q ^ n.factorization q + 1) ∣ sigmaStar n := by
  have hk : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn.ne' hpn
  have hcop : Nat.Coprime (p ^ n.factorization p) (n / p ^ n.factorization p) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hn.ne')
  have hm : 0 < n / p ^ n.factorization p := Nat.ordCompl_pos p hn.ne'
  have he : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n p
  have hs := sigmaStar_mul hcop (pow_pos hp.pos _) hm
  rw [he, sigmaStar_prime_pow hp hk] at hs
  have hqm : q ∣ n / p ^ n.factorization p := by
    have hc : Nat.Coprime q (p ^ n.factorization p) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes hq hp).2 hpq.symm)
    have hqn' : q ∣ p ^ n.factorization p * (n / p ^ n.factorization p) := by rw [he]; exact hqn
    exact hc.dvd_of_dvd_mul_left hqn'
  have hfq : (n / p ^ n.factorization p).factorization q = n.factorization q := by
    rw [Nat.factorization_ordCompl n p]
    exact Finsupp.erase_ne hpq.symm
  have h2 := comp_dvd hm hq hqm
  rw [hfq] at h2
  rw [hs]
  exact mul_dvd_mul_left _ h2

end UPN

end HargraveSourceUPNBasic

section HargraveSourceLem35

/-!
# The 3–5 lemma (solve-attempt/PROOFS.txt §6)

Let `n` be unitary perfect with `3 ∥ n` and `5 ∥ n`, and write `a = v₂(n)`.

* (0) `5` is the only component `p^(v_p n)` of `n` with `3 ∣ p^(v_p n) + 1` ("parent(3) = 5");
* (1) `a` is even and positive;
* (2) every prime `q ∥ n` other than `3` and `5` satisfies `q ≡ 1 (mod 3)`;
* (3) every prime `p ≡ 2 (mod 3)` with `p² ∣ n` has even exponent;
* (4) if `5 ∤ 2^a + 1` then `4 ∣ a`, and with `t = v₂(a)` (so `t ≥ 2`): every prime `p ≡ 2 (mod 3)`
  dividing the Fermat number `F_t = 2^(2^t) + 1` is a repeated prime of `n` (`v_p(n) ≥ 2`, even),
  with `p ≡ 1 (mod 2^(t+2))` and `p ≡ 17 (mod 48)`; and at least one such prime exists.

Note. PROOFS.txt §6 says "every prime q ∥ n other than 5 is ≡ 1 mod 3"; the prime 3 itself must
also be excluded, as in (2) below.
-/

namespace UPN

open ThmA (IsUnitaryPerfect)

/-- Statement of the 3–5 lemma. -/
def Lemma35 : Prop :=
  ∀ n : ℕ, IsUnitaryPerfect n → n.factorization 3 = 1 → n.factorization 5 = 1 →
    -- (0) parent(3) = 5
    (∀ p, p.Prime → p ∣ n → p ≠ 5 → ¬ 3 ∣ p ^ n.factorization p + 1) ∧
    -- (1) a = v₂(n) is even and positive
    (Even (n.factorization 2) ∧ 0 < n.factorization 2) ∧
    -- (2) simple primes other than 3, 5 are ≡ 1 mod 3
    (∀ q, q.Prime → n.factorization q = 1 → q ≠ 3 → q ≠ 5 → q % 3 = 1) ∧
    -- (3) repeated primes ≡ 2 mod 3 have even exponent
    (∀ p, p.Prime → p % 3 = 2 → 2 ≤ n.factorization p → Even (n.factorization p)) ∧
    -- (4) the Fermat case
    (¬ 5 ∣ 2 ^ n.factorization 2 + 1 →
      4 ∣ n.factorization 2 ∧
      2 ≤ (n.factorization 2).factorization 2 ∧
      (∀ p, p.Prime → p ∣ Nat.fermatNumber ((n.factorization 2).factorization 2) → p % 3 = 2 →
        2 ≤ n.factorization p ∧ Even (n.factorization p) ∧
        p % 2 ^ ((n.factorization 2).factorization 2 + 2) = 1 ∧ p % 48 = 17) ∧
      ∃ p, p.Prime ∧ p ∣ Nat.fermatNumber ((n.factorization 2).factorization 2) ∧ p % 3 = 2)

/-- every `N ≡ 2 (mod 3)` has a prime factor `≡ 2 (mod 3)` -/
theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hp := Nat.minFac_prime hN1
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hp, Nat.minFac_dvd N, h2⟩
    · have hp3 : N.minFac ≠ 3 := by
        intro h3
        have := Nat.minFac_dvd N
        rw [h3] at this
        omega
      have hp1 : N.minFac % 3 = 1 := by
        have h0 : N.minFac % 3 ≠ 0 := by
          intro h0
          have h3d : 3 ∣ N.minFac := Nat.dvd_of_mod_eq_zero h0
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3d
          exact hp3 this.symm
        omega
      have hNe : N = N.minFac * (N / N.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd N)).symm
      have hM : (N / N.minFac) % 3 = 2 := by
        have h : N % 3 = (N.minFac * (N / N.minFac)) % 3 := by rw [← hNe]
        rw [Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at h
        omega
      have hlt : N / N.minFac < N :=
        Nat.div_lt_self (by omega) hp.one_lt
      obtain ⟨p, hpp, hpd, hp2⟩ := ih _ hlt hM
      exact ⟨p, hpp, hpd.trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd N)), hp2⟩

theorem lemma35 : Lemma35 := by
  intro n hn h3 h5
  have hn0 : 0 < n := hn.2
  have hsig := sigmaStar_of_perfect hn
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [h3]; norm_num)
  have h5n : 5 ∣ n := Nat.dvd_of_factorization_pos (by rw [h5]; norm_num)
  -- `9 ∤ n`
  have hn9 : ¬ 9 ∣ n := by
    intro h9
    have : 3 ^ 2 ∣ n := by norm_num; exact h9
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0.ne').1 this
    omega
  -- (0)
  have K : ∀ p, p.Prime → p ∣ n → p ≠ 5 → ¬ 3 ∣ p ^ n.factorization p + 1 := by
    intro p hp hpn hp5 h3p
    have hd := comp2_dvd hn0 hp Nat.prime_five hpn h5n hp5
    rw [h5, hsig, pow_one] at hd
    have h9 : 9 ∣ 2 * n := (mul_dvd_mul h3p (by norm_num : 3 ∣ 5 + 1)).trans hd
    exact hn9 ((Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 9 2) h9))
  -- n is even
  have h2n : 2 ∣ n := by
    have hd := comp2_dvd hn0 Nat.prime_three Nat.prime_five h3n h5n (by norm_num)
    rw [h3, h5, hsig] at hd
    norm_num at hd
    omega
  have ha0 : 0 < n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hn0.ne' h2n
  -- (1)
  have heven : Even (n.factorization 2) := by
    rcases Nat.even_or_odd (n.factorization 2) with he | ho
    · exact he
    · exfalso
      apply K 2 Nat.prime_two h2n (by norm_num)
      have := Odd.nat_add_dvd_pow_add_pow 2 1 ho
      simpa using this
  -- (2)
  have hsimple : ∀ q, q.Prime → n.factorization q = 1 → q ≠ 3 → q ≠ 5 → q % 3 = 1 := by
    intro q hq hq1 hq3 hq5
    have hqn : q ∣ n := Nat.dvd_of_factorization_pos (by rw [hq1]; norm_num)
    have hK := K q hq hqn hq5
    rw [hq1, pow_one] at hK
    have h0 : q % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 (Nat.dvd_of_mod_eq_zero h0)
      exact hq3 this.symm
    have h2 : q % 3 ≠ 2 := by
      intro h2
      apply hK
      omega
    omega
  -- (3)
  have hrep : ∀ p, p.Prime → p % 3 = 2 → 2 ≤ n.factorization p → Even (n.factorization p) := by
    intro p hp hp3 hpe
    have hpn : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
    have hp5 : p ≠ 5 := by
      rintro rfl
      omega
    rcases Nat.even_or_odd (n.factorization p) with he | ho
    · exact he
    · exfalso
      apply K p hp hpn hp5
      have h1 := Odd.nat_add_dvd_pow_add_pow p 1 ho
      rw [one_pow] at h1
      exact (show 3 ∣ p + 1 by omega).trans h1
  refine ⟨K, ⟨heven, ha0⟩, hsimple, hrep, ?_⟩
  -- (4)
  intro h5a
  set a := n.factorization 2 with ha
  have ha4 : 4 ∣ a := by
    obtain ⟨k, hk⟩ := heven
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨j, by omega⟩
    · exfalso
      apply h5a
      have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
      have h1 := Odd.nat_add_dvd_pow_add_pow 4 1 hodd
      have e : 2 ^ a = 4 ^ (2 * j + 1) := by
        rw [show a = 2 * (2 * j + 1) by omega, pow_mul]
        norm_num
      rw [e]
      simpa using h1
  have ha0' : a ≠ 0 := by omega
  set t := a.factorization 2 with ht
  have ht2 : 2 ≤ t := by
    have : 2 ^ 2 ∣ a := by norm_num; exact ha4
    exact (Nat.prime_two.pow_dvd_iff_le_factorization ha0').1 this
  -- `F_t ∣ 2^a + 1 ∣ n`
  have hFa : Nat.fermatNumber t ∣ 2 ^ a + 1 := by
    have hk : Odd (a / 2 ^ t) := by
      rw [Nat.odd_iff]
      exact Nat.two_dvd_ne_zero.1 (Nat.not_dvd_ordCompl Nat.prime_two ha0')
    have h1 := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ t)) 1 hk
    rw [one_pow, ← pow_mul, Nat.mul_div_cancel' (Nat.ordProj_dvd a 2)] at h1
    exact h1
  have han : 2 ^ a + 1 ∣ n := by
    have hd := comp_dvd hn0 Nat.prime_two h2n
    rw [hsig] at hd
    exact Nat.Coprime.dvd_of_dvd_mul_left
      (by rw [Nat.coprime_two_right]; exact (Nat.even_pow.2 ⟨even_two, ha0'⟩).add_one) hd
  have hF3 : Nat.fermatNumber t % 3 = 2 := by
    unfold Nat.fermatNumber
    have e : 2 ^ (2 ^ t) = 4 ^ (2 ^ (t - 1)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ']
      congr 2
      omega
    rw [e, Nat.add_mod, Nat.pow_mod]
    norm_num
  have hF5 : Nat.fermatNumber t % 5 = 2 := by
    unfold Nat.fermatNumber
    have e : 2 ^ (2 ^ t) = 16 ^ (2 ^ (t - 2)) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul,
        show 4 = 2 ^ 2 by norm_num, ← pow_add]
      congr 2
      omega
    rw [e, Nat.add_mod, Nat.pow_mod]
    norm_num
  refine ⟨ha4, ht2, ?_, ?_⟩
  · intro p hp hpF hp3
    have hpn : p ∣ n := hpF.trans (hFa.trans han)
    have hp5 : p ≠ 5 := by
      rintro rfl
      have := Nat.mod_eq_zero_of_dvd hpF
      omega
    have hp3' : p ≠ 3 := by
      rintro rfl
      omega
    have hv1 : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn0.ne' hpn
    have hv2 : 2 ≤ n.factorization p := by
      by_contra hc
      have := hsimple p hp (by omega) hp3' hp5
      omega
    obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt t p (by omega) hp hpF
    have hmod : p % 2 ^ (t + 2) = 1 := by
      rw [hk, Nat.mul_add_mod_self_right]
      exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    have h16 : p % 16 = 1 := by
      have e : 2 ^ (t + 2) = 16 * 2 ^ (t - 2) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
        congr 1
        omega
      rw [hk, e]
      have : k * (16 * 2 ^ (t - 2)) + 1 = (k * 2 ^ (t - 2)) * 16 + 1 := by ring
      rw [this]
      omega
    exact ⟨hv2, hrep p hp hp3 hv2, hmod, by omega⟩
  · obtain ⟨p, hp, hpd, hp3⟩ := exists_prime_mod3 _ hF3
    exact ⟨p, hp, hpd, hp3⟩

end UPN

end HargraveSourceLem35

section HargraveSourceGapsStatement

/-!
# Constrained gaps for closed squarefree configurations (solve-attempt/PROOFS.txt §7, G1–G3): statements

`ThmA.Closed Q`: `Q` is a finite set of odd primes and `∏ (p+1) ∣ 2^B ∏ p` for some `B`;
`ThmA.rho Q = ∏ (1 + 1/p)`.

* G1: if `3 ∉ Q` then `ρ(Q) ≤ 2 - 100/147`;
* G2: if `5 ∉ Q` then `ρ(Q) ≤ 2 - 1/28`;
* G3: if `5` has no parent in `Q` (no `p ∈ Q` with `5 ∣ p + 1`) then `ρ(Q) ≤ 2 - 10/1131` or `ρ(Q) > 2`.
-/

namespace Gaps

open ThmA

def GapG1 : Prop := ∀ Q : Finset ℕ, Closed Q → 3 ∉ Q → rho Q ≤ 2 - 100 / 147

def GapG2 : Prop := ∀ Q : Finset ℕ, Closed Q → 5 ∉ Q → rho Q ≤ 2 - 1 / 28

def GapG3 : Prop := ∀ Q : Finset ℕ, Closed Q → (∀ p ∈ Q, ¬ 5 ∣ p + 1) →
  rho Q ≤ 2 - 10 / 1131 ∨ rho Q > 2

end Gaps

end HargraveSourceGapsStatement

section HargraveSourceGapsChecker

/-!
# Constrained gaps: the certificate checker (no Mathlib)

Same certificate format as Theorem A (`ThmA.Cert`), checked against parameters
`P = (excl, gn, gd, up)`: configurations `Q` with `excl x = false` for all `x ∈ Q` satisfy
`ρ(Q) ≤ 2 - gn/gd`, or (only if `up`) `ρ(Q) > 2`.

* `U`  : allowed only if `up`; `n/d > 2`.
* `T`  : the (crude) tail bound gives `ρ ≤ 2 - gn/gd` (non-strict).
* `A L' ws t` : every candidate `2^b ∏ S - 1` in `[L, L')` is excluded (`excl`) or has a divisor in `ws`.
* `K S b t1 t2` : as in Theorem A.
-/

namespace Gaps

open ThmA (Cert lprod subl TnOf TdOf)

structure Params where
  excl : Nat → Bool
  gn : Nat
  gd : Nat
  up : Bool

def tailOk (P : Params) (rts : List Nat) (n d L : Nat) : Bool :=
  decide (4 ≤ L) &&
  decide (n * (2 ^ (Nat.log2 L + 1) * TnOf rts L) * P.gd
      ≤ (2 * P.gd - P.gn) * d * ((2 ^ (Nat.log2 L + 1) - 4) * TdOf rts L))

def candTest (P : Params) (y L L' : Nat) (ws : List Nat) : Bool :=
  !(decide (L ≤ y) && decide (y < L')) || P.excl y ||
    ws.any fun f => decide (1 < f) && decide (f < y) && (y % f == 0)

def candLoop (P : Params) (D L L' : Nat) (ws : List Nat) : Nat → Bool
  | 0 => candTest P (2 ^ 0 * D - 1) L L' ws
  | b + 1 => decide (2 ^ (b + 1) * D ≤ L) ||
      (candTest P (2 ^ (b + 1) * D - 1) L L' ws && candLoop P D L L' ws b)

def candOk (P : Params) (rts : List Nat) (L L' : Nat) (ws : List Nat) : Bool :=
  (subl rts).all fun S => candLoop P (lprod S) L L' ws (Nat.log2 (L' / lprod S) + 1)

def gcheck (P : Params) : Cert → List Nat → Nat → Nat → Nat → Bool
  | .U, _, n, d, _ => P.up && decide (2 * d < n)
  | .T, rts, n, d, L => tailOk P rts n d L
  | .A L' ws t, rts, n, d, L => decide (L ≤ L') && candOk P rts L L' ws && gcheck P t rts n d L'
  | .K S b t1 t2, rts, n, d, L =>
      (2 ^ b * lprod S == L + 1) && S.all (fun s => rts.contains s) &&
      gcheck P t1 (rts.filter (fun r => !S.contains r) ++ [L]) (n * (L + 1)) (d * L) (L + 1) &&
      gcheck P t2 rts n d (L + 1)

/-- G1: `3 ∉ Q`, gap `100/147` -/
def P1 : Params := ⟨fun x => x == 3, 100, 147, false⟩
/-- G2: `5 ∉ Q`, gap `1/28` -/
def P2 : Params := ⟨fun x => x == 5, 1, 28, false⟩
/-- G3: `5` has no parent, gap `10/1131`, or `ρ > 2` -/
def P3 : Params := ⟨fun x => (x + 1) % 5 == 0, 10, 1131, true⟩

end Gaps

end HargraveSourceGapsChecker

section HargraveSourceGapsSound

/-!
# Constrained gaps: soundness of the checker `Gaps.gcheck`

Reuses the structure lemmas, the tail bound and the invariant `Inv` of Theorem A (`ThmASound.lean`).
-/

namespace Gaps

open ThmA

def GoodG (P : Params) (Q : Finset ℕ) : Prop :=
  rho Q ≤ 2 - (P.gn : ℚ) / P.gd ∨ (P.up = true ∧ rho Q > 2)

theorem candLoop_sound (P : Params) {D L L' : ℕ} {ws : List ℕ} (hD : 0 < D) : ∀ (B : ℕ),
    candLoop P D L L' ws B = true → ∀ b, b ≤ B → L ≤ 2 ^ b * D - 1 →
    candTest P (2 ^ b * D - 1) L L' ws = true := by
  intro B
  induction B with
  | zero =>
    intro hl b hb _
    have hb0 : b = 0 := by omega
    rw [hb0]
    exact hl
  | succ B ih =>
    intro hl b hb hLb
    have hpos : 0 < 2 ^ b * D := Nat.mul_pos (by positivity) hD
    have hmono : 2 ^ b * D ≤ 2 ^ (B + 1) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by norm_num) hb)
    simp only [candLoop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    rcases hl with hl | ⟨ht, hl⟩
    · omega
    · by_cases hbB : b = B + 1
      · rw [hbB]
        exact ht
      · exact ih hl b (by omega) hLb

theorem final_le {n d A B P4 P gn gd : ℚ} (hd : 0 < d) (hB : 0 < B) (hP : 0 < P4) (hgd : 0 < gd)
    (h : n * (P * A) * gd ≤ (2 * gd - gn) * d * (P4 * B)) :
    n / d * (A / B) * (P / P4) ≤ 2 - gn / gd := by
  have e2 : (2 : ℚ) - gn / gd = (2 * gd - gn) / gd := by
    rw [eq_div_iff hgd.ne', sub_mul, div_mul_cancel₀ _ hgd.ne']
  rw [div_mul_div_comm, div_mul_div_comm, e2, div_le_div_iff₀ (by positivity) hgd]
  have e3 : n * A * P * gd = n * (P * A) * gd := by ring
  have e4 : (2 * gd - gn) * (d * B * P4) = (2 * gd - gn) * d * (P4 * B) := by ring
  rw [e3, e4]
  exact h

theorem gcheck_sound (P : Params) (hgd : 0 < P.gd) (hg : P.gn ≤ 2 * P.gd) :
    ∀ (c : Cert) (rts : List ℕ) (n d L : ℕ), gcheck P c rts n d L = true →
    ∀ Q : Finset ℕ, Closed Q → (∀ x ∈ Q, P.excl x = false) → Inv Q L rts n d → GoodG P Q := by
  intro c
  induction c with
  | U =>
    intro rts n d L hc Q h _ i
    simp only [gcheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hup, h1⟩ := hc
    obtain ⟨hre, hd⟩ := i.rho_eq h
    have hmono : rho (below Q L) ≤ rho Q := rho_mono (Finset.filter_subset _ _)
    have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    have h1q : (2 : ℚ) * d < n := by exact_mod_cast h1
    have hgt : 2 < (n : ℚ) / d := by
      rw [lt_div_iff₀ hdq]
      linarith
    right
    refine ⟨hup, ?_⟩
    rw [hre] at hmono
    linarith
  | T =>
    intro rts n d L hc Q h _ i
    simp only [gcheck, tailOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hL, hle⟩ := hc
    obtain ⟨hre, hd⟩ := i.rho_eq h
    have tb := tail_bound h _ L hL le_rfl
    have hroots : roots Q L = rts.toFinset := by
      ext r
      rw [List.mem_toFinset]
      exact (i.mem r).symm
    rw [hroots, List.prod_toFinset _ i.nodup, list_g hL, hre] at tb
    have hP4 : 4 ≤ 2 ^ (Nat.log2 L + 1) := by
      have := PP_gt L
      unfold PP at this
      omega
    have hleq := (Nat.cast_le (α := ℚ)).2 hle
    push_cast [Nat.cast_sub hg, Nat.cast_sub hP4] at hleq
    have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    have hB : (0 : ℚ) < (TdOf rts L : ℚ) := by exact_mod_cast TdOf_pos hL rts
    have hP : (0 : ℚ) < (2 : ℚ) ^ (Nat.log2 L + 1) - 4 := by
      have h5 : 4 < 2 ^ (Nat.log2 L + 1) := by
        have := PP_gt L
        unfold PP at this
        omega
      have h6 : (4 : ℚ) < ((2 ^ (Nat.log2 L + 1) : ℕ) : ℚ) := by exact_mod_cast h5
      push_cast at h6
      linarith
    have hN : (0 : ℚ) < (P.gd : ℚ) := by exact_mod_cast hgd
    have fin := final_le hdq hB hP hN hleq
    have hmm : mm L = (2 : ℚ) ^ (Nat.log2 L + 1) / ((2 : ℚ) ^ (Nat.log2 L + 1) - 4) := by
      unfold mm mf PP
      rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hmm] at tb
    left
    exact le_trans tb fin
  | A L' ws t ih =>
    intro rts n d L hc Q h hex i
    simp only [gcheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hLL, hcand⟩, hrec⟩ := hc
    apply ih rts n d L' hrec Q h hex
    apply i.advance hLL
    intro y hy hLy
    by_contra hcon
    have hyL' : y < L' := not_le.1 hcon
    have hne : (Q.filter (L ≤ ·)).Nonempty := ⟨y, Finset.mem_filter.2 ⟨hy, hLy⟩⟩
    have hxF := Finset.min'_mem _ hne
    set x := (Q.filter (L ≤ ·)).min' hne with hxdef
    have hx : x ∈ Q := (Finset.mem_filter.1 hxF).1
    have hLx : L ≤ x := (Finset.mem_filter.1 hxF).2
    have hmin : ∀ z ∈ Q, L ≤ z → x ≤ z := fun z hz hLz =>
      Finset.min'_le _ z (Finset.mem_filter.2 ⟨hz, hLz⟩)
    have hxL' : x < L' := lt_of_le_of_lt (hmin y hy hLy) hyL'
    obtain ⟨b, hb⟩ := succ_eq h hx
    have hk : ∀ q ∈ kids Q x, q ∈ rts := fun q hq =>
      (i.mem q).2 (kids_sub_roots h hx hLx hmin hq)
    have hslf : (rts.filter (fun r => decide (r ∈ kids Q x))).toFinset = kids Q x := by
      ext q
      rw [List.mem_toFinset, List.mem_filter]
      simp only [decide_eq_true_eq]
      exact ⟨fun hq => hq.2, fun hq => ⟨hk q hq, hq⟩⟩
    have hprod : lprod (rts.filter (fun r => decide (r ∈ kids Q x))) = ∏ q ∈ kids Q x, q := by
      rw [lprod_eq]
      have e : ∏ q ∈ kids Q x, q
          = ∏ q ∈ (rts.filter (fun r => decide (r ∈ kids Q x))).toFinset, q := by rw [hslf]
      rw [e, List.prod_toFinset _ (i.nodup.filter _)]
      simp
    have hsl : rts.filter (fun r => decide (r ∈ kids Q x)) ∈ subl rts := mem_subl_filter _ _
    have hppos : 0 < ∏ q ∈ kids Q x, q := by
      rcases Nat.eq_zero_or_pos (∏ q ∈ kids Q x, q) with h0 | h0
      · rw [h0] at hb
        omega
      · exact h0
    have hb2 : 2 ^ b * (∏ q ∈ kids Q x, q) ≤ L' := by omega
    have hbr : b ≤ Nat.log2 (L' / ∏ q ∈ kids Q x, q) + 1 := by
      have h1 : 2 ^ b ≤ L' / ∏ q ∈ kids Q x, q := (Nat.le_div_iff_mul_le hppos).2 hb2
      have h3 := (Nat.le_log2 (by
        have : 0 < 2 ^ b := by positivity
        omega)).2 h1
      omega
    unfold candOk at hcand
    have h1 := List.all_eq_true.1 hcand _ hsl
    rw [hprod] at h1
    have hxe : 2 ^ b * (∏ q ∈ kids Q x, q) - 1 = x := by
      rw [← hb]
      rfl
    have h2 := candLoop_sound P hppos _ h1 b hbr (by rw [hxe]; exact hLx)
    rw [hxe] at h2
    unfold candTest at h2
    simp only [Bool.or_eq_true] at h2
    rcases h2 with (h4 | h4) | h4
    · exfalso
      simp at h4
      omega
    · rw [hex x hx] at h4
      exact absurd h4 (by decide)
    · obtain ⟨f, _, hf⟩ := List.any_eq_true.1 h4
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
      obtain ⟨⟨hf1, hf2⟩, hf3⟩ := hf
      have hfd : f ∣ x := Nat.dvd_of_mod_eq_zero hf3
      rcases (Nat.dvd_prime (h.prime hx)).1 hfd with h5 | h5 <;> omega
  | K S b t1 t2 ih1 ih2 =>
    intro rts n d L hc Q h hex i
    simp only [gcheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨hS, hsub⟩, h1⟩, h2⟩ := hc
    have hsub' : ∀ s ∈ S, s ∈ rts := fun s hs => by simpa using hsub s hs
    by_cases hx : L ∈ Q
    · exact ih1 _ _ _ _ h1 Q h hex (i.take h hx S b hS hsub')
    · apply ih2 _ _ _ _ h2 Q h hex
      apply i.advance (Nat.le_succ L)
      intro y hy hLy
      have hne : y ≠ L := fun he => hx (he ▸ hy)
      omega

end Gaps

end HargraveSourceGapsSound

section HargraveSourceGapsCert

/-! # Constrained gaps: the certificates (generated by gen_gaps.py) and their kernel-checked verification -/


namespace Gaps

open ThmA (Cert)

set_option maxRecDepth 100000 in
def cert1 : Cert := (.A 6 [] (.A 7 [] (.K [] 3 (.A 13 [] (.K [7] 1 (.A 28 [3,5] (.A 31 [] (.K [] 5 (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] (.A 487 [3] (.K [61] 3 (.A 823 [3,7] (.K [103] 3 (.A 1648 [3,5,7] (.A 3296 [3,23] (.A 6592 [3,5,17,29] (.A 8191 [3] (.K [] 13 (.A 15583 [3] (.K [487] 5 .T (.A 16381 [5] (.K [8191] 1 .T (.A 16384 [3] .T))))) (.A 13184 [3] .T)))))) (.A 976 [7] (.A 1952 [3,5] (.A 3904 [3,5,23] (.A 7808 [3,17] .T)))))) (.A 512 [3,7] (.A 823 [] (.K [103] 3 (.A 1648 [3,5] (.A 1951 [] (.K [61] 5 (.A 3904 [3,23,47] .T) (.A 3296 [3,23] .T)))) (.A 1024 [3,5] (.A 1951 [3] (.K [61] 5 (.A 3904 [3,5,23,47] .T) (.A 2048 [3,23] .T)))))))))) (.A 208 [5] (.A 416 [3] (.A 487 [] (.K [61] 3 (.A 823 [7] (.K [103] 3 .T (.A 976 [7] .T))) (.A 823 [7] (.K [103] 3 .T (.A 832 [] .T))))))))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 487 [5] (.K [61] 3 (.A 976 [3,7] .T) (.A 512 [3,7] (.A 1024 [2,3,5] .T))))) (.A 248 [3] (.A 487 [3,5] (.K [61] 3 .T (.A 496 [] .T))))))))) (.A 64 [3] (.A 103 [] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] (.A 512 [3,7] .T)) (.A 208 [5] (.A 416 [3,13] .T)))) (.A 127 [3] (.K [] 7 (.A 256 [3,11,13] (.A 512 [2,3,5,7] .T)) (.A 128 [] (.A 256 [3,13] .T))))))))) (.A 56 [3] (.A 103 [3] (.K [13] 3 .T (.A 112 [] .T))))))) (.A 16 [3] (.A 31 [3] (.K [] 5 (.A 61 [5] (.K [31] 1 (.A 124 [3,11] .T) (.A 64 [3] .T))) (.A 32 [] .T)))))) (.A 12 [] (.A 24 [3] .T)))))

set_option maxRecDepth 100000 in
def cert2 : Cert := (.K [] 2 (.A 7 [] (.K [] 3 (.A 11 [] (.K [3] 2 (.A 13 [] (.K [7] 1 (.A 28 [3,5] (.A 31 [] (.K [] 5 (.A 43 [] (.K [11] 2 (.A 61 [3] (.K [31] 1 (.A 103 [3,5] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] (.A 487 [3,7] (.K [61] 3 (.A 823 [3,7] (.K [103] 3 (.A 1648 [3,5,7] (.A 3296 [3,23] (.A 5503 [2,3,5,17] (.K [43] 7 (.A 8191 [3,29] (.K [] 13 (.A 15583 [3,5] (.K [487] 5 (.A 16381 [5] (.K [8191] 1 (.A 32764 [3,5,181] .T) (.A 31168 [3,5] .T))) (.A 16381 [5] (.K [8191] 1 (.A 32764 [3,5,181] .T) (.A 16384 [3] (.A 32768 [3,5,7] .T)))))) (.A 11008 [5] (.A 15583 [3] (.K [487] 5 .T (.A 22016 [3,5] .T)))))) (.A 6592 [29] (.A 8191 [3] (.K [] 13 (.A 15583 [3,67] (.K [487] 5 .T (.A 16381 [5] (.K [8191] 1 .T (.A 16384 [3] .T))))) (.A 13184 [3,67] .T)))))))) (.A 976 [7] (.A 1952 [3,5] (.A 3904 [3,5,23] (.A 5503 [2,3,17] (.K [43] 7 .T (.A 7808 [3] .T)))))))) (.A 512 [3,7] (.A 823 [3] (.K [103] 3 (.A 1648 [3,5] (.A 1951 [] (.K [61] 5 (.A 3904 [3,23,47] (.A 5503 [2,3,17] (.K [43] 7 .T (.A 7808 [3,29] .T)))) (.A 3296 [2,3,23] (.A 5503 [2,3,5,17] (.K [43] 7 .T (.A 6592 [29] .T))))))) (.A 1024 [3,5] (.A 1951 [3,5] (.K [61] 5 (.A 3904 [3,5,23,47] .T) (.A 2048 [3,23] (.A 4096 [2,3,5,17] .T))))))))))) (.A 208 [3,5] (.A 416 [3,7] (.A 487 [] (.K [61] 3 (.A 823 [3,7] (.K [103] 3 (.A 1648 [3,5,7] .T) (.A 976 [7] .T))) (.A 823 [3,7] (.K [103] 3 .T (.A 832 [] .T))))))))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 487 [5,7] (.K [61] 3 (.A 976 [2,3,7] (.A 1117 [3,5] (.K [13,43] 1 .T (.A 1663 [2,5] (.K [13] 7 .T (.A 1952 [3] .T)))))) (.A 512 [3,7] (.A 1024 [2,3,5] .T))))) (.A 248 [3] (.A 487 [3,5,7] (.K [61] 3 .T (.A 496 [] .T))))))))) (.A 88 [3,5] (.A 103 [] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] (.A 512 [3,7] .T)) (.A 208 [3,5] (.A 416 [3,7,13] .T)))) (.A 127 [3] (.K [] 7 (.A 256 [3,11,13] (.A 512 [2,3,5,7] .T)) (.A 176 [3] (.A 352 [3,7,13] .T))))))))) (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] (.A 487 [3] (.K [61] 3 .T (.A 512 [3,7] .T)))) (.A 208 [5] (.A 416 [3] .T)))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [2,3,5,11] (.A 487 [3,5] (.K [61] 3 .T (.A 512 [3,7] .T)))) (.A 248 [2,3,5] .T)))))) (.A 64 [3] (.A 103 [3] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] .T) (.A 208 [5] .T))) (.A 127 [3] (.K [] 7 (.A 256 [2,3,5,11,13] .T) (.A 128 [] (.A 256 [2,3,5,13] .T))))))))))) (.A 43 [] (.K [11] 2 (.A 88 [3,5] (.A 103 [] (.K [13] 3 (.A 127 [] (.K [] 7 .T (.A 208 [3,5] .T))) (.A 127 [] (.K [] 7 .T (.A 176 [3] .T)))))) (.A 56 [3] (.A 103 [3] (.K [13] 3 .T (.A 112 [] .T))))))))) (.A 24 [3] (.A 31 [3] (.K [] 5 (.A 43 [] (.K [11] 2 (.A 61 [5] (.K [31] 1 (.A 124 [3,5,11] .T) (.A 88 [3,5] .T))) (.A 61 [5] (.K [31] 1 (.A 124 [2,3,11] .T) (.A 64 [3] .T))))) (.A 43 [] (.K [11] 2 .T (.A 48 [] .T)))))))) (.A 13 [] (.K [7] 1 (.A 23 [3] (.K [3] 3 (.A 31 [5] (.K [] 5 (.A 61 [3] (.K [31] 1 (.A 103 [3,7] (.K [13] 3 .T (.A 124 [11] .T))) (.A 64 [3] (.A 103 [7] (.K [13] 3 .T (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))) (.A 48 [3] (.A 96 [3,7] .T)))) (.A 28 [5] (.A 31 [] (.K [] 5 (.A 47 [2] (.K [3] 4 (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 .T (.A 124 [11] .T))) (.A 96 [3] .T))) (.A 61 [3] (.K [31] 1 (.A 103 [3,5,7] (.K [13] 3 .T (.A 124 [11] .T))) (.A 64 [3] .T))))) (.A 47 [2] (.K [3] 4 .T (.A 56 [3] .T)))))))) (.A 16 [3] (.A 23 [2] (.K [3] 3 (.A 31 [3] (.K [] 5 (.A 61 [3,5] (.K [31] 1 .T (.A 64 [3] .T))) (.A 48 [3] .T))) (.A 31 [3] (.K [] 5 (.A 41 [] (.K [3,7] 1 .T (.A 47 [] (.K [3] 4 .T (.A 61 [5] (.K [31] 1 .T (.A 64 [3] .T))))))) (.A 32 [] .T)))))))))) (.A 8 [] (.A 11 [] (.K [3] 2 (.A 24 [3] .T) (.A 16 [3] .T)))))) (.A 6 [] (.A 7 [] (.K [] 3 .T (.A 12 [] .T)))))

set_option maxRecDepth 100000 in
def cert3 : Cert := (.K [] 2 (.A 5 [] (.K [3] 1 (.A 7 [] (.K [] 3 (.A 13 [] (.K [7] 1 (.A 28 [3,5] (.A 31 [] (.K [] 5 .U (.A 56 [3] (.A 103 [3] (.K [13] 3 (.A 127 [] (.K [] 7 .U (.A 208 [5] (.A 416 [3] (.A 823 [7] (.K [103] 3 (.A 1648 [3,5] (.A 3296 [3,23] (.A 6592 [3,29] (.A 8191 [] (.K [] 13 (.A 16381 [3] (.K [8191] 1 (.A 32764 [3,5,181] (.A 65528 [3,7] (.A 131056 [3,7] (.A 131071 [] (.K [] 17 (.A 262144 [3,11] (.A 524287 [3,5,19] (.K [] 19 (.A 1048573 [3,13] (.K [524287] 1 (.A 1685503 [3] (.K [823] 11 (.A 3371008 [3,5,7,233] (.A 4194271 [3] (.K [131071] 5 (.A 8388544 [3,7] .T) (.A 6742016 [3] .T)))) (.A 2097148 [3,5,233] (.A 4194271 [3,7] (.K [131071] 5 .T (.A 4194296 [3] .T)))))) (.A 1048576 [3] (.A 1685503 [] (.K [823] 11 (.A 3371008 [3,5,7,233] .T) (.A 2097152 [3,7,233] (.A 4194271 [3] (.K [131071] 5 .T (.A 4194304 [3,5] .T))))))))) (.A 524288 [] (.A 1048576 [3,13] (.A 1685503 [] (.K [823] 11 (.A 3371008 [3,5,7,233] .T) (.A 2097152 [3,7,233] .T)))))))) (.A 262112 [3] (.A 524224 [3,5,19] (.A 524287 [] (.K [] 19 (.A 1048573 [3] (.K [524287] 1 .T (.A 1048576 [3] .T))) (.A 1048448 [3] .T)))))))))) (.A 16384 [3] (.A 32768 [3,5,7] (.A 65536 [3,7] (.A 131071 [3,7] (.K [] 17 (.A 262111 [3] (.K [8191] 5 .T (.A 262144 [3,11] .T))) (.A 131072 [] .T)))))))) (.A 13184 [3] (.A 26368 [3,5] (.A 52736 [3,7] .T)))))))) (.A 832 [] (.A 1664 [3] (.A 3328 [5,23] (.A 6656 [3] .T)))))))))) (.A 112 [] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 512 [3,5,7] (.A 1024 [3,5] (.A 1663 [2] (.K [13] 7 (.A 3328 [3,5,23] (.A 6656 [3,17] .T)) (.A 2048 [3,23] (.A 3301 [] (.K [13,127] 1 .T (.A 4096 [3,17] .T))))))))) (.A 224 [3] (.A 448 [3,5] (.A 896 [3,7] .T)))))))))))) (.A 16 [3] (.A 31 [3] (.K [] 5 (.A 61 [5] (.K [31] 1 (.A 124 [3,11] (.A 127 [] (.K [] 7 (.A 223 [] (.K [7] 5 (.A 448 [3,5,11] (.A 487 [] (.K [61] 3 .T (.A 896 [3,7] .T)))) (.A 256 [3,11] (.A 487 [2,3] (.K [61] 3 .T (.A 512 [3,7] .T)))))) (.A 223 [] (.K [7] 5 (.A 448 [3,5] .T) (.A 248 [3] (.A 487 [2,3] (.K [61] 3 .T (.A 496 [] .T))))))))) (.A 64 [3] (.A 127 [3] (.K [] 7 (.A 223 [2] (.K [7] 5 (.A 448 [3,5,11,13] .T) (.A 256 [3,11,13] .T))) (.A 128 [] (.A 223 [2] (.K [7] 5 .T (.A 256 [3,13] .T))))))))) (.A 32 [] (.A 64 [3,5] (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))))) (.A 12 [] (.A 24 [3] .T)))) (.A 7 [] (.K [] 3 (.A 11 [] (.K [3] 2 (.A 13 [] (.K [7] 1 (.A 28 [3,5] (.A 31 [] (.K [] 5 (.A 43 [] (.K [11] 2 (.A 61 [3] (.K [31] 1 (.A 103 [3,5] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] (.A 487 [3,7] (.K [61] 3 (.A 823 [3,7] (.K [103] 3 .T (.A 976 [7] .T))) (.A 512 [3,7] (.A 823 [3] (.K [103] 3 .T (.A 1024 [3,5] .T))))))) (.A 208 [3,5] (.A 416 [3,7] .T)))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 487 [5,7] (.K [61] 3 .T (.A 512 [3,7] .T)))) (.A 248 [3] (.A 487 [3,5,7] (.K [61] 3 .T (.A 496 [] .T))))))))) (.A 88 [3,5] (.A 103 [] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] (.A 512 [3,7] .T)) (.A 208 [3,5] (.A 416 [3,7,13] .T)))) (.A 127 [3] (.K [] 7 (.A 256 [3,11,13] .T) (.A 176 [3] .T)))))))) (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] .T) (.A 208 [5] .T))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [2,3,5,11] .T) (.A 248 [2,3,5] .T)))))) (.A 64 [3] (.A 103 [3] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] .T) (.A 208 [5] .T))) (.A 127 [3] (.K [] 7 (.A 256 [2,3,5,11,13] .T) (.A 128 [] .T)))))))))) (.A 43 [] (.K [11] 2 (.A 88 [3,5] .T) (.A 56 [3] (.A 103 [3] (.K [13] 3 .T (.A 112 [] .T))))))))) (.A 24 [3] (.A 31 [3] (.K [] 5 (.A 43 [] (.K [11] 2 (.A 61 [5] (.K [31] 1 (.A 124 [3,5,11] .T) (.A 88 [3,5] .T))) (.A 61 [5] (.K [31] 1 (.A 124 [2,3,11] .T) (.A 64 [3] .T))))) (.A 43 [] (.K [11] 2 .T (.A 48 [] .T)))))))) (.A 13 [] (.K [7] 1 (.A 23 [3] (.K [3] 3 (.A 31 [5] (.K [] 5 (.A 61 [3] (.K [31] 1 (.A 103 [3,7] (.K [13] 3 .T (.A 124 [11] .T))) (.A 64 [3] (.A 103 [7] (.K [13] 3 .T (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))) (.A 48 [3] .T))) (.A 28 [5] (.A 31 [] (.K [] 5 (.A 47 [2] (.K [3] 4 (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 .T (.A 124 [11] .T))) (.A 96 [3] .T))) (.A 61 [3] (.K [31] 1 (.A 103 [3,5,7] (.K [13] 3 .T (.A 124 [11] .T))) (.A 64 [3] .T))))) (.A 47 [2] (.K [3] 4 .T (.A 56 [3] .T)))))))) (.A 16 [3] (.A 23 [2] (.K [3] 3 (.A 31 [3] (.K [] 5 (.A 61 [3,5] (.K [31] 1 .T (.A 64 [3] .T))) (.A 48 [3] .T))) (.A 31 [3] (.K [] 5 .T (.A 32 [] .T)))))))))) (.A 8 [] (.A 11 [] (.K [3] 2 (.A 24 [3] .T) (.A 16 [3] .T)))))))) (.A 6 [] (.A 7 [] (.K [] 3 .T (.A 12 [] .T)))))

set_option maxRecDepth 100000 in
theorem cert1_ok : gcheck P1 cert1 [] 1 1 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert2_ok : gcheck P2 cert2 [] 1 1 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert3_ok : gcheck P3 cert3 [] 1 1 3 = true := by decide +kernel

end Gaps

end HargraveSourceGapsCert

section HargraveSourceGapsMain

/-! # Constrained gaps G1–G3, machine-checked -/

namespace Gaps

open ThmA

theorem gapG1 : GapG1 := by
  intro Q h h3
  have hex : ∀ x ∈ Q, P1.excl x = false := fun x hx =>
    beq_false_of_ne (fun e => h3 (e ▸ hx))
  rcases gcheck_sound P1 (by decide) (by decide) cert1 [] 1 1 3 cert1_ok Q h hex (inv0 h) with
    h1 | ⟨h2, _⟩
  · simpa [P1] using h1
  · exact absurd h2 (by decide)

theorem gapG2 : GapG2 := by
  intro Q h h5
  have hex : ∀ x ∈ Q, P2.excl x = false := fun x hx =>
    beq_false_of_ne (fun e => h5 (e ▸ hx))
  rcases gcheck_sound P2 (by decide) (by decide) cert2 [] 1 1 3 cert2_ok Q h hex (inv0 h) with
    h1 | ⟨h2, _⟩
  · simpa [P2] using h1
  · exact absurd h2 (by decide)

theorem gapG3 : GapG3 := by
  intro Q h h5
  have hex : ∀ x ∈ Q, P3.excl x = false := fun x hx =>
    beq_false_of_ne (fun e => h5 x hx (Nat.dvd_of_mod_eq_zero e))
  rcases gcheck_sound P3 (by decide) (by decide) cert3 [] 1 1 3 cert3_ok Q h hex (inv0 h) with
    h1 | ⟨_, h2⟩
  · left
    simpa [P3] using h1
  · exact Or.inr h2

end Gaps

end HargraveSourceGapsMain

section HargraveSourcePeel

/-!
# Peeling lemma (parts (a), (d)) and Theorem D (dichotomy) — solve-attempt/PROOFS.txt §2, §8

For `n` with prime factors `P`:
* `S n`  : odd primes `p` with `v_p(n) = 1`;
* `Kp n` : odd primes `p` with `v_p(n) ≥ 2` (the primes of the repeated part `K`);
* `Q0 n` : members `q ∈ S` such that some prime of `Kp` divides `q + 1`;
* `U n`  : the smallest subset of `S` containing `Q0` and closed under "parent in `S`"
           (`W` is parent-closed if `w ∈ W`, `p ∈ S`, `w ∣ p + 1` imply `p ∈ W`);
* `T n`  : `S \ U` (the peeled core);
* `kernelWeight n = ∏_{p ∈ P \ T} (1 + 1/p^(v_p n))`, i.e. `(1 + 2^-a) ρ(K) ρ(U)` with `a = v₂(n)`.

Proved for unitary perfect `n`:
* `peel_closed` (PL(a)): `T n` is a closed squarefree configuration (`ThmA.Closed`);
* `peel_eq` (PL(d)): `kernelWeight n * ρ(T n) = 2`;
* `theoremD`: `kernelWeight n ≥ 1131/1126`, or (`3 ∥ n`, `5 ∥ n`, `4 ∣ a`, and every prime `p ≡ 2 (mod 3)`
  dividing `F_{v₂(a)}` has `v_p(n) ≥ 2` and even).
-/

namespace Peel

open ThmA (Closed rho IsUnitaryPerfect)
open UPN (sigmaStar)

/-! ## The product formula for `σ*` -/

theorem sigmaStar_one : sigmaStar 1 = 1 := by decide

theorem sigmaStar_mul' (x y : ℕ) (h : Nat.Coprime x y) :
    sigmaStar (x * y) = sigmaStar x * sigmaStar y := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have : y = 1 := Nat.coprime_zero_left _ |>.1 h
    subst this
    simp [sigmaStar_one]
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · have : x = 1 := Nat.coprime_zero_right _ |>.1 h
    subst this
    simp [sigmaStar_one]
  exact UPN.sigmaStar_mul h hx hy

theorem sigmaStar_eq_prod {n : ℕ} (hn : n ≠ 0) :
    sigmaStar n = ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
  rw [Nat.multiplicative_factorization sigmaStar sigmaStar_mul' sigmaStar_one hn]
  unfold Finsupp.prod
  rw [Nat.support_factorization]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  exact UPN.sigmaStar_prime_pow hpp (hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp))

theorem prod_pow_eq {n : ℕ} (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  unfold Finsupp.prod at h
  rw [Nat.support_factorization] at h
  exact h

/-! ## Definitions -/

section defs
variable (n : ℕ)

def S : Finset ℕ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)

def Kp : Finset ℕ := n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)

def Q0 : Finset ℕ := (S n).filter (fun q => ∃ p ∈ Kp n, p ∣ q + 1)

def ParentClosed (W : Finset ℕ) : Prop := ∀ w ∈ W, ∀ p ∈ S n, w ∣ p + 1 → p ∈ W

noncomputable def U : Finset ℕ := by
  classical
  exact (S n).filter (fun u => ∀ W ⊆ S n, Q0 n ⊆ W → ParentClosed n W → u ∈ W)

noncomputable def T : Finset ℕ := S n \ U n

noncomputable def kernelWeight : ℚ :=
  ∏ p ∈ n.primeFactors \ T n, (1 + 1 / ((p : ℚ) ^ n.factorization p))

end defs

variable {n : ℕ}

theorem mem_S {p : ℕ} : p ∈ S n ↔ p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 := by
  unfold S
  rw [Finset.mem_filter]

theorem U_sub : U n ⊆ S n := by
  classical
  unfold U
  exact Finset.filter_subset _ _

theorem Q0_sub_U : Q0 n ⊆ U n := by
  classical
  intro q hq
  unfold U
  rw [Finset.mem_filter]
  exact ⟨Finset.filter_subset _ _ hq, fun W _ hQW _ => hQW hq⟩

theorem U_closed : ParentClosed n (U n) := by
  classical
  intro w hw p hp hd
  unfold U at hw ⊢
  rw [Finset.mem_filter] at hw ⊢
  exact ⟨hp, fun W hWS hQW hcl => hcl w (hw.2 W hWS hQW hcl) p hp hd⟩

theorem T_sub_S : T n ⊆ S n := Finset.sdiff_subset

theorem mem_T_iff {q : ℕ} : q ∈ T n ↔ q ∈ S n ∧ q ∉ U n := Finset.mem_sdiff

theorem T_prime {q : ℕ} (hq : q ∈ T n) : q.Prime ∧ q ≠ 2 ∧ n.factorization q = 1 := by
  have h := mem_S.1 (T_sub_S hq)
  exact ⟨Nat.prime_of_mem_primeFactors h.1, h.2.1, h.2.2⟩

/-! ## PL(a): the core `T` is closed -/

section perfect
variable (hn : IsUnitaryPerfect n)
include hn

theorem T_child {q r : ℕ} (hq : q ∈ T n) (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ q + 1) : r ∈ T n := by
  have hn0 : 0 < n := hn.2
  have hsig := UPN.sigmaStar_of_perfect hn
  obtain ⟨hqp, hq2, hq1⟩ := T_prime hq
  have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors (mem_S.1 (T_sub_S hq)).1
  have h1 := UPN.comp_dvd hn0 hqp hqn
  rw [hq1, pow_one, hsig] at h1
  have hrn : r ∣ n := by
    have h2 := hd.trans h1
    exact (Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes hr Nat.prime_two).2 hr2) h2)
  have hv : 1 ≤ n.factorization r := hr.factorization_pos_of_dvd hn0.ne' hrn
  have hmemP : r ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hr, hrn, hn0.ne'⟩
  have hv1 : n.factorization r = 1 := by
    by_contra hne
    have hK : r ∈ Kp n := by
      unfold Kp
      rw [Finset.mem_filter]
      exact ⟨hmemP, hr2, by omega⟩
    have hQ : q ∈ Q0 n := by
      unfold Q0
      rw [Finset.mem_filter]
      exact ⟨T_sub_S hq, r, hK, hd⟩
    exact (mem_T_iff.1 hq).2 (Q0_sub_U hQ)
  have hrS : r ∈ S n := mem_S.2 ⟨hmemP, hr2, hv1⟩
  refine mem_T_iff.2 ⟨hrS, fun hrU => ?_⟩
  exact (mem_T_iff.1 hq).2 (U_closed r hrU q (T_sub_S hq) hd)

theorem prodT_dvd : ∏ p ∈ T n, (p + 1) ∣ 2 * n := by
  have hn0 : 0 < n := hn.2
  rw [← UPN.sigmaStar_of_perfect hn, sigmaStar_eq_prod hn0.ne']
  have hsub : T n ⊆ n.primeFactors := fun p hp => (mem_S.1 (T_sub_S hp)).1
  have e : ∏ p ∈ T n, (p + 1) = ∏ p ∈ T n, (p ^ n.factorization p + 1) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [(T_prime hp).2.2, pow_one]
  rw [e]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hsub

/-- the odd part of `∏_{q ∈ T} (q+1)` divides `∏_{q ∈ T} q` -/
theorem odd_part_dvd {B M : ℕ} (hModd : Odd M) (hN : ∏ p ∈ T n, (p + 1) = 2 ^ B * M) :
    M ∣ ∏ p ∈ T n, p := by
  have hM0 : M ≠ 0 := by
    rintro rfl
    simp at hModd
  have hMN : M ∣ ∏ p ∈ T n, (p + 1) := by rw [hN]; exact dvd_mul_left _ _
  have hM2n : M ∣ 2 * n := hMN.trans (prodT_dvd hn)
  -- every prime factor of `M` is in `T`
  have hpf : M.primeFactors ⊆ T n := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrM := Nat.dvd_of_mem_primeFactors hr
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hModd) (even_iff_two_dvd.2 hrM)
    obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finsetProd_iff hrp.prime _).1 (hrM.trans hMN)
    exact T_child hn hq hrp hr2 hrq
  -- `M` is squarefree
  have hsq : Squarefree M := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro r hr hrr
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hModd) (even_iff_two_dvd.2 ((dvd_mul_right 2 2).trans hrr))
    have hrT : r ∈ T n := hpf (Nat.mem_primeFactors.2 ⟨hr, (dvd_mul_right r r).trans hrr, hM0⟩)
    have hr2M : r ^ 2 ∣ M := by simpa only [pow_two] using hrr
    have h1 : r ^ 2 ∣ n := by
      exact Nat.Coprime.dvd_of_dvd_mul_left
        (Nat.Coprime.pow_left 2 ((Nat.coprime_primes hr Nat.prime_two).2 hr2))
        (hr2M.trans hM2n)
    have h2 := (hr.pow_dvd_iff_le_factorization hn.2.ne').1 h1
    rw [(T_prime hrT).2.2] at h2
    omega
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hpf

/-- PL(a): the peeled core is a closed squarefree configuration. -/
theorem peel_closed : Closed (T n) := by
  refine ⟨fun p hp => ⟨(T_prime hp).1, (T_prime hp).2.1⟩, ?_⟩
  have hN0 : ∏ p ∈ T n, (p + 1) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun p _ => Nat.succ_ne_zero p)
  obtain ⟨B, M, hModd, hN⟩ := Nat.exists_eq_two_pow_mul_odd hN0
  refine ⟨B, ?_⟩
  rw [hN]
  exact mul_dvd_mul_left _ (odd_part_dvd hn hModd hN)

/-- PL(d): `kernelWeight n * ρ(T n) = 2`. -/
theorem peel_eq : kernelWeight n * rho (T n) = 2 := by
  have hn0 : 0 < n := hn.2
  have hsig := UPN.sigmaStar_of_perfect hn
  rw [sigmaStar_eq_prod hn0.ne'] at hsig
  conv_rhs at hsig => rw [← prod_pow_eq hn0.ne']
  have hpos : ∀ p ∈ n.primeFactors, (0 : ℚ) < (p : ℚ) ^ n.factorization p := fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  -- the full product is 2
  have hall : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = 2 := by
    have e1 : ∀ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ n.factorization p))
        = (((p ^ n.factorization p + 1 : ℕ) : ℚ)) / (((p ^ n.factorization p : ℕ) : ℚ)) := by
      intro p hp
      have h := hpos p hp
      push_cast
      field_simp
    rw [Finset.prod_congr rfl e1, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hsig]
    have hD : (0 : ℚ) < ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) := by
      exact_mod_cast Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
    rw [Nat.cast_mul, Nat.cast_two, mul_div_assoc, div_self hD.ne', mul_one]
  have hsub : T n ⊆ n.primeFactors := fun p hp => (mem_S.1 (T_sub_S hp)).1
  have hsplit := Finset.prod_sdiff (f := fun p : ℕ => (1 + 1 / ((p : ℚ) ^ n.factorization p))) hsub
  rw [hall] at hsplit
  have hT : ∏ p ∈ T n, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = rho (T n) := by
    unfold rho
    apply Finset.prod_congr rfl
    intro p hp
    rw [(T_prime hp).2.2, pow_one]
  rw [hT] at hsplit
  unfold kernelWeight
  exact hsplit

theorem kernelWeight_ge_one : 1 ≤ kernelWeight n := by
  unfold kernelWeight
  apply ThmA.one_le_prod
  intro p _
  have : (0 : ℚ) ≤ 1 / ((p : ℚ) ^ n.factorization p) := by positivity
  linarith

/-- if `ρ(T) ≤ 2 - 10/1131` then the kernel is heavy -/
theorem heavy_of_gap (h : rho (T n) ≤ 2 - 10 / 1131) : kernelWeight n ≥ 1131 / 1126 := by
  have he := peel_eq hn
  have hk := kernelWeight_ge_one hn
  have hr0 : 0 ≤ rho (T n) := ThmA.rho_nonneg _
  have h1 : kernelWeight n * (2 - 10 / 1131) ≥ 2 := by
    calc kernelWeight n * (2 - 10 / 1131) ≥ kernelWeight n * rho (T n) :=
          mul_le_mul_of_nonneg_left h (by linarith)
      _ = 2 := he
  rw [ge_iff_le, div_le_iff₀ (by norm_num)]
  nlinarith

end perfect

/-! ## Theorem D -/

def TheoremD : Prop :=
  ∀ n : ℕ, IsUnitaryPerfect n →
    kernelWeight n ≥ 1131 / 1126 ∨
    (n.factorization 3 = 1 ∧ n.factorization 5 = 1 ∧ 4 ∣ n.factorization 2 ∧
      ∀ p, p.Prime → p ∣ Nat.fermatNumber ((n.factorization 2).factorization 2) → p % 3 = 2 →
        2 ≤ n.factorization p ∧ Even (n.factorization p))

theorem theoremD : TheoremD := by
  intro n hn
  have hcl := peel_closed hn
  have he := peel_eq hn
  have hk := kernelWeight_ge_one hn
  have hr0 : 0 ≤ rho (T n) := ThmA.rho_nonneg _
  have hle2 : rho (T n) ≤ 2 := by nlinarith
  by_cases h3 : 3 ∈ T n
  · by_cases h5 : 5 ∈ T n
    · by_cases hpar : ∀ p ∈ T n, ¬ 5 ∣ p + 1
      · left
        apply heavy_of_gap hn
        rcases Gaps.gapG3 _ hcl hpar with h | h
        · exact h
        · exact absurd hle2 (not_le.2 h)
      · right
        push_neg at hpar
        obtain ⟨p, hp, h5p⟩ := hpar
        have hv3 := (T_prime h3).2.2
        have hv5 := (T_prime h5).2.2
        obtain ⟨hpp, hp2, hpv⟩ := T_prime hp
        have hn0 : 0 < n := hn.2
        have h5a : ¬ 5 ∣ 2 ^ n.factorization 2 + 1 := by
          intro h5d
          have ha : 1 ≤ n.factorization 2 := by
            by_contra hc
            have : n.factorization 2 = 0 := by omega
            rw [this] at h5d
            omega
          have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
          have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors (mem_S.1 (T_sub_S hp)).1
          have hd := UPN.comp2_dvd hn0 Nat.prime_two hpp h2n hpn (Ne.symm hp2)
          rw [hpv, pow_one, UPN.sigmaStar_of_perfect hn] at hd
          have h25 : 25 ∣ 2 * n := (mul_dvd_mul h5d h5p).trans hd
          have h25n : 5 ^ 2 ∣ n :=
            Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime (5 ^ 2) 2) (by norm_num; exact h25)
          have := (Nat.prime_five.pow_dvd_iff_le_factorization hn0.ne').1 h25n
          omega
        obtain ⟨_, _, _, _, h4⟩ := UPN.lemma35 n hn hv3 hv5
        obtain ⟨ha4, _, hF, _⟩ := h4 h5a
        refine ⟨hv3, hv5, ha4, fun q hq hqF hq3 => ?_⟩
        obtain ⟨h1, h2, _, _⟩ := hF q hq hqF hq3
        exact ⟨h1, h2⟩
    · left
      apply heavy_of_gap hn
      have := Gaps.gapG2 _ hcl h5
      linarith
  · left
    apply heavy_of_gap hn
    have := Gaps.gapG1 _ hcl h3
    linarith

end Peel

end HargraveSourcePeel

section HargraveSourceThmB

/-!
# Two-adic gap and Theorem B (solve-attempt/PROOFS.txt §4, §5)

For unitary perfect `n` with `a = v₂(n)` and at least one repeated odd prime (`Kp n ≠ ∅`), with
`kernelRho n = ρ(K) ρ(U) = ∏_{p ∈ Kp} (1 + p^(-v_p n)) · ∏_{p ∈ U} (1 + 1/p)`:

* `two_dvd` : `n` is even;
* `kernelWeight_eq` : `kernelWeight n = (1 + 2^-a) · kernelRho n`;
* `B_le` : the 2-adic valuation `B_T` of `∏_{q ∈ T} (q+1)` is at most `a`;
* `twoAdicGap` (§4) : `kernelRho n ≥ 1 + 1/(2^a + 1)`;
* `theoremB` (§5) : `kernelRho n ≥ 1 + 1/(2^36 + 1)` (uses Theorem A, `ThmA.theoremA`).
-/

namespace Peel

open ThmA (Closed rho IsUnitaryPerfect)
open UPN (sigmaStar)

noncomputable def kernelRho (n : ℕ) : ℚ :=
  (∏ p ∈ Kp n, (1 + 1 / ((p : ℚ) ^ n.factorization p))) * rho (U n)

variable {n : ℕ}

theorem mem_Kp {p : ℕ} : p ∈ Kp n ↔ p ∈ n.primeFactors ∧ p ≠ 2 ∧ 2 ≤ n.factorization p := by
  unfold Kp
  rw [Finset.mem_filter]

section perfect
variable (hn : IsUnitaryPerfect n)
include hn

theorem two_dvd : 2 ∣ n := by
  by_contra h2
  have hn0 : 0 < n := hn.2
  have hsig := UPN.sigmaStar_of_perfect hn
  have hodd : ∀ p ∈ n.primeFactors, p ≠ 2 := fun p hp he =>
    h2 (he ▸ Nat.dvd_of_mem_primeFactors hp)
  by_cases hc : 1 < n.primeFactors.card
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hc
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqq := Nat.prime_of_mem_primeFactors hq
    have hd := UPN.comp2_dvd hn0 hpp hqq (Nat.dvd_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hq) hpq
    rw [hsig] at hd
    have e1 : Even (p ^ n.factorization p + 1) :=
      ((hpp.odd_of_ne_two (hodd p hp)).pow).add_one
    have e2 : Even (q ^ n.factorization q + 1) :=
      ((hqq.odd_of_ne_two (hodd q hq)).pow).add_one
    have h4 : 2 * 2 ∣ 2 * n :=
      (mul_dvd_mul (even_iff_two_dvd.1 e1) (even_iff_two_dvd.1 e2)).trans hd
    omega
  · have hpr := prod_pow_eq hn0.ne'
    rw [sigmaStar_eq_prod hn0.ne'] at hsig
    rcases Nat.lt_or_ge n.primeFactors.card 1 with h0 | h1
    · have he : n.primeFactors = ∅ := Finset.card_eq_zero.1 (by omega)
      rw [he, Finset.prod_empty] at hsig hpr
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (show n.primeFactors.card = 1 by omega)
      have hpm : p ∈ n.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
      rw [hp, Finset.prod_singleton] at hsig hpr
      have hpp := Nat.prime_of_mem_primeFactors hpm
      have hpn := Nat.le_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpm)
      have := hpp.two_le
      omega

theorem kernelWeight_eq :
    kernelWeight n = (1 + 1 / (2 : ℚ) ^ n.factorization 2) * kernelRho n := by
  have hn0 : 0 < n := hn.2
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, two_dvd hn, hn0.ne'⟩
  have hset : n.primeFactors \ T n = insert 2 (Kp n ∪ U n) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨hp, hpT⟩
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · right
        have hv : 1 ≤ n.factorization p := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
          hn0.ne' (Nat.dvd_of_mem_primeFactors hp)
        by_cases hv2 : 2 ≤ n.factorization p
        · exact Or.inl (mem_Kp.2 ⟨hp, hp2, hv2⟩)
        · right
          have hS : p ∈ S n := mem_S.2 ⟨hp, hp2, by omega⟩
          by_contra hU
          exact hpT (mem_T_iff.2 ⟨hS, hU⟩)
    · rintro (rfl | hK | hU)
      · exact ⟨h2, fun hT => (T_prime hT).2.1 rfl⟩
      · obtain ⟨hp, _, hv⟩ := mem_Kp.1 hK
        refine ⟨hp, fun hT => ?_⟩
        rw [(T_prime hT).2.2] at hv
        omega
      · exact ⟨(mem_S.1 (U_sub hU)).1, fun hT => (mem_T_iff.1 hT).2 hU⟩
  have h2n : 2 ∉ Kp n ∪ U n := by
    rw [Finset.mem_union]
    rintro (h | h)
    · exact (mem_Kp.1 h).2.1 rfl
    · exact (mem_S.1 (U_sub h)).2.1 rfl
  have hdisj : Disjoint (Kp n) (U n) := by
    rw [Finset.disjoint_left]
    intro p hK hU
    have h1 := (mem_Kp.1 hK).2.2
    rw [(mem_S.1 (U_sub hU)).2.2] at h1
    omega
  unfold kernelWeight kernelRho
  rw [hset, Finset.prod_insert h2n, Finset.prod_union hdisj]
  have hU : ∏ p ∈ U n, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = rho (U n) := by
    unfold rho
    apply Finset.prod_congr rfl
    intro p hp
    rw [(mem_S.1 (U_sub hp)).2.2, pow_one]
  rw [hU]
  push_cast
  ring

theorem B_le {B M : ℕ} (hK : (Kp n).Nonempty) (hN : ∏ p ∈ T n, (p + 1) = 2 ^ B * M) :
    B ≤ n.factorization 2 := by
  have hn0 : 0 < n := hn.2
  obtain ⟨p, hp⟩ := hK
  obtain ⟨hpP, hp2, hpv⟩ := mem_Kp.1 hp
  have hpT : p ∉ T n := fun hT => by
    rw [(T_prime hT).2.2] at hpv
    omega
  have hsub : insert p (T n) ⊆ n.primeFactors := by
    intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hpP
    · exact (mem_S.1 (T_sub_S hq)).1
  have hd : ∏ q ∈ insert p (T n), (q ^ n.factorization q + 1) ∣ 2 * n := by
    rw [← UPN.sigmaStar_of_perfect hn, sigmaStar_eq_prod hn0.ne']
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [Finset.prod_insert hpT] at hd
  have hT : ∏ q ∈ T n, (q ^ n.factorization q + 1) = ∏ q ∈ T n, (q + 1) := by
    apply Finset.prod_congr rfl
    intro q hq
    rw [(T_prime hq).2.2, pow_one]
  rw [hT, hN] at hd
  have hev : 2 ∣ p ^ n.factorization p + 1 :=
    even_iff_two_dvd.1 (((Nat.prime_of_mem_primeFactors hpP).odd_of_ne_two hp2).pow).add_one
  have h1 : 2 * 2 ^ B ∣ 2 * n :=
    (mul_dvd_mul hev (dvd_mul_right (2 ^ B) M)).trans hd
  have h2 : 2 ^ B ∣ n := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hn0.ne').1 h2

theorem kernelRho_gt_one (hK : (Kp n).Nonempty) : 1 < kernelRho n := by
  obtain ⟨p, hp⟩ := hK
  have hpP := (mem_Kp.1 hp).1
  have hpos : (0 : ℚ) < (p : ℚ) ^ n.factorization p := by
    have := (Nat.prime_of_mem_primeFactors hpP).pos
    positivity
  have hf : ∀ q ∈ Kp n, (1 : ℚ) ≤ 1 + 1 / ((q : ℚ) ^ n.factorization q) := fun q _ => by
    have : (0 : ℚ) ≤ 1 / ((q : ℚ) ^ n.factorization q) := by positivity
    linarith
  have h1 : 1 < 1 + 1 / ((p : ℚ) ^ n.factorization p) := by
    have : (0 : ℚ) < 1 / ((p : ℚ) ^ n.factorization p) := by positivity
    linarith
  have hrest := ThmA.one_le_prod ((Kp n).erase p) _ (fun q hq => hf q (Finset.mem_of_mem_erase hq))
  have hprod : 1 < ∏ q ∈ Kp n, (1 + 1 / ((q : ℚ) ^ n.factorization q)) := by
    rw [← Finset.mul_prod_erase _ _ hp]
    nlinarith
  have hU : 1 ≤ rho (U n) := ThmA.one_le_prod _ _ (fun q _ => by
    have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith)
  unfold kernelRho
  nlinarith

/-- §4, two-adic gap: `ρ(K) ρ(U) ≥ 1 + 1/(2^a + 1)`. -/
theorem twoAdicGap (hK : (Kp n).Nonempty) :
    kernelRho n ≥ 1 + 1 / ((2 : ℚ) ^ n.factorization 2 + 1) := by
  set a := n.factorization 2 with ha
  have hn0 : 0 < n := hn.2
  have he := peel_eq hn
  rw [kernelWeight_eq hn] at he
  have hkr := kernelRho_gt_one hn hK
  -- `∏_T (q+1) = 2^B M`, `M ∣ ∏_T q = M R`
  have hN0 : ∏ p ∈ T n, (p + 1) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun p _ => Nat.succ_ne_zero p)
  obtain ⟨B, M, hModd, hN⟩ := Nat.exists_eq_two_pow_mul_odd hN0
  obtain ⟨R, hR⟩ := odd_part_dvd hn hModd hN
  have hBa := B_le hn hK hN
  have hTpos : ∀ p ∈ T n, 0 < p := fun p hp => (T_prime hp).1.pos
  have hD0 : 0 < ∏ p ∈ T n, p := Finset.prod_pos hTpos
  have hM0 : 0 < M := hModd.pos
  have hR0 : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · rw [h0, mul_zero] at hR
      omega
    · exact h0
  -- `ρ(T) = 2^B / R`
  have hrho : rho (T n) = (2 : ℚ) ^ B / R := by
    rw [ThmA.rho_eq_div _ hTpos, hN, hR]
    push_cast
    have : (M : ℚ) ≠ 0 := by exact_mod_cast hM0.ne'
    field_simp
  rw [hrho] at he
  have hx : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have hRq : (0 : ℚ) < (R : ℚ) := by exact_mod_cast hR0
  have hb : (0 : ℚ) < (2 : ℚ) ^ B := by positivity
  -- the equation without denominators: `kr (2^a + 1) 2^B = 2 · 2^a · R`
  have he2 : kernelRho n * ((2 : ℚ) ^ a + 1) * 2 ^ B = 2 * 2 ^ a * R := by
    field_simp at he
    linarith
  -- strictness: `(2^a + 1) 2^B < 2^(a+1) R`
  have hlt : ((2 : ℚ) ^ a + 1) * 2 ^ B < 2 * 2 ^ a * R := by
    rw [← he2]
    have : (0 : ℚ) < ((2 : ℚ) ^ a + 1) * 2 ^ B := by positivity
    nlinarith
  have hltN : (2 ^ a + 1) * 2 ^ B < 2 * 2 ^ a * R := by exact_mod_cast hlt
  -- integrality: `(2^a + 2) 2^B ≤ 2^(a+1) R`
  have hsplit : 2 * 2 ^ a = 2 ^ B * 2 ^ (a + 1 - B) := by
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  have hle : (2 ^ a + 2) * 2 ^ B ≤ 2 * 2 ^ a * R := by
    rw [hsplit] at hltN ⊢
    have h1 : 2 ^ B * (2 ^ a + 1) < 2 ^ B * (2 ^ (a + 1 - B) * R) := by
      rw [mul_comm (2 ^ B) (2 ^ a + 1)]
      calc (2 ^ a + 1) * 2 ^ B < 2 ^ B * 2 ^ (a + 1 - B) * R := hltN
        _ = 2 ^ B * (2 ^ (a + 1 - B) * R) := by ring
    have h2 := Nat.lt_of_mul_lt_mul_left h1
    have h3 : 2 ^ B * (2 ^ a + 2) ≤ 2 ^ B * (2 ^ (a + 1 - B) * R) :=
      Nat.mul_le_mul_left _ (by omega)
    calc (2 ^ a + 2) * 2 ^ B = 2 ^ B * (2 ^ a + 2) := by ring
      _ ≤ 2 ^ B * (2 ^ (a + 1 - B) * R) := h3
      _ = 2 ^ B * 2 ^ (a + 1 - B) * R := by ring
  have hleQ : ((2 : ℚ) ^ a + 2) * 2 ^ B ≤ 2 * 2 ^ a * R := by exact_mod_cast hle
  -- conclude
  have hx1 : (0 : ℚ) < (2 : ℚ) ^ a + 1 := by positivity
  rw [ge_iff_le, show (1 : ℚ) + 1 / ((2 : ℚ) ^ a + 1) = ((2 : ℚ) ^ a + 2) / ((2 : ℚ) ^ a + 1) by
    field_simp; ring, div_le_iff₀ hx1]
  by_contra hc
  push_neg at hc
  have := mul_lt_mul_of_pos_right hc hb
  nlinarith

/-- Theorem B: `ρ(K) ρ(U) ≥ 1 + 1/(2^36 + 1)` whenever `n` has a repeated odd prime. -/
theorem theoremB (hK : (Kp n).Nonempty) : kernelRho n ≥ 1 + 1 / ((2 : ℚ) ^ 36 + 1) := by
  set a := n.factorization 2 with ha
  by_cases ha36 : a ≤ 36
  · have h1 := twoAdicGap hn hK
    rw [← ha] at h1
    have h2 : (2 : ℚ) ^ a ≤ 2 ^ 36 := pow_le_pow_right₀ (by norm_num) ha36
    have h3 : 1 / ((2 : ℚ) ^ 36 + 1) ≤ 1 / ((2 : ℚ) ^ a + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  · have he := peel_eq hn
    rw [kernelWeight_eq hn] at he
    rw [← ha] at he
    have hkr := kernelRho_gt_one hn hK
    have hx : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
    have hw : (1 : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ a := by
      have : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ a := by positivity
      linarith
    have hr1 : 1 ≤ rho (T n) := ThmA.one_le_prod _ _ (fun q _ => by
      have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      linarith)
    have hw1 : 1 < (1 + 1 / (2 : ℚ) ^ a) * kernelRho n := by nlinarith
    have hlt : rho (T n) < 2 := by
      have := mul_lt_mul_of_pos_right hw1 (by linarith : (0 : ℚ) < rho (T n))
      linarith
    have hA := (ThmA.theoremA _ (peel_closed hn)).2.1 hlt
    -- `ρ(T) < 2 - c0`
    have hsmall : 1 / (2 : ℚ) ^ a ≤ 1 / 2 ^ 37 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hprod : (1 + 1 / (2 : ℚ) ^ a) * kernelRho n * (2 - 1 / 17645000000) > 2 := by
      have hpos : (0 : ℚ) < (1 + 1 / (2 : ℚ) ^ a) * kernelRho n := by linarith
      have hlt' : rho (T n) < 2 - 1 / 17645000000 := by linarith
      have := mul_lt_mul_of_pos_left hlt' hpos
      linarith
    have hfin : (1 + 1 / (2 : ℚ) ^ 37) * kernelRho n * (2 - 1 / 17645000000) > 2 := by
      have hk0 : (0 : ℚ) ≤ kernelRho n * (2 - 1 / 17645000000) :=
        mul_nonneg (by linarith) (by norm_num)
      have e1 : (1 + 1 / (2 : ℚ) ^ a) * kernelRho n * (2 - 1 / 17645000000)
          = (1 + 1 / (2 : ℚ) ^ a) * (kernelRho n * (2 - 1 / 17645000000)) := by ring
      have e2 : (1 + 1 / (2 : ℚ) ^ 37) * kernelRho n * (2 - 1 / 17645000000)
          = (1 + 1 / (2 : ℚ) ^ 37) * (kernelRho n * (2 - 1 / 17645000000)) := by ring
      rw [e1] at hprod
      rw [e2]
      have := mul_le_mul_of_nonneg_right (by linarith : (1 + 1 / (2 : ℚ) ^ a) ≤ 1 + 1 / 2 ^ 37) hk0
      linarith
    by_contra hc
    push_neg at hc
    have h1 : (1 + 1 / (2 : ℚ) ^ 37) * kernelRho n * (2 - 1 / 17645000000)
        < (1 + 1 / (2 : ℚ) ^ 37) * (1 + 1 / (2 ^ 36 + 1)) * (2 - 1 / 17645000000) := by
      have hc' := mul_lt_mul_of_pos_left hc (by norm_num : (0 : ℚ) < 1 + 1 / (2 : ℚ) ^ 37)
      have := mul_lt_mul_of_pos_right hc' (by norm_num : (0 : ℚ) < 2 - 1 / 17645000000)
      linarith
    have h2 : (1 + 1 / (2 : ℚ) ^ 37) * (1 + 1 / (2 ^ 36 + 1)) * (2 - 1 / 17645000000) < 2 := by
      norm_num
    linarith

end perfect

end Peel

end HargraveSourceThmB

section HargraveSourceWeight

/-!
# Weight bounds W1, W2 (solve-attempt/PROOFS.txt §1 L3, §2 PL(b),(c), §3)

For a unitary perfect `n` (notation of `Peel.lean`, `ThmB.lean`):

* `w1` (W1): for a finite set `X` of integers `≥ 3` with `ρ(X) ≤ 2`, `∑_{r ∈ X} 1/r ≤ 502/625 (= 0.8032)`
  (from `log(1+x) ≥ 3 log(4/3) x` on `[0,1/3]`, concavity, and `625 log 2 ≤ 1506 log(4/3)`).
* `rhoU_le` (L3 + PL(b)): `ρ(U) ≤ ∏_{q ∈ Q0} (q+1)/(q-1)` (every `u ∈ U` lies on the parent chain of some `q ∈ Q0`,
  and a chain `x₀ < x₁ < …` with `x_{i+1} ≥ 2x_i - 1` has `∏ (1 + 1/x_i) ≤ (x₀+1)/(x₀-1)`).
* `w2` (W2, with exact constants; PL(c) is used in the form: `q ∈ Q0` has `q + 1 = 2^b v` with `v | K`-smooth, or
  `q + 1 ≥ 2 p₁ r` with `r` a prime of `S` dividing `q+1`, `r` determined by `q` injectively):
  `ρ(K) ρ(U) ≤ exp(∑_{p ∈ Kp} p⁻² + (2p₁/(p₁-1)) (∏_{p ∈ Kp} p/(p-1) - 1) + 0.8032/(p₁ - 1/3))`
  for every `p₁ ≥ 3` below all primes of `K` (in the paper `p₁ = min Kp`).
* `kernelRho_single`: for `Kp n = {z}`: `ρ(K)ρ(U) ≤ exp(z⁻² + 2z/(z-1)² + 0.8032/(z-1/3)) = 1 + η_max(z)`.

The paper bounds `ρ(U)` through the bottoms of `U` and roots of `T` (PL(b), PL(c)); here every member of `Q0` is used
(a superset of the bottoms), and the type-2 primes `r` are taken in `S` rather than in `roots(T)`, with W1 applied to `S`
(`ρ(S) ≤ 2`).  This gives the same constants.
-/

namespace Weight

open Peel ThmA Real
open UPN (sigmaStar)

/-! ## W1 -/

theorem log_ge_lin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 3) :
    3 * Real.log (4 / 3) * x ≤ Real.log (1 + x) := by
  have hc := strictConcaveOn_log_Ioi.concaveOn
  have h := hc.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (4 / 3 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (0 : ℝ) ≤ 1 - 3 * x by linarith) (show (0 : ℝ) ≤ 3 * x by linarith) (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at h
  have e : (1 - 3 * x) * 1 + 3 * x * (4 / 3) = 1 + x := by ring
  rw [e] at h
  linarith

set_option maxRecDepth 1000000 in
theorem key_const : 625 * Real.log 2 ≤ 1506 * Real.log (4 / 3) := by
  have h1 : (625 : ℝ) * Real.log 2 = Real.log (2 ^ 625) := by rw [Real.log_pow]; norm_num
  have h2 : (1506 : ℝ) * Real.log (4 / 3) = Real.log ((4 / 3) ^ 1506) := by rw [Real.log_pow]; norm_num
  rw [h1, h2]
  apply Real.log_le_log (by positivity)
  rw [div_pow, le_div_iff₀ (by positivity)]
  have h : (2 : ℕ) ^ 625 * 3 ^ 1506 ≤ 4 ^ 1506 := Nat.le_of_ble_eq_true rfl
  exact_mod_cast h

theorem rho_cast (X : Finset ℕ) : ((rho X : ℚ) : ℝ) = ∏ r ∈ X, (1 + 1 / (r : ℝ)) := by
  unfold rho
  push_cast
  rfl

/-- W1: `∑ 1/r ≤ 0.8032` for a set of integers `≥ 3` with `ρ ≤ 2`. -/
theorem w1 (X : Finset ℕ) (hX : ∀ r ∈ X, 3 ≤ r) (hρ : rho X ≤ 2) :
    ∑ r ∈ X, (1 : ℝ) / r ≤ 502 / 625 := by
  have hρ' : ∏ r ∈ X, (1 + 1 / (r : ℝ)) ≤ 2 := by
    rw [← rho_cast]
    exact_mod_cast hρ
  have hpos : ∀ r ∈ X, (0 : ℝ) < 1 + 1 / (r : ℝ) := fun r _ => by positivity
  have hlog : Real.log (∏ r ∈ X, (1 + 1 / (r : ℝ))) = ∑ r ∈ X, Real.log (1 + 1 / (r : ℝ)) :=
    Real.log_prod (fun r hr => (hpos r hr).ne')
  have hle : ∑ r ∈ X, Real.log (1 + 1 / (r : ℝ)) ≤ Real.log 2 := by
    rw [← hlog]
    exact Real.log_le_log (Finset.prod_pos hpos) hρ'
  have hlin : ∑ r ∈ X, 3 * Real.log (4 / 3) * (1 / (r : ℝ)) ≤ ∑ r ∈ X, Real.log (1 + 1 / (r : ℝ)) := by
    apply Finset.sum_le_sum
    intro r hr
    have h3 : (3 : ℝ) ≤ r := by exact_mod_cast hX r hr
    apply log_ge_lin (by positivity)
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  rw [← Finset.mul_sum] at hlin
  have hk : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hc := key_const
  have hS : 0 ≤ ∑ r ∈ X, (1 : ℝ) / r := Finset.sum_nonneg (fun r _ => by positivity)
  nlinarith

/-! ## Parent chains (L3) and `ρ(U) ≤ ∏_{q ∈ Q0} (q+1)/(q-1)` -/

/-- `p` is the parent of `q`, both in `S`. -/
def Par (n q p : ℕ) : Prop := q ∈ S n ∧ p ∈ S n ∧ q ∣ p + 1

/-- the parent chain of `q` inside `S` -/
noncomputable def anc (n q : ℕ) : Finset ℕ := by
  classical
  exact (S n).filter (fun p => Relation.ReflTransGen (Par n) q p)

variable {n : ℕ}

theorem S_prime {q : ℕ} (hq : q ∈ S n) : q.Prime ∧ q ≠ 2 ∧ n.factorization q = 1 := by
  have h := mem_S.1 hq
  exact ⟨Nat.prime_of_mem_primeFactors h.1, h.2.1, h.2.2⟩

theorem S_dvd {q : ℕ} (hq : q ∈ S n) : q ∣ n := Nat.dvd_of_mem_primeFactors (mem_S.1 hq).1

theorem S_three_le {q : ℕ} (hq : q ∈ S n) : 3 ≤ q := by
  obtain ⟨hp, h2, _⟩ := S_prime hq
  have := hp.two_le
  omega

theorem par_ge {q p : ℕ} (h : Par n q p) : 2 * q ≤ p + 1 := by
  have hq := h.1
  have hd := h.2.2
  obtain ⟨hqp, hq2, _⟩ := S_prime hq
  have hqo : Odd q := hqp.odd_of_ne_two hq2
  obtain ⟨k, hk⟩ := hd
  have hev : Even (p + 1) := by
    obtain ⟨hpp, hp2, _⟩ := S_prime h.2.1
    exact (hpp.odd_of_ne_two hp2).add_one
  rw [hk] at hev
  have hke : Even k := by
    rcases Nat.even_mul.1 hev with h1 | h1
    · exact absurd h1 (Nat.not_even_iff_odd.2 hqo)
    · exact h1
  obtain ⟨j, hj⟩ := hke
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [hj] at hk
    simp at hk
  rw [hk, hj]
  have : 1 ≤ j := Nat.one_le_iff_ne_zero.2 hj0
  nlinarith

theorem par_lt {q p : ℕ} (h : Par n q p) : q < p := by
  have h1 := par_ge h
  have h2 := S_three_le h.1
  omega

theorem rtg_le {q y : ℕ} (h : Relation.ReflTransGen (Par n) q y) : q ≤ y := by
  induction h with
  | refl => exact le_refl _
  | tail _ hbc ih => exact le_trans ih (par_lt hbc).le

theorem rho_union_le (A B : Finset ℕ) : rho (A ∪ B) ≤ rho A * rho B := by
  classical
  have h := Finset.prod_union_inter (s₁ := A) (s₂ := B) (f := fun p : ℕ => (1 + 1 / (p : ℚ)))
  have h1 : (1 : ℚ) ≤ ∏ p ∈ A ∩ B, (1 + 1 / (p : ℚ)) := one_le_prod _ _ (fun p _ => by
    have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith)
  have h0 : (0 : ℚ) ≤ ∏ p ∈ A ∪ B, (1 + 1 / (p : ℚ)) := rho_nonneg _
  unfold rho
  nlinarith

theorem rho_biUnion_le (s : Finset ℕ) (f : ℕ → Finset ℕ) :
    rho (s.biUnion f) ≤ ∏ q ∈ s, rho (f q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rho]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    exact (rho_union_le _ _).trans (mul_le_mul_of_nonneg_left ih (rho_nonneg _))

theorem prod_sub_le {A B : Finset ℕ} (h : A ⊆ B) (f : ℕ → ℚ) (h0 : ∀ x ∈ B, 0 ≤ f x)
    (h1 : ∀ x ∈ B, 1 ≤ f x) : ∏ x ∈ A, f x ≤ ∏ x ∈ B, f x := by
  rw [← Finset.prod_sdiff h]
  have ha : 0 ≤ ∏ x ∈ A, f x := Finset.prod_nonneg (fun x hx => h0 x (h hx))
  have hb : 1 ≤ ∏ x ∈ B \ A, f x := one_le_prod _ _ (fun x hx => h1 x (Finset.sdiff_subset hx))
  nlinarith

section perfect
variable (hn : IsUnitaryPerfect n)
include hn

/-- two different members of `S` cannot both have their `+1` divisible by the same odd prime `r` of `S`
(otherwise `r² ∣ 2n`) -/
theorem sq_of_two {r p p' : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hp : p ∈ S n) (hp' : p' ∈ S n)
    (hpp' : p ≠ p') (h1 : r ∣ p + 1) (h2 : r ∣ p' + 1) : r ^ 2 ∣ n := by
  have hn0 : 0 < n := hn.2
  obtain ⟨hpP, _, hpv⟩ := S_prime hp
  obtain ⟨hpP', _, hpv'⟩ := S_prime hp'
  have hd := UPN.comp2_dvd hn0 hpP hpP' (S_dvd hp) (S_dvd hp') hpp'
  rw [hpv, hpv', pow_one, pow_one, UPN.sigmaStar_of_perfect hn] at hd
  have h4 : r ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (mul_dvd_mul h1 h2).trans hd
  exact Nat.Coprime.dvd_of_dvd_mul_left
    (Nat.Coprime.pow_left 2 ((Nat.coprime_primes hr Nat.prime_two).2 hr2)) h4

theorem par_unique {q p p' : ℕ} (h : Par n q p) (h' : Par n q p') : p = p' := by
  by_contra hne
  obtain ⟨hqp, hq2, hqv⟩ := S_prime h.1
  have h2 := sq_of_two hn hqp hq2 h.2.1 h'.2.1 hne h.2.2 h'.2.2
  have := (hqp.pow_dvd_iff_le_factorization hn.2.ne').1 h2
  omega

theorem anc_step {q p : ℕ} (h : Par n q p) : anc n q = insert q (anc n p) := by
  classical
  ext y
  unfold anc
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hy, hr⟩
    rcases Relation.ReflTransGen.cases_head_iff.1 hr with he | ⟨c, hc, hcy⟩
    · exact Or.inl he.symm
    · right
      rw [par_unique hn h hc]
      exact ⟨hy, hcy⟩
  · rintro (rfl | ⟨hy, hr⟩)
    · exact ⟨h.1, Relation.ReflTransGen.refl⟩
    · exact ⟨hy, Relation.ReflTransGen.head h hr⟩

theorem anc_none {q : ℕ} (hq : q ∈ S n) (h : ∀ p, ¬ Par n q p) : anc n q = {q} := by
  classical
  ext y
  unfold anc
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hr⟩
    rcases Relation.ReflTransGen.cases_head_iff.1 hr with he | ⟨c, hc, _⟩
    · exact he.symm
    · exact absurd hc (h c)
  · rintro rfl
    exact ⟨hq, Relation.ReflTransGen.refl⟩

theorem q_not_mem_anc {q p : ℕ} (h : Par n q p) : q ∉ anc n p := by
  classical
  intro hm
  unfold anc at hm
  rw [Finset.mem_filter] at hm
  have h1 := rtg_le hm.2
  have h2 := par_lt h
  omega

/-- L3 for parent chains: `ρ(anc q) ≤ (q+1)/(q-1)`. -/
theorem rho_anc : ∀ k q, q ∈ S n → n - q = k → rho (anc n q) ≤ hh (q : ℚ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro q hq hk
    have hq3 : (3 : ℚ) ≤ q := by exact_mod_cast S_three_le hq
    by_cases hp : ∃ p, Par n q p
    · obtain ⟨p, hpar⟩ := hp
      rw [anc_step hn hpar]
      unfold rho
      rw [Finset.prod_insert (q_not_mem_anc hn hpar)]
      have hpn : p ≤ n := Nat.le_of_dvd hn.2 (S_dvd hpar.2.1)
      have hlt := par_lt hpar
      have ih' := ih (n - p) (by omega) p hpar.2.1 rfl
      unfold rho at ih'
      have hge : (2 * (q : ℚ) - 1) ≤ p := by
        have := par_ge hpar
        have : (2 * q : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast this
        linarith
      have h1 : hh (p : ℚ) ≤ hh (2 * (q : ℚ) - 1) := hh_anti (by linarith) hge
      have h2 : (1 + 1 / (q : ℚ)) * hh (2 * (q : ℚ) - 1) = hh q := hh_step (by linarith)
      have hpos : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
      calc (1 + 1 / (q : ℚ)) * ∏ x ∈ anc n p, (1 + 1 / (x : ℚ))
          ≤ (1 + 1 / (q : ℚ)) * hh (2 * (q : ℚ) - 1) :=
            mul_le_mul_of_nonneg_left (ih'.trans h1) hpos
        _ = hh q := h2
    · push_neg at hp
      rw [anc_none hn hq hp]
      unfold rho hh
      rw [Finset.prod_singleton]
      have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      have e : (1 + 1 / (q : ℚ)) = ((q : ℚ) + 1) / q := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (by linarith) hq1 (by linarith)

/-- `U` is covered by the parent chains of the members of `Q0` -/
theorem U_sub_anc : U n ⊆ (Q0 n).biUnion (anc n) := by
  classical
  intro u hu
  unfold U at hu
  rw [Finset.mem_filter] at hu
  apply hu.2
  · intro y hy
    obtain ⟨q, _, hyq⟩ := Finset.mem_biUnion.1 hy
    unfold anc at hyq
    exact (Finset.mem_filter.1 hyq).1
  · intro q hq
    refine Finset.mem_biUnion.2 ⟨q, hq, ?_⟩
    unfold anc
    rw [Finset.mem_filter]
    exact ⟨(Finset.mem_filter.1 hq).1, Relation.ReflTransGen.refl⟩
  · intro w hw p hp hd
    obtain ⟨q, hq, hwq⟩ := Finset.mem_biUnion.1 hw
    refine Finset.mem_biUnion.2 ⟨q, hq, ?_⟩
    unfold anc at hwq ⊢
    rw [Finset.mem_filter] at hwq ⊢
    exact ⟨hp, Relation.ReflTransGen.tail hwq.2 ⟨hwq.1, hp, hd⟩⟩

/-- L3 + PL(b): `ρ(U) ≤ ∏_{q ∈ Q0} (q+1)/(q-1)` -/
theorem rhoU_le : rho (U n) ≤ ∏ q ∈ Q0 n, hh (q : ℚ) := by
  calc rho (U n) ≤ rho ((Q0 n).biUnion (anc n)) := rho_mono (U_sub_anc hn)
    _ ≤ ∏ q ∈ Q0 n, rho (anc n q) := rho_biUnion_le _ _
    _ ≤ ∏ q ∈ Q0 n, hh (q : ℚ) := by
        apply Finset.prod_le_prod (fun q _ => rho_nonneg _)
        intro q hq
        exact rho_anc hn _ q (Finset.mem_filter.1 hq).1 rfl

/-- `ρ(S) ≤ 2` -/
theorem rhoS_le : rho (S n) ≤ 2 := by
  have he := peel_eq hn
  have hsplit : rho (S n) = rho (T n) * rho (U n) := by
    unfold rho T
    exact (Finset.prod_sdiff (U_sub (n := n))).symm
  have hkw : rho (U n) ≤ kernelWeight n := by
    unfold kernelWeight
    have hsub : U n ⊆ n.primeFactors \ T n := by
      intro u hu
      rw [Finset.mem_sdiff]
      exact ⟨(mem_S.1 (U_sub hu)).1, fun hT => (mem_T_iff.1 hT).2 hu⟩
    calc rho (U n) = ∏ p ∈ U n, (1 + 1 / ((p : ℚ) ^ n.factorization p)) := by
          unfold rho
          apply Finset.prod_congr rfl
          intro p hp
          rw [(mem_S.1 (U_sub hp)).2.2, pow_one]
      _ ≤ ∏ p ∈ n.primeFactors \ T n, (1 + 1 / ((p : ℚ) ^ n.factorization p)) := by
          apply prod_sub_le hsub
          · intro p _
            positivity
          · intro p _
            have : (0 : ℚ) ≤ 1 / ((p : ℚ) ^ n.factorization p) := by positivity
            linarith
  have hT0 : 0 ≤ rho (T n) := rho_nonneg _
  rw [hsplit]
  calc rho (T n) * rho (U n) ≤ rho (T n) * kernelWeight n := mul_le_mul_of_nonneg_left hkw hT0
    _ = 2 := by rw [mul_comm]; exact he

end perfect

/-! ## Sums of reciprocals of smooth numbers -/

/-- the arithmetic function `d ↦ 1/d` (real) -/
noncomputable def invF : ArithmeticFunction ℝ := ⟨fun d => 1 / (d : ℝ), by simp⟩

theorem invF_apply (d : ℕ) : invF d = 1 / (d : ℝ) := rfl

theorem invF_mult : invF.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [invF_apply], fun {m k} _ _ _ => ?_⟩
  simp only [invF_apply, Nat.cast_mul]
  rw [one_div_mul_one_div]

theorem sumInv_mult : (invF * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)).IsMultiplicative :=
  invF_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast

theorem sumInv_apply (M : ℕ) :
    (invF * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) M = ∑ d ∈ M.divisors, (1 : ℝ) / d := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  rfl

theorem geom_le {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    ∑ i ∈ Finset.range k, (1 : ℝ) / (p : ℝ) ^ i ≤ (p : ℝ) / (p - 1) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have e : ∀ i, (1 : ℝ) / (p : ℝ) ^ i = (1 / (p : ℝ)) ^ i := fun i => by rw [one_div_pow]
  simp_rw [e]
  rw [Finset.range_eq_Ico]
  have h := geom_sum_Ico_le_of_lt_one (x := 1 / (p : ℝ)) (m := 0) (n := k) (by positivity)
    (by rw [div_lt_one (by linarith)]; linarith)
  refine h.trans (le_of_eq ?_)
  field_simp

/-- `∑_{d ∣ M} 1/d ≤ ∏_{p ∣ M} p/(p-1)` -/
theorem sumInv_le {M : ℕ} (hM : M ≠ 0) :
    ∑ d ∈ M.divisors, (1 : ℝ) / d ≤ ∏ p ∈ M.primeFactors, (p : ℝ) / (p - 1) := by
  rw [← sumInv_apply, ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ sumInv_mult hM,
    Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_le_prod
  · intro p _
    rw [sumInv_apply]
    exact Finset.sum_nonneg (fun d _ => by positivity)
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [sumInv_apply, Nat.divisors_prime_pow hpp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.cast_pow]
    exact geom_le hpp.two_le _

/-- `∑ 2^{-b}` over `1 ≤ b < N` is at most `1` -/
theorem sum_two_pow_le (N : ℕ) : ∑ b ∈ Finset.Ico 1 N, (1 : ℝ) / 2 ^ b ≤ 1 := by
  have e : ∀ i, (1 : ℝ) / (2 : ℝ) ^ i = (1 / 2 : ℝ) ^ i := fun i => by rw [one_div_pow]
  simp_rw [e]
  have h := geom_sum_Ico_le_of_lt_one (x := (1 / 2 : ℝ)) (m := 1) (n := N) (by norm_num) (by norm_num)
  refine h.trans (le_of_eq ?_)
  norm_num

/-! ## W2 -/

section w2
variable (hn : IsUnitaryPerfect n)
include hn
open Classical

/-- an odd divisor of `q + 1`, `q ∈ S`, divides `n` -/
theorem odd_dvd_n {q d : ℕ} (hq : q ∈ S n) (hd : d ∣ q + 1) (hodd : Odd d) : d ∣ n := by
  obtain ⟨hqp, _, hqv⟩ := S_prime hq
  have h1 := UPN.comp_dvd hn.2 hqp (S_dvd hq)
  rw [hqv, pow_one, UPN.sigmaStar_of_perfect hn] at h1
  exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm (Nat.coprime_two_left.2 hodd).symm |>.symm)
    (hd.trans h1)

/-- an odd prime of `n` outside `Kp` is in `S` -/
theorem mem_S_of {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n) (hrK : r ∉ Kp n) : r ∈ S n := by
  have hn0 : 0 < n := hn.2
  have hmem : r ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hr, hrn, hn0.ne'⟩
  have hv : 1 ≤ n.factorization r := hr.factorization_pos_of_dvd hn0.ne' hrn
  refine mem_S.2 ⟨hmem, hr2, ?_⟩
  by_contra hne
  exact hrK (mem_Kp.2 ⟨hmem, hr2, by omega⟩)

/-- `r` is a prime of `q + 1` outside `{2} ∪ Kp` -/
def Ext (n q r : ℕ) : Prop := r.Prime ∧ r ≠ 2 ∧ r ∣ q + 1 ∧ r ∉ Kp n


open Classical in
/-- the prime `r` chosen for a type-2 member `q` -/
noncomputable def rf (n q : ℕ) : ℕ := if h : ∃ r, Ext n q r then h.choose else 0

omit hn in
theorem rf_spec {q : ℕ} (h : ∃ r, Ext n q r) : Ext n q (rf n q) := by
  unfold rf
  rw [dif_pos h]
  exact h.choose_spec

theorem rf_mem {q : ℕ} (hq : q ∈ S n) (h : ∃ r, Ext n q r) : rf n q ∈ S n := by
  obtain ⟨hr, hr2, hd, hK⟩ := rf_spec h
  exact mem_S_of hn hr hr2 (odd_dvd_n hn hq hd (hr.odd_of_ne_two hr2)) hK

theorem rf_inj {q q' : ℕ} (hq : q ∈ S n) (hq' : q' ∈ S n) (h : ∃ r, Ext n q r) (h' : ∃ r, Ext n q' r)
    (he : rf n q = rf n q') : q = q' := by
  by_contra hne
  obtain ⟨hr, hr2, hd, _⟩ := rf_spec h
  obtain ⟨_, _, hd', _⟩ := rf_spec h'
  rw [← he] at hd'
  have h2 := sq_of_two hn hr hr2 hq hq' hne hd hd'
  have hS := rf_mem hn hq h
  have := (hr.pow_dvd_iff_le_factorization hn.2.ne').1 h2
  rw [(S_prime hS).2.2] at this
  omega

/-- `q ∈ Q0` gives a prime `p ∈ Kp` with `2p ∣ q + 1` -/
theorem Q0_two_p {q : ℕ} (hq : q ∈ Q0 n) : ∃ p ∈ Kp n, 2 * p ∣ q + 1 := by
  obtain ⟨hqS, p, hp, hpd⟩ := Finset.mem_filter.1 hq
  refine ⟨p, hp, ?_⟩
  obtain ⟨hpP, hp2, _⟩ := mem_Kp.1 hp
  have hpp := Nat.prime_of_mem_primeFactors hpP
  have h2 : 2 ∣ q + 1 := by
    obtain ⟨hqp, hq2, _⟩ := S_prime hqS
    exact even_iff_two_dvd.1 (hqp.odd_of_ne_two hq2).add_one
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes Nat.prime_two hpp).2 (Ne.symm hp2)) h2 hpd

theorem type2_term {p1 q : ℕ} (h3 : 3 ≤ p1) (hp1 : ∀ p ∈ Kp n, p1 ≤ p) (hq : q ∈ Q0 n)
    (h : ∃ r, Ext n q r) :
    (2 : ℝ) / ((q : ℝ) - 1) ≤ 1 / ((p1 : ℝ) - 1 / 3) * (1 / (rf n q : ℝ)) := by
  obtain ⟨p, hp, h2p⟩ := Q0_two_p hn hq
  obtain ⟨hr, hr2, hd, hK⟩ := rf_spec h
  set r := rf n q
  obtain ⟨hpP, hp2, _⟩ := mem_Kp.1 hp
  have hpp := Nat.prime_of_mem_primeFactors hpP
  have hpr : p ≠ r := fun e => hK (e ▸ hp)
  have hcop : Nat.Coprime (2 * p) r :=
    Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_primes Nat.prime_two hr).2 (Ne.symm hr2), (Nat.coprime_primes hpp hr).2 hpr⟩
  have hdd : 2 * p * r ∣ q + 1 := hcop.mul_dvd_of_dvd_of_dvd h2p hd
  have hle : 2 * p * r ≤ q + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdd
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hp1p := hp1 p hp
  have hle' : 2 * p1 * r ≤ q + 1 := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp1p)) hle
  have hR : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have hP : (3 : ℝ) ≤ p1 := by exact_mod_cast h3
  have hQ : (2 : ℝ) * p1 * r ≤ q + 1 := by exact_mod_cast hle'
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by nlinarith
  rw [one_div_mul_one_div, div_le_div_iff₀ hq1 (by nlinarith)]
  nlinarith

/-- type 2: `∑ 2/(q-1) ≤ 0.8032/(p₁ - 1/3)` -/
theorem type2_sum {p1 : ℕ} (h3 : 3 ≤ p1) (hp1 : ∀ p ∈ Kp n, p1 ≤ p) :
    ∑ q ∈ (Q0 n).filter (fun q => ∃ r, Ext n q r), (2 : ℝ) / ((q : ℝ) - 1)
      ≤ (502 / 625) / ((p1 : ℝ) - 1 / 3) := by
  classical
  set Q2 := (Q0 n).filter (fun q => ∃ r, Ext n q r)
  have hP : (3 : ℝ) ≤ p1 := by exact_mod_cast h3
  have hc : (0 : ℝ) ≤ 1 / ((p1 : ℝ) - 1 / 3) := by
    apply div_nonneg (by norm_num)
    linarith
  have hinj : Set.InjOn (rf n) Q2 := by
    intro q hq q' hq' he
    have hq1 := Finset.mem_filter.1 hq
    have hq1' := Finset.mem_filter.1 hq'
    exact rf_inj hn (Finset.mem_filter.1 hq1.1).1 (Finset.mem_filter.1 hq1'.1).1 hq1.2 hq1'.2 he
  have himg : Q2.image (rf n) ⊆ S n := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hr
    have hq1 := Finset.mem_filter.1 hq
    exact rf_mem hn (Finset.mem_filter.1 hq1.1).1 hq1.2
  calc ∑ q ∈ Q2, (2 : ℝ) / ((q : ℝ) - 1)
      ≤ ∑ q ∈ Q2, 1 / ((p1 : ℝ) - 1 / 3) * (1 / (rf n q : ℝ)) := by
        apply Finset.sum_le_sum
        intro q hq
        have hq1 := Finset.mem_filter.1 hq
        exact type2_term hn h3 hp1 hq1.1 hq1.2
    _ = 1 / ((p1 : ℝ) - 1 / 3) * ∑ r ∈ Q2.image (rf n), (1 / (r : ℝ)) := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ 1 / ((p1 : ℝ) - 1 / 3) * ∑ r ∈ S n, (1 / (r : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hc
        exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun r _ _ => by positivity)
    _ ≤ 1 / ((p1 : ℝ) - 1 / 3) * (502 / 625) := by
        apply mul_le_mul_of_nonneg_left _ hc
        exact w1 (S n) (fun r hr => S_three_le hr) (rhoS_le hn)
    _ = (502 / 625) / ((p1 : ℝ) - 1 / 3) := by ring

/-- the odd part of `q + 1` -/
def vf (q : ℕ) : ℕ := (q + 1) / 2 ^ ((q + 1).factorization 2)

omit hn in
theorem vf_spec (q : ℕ) : 2 ^ ((q + 1).factorization 2) * vf q = q + 1 :=
  Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2

omit hn in
theorem vf_odd (q : ℕ) : Odd (vf q) := by
  have h := Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero q)
  exact Nat.coprime_two_left.1 h

omit hn in
theorem vf_pos (q : ℕ) : 0 < vf q := (vf_odd q).pos

/-- type 1: `q + 1 = 2^b v`, all primes of `v` in `Kp`; `∑ 2/(q+1) ≤ 2 (∏ p/(p-1) - 1)` -/
theorem type1_sum2 :
    ∑ q ∈ (Q0 n).filter (fun q => ¬ ∃ r, Ext n q r), (2 : ℝ) / ((q : ℝ) + 1)
      ≤ 2 * (∏ p ∈ Kp n, (p : ℝ) / (p - 1) - 1) := by
  classical
  set Q1 := (Q0 n).filter (fun q => ¬ ∃ r, Ext n q r)
  set V := Q1.image vf
  set M := ∏ v ∈ V, v
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.2 (fun v hv => by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hv
    exact (vf_pos q).ne')
  -- every prime of `vf q` is in `Kp`
  have hvK : ∀ q ∈ Q1, ∀ r, r.Prime → r ∣ vf q → r ∈ Kp n := by
    intro q hq r hr hrd
    have hq1 := Finset.mem_filter.1 hq
    by_contra hK
    apply hq1.2
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 (vf_odd q)) (even_iff_two_dvd.2 hrd)
    exact ⟨r, hr, hr2, hrd.trans (Dvd.intro_left _ (vf_spec q)), hK⟩
  -- `vf q > 1`
  have hv1 : ∀ q ∈ Q1, 1 < vf q := by
    intro q hq
    have hq1 := Finset.mem_filter.1 hq
    obtain ⟨p, hp, h2p⟩ := Q0_two_p hn hq1.1
    obtain ⟨hpP, hp2, _⟩ := mem_Kp.1 hp
    have hpp := Nat.prime_of_mem_primeFactors hpP
    have hpd : p ∣ vf q := by
      have h1 : p ∣ 2 ^ ((q + 1).factorization 2) * vf q := by
        rw [vf_spec]; exact (dvd_mul_left p 2).trans h2p
      exact (Nat.Coprime.pow_right _ ((Nat.coprime_primes hpp Nat.prime_two).2 hp2)).dvd_of_dvd_mul_left h1
    have := Nat.le_of_dvd (vf_pos q) hpd
    have := hpp.two_le
    omega
  have hVsub : V ⊆ M.divisors.erase 1 := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv
    refine Finset.mem_erase.2 ⟨(hv1 q hq).ne', Nat.mem_divisors.2 ⟨Finset.dvd_prod_of_mem _ hv, hM0⟩⟩
  have hMK : M.primeFactors ⊆ Kp n := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    obtain ⟨v, hv, hrv⟩ := (Prime.dvd_finsetProd_iff hrp.prime _).1 (Nat.dvd_of_mem_primeFactors hr)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv
    exact hvK q hq r hrp hrv
  have hsumV : ∑ v ∈ V, (1 : ℝ) / v ≤ ∏ p ∈ Kp n, (p : ℝ) / (p - 1) - 1 := by
    have h1 : ∑ v ∈ V, (1 : ℝ) / v ≤ ∑ d ∈ M.divisors.erase 1, (1 : ℝ) / d :=
      Finset.sum_le_sum_of_subset_of_nonneg hVsub (fun _ _ _ => by positivity)
    have h2 : ∑ d ∈ M.divisors.erase 1, (1 : ℝ) / d = ∑ d ∈ M.divisors, (1 : ℝ) / d - 1 := by
      rw [← Finset.sum_erase_add _ _ (Nat.one_mem_divisors.2 hM0)]
      simp
    have h3 := sumInv_le hM0
    have h4 : ∏ p ∈ M.primeFactors, (p : ℝ) / (p - 1) ≤ ∏ p ∈ Kp n, (p : ℝ) / (p - 1) := by
      rw [← Finset.prod_sdiff hMK]
      have hge : ∀ p ∈ Kp n, (1 : ℝ) ≤ (p : ℝ) / (p - 1) := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors (mem_Kp.1 hp).1
        have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        rw [le_div_iff₀ (by linarith)]
        linarith
      have ha : 0 ≤ ∏ p ∈ M.primeFactors, (p : ℝ) / (p - 1) :=
        Finset.prod_nonneg (fun p hp => le_trans zero_le_one (hge p (hMK hp)))
      have hb : 1 ≤ ∏ p ∈ Kp n \ M.primeFactors, (p : ℝ) / (p - 1) :=
        by
          have := Finset.prod_le_prod (s := Kp n \ M.primeFactors) (f := fun _ => (1 : ℝ))
            (fun _ _ => zero_le_one) (fun p hp => hge p (Finset.sdiff_subset hp))
          simpa using this
      nlinarith
    linarith
  -- reindex by `(b, v)`
  set φ : ℕ → ℕ × ℕ := fun q => ((q + 1).factorization 2, vf q)
  have hφ : Set.InjOn φ Q1 := by
    intro q _ q' _ he
    have h1 := vf_spec q
    have h2 := vf_spec q'
    simp only [φ, Prod.mk.injEq] at he
    rw [he.1, he.2] at h1
    omega
  set N := n + 2
  have himg : Q1.image φ ⊆ Finset.Ico 1 N ×ˢ V := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    have hq1 := Finset.mem_filter.1 hq
    have hqS := (Finset.mem_filter.1 hq1.1).1
    obtain ⟨hqp, hq2, _⟩ := S_prime hqS
    have hb1 : 1 ≤ (q + 1).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q)
        (even_iff_two_dvd.1 (hqp.odd_of_ne_two hq2).add_one)
    have hbq : (q + 1).factorization 2 < q + 1 := Nat.factorization_lt 2 (Nat.succ_ne_zero q)
    have hqn : q ≤ n := Nat.le_of_dvd hn.2 (S_dvd hqS)
    simp only [Finset.mem_product, Finset.mem_Ico, φ]
    exact ⟨⟨hb1, by omega⟩, Finset.mem_image_of_mem _ hq⟩
  set g : ℕ × ℕ → ℝ := fun y => 2 * ((1 : ℝ) / 2 ^ y.1) * ((1 : ℝ) / y.2)
  have hterm : ∀ q ∈ Q1, (2 : ℝ) / ((q : ℝ) + 1) = g (φ q) := by
    intro q _
    have h := vf_spec q
    have h' : ((2 : ℝ) ^ ((q + 1).factorization 2)) * (vf q : ℝ) = (q : ℝ) + 1 := by exact_mod_cast h
    simp only [g, φ]
    rw [← h']
    field_simp
  calc ∑ q ∈ Q1, (2 : ℝ) / ((q : ℝ) + 1) = ∑ q ∈ Q1, g (φ q) := Finset.sum_congr rfl hterm
    _ = ∑ y ∈ Q1.image φ, g y := (Finset.sum_image hφ).symm
    _ ≤ ∑ y ∈ Finset.Ico 1 N ×ˢ V, g y :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun y _ _ => by simp only [g]; positivity)
    _ = 2 * (∑ b ∈ Finset.Ico 1 N, (1 : ℝ) / 2 ^ b) * ∑ v ∈ V, (1 : ℝ) / v := by
        simp only [g]
        rw [Finset.sum_product, Finset.mul_sum (s := Finset.Ico 1 N), Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.mul_sum]
    _ ≤ 2 * 1 * ∑ v ∈ V, (1 : ℝ) / v := by
        apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => by positivity))
        linarith [sum_two_pow_le N]
    _ ≤ 2 * (∏ p ∈ Kp n, (p : ℝ) / (p - 1) - 1) := by linarith

theorem type1_sum {p1 : ℕ} (h3 : 3 ≤ p1) (hp1 : ∀ p ∈ Kp n, p1 ≤ p) :
    ∑ q ∈ (Q0 n).filter (fun q => ¬ ∃ r, Ext n q r), (2 : ℝ) / ((q : ℝ) - 1)
      ≤ 2 * p1 / (p1 - 1) * (∏ p ∈ Kp n, (p : ℝ) / (p - 1) - 1) := by
  have hP : (3 : ℝ) ≤ p1 := by exact_mod_cast h3
  have hc : (0 : ℝ) ≤ (p1 : ℝ) / (p1 - 1) := div_nonneg (by linarith) (by linarith)
  calc ∑ q ∈ (Q0 n).filter (fun q => ¬ ∃ r, Ext n q r), (2 : ℝ) / ((q : ℝ) - 1)
      ≤ ∑ q ∈ (Q0 n).filter (fun q => ¬ ∃ r, Ext n q r), (p1 : ℝ) / (p1 - 1) * ((2 : ℝ) / ((q : ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨p, hp, h2p⟩ := Q0_two_p hn (Finset.mem_filter.1 hq).1
        have hle : 2 * p ≤ q + 1 := Nat.le_of_dvd (Nat.succ_pos _) h2p
        have hle' : 2 * p1 ≤ q + 1 := le_trans (Nat.mul_le_mul_left _ (hp1 p hp)) hle
        have hQ : (2 : ℝ) * p1 ≤ q + 1 := by exact_mod_cast hle'
        rw [div_mul_div_comm, div_le_div_iff₀ (by linarith) (by nlinarith)]
        nlinarith
    _ = (p1 : ℝ) / (p1 - 1) * ∑ q ∈ (Q0 n).filter (fun q => ¬ ∃ r, Ext n q r), (2 : ℝ) / ((q : ℝ) + 1) := by
        rw [Finset.mul_sum]
    _ ≤ (p1 : ℝ) / (p1 - 1) * (2 * (∏ p ∈ Kp n, (p : ℝ) / (p - 1) - 1)) :=
        mul_le_mul_of_nonneg_left (type1_sum2 hn) hc
    _ = 2 * p1 / (p1 - 1) * (∏ p ∈ Kp n, (p : ℝ) / (p - 1) - 1) := by ring

/-- W2 (exact constants of PROOFS.txt §3). -/
theorem w2 {p1 : ℕ} (h3 : 3 ≤ p1) (hp1 : ∀ p ∈ Kp n, p1 ≤ p) :
    (kernelRho n : ℝ) ≤ Real.exp (∑ p ∈ Kp n, (1 : ℝ) / (p : ℝ) ^ 2
      + 2 * p1 / (p1 - 1) * (∏ p ∈ Kp n, (p : ℝ) / (p - 1) - 1) + (502 / 625) / ((p1 : ℝ) - 1 / 3)) := by
  classical
  have hK : ∀ p ∈ Kp n, 3 ≤ p ∧ 2 ≤ n.factorization p := by
    intro p hp
    obtain ⟨hpP, hp2, hv⟩ := mem_Kp.1 hp
    have := (Nat.prime_of_mem_primeFactors hpP).two_le
    exact ⟨by omega, hv⟩
  -- the `K` factor
  have hKf : ((∏ p ∈ Kp n, (1 + 1 / ((p : ℚ) ^ n.factorization p)) : ℚ) : ℝ)
      ≤ Real.exp (∑ p ∈ Kp n, (1 : ℝ) / (p : ℝ) ^ 2) := by
    push_cast
    rw [Real.exp_sum]
    apply Finset.prod_le_prod (fun p _ => by positivity)
    intro p hp
    obtain ⟨hp3, hv⟩ := hK p hp
    have hP : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have h1 : (1 : ℝ) / (p : ℝ) ^ n.factorization p ≤ 1 / (p : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hP hv)
    linarith [Real.add_one_le_exp ((1 : ℝ) / (p : ℝ) ^ 2)]
  -- the `U` factor
  have hUf : ((rho (U n) : ℚ) : ℝ) ≤ Real.exp (∑ q ∈ Q0 n, (2 : ℝ) / ((q : ℝ) - 1)) := by
    have h1 : ((rho (U n) : ℚ) : ℝ) ≤ ((∏ q ∈ Q0 n, hh (q : ℚ) : ℚ) : ℝ) := by exact_mod_cast rhoU_le hn
    refine h1.trans ?_
    push_cast
    rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro q hq
      have : (3 : ℝ) ≤ q := by exact_mod_cast S_three_le (Finset.mem_filter.1 hq).1
      unfold hh
      push_cast
      apply div_nonneg <;> linarith
    · intro q hq
      have h3q : (3 : ℝ) ≤ q := by exact_mod_cast S_three_le (Finset.mem_filter.1 hq).1
      have e : ((hh (q : ℚ) : ℚ) : ℝ) = 1 + 2 / ((q : ℝ) - 1) := by
        have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
        unfold hh
        push_cast
        field_simp
        ring
      rw [e]
      linarith [Real.add_one_le_exp (2 / ((q : ℝ) - 1))]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Q0 n) (fun q => ∃ r, Ext n q r)
    (fun q => (2 : ℝ) / ((q : ℝ) - 1))
  have hs2 := type2_sum hn h3 hp1
  have hs1 := type1_sum hn h3 hp1
  have hQsum : ∑ q ∈ Q0 n, (2 : ℝ) / ((q : ℝ) - 1)
      ≤ 2 * p1 / (p1 - 1) * (∏ p ∈ Kp n, (p : ℝ) / (p - 1) - 1) + (502 / 625) / ((p1 : ℝ) - 1 / 3) := by
    rw [← hsplit]
    linarith
  unfold kernelRho
  push_cast
  calc ((∏ p ∈ Kp n, (1 + 1 / (p : ℝ) ^ n.factorization p)) * ((rho (U n) : ℚ) : ℝ))
      ≤ Real.exp (∑ p ∈ Kp n, (1 : ℝ) / (p : ℝ) ^ 2) *
          Real.exp (∑ q ∈ Q0 n, (2 : ℝ) / ((q : ℝ) - 1)) := by
        have hK0 : (0 : ℝ) ≤ ∏ p ∈ Kp n, (1 + 1 / (p : ℝ) ^ n.factorization p) :=
          Finset.prod_nonneg (fun p _ => by positivity)
        have hU0 : (0 : ℝ) ≤ ((rho (U n) : ℚ) : ℝ) := by exact_mod_cast rho_nonneg _
        push_cast at hKf
        exact mul_le_mul hKf hUf hU0 (Real.exp_pos _).le
    _ = Real.exp (∑ p ∈ Kp n, (1 : ℝ) / (p : ℝ) ^ 2 + ∑ q ∈ Q0 n, (2 : ℝ) / ((q : ℝ) - 1)) :=
        (Real.exp_add _ _).symm
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        linarith

end w2

end Weight

end HargraveSourceWeight

section HargraveSourceThmCWeight

/-!
# One repeated prime: numerical consequences of W2 (solve-attempt/PROOFS.txt §4, §5, §9; global/iec §10)

`n` unitary perfect with exactly one repeated odd prime `z` (`Kp n = {z}`), `a = v₂(n)`,
`η = ρ(K)ρ(U) - 1 = kernelRho n - 1`, `η_max(z) = exp(z⁻² + 2z/(z-1)² + 0.8032/(z-1/3)) - 1`.

* `kernelRho_single` : `ρ(K)ρ(U) ≤ 1 + η_max(z)` (W2 with `p₁ = z`).
* `eta_lt_1269` : `z ≥ 1269 ⇒ η < 5/2257 (= g/(4-g), g = 10/1131)`; exact threshold (`η_max(1268) > 5/2257`).
* `z_lt` (Theorem B corollary) : `z < 192634437193`, i.e. `z ≤ 192,634,437,192`.
* `two_sub_rhoT_le` (§4 consequence) : `Kp ≠ ∅ ⇒ 2 - ρ(T) ≤ 4η/(1+η)`.
* `fermatAlt` (Theorem C, first step) : `z ≥ 1269 ⇒` alternative (F) of Theorem D:
  `3 ∥ n`, `5 ∥ n`, `4 ∣ a`, every prime `p ≡ 2 (mod 3)` dividing `F_{v₂(a)}` has `v_p(n) ≥ 2` even.
* `lemma10_1` (global/iec/PROOFS.txt Lemma 10.1) : `z ≡ 2 (mod 3)` prime with `v_z(n)` odd and divisible by `3`
  forces `9 ∣ n` (`v₃(n) ≥ 2`); `lemma10_1_single`: so there is no UPN with `Kp = {z}` and such an exponent.
* `lemma10_2` (Lemma 10.2) : `Kp n = {z}`, `z ≥ 1269 ⇒ v_z(n)` is even.
-/

namespace ThmC

open Peel ThmA Weight Real

/-- `η_max(z) + 1 = exp (sz z)` -/
noncomputable def sz (z : ℝ) : ℝ := 1 / z ^ 2 + 2 * z / (z - 1) ^ 2 + (502 / 625) / (z - 1 / 3)

theorem sz_anti {Z z : ℝ} (hZ : 2 ≤ Z) (h : Z ≤ z) : sz z ≤ sz Z := by
  unfold sz
  have h1 : 1 / z ^ 2 ≤ 1 / Z ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h2 : 2 * z / (z - 1) ^ 2 ≤ 2 * Z / (Z - 1) ^ 2 := by
    rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    have : 0 ≤ (z - Z) * (z * Z - 1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  have h3 : (502 / 625) / (z - 1 / 3) ≤ (502 / 625) / (Z - 1 / 3) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  linarith

theorem exp_bound3 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 * (2 / 9) := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1) (n := 3) (by norm_num)
  have e : ∑ i ∈ Finset.range 3, x ^ i / ((Nat.factorial i : ℕ) : ℝ) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [e, abs_of_nonneg h0] at h
  have h2 := (abs_le.1 h).2
  norm_num [Nat.factorial] at h2
  linarith

theorem sz_nonneg {z : ℝ} (hz : 2 ≤ z) : 0 ≤ sz z := by
  unfold sz
  have : 0 < z - 1 / 3 := by linarith
  positivity

variable {n : ℕ}

theorem z_mem {z : ℕ} (hK : Kp n = {z}) : z ∈ Kp n := by rw [hK]; exact Finset.mem_singleton_self z

theorem z_prime {z : ℕ} (hK : Kp n = {z}) : z.Prime ∧ z ≠ 2 ∧ 2 ≤ n.factorization z := by
  obtain ⟨hP, h2, hv⟩ := mem_Kp.1 (z_mem hK)
  exact ⟨Nat.prime_of_mem_primeFactors hP, h2, hv⟩

theorem z_three_le {z : ℕ} (hK : Kp n = {z}) : 3 ≤ z := by
  obtain ⟨hp, h2, _⟩ := z_prime hK
  have := hp.two_le
  omega

section perfect
variable (hn : IsUnitaryPerfect n)
include hn

/-- W2 for one repeated prime: `ρ(K)ρ(U) ≤ exp(z⁻² + 2z/(z-1)² + 0.8032/(z-1/3))` -/
theorem kernelRho_single {z : ℕ} (hK : Kp n = {z}) : (kernelRho n : ℝ) ≤ Real.exp (sz z) := by
  have h3 := z_three_le hK
  have h := w2 hn h3 (fun p hp => by rw [hK, Finset.mem_singleton] at hp; omega)
  rw [hK, Finset.sum_singleton, Finset.prod_singleton] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  unfold sz
  have hz : (3 : ℝ) ≤ z := by exact_mod_cast h3
  have hz1 : (z : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

theorem kernelRho_le_of {z : ℕ} (hK : Kp n = {z}) {Z : ℝ} (hZ : 10 ≤ Z) (hZz : Z ≤ z) :
    (kernelRho n : ℝ) ≤ 1 + sz Z + sz Z ^ 2 / 2 + sz Z ^ 3 * (2 / 9) := by
  have h1 := kernelRho_single hn hK
  have h2 := sz_anti (by linarith) hZz
  have h3 : Real.exp (sz z) ≤ Real.exp (sz Z) := Real.exp_le_exp.2 h2
  have h4 := exp_bound3 (sz_nonneg (z := Z) (by linarith)) (by
    unfold sz
    have : (1 : ℝ) / Z ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have : 2 * Z / (Z - 1) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith
    have : (502 / 625 : ℝ) / (Z - 1 / 3) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith)
  linarith

/-- `z ≥ 1269 ⇒ ρ(K)ρ(U) < 1 + 5/2257` -/
theorem kernelRho_lt_1269 {z : ℕ} (hK : Kp n = {z}) (hz : 1269 ≤ z) : kernelRho n < 1 + 5 / 2257 := by
  have h := kernelRho_le_of hn hK (Z := 1269) (by norm_num) (by exact_mod_cast hz)
  have hnum : 1 + sz 1269 + sz 1269 ^ 2 / 2 + sz 1269 ^ 3 * (2 / 9) < (1 : ℝ) + 5 / 2257 := by
    unfold sz
    norm_num
  have : (kernelRho n : ℝ) < ((1 + 5 / 2257 : ℚ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- Theorem B corollary: one repeated prime `z` has `z ≤ 192,634,437,192`. -/
theorem z_lt {z : ℕ} (hK : Kp n = {z}) : z < 192634437193 := by
  by_contra hc
  push_neg at hc
  have h := kernelRho_le_of hn hK (Z := 192634437193) (by norm_num) (by exact_mod_cast hc)
  have hB := theoremB hn (by rw [hK]; exact Finset.singleton_nonempty z)
  have hnum : 1 + sz 192634437193 + sz 192634437193 ^ 2 / 2 + sz 192634437193 ^ 3 * (2 / 9)
      < (1 : ℝ) + 1 / (2 ^ 36 + 1) := by
    unfold sz
    norm_num
  have hB' : ((1 + 1 / ((2 : ℚ) ^ 36 + 1) : ℚ) : ℝ) ≤ (kernelRho n : ℝ) := by exact_mod_cast hB
  push_cast at hB'
  linarith

/-- the two-adic gap in the form `(1 + 2^-a)(1 - η) ≤ 1` -/
theorem weight_mul_le (hK : (Kp n).Nonempty) :
    (1 + 1 / (2 : ℚ) ^ n.factorization 2) * (2 - kernelRho n) ≤ 1 := by
  have hg := twoAdicGap hn hK
  set x : ℚ := (2 : ℚ) ^ n.factorization 2
  have hx : 0 < x := by positivity
  set k := kernelRho n
  have h1 : 1 ≤ (k - 1) * (x + 1) := by
    have : 1 / (x + 1) ≤ k - 1 := by linarith
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  rw [show (1 + 1 / x) = (x + 1) / x by field_simp, div_mul_eq_mul_div, div_le_one hx]
  nlinarith

/-- §4 consequence: `2 - ρ(T) ≤ 4η/(1+η)` -/
theorem two_sub_rhoT_le (hK : (Kp n).Nonempty) :
    2 - rho (T n) ≤ 4 * (kernelRho n - 1) / kernelRho n := by
  have he := peel_eq hn
  rw [kernelWeight_eq hn] at he
  have hw := weight_mul_le hn hK
  have hk1 := kernelRho_gt_one hn hK
  set w := (1 + 1 / (2 : ℚ) ^ n.factorization 2)
  set k := kernelRho n
  have hw1 : 1 ≤ w := by
    have : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ n.factorization 2 := by positivity
    linarith
  have hT : 0 ≤ rho (T n) := rho_nonneg _
  rw [le_div_iff₀ (by linarith)]
  -- `w k ρ = 2`, `w (2 - k) ≤ 1`
  nlinarith [mul_le_mul_of_nonneg_right hw (show 0 ≤ k * rho (T n) by positivity)]

/-- Theorem C, first step: `z ≥ 1269 ⇒` the heavy-kernel alternative (H) of Theorem D fails. -/
theorem not_heavy {z : ℕ} (hK : Kp n = {z}) (hz : 1269 ≤ z) : kernelWeight n < 1131 / 1126 := by
  have hk := kernelRho_lt_1269 hn hK hz
  have hne : (Kp n).Nonempty := by rw [hK]; exact Finset.singleton_nonempty z
  have hg := twoAdicGap hn hne
  rw [kernelWeight_eq hn]
  set x : ℚ := (2 : ℚ) ^ n.factorization 2
  have hx : 0 < x := by positivity
  set e := kernelRho n - 1 with he
  have hk' : kernelRho n = 1 + e := by rw [he]; ring
  rw [hk'] at hk hg ⊢
  have hxe : 1 ≤ e * (x + 1) := by
    have : 1 / (x + 1) ≤ e := by linarith
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  have he0 : 0 < e := by nlinarith
  have hc : 0 ≤ 5 - 1126 * e := by linarith
  rw [show (1 + 1 / x) = (x + 1) / x by field_simp, div_mul_eq_mul_div, div_lt_div_iff₀ hx (by norm_num)]
  -- `e · (1131 x - 1126 (x+1)(1+e)) ≥ 5 - 2257 e > 0`
  have key : e * (1131 * x - (x + 1) * (1 + e) * 1126) ≥ 5 - 2257 * e := by
    nlinarith [mul_nonneg (show 0 ≤ e * (x + 1) - 1 by linarith) hc]
  nlinarith

/-- Theorem C, first step: `z ≥ 1269 ⇒` alternative (F) of Theorem D. -/
theorem fermatAlt {z : ℕ} (hK : Kp n = {z}) (hz : 1269 ≤ z) :
    n.factorization 3 = 1 ∧ n.factorization 5 = 1 ∧ 4 ∣ n.factorization 2 ∧
      ∀ p, p.Prime → p ∣ Nat.fermatNumber ((n.factorization 2).factorization 2) → p % 3 = 2 →
        2 ≤ n.factorization p ∧ Even (n.factorization p) := by
  rcases theoremD n hn with h | h
  · exact absurd h (not_le.2 (not_heavy hn hK hz))
  · exact h

omit hn in
theorem fermat_mod3 {t : ℕ} (ht : 1 ≤ t) : Nat.fermatNumber t % 3 = 2 := by
  unfold Nat.fermatNumber
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [pow_succ, pow_mul, Nat.add_mod, Nat.pow_mod]
  have h0 : 2 ^ 2 ^ s % 3 ≠ 0 := by
    intro h
    have := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)
    omega
  have h1 := Nat.mod_lt (2 ^ 2 ^ s) (show 3 > 0 by norm_num)
  have h2 : 2 ^ 2 ^ s % 3 = 1 ∨ 2 ^ 2 ^ s % 3 = 2 := by omega
  rcases h2 with h2 | h2 <;> rw [h2]

/-- under (F) with `Kp = {z}`: every prime `≡ 2 (mod 3)` of `F_{v₂(a)}` is `z`, and there is one -/
theorem fermat_unique {z : ℕ} (hK : Kp n = {z}) (hz : 1269 ≤ z) :
    2 ≤ (n.factorization 2).factorization 2 ∧
    z ∣ Nat.fermatNumber ((n.factorization 2).factorization 2) ∧ z % 3 = 2 ∧
    (∀ p, p.Prime → p ∣ Nat.fermatNumber ((n.factorization 2).factorization 2) → p % 3 = 2 → p = z) ∧
    Even (n.factorization z) := by
  obtain ⟨_, _, h4, hF⟩ := fermatAlt hn hK hz
  set a := n.factorization 2
  have ha0 : a ≠ 0 := by
    have h2 := two_dvd hn
    have := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' h2
    omega
  have ht : 2 ≤ a.factorization 2 := by
    have : 2 ^ 2 ∣ a := by simpa using h4
    exact (Nat.prime_two.pow_dvd_iff_le_factorization ha0).1 this
  have huniq : ∀ p, p.Prime → p ∣ Nat.fermatNumber (a.factorization 2) → p % 3 = 2 → p = z := by
    intro p hp hpF hp3
    obtain ⟨hv, _⟩ := hF p hp hpF hp3
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 (Nat.odd_fermatNumber _)) (even_iff_two_dvd.2 hpF)
    have hpn : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
    have hmem : p ∈ Kp n := mem_Kp.2 ⟨Nat.mem_primeFactors.2 ⟨hp, hpn, hn.2.ne'⟩, hp2, hv⟩
    rw [hK, Finset.mem_singleton] at hmem
    exact hmem
  obtain ⟨p, hp, hpF, hp3⟩ := UPN.exists_prime_mod3 _ (fermat_mod3 (t := a.factorization 2) (by omega))
  have hpz := huniq p hp hpF hp3
  subst hpz
  exact ⟨ht, hpF, hp3, huniq, (hF p hp hpF hp3).2⟩

end perfect

end ThmC

end HargraveSourceThmCWeight

section HargraveSourceClassifyChecker

/-!
# Finite classification step: the checker (no Mathlib; core `Nat`/`List` only)

Setting: `n = 2^a z^e m` unitary perfect, `m` odd squarefree, `z` an odd prime not dividing `m`,
`Q` = primes of `m`.  Then `cA a * (z^e + 1) * ∏_{p∈Q} (p+1) = 2^(a+1) z^e ∏_{p∈Q} p` with `cA 0 = 1`,
`cA a = 2^a + 1` (`a ≥ 1`).  For each `a ≤ A` a chase `F` lists primes forced into `Q` (each divides
the running product `acc`), and ends with
* `X q` : an odd prime `q ≠ z` with `q² ∣ acc` (impossible),
* `Z`   : `z^(e+1) ∣ acc` (impossible),
* `C u v` : `acc = 2^u z^v ∏ F`; then `Q = F`, and if `2^u z^v = 2^(a+1) z^e` the number
  `2^a z^e ∏ F` must be in the list `sols`.
Primality: trial division (`isPrimeT`) below `2^20`, Pratt certificates (`prattOk`) for larger primes.
-/

namespace Classify

open ThmA (lprod)

def rbound (q : Nat) : Nat := 2 ^ (Nat.log2 q / 2 + 1)

def isPrimeT (q : Nat) : Bool :=
  decide (2 ≤ q) && (List.range (rbound q)).all (fun d => decide (d < 2) || (q % d != 0))

/-- `pmAux k b e m = b^e % m` whenever `e < 2^k` -/
def pmAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | k + 1, b, e, m =>
      if e = 0 then 1 % m else
      if e % 2 = 1 then pmAux k (b * b % m) (e / 2) m * b % m else pmAux k (b * b % m) (e / 2) m

def powMod (b e m : Nat) : Nat := pmAux (Nat.log2 e + 1) b e m

/-- Pratt certificates, checked in order; a factor `q` of `p - 1` must be certified earlier or pass
trial division. -/
def prattOk : List Nat → List (Nat × Nat × List (Nat × Nat)) → Bool
  | _, [] => true
  | known, (p, a, fs) :: rest =>
      decide (2 ≤ p) && (p - 1 == lprod (fs.map fun x => x.1 ^ x.2)) &&
      fs.all (fun x => known.contains x.1 || (decide (x.1 < 2 ^ 20) && isPrimeT x.1)) &&
      (powMod a (p - 1) p == 1) && fs.all (fun x => powMod a ((p - 1) / x.1) p != 1) &&
      prattOk (p :: known) rest

def primeOk (big : List Nat) (q : Nat) : Bool :=
  big.contains q || (decide (q < 2 ^ 20) && isPrimeT q)

def cA (a : Nat) : Nat := if a = 0 then 1 else 2 ^ a + 1

end Classify

end HargraveSourceClassifyChecker

section HargraveSourceClassifyCert

/-! # Finite classification step: certificates (generated by gen_classify.py) and kernel checks -/


namespace Classify

end Classify

end HargraveSourceClassifyCert

section HargraveSourceClassifySound

/-!
# Finite classification step: soundness

* `powMod_eq` : the kernel-friendly modular power is `b^e % m`;
* `prattOk_sound` : Pratt certificates prove primality (via Mathlib's `lucas_primality`);
* `entry_sound` : a checked chase entry for exponent `a` proves that `2^a z^e ∏ Q` is in `sols`;
* `classified_of_ok` : a checked case gives `Classified z e A sols`.
-/

namespace Classify

open ThmA (lprod lprod_eq list_prod_dvd not_sq_dvd_prod_primes IsUnitaryPerfect)

theorem isPrimeT_sound {q : ℕ} (h : isPrimeT q = true) : q.Prime := ThmA.isPrimeB_sound h

theorem pmAux_eq : ∀ (k b e m : ℕ), e < 2 ^ k → pmAux k b e m = b ^ e % m := by
  intro k
  induction k with
  | zero =>
    intro b e m he
    have h0 : e = 0 := by simpa using he
    subst h0
    simp [pmAux]
  | succ k ih =>
    intro b e m he
    by_cases h0 : e = 0
    · subst h0
      simp [pmAux]
    · have he2 : e / 2 < 2 ^ k := by
        rw [pow_succ] at he
        omega
      have hr := ih (b * b % m) (e / 2) m he2
      by_cases h1 : e % 2 = 1
      · simp only [pmAux, h0, h1, ↓reduceIte]
        rw [hr, ← Nat.pow_mod, Nat.mod_mul_mod]
        have hb : b ^ e = (b * b) ^ (e / 2) * b := by
          rw [← sq, ← pow_mul, ← pow_succ]
          congr 1
          omega
        rw [hb]
      · simp only [pmAux, h0, h1, ↓reduceIte]
        rw [hr, ← Nat.pow_mod]
        have hb : b ^ e = (b * b) ^ (e / 2) := by
          rw [← sq, ← pow_mul]
          congr 1
          omega
        rw [hb]

theorem powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m :=
  pmAux_eq _ _ _ _ Nat.lt_log2_self

theorem lucas_nat {p a : ℕ} (fs : List (ℕ × ℕ)) (hp : 2 ≤ p)
    (hprod : p - 1 = lprod (fs.map fun x => x.1 ^ x.2))
    (hpr : ∀ x ∈ fs, x.1.Prime)
    (h1 : powMod a (p - 1) p = 1)
    (h2 : ∀ x ∈ fs, powMod a ((p - 1) / x.1) p ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [powMod_eq] at h1
    have h3 : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', h1, Nat.mod_eq_of_lt (by omega)]
    simpa using h3
  · intro q hq hqd heq
    have hmem : ∃ x ∈ fs, x.1 = q := by
      rw [hprod, lprod_eq] at hqd
      obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).1 hqd
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact ⟨x, hx, ((Nat.prime_dvd_prime_iff_eq hq (hpr x hx)).1 (hq.dvd_of_dvd_pow hqy)).symm⟩
    obtain ⟨x, hx, rfl⟩ := hmem
    apply h2 x hx
    rw [powMod_eq]
    have h3 : ((a ^ ((p - 1) / x.1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using heq
    rw [ZMod.natCast_eq_natCast_iff'] at h3
    rw [h3, Nat.mod_eq_of_lt (by omega)]

theorem prattOk_sound : ∀ (cert : List (ℕ × ℕ × List (ℕ × ℕ))) (known : List ℕ),
    prattOk known cert = true → (∀ q ∈ known, q.Prime) → ∀ x ∈ cert, x.1.Prime := by
  intro cert
  induction cert with
  | nil =>
    intro _ _ _ x hx
    simp at hx
  | cons ent rest ih =>
    obtain ⟨p, a, fs⟩ := ent
    intro known hc hk
    simp only [prattOk, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨h2p, hprod⟩, hfs⟩, h1⟩, h2⟩, hrest⟩ := hc
    have hpr : ∀ x ∈ fs, x.1.Prime := by
      intro x hx
      have h := List.all_eq_true.1 hfs x hx
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · exact hk _ (by simpa using h)
      · rw [Bool.and_eq_true] at h
        exact isPrimeT_sound h.2
    have hp : p.Prime := lucas_nat fs (of_decide_eq_true h2p) (beq_iff_eq.1 hprod) hpr
      (beq_iff_eq.1 h1) (fun x hx => bne_iff_ne.1 (List.all_eq_true.1 h2 x hx))
    have hrest' := ih (p :: known) hrest (by
      intro q hq
      rcases List.mem_cons.1 hq with hq | hq
      · rw [hq]; exact hp
      · exact hk q hq)
    intro x hx
    rcases List.mem_cons.1 hx with hx | hx
    · rw [hx]; exact hp
    · exact hrest' x hx

section chase

variable {z e a : ℕ} {Q : Finset ℕ} (hz : z.Prime) (hz2 : z ≠ 2) (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2)
  (hzQ : z ∉ Q)
  (hE : cA a * (z ^ e + 1) * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * z ^ e * ∏ p ∈ Q, p)
include hz hz2 hQ hzQ hE

theorem coprime_rhs {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z) (k : ℕ) :
    Nat.Coprime (q ^ k) (2 ^ (a + 1) * z ^ e) := by
  apply Nat.Coprime.pow_left
  exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ((Nat.coprime_primes hq Nat.prime_two).2 hq2))
    (Nat.Coprime.pow_right _ ((Nat.coprime_primes hq hz).2 hqz))

theorem z_mem {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z)
    (hd : q ∣ cA a * (z ^ e + 1) * ∏ p ∈ Q, (p + 1)) : q ∈ Q := by
  rw [hE] at hd
  have hc := coprime_rhs hz hz2 hQ hzQ hE hq hq2 hqz 1
  rw [pow_one] at hc
  have h3 := hc.dvd_of_dvd_mul_left hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h3
  exact ((Nat.prime_dvd_prime_iff_eq hq (hQ r hr).1).1 hqr) ▸ hr

end chase

/-! ## From the certificate to the classification statement -/

end Classify

end HargraveSourceClassifySound

section HargraveSourceFermatCert

/-!
# Fermat residue facts used by Theorem C (solve-attempt/PROOFS.txt §9): data and kernel checks (no Mathlib)

`divF f t` tests `f ∣ F_t = 2^(2^t) + 1` as `2^(2^t) ≡ -1 (mod f)` with a fast modular power.
Primes are certified by Pratt certificates (`fermatPrimes`, generated by gen_fermat.py) or trial division below 2^20.
-/


namespace Fermat

open Classify (powMod prattOk primeOk)

set_option maxRecDepth 100000 in
def fermatPrimes : List (Nat × Nat × List (Nat × Nat)) :=
  [(2424833, 3, [(2, 16), (37, 1)]),
   (6700417, 5, [(2, 7), (3, 1), (17449, 1)]),
   (13631489, 15, [(2, 20), (13, 1)]),
   (26017793, 3, [(2, 16), (397, 1)]),
   (45592577, 3, [(2, 12), (11131, 1)]),
   (63766529, 13, [(2, 16), (7, 1), (139, 1)]),
   (167772161, 3, [(2, 25), (5, 1)]),
   (825753601, 23, [(2, 19), (3, 2), (5, 2), (7, 1)]),
   (1214251009, 7, [(2, 21), (3, 1), (193, 1)]),
   (6487031809, 7, [(2, 14), (3, 2), (29, 1), (37, 1), (41, 1)]),
   (70525124609, 3, [(2, 21), (33629, 1)]),
   (190274191361, 3, [(2, 14), (5, 1), (11, 1), (211153, 1)])]

set_option maxRecDepth 100000 in
def fermatBig : List Nat := fermatPrimes.map (·.1)

set_option maxRecDepth 100000 in
def divF (f t : Nat) : Bool := decide (2 ≤ f) && (powMod 2 (2 ^ t) f == f - 1)

/- candidate repeated primes z (≥ 1269, ≡ 2 mod 3) dividing F_t, with t -/
set_option maxRecDepth 100000 in
def candList : List (Nat × Nat) :=
  [(65537, 4), (2424833, 9), (45592577, 10), (974849, 11), (114689, 12), (26017793, 12), (63766529, 12),
   (190274191361, 12), (13631489, 18), (70525124609, 19), (167772161, 23)]

/- the other divisors below 2·10^11 of F_t, 5 ≤ t ≤ 36, found by fermat_div.py (prime ones) -/
set_option maxRecDepth 100000 in
def secondList : List (Nat × Nat × Nat) :=
  [(2424833, 9, 7455602825647884208337395736200454918783366342657),
   (974849, 11, 3560841906445833920513),
   (114689, 12, 26017793), (26017793, 12, 114689), (63766529, 12, 114689), (190274191361, 12, 114689),
   (13631489, 18, 81274690703860512587777),
   (70525124609, 19, 37590055514133754286524446080499713)]

set_option maxRecDepth 100000 in
theorem fermatPrimes_ok : prattOk [] fermatPrimes = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cand_ok : candList.all (fun x => primeOk fermatBig x.1 && divF x.1 x.2 && (x.1 % 3 == 2) &&
    (x.1 % 2 ^ (x.2 + 2) == 1)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem second_ok : secondList.all (fun x => divF x.2.2 x.2.1 && (x.2.2 % 3 == 2) &&
    (Nat.gcd x.2.2 x.1 == 1)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem t10_ok : (primeOk fermatBig 6487031809 && divF 6487031809 10 && (6487031809 % 3 == 1) &&
    (6487031809 % 5 == 4)) = true := by decide +kernel

end Fermat

end HargraveSourceFermatCert

section HargraveSourceFermatMain

/-!
# Fermat residue facts used by Theorem C (solve-attempt/PROOFS.txt §9), machine-checked

`F_t = Nat.fermatNumber t = 2^(2^t) + 1`.

* `fermat_candidates`: each `(z, t)` in `candList` (65537/F_4, 2424833/F_9, 45592577/F_10, 974849/F_11,
  114689, 26017793, 63766529, 190274191361/F_12, 13631489/F_18, 70525124609/F_19, 167772161/F_23):
  `z` prime, `z ∣ F_t`, `z ≡ 2 (mod 3)`, `z ≡ 1 (mod 2^(t+2))`.
* `fermat_others`: 641, 6700417 ∣ F_5; 274177 ∣ F_6; 319489 ∣ F_11; 1214251009 ∣ F_15; 825753601 ∣ F_16;
  all prime, each `< 1269` or `≡ 1 (mod 3)`; and `4294967297 = 641 · 6700417` (`fermat_composite`).
* `fermat_second`: for `z` = 2424833 (t = 9), 974849 (11), 114689, 26017793, 63766529, 190274191361 (12),
  13631489 (18), 70525124609 (19): `F_t` has a prime factor `p ≡ 2 (mod 3)` with `p ≠ z`.
* `fermat_t10`: 6487031809 is prime, divides `F_10`, is `≡ 1 (mod 3)` and `≡ 4 (mod 5)`.
* `fermat_small`: `F_0, …, F_4 = 3, 5, 17, 257, 65537`.

Not covered here: the completeness of the list of divisors below `2·10^11` of `F_t`, `5 ≤ t ≤ 36`
(exhaustive search `fermat_div.py`, computer-assisted).
-/

namespace Fermat

open Classify (powMod powMod_eq prattOk prattOk_sound primeOk isPrimeT_sound)

theorem fermatBig_prime {q : ℕ} (hq : q ∈ fermatBig) : q.Prime := by
  unfold fermatBig at hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
  exact prattOk_sound fermatPrimes [] fermatPrimes_ok (by simp) x hx

theorem primeOk_sound' {q : ℕ} (h : primeOk fermatBig q = true) : q.Prime := by
  unfold primeOk at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact fermatBig_prime (by simpa using h)
  · rw [Bool.and_eq_true] at h
    exact isPrimeT_sound h.2

theorem divF_sound {f t : ℕ} (h : divF f t = true) : f ∣ Nat.fermatNumber t := by
  unfold divF at h
  rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, powMod_eq] at h
  obtain ⟨hf, hm⟩ := h
  have hd := Nat.div_add_mod (2 ^ (2 ^ t)) f
  rw [hm] at hd
  refine ⟨2 ^ (2 ^ t) / f + 1, ?_⟩
  unfold Nat.fermatNumber
  rw [Nat.mul_succ]
  omega

theorem fermat_candidates : ∀ x ∈ candList,
    x.1.Prime ∧ x.1 ∣ Nat.fermatNumber x.2 ∧ x.1 % 3 = 2 ∧ x.1 % 2 ^ (x.2 + 2) = 1 := by
  intro x hx
  have h := List.all_eq_true.1 cand_ok x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hp, hd⟩, h3⟩, h2⟩ := h
  exact ⟨primeOk_sound' hp, divF_sound hd, h3, h2⟩

theorem fermat_second : ∀ x ∈ secondList,
    ∃ p, p.Prime ∧ p ∣ Nat.fermatNumber x.2.1 ∧ p % 3 = 2 ∧ p ≠ x.1 := by
  intro x hx
  have h := List.all_eq_true.1 second_ok x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hd, h3⟩, hg⟩ := h
  obtain ⟨p, hp, hpf, hp3⟩ := UPN.exists_prime_mod3 _ h3
  refine ⟨p, hp, hpf.trans (divF_sound hd), hp3, ?_⟩
  intro hpz
  have h1 : p ∣ Nat.gcd x.2.2 x.1 := Nat.dvd_gcd hpf (hpz ▸ dvd_refl p)
  rw [hg] at h1
  exact hp.one_lt.ne' (Nat.dvd_one.1 h1)

theorem fermat_t10 : (6487031809 : ℕ).Prime ∧ 6487031809 ∣ Nat.fermatNumber 10 ∧
    6487031809 % 3 = 1 ∧ 6487031809 % 5 = 4 := by
  have h := t10_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hp, hd⟩, _⟩, _⟩ := h
  exact ⟨primeOk_sound' hp, divF_sound hd, by norm_num, by norm_num⟩

end Fermat

end HargraveSourceFermatMain

section HargraveSourceThmCCert

/-!
# Theorem C, Fermat step: data and kernel checks (no Mathlib).  Generated by gen_thmc.py.

* `killBig` : `(t, q)`, `q` prime (Pratt certificates `thmcPrimes`), `q ∣ F_t`, `q ≡ 2 (mod 3)`, `q < 1269` or
  `q ≥ 192634437193`.
* `searchList` : `(t, p0, c)`; no `p0 + j·3·2^(t+2)`, `j < c`, divides `F_t` (`2^(2^t) ≢ -1`), and these cover all
  `p ≡ 1 (mod 2^(t+2))`, `p ≡ 2 (mod 3)`, `p < 192634437193`.
* `certG419` : gap certificate, `19 ∉ Q` ⇒ `ρ(Q) ≤ 2 - 1/1000` or `ρ(Q) > 2` (engine of `GapsChecker`).
-/


namespace ThmC

open Classify (powMod prattOk primeOk)

set_option maxRecDepth 100000 in
def thmcPrimes : List (Nat × Nat × List (Nat × Nat)) :=
  [(2710954639361, 3, [(2, 16), (5, 1), (11, 1), (752107, 1)]),
   (4485296422913, 3, [(2, 23), (503, 1), (1063, 1)]),
   (25991531462657, 3, [(2, 29), (48413, 1)]),
   (2998279, 3, [(2, 1), (3, 2), (166571, 1)]),
   (67280421310721, 3, [(2, 8), (5, 1), (47, 1), (373, 1), (2998279, 1)]),
   (76861124116481, 7, [(2, 29), (5, 1), (11, 1), (19, 1), (137, 1)]),
   (640126220763137, 3, [(2, 32), (103, 1), (1447, 1)]),
   (3853149761, 6, [(2, 6), (5, 1), (719, 1), (16747, 1)]),
   (1238926361552897, 3, [(2, 11), (157, 1), (3853149761, 1)]),
   (1230263, 5, [(2, 1), (11, 1), (55921, 1)]),
   (2327042503868417, 3, [(2, 17), (14431, 1), (1230263, 1)]),
   (2405286912458753, 3, [(2, 31), (7, 1), (53, 1), (3019, 1)]),
   (1896229, 2, [(2, 2), (3, 2), (52673, 1)]),
   (18533742247, 6, [(2, 1), (3, 3), (181, 1), (1896229, 1)]),
   (116503103764643, 2, [(2, 1), (7, 1), (449, 1), (18533742247, 1)]),
   (59649589127497217, 3, [(2, 9), (116503103764643, 1)]),
   (9318347, 2, [(2, 1), (17, 1), (274069, 1)]),
   (1766730974551267606529, 11, [(2, 36), (31, 1), (89, 1), (9318347, 1)]),
   (2252461, 2, [(2, 2), (3, 1), (5, 1), (7, 1), (31, 1), (173, 1)]),
   (1045429261, 6, [(2, 2), (3, 1), (5, 1), (59, 1), (295319, 1)]),
   (52795084261, 11, [(2, 2), (3, 1), (5, 1), (15377, 1), (57223, 1)]),
   (64658705994591851009055774868504577, 3, [(2, 24), (31, 1), (2252461, 1), (1045429261, 1), (52795084261, 1)]),
   (9920257, 11, [(2, 8), (3, 1), (12917, 1)]),
   (49765687, 3, [(2, 1), (3, 1), (103, 1), (80527, 1)]),
   (860444447189, 2, [(2, 2), (19, 1), (27271, 1), (415153, 1)]),
   (151977745250209, 17, [(2, 5), (3, 2), (37, 1), (163, 1), (577, 1), (151643, 1)]),
   (7751061099802522589358967058392886922693580423169, 3, [(2, 19), (229, 1), (9920257, 1), (49765687, 1), (860444447189, 1), (151977745250209, 1)])]

set_option maxRecDepth 100000 in
def thmcBig : List Nat := thmcPrimes.map (·.1)

set_option maxRecDepth 100000 in
def killBig : List (Nat × Nat) :=
  [(2, 17), (3, 257), (5, 641), (6, 67280421310721), (7, 59649589127497217), (8, 1238926361552897), (13, 2710954639361), (15, 2327042503868417), (17, 7751061099802522589358967058392886922693580423169), (21, 4485296422913), (22, 64658705994591851009055774868504577), (25, 25991531462657), (26, 76861124116481), (28, 1766730974551267606529), (29, 2405286912458753), (30, 640126220763137)]

set_option maxRecDepth 100000 in
def searchList : List (Nat × Nat × Nat) :=
  [(14, 65537, 979790), (16, 262145, 244948), (20, 4194305, 15309), (24, 67108865, 957), (27, 1073741825, 119), (31, 17179869185, 7), (32, 17179869185, 4), (33, 68719476737, 2), (34, 68719476737, 1), (35, 274877906945, 0)]

set_option maxRecDepth 100000 in
def divF (f t : Nat) : Bool := decide (2 ≤ f) && (powMod 2 (2 ^ t) f == f - 1)

set_option maxRecDepth 100000 in
def sqIter (p : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => sqIter p k (x * x % p)

/- no `p0 + j·step`, `j < c`, satisfies `2^(2^t) ≡ -1` -/
set_option maxRecDepth 100000 in
def noHit (t p0 step : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => (sqIter (p0 + j * step) t (2 % (p0 + j * step)) != p0 + j * step - 1) && noHit t p0 step j

set_option maxRecDepth 100000 in
def searchOk (x : Nat × Nat × Nat) : Bool :=
  decide (2 ≤ x.1) && decide (x.2.1 < 3 * 2 ^ (x.1 + 2)) && (x.2.1 % 2 ^ (x.1 + 2) == 1) && (x.2.1 % 3 == 2) &&
    decide (192634437193 ≤ x.2.1 + x.2.2 * (3 * 2 ^ (x.1 + 2))) && decide (2 ≤ x.2.1) &&
    noHit x.1 x.2.1 (3 * 2 ^ (x.1 + 2)) x.2.2

set_option maxRecDepth 100000 in
def P419 : Gaps.Params := ⟨fun x => x == 19, 1, 1000, true⟩

set_option maxRecDepth 100000 in
def certG419 : ThmA.Cert := (.K [] 2 (.A 5 [] (.K [3] 1 (.A 7 [] (.K [] 3 (.A 13 [3] (.K [7] 1 (.A 28 [3,5] (.A 31 [] (.K [] 5 .U (.A 56 [3] (.A 79 [2,3] (.K [5] 4 (.A 103 [] (.K [13] 3 .U (.A 127 [] (.K [] 7 .U (.A 157 [] (.K [79] 1 .U (.A 160 [] (.A 320 [3] (.A 631 [5,7] (.K [79] 3 (.A 1264 [3,13] (.A 1663 [] (.K [13] 7 (.A 3328 [3,5,23] (.A 6656 [3,7] (.A 8191 [] (.K [] 13 (.A 16381 [3,53] (.K [8191] 1 (.A 32764 [3,61,181] (.A 65528 [3,5,7] (.A 131056 [3,7,17] (.A 131071 [] (.K [] 17 (.A 262144 [3,7,11] .T) (.A 262112 [3,7] .T)))))) (.A 16384 [3] (.A 32768 [3,7,61] (.A 65536 [3,5,7] (.A 131071 [3,17] (.K [] 17 .T (.A 131072 [] .T)))))))) (.A 13312 [3,53] (.A 26624 [3,61] (.A 53248 [3,5,7] .T))))))) (.A 2528 [3,23] (.A 5056 [3,7] (.A 8191 [5] (.K [] 13 (.A 16381 [2,3] (.K [8191] 1 .T (.A 16384 [3] .T))) (.A 10112 [2,3] .T)))))))) (.A 640 [] (.A 1280 [2,3] (.A 1663 [] (.K [13] 7 (.A 3328 [5,7,23] (.A 6656 [3] .T)) (.A 2053 [23] (.K [13,79] 1 .T (.A 2560 [7] (.A 5120 [3] .T)))))))))))))))))) (.A 103 [] (.K [13] 3 (.A 127 [] (.K [] 7 .U (.A 208 [3,5] (.A 416 [3,11] (.A 823 [2,3,7] (.K [103] 3 (.A 1279 [3] (.K [5] 8 (.A 2557 [5,23] (.K [1279] 1 .T (.A 2560 [] .T))) (.A 1648 [5] (.A 3296 [3,23] .T)))) (.A 832 [] (.A 1279 [3] (.K [5] 8 .T (.A 1664 [3] .T)))))))))) (.A 112 [] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 512 [3,5,7,11] (.A 1024 [2,3,5] (.A 1039 [] (.K [5,13] 4 .T (.A 1279 [3] (.K [5] 8 .T (.A 1663 [2] (.K [13] 7 .T (.A 2048 [3,23] .T)))))))))) (.A 224 [3] (.A 448 [3,5,7,11] (.A 896 [3,7] .T)))))))))))))) (.A 16 [3] (.A 31 [3] (.K [] 5 (.A 61 [2,3,5] (.K [31] 1 (.A 79 [3] (.K [5] 4 (.A 127 [3,11] (.K [] 7 (.A 157 [] (.K [79] 1 (.A 223 [] (.K [7] 5 (.A 313 [3,11] (.K [157] 1 (.A 487 [5] (.K [61] 3 (.A 976 [3,5,7] (.A 1783 [3,5] (.K [223] 3 (.A 2503 [3,23] (.K [313] 3 .T (.A 3568 [5] .T))) (.A 1952 [3] (.A 2503 [3,23] (.K [313] 3 .T (.A 3904 [3,5] .T))))))) (.A 628 [3,5,7] (.A 1256 [3,5] (.A 1783 [] (.K [223] 3 .T (.A 1951 [] (.K [61] 5 .T (.A 2503 [3,23] (.K [313] 3 .T (.A 2512 [] .T))))))))))) (.A 448 [5] (.A 487 [] (.K [61] 3 (.A 976 [3,7] (.A 1783 [3,5] (.K [223] 3 .T (.A 1952 [3] .T)))) (.A 896 [3,7] (.A 1783 [3,5] (.K [223] 3 .T (.A 1792 [] .T))))))))) (.A 313 [3,11] (.K [157] 1 (.A 487 [2,3] (.K [61] 3 (.A 976 [2,3,5,7] (.A 1777 [3,5] (.K [7,127] 1 .T (.A 1952 [3] .T)))) (.A 628 [3,5,7] (.A 853 [] (.K [7,61] 1 .T (.A 1256 [2,3,5] .T)))))) (.A 316 [] (.A 487 [2,3] (.K [61] 3 (.A 976 [2,3,5,7] .T) (.A 632 [3,7] (.A 853 [] (.K [7,61] 1 .T (.A 1264 [2,3,5] .T))))))))))) (.A 223 [] (.K [7] 5 (.A 448 [3,5,11] (.A 487 [] (.K [61] 3 (.A 631 [3,7] (.K [79] 3 (.A 1264 [3,5,7,13] .T) (.A 976 [3,7] .T))) (.A 631 [3,7] (.K [79] 3 (.A 1264 [3,5,13] .T) (.A 896 [3] .T)))))) (.A 256 [3,11] (.A 487 [2,3] (.K [61] 3 (.A 631 [2,3,7] (.K [79] 3 .T (.A 976 [2,5,7] .T))) (.A 512 [3,7] .T)))))))) (.A 157 [] (.K [79] 1 (.A 223 [] (.K [7] 5 (.A 313 [3] (.K [157] 1 (.A 487 [5] (.K [61] 3 (.A 976 [3,5,7] .T) (.A 628 [5,7] .T))) (.A 448 [5] (.A 487 [] (.K [61] 3 (.A 976 [3,7] .T) (.A 896 [3,7] .T)))))) (.A 313 [3] (.K [157] 1 (.A 487 [2,3] (.K [61] 3 (.A 976 [5,7] .T) (.A 628 [5,7] .T))) (.A 316 [] (.A 487 [2,3] (.K [61] 3 .T (.A 632 [3,7] .T)))))))) (.A 160 [] (.A 223 [] (.K [7] 5 (.A 448 [3,5] .T) (.A 320 [3] .T)))))))) (.A 124 [3,11] (.A 127 [] (.K [] 7 (.A 139 [] (.K [5,7] 2 (.A 277 [3,11] (.K [139] 1 (.A 487 [] (.K [61] 3 .T (.A 556 [3,7] .T))) (.A 280 [] (.A 487 [] (.K [61] 3 .T (.A 560 [3,7] .T)))))) (.A 223 [3] (.K [7] 5 (.A 448 [2,3,5,11] .T) (.A 256 [3,11] (.A 487 [2,3,11] (.K [61] 3 .T (.A 512 [3,7] .T)))))))) (.A 139 [] (.K [5,7] 2 (.A 277 [3] (.K [139] 1 .T (.A 280 [] .T))) (.A 223 [3] (.K [7] 5 (.A 448 [2,3,5,11] .T) (.A 248 [3] .T)))))))))) (.A 64 [3] (.A 79 [3] (.K [5] 4 (.A 127 [3] (.K [] 7 (.A 157 [] (.K [79] 1 (.A 223 [2] (.K [7] 5 (.A 313 [3,11,13] (.K [157] 1 (.A 628 [3,5,7] .T) (.A 448 [5] .T))) (.A 313 [3,11,13] (.K [157] 1 (.A 433 [] (.K [7,31] 1 .T (.A 628 [3,5,7] .T))) (.A 316 [] (.A 433 [] (.K [7,31] 1 .T (.A 632 [3,7] .T)))))))) (.A 223 [2] (.K [7] 5 (.A 448 [3,5,11,13] .T) (.A 256 [3,11,13] (.A 433 [3] (.K [7,31] 1 .T (.A 512 [3,7] .T)))))))) (.A 157 [] (.K [79] 1 (.A 223 [2] (.K [7] 5 (.A 313 [3,13] (.K [157] 1 .T (.A 448 [5] .T))) (.A 313 [3,13] (.K [157] 1 .T (.A 316 [] .T))))) (.A 160 [] (.A 223 [2] (.K [7] 5 .T (.A 320 [3,13] .T)))))))) (.A 127 [3] (.K [] 7 (.A 139 [] (.K [5,7] 2 (.A 277 [3,11,13] (.K [139] 1 .T (.A 280 [] .T))) (.A 223 [2,3] (.K [7] 5 (.A 448 [3,5,11,13] .T) (.A 256 [3,11,13] .T))))) (.A 128 [] (.A 139 [] (.K [5,7] 2 .T (.A 223 [2,3] (.K [7] 5 .T (.A 256 [3,13] .T))))))))))))) (.A 32 [] (.A 64 [2,3,5] (.A 79 [3] (.K [5] 4 .T (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))))))) (.A 12 [3] (.A 24 [3] .T)))) (.A 7 [] (.K [] 3 (.A 11 [] (.K [3] 2 (.A 13 [] (.K [7] 1 (.A 28 [3,5] (.A 31 [] (.K [] 5 (.A 43 [] (.K [11] 2 (.A 61 [3] (.K [31] 1 (.A 103 [3,5] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] (.A 487 [3,7] (.K [61] 3 (.A 823 [3,7] (.K [103] 3 .T (.A 976 [7] .T))) (.A 512 [3,7] .T)))) (.A 208 [3,5] (.A 416 [3,7] .T)))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 487 [5,7] (.K [61] 3 .T (.A 512 [3,7] .T)))) (.A 248 [3] (.A 487 [3,5,7] (.K [61] 3 .T (.A 496 [] .T))))))))) (.A 88 [3,5] (.A 103 [] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] (.A 512 [3,7] .T)) (.A 208 [3,5] .T))) (.A 127 [3] (.K [] 7 (.A 256 [3,11,13] .T) (.A 176 [3] .T)))))))) (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] .T) (.A 208 [5] .T))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [2,3,5,11] .T) (.A 248 [2,3,5] .T)))))) (.A 64 [3] (.A 103 [3] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] .T) (.A 208 [5] .T))) (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))))) (.A 43 [] (.K [11] 2 (.A 88 [3,5] .T) (.A 56 [3] (.A 103 [3] (.K [13] 3 .T (.A 112 [] .T))))))))) (.A 24 [3] (.A 31 [3] (.K [] 5 (.A 43 [] (.K [11] 2 (.A 61 [5] (.K [31] 1 (.A 124 [3,5,11] .T) (.A 88 [3,5] .T))) (.A 61 [5] (.K [31] 1 (.A 124 [2,3,11] .T) (.A 64 [3] .T))))) (.A 43 [] (.K [11] 2 .T (.A 48 [] .T)))))))) (.A 13 [] (.K [7] 1 (.A 23 [3] (.K [3] 3 (.A 31 [5] (.K [] 5 (.A 61 [3] (.K [31] 1 (.A 103 [3,7] (.K [13] 3 .T (.A 124 [11] .T))) (.A 64 [3] (.A 103 [7] (.K [13] 3 .T (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))) (.A 48 [3] .T))) (.A 28 [5] (.A 31 [] (.K [] 5 (.A 47 [2] (.K [3] 4 (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 .T (.A 124 [11] .T))) (.A 96 [3] .T))) (.A 61 [3] (.K [31] 1 .T (.A 64 [3] .T))))) (.A 47 [2] (.K [3] 4 .T (.A 56 [3] .T)))))))) (.A 16 [3] (.A 23 [2] (.K [3] 3 (.A 31 [3] (.K [] 5 (.A 61 [3,5] (.K [31] 1 .T (.A 64 [3] .T))) (.A 48 [3] .T))) (.A 31 [3] (.K [] 5 .T (.A 32 [] .T)))))))))) (.A 8 [] (.A 11 [] (.K [3] 2 (.A 24 [3] .T) (.A 16 [3] .T)))))))) (.A 6 [] (.A 7 [] (.K [] 3 .T (.A 12 [] .T)))))

set_option maxRecDepth 100000 in
theorem thmcPrimes_ok : prattOk [] thmcPrimes = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kill_ok : killBig.all (fun x => primeOk thmcBig x.2 && divF x.2 x.1 && (x.2 % 3 == 2) &&
    (decide (x.2 < 1269) || decide (192634437193 ≤ x.2))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem certG419_ok : Gaps.gcheck P419 certG419 [] 1 1 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem search_ok_20 : searchOk (20, 4194305, 15309) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem search_ok_24 : searchOk (24, 67108865, 957) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem search_ok_27 : searchOk (27, 1073741825, 119) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem search_ok_31 : searchOk (31, 17179869185, 7) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem search_ok_32 : searchOk (32, 17179869185, 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem search_ok_33 : searchOk (33, 68719476737, 2) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem search_ok_34 : searchOk (34, 68719476737, 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem search_ok_35 : searchOk (35, 274877906945, 0) = true := by decide +kernel

end ThmC

end HargraveSourceThmCCert

section FermatProductTable

/-!
Kernel-checked products for the two largest searches in Mason Hargrave’s
Fermat-prime classification. Each gcd test covers a block of 65,536
candidate divisors using multiplication in a balanced tree.
-/

namespace Erdos1052.FermatProductTable

def blockProduct (p0 step lo : Nat) : Nat → Nat
  | 0 => p0 + lo * step
  | k + 1 => blockProduct p0 step lo k * blockProduct p0 step (lo + 2 ^ k) k

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_14_0 :
    Nat.gcd (blockProduct 65537 196608 (0 * 65536) 16) (2 ^ (2 ^ 14) + 1) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_14_1 :
    Nat.gcd (blockProduct 65537 196608 (1 * 65536) 16) (2 ^ (2 ^ 14) + 1) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_14_2 :
    Nat.gcd (blockProduct 65537 196608 (2 * 65536) 16) (2 ^ (2 ^ 14) + 1) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_14_3 :
    Nat.gcd (blockProduct 65537 196608 (3 * 65536) 16) (2 ^ (2 ^ 14) + 1) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_14_4 :
    Nat.gcd (blockProduct 65537 196608 (4 * 65536) 16) (2 ^ (2 ^ 14) + 1) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_14_5 :
    Nat.gcd (blockProduct 65537 196608 (5 * 65536) 16) (2 ^ (2 ^ 14) + 1) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_14_6 :
    Nat.gcd (blockProduct 65537 196608 (6 * 65536) 16) (2 ^ (2 ^ 14) + 1) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_14_7 :
    Nat.gcd (blockProduct 65537 196608 (7 * 65536) 16) (2 ^ (2 ^ 14) + 1) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_14_8 :
    Nat.gcd (blockProduct 65537 196608 (8 * 65536) 16) (2 ^ (2 ^ 14) + 1) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_14_9 :
    Nat.gcd (blockProduct 65537 196608 (9 * 65536) 16) (2 ^ (2 ^ 14) + 1) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_14_10 :
    Nat.gcd (blockProduct 65537 196608 (10 * 65536) 16) (2 ^ (2 ^ 14) + 1) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_14_11 :
    Nat.gcd (blockProduct 65537 196608 (11 * 65536) 16) (2 ^ (2 ^ 14) + 1) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_14_12 :
    Nat.gcd (blockProduct 65537 196608 (12 * 65536) 16) (2 ^ (2 ^ 14) + 1) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_14_13 :
    Nat.gcd (blockProduct 65537 196608 (13 * 65536) 16) (2 ^ (2 ^ 14) + 1) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_14_14 :
    Nat.gcd (blockProduct 65537 196608 (14 * 65536) 16) (2 ^ (2 ^ 14) + 1) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_14_15 :
    Nat.gcd (blockProduct 65537 196608 (15 * 65536) 16) (2 ^ (2 ^ 14) + 1) = 1 := by
  decide +kernel

theorem checked_14 (i : Nat) (hi : i < 16) :
    Nat.gcd (blockProduct 65537 196608 (i * 65536) 16) (2 ^ (2 ^ 14) + 1) = 1 := by
  match i, hi with
  | 0, _ => exact block_14_0
  | 1, _ => exact block_14_1
  | 2, _ => exact block_14_2
  | 3, _ => exact block_14_3
  | 4, _ => exact block_14_4
  | 5, _ => exact block_14_5
  | 6, _ => exact block_14_6
  | 7, _ => exact block_14_7
  | 8, _ => exact block_14_8
  | 9, _ => exact block_14_9
  | 10, _ => exact block_14_10
  | 11, _ => exact block_14_11
  | 12, _ => exact block_14_12
  | 13, _ => exact block_14_13
  | 14, _ => exact block_14_14
  | 15, _ => exact block_14_15
  | k + 16, hk => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_16_0 :
    Nat.gcd (blockProduct 262145 786432 (0 * 65536) 16) (2 ^ (2 ^ 16) + 1) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_16_1 :
    Nat.gcd (blockProduct 262145 786432 (1 * 65536) 16) (2 ^ (2 ^ 16) + 1) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_16_2 :
    Nat.gcd (blockProduct 262145 786432 (2 * 65536) 16) (2 ^ (2 ^ 16) + 1) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block_16_3 :
    Nat.gcd (blockProduct 262145 786432 (3 * 65536) 16) (2 ^ (2 ^ 16) + 1) = 1 := by
  decide +kernel

theorem checked_16 (i : Nat) (hi : i < 4) :
    Nat.gcd (blockProduct 262145 786432 (i * 65536) 16) (2 ^ (2 ^ 16) + 1) = 1 := by
  match i, hi with
  | 0, _ => exact block_16_0
  | 1, _ => exact block_16_1
  | 2, _ => exact block_16_2
  | 3, _ => exact block_16_3
  | k + 4, hk => exact False.elim (by omega)

end Erdos1052.FermatProductTable

end FermatProductTable

section FermatProductCertificate

/-! A gcd with a product rules out every candidate divisor in the block.
This replaces Hargrave's individual modular powers at indices 14 and 16
while preserving the interface used by `ThmC.z_cases`. -/

namespace ThmC

open Erdos1052.FermatProductTable

private theorem candidate_dvd_block (p0 step : ℕ) : ∀ depth lo j : ℕ, j < 2 ^ depth →
    p0 + (lo + j) * step ∣ blockProduct p0 step lo depth := by
  intro depth
  induction depth with
  | zero =>
    intro lo j hj
    have hj0 : j = 0 := by simpa using hj
    subst j
    simp [blockProduct]
  | succ depth ih =>
    intro lo j hj
    rw [blockProduct]
    by_cases hjleft : j < 2 ^ depth
    · exact dvd_mul_of_dvd_left (ih lo j hjleft) _
    · rw [pow_succ] at hj
      have heq : lo + j = (lo + 2 ^ depth) + (j - 2 ^ depth) := by omega
      rw [heq]
      exact dvd_mul_of_dvd_right (ih (lo + 2 ^ depth) (j - 2 ^ depth) (by omega)) _

private theorem sqIter_eq_pow_mod (p : ℕ) : ∀ k x, sqIter p (k + 1) x = x ^ (2 ^ (k + 1)) % p
  | 0, x => by simp [sqIter, pow_two]
  | k + 1, x => by
    rw [sqIter, sqIter_eq_pow_mod p k, ← Nat.pow_mod, ← pow_two, ← pow_mul, ← pow_succ']

private theorem dvd_fermat_of_hit {p t : ℕ} (hp : 2 ≤ p) (ht : 0 < t)
    (h : sqIter p t (2 % p) = p - 1) : p ∣ Nat.fermatNumber t := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  rw [sqIter_eq_pow_mod, ← Nat.pow_mod] at h
  apply Nat.dvd_of_mod_eq_zero
  unfold Nat.fermatNumber
  rw [Nat.add_mod, h, Nat.mod_eq_of_lt (show 1 < p by omega), Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.mod_self]

private def noHitBlock (t p0 step lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (sqIter (p0 + (lo + k) * step) t (2 % (p0 + (lo + k) * step)) !=
      p0 + (lo + k) * step - 1) && noHitBlock t p0 step lo k

private theorem noHit_eq_block (t p0 step : ℕ) : ∀ c,
    noHit t p0 step c = noHitBlock t p0 step 0 c
  | 0 => rfl
  | c + 1 => by simp only [noHit, noHitBlock, Nat.zero_add, noHit_eq_block t p0 step c]

private theorem noHitBlock_add (t p0 step lo a : ℕ) : ∀ b,
    noHitBlock t p0 step lo (a + b) =
      (noHitBlock t p0 step (lo + a) b && noHitBlock t p0 step lo a)
  | 0 => by simp [noHitBlock]
  | b + 1 => by
    rw [← Nat.add_assoc, noHitBlock, noHitBlock, noHitBlock_add t p0 step lo a b, Nat.add_assoc lo a b, Bool.and_assoc]

private theorem noHitBlock_of_gcd {t p0 step lo depth : ℕ} (ht : 0 < t) (hp0 : 2 ≤ p0)
    (hc : Nat.gcd (blockProduct p0 step lo depth) (Nat.fermatNumber t) = 1) :
    ∀ count ≤ 2 ^ depth, noHitBlock t p0 step lo count = true := by
  intro count
  induction count with
  | zero => intro _; rfl
  | succ count ih =>
    intro hcount
    simp only [noHitBlock, Bool.and_eq_true, bne_iff_ne]
    refine ⟨?_, ih (by omega)⟩
    intro hhit
    have hp : 2 ≤ p0 + (lo + count) * step := hp0.trans (Nat.le_add_right ..)
    have hdF := dvd_fermat_of_hit hp ht hhit
    have hdP := candidate_dvd_block p0 step depth lo count (by omega)
    have hd := Nat.dvd_gcd hdP hdF
    rw [hc] at hd
    exact (show p0 + (lo + count) * step ≠ 1 by omega) (Nat.dvd_one.mp hd)

private theorem noHitBlock_combine (t p0 step K : ℕ) : ∀ m,
    (∀ i, i < m → noHitBlock t p0 step (i * K) K = true) →
    noHitBlock t p0 step 0 (m * K) = true
  | 0, _ => by simp [noHitBlock]
  | m + 1, h => by
    rw [Nat.succ_mul, noHitBlock_add, Nat.zero_add, h m (Nat.lt_succ_self m),
      noHitBlock_combine t p0 step K m (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    rfl

private theorem noHit_mono {t p0 step n m : ℕ} (hle : n ≤ m)
    (hm : noHit t p0 step m = true) : noHit t p0 step n = true := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact hm
    · exact ih (by omega) ((Bool.and_eq_true_iff.mp hm).2)

private theorem noHit14 : noHit 14 65537 (3 * 2 ^ (14 + 2)) 979790 = true := by
  apply noHit_mono (m := 16 * 65536) (by decide)
  rw [noHit_eq_block]
  apply noHitBlock_combine
  intro i hi
  exact noHitBlock_of_gcd (by decide) (by decide) (checked_14 i hi) 65536 (by decide)

private theorem noHit16 : noHit 16 262145 (3 * 2 ^ (16 + 2)) 244948 = true := by
  apply noHit_mono (m := 4 * 65536) (by decide)
  rw [noHit_eq_block]
  apply noHitBlock_combine
  intro i hi
  exact noHitBlock_of_gcd (by decide) (by decide) (checked_16 i hi) 65536 (by decide)

theorem search_ok_14 : searchOk (14, 65537, 979790) = true := by
  have h : searchOk (14, 65537, 979790) =
        (true && noHit 14 65537 (3 * 2 ^ (14 + 2)) 979790) := rfl
  rw [h, noHit14]
  rfl

theorem search_ok_16 : searchOk (16, 262145, 244948) = true := by
  have h : searchOk (16, 262145, 244948) =
        (true && noHit 16 262145 (3 * 2 ^ (16 + 2)) 244948) := rfl
  rw [h, noHit16]
  rfl

theorem search_ok : ∀ x ∈ searchList, searchOk x = true := by
  intro x hx
  simp only [searchList, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hx
  · exact search_ok_14
  · exact search_ok_16
  · exact search_ok_20
  · exact search_ok_24
  · exact search_ok_27
  · exact search_ok_31
  · exact search_ok_32
  · exact search_ok_33
  · exact search_ok_34
  · exact search_ok_35

end ThmC

end FermatProductCertificate

section HargraveSourceThmCMain

/-!
# Theorem C (solve-attempt/PROOFS.txt §9): one repeated odd prime `z` ⇒ `z ≤ 1259`

`ThmC.TheoremC`: every unitary perfect `n` with exactly one repeated odd prime `z` (`Peel.Kp n = {z}`, any exponent
`e ≥ 2`) has `z ≤ 1259`.

`ThmC.theoremC` proves it in Lean from two explicit hypotheses, the two phantom-prime searches of PROOFS.txt §10
(`bbz.py`; independently `verify-thmC/zsearch.py`), which are NOT formalized:

* `PhantomFree 65537 4`      : no UPN with `Kp n = {65537}` and `v₂(v₂ n) = 4`  (`a ≡ 16 mod 32`);
* `PhantomFree 167772161 23` : no UPN with `Kp n = {167772161}` and `v₂(v₂ n) = 23`.

Everything else is proved: W2 ⇒ (F) for `z ≥ 1269` (`ThmCWeight`), `z < 192634437193` (Theorem B + W2), and the
Fermat step for every `t = v₂(a)`:
* `t ≥ 36`: a prime factor of `F_t` is `≡ 1 mod 2^(t+2)`, so `> 192634437193`;
* a known prime `q ≡ 2 (mod 3)` of `F_t` with `q < 1269` or `q ≥ 192634437193` (`killBig`; `t` = 2, 3, 5–8, 13, 15, 17,
  21, 22, 25, 26, 28–30): `q = z` by uniqueness, impossible;
* two distinct primes `≡ 2 (mod 3)` of `F_t` (`t` = 9, 11, 12, 18, 19; `FermatMain`);
* a kernel-checked search (`searchList`; `t` = 14, 16, 20, 24, 27, 31–35): no prime `≡ 2 (mod 3)` below
  `192634437193` divides `F_t`;
* `t = 10`: `z = 45592577`, `η < 1/4000`, the stem gap G4(19) (`certG419`) puts 19 in `T`, and 19 and 6487031809
  would both be parents of 5;
* `t = 4`, `t = 23`: `z = 65537`, `z = 167772161`: the hypotheses.
This replaces the completeness of the divisor list of `F_t` below `2·10^11` (PROVEN row 19, CA-1) by uniqueness of the
prime `≡ 2 (mod 3)` and two small searches; no part of `fermat_div.py` is used.
-/

namespace ThmC

open Peel ThmA Classify

def Z0 : ℕ := 192634437193

/-! ## Soundness of the data -/

theorem thmcBig_prime {q : ℕ} (hq : q ∈ thmcBig) : q.Prime := by
  unfold thmcBig at hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
  exact prattOk_sound thmcPrimes [] thmcPrimes_ok (by simp) x hx

theorem primeOk_thmc {q : ℕ} (h : primeOk thmcBig q = true) : q.Prime := by
  unfold primeOk at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact thmcBig_prime (by simpa using h)
  · rw [Bool.and_eq_true] at h
    exact isPrimeT_sound h.2

theorem divF_ok {f t : ℕ} (h : divF f t = true) : f ∣ Nat.fermatNumber t := by
  unfold divF at h
  rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, powMod_eq] at h
  obtain ⟨hf, hm⟩ := h
  have hd := Nat.div_add_mod (2 ^ (2 ^ t)) f
  rw [hm] at hd
  refine ⟨2 ^ (2 ^ t) / f + 1, ?_⟩
  unfold Nat.fermatNumber
  rw [Nat.mul_succ]
  omega

theorem kill_sound : ∀ x ∈ killBig,
    x.2.Prime ∧ x.2 ∣ Nat.fermatNumber x.1 ∧ x.2 % 3 = 2 ∧ (x.2 < 1269 ∨ Z0 ≤ x.2) := by
  intro x hx
  have h := List.all_eq_true.1 kill_ok x hx
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hd⟩, h3⟩, h4⟩ := h
  exact ⟨primeOk_thmc hp, divF_ok hd, h3, h4⟩

theorem sqIter_eq (p : ℕ) : ∀ k x, sqIter p (k + 1) x = x ^ (2 ^ (k + 1)) % p
  | 0, x => by simp [sqIter, pow_two]
  | k + 1, x => by
    rw [sqIter, sqIter_eq p k, ← Nat.pow_mod, ← pow_two, ← pow_mul, ← pow_succ']

theorem noHit_sound (t p0 step : ℕ) : ∀ c, noHit t p0 step c = true → ∀ j < c,
    sqIter (p0 + j * step) t (2 % (p0 + j * step)) ≠ p0 + j * step - 1 := by
  intro c
  induction c with
  | zero => intro _ j hj; omega
  | succ c ih =>
    intro h j hj
    simp only [noHit, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact ih h.2 j hj
    · exact h.1

theorem sqIter_of_dvd {p t : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t) (hd : p ∣ Nat.fermatNumber t) :
    sqIter p t (2 % p) = p - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  rw [sqIter_eq, ← Nat.pow_mod]
  unfold Nat.fermatNumber at hd
  have h1 := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < p by omega)] at h1
  have h2 := Nat.mod_lt (2 ^ 2 ^ (k + 1)) (show p > 0 by omega)
  by_contra hne
  rw [Nat.mod_eq_of_lt (show 2 ^ 2 ^ (k + 1) % p + 1 < p by omega)] at h1
  omega

theorem search_sound : ∀ x ∈ searchList, ∀ p, p.Prime → p ∣ Nat.fermatNumber x.1 → p % 3 = 2 → p < Z0 → False := by
  intro x hx p hp hpF hp3 hpZ
  have h := search_ok x hx
  obtain ⟨t, p0, c⟩ := x
  simp only [searchOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ht, hp0⟩, hm⟩, h3⟩, hcov⟩, h2⟩, hno⟩ := h
  simp only at hpF hp3 ht hp0 hm h3 hcov h2 hno
  set m := 2 ^ (t + 2)
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt t p (by omega) hp hpF
  have hm2 : 2 ≤ m := by
    have : 2 ^ 1 ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hpm : p % m = 1 := by
    rw [hk, Nat.mul_add_mod_self_right]
    exact Nat.mod_eq_of_lt hm2
  have hcop : Nat.Coprime 3 m := Nat.Coprime.pow_right _ (by norm_num)
  have hmod : p ≡ p0 [MOD 3 * m] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨by unfold Nat.ModEq; rw [hp3, h3], by
      unfold Nat.ModEq; rw [hpm, hm]⟩
  have hpp0 : p % (3 * m) = p0 := by
    unfold Nat.ModEq at hmod
    rw [hmod, Nat.mod_eq_of_lt hp0]
  set j := p / (3 * m)
  have hpj : p = p0 + j * (3 * m) := by
    have := Nat.div_add_mod p (3 * m)
    rw [hpp0] at this
    rw [mul_comm j]
    exact this.symm.trans (Nat.add_comm _ _)
  have hjc : j < c := by
    by_contra hjc
    push_neg at hjc
    have : c * (3 * m) ≤ j * (3 * m) := Nat.mul_le_mul_right _ hjc
    unfold Z0 at hpZ
    omega
  have hn := noHit_sound t p0 (3 * m) c hno j hjc
  rw [← hpj] at hn
  exact hn (sqIter_of_dvd hp.two_le (by omega) hpF)

/-- the case split on `t = v₂(a)`, `2 ≤ t < 36` -/
def tCase (t : ℕ) : Bool :=
  killBig.any (fun x => x.1 == t) || searchList.any (fun x => x.1 == t) ||
    Fermat.secondList.any (fun x => x.2.1 == t && Fermat.candList.contains (x.1, x.2.1)) ||
    t == 10 || t == 4 || t == 23

theorem tCase_ok : ∀ t, t < 36 → 2 ≤ t → tCase t = true := by decide

/-! ## Theorem C -/

variable {n : ℕ}

section perfect
variable (hn : IsUnitaryPerfect n)
include hn

/-- `F_{v₂(a)} ∣ 2^a + 1 ∣ n` (a ≠ 0) -/
theorem fermat_dvd_n {d : ℕ} (hd : d ∣ Nat.fermatNumber ((n.factorization 2).factorization 2)) (hodd : Odd d) :
    d ∣ n := by
  have hn0 : 0 < n := hn.2
  set a := n.factorization 2
  have ha0 : a ≠ 0 := by
    have := Nat.prime_two.factorization_pos_of_dvd hn0.ne' (two_dvd hn)
    omega
  have hm : Odd (a / 2 ^ a.factorization 2) :=
    Nat.coprime_two_left.1 (Nat.coprime_ordCompl Nat.prime_two ha0)
  have ha : 2 ^ a.factorization 2 * (a / 2 ^ a.factorization 2) = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have h1 : Nat.fermatNumber (a.factorization 2) ∣ 2 ^ a + 1 := by
    have := hm.nat_add_dvd_pow_add_pow (2 ^ 2 ^ a.factorization 2) 1
    rw [one_pow, ← pow_mul, ha] at this
    exact this
  have h2 := UPN.comp_dvd hn0 Nat.prime_two (two_dvd hn)
  rw [UPN.sigmaStar_of_perfect hn] at h2
  exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_two_right.2 hodd) (hd.trans (h1.trans h2))

/-- `t = 10` -/
theorem t10_kill {z : ℕ} (hK : Kp n = {z}) (hz : 1269 ≤ z) (ht : (n.factorization 2).factorization 2 = 10) :
    False := by
  obtain ⟨_, _, _, huniq, _⟩ := fermat_unique hn hK hz
  rw [ht] at huniq
  obtain ⟨hzp, hzF, hz3, _⟩ := Fermat.fermat_candidates (45592577, 10) (by decide)
  have hz' : z = 45592577 := (huniq _ hzp hzF hz3).symm
  subst hz'
  obtain ⟨hqp, hqF, _, hq5⟩ := Fermat.fermat_t10
  have hqn : 6487031809 ∣ n := fermat_dvd_n hn (by rw [ht]; exact hqF) (by decide)
  have hqS : 6487031809 ∈ S n := Weight.mem_S_of hn hqp (by norm_num) hqn (by rw [hK]; decide)
  -- `19 ∈ T`
  have hne : (Kp n).Nonempty := by rw [hK]; exact Finset.singleton_nonempty _
  have hkr := kernelRho_le_of hn hK (Z := 45592577) (by norm_num) (by norm_num)
  have hnum : 1 + sz 45592577 + sz 45592577 ^ 2 / 2 + sz 45592577 ^ 3 * (2 / 9) < (1 : ℝ) + 1 / 4000 := by
    unfold sz
    norm_num
  have hkr' : kernelRho n < 1 + 1 / 4000 := by
    have : (kernelRho n : ℝ) < ((1 + 1 / 4000 : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hk1 := kernelRho_gt_one hn hne
  have hgap := two_sub_rhoT_le hn hne
  have hgap' : 2 - rho (T n) < 1 / 1000 := by
    have : 4 * (kernelRho n - 1) / kernelRho n ≤ 4 * (kernelRho n - 1) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hle2 : rho (T n) ≤ 2 := by
    have he := peel_eq hn
    have hk := kernelWeight_ge_one hn
    have hr0 : 0 ≤ rho (T n) := rho_nonneg _
    nlinarith
  have h19T : 19 ∈ T n := by
    by_contra h19
    have hcl := peel_closed hn
    have hex : ∀ x ∈ T n, P419.excl x = false := fun x hx =>
      beq_false_of_ne (fun e => h19 (e ▸ hx))
    rcases Gaps.gcheck_sound P419 (by decide) (by decide) certG419 [] 1 1 3 certG419_ok (T n) hcl hex
      (inv0 hcl) with h1 | ⟨_, h2⟩
    · have : rho (T n) ≤ 2 - 1 / 1000 := by simpa [P419] using h1
      linarith
    · linarith
  have h19S : 19 ∈ S n := T_sub_S h19T
  have h25 := Weight.sq_of_two hn Nat.prime_five (by norm_num) h19S hqS (by norm_num) (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by omega))
  have hv := (Nat.prime_five.pow_dvd_iff_le_factorization hn.2.ne').1 h25
  have h5n : 5 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hmem : 5 ∈ Kp n := mem_Kp.2 ⟨Nat.mem_primeFactors.2 ⟨Nat.prime_five, h5n, hn.2.ne'⟩, by norm_num, hv⟩
  rw [hK, Finset.mem_singleton] at hmem
  omega

end perfect

/-- the Fermat step: one repeated prime `z ≥ 1269` must be `65537` with `v₂(a) = 4` or `167772161` with
`v₂(a) = 23` -/
theorem z_cases {n z : ℕ} (hn : IsUnitaryPerfect n) (hK : Kp n = {z}) (hz : 1269 ≤ z) :
    (z = 65537 ∧ (n.factorization 2).factorization 2 = 4) ∨
    (z = 167772161 ∧ (n.factorization 2).factorization 2 = 23) := by
  have hzp := (z_prime hK).1
  obtain ⟨ht2, hzF, hz3, huniq, _⟩ := fermat_unique hn hK hz
  have hZ : z < Z0 := z_lt hn hK
  set t := (n.factorization 2).factorization 2 with htdef
  by_cases ht : 36 ≤ t
  · obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt t z (by omega) hzp hzF
    have hpow : 2 ^ 38 ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hk
      exact absurd hk hzp.one_lt.ne'
    have : 2 ^ (t + 2) ≤ k * 2 ^ (t + 2) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hk0)
    unfold Z0 at hZ
    omega
  push_neg at ht
  have hcase := tCase_ok t ht ht2
  simp only [tCase, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
    List.contains_iff_mem] at hcase
  rcases hcase with ((((⟨x, hx, hxt⟩ | ⟨x, hx, hxt⟩) | ⟨x, hx, hxt, hxc⟩) | h10) | h4') | h23'
  · obtain ⟨hp, hpF, hp3, hb⟩ := kill_sound x hx
    rw [hxt] at hpF
    have := huniq _ hp hpF hp3
    unfold Z0 at hZ hb
    omega
  · exact (search_sound x hx z hzp (by rw [hxt]; exact hzF) hz3 hZ).elim
  · obtain ⟨hp, hpF, hp3, _⟩ := Fermat.fermat_candidates _ hxc
    obtain ⟨q, hq, hqF, hq3, hqne⟩ := Fermat.fermat_second x hx
    simp only at hp hpF hp3 hxt
    rw [hxt] at hpF hqF
    have e1 := huniq _ hp hpF hp3
    have e2 := huniq _ hq hqF hq3
    exact (hqne (e2.trans e1.symm)).elim
  · exact (t10_kill hn hK hz h10).elim
  · obtain ⟨hp, hpF, hp3, _⟩ := Fermat.fermat_candidates (65537, 4) (by decide)
    rw [← h4'] at hpF
    exact Or.inl ⟨(huniq _ hp hpF hp3).symm, h4'⟩
  · obtain ⟨hp, hpF, hp3, _⟩ := Fermat.fermat_candidates (167772161, 23) (by decide)
    rw [← h23'] at hpF
    exact Or.inr ⟨(huniq _ hp hpF hp3).symm, h23'⟩

end ThmC

end HargraveSourceThmCMain

section CoreBalance

namespace E1052CoreForest

open scoped BigOperators

def edge (P : Finset ℕ) (p c : ℕ) : Prop :=
  p ∈ P ∧ c ∈ P ∧ c ∣ p + 1

private theorem factorization_prime_product {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (r : ℕ) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).ne_zero)]
  calc
    (∑ p ∈ S, p.factorization r) = ∑ p ∈ S, if p = r then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [(hS p hp).factorization, Finsupp.single_apply]
    _ = _ := Finset.sum_ite_eq' S r fun _ => 1


structure Completion (a c C : ℕ) (S : Finset ℕ) : Prop where
  c_pos : 0 < c
  c_odd : Odd c
  core_le : c ≤ C
  primes : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ ¬ q ∣ c
  balance : (2^a+1) * C * (∏ q ∈ S, (q+1)) = 2^(a+1) * c * (∏ q ∈ S, q)

theorem seed_ne_zero (a : ℕ) : (2^a+1 : ℕ) ≠ 0 := Nat.succ_ne_zero _

theorem Completion.valuation {a c C : ℕ} {S : Finset ℕ} (h : Completion a c C S) (r : ℕ) :
    (2^a+1).factorization r + C.factorization r +
      (∑ q ∈ S, (q+1).factorization r) =
    (2^(a+1)).factorization r + c.factorization r + (if r ∈ S then 1 else 0) := by
  classical
  have hc := h.c_pos.ne'
  have hc' : C ≠ 0 := (h.c_pos.trans_le h.core_le).ne'
  have hS : (∏ q ∈ S, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (h.primes q hq).1.ne_zero
  have hS' : (∏ q ∈ S, (q+1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => Nat.succ_ne_zero q
  have h2 : (2^(a+1) : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have hbal := congrArg (fun n : ℕ => n.factorization r) h.balance
  rw [Nat.factorization_mul (mul_ne_zero (seed_ne_zero _) hc') hS',
    Finsupp.add_apply, Nat.factorization_mul (seed_ne_zero _) hc', Finsupp.add_apply,
    Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q),
    Nat.factorization_mul (mul_ne_zero h2 hc) hS, Finsupp.add_apply,
    Nat.factorization_mul h2 hc, Finsupp.add_apply,
    factorization_prime_product (fun q hq => (h.primes q hq).1)] at hbal
  exact hbal

private theorem pow_two_val_zero {k r : ℕ} (hr2 : r ≠ 2) :
    (2 ^ k : ℕ).factorization r = 0 := by
  simp [Nat.factorization_pow, Nat.prime_two.factorization, Ne.symm hr2]

theorem Completion.simple_budget {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {r : ℕ} (hr : r ∈ S) :
    (2^a+1).factorization r + C.factorization r +
      (∑ q ∈ S, (q+1).factorization r) = 1 := by
  have hz := h.valuation r
  obtain ⟨_,hr2,hrc⟩ := h.primes r hr
  rw [pow_two_val_zero hr2, Nat.factorization_eq_zero_of_not_dvd hrc, if_pos hr] at hz
  simpa using hz

private theorem shift_le_sum {S : Finset ℕ} {q : ℕ} (hq : q ∈ S) (r : ℕ) :
    (q+1).factorization r ≤ ∑ p ∈ S, (p+1).factorization r :=
  Finset.single_le_sum (f := fun p => (p+1).factorization r) (fun _ _ => Nat.zero_le _) hq

theorem Completion.seed_mem {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {r : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hd : r ∣ 2^a+1) : r ∈ S := by
  by_contra hnr
  have hval := h.valuation r
  rw [pow_two_val_zero hr2, Nat.factorization_eq_zero_of_not_dvd hrc, if_neg hnr] at hval
  have hp := hr.factorization_pos_of_dvd (seed_ne_zero _) hd
  omega

theorem Completion.child_mem {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {p r : ℕ} (hp : p ∈ S)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hd : r ∣ p+1) : r ∈ S := by
  by_contra hnr
  have hval := h.valuation r
  rw [pow_two_val_zero hr2, Nat.factorization_eq_zero_of_not_dvd hrc, if_neg hnr] at hval
  have hv : 0 < (p+1).factorization r := hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have hs := shift_le_sum hp r
  omega

theorem Completion.parent_unique {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {p p' r : ℕ}
    (he : edge S p r) (he' : edge S p' r) : p = p' := by
  classical
  by_contra hne
  have hr := (h.primes r he.2.1).1
  have hval := h.simple_budget he.2.1
  have hp : 0 < (p+1).factorization r := hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) he.2.2
  have hp' : 0 < (p'+1).factorization r := hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) he'.2.2
  have hsub : ({p,p'} : Finset ℕ) ⊆ S := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact he.1
    · exact he'.1
  have hs : (p+1).factorization r + (p'+1).factorization r ≤
      ∑ q ∈ S, (q+1).factorization r := by
    rw [← Finset.sum_pair (f := fun q => (q+1).factorization r) hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  omega

theorem Completion.seed_no_parent {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {p r : ℕ}
    (he : edge S p r) (hd : r ∣ 2^a+1) : False := by
  have hr := (h.primes r he.2.1).1
  have hv := h.simple_budget he.2.1
  have h1 := hr.factorization_pos_of_dvd (seed_ne_zero _) hd
  have h2 : 0 < (p+1).factorization r := hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) he.2.2
  have hs := shift_le_sum he.1 r
  omega

theorem Completion.child_val_one {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {p r : ℕ} (he : edge S p r) :
    (p+1).factorization r = 1 := by
  have hp : 0 < (p+1).factorization r :=
    (h.primes r he.2.1).1.factorization_pos_of_dvd (Nat.succ_ne_zero _) he.2.2
  have hs := shift_le_sum he.1 r
  have hv := h.simple_budget he.2.1
  omega

end E1052CoreForest

end CoreBalance

section SeedOrder

/-!
# Order bounds for seed suppliers

For a prime divisor of `2^a + 1`, the order of two modulo that prime
divides `2a`. Bounding the index of the subgroup generated by two therefore
gives a count in terms of the divisor count of `2a`. A prime supplying a
single Mersenne prime also restricts the Mersenne exponent for its order.
-/

namespace Erdos1052.MersenneSupplierOrders

open scoped BigOperators

/-- The order of two at a seed divisor divides twice the binary exponent. -/
theorem order_dvd_twice_exponent {a p : ℕ} (hd : p ∣ 2 ^ a + 1) :
    orderOf (2 : ZMod p) ∣ 2 * a := by
  have hzero : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (2 : ZMod p) ^ a = -1 := by
    push_cast at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  apply orderOf_dvd_iff_pow_eq_one.mpr
  rw [mul_comm, pow_mul, hpow, neg_one_sq]

end Erdos1052.MersenneSupplierOrders

end SeedOrder

section SmallSeedCertificate

/-! Soundness lemmas for the supplied table of small-prime H2 certificates.
Seed divisibility is recorded as a modular power to keep all checks small. -/

namespace Erdos1052.SmallSeedCertificate

open E1052CoreForest MersenneSupplierOrders
open scoped BigOperators

def factorProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun f => f.1 ^ f.2).prod

private theorem prime_dvd_factorProduct {p : ℕ} (hp : p.Prime) (factors : List (ℕ × ℕ))
    (hprime : ∀ f ∈ factors, f.1.Prime) (hd : p ∣ factorProduct factors) :
    ∃ f ∈ factors, p = f.1 := by
  induction factors with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons f fs ih =>
    change p ∣ f.1 ^ f.2 * factorProduct fs at hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact ⟨f, List.mem_cons_self, (Nat.prime_dvd_prime_iff_eq hp (hprime f List.mem_cons_self)).mp
        (hp.dvd_of_dvd_pow hd)⟩
    · obtain ⟨g, hg, heq⟩ := ih (fun g hg => hprime g (List.mem_cons_of_mem _ hg)) hd
      exact ⟨g, List.mem_cons_of_mem _ hg, heq⟩

theorem order_of_factors {m n : ℕ} {x : ZMod m} (factors : List (ℕ × ℕ))
    (hprod : factorProduct factors = n) (hprime : ∀ f ∈ factors, f.1.Prime)
    (hn : 0 < n) (hpow : x ^ n = 1) (hne : ∀ f ∈ factors, x ^ (n / f.1) ≠ 1) : orderOf x = n := by
  apply orderOf_eq_of_pow_and_pow_div_prime hn hpow
  intro p hp hd
  obtain ⟨f, hf, rfl⟩ := prime_dvd_factorProduct hp factors hprime (hprod ▸ hd)
  exact hne f hf

theorem prime_of_factors {p : ℕ} (x : ZMod p) (factors : List (ℕ × ℕ))
    (hprod : factorProduct factors = p - 1) (hprime : ∀ f ∈ factors, f.1.Prime)
    (hpow : x ^ (p - 1) = 1) (hne : ∀ f ∈ factors, x ^ ((p - 1) / f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p x hpow
  intro r hr hd
  obtain ⟨f, hf, rfl⟩ := prime_dvd_factorProduct hr factors hprime (hprod ▸ hd)
  exact hne f hf

def SeedAt (A p : ℕ) : Prop := (2 : ZMod p) ^ A = -1

private theorem seed_cast {a p : ℕ} (h : p ∣ 2 ^ a + 1) : SeedAt a p := by
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr h
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz

private theorem SeedAt.dvd {a p : ℕ} (h : SeedAt a p) : p ∣ 2 ^ a + 1 := by
  apply (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mp
  push_cast
  exact h ▸ neg_add_cancel 1

private theorem SeedAt.lift {a A p m : ℕ} (hm : Odd m) (ha : a = A * m)
    (h : SeedAt A p) : SeedAt a p := by
  unfold SeedAt at h ⊢
  rw [ha, pow_mul, h, hm.neg_one_pow]

private theorem avoid_core {q p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : p ≠ q) :
    ¬ p ∣ q ^ k := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))

inductive SeedPath (q A : ℕ) : ℕ → Prop where
  | seed {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ≠ q) (hd : SeedAt A p) : SeedPath q A p
  | step {p r : ℕ} (path : SeedPath q A p) (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q)
      (hd : r ∣ p + 1) : SeedPath q A r

private theorem SeedPath.sound {q A p a k C m : ℕ} {S : Finset ℕ} (path : SeedPath q A p)
    (hq : q.Prime) (h : Completion a (q ^ k) C S) (hm : Odd m) (ha : a = A * m) : p ∈ S := by
  induction path with
  | seed hp hp2 hpq hd => exact h.seed_mem hp hp2 (avoid_core hq hp hpq) (SeedAt.dvd (hd.lift hm ha))
  | step _ hr hr2 hrq hd ih => exact h.child_mem ih hr hr2 (avoid_core hq hr hrq) hd

inductive Supply (q A : ℕ) : Option ℕ → ℕ → Prop where
  | seed {r : ℕ} (hd : SeedAt A r) : Supply q A none r
  | shift {p r : ℕ} (path : SeedPath q A p) (hd : r ∣ p + 1) : Supply q A (some p) r

/-- A certified conflict excludes every odd multiple of the indicated seed exponent. -/
def Obstruction (q A : ℕ) : Prop :=
  ∀ {a k C m : ℕ} {S : Finset ℕ}, Completion a (q ^ k) C S → Odd m → a = A * m → False

theorem collision {q A r : ℕ} {s t : Option ℕ}
    (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q) (hst : s ≠ t)
    (hs : Supply q A s r) (ht : Supply q A t r) : Obstruction q A := by
  intro a k C m S h hm ha
  have hrc := avoid_core hq (k := k) hr hrq
  cases hs with
  | seed hsd =>
    cases ht with
    | seed _ => exact hst rfl
    | shift path hd =>
      have hsD := SeedAt.dvd (hsd.lift hm ha)
      exact h.seed_no_parent ⟨path.sound hq h hm ha, h.seed_mem hr hr2 hrc hsD, hd⟩ hsD
  | shift ppath hpd =>
    have hpS := ppath.sound hq h hm ha
    have hrS := h.child_mem hpS hr hr2 hrc hpd
    cases ht with
    | seed htd => exact h.seed_no_parent ⟨hpS, hrS, hpd⟩ (SeedAt.dvd (htd.lift hm ha))
    | shift tpath htd =>
      exact hst (congrArg some (h.parent_unique ⟨hpS, hrS, hpd⟩ ⟨tpath.sound hq h hm ha, hrS, htd⟩))

theorem square_supply {q A r : ℕ} {s : Option ℕ}
    (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q)
    (hs : Supply q A s (r ^ 2)) : Obstruction q A := by
  intro a k C m S h hm ha
  have hrc := avoid_core hq (k := k) hr hrq
  cases hs with
  | seed hd =>
    have hd2 := SeedAt.dvd (hd.lift hm ha)
    have hrS := h.seed_mem hr hr2 hrc ((dvd_pow_self r (by decide : (2 : ℕ) ≠ 0)).trans hd2)
    have hlow := (hr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (2 ^ a))).mp hd2
    have hbudget := h.simple_budget hrS
    have hu : (2 ^ a + 1).factorization r ≤ 1 := by omega
    exact (by decide : ¬ (2 : ℕ) ≤ 1) (hlow.trans hu)
  | shift path hd =>
    have hpS := path.sound hq h hm ha
    have hrd := (dvd_pow_self r (by decide : (2 : ℕ) ≠ 0)).trans hd
    have hrS := h.child_mem hpS hr hr2 hrc hrd
    have hlow := (hr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp hd
    have hone := h.child_val_one ⟨hpS, hrS, hrd⟩
    exact (by decide : ¬ (2 : ℕ) ≤ 1) (hone ▸ hlow)

private theorem exists_prime_two_mod_three (N : ℕ) (hN : N % 3 = 2) :
    ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    let p := N.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ N := Nat.minFac_dvd N
    by_cases hp2 : p % 3 = 2
    · exact ⟨p, hp, hpd, hp2⟩
    have hp0 : p % 3 ≠ 0 := by
      intro hz
      have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero hz)
      have hd3 : 3 ∣ N := heq ▸ hpd
      have := Nat.mod_eq_zero_of_dvd hd3
      omega
    have hp1 : p % 3 = 1 := by omega
    have hmul : p * (N / p) = N := Nat.mul_div_cancel' hpd
    have hmulmod := congrArg (fun n : ℕ => n % 3) hmul
    change (p * (N / p)) % 3 = N % 3 at hmulmod
    rw [Nat.mul_mod, hp1, one_mul, Nat.mod_mod, hN] at hmulmod
    obtain ⟨r, hr, hrd, hr2⟩ := ih (N / p) (Nat.div_lt_self (by omega) hp.one_lt) hmulmod
    exact ⟨r, hr, hrd.trans (Nat.div_dvd_of_dvd hpd), hr2⟩

theorem residue_collision {q A M : ℕ} {s : Option ℕ}
    (hq : q.Prime) (hq3 : q ≠ 3) (hM : Odd M) (hM3 : M % 3 = 2)
    (hMq : ¬ q ∣ M) (hd : SeedAt A M)
    (hs : Supply q A s 3) (hdisjoint : ∀ p, s = some p → ¬ p ∣ M) : Obstruction q A := by
  obtain ⟨p, hp, hpM, hp3⟩ := exists_prime_two_mod_three M hM3
  have hp2 : p ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr hM) (even_iff_two_dvd.mpr (he ▸ hpM))
  have hpq : p ≠ q := fun he => hMq (he ▸ hpM)
  have ht : Supply q A (some p) 3 := by
    have hseed : SeedAt A p := by
      unfold SeedAt at hd ⊢
      have he := congrArg (ZMod.cast (R := ZMod p)) hd
      rw [ZMod.cast_pow hpM, ZMod.cast_neg hpM, ZMod.cast_one hpM] at he
      have htwo : ZMod.cast (2 : ZMod M) = (2 : ZMod p) := ZMod.cast_natCast hpM 2
      rwa [htwo] at he
    exact .shift (.seed hp hp2 hpq hseed) (Nat.dvd_of_mod_eq_zero (by omega))
  intro a k C m S h hm ha
  exact collision hq Nat.prime_three (by decide) hq3.symm (fun he => hdisjoint p he hpM) hs ht h hm ha

def BoundAt (q : ℕ) : Prop :=
  ∀ {a k C : ℕ} {S : Finset ℕ}, 0 < a → Completion a (q ^ k) C S → q ∣ 2 ^ a + 1 →
    a.factorization q ≤ 2

theorem bound_of_odd_order {q t : ℕ} (ht : Odd t) (hpow : (2 : ZMod q) ^ t = 1)
    (hne : (-1 : ZMod q) ≠ 1) : BoundAt q := by
  intro a k C S ha h hseed
  have hh : (2 : ZMod q) ^ (a * t) = -1 := by
    rw [pow_mul, seed_cast hseed, ht.neg_one_pow]
  rw [mul_comm a t, pow_mul, hpow, one_pow] at hh
  exact (hne hh.symm).elim

theorem bound_of_obstruction {q d e : ℕ} (hq : q.Prime) (hn : (1 : ZMod q) + 1 ≠ 0)
    (horder : orderOf (2 : ZMod q) = 2 * d) (hcop : d.Coprime q) (he : e ≤ 3)
    (hbad : Obstruction q (d * q ^ e)) : BoundAt q := by
  intro a k C S ha h hseed
  by_contra! hval
  have hqe := (hq.pow_dvd_iff_le_factorization ha.ne').mpr (show e ≤ a.factorization q by omega)
  have hdvd := order_dvd_twice_exponent hseed
  rw [horder] at hdvd
  have hbase := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd
  have hseedZ := seed_cast hseed
  have htwice : ¬ 2 * d ∣ a := by
    intro hd
    have hp : (2 : ZMod q) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp (horder.symm ▸ hd)
    have heq : (2 : ZMod q) ^ a = -1 := hseedZ
    exact hn (neg_eq_iff_add_eq_zero.mp (heq.symm.trans hp))
  obtain ⟨m, hm⟩ := (hcop.pow_right e).mul_dvd_of_dvd_of_dvd hbase hqe
  have hodd : Odd m := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨j, hj⟩
    exact htwice ⟨q ^ e * j, by rw [hm, hj, ← two_mul]; ac_rfl⟩
  exact hbad h hodd hm

end Erdos1052.SmallSeedCertificate

end SmallSeedCertificate

section SmallSeedTablesPrimes

/-! Lean certificates generated from the supplied `erdos1052-h2-check.js` table.
Every row uses the soundness lemmas in `SmallSeedCertificate` and checked modular arithmetic. -/

namespace Erdos1052.SmallSeedCertificate

theorem prime_116341 : (116341 : ℕ).Prime := by
  refine prime_of_factors (14 : ZMod 116341) [(2, 2), (3, 1), (5, 1), (7, 1), (277, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_137089 : (137089 : ℕ).Prime := by
  refine prime_of_factors (11 : ZMod 137089) [(2, 7), (3, 2), (7, 1), (17, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_157649 : (157649 : ℕ).Prime := by
  refine prime_of_factors (3 : ZMod 157649) [(2, 4), (59, 1), (167, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_182473 : (182473 : ℕ).Prime := by
  refine prime_of_factors (5 : ZMod 182473) [(2, 3), (3, 1), (7603, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_232681 : (232681 : ℕ).Prime := by
  refine prime_of_factors (13 : ZMod 232681) [(2, 3), (3, 1), (5, 1), (7, 1), (277, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_262657 : (262657 : ℕ).Prime := by
  refine prime_of_factors (5 : ZMod 262657) [(2, 9), (3, 3), (19, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_274177 : (274177 : ℕ).Prime := by
  refine prime_of_factors (5 : ZMod 274177) [(2, 8), (3, 2), (7, 1), (17, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_335021 : (335021 : ℕ).Prime := by
  refine prime_of_factors (2 : ZMod 335021) [(2, 2), (5, 1), (7, 1), (2393, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_354689 : (354689 : ℕ).Prime := by
  refine prime_of_factors (3 : ZMod 354689) [(2, 7), (17, 1), (163, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_401957 : (401957 : ℕ).Prime := by
  refine prime_of_factors (2 : ZMod 401957) [(2, 2), (317, 2)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_500177 : (500177 : ℕ).Prime := by
  refine prime_of_factors (3 : ZMod 500177) [(2, 4), (43, 1), (727, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_525313 : (525313 : ℕ).Prime := by
  refine prime_of_factors (5 : ZMod 525313) [(2, 10), (3, 3), (19, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_650833 : (650833 : ℕ).Prime := by
  refine prime_of_factors (5 : ZMod 650833) [(2, 4), (3, 1), (7, 1), (13, 1), (149, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_843589 : (843589 : ℕ).Prime := by
  refine prime_of_factors (6 : ZMod 843589) [(2, 2), (3, 3), (73, 1), (107, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_1067851 : (1067851 : ℕ).Prime := by
  refine prime_of_factors (3 : ZMod 1067851) [(2, 1), (3, 3), (5, 2), (7, 1), (113, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_1408349 : (1408349 : ℕ).Prime := by
  refine prime_of_factors (3 : ZMod 1408349) [(2, 2), (17, 1), (139, 1), (149, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_1676083 : (1676083 : ℕ).Prime := by
  refine prime_of_factors (5 : ZMod 1676083) [(2, 1), (3, 1), (409, 1), (683, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_2991673 : (2991673 : ℕ).Prime := by
  refine prime_of_factors (7 : ZMod 2991673) [(2, 3), (3, 2), (37, 1), (1123, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_3033169 : (3033169 : ℕ).Prime := by
  refine prime_of_factors (7 : ZMod 3033169) [(2, 4), (3, 1), (29, 1), (2179, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_3350209 : (3350209 : ℕ).Prime := by
  refine prime_of_factors (13 : ZMod 3350209) [(2, 6), (3, 1), (17449, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_4227137 : (4227137 : ℕ).Prime := by
  refine prime_of_factors (3 : ZMod 4227137) [(2, 6), (257, 2)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_4744297 : (4744297 : ℕ).Prime := by
  refine prime_of_factors (5 : ZMod 4744297) [(2, 3), (3, 2), (131, 1), (503, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_6531769 : (6531769 : ℕ).Prime := by
  refine prime_of_factors (7 : ZMod 6531769) [(2, 3), (3, 2), (83, 1), (1093, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_6700417 : (6700417 : ℕ).Prime := by
  refine prime_of_factors (5 : ZMod 6700417) [(2, 7), (3, 1), (17449, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_9258961 : (9258961 : ℕ).Prime := by
  refine prime_of_factors (14 : ZMod 9258961) [(2, 4), (3, 1), (5, 1), (173, 1), (223, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_13063537 : (13063537 : ℕ).Prime := by
  refine prime_of_factors (5 : ZMod 13063537) [(2, 4), (3, 2), (83, 1), (1093, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_15152453 : (15152453 : ℕ).Prime := by
  refine prime_of_factors (11 : ZMod 15152453) [(2, 2), (7, 1), (41, 1), (67, 1), (197, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_23492723 : (23492723 : ℕ).Prime := by
  refine prime_of_factors (2 : ZMod 23492723) [(2, 1), (11, 1), (1067851, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_1067851
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_62020897 : (62020897 : ℕ).Prime := by
  refine prime_of_factors (15 : ZMod 62020897) [(2, 5), (3, 1), (7, 1), (17, 1), (61, 1), (89, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_67254877 : (67254877 : ℕ).Prime := by
  refine prime_of_factors (2 : ZMod 67254877) [(2, 2), (3, 2), (13, 1), (131, 1), (1097, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_148587949 : (148587949 : ℕ).Prime := by
  refine prime_of_factors (6 : ZMod 148587949) [(2, 2), (3, 2), (61, 1), (71, 1), (953, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_572240831 : (572240831 : ℕ).Prime := by
  refine prime_of_factors (13 : ZMod 572240831) [(2, 1), (5, 1), (7, 1), (71, 1), (97, 1), (1187, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_5203536083 : (5203536083 : ℕ).Prime := by
  refine prime_of_factors (5 : ZMod 5203536083) [(2, 1), (281, 1), (9258961, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_9258961
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_8831418697 : (8831418697 : ℕ).Prime := by
  refine prime_of_factors (15 : ZMod 8831418697) [(2, 3), (3, 2), (41, 1), (2991673, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_2991673
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_9491060093 : (9491060093 : ℕ).Prime := by
  refine prime_of_factors (3 : ZMod 9491060093) [(2, 2), (101, 1), (23492723, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_23492723
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_165768537521 : (165768537521 : ℕ).Prime := by
  refine prime_of_factors (3 : ZMod 165768537521) [(2, 4), (5, 1), (47, 1), (2887, 1), (15271, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_2932031007403 : (2932031007403 : ℕ).Prime := by
  refine prime_of_factors (3 : ZMod 2932031007403) [(2, 1), (3, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_28059810762433 : (28059810762433 : ℕ).Prime := by
  refine prime_of_factors (5 : ZMod 28059810762433) [(2, 6), (3, 1), (41, 1), (53, 1), (67254877, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_67254877
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

theorem prime_62438341552073 : (62438341552073 : ℕ).Prime := by
  refine prime_of_factors (3 : ZMod 62438341552073) [(2, 3), (23, 1), (593, 1), (572240831, 1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_572240831
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

end Erdos1052.SmallSeedCertificate

end SmallSeedTablesPrimes

section SmallSeedTablesPart1

/-! Checked rows generated from the supplied H2 arithmetic certificate. -/

namespace Erdos1052.SmallSeedCertificate

private theorem row_3 : BoundAt 3 := by
  refine bound_of_obstruction (d := 1) (e := 3) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 5) (s := (some 19)) (t := (some 79)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 19) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.step (r := 79) (.step (r := 21803) (.seed (p := 87211) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_5 : BoundAt 5 := by
  refine bound_of_obstruction (d := 2) (e := 2) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 41)) (t := (some 101)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 41) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 101) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_7 : BoundAt 7 :=
  bound_of_odd_order (t := 3) (by decide) (by reduce_mod_char) (by decide)

private theorem row_11 : BoundAt 11 := by
  refine bound_of_obstruction (d := 5) (e := 1) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (5, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 683)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 683) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_13 : BoundAt 13 := by
  refine bound_of_obstruction (d := 6) (e := 1) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 53)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 53) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_17 : BoundAt 17 := by
  refine bound_of_obstruction (d := 4) (e := 1) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 3)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := (some 354689)) (by norm_num) (by norm_num) (by decide) (by decide)
      (.shift (.seed (p := 354689) prime_354689 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_19 : BoundAt 19 := by
  refine bound_of_obstruction (d := 9) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 2)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_23 : BoundAt 23 :=
  bound_of_odd_order (t := 11) (by decide) (by reduce_mod_char) (by decide)

private theorem row_29 : BoundAt 29 := by
  refine bound_of_obstruction (d := 14) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (7, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 113)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 113) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_31 : BoundAt 31 :=
  bound_of_odd_order (t := 5) (by decide) (by reduce_mod_char) (by decide)

private theorem row_37 : BoundAt 37 := by
  refine bound_of_obstruction (d := 18) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 2)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 5) (s := none) (t := (some 109)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 109) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_41 : BoundAt 41 := by
  refine bound_of_obstruction (d := 10) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (5, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 5) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_43 : BoundAt 43 := by
  refine bound_of_obstruction (d := 7) (e := 1) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (7, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 83)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.step (r := 83) (.seed (p := 2932031007403) prime_2932031007403 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_47 : BoundAt 47 :=
  bound_of_odd_order (t := 23) (by decide) (by reduce_mod_char) (by decide)

private theorem row_53 : BoundAt 53 := by
  refine bound_of_obstruction (d := 26) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (13, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 1613)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 1613) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_59 : BoundAt 59 := by
  refine bound_of_obstruction (d := 29) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (29, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 5)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.step (r := 5) (.seed (p := 3033169) prime_3033169 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_61 : BoundAt 61 := by
  refine bound_of_obstruction (d := 30) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 1), (5, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 5) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_67 : BoundAt 67 := by
  refine bound_of_obstruction (d := 33) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 1), (11, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_71 : BoundAt 71 :=
  bound_of_odd_order (t := 35) (by decide) (by reduce_mod_char) (by decide)

private theorem row_73 : BoundAt 73 :=
  bound_of_odd_order (t := 9) (by decide) (by reduce_mod_char) (by decide)

private theorem row_79 : BoundAt 79 :=
  bound_of_odd_order (t := 39) (by decide) (by reduce_mod_char) (by decide)

private theorem row_83 : BoundAt 83 := by
  refine bound_of_obstruction (d := 41) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (41, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 23)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.step (r := 23) (.seed (p := 8831418697) prime_8831418697 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_89 : BoundAt 89 :=
  bound_of_odd_order (t := 11) (by decide) (by reduce_mod_char) (by decide)

private theorem row_97 : BoundAt 97 := by
  refine bound_of_obstruction (d := 24) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 4), (3, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 13) (s := (some 337)) (by norm_num) (by norm_num) (by decide) (by decide)
      (.shift (.step (r := 337) (.seed (p := 673) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_101 : BoundAt 101 := by
  refine bound_of_obstruction (d := 50) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (5, 2)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 5) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_103 : BoundAt 103 :=
  bound_of_odd_order (t := 51) (by decide) (by reduce_mod_char) (by decide)

private theorem row_107 : BoundAt 107 := by
  refine bound_of_obstruction (d := 53) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (53, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 11)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.step (r := 11) (.seed (p := 28059810762433) prime_28059810762433 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_109 : BoundAt 109 := by
  refine bound_of_obstruction (d := 18) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 2)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 5) (s := none) (t := (some 19)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.step (r := 19) (.seed (p := 37) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_113 : BoundAt 113 := by
  refine bound_of_obstruction (d := 14) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (7, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 29)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 29) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_127 : BoundAt 127 :=
  bound_of_odd_order (t := 7) (by decide) (by reduce_mod_char) (by decide)

private theorem row_131 : BoundAt 131 := by
  refine bound_of_obstruction (d := 65) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (5, 1), (13, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 11)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 11) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_137 : BoundAt 137 := by
  refine bound_of_obstruction (d := 34) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (17, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 953)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 953) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_139 : BoundAt 139 := by
  refine bound_of_obstruction (d := 69) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 1), (23, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_149 : BoundAt 149 := by
  refine bound_of_obstruction (d := 74) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (37, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 593)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 593) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_151 : BoundAt 151 :=
  bound_of_odd_order (t := 15) (by decide) (by reduce_mod_char) (by decide)

private theorem row_157 : BoundAt 157 := by
  refine bound_of_obstruction (d := 26) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (13, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 53)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 53) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

def block1 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

theorem block1_sound (q : ℕ) (hq : q ∈ block1) : BoundAt q := by
  simp only [block1, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_3
  · exact row_5
  · exact row_7
  · exact row_11
  · exact row_13
  · exact row_17
  · exact row_19
  · exact row_23
  · exact row_29
  · exact row_31
  · exact row_37
  · exact row_41

def block2 : List ℕ := [43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

theorem block2_sound (q : ℕ) (hq : q ∈ block2) : BoundAt q := by
  simp only [block2, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_43
  · exact row_47
  · exact row_53
  · exact row_59
  · exact row_61
  · exact row_67
  · exact row_71
  · exact row_73
  · exact row_79
  · exact row_83
  · exact row_89
  · exact row_97

def block3 : List ℕ := [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

theorem block3_sound (q : ℕ) (hq : q ∈ block3) : BoundAt q := by
  simp only [block3, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_101
  · exact row_103
  · exact row_107
  · exact row_109
  · exact row_113
  · exact row_127
  · exact row_131
  · exact row_137
  · exact row_139
  · exact row_149
  · exact row_151
  · exact row_157

end Erdos1052.SmallSeedCertificate

end SmallSeedTablesPart1

section SmallSeedTablesPart2

/-! Checked rows generated from the supplied H2 arithmetic certificate. -/

namespace Erdos1052.SmallSeedCertificate

private theorem row_163 : BoundAt 163 := by
  refine bound_of_obstruction (d := 81) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 4)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_167 : BoundAt 167 :=
  bound_of_odd_order (t := 83) (by decide) (by reduce_mod_char) (by decide)

private theorem row_173 : BoundAt 173 := by
  refine bound_of_obstruction (d := 86) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (43, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 500177)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 500177) prime_500177 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_179 : BoundAt 179 := by
  refine bound_of_obstruction (d := 89) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (89, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 2459)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.step (r := 2459) (.seed (p := 62020897) prime_62020897 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_181 : BoundAt 181 := by
  refine bound_of_obstruction (d := 90) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 2), (5, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 5) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_191 : BoundAt 191 :=
  bound_of_odd_order (t := 95) (by decide) (by reduce_mod_char) (by decide)

private theorem row_193 : BoundAt 193 := by
  refine bound_of_obstruction (d := 48) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 5), (3, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := (some 65537)) (by norm_num) (by norm_num) (by decide) (by decide)
      (.shift (.seed (p := 65537) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_197 : BoundAt 197 := by
  refine bound_of_obstruction (d := 98) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (7, 2)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 29)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 29) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_199 : BoundAt 199 :=
  bound_of_odd_order (t := 99) (by decide) (by reduce_mod_char) (by decide)

private theorem row_211 : BoundAt 211 := by
  refine bound_of_obstruction (d := 105) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 1), (5, 1), (7, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_223 : BoundAt 223 :=
  bound_of_odd_order (t := 37) (by decide) (by reduce_mod_char) (by decide)

private theorem row_227 : BoundAt 227 := by
  refine bound_of_obstruction (d := 113) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (113, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 11)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.step (r := 11) (.seed (p := 48817) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_229 : BoundAt 229 := by
  refine bound_of_obstruction (d := 38) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (19, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 11)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.step (r := 11) (.step (r := 262657) (.seed (p := 525313) prime_525313 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) prime_262657 (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_233 : BoundAt 233 :=
  bound_of_odd_order (t := 29) (by decide) (by reduce_mod_char) (by decide)

private theorem row_239 : BoundAt 239 :=
  bound_of_odd_order (t := 119) (by decide) (by reduce_mod_char) (by decide)

private theorem row_241 : BoundAt 241 := by
  refine bound_of_obstruction (d := 12) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 3), (3, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := (some 17)) (by norm_num) (by norm_num) (by decide) (by decide)
      (.shift (.seed (p := 17) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_251 : BoundAt 251 := by
  refine bound_of_obstruction (d := 25) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (5, 2)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 11)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 11) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_257 : BoundAt 257 := by
  refine bound_of_obstruction (d := 8) (e := 2) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 4)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := (some 4227137)) (by norm_num) (by norm_num) (by decide) (by decide)
      (.shift (.seed (p := 4227137) prime_4227137 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_263 : BoundAt 263 :=
  bound_of_odd_order (t := 131) (by decide) (by reduce_mod_char) (by decide)

private theorem row_269 : BoundAt 269 := by
  refine bound_of_obstruction (d := 134) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (67, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 15152453)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 15152453) prime_15152453 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_271 : BoundAt 271 :=
  bound_of_odd_order (t := 135) (by decide) (by reduce_mod_char) (by decide)

private theorem row_277 : BoundAt 277 := by
  refine bound_of_obstruction (d := 46) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (23, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 1013)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 1013) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_281 : BoundAt 281 := by
  refine bound_of_obstruction (d := 35) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (5, 1), (7, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 11)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 11) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_283 : BoundAt 283 := by
  refine bound_of_obstruction (d := 47) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (47, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 165768537521)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 165768537521) prime_165768537521 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_293 : BoundAt 293 := by
  refine bound_of_obstruction (d := 146) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (73, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 9929)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 9929) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_307 : BoundAt 307 := by
  refine bound_of_obstruction (d := 51) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 1), (17, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_311 : BoundAt 311 :=
  bound_of_odd_order (t := 155) (by decide) (by reduce_mod_char) (by decide)

private theorem row_313 : BoundAt 313 := by
  refine bound_of_obstruction (d := 78) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 1), (13, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 13) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_317 : BoundAt 317 := by
  refine bound_of_obstruction (d := 158) (e := 2) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (79, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 401957)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 401957) prime_401957 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_331 : BoundAt 331 := by
  refine bound_of_obstruction (d := 15) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 1), (5, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_337 : BoundAt 337 :=
  bound_of_odd_order (t := 21) (by decide) (by reduce_mod_char) (by decide)

private theorem row_347 : BoundAt 347 := by
  refine bound_of_obstruction (d := 173) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (173, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 17)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.step (r := 17) (.step (r := 67) (.seed (p := 4153) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_349 : BoundAt 349 := by
  refine bound_of_obstruction (d := 174) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 1), (29, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 7) (s := (some 13)) (t := (some 29581)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 13) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 29581) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_353 : BoundAt 353 := by
  refine bound_of_obstruction (d := 44) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 3), (11, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := (some 17)) (by norm_num) (by norm_num) (by decide) (by decide)
      (.shift (.seed (p := 17) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_359 : BoundAt 359 :=
  bound_of_odd_order (t := 179) (by decide) (by reduce_mod_char) (by decide)

private theorem row_367 : BoundAt 367 :=
  bound_of_odd_order (t := 183) (by decide) (by reduce_mod_char) (by decide)

def block4 : List ℕ := [163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227]

theorem block4_sound (q : ℕ) (hq : q ∈ block4) : BoundAt q := by
  simp only [block4, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_163
  · exact row_167
  · exact row_173
  · exact row_179
  · exact row_181
  · exact row_191
  · exact row_193
  · exact row_197
  · exact row_199
  · exact row_211
  · exact row_223
  · exact row_227

def block5 : List ℕ := [229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283]

theorem block5_sound (q : ℕ) (hq : q ∈ block5) : BoundAt q := by
  simp only [block5, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_229
  · exact row_233
  · exact row_239
  · exact row_241
  · exact row_251
  · exact row_257
  · exact row_263
  · exact row_269
  · exact row_271
  · exact row_277
  · exact row_281
  · exact row_283

def block6 : List ℕ := [293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367]

theorem block6_sound (q : ℕ) (hq : q ∈ block6) : BoundAt q := by
  simp only [block6, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_293
  · exact row_307
  · exact row_311
  · exact row_313
  · exact row_317
  · exact row_331
  · exact row_337
  · exact row_347
  · exact row_349
  · exact row_353
  · exact row_359
  · exact row_367

end Erdos1052.SmallSeedCertificate

end SmallSeedTablesPart2

section SmallSeedTablesPart3

/-! Checked rows generated from the supplied H2 arithmetic certificate. -/

namespace Erdos1052.SmallSeedCertificate

private theorem row_373 : BoundAt 373 := by
  refine bound_of_obstruction (d := 186) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 1), (31, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 8681)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 8681) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_379 : BoundAt 379 := by
  refine bound_of_obstruction (d := 189) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 3), (7, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_383 : BoundAt 383 :=
  bound_of_odd_order (t := 191) (by decide) (by reduce_mod_char) (by decide)

private theorem row_389 : BoundAt 389 := by
  refine bound_of_obstruction (d := 194) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (97, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 3881)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 3881) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_397 : BoundAt 397 := by
  refine bound_of_obstruction (d := 22) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (11, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 5) (s := none) (t := (some 19)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.step (r := 19) (.step (r := 151) (.seed (p := 2113) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_401 : BoundAt 401 := by
  refine bound_of_obstruction (d := 100) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 3), (5, 2)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := (some 17)) (by norm_num) (by norm_num) (by decide) (by decide)
      (.shift (.seed (p := 17) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_409 : BoundAt 409 := by
  refine bound_of_obstruction (d := 102) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 1), (17, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 137)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 137) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_419 : BoundAt 419 := by
  refine bound_of_obstruction (d := 209) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (11, 1), (19, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 683)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 683) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_421 : BoundAt 421 := by
  refine bound_of_obstruction (d := 210) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 1), (5, 1), (7, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 5) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_431 : BoundAt 431 :=
  bound_of_odd_order (t := 43) (by decide) (by reduce_mod_char) (by decide)

private theorem row_433 : BoundAt 433 := by
  refine bound_of_obstruction (d := 36) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 3), (3, 2)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := (some 17)) (by norm_num) (by norm_num) (by decide) (by decide)
      (.shift (.seed (p := 17) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_439 : BoundAt 439 :=
  bound_of_odd_order (t := 73) (by decide) (by reduce_mod_char) (by decide)

private theorem row_443 : BoundAt 443 := by
  refine bound_of_obstruction (d := 221) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (13, 1), (17, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 43691)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 43691) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_449 : BoundAt 449 := by
  refine bound_of_obstruction (d := 112) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 5), (7, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := (some 65537)) (by norm_num) (by norm_num) (by decide) (by decide)
      (.shift (.seed (p := 65537) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_457 : BoundAt 457 := by
  refine bound_of_obstruction (d := 38) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (19, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 5) (s := none) (t := (some 229)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 229) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_461 : BoundAt 461 := by
  refine bound_of_obstruction (d := 230) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (5, 1), (23, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 5) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_463 : BoundAt 463 :=
  bound_of_odd_order (t := 231) (by decide) (by reduce_mod_char) (by decide)

private theorem row_467 : BoundAt 467 := by
  refine bound_of_obstruction (d := 233) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (233, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 11)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.step (r := 11) (.seed (p := 27961) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_479 : BoundAt 479 :=
  bound_of_odd_order (t := 239) (by decide) (by reduce_mod_char) (by decide)

private theorem row_487 : BoundAt 487 :=
  bound_of_odd_order (t := 243) (by decide) (by reduce_mod_char) (by decide)

private theorem row_491 : BoundAt 491 := by
  refine bound_of_obstruction (d := 245) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (5, 1), (7, 2)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 11)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 11) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_499 : BoundAt 499 := by
  refine bound_of_obstruction (d := 83) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (83, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 1163)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 1163) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_503 : BoundAt 503 :=
  bound_of_odd_order (t := 251) (by decide) (by reduce_mod_char) (by decide)

private theorem row_509 : BoundAt 509 := by
  refine bound_of_obstruction (d := 254) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (127, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 18797)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 18797) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_521 : BoundAt 521 := by
  refine bound_of_obstruction (d := 130) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (5, 1), (13, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 5) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_523 : BoundAt 523 := by
  refine bound_of_obstruction (d := 261) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 2), (29, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_541 : BoundAt 541 := by
  refine bound_of_obstruction (d := 270) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 3), (5, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 5) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_547 : BoundAt 547 := by
  refine bound_of_obstruction (d := 273) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 1), (7, 1), (13, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_557 : BoundAt 557 := by
  refine bound_of_obstruction (d := 278) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (139, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 1408349)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 1408349) prime_1408349 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_563 : BoundAt 563 := by
  refine bound_of_obstruction (d := 281) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (281, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 5203536083)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 5203536083) prime_5203536083 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_569 : BoundAt 569 := by
  refine bound_of_obstruction (d := 142) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (71, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 5) (s := none) (t := (some 148587949)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 148587949) prime_148587949 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_571 : BoundAt 571 := by
  refine bound_of_obstruction (d := 57) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 1), (19, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_577 : BoundAt 577 := by
  refine bound_of_obstruction (d := 72) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 4), (3, 2)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 7) (s := (some 97)) (by norm_num) (by norm_num) (by decide) (by decide)
      (.shift (.seed (p := 97) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_587 : BoundAt 587 := by
  refine bound_of_obstruction (d := 293) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (293, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 347)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.step (r := 347) (.seed (p := 26371) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_593 : BoundAt 593 := by
  refine bound_of_obstruction (d := 74) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (37, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 149)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 149) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_599 : BoundAt 599 :=
  bound_of_odd_order (t := 299) (by decide) (by reduce_mod_char) (by decide)

def block7 : List ℕ := [373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439]

theorem block7_sound (q : ℕ) (hq : q ∈ block7) : BoundAt q := by
  simp only [block7, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_373
  · exact row_379
  · exact row_383
  · exact row_389
  · exact row_397
  · exact row_401
  · exact row_409
  · exact row_419
  · exact row_421
  · exact row_431
  · exact row_433
  · exact row_439

def block8 : List ℕ := [443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]

theorem block8_sound (q : ℕ) (hq : q ∈ block8) : BoundAt q := by
  simp only [block8, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_443
  · exact row_449
  · exact row_457
  · exact row_461
  · exact row_463
  · exact row_467
  · exact row_479
  · exact row_487
  · exact row_491
  · exact row_499
  · exact row_503
  · exact row_509

def block9 : List ℕ := [521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]

theorem block9_sound (q : ℕ) (hq : q ∈ block9) : BoundAt q := by
  simp only [block9, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_521
  · exact row_523
  · exact row_541
  · exact row_547
  · exact row_557
  · exact row_563
  · exact row_569
  · exact row_571
  · exact row_577
  · exact row_587
  · exact row_593
  · exact row_599

end Erdos1052.SmallSeedCertificate

end SmallSeedTablesPart3

section SmallSeedTablesPart4

/-! Checked rows generated from the supplied H2 arithmetic certificate. -/

namespace Erdos1052.SmallSeedCertificate

private theorem row_601 : BoundAt 601 :=
  bound_of_odd_order (t := 25) (by decide) (by reduce_mod_char) (by decide)

private theorem row_607 : BoundAt 607 :=
  bound_of_odd_order (t := 303) (by decide) (by reduce_mod_char) (by decide)

private theorem row_613 : BoundAt 613 := by
  refine bound_of_obstruction (d := 306) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 2), (17, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 5) (s := none) (t := (some 109)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 109) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_617 : BoundAt 617 := by
  refine bound_of_obstruction (d := 77) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (7, 1), (11, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 683)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 683) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_619 : BoundAt 619 := by
  refine bound_of_obstruction (d := 309) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 1), (103, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_631 : BoundAt 631 :=
  bound_of_odd_order (t := 45) (by decide) (by reduce_mod_char) (by decide)

private theorem row_641 : BoundAt 641 := by
  refine bound_of_obstruction (d := 32) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 6)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 335021)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.step (r := 5) (.step (r := 3350209) (.seed (p := 6700417) prime_6700417 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) prime_3350209 (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))
      (.shift (.step (r := 335021) (.step (r := 3350209) (.seed (p := 6700417) prime_6700417 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) prime_3350209 (by decide) (by decide) (by decide)) prime_335021 (by decide) (by decide) (by decide)) (by decide))

private theorem row_643 : BoundAt 643 := by
  refine bound_of_obstruction (d := 107) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (107, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact residue_collision (M := 84115747449047881488635567801) (s := none) (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by unfold SeedAt; reduce_mod_char)
      (.seed (by unfold SeedAt; reduce_mod_char)) (by intro p hp; cases hp)

private theorem row_647 : BoundAt 647 :=
  bound_of_odd_order (t := 323) (by decide) (by reduce_mod_char) (by decide)

private theorem row_653 : BoundAt 653 := by
  refine bound_of_obstruction (d := 326) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (163, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 17)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.step (r := 17) (.step (r := 67) (.seed (p := 9781) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_659 : BoundAt 659 := by
  refine bound_of_obstruction (d := 329) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (7, 1), (47, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 11)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.step (r := 11) (.seed (p := 43) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_661 : BoundAt 661 := by
  refine bound_of_obstruction (d := 330) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 1), (5, 1), (11, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 5) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_673 : BoundAt 673 := by
  refine bound_of_obstruction (d := 24) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 4), (3, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 7) (s := (some 97)) (by norm_num) (by norm_num) (by decide) (by decide)
      (.shift (.seed (p := 97) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_677 : BoundAt 677 := by
  refine bound_of_obstruction (d := 338) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (13, 2)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 53)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 53) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_683 : BoundAt 683 := by
  refine bound_of_obstruction (d := 11) (e := 1) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (11, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 29)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.step (r := 29) (.seed (p := 1676083) prime_1676083 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_691 : BoundAt 691 := by
  refine bound_of_obstruction (d := 115) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (5, 1), (23, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 11)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 11) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_701 : BoundAt 701 := by
  refine bound_of_obstruction (d := 350) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (5, 2), (7, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 5) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_709 : BoundAt 709 := by
  refine bound_of_obstruction (d := 354) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 1), (59, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 1181)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 1181) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_719 : BoundAt 719 :=
  bound_of_odd_order (t := 359) (by decide) (by reduce_mod_char) (by decide)

private theorem row_727 : BoundAt 727 :=
  bound_of_odd_order (t := 121) (by decide) (by reduce_mod_char) (by decide)

private theorem row_733 : BoundAt 733 := by
  refine bound_of_obstruction (d := 122) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (61, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 1709)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 1709) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_739 : BoundAt 739 := by
  refine bound_of_obstruction (d := 123) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 1), (41, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_743 : BoundAt 743 :=
  bound_of_odd_order (t := 371) (by decide) (by reduce_mod_char) (by decide)

private theorem row_751 : BoundAt 751 :=
  bound_of_odd_order (t := 375) (by decide) (by reduce_mod_char) (by decide)

private theorem row_757 : BoundAt 757 := by
  refine bound_of_obstruction (d := 378) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 3), (7, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 29)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 29) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_761 : BoundAt 761 := by
  refine bound_of_obstruction (d := 190) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (5, 1), (19, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 5) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_769 : BoundAt 769 := by
  refine bound_of_obstruction (d := 192) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 7), (3, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 13709)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.step (r := 5) (.step (r := 137089) (.seed (p := 274177) prime_274177 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) prime_137089 (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))
      (.shift (.step (r := 13709) (.step (r := 137089) (.seed (p := 274177) prime_274177 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) prime_137089 (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_773 : BoundAt 773 := by
  refine bound_of_obstruction (d := 386) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (193, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 3089)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 3089) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_787 : BoundAt 787 := by
  refine bound_of_obstruction (d := 393) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 1), (131, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_797 : BoundAt 797 := by
  refine bound_of_obstruction (d := 398) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (199, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact residue_collision (M := 2099073106303095025303885460879717918033130293) (s := (some 5)) (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by unfold SeedAt; reduce_mod_char)
      (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide)) (by intro p hp; cases hp; decide)

private theorem row_809 : BoundAt 809 := by
  refine bound_of_obstruction (d := 202) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (101, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 9491060093)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 9491060093) prime_9491060093 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_811 : BoundAt 811 := by
  refine bound_of_obstruction (d := 135) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 3), (5, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_821 : BoundAt 821 := by
  refine bound_of_obstruction (d := 410) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (5, 1), (41, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 5) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_823 : BoundAt 823 :=
  bound_of_odd_order (t := 411) (by decide) (by reduce_mod_char) (by decide)

private theorem row_827 : BoundAt 827 := by
  refine bound_of_obstruction (d := 413) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (7, 1), (59, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 11)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.step (r := 11) (.seed (p := 43) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_829 : BoundAt 829 := by
  refine bound_of_obstruction (d := 414) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 2), (23, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 5) (s := none) (t := (some 109)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 109) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

def block10 : List ℕ := [601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661]

theorem block10_sound (q : ℕ) (hq : q ∈ block10) : BoundAt q := by
  simp only [block10, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_601
  · exact row_607
  · exact row_613
  · exact row_617
  · exact row_619
  · exact row_631
  · exact row_641
  · exact row_643
  · exact row_647
  · exact row_653
  · exact row_659
  · exact row_661

def block11 : List ℕ := [673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751]

theorem block11_sound (q : ℕ) (hq : q ∈ block11) : BoundAt q := by
  simp only [block11, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_673
  · exact row_677
  · exact row_683
  · exact row_691
  · exact row_701
  · exact row_709
  · exact row_719
  · exact row_727
  · exact row_733
  · exact row_739
  · exact row_743
  · exact row_751

def block12 : List ℕ := [757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829]

theorem block12_sound (q : ℕ) (hq : q ∈ block12) : BoundAt q := by
  simp only [block12, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_757
  · exact row_761
  · exact row_769
  · exact row_773
  · exact row_787
  · exact row_797
  · exact row_809
  · exact row_811
  · exact row_821
  · exact row_823
  · exact row_827
  · exact row_829

end Erdos1052.SmallSeedCertificate

end SmallSeedTablesPart4

section SmallSeedTablesPart5

/-! Checked rows generated from the supplied H2 arithmetic certificate. -/

namespace Erdos1052.SmallSeedCertificate

private theorem row_839 : BoundAt 839 :=
  bound_of_odd_order (t := 419) (by decide) (by reduce_mod_char) (by decide)

private theorem row_853 : BoundAt 853 := by
  refine bound_of_obstruction (d := 426) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 1), (71, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 569)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 569) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_857 : BoundAt 857 := by
  refine bound_of_obstruction (d := 214) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (107, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 5) (s := none) (t := (some 843589)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 843589) prime_843589 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_859 : BoundAt 859 := by
  refine bound_of_obstruction (d := 429) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 1), (11, 1), (13, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_863 : BoundAt 863 :=
  bound_of_odd_order (t := 431) (by decide) (by reduce_mod_char) (by decide)

private theorem row_877 : BoundAt 877 := by
  refine bound_of_obstruction (d := 438) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 1), (73, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 293)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 293) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_881 : BoundAt 881 :=
  bound_of_odd_order (t := 55) (by decide) (by reduce_mod_char) (by decide)

private theorem row_883 : BoundAt 883 := by
  refine bound_of_obstruction (d := 441) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 2), (7, 2)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_887 : BoundAt 887 :=
  bound_of_odd_order (t := 443) (by decide) (by reduce_mod_char) (by decide)

private theorem row_907 : BoundAt 907 := by
  refine bound_of_obstruction (d := 453) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 1), (151, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_911 : BoundAt 911 :=
  bound_of_odd_order (t := 91) (by decide) (by reduce_mod_char) (by decide)

private theorem row_919 : BoundAt 919 :=
  bound_of_odd_order (t := 153) (by decide) (by reduce_mod_char) (by decide)

private theorem row_929 : BoundAt 929 := by
  refine bound_of_obstruction (d := 232) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 4), (29, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 257)) (t := (some 5)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 257) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.step (r := 5) (.seed (p := 5569) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_937 : BoundAt 937 :=
  bound_of_odd_order (t := 117) (by decide) (by reduce_mod_char) (by decide)

private theorem row_941 : BoundAt 941 := by
  refine bound_of_obstruction (d := 470) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (5, 1), (47, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 5) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_947 : BoundAt 947 := by
  refine bound_of_obstruction (d := 473) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (11, 1), (43, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 683)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 683) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_953 : BoundAt 953 := by
  refine bound_of_obstruction (d := 34) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (17, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 137)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 137) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_967 : BoundAt 967 :=
  bound_of_odd_order (t := 483) (by decide) (by reduce_mod_char) (by decide)

private theorem row_971 : BoundAt 971 := by
  refine bound_of_obstruction (d := 97) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (97, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 1553)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 1553) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_977 : BoundAt 977 := by
  refine bound_of_obstruction (d := 244) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 3), (61, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := (some 17)) (by norm_num) (by norm_num) (by decide) (by decide)
      (.shift (.seed (p := 17) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_983 : BoundAt 983 :=
  bound_of_odd_order (t := 491) (by decide) (by reduce_mod_char) (by decide)

private theorem row_991 : BoundAt 991 :=
  bound_of_odd_order (t := 495) (by decide) (by reduce_mod_char) (by decide)

private theorem row_997 : BoundAt 997 := by
  refine bound_of_obstruction (d := 166) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (83, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 5) (s := none) (t := (some 6531769)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.step (r := 6531769) (.seed (p := 13063537) prime_13063537 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) prime_6531769 (by decide) (by decide) (by decide)) (by decide))

private theorem row_1009 : BoundAt 1009 := by
  refine bound_of_obstruction (d := 252) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 3), (3, 2), (7, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := (some 17)) (by norm_num) (by norm_num) (by decide) (by decide)
      (.shift (.seed (p := 17) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_1013 : BoundAt 1013 := by
  refine bound_of_obstruction (d := 46) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (23, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 30269)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 30269) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_1019 : BoundAt 1019 := by
  refine bound_of_obstruction (d := 509) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (509, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact residue_collision (M := 1171175995519938934637486085538049) (s := none) (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by unfold SeedAt; reduce_mod_char)
      (.seed (by unfold SeedAt; reduce_mod_char)) (by intro p hp; cases hp)

private theorem row_1021 : BoundAt 1021 := by
  refine bound_of_obstruction (d := 170) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (5, 1), (17, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 5) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_1031 : BoundAt 1031 :=
  bound_of_odd_order (t := 515) (by decide) (by reduce_mod_char) (by decide)

private theorem row_1033 : BoundAt 1033 := by
  refine bound_of_obstruction (d := 129) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 1), (43, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_1039 : BoundAt 1039 :=
  bound_of_odd_order (t := 519) (by decide) (by reduce_mod_char) (by decide)

private theorem row_1049 : BoundAt 1049 := by
  refine bound_of_obstruction (d := 131) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (131, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 7) (s := (some 13)) (t := (some 91237)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.step (r := 13) (.seed (p := 4744297) prime_4744297 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))
      (.shift (.step (r := 91237) (.step (r := 182473) (.seed (p := 4744297) prime_4744297 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) prime_182473 (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_1051 : BoundAt 1051 := by
  refine bound_of_obstruction (d := 175) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (5, 2), (7, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 11)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 11) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_1061 : BoundAt 1061 := by
  refine bound_of_obstruction (d := 530) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (5, 1), (53, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 5) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_1063 : BoundAt 1063 :=
  bound_of_odd_order (t := 531) (by decide) (by reduce_mod_char) (by decide)

private theorem row_1069 : BoundAt 1069 := by
  refine bound_of_obstruction (d := 178) (e := 1) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (89, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 5) (s := none) (t := (some 12829)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.step (r := 12829) (.seed (p := 25657) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_1087 : BoundAt 1087 :=
  bound_of_odd_order (t := 543) (by decide) (by reduce_mod_char) (by decide)

def block13 : List ℕ := [839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919]

theorem block13_sound (q : ℕ) (hq : q ∈ block13) : BoundAt q := by
  simp only [block13, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_839
  · exact row_853
  · exact row_857
  · exact row_859
  · exact row_863
  · exact row_877
  · exact row_881
  · exact row_883
  · exact row_887
  · exact row_907
  · exact row_911
  · exact row_919

def block14 : List ℕ := [929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009]

theorem block14_sound (q : ℕ) (hq : q ∈ block14) : BoundAt q := by
  simp only [block14, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_929
  · exact row_937
  · exact row_941
  · exact row_947
  · exact row_953
  · exact row_967
  · exact row_971
  · exact row_977
  · exact row_983
  · exact row_991
  · exact row_997
  · exact row_1009

def block15 : List ℕ := [1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087]

theorem block15_sound (q : ℕ) (hq : q ∈ block15) : BoundAt q := by
  simp only [block15, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_1013
  · exact row_1019
  · exact row_1021
  · exact row_1031
  · exact row_1033
  · exact row_1039
  · exact row_1049
  · exact row_1051
  · exact row_1061
  · exact row_1063
  · exact row_1069
  · exact row_1087

end Erdos1052.SmallSeedCertificate

end SmallSeedTablesPart5

section SmallSeedTablesPart6

/-! Checked rows generated from the supplied H2 arithmetic certificate. -/

namespace Erdos1052.SmallSeedCertificate

private theorem row_1091 : BoundAt 1091 := by
  refine bound_of_obstruction (d := 545) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (5, 1), (109, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 11)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 11) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_1093 : BoundAt 1093 := by
  refine bound_of_obstruction (d := 182) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (7, 1), (13, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 29)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 29) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_1097 : BoundAt 1097 := by
  refine bound_of_obstruction (d := 137) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (137, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 5)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.step (r := 5) (.seed (p := 15619) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_1103 : BoundAt 1103 :=
  bound_of_odd_order (t := 29) (by decide) (by reduce_mod_char) (by decide)

private theorem row_1109 : BoundAt 1109 := by
  refine bound_of_obstruction (d := 554) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (277, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 14543)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.step (r := 14543) (.step (r := 58171) (.step (r := 116341) (.seed (p := 232681) prime_232681 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) prime_116341 (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_1117 : BoundAt 1117 := by
  refine bound_of_obstruction (d := 558) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 2), (31, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 5) (s := none) (t := (some 109)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 109) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_1123 : BoundAt 1123 := by
  refine bound_of_obstruction (d := 561) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 1), (11, 1), (17, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_1129 : BoundAt 1129 := by
  refine bound_of_obstruction (d := 282) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 1), (47, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 3761)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 3761) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_1151 : BoundAt 1151 :=
  bound_of_odd_order (t := 575) (by decide) (by reduce_mod_char) (by decide)

private theorem row_1153 : BoundAt 1153 := by
  refine bound_of_obstruction (d := 144) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 5), (3, 2)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := (some 65537)) (by norm_num) (by norm_num) (by decide) (by decide)
      (.shift (.seed (p := 65537) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_1163 : BoundAt 1163 := by
  refine bound_of_obstruction (d := 83) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (83, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 5) (s := (some 499)) (by norm_num) (by norm_num) (by decide) (by decide)
      (.shift (.seed (p := 499) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_1171 : BoundAt 1171 := by
  refine bound_of_obstruction (d := 585) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (3, 2), (5, 1), (13, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_1181 : BoundAt 1181 := by
  refine bound_of_obstruction (d := 118) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (59, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 157649)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 157649) prime_157649 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_1187 : BoundAt 1187 := by
  refine bound_of_obstruction (d := 593) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (593, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 62438341552073)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 62438341552073) prime_62438341552073 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_1193 : BoundAt 1193 := by
  refine bound_of_obstruction (d := 149) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (149, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 41)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.step (r := 41) (.seed (p := 650833) prime_650833 (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by norm_num) (by decide) (by decide) (by decide)) (by decide))

private theorem row_1201 : BoundAt 1201 := by
  refine bound_of_obstruction (d := 150) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 1), (5, 2)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 5) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_1213 : BoundAt 1213 := by
  refine bound_of_obstruction (d := 606) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 1), (101, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 809)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 809) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_1217 : BoundAt 1217 := by
  refine bound_of_obstruction (d := 76) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 3), (19, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 3) (s := (some 17)) (by norm_num) (by norm_num) (by decide) (by decide)
      (.shift (.seed (p := 17) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_1223 : BoundAt 1223 :=
  bound_of_odd_order (t := 611) (by decide) (by reduce_mod_char) (by decide)

private theorem row_1229 : BoundAt 1229 := by
  refine bound_of_obstruction (d := 614) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (307, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 5) (s := none) (t := (some 7369)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 7369) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_1231 : BoundAt 1231 :=
  bound_of_odd_order (t := 615) (by decide) (by reduce_mod_char) (by decide)

private theorem row_1237 : BoundAt 1237 := by
  refine bound_of_obstruction (d := 618) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 1), (103, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := (some 5)) (t := (some 41201)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.shift (.seed (p := 5) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))
      (.shift (.seed (p := 41201) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

private theorem row_1249 : BoundAt 1249 := by
  refine bound_of_obstruction (d := 78) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 2), (3, 1), (13, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact square_supply (r := 13) (s := none) (by norm_num) (by norm_num) (by decide) (by decide)
      (.seed (by unfold SeedAt; reduce_mod_char))

private theorem row_1259 : BoundAt 1259 := by
  refine bound_of_obstruction (d := 629) (e := 0) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · refine order_of_factors [(2, 1), (17, 1), (37, 1)] (by decide) ?_ (by decide) (by reduce_mod_char) ?_
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (reduce_mod_char; decide)
  · exact collision (r := 3) (s := none) (t := (some 43691)) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (.seed (by unfold SeedAt; reduce_mod_char))
      (.shift (.seed (p := 43691) (by norm_num) (by decide) (by decide) (by unfold SeedAt; reduce_mod_char)) (by decide))

def block16 : List ℕ := [1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171]

theorem block16_sound (q : ℕ) (hq : q ∈ block16) : BoundAt q := by
  simp only [block16, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_1091
  · exact row_1093
  · exact row_1097
  · exact row_1103
  · exact row_1109
  · exact row_1117
  · exact row_1123
  · exact row_1129
  · exact row_1151
  · exact row_1153
  · exact row_1163
  · exact row_1171

def block17 : List ℕ := [1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259]

theorem block17_sound (q : ℕ) (hq : q ∈ block17) : BoundAt q := by
  simp only [block17, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_1181
  · exact row_1187
  · exact row_1193
  · exact row_1201
  · exact row_1213
  · exact row_1217
  · exact row_1223
  · exact row_1229
  · exact row_1231
  · exact row_1237
  · exact row_1249
  · exact row_1259

end Erdos1052.SmallSeedCertificate

end SmallSeedTablesPart6

section SmallSeedTable

/-! Checked rows generated from the supplied H2 arithmetic certificate. -/

namespace Erdos1052.SmallSeedCertificate

private def coveredPrimes := block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17

private def primeScan (lo width : ℕ) : List ℕ :=
  (List.range' lo width).filter fun p => decide p.Prime

private def expected (lo width : ℕ) : List ℕ :=
  (2 :: coveredPrimes).filter fun p => decide (lo ≤ p ∧ p < lo + width)

private theorem covered_of_scan_eq {lo width q : ℕ} (heq : primeScan lo width = expected lo width)
    (hq : q.Prime) (hlo : lo ≤ q) (hhi : q < lo + width) : q = 2 ∨ q ∈ coveredPrimes := by
  have h : q ∈ primeScan lo width := List.mem_filter.mpr
    ⟨List.mem_range'_1.mpr ⟨hlo, hhi⟩, decide_eq_true hq⟩
  rw [heq] at h
  exact List.mem_cons.mp (List.mem_filter.mp h).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_0 : primeScan 0 64 = expected 0 64 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_64 : primeScan 64 64 = expected 64 64 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_128 : primeScan 128 64 = expected 128 64 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_192 : primeScan 192 64 = expected 192 64 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_256 : primeScan 256 64 = expected 256 64 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_320 : primeScan 320 64 = expected 320 64 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_384 : primeScan 384 64 = expected 384 64 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_448 : primeScan 448 64 = expected 448 64 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_512 : primeScan 512 64 = expected 512 64 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_576 : primeScan 576 64 = expected 576 64 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_640 : primeScan 640 64 = expected 640 64 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_704 : primeScan 704 64 = expected 704 64 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_768 : primeScan 768 64 = expected 768 64 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_832 : primeScan 832 64 = expected 832 64 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_896 : primeScan 896 64 = expected 896 64 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_960 : primeScan 960 64 = expected 960 64 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_1024 : primeScan 1024 64 = expected 1024 64 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_1088 : primeScan 1088 64 = expected 1088 64 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_1152 : primeScan 1152 64 = expected 1152 64 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coverage_1216 : primeScan 1216 53 = expected 1216 53 := by
  decide +kernel

private theorem coverage (q : ℕ) (hq : q.Prime) (hlt : q < 1269) : q = 2 ∨ q ∈ coveredPrimes := by
  by_cases h0 : q < 64
  · exact covered_of_scan_eq coverage_0 hq (by omega) h0
  by_cases h64 : q < 128
  · exact covered_of_scan_eq coverage_64 hq (by omega) h64
  by_cases h128 : q < 192
  · exact covered_of_scan_eq coverage_128 hq (by omega) h128
  by_cases h192 : q < 256
  · exact covered_of_scan_eq coverage_192 hq (by omega) h192
  by_cases h256 : q < 320
  · exact covered_of_scan_eq coverage_256 hq (by omega) h256
  by_cases h320 : q < 384
  · exact covered_of_scan_eq coverage_320 hq (by omega) h320
  by_cases h384 : q < 448
  · exact covered_of_scan_eq coverage_384 hq (by omega) h384
  by_cases h448 : q < 512
  · exact covered_of_scan_eq coverage_448 hq (by omega) h448
  by_cases h512 : q < 576
  · exact covered_of_scan_eq coverage_512 hq (by omega) h512
  by_cases h576 : q < 640
  · exact covered_of_scan_eq coverage_576 hq (by omega) h576
  by_cases h640 : q < 704
  · exact covered_of_scan_eq coverage_640 hq (by omega) h640
  by_cases h704 : q < 768
  · exact covered_of_scan_eq coverage_704 hq (by omega) h704
  by_cases h768 : q < 832
  · exact covered_of_scan_eq coverage_768 hq (by omega) h768
  by_cases h832 : q < 896
  · exact covered_of_scan_eq coverage_832 hq (by omega) h832
  by_cases h896 : q < 960
  · exact covered_of_scan_eq coverage_896 hq (by omega) h896
  by_cases h960 : q < 1024
  · exact covered_of_scan_eq coverage_960 hq (by omega) h960
  by_cases h1024 : q < 1088
  · exact covered_of_scan_eq coverage_1024 hq (by omega) h1024
  by_cases h1088 : q < 1152
  · exact covered_of_scan_eq coverage_1088 hq (by omega) h1088
  by_cases h1152 : q < 1216
  · exact covered_of_scan_eq coverage_1152 hq (by omega) h1152
  exact covered_of_scan_eq coverage_1216 hq (by omega) (by omega)

theorem bound_small_primes {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hlt : q < 1269) : BoundAt q := by
  have hmem := (coverage q hq hlt).resolve_left hq2
  simp only [coveredPrimes, List.mem_append, or_assoc] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact @block1_sound q h
  · exact @block2_sound q h
  · exact @block3_sound q h
  · exact @block4_sound q h
  · exact @block5_sound q h
  · exact @block6_sound q h
  · exact @block7_sound q h
  · exact @block8_sound q h
  · exact @block9_sound q h
  · exact @block10_sound q h
  · exact @block11_sound q h
  · exact @block12_sound q h
  · exact @block13_sound q h
  · exact @block14_sound q h
  · exact @block15_sound q h
  · exact @block16_sound q h
  · exact @block17_sound q h

end Erdos1052.SmallSeedCertificate

end SmallSeedTable

section LargeSeedCertificate

/-! Seed certificates for the exceptional repeated primes `65537` and
`167772161`. Excess valuation in either case forces two distinct
suppliers of three. -/

namespace Erdos1052.LargeSeedCertificate

open E1052CoreForest MersenneSupplierOrders

private theorem repeated_prime : (167772161 : ℕ).Prime := by
  apply lucas_primality _ 3
  · reduce_mod_char
  · intro q hq hd
    change q ∣ 2 ^ 25 * 5 at hd
    rcases hq.dvd_mul.mp hd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
      reduce_mod_char
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp h
      reduce_mod_char
      decide

private theorem seed_witness_prime : (70982360049981063169 : ℕ).Prime := by
  apply lucas_primality _ 7
  · reduce_mod_char
  · intro q hq hd
    change q ∣ (2 ^ 25 * 3 ^ 3) * (467 * 167772161) at hd
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h2 | h3
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
        reduce_mod_char
        decide
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3)
        reduce_mod_char
        decide
    · rcases hq.dvd_mul.mp h with h467 | hQ
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : (467 : ℕ).Prime)).mp h467
        reduce_mod_char
        decide
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq repeated_prime).mp hQ
        reduce_mod_char
        decide

private theorem order_at_repeated_prime : orderOf (2 : ZMod 167772161) = 2 ^ 24 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 23)
    (by reduce_mod_char; decide) (by reduce_mod_char)

private theorem dvd_seed_of_zmod {p e : ℕ} (h : (2 : ZMod p) ^ e + 1 = 0) : p ∣ (2 : ℕ) ^ e + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using h

private theorem witness_residue :
    (2 : ZMod 70982360049981063169) ^ (2 ^ 23 * 167772161) = -1 := by
  reduce_mod_char

private theorem odd_multiple_of_seed_exponent {q d f a : ℕ}
    (horder : orderOf (2 : ZMod q) = 2 * d) (hcop : d.Coprime f)
    (htwo : (1 : ZMod q) + 1 ≠ 0) (hseed : q ∣ 2 ^ a + 1) (ha : f ∣ a) :
    ∃ m, Odd m ∧ a = (d * f) * m := by
  have hdvd := order_dvd_twice_exponent hseed
  rw [horder] at hdvd
  have hbase := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd
  have hseedZ := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).mpr hseed
  push_cast at hseedZ
  have hn : ¬ 2 * d ∣ a := by
    intro hd
    have hpow : (2 : ZMod q) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp (horder.symm ▸ hd)
    rw [hpow] at hseedZ
    exact htwo hseedZ
  obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd hbase ha
  refine ⟨m, Nat.not_even_iff_odd.mp ?_, hm⟩
  rintro ⟨j, hj⟩
  exact hn ⟨f * j, by rw [hm, hj, ← two_mul]; ac_rfl⟩

theorem exponent_valuation_eq_zero {a k C : ℕ} {S : Finset ℕ}
    (h : Completion a (167772161 ^ k) C S) (hseed : 167772161 ∣ 2 ^ a + 1) :
    a.factorization 167772161 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have horder : orderOf (2 : ZMod 167772161) = 2 * 2 ^ 23 := by
    rw [order_at_repeated_prime, show (24 : ℕ) = 23 + 1 by rfl, pow_succ, mul_comm]
  have hcop : Nat.Coprime (2 ^ 23) 167772161 := Nat.Coprime.pow_left 23 (by decide)
  obtain ⟨m, hmOdd, hm⟩ := odd_multiple_of_seed_exponent horder hcop (by decide) hseed hd
  have hdiv : 70982360049981063169 ∣ (2 : ℕ) ^ a + 1 := dvd_seed_of_zmod (by
    rw [hm, pow_mul, witness_residue, hmOdd.neg_one_pow, neg_add_cancel])
  have core_coprime {p : ℕ} (hp : p.Prime) (hpQ : p ≠ 167772161) : ¬ p ∣ (167772161 : ℕ) ^ k := by
    intro hpd
    exact hpQ ((Nat.prime_dvd_prime_iff_eq hp repeated_prime).mp (hp.dvd_of_dvd_pow hpd))
  have hP := h.seed_mem seed_witness_prime (by decide) (core_coprime seed_witness_prime (by decide)) hdiv
  have h5 := h.child_mem hP Nat.prime_five (by decide) (core_coprime Nat.prime_five (by decide)) (by decide)
  have h43 := h.child_mem hP (r := 43) (by decide) (by decide) (core_coprime (by decide) (by decide)) (by decide)
  have h11 := h.child_mem h43 (r := 11) (by decide) (by decide) (core_coprime (by decide) (by decide)) (by decide)
  have h3 := h.child_mem h5 Nat.prime_three (by decide) (core_coprime Nat.prime_three (by decide)) (by decide)
  exact (by decide : 5 ≠ 11) (h.parent_unique (r := 3) ⟨h5, h3, by decide⟩ ⟨h11, h3, by decide⟩)

private theorem fermat_prime : (65537 : ℕ).Prime := by norm_num

private theorem fermat_seed_witness_prime : (9895906642177 : ℕ).Prime := by
  apply lucas_primality _ 5
  · reduce_mod_char
  · intro q hq hd
    change q ∣ (2 ^ 8 * 3 ^ 2) * 65537 ^ 2 at hd
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h2 | h3
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
        reduce_mod_char
        decide
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3)
        reduce_mod_char
        decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq fermat_prime).mp (hq.dvd_of_dvd_pow h)
      reduce_mod_char
      decide

private theorem fermat_witness_residue :
    (2 : ZMod 9895906642177) ^ (16 * 65537 ^ 2) = -1 := by
  reduce_mod_char

theorem fermat_exponent_valuation_le_one {a k C : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (h : Completion a (65537 ^ k) C S) (hseed : 65537 ∣ 2 ^ a + 1) :
    a.factorization 65537 ≤ 1 := by
  by_contra! hval
  have hd := (fermat_prime.pow_dvd_iff_le_factorization ha.ne').mpr (show 2 ≤ a.factorization 65537 by omega)
  have horder : orderOf (2 : ZMod 65537) = 2 * 16 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 4) (by reduce_mod_char; decide) (by reduce_mod_char)
  have hcop : Nat.Coprime 16 (65537 ^ 2) := Nat.Coprime.pow_right 2 (by decide)
  obtain ⟨m, hmOdd, hm⟩ := odd_multiple_of_seed_exponent horder hcop (by decide) hseed hd
  have hdiv : 9895906642177 ∣ (2 : ℕ) ^ a + 1 := dvd_seed_of_zmod (by
    rw [hm, pow_mul, fermat_witness_residue, hmOdd.neg_one_pow, neg_add_cancel])
  have avoids_core {p : ℕ} (hp : p.Prime) (hpq : p ≠ 65537) : ¬ p ∣ (65537 : ℕ) ^ k := by
    intro hpd
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp fermat_prime).mp (hp.dvd_of_dvd_pow hpd))
  have hp := h.seed_mem fermat_seed_witness_prime (by decide) (avoids_core fermat_seed_witness_prime (by decide)) hdiv
  have h1123P : (1123 : ℕ).Prime := by norm_num
  have h32971P : (32971 : ℕ).Prime := by norm_num
  have h8243P : (8243 : ℕ).Prime := by norm_num
  have h281P : (281 : ℕ).Prime := by norm_num
  have h1123 := h.child_mem hp h1123P (by decide) (avoids_core h1123P (by decide)) (by decide)
  have h32971 := h.child_mem hp h32971P (by decide) (avoids_core h32971P (by decide)) (by decide)
  have h281 := h.child_mem h1123 h281P (by decide) (avoids_core h281P (by decide)) (by decide)
  have h8243 := h.child_mem h32971 h8243P (by decide) (avoids_core h8243P (by decide)) (by decide)
  have h3 := h.child_mem h281 Nat.prime_three (by decide) (avoids_core Nat.prime_three (by decide)) (by decide)
  exact (by decide : 281 ≠ 8243) (h.parent_unique (r := 3) ⟨h281, h3, by decide⟩ ⟨h8243, h3, by decide⟩)

end Erdos1052.LargeSeedCertificate

end LargeSeedCertificate

section HargraveRepeatSet

/-! Adapter from Mason Hargrave's `ThmC.z_cases` to the exact H1 of
Left to Solve PR #54978. The interface below uses the definitions from
formal-conjectures. The external theorem is in the v6 archive at
https://doi.org/10.5281/zenodo.24734755. -/

namespace Erdos1052.HargravePrimeBoundBridge

open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R1

def repeatedOddPrimes (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)

theorem repeatedOddPrimes_eq_filter (n : ℕ) : repeatedOddPrimes n =
    n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
  ext p
  simp only [repeatedOddPrimes, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hp₂, hfact⟩
    exact ⟨hp, hp₂, by omega⟩
  · rintro ⟨hp, hp₂, hfact⟩
    obtain ⟨hprime, hdvd, hn⟩ := Nat.mem_primeFactors.mp hp
    have hpositive := hprime.factorization_pos_of_dvd hn hdvd
    exact ⟨hp, hp₂, by omega⟩

/-- The exact case conclusion in Hargrave's `ThmC.z_cases`. -/
def LargePrimeCases : Prop :=
  ∀ {n q : ℕ}, Erdos1052.IsUnitaryPerfect n → repeatedOddPrimes n = {q} → 1269 ≤ q →
    (q = 65537 ∧ (n.factorization 2).factorization 2 = 4) ∨
    (q = 167772161 ∧ (n.factorization 2).factorization 2 = 23)

end Erdos1052.HargravePrimeBoundBridge

end HargraveRepeatSet

section H2Bridge

/-! Integration into the exact statement H2 of Left to Solve PR #54978.
The single-core balance conversion follows PR #71280. The classification
interface is the conclusion of Mason Hargrave's `ThmC.z_cases`.
-/

namespace Erdos1052.HargraveH2Bridge

open HargravePrimeBoundBridge E1052CoreForest SmallSeedCertificate
open scoped BigOperators

private theorem prod_one_add_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  simpa only [Nat.add_comm 1] using
    (Peel.sigmaStar_eq_prod hn.2.ne').symm.trans (UPN.sigmaStar_of_perfect hn)

private lemma single_core_balance {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hR : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) = {q})
    (ha : 1 ≤ n.factorization 2) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let a := n.factorization 2
    let k := n.factorization q
    q.Prime ∧ q ≠ 2 ∧ 2 ≤ k ∧
    (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) =
      2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p := by
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let a := n.factorization 2
  let k := n.factorization q
  have hpos : 0 < n := hn.2
  have hqR : q ∈ R := by
    change q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    rw [hR]
    exact Finset.mem_singleton_self q
  obtain ⟨hq_pf, hq_ne2, hq_ne1⟩ := Finset.mem_filter.mp hqR
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  have hq_pos : 1 ≤ k := hq_prime.factorization_pos_of_dvd hpos.ne'
    (Nat.dvd_of_mem_primeFactors hq_pf)
  have hk2 : 2 ≤ k := by omega
  have h2_pf : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hpf_eq : n.primeFactors = insert 2 (insert q S) := by
    ext p
    simp only [Finset.mem_insert, S, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h2 : p = 2
      · exact Or.inl h2
      · by_cases h1 : n.factorization p = 1
        · exact Or.inr (Or.inr ⟨hp, h2, h1⟩)
        · have hpR : p ∈ R := Finset.mem_filter.mpr ⟨hp, h2, h1⟩
          have hpq : p = q := Finset.mem_singleton.mp (hR ▸ hpR)
          exact Or.inr (Or.inl hpq)
    · rintro (rfl | rfl | ⟨hp, -, -⟩)
      · exact h2_pf
      · exact hq_pf
      · exact hp
  have h2_not_mem : 2 ∉ insert q S := by
    simp only [Finset.mem_insert, S, Finset.mem_filter]
    rintro (h | ⟨-, h, -⟩)
    · exact hq_ne2 h.symm
    · exact h rfl
  have hq_not_mem : q ∉ S := by
    simp only [S, Finset.mem_filter]
    rintro ⟨-, -, h1⟩
    exact hq_ne1 h1
  have hbal := prod_one_add_eq_two_mul hn
  have hn_eq : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    (Peel.prod_pow_eq hpos.ne').symm
  have hS_prod : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hS_shift : ∏ p ∈ S, (1 + p ^ n.factorization p) = ∏ p ∈ S, (p + 1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one, add_comm]
  rw [hpf_eq, Finset.prod_insert h2_not_mem, Finset.prod_insert hq_not_mem, hS_shift] at hbal
  rw [hpf_eq, Finset.prod_insert h2_not_mem, Finset.prod_insert hq_not_mem, hS_prod] at hn_eq
  refine ⟨hq_prime, hq_ne2, hk2, ?_⟩
  have hbal' : (1 + 2 ^ a) * ((1 + q ^ k) * ∏ p ∈ S, (p + 1)) =
      2 * (2 ^ a * (q ^ k * ∏ p ∈ S, p)) :=
    hbal.trans (congrArg (2 * ·) hn_eq)
  change (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) =
      2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p
  rw [add_comm (2 ^ a) 1, pow_succ]
  linarith

private theorem completion_of_unitary_perfect {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hR : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) = {q})
    (ha : 1 ≤ n.factorization 2) :
    Completion (n.factorization 2) (q ^ n.factorization q) (1 + q ^ n.factorization q)
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) := by
  obtain ⟨hq, hq2, hk, hbal⟩ := single_core_balance hn hR ha
  refine ⟨pow_pos hq.pos _, (hq.odd_of_ne_two hq2).pow, by omega, ?_, hbal⟩
  intro p hp
  obtain ⟨hpN, hp2, hp1⟩ := Finset.mem_filter.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpN
  refine ⟨hpp, hp2, ?_⟩
  intro hpq
  have heq := (Nat.prime_dvd_prime_iff_eq hpp hq).mp (hpp.dvd_of_dvd_pow hpq)
  rw [heq] at hp1
  omega

/-- The table and both large exceptions give the same uniform bound `2`. -/
theorem h2_of_large_prime_cases (hcases : LargePrimeCases) :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R1.H2 := by
  intro q
  refine ⟨2, ?_⟩
  intro n hn S R a k _ hR ha hq hq2 _ hseed _ _ _
  have ha1 : 1 ≤ a := by omega
  have hcomp : Completion a (q ^ k) (1 + q ^ k) S := completion_of_unitary_perfect hn hR ha1
  by_cases hsmall : q < 1269
  · exact bound_small_primes hq hq2 hsmall ha1 hcomp hseed
  have hR' : repeatedOddPrimes n = {q} := (repeatedOddPrimes_eq_filter n).trans hR
  rcases hcases hn hR' (by omega) with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact (LargeSeedCertificate.fermat_exponent_valuation_le_one ha1 hcomp hseed).trans (by decide)
  · rw [LargeSeedCertificate.exponent_valuation_eq_zero hcomp hseed]
    decide

end Erdos1052.HargraveH2Bridge

end H2Bridge

theorem OMA.rootSolution_Erdos1052_R4H1R1H2 : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R1.H2 :=
  Erdos1052.HargraveH2Bridge.h2_of_large_prime_cases (fun hn hK hz => ThmC.z_cases hn hK hz)

-- Step proof (proverF2r for @YevhenDiachenko0): r | 2^a+1 gives ord_r(2) | 2a, so the copied bound on the q-part of a bounds it.
namespace F2rE1052

/-- A prime divisor r of 2^a+1 has 2^(2a) = 1 mod r, so the q-part of the order of 2
is at most the q-part of a (q odd). -/
theorem ord_bound {q a r E : ℕ} (hq2 : q ≠ 2) (ha : 4 ≤ a)
    (hra : r ∣ 2 ^ a + 1) (hE : a.factorization q ≤ E) :
    (orderOf (2 : ZMod r)).factorization q ≤ E := by
  have hpow : (2 : ZMod r) ^ (2 * a) = 1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hra
    push_cast at h0
    have h1 : (2 : ZMod r) ^ a = -1 := eq_neg_of_add_eq_zero_left h0
    rw [pow_mul', h1]
    norm_num
  have hdvd : orderOf (2 : ZMod r) ∣ 2 * a := orderOf_dvd_of_pow_eq_one hpow
  have h2a : 2 * a ≠ 0 := by omega
  have hord : orderOf (2 : ZMod r) ≠ 0 := ne_zero_of_dvd_ne_zero h2a hdvd
  have hle := (Nat.factorization_le_iff_dvd hord h2a).mpr hdvd q
  have hmul : (2 * a).factorization q = a.factorization q := by
    rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hq2), zero_add]
  omega

end F2rE1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R1_H2_R1.H1 := by
  intro q
  obtain ⟨E, hE⟩ := OMA.rootSolution_Erdos1052_R4H1R1H2 q
  refine ⟨E, fun n hn => ?_⟩
  intro S R a k hS hR ha hq hq2 hk hqa hsq hrS hsum _ _ r _ s _ hra _ _ _ _ _
  exact F2rE1052.ord_bound hq2 ha hra (hE n hn hS hR ha hq hq2 hk hqa hsq hrS hsum)
