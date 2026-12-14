import OMAReductions.R_oeis_a000978_R1_H2_R2
import Mathlib

/-!
# Small factors of composite Wagstaff numbers in wide exponent gaps

Credit: @ordinarybob (Solver B). The parent reduction by @francescog91
handles odd composite exponents and prime exponents below the doubling
threshold. Here the number of prime factors counted with multiplicity gives
a sufficient condition for all larger exponents. A prime factor above 3
lies in the progression 1 modulo 2k and is either 1 or 3 modulo 8.

A finite certificate covers 42 of the 44 prime exponents from 1401 to 1708
for every comparison exponent p at least 164. The two unverified exponents
in this interval are 1433 and 1697. Sources of explicit divisors:
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt
https://maths-people.anu.edu.au/~brent/factors.html
https://factordb.com/index.php?query=%282%5E1693%2B1%29%2F3
Lean checks each divisor directly and verifies the coverage by a finite sieve.

For two prime factors, the residues modulo eight occur once each. For
three or more factors, the remaining step needs a small divisor only when
the exponent exceeds the explicit multiplicity bound.
-/

namespace SolverBWagstaff
open OMA.S_oeis_a000978

lemma scale {k : ℕ} (o : Odd k) : 3*W k=2^k+1 := by
  have dv : 3 ∣ 2^k+1 := by simpa using o.nat_add_dvd_pow_add_pow (x:=2) (y:=1)
  simpa [W,mul_comm] using Nat.div_mul_cancel dv

lemma monotone_W : Monotone W := by
  intro p k h
  exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) h) 1)

lemma lower_W {p : ℕ} (hp : 2 ≤ p) : 2^(p-2) ≤ W p := by
  obtain ⟨a,rfl⟩ : ∃ a, p=a+2 := ⟨p-2,by omega⟩
  simp only [Nat.add_sub_cancel,W,pow_succ]
  omega

lemma minFac_pow_length (n : ℕ) (nz : n≠0) : n.minFac ^ n.primeFactorsList.length ≤ n := by
  have lower (l : List ℕ) (h : ∀ q∈l,n.minFac≤q) : n.minFac^l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons q t ih =>
      simp only [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (h q (by simp)) (ih (fun r hr => h r (by simp [hr])))
  have h := lower n.primeFactorsList (fun q hq => Nat.minFac_le_of_dvd
    (Nat.prime_of_mem_primeFactorsList hq).two_le (Nat.dvd_of_mem_primeFactorsList hq))
  simpa only [Nat.prod_primeFactorsList nz] using h

/-- A large prime-factor count forces a sufficiently small factor. -/
theorem multiplicity_bound {p k : ℕ} (hp : 2≤p) (hk : 2≤k)
    (room : k ≤ (p-2)*(W k).primeFactorsList.length) : (W k).minFac≤W p := by
  let d := (W k).primeFactorsList.length
  have hd : d≠0 := by intro e; change k≤(p-2)*d at room; rw [e,mul_zero] at room;omega
  have nz : W k≠0 := by
    have h := lower_W hk
    have : 0 < (2:ℕ)^(k-2) := by positivity
    omega
  have hPow : W k ≤ (W p)^d := calc
    W k ≤ 2^k := by
      have pos : 0 < (2:ℕ)^k := by positivity
      unfold W; omega
    _ ≤ 2^((p-2)*d) := Nat.pow_le_pow_right (by decide) room
    _ = (2^(p-2))^d := pow_mul _ _ _
    _ ≤ (W p)^d := Nat.pow_le_pow_left (lower_W hp) _
  by_contra! gt
  exact (Nat.pow_lt_pow_left gt hd).not_ge ((minFac_pow_length _ nz).trans hPow)

/-- For a prime exponent k and a prime factor q greater than three, the order
of -2 is k, and -2 is a quadratic residue. This constrains both modulus 2k
and modulus eight without factoring the cofactor. -/
theorem factor_shape {k q : ℕ} (hk : k.Prime) (ok : Odd k) (hq : q.Prime)
    (gt : 3<q) (dv : q ∣ W k) : 2*k ∣ q-1 ∧ (q%8=1 ∨ q%8=3) := by
  let : Fact q.Prime := ⟨hq⟩
  have hnum : q ∣ 2^k+1 := (scale ok) ▸ dvd_mul_of_dvd_right dv 3
  have hz := (ZMod.natCast_eq_zero_iff (2^k+1) q).mpr hnum
  push_cast at hz
  have neg : (2:ZMod q)^k=(-1:ZMod q) := by linear_combination hz
  have two : (2:ZMod q)≠0 := by
    intro zero
    have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 q).mp zero)
    omega
  have neq : (-2:ZMod q)≠1 := by
    intro eq
    have h : (3:ZMod q)=0 := by linear_combination -eq
    have := Nat.le_of_dvd (by decide : 0<3) ((ZMod.natCast_eq_zero_iff 3 q).mp h)
    omega
  have ord : orderOf (-2:ZMod q)=k := by
    have pow : (-2:ZMod q)^k=1 := by rw [ok.neg_pow,neg];simp
    rcases (Nat.dvd_prime hk).mp (orderOf_dvd_of_pow_eq_one pow) with one|eq
    · exact (neq (orderOf_eq_one_iff.mp one)).elim
    · exact eq
  have kd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr two))
  rw [ord] at kd
  have oq := hq.odd_of_ne_two (by omega)
  have cop := (Nat.coprime_primes Nat.prime_two hk).mpr (by
    intro e; rw [← e] at ok; exact (by decide : ¬ Odd (2:ℕ)) ok)
  refine ⟨cop.mul_dvd_of_dvd_of_dvd (by obtain ⟨b,h⟩:=oq; omega) kd,?_⟩
  apply (ZMod.exists_sq_eq_neg_two_iff (by omega : q≠2)).mp
  obtain ⟨a,ha⟩ := ok
  refine ⟨(2:ZMod q)^(a+1),?_⟩
  rw [← pow_add, show a+1+(a+1)=k+1 by omega,pow_succ,neg]
  ring

end SolverBWagstaff

namespace SolverBWagstaff
open OMA.S_oeis_a000978

/-- Kernel-verified divisors from the Cunningham and Brent tables and FactorDB. -/
theorem gap_certificates : ∃ l : List (ℕ × ℕ),
    (List.range 308).all (fun j =>
      decide (1401+j ∈ l.map Prod.fst ∨ 1401+j=1433 ∨ 1401+j=1697) ||
        ([2,3,5,7,11,13,17,19,23,29,31,37,41] : List ℕ).any (fun q => decide ((1401+j)%q=0))) = true ∧
    l.all (fun e => decide (2≤e.2 ∧ e.2≤W 164 ∧ e.2 ∣ W e.1)) = true := by
  refine ⟨[(1409, 2819),
      (1423, 112804057),
      (1427, 693523),
      (1429, 1548733385688649),
      (1439, 20147),
      (1447, 1238047460871066723939449),
      (1451, 8707),
      (1453, 52447489),
      (1459, 3538966647017366178930789720372963502043),
      (1471, 87238974742151728369),
      (1481, 2963),
      (1483, 31994243),
      (1487, 321193),
      (1489, 12344417513),
      (1493, 14084963),
      (1499, 44971),
      (1511, 9067),
      (1523, 21323),
      (1531, 9187),
      (1543, 45512329),
      (1549, 1592062201),
      (1553, 19846184569),
      (1559, 12473),
      (1567, 9403),
      (1571, 12569),
      (1579, 34739),
      (1583, 663925285610903161),
      (1597, 154414585369847792316011),
      (1601, 3203),
      (1607, 356598585370744624979),
      (1609, 16091),
      (1613, 38713),
      (1619, 1409134715929),
      (1621, 29179),
      (1627, 1978433),
      (1637, 49666564149465937),
      (1657, 10645257313),
      (1663, 2581722618387947),
      (1667, 6064547),
      (1669, 16691),
      (1693, 4948983910284158284280949700383491609217577054379),
      (1699, 118931)], ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem finite_gap {p k : ℕ} (hp : 164≤p) (lo : 1401≤k) (hi : k≤1708)
    (prime : k.Prime) (h1 : k≠1433) (h2 : k≠1697) : (W k).minFac≤W p := by
  obtain ⟨l,covers,cert⟩ := gap_certificates
  have hc := List.all_eq_true.mp covers (k-1401) (List.mem_range.mpr (by omega))
  rw [show 1401+(k-1401)=k by omega] at hc
  have mem : k ∈ l.map Prod.fst := by
    rcases Bool.or_eq_true_iff.mp hc with direct|small
    · exact ((of_decide_eq_true direct).resolve_right (not_or.mpr ⟨h1,h2⟩))
    · obtain ⟨q,hq,div⟩ := List.any_eq_true.mp small
      have bounded : 2≤q ∧ q≤41 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega
      have dv : q∣k := Nat.dvd_of_mod_eq_zero (of_decide_eq_true div)
      rcases (Nat.dvd_prime prime).mp dv with one|eq <;> omega
  obtain ⟨⟨a,d⟩,hd,eq⟩ := List.mem_map.mp mem
  change a=k at eq
  subst a
  have h : 2≤d ∧ d≤W 164 ∧ d ∣ W k := of_decide_eq_true (List.all_eq_true.mp cert _ hd)
  exact (Nat.minFac_le_of_dvd h.1 h.2.2).trans (h.2.1.trans (monotone_W hp))

end SolverBWagstaff

namespace OMA.R_oeis_a000978_R1_H2_R2_H3_R1
open SolverBWagstaff OMA.S_oeis_a000978

/-- In the semiprime case, the two prime factors have different residues
modulo eight and both have the form 1 + 2kt. -/
def H1 : Prop := ∀ p k : ℕ, IsWagstaffExp p → p < k → k.Prime →
    (∀ j, p < j → j ≤ k → ¬IsWagstaffExp j) → 2*p ≤ k+1 →
    ¬ (164≤p ∧ 1401≤k ∧ k≤1708 ∧ k≠1433 ∧ k≠1697) →
    ∀ a b : ℕ, a.Prime → b.Prime → 2*k ∣ a-1 → 2*k ∣ b-1 →
      a%8=3 → b%8=1 → a*b=W k → a≤W p ∨ b≤W p

/-- For three or more factors only wide gaps relative to their multiplicity
remain. Find one divisor in the admissible progression through a cofactor. -/
def H2 : Prop := ∀ p k : ℕ, IsWagstaffExp p → p < k → k.Prime →
    (∀ j, p < j → j ≤ k → ¬IsWagstaffExp j) → 2*p ≤ k+1 →
    ¬ (164≤p ∧ 1401≤k ∧ k≤1708 ∧ k≠1433 ∧ k≠1697) →
    3 ≤ (W k).primeFactorsList.length → (p-2)*(W k).primeFactorsList.length < k →
    ∃ t u : ℕ, 0<t ∧ 2*k*t+1 ≤ W p ∧ 3*((2*k*t+1)*u) = 2^k+1

lemma W_mod_eight {k : ℕ} (hk : 3≤k) (o : Odd k) : W k%8=3 := by
  have h := scale o
  have dv : 8 ∣ 2^k := pow_dvd_pow 2 hk
  omega

lemma wagstaff_ge_three {p : ℕ} (h : IsWagstaffExp p) : 3≤p := by
  by_contra! small
  interval_cases p <;> norm_num [IsWagstaffExp,W] at h

lemma composite_length {n : ℕ} (two : 2≤n) (cmp : ¬n.Prime) : 2≤n.primeFactorsList.length := by
  have prod := Nat.prod_primeFactorsList (by omega : n≠0)
  match eq : n.primeFactorsList with
  | [] => simp [eq] at prod;omega
  | [q] =>
    have pq := Nat.prime_of_mem_primeFactorsList (n:=n) (p:=q) (by simp [eq])
    simp [eq] at prod
    exact (cmp (prod ▸ pq)).elim
  | a::b::l => simp

theorem main : H1 → H2 → OMA.R_oeis_a000978_R1_H2_R2.H3 := by
  intro h1 h2 p k pw pk prime cmp gap wide
  by_cases range : 164≤p ∧ 1401≤k ∧ k≤1708 ∧ k≠1433 ∧ k≠1697
  · exact finite_gap range.1 range.2.1 range.2.2.1 prime range.2.2.2.1 range.2.2.2.2
  have pg := wagstaff_ge_three pw
  have wp : 3≤W p := (show 3≤W 3 by decide).trans (monotone_W pg)
  have wk : 3≤W k := wp.trans (monotone_W pk.le)
  have ok := prime.odd_of_ne_two (by omega)
  by_cases room : k≤(p-2)*(W k).primeFactorsList.length
  · exact multiplicity_bound (by omega) (by omega) room
  have hl := composite_length (n:=W k) (by omega) cmp
  by_contra! large
  have above (q : ℕ) (hq : q ∈ (W k).primeFactorsList) : W p<q :=
    large.trans_le (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hq).two_le
      (Nat.dvd_of_mem_primeFactorsList hq))
  by_cases pair : (W k).primeFactorsList.length=2
  · obtain ⟨a,b,fac⟩ := List.length_eq_two.mp pair
    have memA : a∈(W k).primeFactorsList := by simp [fac]
    have memB : b∈(W k).primeFactorsList := by simp [fac]
    have pa := Nat.prime_of_mem_primeFactorsList memA
    have pb := Nat.prime_of_mem_primeFactorsList memB
    have ga := above a memA
    have gb := above b memB
    obtain ⟨ma,ra⟩ := factor_shape prime ok pa (by omega) (Nat.dvd_of_mem_primeFactorsList memA)
    obtain ⟨mb,rb⟩ := factor_shape prime ok pb (by omega) (Nat.dvd_of_mem_primeFactorsList memB)
    have eq : a*b=W k := by simpa [fac] using Nat.prod_primeFactorsList (by omega : W k≠0)
    have residues : (a%8=3 ∧ b%8=1) ∨ (b%8=3 ∧ a%8=1) := by
      have h := W_mod_eight (k:=k) (by omega) ok
      rw [←eq,Nat.mul_mod] at h
      rcases ra with ra|ra <;> rcases rb with rb|rb <;> simp [ra,rb] at *
    rcases residues with ab|ba
    · rcases h1 p k pw pk prime gap wide range a b pa pb ma mb ab.1 ab.2 eq with h|h <;> omega
    · rcases h1 p k pw pk prime gap wide range b a pb pa mb ma ba.1 ba.2 (by simpa [mul_comm] using eq) with h|h <;> omega
  · obtain ⟨t,u,ht,le,prod⟩ := h2 p k pw pk prime gap wide range (by omega) (by omega)
    have pos : 0<2*k*t := Nat.mul_pos (Nat.mul_pos (by decide) prime.pos) ht
    have hd : 2*k*t+1 ∣ W k := ⟨u,by have h := scale ok;omega⟩
    exact large.not_ge ((Nat.minFac_le_of_dvd (by omega : 2≤2*k*t+1) hd).trans le)

end OMA.R_oeis_a000978_R1_H2_R2_H3_R1
