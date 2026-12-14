import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Prime.Factorial

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H3.R1.H1 for descendant step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H3.R1.H1.R1.H2.R1.H1.

/-! Uniform bound for the direct half-orders 1920 and 896 in Erdős 1052. -/

/-!
The half-order obstructions, the nine forced seed primes, and the bounds
on the repeated support are due to in #60860. The proofs and
their primality certificates below are reproduced from the signed commit
9ab66e63c27bb9eea4415ae8d898bc3c8de4411c. Prime candidates in that
work came from FactorDB and the certificates are checked in Lean.

The final theorem applies these results directly to the disjunction in
the registered #51509 H1. It only uses lemmas about the original target.
-/

namespace Draconna51509

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private theorem simple_factorization {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (hnot : q ∉ S) :
    n.factorization q = 1 := by
  have hp := hq.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ n.factorization q :=
    fun h => hnot ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

private theorem no_repeated_small_supplier {n b q c : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ p ∈ S, 128 ≤ p) (hb : b.Prime) (hb2 : b ≠ 2) (hbd : b ∣ n) (hbmin : b < 128)
    (hq : q.Prime) (hqd : q ∣ n) (hqb : q ≠ b)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcmin : c < 128)
    (hsrc : c ∣ b + 1) (hdup : c ∣ q ^ n.factorization q + 1) : False := by
  let f := fun x : ℕ => 1 + x ^ n.factorization x
  have hbout : b ∉ S := fun hh => (not_le_of_gt hbmin) (hmin _ hh)
  have he := simple_factorization hn.2.ne' hS hb hb2 hbd hbout
  have hbmem := Nat.mem_primeFactors.mpr ⟨hb, hbd, hn.2.ne'⟩
  have hqmem := Finset.mem_erase.mpr ⟨hqb, Nat.mem_primeFactors.mpr ⟨hq, hqd, hn.2.ne'⟩⟩
  have hfirst : c ∣ f b := by simpa [f, he, add_comm] using hsrc
  have hsecond : c ∣ ∏ x ∈ n.primeFactors.erase b, f x :=
    (by simpa only [f, add_comm] using hdup : c ∣ f q).trans (Finset.dvd_prod_of_mem f hqmem)
  have hsq : c ^ 2 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase n.primeFactors f hbmem]
    simpa [pow_two] using mul_dvd_mul hfirst hsecond
  have hcop : (c ^ 2).Coprime 2 :=
    (hc.coprime_iff_not_dvd.mpr
      (fun h => hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h))).pow_left 2
  have hcn : c ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hsq
  exact (not_le_of_gt hcmin) (hmin _ ((hS c).mpr ⟨hc, hc2, hcn⟩))

private theorem seed_two_dvd {n : ℕ} (ha : 0 < padicValNat 2 n) : 2 ∣ n := by
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_def n Nat.prime_two]
  exact ha.ne'

private theorem member_after_excluding_simple {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (hno : n.factorization q ≠ 1) : q ∈ S := by
  by_contra h
  exact hno (simple_factorization hn hS hq hq2 hd h)

theorem charge_repeats {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hmin : ∀ q ∈ S, 128 ≤ q) (h5 : 5 ∣ n) (hp : p.Prime)
    (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpn : p ∣ n) (hpc : p % 3 = 2) : p ∈ S := by
  by_contra hpout
  have h5out : 5 ∉ S := fun h => (by decide : ¬128 ≤ (5 : ℕ)) (hmin 5 h)
  have h5e := simple_factorization hn.2.ne' hS (by norm_num : Nat.Prime 5)
    (by decide) h5 h5out
  have hpe := simple_factorization hn.2.ne' hS hp hp2 hpn hpout
  have h5prime : Nat.Prime 5 := by norm_num
  have h5mem := Nat.mem_primeFactors.mpr ⟨h5prime, h5, hn.2.ne'⟩
  have hpmem := Finset.mem_erase.mpr ⟨hp5, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩⟩
  let f := fun q : ℕ => 1 + q^n.factorization q
  have h5src : 3 ∣ f 5 := by simp only [f, h5e, pow_one]; decide
  have hpsrc : 3 ∣ f p := by
    simp only [f, hpe, pow_one]
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hd : 3 ∣ ∏ q ∈ n.primeFactors.erase 5, f q :=
    hpsrc.trans (Finset.dvd_prod_of_mem f hpmem)
  have hrep : 3^2 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase n.primeFactors f h5mem]
    simpa [pow_two] using mul_dvd_mul h5src hd
  have h3 := (by decide : (3^2 : ℕ).Coprime 2).dvd_of_dvd_mul_left hrep
  exact (by decide : ¬128 ≤ (3 : ℕ)) (hmin 3 ((hS 3).mpr ⟨by norm_num, by decide, h3⟩))

private def bitsOf (e width : ℕ) : List Bool :=
  (List.range width).reverse.map (fun j => e.testBit j)

private def modCheck (p g e width : ℕ) : ℕ :=
  (bitsOf e width).foldl
    (fun x bit => if bit then (x * x % p) * (g % p) % p else x * x % p) 1

private theorem check_power_one {p g e : ℕ} (width : ℕ)
    (he : (bitsOf e width).foldl (fun x bit => if bit then 2*x+1 else 2*x) 0 = e)
    (hr : modCheck p g e width = 1) : (g : ZMod p)^e = 1 := by
  simpa using zmod_pow_chunk (p := p) (a := g) (e1 := 0) (r1 := 1)
    (bitsOf e width) (by simp) he hr

private theorem check_power_ne_one {p g e : ℕ} (width : ℕ) {r : ℕ}
    (he : (bitsOf e width).foldl (fun x bit => if bit then 2*x+1 else 2*x) 0 = e)
    (hr : modCheck p g e width = r) (hn : r % p ≠ 1 % p) : (g : ZMod p)^e ≠ 1 := by
  rw [zmod_pow_chunk (p := p) (a := g) (e1 := 0) (r1 := 1)
    (bitsOf e width) (by simp) he hr]
  exact zmod_ne_one hn

private def Repeats (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n

private def SmallAllowed (n : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783

private def weight (S : Finset ℕ) (p : ℕ) : ℚ :=
  ((p : ℚ)+1) / ((p : ℚ)-2-(S.card : ℚ))

private theorem weight_den {S : Finset ℕ} {p : ℕ} (hp : S.card+3 ≤ p) :
    0 < (p : ℚ)-2-(S.card : ℚ) := by
  have h : (S.card : ℚ)+3 ≤ p := by exact_mod_cast hp
  linarith

private theorem one_le_weight {S : Finset ℕ} {p : ℕ} (hp : S.card+3 ≤ p) : 1 ≤ weight S p :=
  (le_div_iff₀ (weight_den hp)).mpr (by linarith [Nat.cast_nonneg (α := ℚ) S.card])

private theorem weight_num_bound {S : Finset ℕ} (hdom : ∀ p ∈ S, S.card+3 ≤ p)
    (hcap : ∏ p ∈ S, weight S p ≤ 2101 / 2097) {p : ℕ} (hp : p ∈ S) :
      (p : ℚ)+1 ≤ (2101/2097) * ((p : ℚ)-2-(S.card : ℚ)) := by
  apply (div_le_iff₀ (weight_den (hdom p hp))).mp
  calc
    weight S p ≤ ∏ q ∈ S, weight S q := by
      rw [← Finset.mul_prod_erase S (weight S) hp]
      exact le_mul_of_one_le_right (zero_le_one.trans (one_le_weight (hdom p hp)))
        (Finset.one_le_prod fun q hq => one_le_weight (hdom q (Finset.mem_of_mem_erase hq)))
    _ ≤ _ := hcap

theorem seed_member {n d p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) (hres : padicValNat 2 n % (2*d) = d)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2^d+1) : p ∣ n := by
  apply component_dvd hn Nat.prime_two (seed_two_dvd ha) hp hp2
  rw [Nat.factorization_def n Nat.prime_two]
  exact lift_odd_dvd hres hd

private theorem next_prime {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (he : n.factorization p = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p+1) : q ∣ n := by
  exact component_dvd hn hp hpn hq hq2 (by simpa [he] using hd)

theorem repeat_from_forbidden {n p q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : Repeats n S)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p+1) (hban : ¬q ∣ n) : p ∈ S := by
  refine member_after_excluding_simple hn.2.ne' hS hp hp2 hpn ?_
  intro he
  exact hban (next_prime hn hp hpn he hq hq2 hd)

private theorem card_add_two {S T : Finset ℕ} {k : ℕ} (hsub : T ⊆ S) (hT : T.card = k)
    {u v : ℕ} (hu : u ∈ S) (hv : v ∈ S) (huT : u ∉ T) (hvT : v ∉ T) (hne : u ≠ v) :
    k+2 ≤ S.card := by
  have hd : u ∉ insert v T := by simp [hne, huT]
  have hcard := Finset.card_le_card (Finset.insert_subset hu (Finset.insert_subset hv hsub))
  rwa [Finset.card_insert_of_notMem hd, Finset.card_insert_of_notMem hvT, hT] at hcard

theorem subset_weight {S T : Finset ℕ} {k : ℕ} (hsub : T ⊆ S) (hk : k ≤ S.card)
    (hdom : ∀ p ∈ S, S.card+3 ≤ p) (hcap : ∏ p ∈ S, weight S p ≤ 2101 / 2097) :
    ∏ p ∈ T, ((p : ℚ)+1)/((p : ℚ)-2-(k : ℚ)) ≤ 2101 / 2097 := by
  have hK : (k : ℚ) ≤ S.card := by exact_mod_cast hk
  calc
    _ ≤ ∏ p ∈ T, weight S p := by
      apply Finset.prod_le_prod
      · intro p hp
        have hpos := weight_den (hdom p (hsub hp))
        exact div_nonneg (by positivity) (by linarith)
      · intro p hp
        exact div_le_div_of_nonneg_left (by positivity) (weight_den (hdom p (hsub hp))) (by linarith)
    _ ≤ ∏ p ∈ S, weight S p := Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun p hp => zero_le_one.trans (one_le_weight (hdom p (hsub hp))))
      (fun p hp _ => one_le_weight (hdom p hp))
    _ ≤ _ := hcap

private def powerWidth (e : ℕ) : ℕ := e.log2 + 1

private abbrev represents (e : ℕ) : Prop :=
  (bitsOf e (powerWidth e)).foldl (fun x bit => if bit then 2*x+1 else 2*x) 0 = e

private theorem lucas_table (n g : ℕ) (rows : List (ℕ × ℕ))
    (hfull : represents (n-1) ∧ modCheck n g (n-1) (powerWidth (n-1)) = 1)
    (hfac : (rows.map (fun r => r.1 ^ r.2)).prod = n-1)
    (hrows : ∀ r ∈ rows,
      let e := (n-1)/r.1
      represents e ∧ modCheck n g e (powerWidth e) % n ≠ 1 % n)
    (hprime : ∀ q ∈ rows.map Prod.fst, q.Prime) : n.Prime := by
  apply lucas_primality n (g : ZMod n)
  · exact check_power_one (powerWidth (n-1)) hfull.1 hfull.2
  · intro p hp hd
    rw [←hfac] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    obtain ⟨⟨q,k⟩,hq,rfl⟩ := List.mem_map.mp hx
    have hqPrime := hprime q (List.mem_map.mpr ⟨(q,k),hq,rfl⟩)
    have he := (Nat.prime_dvd_prime_iff_eq hp hqPrime).mp (hp.dvd_of_dvd_pow hpx)
    subst p
    have htest := hrows (q,k) hq
    exact check_power_ne_one (powerWidth ((n-1)/q)) htest.1 rfl htest.2

private theorem prime_23569921 : Nat.Prime 23569921 := by
  refine lucas_table 23569921 13 [(2,9), (3,3), (5,1), (11,1), (31,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_52937 : Nat.Prime 52937 := by norm_num

private theorem prime_85329633085441 : Nat.Prime 85329633085441 := by
  refine lucas_table 85329633085441 14 [(2,11), (3,1), (5,1), (137,1), (383,1), (52937,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_52937

private theorem prime_52673 : Nat.Prime 52673 := by norm_num

private theorem prime_1896229 : Nat.Prime 1896229 := by norm_num

private theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine lucas_table 18533742247 6 [(2,1), (3,3), (181,1), (1896229,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1896229

private theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine lucas_table 116503103764643 2 [(2,1), (7,1), (449,1), (18533742247,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_18533742247

private theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  refine lucas_table 59649589127497217 3 [(2,9), (116503103764643,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_116503103764643

private theorem prime_4909 : Nat.Prime 4909 := by norm_num

private theorem prime_14083481 : Nat.Prime 14083481 := by
  refine lucas_table 14083481 3 [(2,3), (5,1), (17,1), (139,1), (149,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8192 in
private theorem prime_3288416281349499632641 : Nat.Prime 3288416281349499632641 := by
  refine lucas_table 3288416281349499632641 19 [(2,10), (3,1), (5,1), (7,1), (11,1), (37,1), (71,1), (223,1), (337,1), (14083481,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_14083481

private theorem prime_3229 : Nat.Prime 3229 := by norm_num

private theorem prime_71821 : Nat.Prime 71821 := by norm_num

private theorem prime_675979253 : Nat.Prime 675979253 := by
  refine lucas_table 675979253 3 [(2,2), (13,1), (181,1), (71821,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_71821

private theorem prime_55042286654779 : Nat.Prime 55042286654779 := by
  refine lucas_table 55042286654779 7 [(2,1), (3,1), (41,1), (331,1), (675979253,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_675979253

set_option maxRecDepth 8192 in
private theorem prime_945929930653739550435841 : Nat.Prime 945929930653739550435841 := by
  refine lucas_table 945929930653739550435841 19 [(2,9), (3,3), (5,1), (7,1), (11,1), (3229,1), (55042286654779,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3229
  · exact prime_55042286654779

private theorem prime_6961 : Nat.Prime 6961 := by norm_num

private theorem prime_3812929517 : Nat.Prime 3812929517 := by
  refine lucas_table 3812929517 2 [(2,2), (11,1), (59,1), (211,1), (6961,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6961

private theorem prime_897601 : Nat.Prime 897601 := by norm_num

private theorem prime_15140717 : Nat.Prime 15140717 := by
  refine lucas_table 15140717 2 [(2,2), (23,1), (199,1), (827,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3391520609 : Nat.Prime 3391520609 := by
  refine lucas_table 3391520609 3 [(2,5), (7,1), (15140717,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_15140717

private theorem prime_6088464580318019 : Nat.Prime 6088464580318019 := by
  refine lucas_table 6088464580318019 2 [(2,1), (897601,1), (3391520609,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · exact prime_897601
  · exact prime_3391520609

set_option maxRecDepth 8192 in
private theorem prime_17242531691460629809 : Nat.Prime 17242531691460629809 := by
  refine lucas_table 17242531691460629809 7 [(2,4), (3,1), (59,1), (6088464580318019,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6088464580318019

set_option maxRecDepth 8192 in
private theorem prime_1614314787081310005237817 : Nat.Prime 1614314787081310005237817 := by
  refine lucas_table 1614314787081310005237817 7 [(2,3), (3,1), (47,1), (83,1), (17242531691460629809,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_17242531691460629809

set_option maxRecDepth 8192 in
private theorem prime_349621839326921795694385454593 : Nat.Prime 349621839326921795694385454593 := by
  refine lucas_table 349621839326921795694385454593 5 [(2,9), (3,2), (47,1), (1614314787081310005237817,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1614314787081310005237817

private theorem prime_1019 : Nat.Prime 1019 := by norm_num

private theorem prime_1931 : Nat.Prime 1931 := by norm_num

private theorem prime_34759 : Nat.Prime 34759 := by norm_num

private theorem prime_3323 : Nat.Prime 3323 := by norm_num

private theorem prime_2312809 : Nat.Prime 2312809 := by norm_num

private theorem prime_1035435153039281 : Nat.Prime 1035435153039281 := by
  refine lucas_table 1035435153039281 3 [(2,4), (5,1), (7,1), (23,1), (34759,1), (2312809,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_34759
  · exact prime_2312809

set_option maxRecDepth 8192 in
private theorem prime_44314553679775148239 : Nat.Prime 44314553679775148239 := by
  refine lucas_table 44314553679775148239 3 [(2,1), (3,1), (7,1), (1019,1), (1035435153039281,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1019
  · exact prime_1035435153039281

set_option maxRecDepth 8192 in
private theorem prime_256315378483819457414377 : Nat.Prime 256315378483819457414377 := by
  refine lucas_table 256315378483819457414377 5 [(2,3), (3,1), (241,1), (44314553679775148239,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_44314553679775148239

set_option maxRecDepth 8192 in
private theorem prime_7771646317471635593256655841281 : Nat.Prime 7771646317471635593256655841281 := by
  refine lucas_table 7771646317471635593256655841281 13 [(2,11), (3,2), (5,1), (7,1), (47,1), (256315378483819457414377,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_256315378483819457414377

private theorem prime_2683 : Nat.Prime 2683 := by norm_num

private theorem prime_127951 : Nat.Prime 127951 := by norm_num

private theorem prime_1823 : Nat.Prime 1823 := by norm_num

private theorem prime_473981 : Nat.Prime 473981 := by norm_num

private theorem prime_18193902879301 : Nat.Prime 18193902879301 := by
  refine lucas_table 18193902879301 2 [(2,2), (3,1), (5,2), (127951,1), (473981,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_127951
  · exact prime_473981

private theorem prime_4481 : Nat.Prime 4481 := by norm_num

private theorem prime_8963 : Nat.Prime 8963 := by norm_num

private theorem prime_9907 : Nat.Prime 9907 := by norm_num

private theorem prime_22909481779 : Nat.Prime 22909481779 := by
  refine lucas_table 22909481779 2 [(2,1), (3,1), (43,1), (8963,1), (9907,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_8963
  · exact prime_9907

private theorem prime_599266224375083 : Nat.Prime 599266224375083 := by
  refine lucas_table 599266224375083 2 [(2,1), (11,1), (29,1), (41,1), (22909481779,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_22909481779

private theorem prime_125845907118767431 : Nat.Prime 125845907118767431 := by
  refine lucas_table 125845907118767431 3 [(2,1), (3,1), (5,1), (7,1), (599266224375083,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_599266224375083

set_option maxRecDepth 8192 in
private theorem prime_50371820661280557468591822606083 : Nat.Prime 50371820661280557468591822606083 := by
  refine lucas_table 50371820661280557468591822606083 2 [(2,1), (11,1), (18193902879301,1), (125845907118767431,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_18193902879301
  · exact prime_125845907118767431

set_option maxRecDepth 8192 in
private theorem prime_5189667641633884250428103426001434457601 : Nat.Prime 5189667641633884250428103426001434457601 := by
  refine lucas_table 5189667641633884250428103426001434457601 11 [(2,9), (3,1), (5,2), (2683,1), (50371820661280557468591822606083,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2683
  · exact prime_50371820661280557468591822606083

private theorem prime_1847 : Nat.Prime 1847 := by norm_num

private theorem prime_55411 : Nat.Prime 55411 := by norm_num

private theorem prime_914941 : Nat.Prime 914941 := by norm_num

private theorem prime_21139 : Nat.Prime 21139 := by norm_num

private theorem prime_4500779702563 : Nat.Prime 4500779702563 := by
  refine lucas_table 4500779702563 2 [(2,1), (3,2), (11,1), (13,1), (181,1), (457,1), (21139,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_21139

private theorem prime_6163 : Nat.Prime 6163 := by norm_num

private theorem prime_7219 : Nat.Prime 7219 := by norm_num

private theorem prime_35474167 : Nat.Prime 35474167 := by
  refine lucas_table 35474167 3 [(2,1), (3,3), (7,1), (13,1), (7219,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_7219

private theorem prime_141896669 : Nat.Prime 141896669 := by
  refine lucas_table 141896669 2 [(2,2), (35474167,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_35474167

set_option maxRecDepth 8192 in
private theorem prime_3592994388016967449 : Nat.Prime 3592994388016967449 := by
  refine lucas_table 3592994388016967449 7 [(2,3), (3,1), (193,1), (887,1), (6163,1), (141896669,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6163
  · exact prime_141896669

set_option maxRecDepth 8192 in
private theorem prime_331192380488114152600457428497953408512758882817 : Nat.Prime 331192380488114152600457428497953408512758882817 := by
  refine lucas_table 331192380488114152600457428497953408512758882817 5 [(2,9), (3,1), (263,1), (55411,1), (914941,1), (4500779702563,1), (3592994388016967449,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_55411
  · exact prime_914941
  · exact prime_4500779702563
  · exact prime_3592994388016967449

private theorem prime_2161 : Nat.Prime 2161 := by norm_num

private theorem prime_60509 : Nat.Prime 60509 := by norm_num

private theorem prime_726109 : Nat.Prime 726109 := by norm_num

private theorem prime_495206339 : Nat.Prime 495206339 := by
  refine lucas_table 495206339 2 [(2,1), (11,1), (31,1), (726109,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_726109

private theorem prime_3121 : Nat.Prime 3121 := by norm_num

private theorem prime_7691 : Nat.Prime 7691 := by norm_num

private theorem prime_15383 : Nat.Prime 15383 := by norm_num

private theorem prime_949131101 : Nat.Prime 949131101 := by
  refine lucas_table 949131101 2 [(2,2), (5,2), (617,1), (15383,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_15383

private theorem prime_884977 : Nat.Prime 884977 := by norm_num

private theorem prime_8761272301 : Nat.Prime 8761272301 := by
  refine lucas_table 8761272301 7 [(2,2), (3,2), (5,2), (11,1), (884977,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_884977

set_option maxRecDepth 8192 in
private theorem prime_66524768201671467209 : Nat.Prime 66524768201671467209 := by
  refine lucas_table 66524768201671467209 3 [(2,3), (949131101,1), (8761272301,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · exact prime_949131101
  · exact prime_8761272301

private theorem prime_119311 : Nat.Prime 119311 := by norm_num

private theorem prime_1229 : Nat.Prime 1229 := by norm_num

private theorem prime_2459 : Nat.Prime 2459 := by norm_num

private theorem prime_439492153 : Nat.Prime 439492153 := by
  refine lucas_table 439492153 10 [(2,3), (3,1), (11,1), (677,1), (2459,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2459

private theorem prime_2273 : Nat.Prime 2273 := by norm_num

private theorem prime_1691113 : Nat.Prime 1691113 := by norm_num

private theorem prime_27852631111 : Nat.Prime 27852631111 := by
  refine lucas_table 27852631111 7 [(2,1), (3,3), (5,1), (61,1), (1691113,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1691113

private theorem prime_14783 : Nat.Prime 14783 := by norm_num

private theorem prime_6652351 : Nat.Prime 6652351 := by norm_num

private theorem prime_361329096917 : Nat.Prime 361329096917 := by
  refine lucas_table 361329096917 2 [(2,2), (37,1), (367,1), (6652351,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6652351

private theorem prime_40123 : Nat.Prime 40123 := by norm_num

private theorem prime_18938057 : Nat.Prime 18938057 := by
  refine lucas_table 18938057 3 [(2,3), (59,1), (40123,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_40123

private theorem prime_52274642984873 : Nat.Prime 52274642984873 := by
  refine lucas_table 52274642984873 3 [(2,3), (7,1), (11,1), (4481,1), (18938057,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_4481
  · exact prime_18938057

set_option maxRecDepth 8192 in
private theorem prime_1054369591746980719012335693168393564449456027067610687031 : Nat.Prime 1054369591746980719012335693168393564449456027067610687031 := by
  refine lucas_table 1054369591746980719012335693168393564449456027067610687031 11 [(2,1), (5,1), (7,1), (13,1), (97,1), (433,1), (119311,1), (439492153,1), (27852631111,1), (361329096917,1), (52274642984873,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_119311
  · exact prime_439492153
  · exact prime_27852631111
  · exact prime_361329096917
  · exact prime_52274642984873

set_option maxRecDepth 8192 in
private theorem prime_682903246656598566441741132722599149164735938797642314940046667267680752881513216029271 : Nat.Prime 682903246656598566441741132722599149164735938797642314940046667267680752881513216029271 := by
  refine lucas_table 682903246656598566441741132722599149164735938797642314940046667267680752881513216029271 7 [(2,1), (5,1), (29,1), (31,1), (347,1), (3121,1), (66524768201671467209,1), (1054369591746980719012335693168393564449456027067610687031,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3121
  · exact prime_66524768201671467209
  · exact prime_1054369591746980719012335693168393564449456027067610687031

set_option maxRecDepth 8192 in
private theorem prime_262317923969056088020274313179507820667858659897788619063609576754672981894479390024861022338322705921 : Nat.Prime 262317923969056088020274313179507820667858659897788619063609576754672981894479390024861022338322705921 := by
  refine lucas_table 262317923969056088020274313179507820667858659897788619063609576754672981894479390024861022338322705921 19 [(2,9), (3,1), (5,1), (101,1), (495206339,1), (682903246656598566441741132722599149164735938797642314940046667267680752881513216029271,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_495206339
  · exact prime_682903246656598566441741132722599149164735938797642314940046667267680752881513216029271

set_option maxRecDepth 8192 in
private theorem prime_524635847938112176040548626359015641335717319795577238127219153509345963788958780049722044676645411841 : Nat.Prime 524635847938112176040548626359015641335717319795577238127219153509345963788958780049722044676645411841 := by
  refine lucas_table 524635847938112176040548626359015641335717319795577238127219153509345963788958780049722044676645411841 17 [(2,10), (3,1), (5,1), (101,1), (495206339,1), (682903246656598566441741132722599149164735938797642314940046667267680752881513216029271,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_495206339
  · exact prime_682903246656598566441741132722599149164735938797642314940046667267680752881513216029271

private theorem prime_2689 : Nat.Prime 2689 := by norm_num

private theorem prime_758299 : Nat.Prime 758299 := by norm_num

private theorem prime_48919385089 : Nat.Prime 48919385089 := by
  refine lucas_table 48919385089 47 [(2,10), (3,2), (7,1), (758299,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_758299

private theorem prime_1663 : Nat.Prime 1663 := by norm_num

private theorem prime_635267 : Nat.Prime 635267 := by norm_num

set_option maxRecDepth 8192 in
private theorem prime_39257233394241687553 : Nat.Prime 39257233394241687553 := by
  refine lucas_table 39257233394241687553 5 [(2,12), (3,3), (7,1), (13,1), (83,1), (167,1), (443,1), (635267,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_635267

private theorem prime_2129 : Nat.Prime 2129 := by norm_num

private theorem prime_1637 : Nat.Prime 1637 := by norm_num

private theorem prime_3192151 : Nat.Prime 3192151 := by norm_num

private theorem prime_2483493479 : Nat.Prime 2483493479 := by
  refine lucas_table 2483493479 11 [(2,1), (389,1), (3192151,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_3192151

private theorem prime_39929 : Nat.Prime 39929 := by norm_num

private theorem prime_2707 : Nat.Prime 2707 := by norm_num

private theorem prime_1231 : Nat.Prime 1231 := by norm_num

private theorem prime_71399 : Nat.Prime 71399 := by norm_num

private theorem prime_142799 : Nat.Prime 142799 := by norm_num

private theorem prime_3637500363131 : Nat.Prime 3637500363131 := by
  refine lucas_table 3637500363131 2 [(2,1), (5,1), (941,1), (2707,1), (142799,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2707
  · exact prime_142799

set_option maxRecDepth 8192 in
private theorem prime_1452417519994576991 : Nat.Prime 1452417519994576991 := by
  refine lucas_table 1452417519994576991 11 [(2,1), (5,1), (39929,1), (3637500363131,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_39929
  · exact prime_3637500363131

set_option maxRecDepth 8192 in
private theorem prime_11619340159956615929 : Nat.Prime 11619340159956615929 := by
  refine lucas_table 11619340159956615929 3 [(2,3), (1452417519994576991,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_1452417519994576991

set_option maxRecDepth 8192 in
private theorem prime_328516339886958171419482857961643272193 : Nat.Prime 328516339886958171419482857961643272193 := by
  refine lucas_table 328516339886958171419482857961643272193 3 [(2,11), (7,1), (373,1), (2129,1), (2483493479,1), (11619340159956615929,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2129
  · exact prime_2483493479
  · exact prime_11619340159956615929

private theorem prime_8431 : Nat.Prime 8431 := by norm_num

private theorem prime_82981 : Nat.Prime 82981 := by norm_num

private theorem prime_1091 : Nat.Prime 1091 := by norm_num

private theorem prime_2686043 : Nat.Prime 2686043 := by norm_num

private theorem prime_150418409 : Nat.Prime 150418409 := by
  refine lucas_table 150418409 6 [(2,3), (7,1), (2686043,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_2686043

private theorem prime_1087 : Nat.Prime 1087 := by norm_num

private theorem prime_1278859849 : Nat.Prime 1278859849 := by
  refine lucas_table 1278859849 13 [(2,3), (3,1), (7,1), (47,1), (149,1), (1087,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1087

private theorem prime_1129 : Nat.Prime 1129 := by norm_num

private theorem prime_4517 : Nat.Prime 4517 := by norm_num

private theorem prime_81307 : Nat.Prime 81307 := by norm_num

private theorem prime_487843 : Nat.Prime 487843 := by norm_num

private theorem prime_80981939 : Nat.Prime 80981939 := by
  refine lucas_table 80981939 2 [(2,1), (83,1), (487843,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_487843

private theorem prime_6802482877 : Nat.Prime 6802482877 := by
  refine lucas_table 6802482877 5 [(2,2), (3,1), (7,1), (80981939,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_80981939

set_option maxRecDepth 8192 in
private theorem prime_8560231469306820683833 : Nat.Prime 8560231469306820683833 := by
  refine lucas_table 8560231469306820683833 5 [(2,3), (3,1), (41,1), (1278859849,1), (6802482877,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1278859849
  · exact prime_6802482877

set_option maxRecDepth 8192 in
private theorem prime_12914340854285079433782775726161803964147713 : Nat.Prime 12914340854285079433782775726161803964147713 := by
  refine lucas_table 12914340854285079433782775726161803964147713 3 [(2,11), (7,1), (8431,1), (82981,1), (150418409,1), (8560231469306820683833,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_8431
  · exact prime_82981
  · exact prime_150418409
  · exact prime_8560231469306820683833

private theorem prime_764789 : Nat.Prime 764789 := by norm_num

private theorem prime_5569 : Nat.Prime 5569 := by norm_num

private theorem prime_44263 : Nat.Prime 44263 := by norm_num

private theorem prime_25761067 : Nat.Prime 25761067 := by
  refine lucas_table 25761067 2 [(2,1), (3,1), (97,1), (44263,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_44263

private theorem prime_103044269 : Nat.Prime 103044269 := by
  refine lucas_table 103044269 2 [(2,2), (25761067,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_25761067

private theorem prime_37095936841 : Nat.Prime 37095936841 := by
  refine lucas_table 37095936841 17 [(2,3), (3,2), (5,1), (103044269,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_103044269

private theorem prime_18149 : Nat.Prime 18149 := by norm_num

private theorem prime_35837 : Nat.Prime 35837 := by norm_num

private theorem prime_172662667 : Nat.Prime 172662667 := by
  refine lucas_table 172662667 3 [(2,1), (3,1), (11,1), (73,1), (35837,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_35837

private theorem prime_169217356142683 : Nat.Prime 169217356142683 := by
  refine lucas_table 169217356142683 3 [(2,1), (3,3), (18149,1), (172662667,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_18149
  · exact prime_172662667

set_option maxRecDepth 8192 in
private theorem prime_1398326081033594952090873612281 : Nat.Prime 1398326081033594952090873612281 := by
  refine lucas_table 1398326081033594952090873612281 3 [(2,3), (5,1), (5569,1), (37095936841,1), (169217356142683,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_5569
  · exact prime_37095936841
  · exact prime_169217356142683

set_option maxRecDepth 8192 in
private theorem prime_2796652162067189904181747224563 : Nat.Prime 2796652162067189904181747224563 := by
  refine lucas_table 2796652162067189904181747224563 2 [(2,1), (1398326081033594952090873612281,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_1398326081033594952090873612281

set_option maxRecDepth 8192 in
private theorem prime_77338582801985556033595814340666648061420033 : Nat.Prime 77338582801985556033595814340666648061420033 := by
  refine lucas_table 77338582801985556033595814340666648061420033 5 [(2,9), (3,2), (7,1), (19,1), (59,1), (764789,1), (2796652162067189904181747224563,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_764789
  · exact prime_2796652162067189904181747224563

private theorem prime_1201 : Nat.Prime 1201 := by norm_num

private theorem prime_192161 : Nat.Prime 192161 := by norm_num

private theorem prime_21977 : Nat.Prime 21977 := by norm_num

private theorem prime_1361 : Nat.Prime 1361 := by norm_num

private theorem prime_7921021 : Nat.Prime 7921021 := by norm_num

private theorem prime_316840841 : Nat.Prime 316840841 := by
  refine lucas_table 316840841 6 [(2,3), (5,1), (7921021,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_7921021

private theorem prime_34852492511 : Nat.Prime 34852492511 := by
  refine lucas_table 34852492511 7 [(2,1), (5,1), (11,1), (316840841,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_316840841

private theorem prime_375317081677981031 : Nat.Prime 375317081677981031 := by
  refine lucas_table 375317081677981031 7 [(2,1), (5,1), (7,2), (21977,1), (34852492511,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_21977
  · exact prime_34852492511

set_option maxRecDepth 8192 in
private theorem prime_8658565074311022385171 : Nat.Prime 8658565074311022385171 := by
  refine lucas_table 8658565074311022385171 2 [(2,1), (3,1), (5,1), (769,1), (375317081677981031,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_375317081677981031

private theorem prime_1753 : Nat.Prime 1753 := by norm_num

private theorem prime_178807 : Nat.Prime 178807 := by norm_num

private theorem prime_62224837 : Nat.Prime 62224837 := by
  refine lucas_table 62224837 2 [(2,2), (3,1), (29,1), (178807,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_178807

private theorem prime_1399 : Nat.Prime 1399 := by norm_num

private theorem prime_647557 : Nat.Prime 647557 := by norm_num

private theorem prime_1123 : Nat.Prime 1123 := by norm_num

private theorem prime_1078081 : Nat.Prime 1078081 := by norm_num

private theorem prime_7018307311 : Nat.Prime 7018307311 := by
  refine lucas_table 7018307311 6 [(2,1), (3,1), (5,1), (7,1), (31,1), (1078081,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1078081

private theorem prime_2428334329607 : Nat.Prime 2428334329607 := by
  refine lucas_table 2428334329607 5 [(2,1), (173,1), (7018307311,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_7018307311

set_option maxRecDepth 8192 in
private theorem prime_6507323030553372081125959 : Nat.Prime 6507323030553372081125959 := by
  refine lucas_table 6507323030553372081125959 3 [(2,1), (3,1), (17,1), (29,1), (1399,1), (647557,1), (2428334329607,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1399
  · exact prime_647557
  · exact prime_2428334329607

set_option maxRecDepth 8192 in
private theorem prime_200124615191081898173937731774136911189 : Nat.Prime 200124615191081898173937731774136911189 := by
  refine lucas_table 200124615191081898173937731774136911189 2 [(2,2), (157,1), (787,1), (62224837,1), (6507323030553372081125959,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_62224837
  · exact prime_6507323030553372081125959

set_option maxRecDepth 8192 in
private theorem prime_229129451218312636212271855141890456413162628857895305855807471764733953 : Nat.Prime 229129451218312636212271855141890456413162628857895305855807471764733953 := by
  refine lucas_table 229129451218312636212271855141890456413162628857895305855807471764733953 19 [(2,15), (3,1), (7,1), (192161,1), (8658565074311022385171,1), (200124615191081898173937731774136911189,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_192161
  · exact prime_8658565074311022385171
  · exact prime_200124615191081898173937731774136911189

private theorem prime_17921 : Nat.Prime 17921 := by norm_num

private theorem prime_18433 : Nat.Prime 18433 := by norm_num

private theorem prime_19457 : Nat.Prime 19457 := by norm_num

private theorem prime_136193 : Nat.Prime 136193 := by norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem no_half_order_1920 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : Repeats n S)
    (hmin : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (hcap : ∏ p ∈ S, weight S p ≤ 2101 / 2097) (hsmall : SmallAllowed n)
    (h5 : 5 ∣ n) (hr : 7681 ∈ S) (hF : 5704689200685129054721 ∈ S)
    (hres : padicValNat 2 n % (2*1920) = 1920) : False := by
  have hcardMax : S.card ≤ 11 := by
    have hw := weight_num_bound (fun p hp => (hmin p hp).2) hcap hr
    by_contra! h
    have hh : (12 : ℚ) ≤ S.card := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hw, hh]
  have hmin128 : ∀ p ∈ S, 128 ≤ p := fun p hp => (hmin p hp).1
  have hseed {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2^1920+1) : p ∣ n :=
    seed_member hn (by omega) hres hp hp2 hd
  have force {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2^1920+1)
      (hq : q.Prime) (hq2 : q ≠ 2) (hqSmall : q < 1899) (hqAllowed : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783))
      (hsrc : q ∣ p+1) : p ∈ S :=
    repeat_from_forbidden hn hS hp hp2 (hseed hp hp2 hd) hq hq2 hsrc
      (fun hnq => hqAllowed (hsmall q hq hnq hqSmall))
  have h23569921 : 23569921 ∈ S := force prime_23569921 (by decide) (by decide +kernel)
    (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide +kernel)
  have h85329633085441 : 85329633085441 ∈ S := force prime_85329633085441 (by decide) (by decide +kernel)
    (by norm_num : Nat.Prime 107) (by decide) (by decide) (by decide) (by decide +kernel)
  have h59649589127497217 : 59649589127497217 ∈ S := force prime_59649589127497217 (by decide) (by decide +kernel)
    (by norm_num : Nat.Prime 733) (by decide) (by decide) (by decide) (by decide +kernel)
  have h945929930653739550435841 : 945929930653739550435841 ∈ S := force prime_945929930653739550435841 (by decide) (by decide +kernel)
    (by norm_num : Nat.Prime 229) (by decide) (by decide) (by decide) (by decide +kernel)
  have h7771646317471635593256655841281 : 7771646317471635593256655841281 ∈ S := force prime_7771646317471635593256655841281 (by decide) (by decide +kernel)
    (by norm_num : Nat.Prime 131) (by decide) (by decide) (by decide) (by decide +kernel)
  have h5189667641633884250428103426001434457601 : 5189667641633884250428103426001434457601 ∈ S := force prime_5189667641633884250428103426001434457601 (by decide) (by decide +kernel)
    (by norm_num : Nat.Prime 23) (by decide) (by decide) (by decide) (by decide +kernel)
  have h331192380488114152600457428497953408512758882817 : 331192380488114152600457428497953408512758882817 ∈ S := force prime_331192380488114152600457428497953408512758882817 (by decide) (by decide +kernel)
    (by norm_num : Nat.Prime 67) (by decide) (by decide) (by decide) (by decide +kernel)
  let fixed : Finset ℕ := {7681, 23569921, 85329633085441, 59649589127497217, 5704689200685129054721, 945929930653739550435841, 7771646317471635593256655841281, 5189667641633884250428103426001434457601, 331192380488114152600457428497953408512758882817}
  have hfixed : fixed ⊆ S := by
    simp [fixed, Finset.insert_subset_iff, hr, hF, h23569921, h85329633085441, h59649589127497217, h945929930653739550435841, h7771646317471635593256655841281, h5189667641633884250428103426001434457601, h331192380488114152600457428497953408512758882817]
  have hcard9 : 9 ≤ S.card := by
    have he : fixed.card = 9 := by decide +kernel
    exact he ▸ Finset.card_le_card hfixed
  have hsmall4909 : 4909 ∉ S := by
    intro hp
    have hw := weight_num_bound (fun p hp => (hmin p hp).2) hcap hp
    have hh : (9 : ℚ) ≤ S.card := by exact_mod_cast hcard9
    linarith only [hw, hh]
  have hp328 : 3288416281349499632641 ∈ S := by
    have hp := prime_3288416281349499632641
    have hpn := hseed hp (by decide) (by decide +kernel)
    refine member_after_excluding_simple hn.2.ne' hS hp (by decide) hpn ?_
    intro he
    have hq := prime_4909
    have hqn := next_prime hn hp hpn he hq (by decide) (by decide +kernel)
    have hqe := simple_factorization hn.2.ne' hS hq (by decide) hqn hsmall4909
    have hb := next_prime hn hq hqn hqe (by norm_num : Nat.Prime 491) (by decide) (by decide)
    have hf := hsmall 491 (by norm_num) hb (by decide)
    norm_num at hf
  let forced : Finset ℕ := insert 3288416281349499632641 fixed
  have hforced : forced ⊆ S := Finset.insert_subset hp328 hfixed
  have hcard10 : forced.card = 10 := by decide +kernel
  have first : ∃ u ∈ S, u = 349621839326921795694385454593 ∨ u = 3812929517 := by
    by_cases hp : 349621839326921795694385454593 ∈ S
    · exact ⟨_, hp, Or.inl rfl⟩
    have hprime := prime_349621839326921795694385454593
    have hpn := hseed hprime (by decide) (by decide +kernel)
    have he := simple_factorization hn.2.ne' hS hprime (by decide) hpn hp
    have hq := prime_3812929517
    have hqn := next_prime hn hprime hpn he hq (by decide) (by decide +kernel)
    exact ⟨_, charge_repeats hn hS hmin128 h5 hq (by decide) (by decide) hqn (by decide), Or.inr rfl⟩
  have second : ∃ v ∈ S, v = 524635847938112176040548626359015641335717319795577238127219153509345963788958780049722044676645411841 ∨ v = 262317923969056088020274313179507820667858659897788619063609576754672981894479390024861022338322705921 := by
    by_cases hp : 524635847938112176040548626359015641335717319795577238127219153509345963788958780049722044676645411841 ∈ S
    · exact ⟨_, hp, Or.inl rfl⟩
    have hprime := prime_524635847938112176040548626359015641335717319795577238127219153509345963788958780049722044676645411841
    have hpn := hseed hprime (by decide) (by decide +kernel)
    have he := simple_factorization hn.2.ne' hS hprime (by decide) hpn hp
    have hq := prime_262317923969056088020274313179507820667858659897788619063609576754672981894479390024861022338322705921
    have hqn := next_prime hn hprime hpn he hq (by decide) (by decide +kernel)
    have hno11 : ¬ 11 ∣ n := by
      intro hz
      have hf := hsmall 11 (by norm_num) hz (by decide)
      norm_num at hf
    exact ⟨_, repeat_from_forbidden hn hS hq (by decide) hqn (by norm_num : Nat.Prime 11)
      (by decide) (by decide +kernel) hno11, Or.inr rfl⟩
  obtain ⟨u, hu, huCases⟩ := first
  obtain ⟨v, hv, hvCases⟩ := second
  have huOut : u ∉ forced := by rcases huCases with rfl | rfl <;> decide +kernel
  have hvOut : v ∉ forced := by rcases hvCases with rfl | rfl <;> decide +kernel
  have huv : u ≠ v := by rcases huCases with rfl | rfl <;> rcases hvCases with rfl | rfl <;> decide
  have h := card_add_two hforced hcard10 hu hv huOut hvOut huv
  omega

def support896 : Finset ℕ := {10753, 48919385089, 59649589127497217, 39257233394241687553, 5704689200685129054721, 328516339886958171419482857961643272193, 12914340854285079433782775726161803964147713, 77338582801985556033595814340666648061420033, 229129451218312636212271855141890456413162628857895305855807471764733953}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem half_order_896_restrictions {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : Repeats n S)
    (hmin : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (hcap : ∏ p ∈ S, weight S p ≤ 2101 / 2097) (hsmall : SmallAllowed n)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (hr : 10753 ∈ S)
    (hF : 59649589127497217 ∈ S) (hF2 : 5704689200685129054721 ∈ S)
    (hres : padicValNat 2 n % 1792 = 896) :
    ({10753, 48919385089, 59649589127497217, 39257233394241687553, 5704689200685129054721, 328516339886958171419482857961643272193, 12914340854285079433782775726161803964147713, 77338582801985556033595814340666648061420033, 229129451218312636212271855141890456413162628857895305855807471764733953} : Finset ℕ) ⊆ S ∧
      9 ≤ S.card ∧ S.card ≤ 17 ∧ ¬5 ∣ padicValNat 2 n ∧ ¬9 ∣ padicValNat 2 n ∧ ¬19 ∣ padicValNat 2 n := by
  have ha : 0 < padicValNat 2 n := by omega
  have hmod : padicValNat 2 n % 256 = 128 := by omega
  have hdom : ∀ p ∈ S, S.card+3 ≤ p := fun p hp => (hmin p hp).2
  have hmin128 : ∀ p ∈ S, 128 ≤ p := fun p hp => (hmin p hp).1
  have seed {d p : ℕ} (hres : padicValNat 2 n % (2*d) = d) (hp : p.Prime)
      (hp2 : p ≠ 2) (hd : p ∣ 2^d+1) : p ∣ n := seed_member hn ha hres hp hp2 hd
  have force {d p q : ℕ} (hres : padicValNat 2 n % (2*d) = d)
      (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2^d+1)
      (hq : q.Prime) (hq2 : q ≠ 2) (hqSmall : q < 1899) (hqAllowed : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783))
      (hsrc : q ∣ p+1) : p ∈ S :=
    repeat_from_forbidden hn hS hp hp2 (seed hres hp hp2 hd) hq hq2 hsrc
      (fun hnq => hqAllowed (hsmall q hq hnq hqSmall))
  have charge {d p : ℕ} (hres : padicValNat 2 n % (2*d) = d) (hp : p.Prime)
      (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hd : p ∣ 2^d+1) (hm : p%3 = 2) : p ∈ S :=
    charge_repeats hn hS hmin128 h5 hp hp2 hp5 (seed hres hp hp2 hd) hm
  have hs489 : 48919385089 ∈ S := by
    have hp := prime_48919385089
    have hpn := seed (d := 896) hres hp (by decide) (by decide +kernel)
    refine member_after_excluding_simple hn.2.ne' hS hp (by decide) hpn ?_
    intro he
    have hdup : 5 ∣ 48919385089 ^ n.factorization 48919385089 + 1 := by rw [he, pow_one]; decide
    exact no_repeated_small_supplier hn hS hmin128 (by norm_num : Nat.Prime 19) (by decide) h19
      (by decide) hp hpn (by decide) (by norm_num : Nat.Prime 5) (by decide) (by decide) (by decide) hdup
  have hs392 := force (d := 896) hres prime_39257233394241687553 (by decide) (by decide +kernel)
    (by norm_num : Nat.Prime 37) (by decide) (by decide) (by decide) (by decide +kernel)
  have hs328 := charge (d := 896) hres prime_328516339886958171419482857961643272193
    (by decide) (by decide) (by decide +kernel) (by decide)
  have hs129 := charge (d := 896) hres prime_12914340854285079433782775726161803964147713
    (by decide) (by decide) (by decide +kernel) (by decide)
  have hs229 := force (d := 896) hres prime_229129451218312636212271855141890456413162628857895305855807471764733953
    (by decide) (by decide +kernel) (by norm_num : Nat.Prime 29) (by decide) (by decide) (by decide) (by decide +kernel)
  let firstEight := support896.erase 77338582801985556033595814340666648061420033
  have heightsub : firstEight ⊆ S := by
    have heq : firstEight = {10753, 48919385089, 59649589127497217, 39257233394241687553, 5704689200685129054721, 328516339886958171419482857961643272193, 12914340854285079433782775726161803964147713, 229129451218312636212271855141890456413162628857895305855807471764733953} := by decide +kernel
    simp [heq, Finset.insert_subset_iff, hr, hs489, hF, hs392, hF2, hs328, hs129, hs229]
  have height : 8 ≤ S.card := by
    have h : firstEight.card = 8 := by decide +kernel
    exact h ▸ Finset.card_le_card heightsub
  have h2767 : 2767 ∉ S := by
    intro h
    have hw := weight_num_bound hdom hcap h
    have hk : (8 : ℚ) ≤ S.card := by exact_mod_cast height
    linarith only [hw, hk]
  have hs773 : 77338582801985556033595814340666648061420033 ∈ S := by
    have hp := prime_77338582801985556033595814340666648061420033
    have hpn := seed (d := 896) hres hp (by decide) (by decide +kernel)
    refine member_after_excluding_simple hn.2.ne' hS hp (by decide) hpn ?_
    intro he
    have hq : Nat.Prime 2767 := by norm_num
    have hqn := next_prime hn hp hpn he hq (by decide) (by decide +kernel)
    have hqe := simple_factorization hn.2.ne' hS hq (by decide) hqn h2767
    have h173 := next_prime hn hq hqn hqe (by norm_num : Nat.Prime 173) (by decide) (by decide)
    have hx := hsmall 173 (by norm_num) h173 (by decide)
    norm_num at hx
  have hsupport : support896 ⊆ S := by
    simp [support896, Finset.insert_subset_iff, hr, hs489, hF, hs392, hF2, hs328, hs129, hs773, hs229]
  have hsize : support896.card = 9 := by decide +kernel
  have h9 : 9 ≤ S.card := hsize ▸ Finset.card_le_card hsupport
  have h17 : S.card ≤ 17 := by
    have hw := weight_num_bound hdom hcap hr
    by_contra! h
    have hk : (18 : ℚ) ≤ S.card := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hw, hk]
  have exclude {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S) (hpOut : p ∉ support896)
      (hqOut : q ∉ support896) (hne : p ≠ q)
      (hbad : ¬ (∏ z ∈ ({10753,p} : Finset ℕ), ((z : ℚ)+1)/((z : ℚ)-2-(11 : ℚ))) ≤ 2101/2097) : False := by
    have hcard := card_add_two hsupport hsize hp hq hpOut hqOut hne
    have hsub : ({10753,p} : Finset ℕ) ⊆ S := Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hp)
    exact hbad (subset_weight hsub hcard hdom hcap)
  refine ⟨hsupport,h9,h17,?_,?_,?_⟩
  · intro hd
    have ha4480 : padicValNat 2 n % (2*4480) = 4480 := by omega
    have ha640 : padicValNat 2 n % (2*640) = 640 := by omega
    have hp := charge ha4480 prime_17921 (by decide) (by decide) (by decide +kernel) (by decide)
    have hq := force ha640 prime_7771646317471635593256655841281 (by decide) (by decide +kernel)
      (by norm_num : Nat.Prime 131) (by decide) (by decide) (by decide) (by decide +kernel)
    exact exclude hp hq (by decide +kernel) (by decide +kernel) (by decide) (by norm_num [Finset.prod_insert])
  · intro hd
    have ha1152 : padicValNat 2 n % (2*1152) = 1152 := by omega
    have ha384 : padicValNat 2 n % (2*384) = 384 := by omega
    have hp := force ha1152 prime_18433 (by decide) (by decide +kernel)
      (by norm_num : Nat.Prime 13) (by decide) (by decide) (by decide) (by decide +kernel)
    have hq := force ha384 prime_331192380488114152600457428497953408512758882817 (by decide) (by decide +kernel)
      (by norm_num : Nat.Prime 67) (by decide) (by decide) (by decide) (by decide +kernel)
    exact exclude hp hq (by decide +kernel) (by decide +kernel) (by decide) (by norm_num [Finset.prod_insert])
  · intro hd
    have ha2432 : padicValNat 2 n % (2*2432) = 2432 := by omega
    have hp := charge ha2432 prime_19457 (by decide) (by decide) (by decide +kernel) (by decide)
    have hq := charge ha2432 prime_136193 (by decide) (by decide) (by decide +kernel) (by decide)
    exact exclude hp hq (by decide +kernel) (by decide +kernel) (by decide) (by norm_num [Finset.prod_insert])



theorem support896_card : support896.card = 9 := by decide +kernel

theorem support896_product : ∏ p ∈ support896, p = 2^896+1 := by
  have h : ∏ p ∈ support896, p = (1 <<< 896 : ℕ)+1 := by decide +kernel
  exact h.trans (congrArg (fun x : ℕ => x+1) (Nat.one_shiftLeft 896))

theorem support896_floor {p : ℕ} (hp : p ∈ support896) :
    p = 10753 ∨ 48919385089 ≤ p := by
  simp only [support896, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> subst p <;> decide

/-- Apply the two half-order results of to the registered alternative. -/
theorem draconna_cases {n r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hmin : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (hcap : ∏ p ∈ S, (((p : ℚ)+1)/((p : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (hr : r ∈ S)
    (hF : 59649589127497217 ∈ S) (hF2 : 5704689200685129054721 ∈ S)
    (hcase : ∃ d : ℕ, (r,d) ∈ [(7681,1920),(10753,896)] ∧ padicValNat 2 n % (2*d) = d) :
    r = 10753 ∧ 10753 ∈ S ∧ padicValNat 2 n % 1792 = 896 ∧
    support896 ⊆ S ∧ 9 ≤ S.card ∧ S.card ≤ 17 ∧
    ¬5 ∣ padicValNat 2 n ∧ ¬9 ∣ padicValNat 2 n ∧ ¬19 ∣ padicValNat 2 n := by
  obtain ⟨d, hpair, hres⟩ := hcase
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hpair
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (no_half_order_1920 hn hS hmin hcap hsmall h5 hr hF2 hres).elim
  · exact ⟨rfl, hr, hres,
      half_order_896_restrictions hn hS hmin hcap hsmall h5 h19 hr hF hF2 hres⟩

end Draconna51509

namespace UnitaryCore49169

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts K_pos)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

def core : Finset ℕ := {3,5,7,19,31,223,991,1783}

structure SimpleData (n : ℕ) (S P : Finset ℕ) : Prop where
  mem_iff : ∀ p, p ∈ P ↔ p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S
  core_sub : core ⊆ P
  large : ∀ p ∈ P, p ∉ core → 1899 ≤ p
  residue : ∀ p ∈ P, p ∉ core → p % 3 = 1
  divisor_mem : ∀ p ∈ P, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ S ∨ q ∈ P
  unique_supplier : ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p=r
  square_free_at : ∀ q ∈ P, ∀ p ∈ P, ¬ q*q ∣ p+1
  abundance : 2 ≤ (1 + 1/(2:ℚ)^(padicValNat 2 n)) *
      (∏ z ∈ S, (1 + 1/(z:ℚ)^2)) *
      (∏ p ∈ P \ core, (1 + 1/(p:ℚ))) * (67108864/33572107)

private theorem rational_balance {a K K' : ℕ} {P : Finset ℕ} (hK0 : 0 < K)
    (hpos : ∀ p ∈ P, 0 < p)
    (E : (2 ^ a + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * K * ∏ p ∈ P, p) :
    (1 + 1/(2:ℚ)^a) * ((K':ℚ)/K) * (∏ p ∈ P, (1 + 1/(p:ℚ))) = 2 := by
  -- The rational conversion in the ancestor's master theorem, extracted
  -- without its additional global product hypotheses (lines 950--969).
  have hKq : (0:ℚ) < K := by exact_mod_cast hK0
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ a + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (a + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

/-- The eight literal divisor hypotheses in H1, in the format of setup_forest. -/
theorem core_dvd {n : ℕ} (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n)
    (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h991 : 991 ∣ n)
    (h1783 : 1783 ∣ n) : ∀ q ∈ core, q ∣ n := by
  intro q hq
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

set_option maxRecDepth 12000 in
theorem setup_forest {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (ha : 1 ≤ padicValNat 2 n)
    (hmin : ∀ z ∈ S, 1899 ≤ z)
    (hcard : ∀ z ∈ S, S.card+3 ≤ z)
    (hcore : ∀ q ∈ core, q ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) :
    ∃ P : Finset ℕ, SimpleData n S P := by
  classical
  obtain ⟨K,K',P,hP,hK,_,hKr,E,hmem⟩ := setup7 h hS (dvd_of_one_le_padicValNat ha)
  obtain ⟨hclosed,_,hu,_,_,hsq,_,_⟩ := facts hP hK E
  have hN : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card+3 ≤ z := by
    intro z hz
    exact ⟨((hS z).mp hz).1, le_trans (by decide) (hmin z hz), hcard z hz⟩
  have hc : core ⊆ P := by
    have tab : ∀ q ∈ core, Nat.Prime q ∧ q ≠ 2 ∧ q < 1899 := by decide
    intro q hq
    obtain ⟨hp,h2,hlt⟩ := tab q hq
    exact (hmem q).mpr ⟨hp,h2,hcore q hq,fun hs => (Nat.not_le_of_lt hlt) (hmin q hs)⟩
  have huniq : ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p=r := by
    intro q hq
    obtain ⟨hp,h2,_,hs⟩ := (hmem q).mp hq
    exact hu q hp h2 hs
  have h3 : 3 ∈ P := hc (by decide : 3 ∈ core)
  have h5 : 5 ∈ P := hc (by decide : 5 ∈ core)
  refine ⟨P,⟨hmem,hc,?_,?_,?_,huniq,?_,?_⟩⟩
  · intro p hp hout
    by_contra! hlt
    obtain ⟨hprime,h2,hd,_⟩ := (hmem p).mp hp
    rcases hsmall p hprime hd hlt with h|h|h|h|h|h|h|h|h
    · exact h2 h
    all_goals (subst p; exact hout (by decide))
  · intro p hp hout
    obtain ⟨hprime,_,_,_⟩ := (hmem p).mp hp
    have h0 : p%3 ≠ 0 := by
      intro h0
      have hd := Nat.dvd_of_mod_eq_zero h0
      have he : 3=p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hprime).mp hd
      exact hout (by rw [← he]; decide)
    have hbad : p%3 ≠ 2 := by
      intro hb
      have hd : 3 ∣ p+1 := by omega
      have he : p=5 := huniq 3 h3 p hp 5 h5 hd (by decide)
      exact hout (by rw [he]; decide)
    omega
  · intro p hp q hq h2 hd
    by_cases hs : q ∈ S
    · exact Or.inl hs
    · exact Or.inr (hclosed q hq h2 hs p hp hd)
  · intro q hq
    obtain ⟨hprime,h2,_,hs⟩ := (hmem q).mp hq
    exact hsq q hprime h2 hs
  · have bal := rational_balance (K_pos hN hK) (fun p hp => (hP p hp).1.pos) E
    have hnon : 0 ≤ ∏ p ∈ P, (1 + 1 / (p:ℚ)) :=
      Finset.prod_nonneg fun p _ => add_nonneg zero_le_one (one_div_nonneg.mpr (Nat.cast_nonneg p))
    have hmajor := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hKr (add_nonneg (zero_le_one : (0:ℚ) ≤ 1) (one_div_nonneg.mpr (pow_nonneg (by decide : (0:ℚ) ≤ 2) (padicValNat 2 n))))) hnon
    rw [bal] at hmajor
    rw [← Finset.prod_sdiff hc (f := fun p : ℕ => 1+1/(p:ℚ))] at hmajor
    have coregain : (∏ p ∈ core, (1 + 1/(p:ℚ))) = 67108864/33572107 := by norm_num [core, Finset.prod_insert]
    rw [coregain] at hmajor
    simpa only [mul_assoc] using hmajor

/-- Members of the simple forest outside the core have no fresh 3, 5, 7,
31 or 223 slots. The prime 13 is absent from both parts of the support. -/
theorem outside_donor_bans {n : ℕ} {S P : Finset ℕ} (h : SimpleData n S P)
    (h13 : 13 ∉ S) {p : ℕ} (hp : p ∈ P) (hout : p ∉ core)
    {q : ℕ} (hq : q ∈ ({3,5,7,13,31,223} : Finset ℕ)) : ¬ q ∣ p+1 := by
  intro hd
  by_cases he : q=13
  · subst q
    rcases h.divisor_mem p hp 13 (by decide) (by decide) hd with hs | hP
    · exact h13 hs
    · have := h.large 13 hP (by decide)
      omega
  · have qs : ({3,5,7,31,223} : Finset ℕ) ⊆ core := by decide
    have hq' : q ∈ ({3,5,7,31,223} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
      tauto
    have tab : ∀ c ∈ ({3,5,7,31,223} : Finset ℕ), ∃ t ∈ core, c ∣ t+1 := by decide
    obtain ⟨t,ht,hdt⟩ := tab q hq'
    have eq := h.unique_supplier q (h.core_sub (qs hq')) p hp t (h.core_sub ht) hd hdt
    exact hout (by rw [eq]; exact ht)

end UnitaryCore49169

namespace BaseCertificate49169
open Finset

def core : Finset ℕ := {3,5,7,19,31,223,991,1783}
def optional : Finset ℕ := {7927,8191,16381,37657,131071}
def initial : Finset ℕ := {19,991,1783}
def terminals : Finset ℕ := initial ∪ optional
def divisors : Finset ℕ := {3,5,7,11,13,17,19,23,29,37,47,67,71,83,167,181,317,461,769,1367}
def passes (p : ℕ) : Prop := ∀ d ∈ divisors, ¬ d ∣ p
instance (p : ℕ) : Decidable (passes p) := by unfold passes; infer_instance

def threshold : ℕ → ℕ
  | 19 => 216599
  | 991 => 2029567
  | 1783 => 228223
  | 8191 => 262111
  | 16381 => 622477
  | 131071 => 4194271
  | _ => 10000000

def free (X : Finset ℕ) : Finset ℕ :=
  (initial ∪ X).filter (fun q => ∀ p ∈ core ∪ X, ¬q ∣ p + 1)
def compatible (X : Finset ℕ) : Prop :=
  ∀ q ∈ core ∪ X, ((core ∪ X).filter (fun p => q ∣ p+1)).card ≤ 1
instance (X : Finset ℕ) : Decidable (compatible X) := by unfold compatible; infer_instance

/- Check the remaining terminal budgets, charging each simple denominator only once. -/
set_option maxRecDepth 800000 in
set_option maxHeartbeats 1600000 in
theorem base_budget {X : Finset ℕ} (hX : X ⊆ optional) (hc : compatible X) :
    (∑ p ∈ X, 1/(p:ℚ)) + (∑ q ∈ free X, 2/((threshold q:ℚ)-1)) +
      2/(2^19-2:ℚ) + 2001/(1000*2^23:ℚ) ≤ 343/1000000 := by
  have verify : ∀ X ∈ optional.powerset, compatible X →
      (∑ p ∈ X, 1/(p:ℚ)) + (∑ q ∈ free X, 2/((threshold q:ℚ)-1)) +
      2/(2^19-2:ℚ) + 2001/(1000*2^23:ℚ) ≤ 343/1000000 := by decide +kernel
  exact verify X (mem_powerset.mpr hX) hc

/- A head with only simple odd divisors has a squarefree odd part in the terminal set. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 3600000 in
theorem terminal_sieve : ∀ d ∈ terminals.powerset, ∀ u ∈ range 24,
    let p := 2^u * (∏ q ∈ d, q) - 1
    1 ≤ u → 1899 ≤ p → p%3=1 → p ∉ optional →
      ∀ q ∈ d, p < threshold q → ¬passes p := by
  decide

theorem terminal_min {q : ℕ} (hq : q ∈ terminals) :
    threshold q ≤ 2*q*5700-1 ∧ 2 ≤ threshold q ∧ threshold q ≤ 10000000 := by
  have verify : ∀ q ∈ terminals, threshold q ≤ 2*q*5700-1 ∧
      2 ≤ threshold q ∧ threshold q ≤ 10000000 := by decide
  exact verify q hq

theorem mersenne_sieve : ∀ u ∈ range 24, 1899 ≤ 2^u-1 → 2^u-1 ∉ optional →
    passes (2^u-1) → u=19 := by decide

end BaseCertificate49169

namespace BaseCertificate49169
open Finset

theorem lower_of_terminal_subset {p q u : ℕ} {D : Finset ℕ}
    (pp : passes p) (large : 1899 ≤ p) (pos : 1 ≤ u) (res : p%3=1) (outside : p ∉ optional)
    (dsub : D ⊆ terminals) (contains : q ∈ D)
    (factor : p+1 = 2^u * (∏ x ∈ D, x)) : threshold q ≤ p := by
  by_contra! small
  obtain ⟨_, _, lim⟩ := terminal_min (dsub contains)
  have mult : 1 ≤ ∏ x ∈ D, x := by
    apply Nat.succ_le_of_lt
    apply Finset.prod_pos (f:=fun x : ℕ => x)
    intro x hx
    have hx' := dsub hx
    have h : ∀ z ∈ terminals, 0 < z := by decide
    exact h _ hx'
  have pwr : 2^u ≤ p+1 := by
    rw [factor]
    simpa using Nat.mul_le_mul_left (2^u) mult
  have uk : u < 24 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0<2) h
    change 16777216 ≤ 2^u at hpow
    omega
  have eq : 2^u * (∏ x ∈ D, x) - 1 = p := by omega
  have cert := terminal_sieve D (mem_powerset.mpr dsub) u (mem_range.mpr uk)
  dsimp only at cert
  rw [eq] at cert
  exact cert pos large res outside q contains small pp

/-- Sum a cost over heads with distinct available terminals. -/
theorem charge_to_terminals {H Q : Finset ℕ} {pick : ℕ → ℕ} {w : ℕ → ℚ}
    (mem : ∀ p ∈ H, pick p ∈ Q) (uniq : Set.InjOn pick H)
    (bound : ∀ p ∈ H, w p ≤ 2 / ((threshold (pick p) : ℚ)-1))
    (ht : Q ⊆ terminals) :
    (∑ p ∈ H, w p) ≤ ∑ q ∈ Q, 2/((threshold q : ℚ)-1) := by
  have sub : H.image pick ⊆ Q := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact mem p hp
  calc
    _ ≤ ∑ p ∈ H, 2 / ((threshold (pick p):ℚ)-1) := sum_le_sum bound
    _ = ∑ q ∈ H.image pick, 2/((threshold q:ℚ)-1) := (sum_image (f := fun q => (2:ℚ)/((threshold q:ℚ)-1)) uniq).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun q hq _ => by
      have h : (2:ℚ) ≤ threshold q := by exact_mod_cast (terminal_min (ht hq)).2.1
      exact div_nonneg (by decide) (by linarith))

end BaseCertificate49169

namespace Forest49169

/-- Sum the edge inequalities. Each internal budget is used at most once. -/
theorem root_sum_bound (P : Finset ℕ) (g : ℕ → ℕ) (w U : ℕ → ℚ)
    (node : ∀ q ∈ P, w q ≤ U q)
    (edge : ∀ p ∈ P, g p ∈ P → w (g p) + U p ≤ U (g p))
    (unique : ∀ p ∈ P, ∀ r ∈ P, g p ∈ P → g p = g r → p = r) :
    (∑ p ∈ P, w p) ≤ ∑ p ∈ P.filter (fun p => g p ∉ P), U p := by
  classical
  let D := P.filter (fun p => g p ∈ P)
  have sub : D.image g ⊆ P := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hp).2
  have inj : Set.InjOn g (D : Set ℕ) := by
    intro p hp r hr he
    exact unique p (Finset.mem_filter.mp hp).1 r (Finset.mem_filter.mp hr).1
      (Finset.mem_filter.mp hp).2 he
  have compare : (∑ p ∈ D, U p) ≤ ∑ q ∈ P, (U q - w q) := calc
    _ ≤ ∑ p ∈ D, (U (g p) - w (g p)) := by
      apply Finset.sum_le_sum
      intro p hp
      linarith only [edge p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2]
    _ = ∑ q ∈ D.image g, (U q - w q) := (Finset.sum_image (f := fun q => U q - w q) inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun q hq _ => sub_nonneg.mpr (node q hq))
  rw [Finset.sum_sub_distrib] at compare
  have split := Finset.sum_filter_add_sum_filter_not P (fun p => g p ∈ P) U
  change (∑ p ∈ D, U p) + (∑ p ∈ P.filter (fun p => g p ∉ P), U p) = _ at split
  linarith

/-- A direct application when every simple divisor of a successor has a unique supplier. -/
theorem successor_root_sum (P : Finset ℕ) (U : ℕ → ℚ)
    (positive : ∀ p ∈ P, 0 < p)
    (node : ∀ q ∈ P, 1/(q:ℚ) ≤ U q)
    (edge : ∀ p ∈ P, ∀ q ∈ P, q ∣ p+1 → 1/(q:ℚ) + U p ≤ U q)
    (unique : ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p=r) :
    (∑ p ∈ P, 1/(p:ℚ)) ≤ ∑ p ∈ P.filter (fun p => ∀ q ∈ P, ¬ q ∣ p+1), U p := by
  classical
  let has (p : ℕ) := ∃ q ∈ P, q ∣ p+1
  let g (p : ℕ) := if h : has p then h.choose else 0
  have zero : 0 ∉ P := fun h => (Nat.lt_irrefl 0) (positive 0 h)
  have member {p : ℕ} : g p ∈ P ↔ has p := by
    by_cases h : has p
    · simp [g,h,h.choose_spec.1]
    · simp [g,h,zero]
  have dvd {p : ℕ} (hp : g p ∈ P) : g p ∣ p+1 := by
    have h := member.mp hp
    simpa only [g,dif_pos h] using h.choose_spec.2
  have eq : P.filter (fun p => g p ∉ P) = P.filter (fun p => ∀ q ∈ P, ¬ q ∣ p+1) := by
    ext p
    simp only [Finset.mem_filter,member,has,not_exists,not_and]
  rw [← eq]
  apply root_sum_bound P g _ U node
  · intro p hp hg
    exact edge p hp (g p) hg (dvd hg)
  · intro p hp r hr hg he
    have hgr : g r ∈ P := he ▸ hg
    exact unique (g p) hg p hp r hr (dvd hg) (by simpa only [he] using dvd hgr)

/-- If a path at least doubles after subtracting one from each consecutive prime,
its reciprocal sum is absorbed by the indicated rational budget. -/
theorem doubling_step (q p : ℕ) (hq : 2 ≤ q) (hp : 2*q ≤ p+1) :
    1/(q:ℚ) + 2/((p:ℚ)-1) ≤ 2/((q:ℚ)-1) := by
  have hq' : (2:ℚ) ≤ q := by exact_mod_cast hq
  have hp' : 2*(q:ℚ) ≤ p+1 := by exact_mod_cast hp
  have h₁ : (0:ℚ) < q-1 := by linarith
  have h₂ : (0:ℚ) < p-1 := by linarith
  have left : 1/(q:ℚ) ≤ 1/((q:ℚ)-1) :=
    (div_le_div_iff₀ (by linarith) h₁).mpr (by linarith)
  have right : 2/((p:ℚ)-1) ≤ 1/((q:ℚ)-1) :=
    (div_le_div_iff₀ h₂ h₁).mpr (by linarith)
  linarith [show 2/((q:ℚ)-1) = 1/((q:ℚ)-1)+1/((q:ℚ)-1) by ring]

/-- A rational alternative to exponentiating a bound on the sum of the reciprocals. -/
theorem product_times_one_sub_sum (P : Finset ℕ) (w : ℕ → ℚ)
    (nonneg : ∀ p ∈ P, 0 ≤ w p) :
    (∏ p ∈ P, (1+w p)) * (1 - ∑ p ∈ P, w p) ≤ 1 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert t T ht ih =>
    have h₁ : 0 ≤ w t := nonneg t (Finset.mem_insert_self _ _)
    have hT (p) (hp : p ∈ T) : 0 ≤ w p := nonneg p (Finset.mem_insert_of_mem hp)
    have h₂ := Finset.sum_nonneg hT
    have hprod : 0 ≤ ∏ p ∈ T, (1+w p) :=
      Finset.prod_nonneg (fun p hp => by linarith [hT p hp])
    have point : (1+w t)*(1-(w t + ∑ p ∈ T, w p)) ≤ 1 - ∑ p ∈ T, w p := by
      nlinarith [sq_nonneg (w t),mul_nonneg h₁ h₂]
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    calc
      _ = (∏ p ∈ T, (1+w p)) * ((1+w t)*(1-(w t+∑ p ∈ T, w p))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left point hprod).trans (ih hT)

theorem product_le_of_sum (P : Finset ℕ) (w : ℕ → ℚ) (s : ℚ)
    (nonneg : ∀ p ∈ P, 0 ≤ w p) (bound : (∑ p ∈ P, w p) ≤ s) (small : s < 1) :
    (∏ p ∈ P, (1+w p)) ≤ 1/(1-s) := by
  have hprod : 0 ≤ ∏ p ∈ P, (1+w p) :=
    Finset.prod_nonneg (fun p hp => by linarith [nonneg p hp])
  apply (le_div_iff₀ (by linarith)).mpr
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left bound 1) hprod).trans
    (product_times_one_sub_sum P w nonneg)

end Forest49169

namespace HeadForest49169

def cap (p : ℕ) : ℚ := 2/((p:ℚ)-1)

def bound (eligible : ℕ → Bool) : ℕ → ℕ → ℚ
  | 0, p => cap p
  | d+1, p =>
    let child (j : ℕ) := if eligible (j*p-1) then bound eligible d (j*p-1) else 0
    1/(p:ℚ) + max (cap (38*p-1)) (max (child 2) (max (child 8) (child 32)))

private theorem cap_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ cap p := by
  have h : (2:ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by decide) (by linarith)

private theorem cap_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : cap b ≤ cap a := by
  have x : (2:ℚ) ≤ a := by exact_mod_cast ha
  have y : (a:ℚ) ≤ b := by exact_mod_cast hab
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)

private theorem cap_step {p t : ℕ} (hp : 2 ≤ p) (ht : 2*p ≤ t+1) :
    1/(p:ℚ) + cap t ≤ cap p := by
  have x : (2:ℚ) ≤ p := by exact_mod_cast hp
  have y : 2*(p:ℚ) ≤ t+1 := by exact_mod_cast ht
  have u : 1/(p:ℚ) ≤ 1/((p:ℚ)-1) := (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
  have v : cap t ≤ 1/((p:ℚ)-1) := (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
  unfold cap at *
  linarith [show 2/((p:ℚ)-1) = 1/((p:ℚ)-1) + 1/((p:ℚ)-1) by ring]

private theorem half_children {p : ℕ} (hp : 2 ≤ p) :
    cap (38*p-1) ≤ cap (2*p-1) ∧ cap (8*p-1) ≤ cap (2*p-1) ∧
    cap (32*p-1) ≤ cap (2*p-1) := by
  exact ⟨cap_anti (by omega) (by omega),cap_anti (by omega) (by omega),cap_anti (by omega) (by omega)⟩

/-- The finite-depth bounds decrease as more divisibility information is used. -/
theorem bound_succ_le (ok : ℕ → Bool) (d p : ℕ) (hp : 2 ≤ p) : bound ok (d+1) p ≤ bound ok d p := by
  induction d generalizing p with
  | zero =>
    obtain ⟨h38,h8,h32⟩ := half_children hp
    have non := cap_nonneg (p:=2*p-1) (by omega)
    have high : max (cap (38*p-1))
        (max (if ok (2*p-1) then cap (2*p-1) else 0)
          (max (if ok (8*p-1) then cap (8*p-1) else 0)
            (if ok (32*p-1) then cap (32*p-1) else 0))) ≤ cap (2*p-1) := by
      apply max_le h38
      apply max_le (by split <;> first | assumption | rfl)
      exact max_le (by split <;> assumption) (by split <;> assumption)
    exact (add_le_add (le_refl (1/(p:ℚ))) high).trans (cap_step (t:=2*p-1) hp (by omega))
  | succ d ih =>
    change 1/(p:ℚ) + _ ≤ 1/(p:ℚ) + _
    apply add_le_add le_rfl
    apply max_le_max le_rfl
    have cmp (q : ℕ) (hq : 2 ≤ q) :
        (if ok q then bound ok (d+1) q else 0) ≤ (if ok q then bound ok d q else 0) := by
      cases h : ok q <;> simp [ih q hq]
    exact max_le_max (cmp (2*p-1) (by omega)) (max_le_max (cmp (8*p-1) (by omega))
      (cmp (32*p-1) (by omega)))

theorem bound_le_cap (ok : ℕ → Bool) (d p : ℕ) (hp : 2 ≤ p) : bound ok d p ≤ cap p := by
  induction d with
  | zero => rfl
  | succ d ih => exact (bound_succ_le ok d p hp).trans ih

theorem node (ok : ℕ → Bool) (d p : ℕ) (hp : 2 ≤ p) : 1/(p:ℚ) ≤ bound ok d p := by
  cases d with
  | zero =>
    have := cap_nonneg (p:=2*p-1) (by omega)
    have h := cap_step (p:=p) (t:=2*p-1) hp (by omega)
    exact le_trans (le_add_of_nonneg_right this) h
  | succ d =>
    apply le_add_of_nonneg_right
    exact le_trans (cap_nonneg (p:=38*p-1) (by omega)) (le_max_left _ _)

/-- The finite recursion gives a valid edge budget for every admissible successor. -/
theorem edge (ok : ℕ → Bool) (d p t : ℕ) (hp : 2 ≤ p) (ht : ok t = true)
    (step : t=2*p-1 ∨ t=8*p-1 ∨ t=32*p-1 ∨ 38*p-1 ≤ t) :
    1/(p:ℚ) + bound ok d t ≤ bound ok d p := by
  have ht2 : 2 ≤ t := by rcases step with h|h|h|h <;> omega
  cases d with
  | zero => exact cap_step hp (by rcases step with h|h|h|h <;> omega)
  | succ d =>
    apply add_le_add le_rfl
    apply (bound_succ_le ok d t ht2).trans
    rcases step with h|h|h|h
    · subst t
      exact (le_of_eq (if_pos ht).symm).trans ((le_max_left _ _).trans (le_max_right _ _))
    · subst t
      exact (le_of_eq (if_pos ht).symm).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    · subst t
      exact (le_of_eq (if_pos ht).symm).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    · exact ((bound_le_cap ok d t ht2).trans (cap_anti (by omega) h)).trans (le_max_left _ _)

/-- Finite geometric domination, allowing any sparse selection of indices. -/
theorem geometric_tail (f : ℕ → ℚ) (nonneg : ∀ n, 0 ≤ f n)
    (half : ∀ n, 2*f (n+1) ≤ f n) (T : Finset ℕ) (k : ℕ) (lo : ∀ n ∈ T, k ≤ n) :
    (∑ n ∈ T, f n) ≤ 2*f k := by
  classical
  have range_bound (m s : ℕ) : (∑ i ∈ Finset.range m, f (s+i)) ≤ 2*f s := by
    induction m generalizing s with
    | zero => simp; linarith [nonneg s]
    | succ m ih =>
      rw [Finset.sum_range_succ']
      have shift : (∑ i ∈ Finset.range m, f (s+(i+1))) = ∑ i ∈ Finset.range m, f ((s+1)+i) :=
        Finset.sum_congr rfl (fun i _ => congrArg f (by omega))
      rw [shift]
      simp only [Nat.add_zero]
      linarith only [ih (s+1), half s]
  let M := T.sup id + 1
  let g (i : ℕ) := k+i
  have sub : T ⊆ (Finset.range M).image g := by
    intro n hn
    have l := lo n hn
    have up : n ≤ T.sup id := Finset.le_sup (f:=id) hn
    exact Finset.mem_image.mpr ⟨n-k,Finset.mem_range.mpr (by dsimp [M]; omega),by dsimp [g]; omega⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun n _ _ => nonneg n)
  rw [Finset.sum_image (by intro i hi j hj hij; dsimp [g] at hij; omega : Set.InjOn g (Finset.range M))] at h
  exact h.trans (range_bound M k)

theorem single_head_tail (z : ℕ) (hz : 3 ≤ z) (T : Finset ℕ) (k : ℕ)
    (lo : ∀ u ∈ T, k ≤ u) :
    (∑ u ∈ T, cap (2^u*z-1)) ≤ 4 / ((2:ℚ)^k*z-2) := by
  have span (u : ℕ) : 3 ≤ 2^u*z :=
    le_trans hz (by simpa only [one_mul] using Nat.mul_le_mul_right z (Nat.one_le_two_pow (n:=u)))
  have eq (u : ℕ) : cap (2^u*z-1) = 2/((2:ℚ)^u*z-2) := by
    unfold cap
    rw [Nat.cast_sub (by have := span u; omega)]
    push_cast
    ring
  have pos (u : ℕ) : (0:ℚ) < 2^u*z-2 := by
    have h : (3:ℚ) ≤ 2^u*z := by exact_mod_cast span u
    linarith
  have half (u : ℕ) : 2*cap (2^(u+1)*z-1) ≤ cap (2^u*z-1) := by
    rw [eq,eq,← mul_div_assoc]
    apply (div_le_div_iff₀ (pos _) (pos _)).mpr
    rw [pow_succ]
    ring_nf
    linarith
  have ht := geometric_tail (fun u => cap (2^u*z-1))
    (fun u => cap_nonneg (by have := span u; omega)) half T k lo
  rw [eq] at ht
  linarith only [ht,show 4/((2:ℚ)^k*z-2) = 2*(2/((2:ℚ)^k*z-2)) by ring]

end HeadForest49169

namespace SingleHeads49169

def unit : ℕ := 10^12

def up (n d : ℕ) : ℕ := (n*unit+d-1)/d

-- Numerical value of 300!, used to avoid recomputing the factorial at every node.
def wheel : ℕ := 306057512216440636035370461297268629388588804173576999416776741259476533176716867465515291422477573349939147888701726368864263907759003154226842927906974559841225476930271954604008012215776252176854255965356903506788725264321896264299365204576448830388909753943489625436053225980776521270822437639449120128678675368305712293681943649956460498166450227716500185176546469340112226034729724066333258583506870150169794168850353752137554910289126407157154830282284937952636580145235233156936482233436799254594095276820608062232812387383880817049600000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 50000 in
theorem wheel_eq : wheel = Nat.factorial 300 := by decide

def eligible (p : ℕ) : Bool := Nat.gcd p wheel == 1

def boundN : ℕ → ℕ → ℕ
  | 0, p => up 2 (p-1)
  | d+1, p =>
    let child (j : ℕ) := if eligible (j*p-1) then boundN d (j*p-1) else 0
    up 1 p + max (up 2 (38*p-2)) (max (child 2) (max (child 8) (child 32)))

def termN (z u : ℕ) : ℕ :=
  let p := 2^u*z-1
  if p%3 == 1 && eligible p then boundN 4 p else 0

def singleN (z : ℕ) : ℕ :=
  (∑ i ∈ Finset.range 10, termN z (i+1)) + up 4 (2048*z-2)


end SingleHeads49169

-- This section follows the HeadForest49169 and SingleHeads49169 sections in the proof.
namespace HeadComparison49169
open HeadForest49169 SingleHeads49169

private theorem unit_pos : (0:ℚ) < unit := by norm_num [unit]

theorem up_upper (n d : ℕ) (hd : 0 < d) : (unit:ℚ) * ((n:ℚ)/d) ≤ up n d := by
  have h := Nat.div_add_mod (n*unit+d-1) d
  have hr := Nat.mod_lt (n*unit+d-1) hd
  have hu : n*unit ≤ d*up n d := by unfold up; omega
  have hc : (n:ℚ)*unit ≤ (d:ℚ)*(up n d) := by exact_mod_cast hu
  calc
    _ = ((n:ℚ)*unit)/d := by ring
    _ ≤ _ := (div_le_iff₀ (by exact_mod_cast hd)).mpr (by linarith only [hc, mul_comm (d:ℚ) (up n d)])

private theorem cap_upper {q : ℕ} (hq : 2 ≤ q) : (unit:ℚ)*cap q ≤ up 2 (q-1) := by
  have h := up_upper 2 (q-1) (by omega)
  simpa only [cap,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one,Nat.cast_ofNat] using h

private theorem max_upper {x y : ℚ} {a b : ℕ}
    (hx : (unit:ℚ)*x ≤ a) (hy : (unit:ℚ)*y ≤ b) : (unit:ℚ)*max x y ≤ (max a b : ℕ) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h]; exact hy.trans (by exact_mod_cast le_max_right a b)
  · rw [max_eq_left h]; exact hx.trans (by exact_mod_cast le_max_left a b)

theorem bound_upper (d p : ℕ) (hp : 2 ≤ p) : (unit:ℚ)*bound eligible d p ≤ boundN d p := by
  induction d generalizing p with
  | zero => exact cap_upper hp
  | succ d ih =>
    have child (q : ℕ) (hq : 2 ≤ q) :
        (unit:ℚ)*(if eligible q then bound eligible d q else 0) ≤
        ((if eligible q then boundN d q else 0 : ℕ):ℚ) := by
      cases h : eligible q <;> simp [ih q hq]
    have big : (unit:ℚ)*cap (38*p-1) ≤ up 2 (38*p-2) := by
      simpa only [show 38*p-1-1=38*p-2 by omega] using cap_upper (q:=38*p-1) (by omega)
    have h := max_upper big (max_upper (child (2*p-1) (by omega))
      (max_upper (child (8*p-1) (by omega)) (child (32*p-1) (by omega))))
    simp only [bound,boundN,mul_add,Nat.cast_add]
    exact add_le_add (up_upper 1 p (by omega)) h

/-- Sum over the dyadic exponents that actually occur at one repeated prime. -/
theorem selection_upper (T : Finset ℕ) (z : ℕ) (hz : 3 ≤ z)
    (adm : ∀ u∈T, 0<u ∧ (2^u*z-1)%3=1 ∧ eligible (2^u*z-1)=true) :
    (unit:ℚ)*(∑ u∈T, bound eligible 4 (2^u*z-1)) ≤ singleN z := by
  classical
  let E := T.filter (fun u => u ≤ 10)
  let L := T.filter (fun u => ¬u ≤ 10)
  have span (u : ℕ) : 3 ≤ 2^u*z :=
    hz.trans (by simpa only [one_mul] using Nat.mul_le_mul_right z (Nat.one_le_two_pow (n:=u)))
  have head : (unit:ℚ)*(∑ u∈E, bound eligible 4 (2^u*z-1)) ≤
      ((∑ i∈Finset.range 10, termN z (i+1) : ℕ):ℚ) := by
    rw [Finset.mul_sum]
    let I := (Finset.range 10).image (fun i : ℕ => i+1)
    have sub : E ⊆ I := by
      intro u hu
      have ⟨mem,short⟩ := Finset.mem_filter.mp hu
      have pos := (adm u mem).1
      exact Finset.mem_image.mpr ⟨u-1,Finset.mem_range.mpr (by omega),by omega⟩
    have le : (∑ u∈E, (unit:ℚ)*bound eligible 4 (2^u*z-1)) ≤ ∑ u∈I, (termN z u : ℚ) := calc
      _ ≤ ∑ u∈E, (termN z u : ℚ) := by
        apply Finset.sum_le_sum
        intro u hu
        have h := adm u (Finset.mem_filter.mp hu).1
        simpa [termN,h.2.1,h.2.2] using bound_upper 4 (2^u*z-1) (by have := span u; omega)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => Nat.cast_nonneg _)
    dsimp only [I] at le
    rw [Finset.sum_image (by intro i hi j hj h; change i+1=j+1 at h; omega : Set.InjOn (fun i : ℕ => i+1) (Finset.range 10))] at le
    exact_mod_cast le
  have tail : (unit:ℚ)*(∑ u∈L, bound eligible 4 (2^u*z-1)) ≤ up 4 (2048*z-2) := by
    have h := single_head_tail z hz L 11 (fun u h => by have := (Finset.mem_filter.mp h).2; omega)
    have b : (∑ u∈L, bound eligible 4 (2^u*z-1)) ≤ 4/((2:ℚ)^11*z-2) :=
      (Finset.sum_le_sum (fun u _ => bound_le_cap _ 4 _ (by have := span u; omega))).trans h
    have castD : ((2048*z-2:ℕ):ℚ) = (2:ℚ)^11*z-2 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      norm_num
    have u := up_upper 4 (2048*z-2) (by omega)
    rw [castD] at u
    exact (mul_le_mul_of_nonneg_left b unit_pos.le).trans u
  have eq := Finset.sum_filter_add_sum_filter_not T (fun u => u ≤ 10) (fun u => bound eligible 4 (2^u*z-1))
  change (∑ u∈E, _) + (∑ u∈L, _) = _ at eq
  rw [←eq,mul_add, singleN, Nat.cast_add]
  exact add_le_add head tail

private theorem two_mod (u : ℕ) : 2^u % 3 = if u%2=0 then 1 else 2 := by
  induction u with
  | zero => decide
  | succ u ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    split <;> split <;> omega

private theorem cap_nn {p : ℕ} (hp : 2 ≤ p) : 0 ≤ cap p := by
  have h : (2:ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by decide) (by linarith)

private theorem cap_formula (z : ℕ) (hz : 3 ≤ z) (u : ℕ) :
    cap (2^u*z-1) = 2/((2:ℚ)^u*z-2) := by
  have h : 3 ≤ 2^u*z := hz.trans
    (by simpa only [one_mul] using Nat.mul_le_mul_right z (Nat.one_le_two_pow (n:=u)))
  unfold cap
  rw [Nat.cast_sub (by omega : 1 ≤ 2^u*z)]
  push_cast
  ring

/-- Geometric bound for exponents of a fixed parity; b is 1 or 2 in the applications. -/
theorem parity_selection (T : Finset ℕ) (ok : ℕ → Bool) (d z b : ℕ) (hz : 3 ≤ z)
    (indices : ∀ u∈T, ∃ j, u=b+2*j) :
    (∑ u∈T, bound ok d (2^u*z-1)) ≤ (4/3:ℚ)*cap (2^b*z-1) := by
  classical
  let f (i : ℕ) := cap (2^(b+2*i)*z-1)
  have span (u : ℕ) : 3 ≤ 2^u*z := hz.trans
    (by simpa only [one_mul] using Nat.mul_le_mul_right z (Nat.one_le_two_pow (n:=u)))
  have pos (j : ℕ) : (0:ℚ) ≤ f j := cap_nn (by have := span (b+2*j); omega)
  have quarter (j : ℕ) : 4*f (j+1) ≤ f j := by
    dsimp only [f]
    rw [cap_formula z hz,cap_formula z hz,←mul_div_assoc]
    have hd (u : ℕ) : 0 < (2:ℚ)^u*z-2 := by
      have h : (3:ℚ) ≤ 2^u*z := by exact_mod_cast span u
      linarith
    apply (div_le_div_iff₀ (hd _) (hd _)).mpr
    rw [show b+2*(j+1)=(b+2*j)+2 by omega, pow_add]
    ring_nf
    linarith
  have segment_bound (N k : ℕ) : (∑ i∈Finset.range N, f (k+i)) ≤ (4/3:ℚ)*f k := by
    induction N generalizing k with
    | zero => simp; linarith only [pos k]
    | succ N ih =>
      rw [Finset.sum_range_succ']
      have he : (∑ i∈Finset.range N, f (k+(i+1))) = ∑ i∈Finset.range N, f ((k+1)+i) :=
        Finset.sum_congr rfl (fun i _ => congrArg f (by omega))
      rw [he]
      simp only [Nat.add_zero]
      linarith only [ih (k+1),quarter k]
  let N := T.sup id+1
  let I := (Finset.range N).image (fun i : ℕ => b+2*i)
  have sub : T ⊆ I := by
    intro u hu
    obtain ⟨j,he⟩ := indices u hu
    have hb : u ≤ T.sup id := Finset.le_sup (f:=id) hu
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by dsimp [N]; omega),he.symm⟩
  calc
    _ ≤ ∑ u∈T, cap (2^u*z-1) := Finset.sum_le_sum (fun u _ => bound_le_cap _ d _ (by have := span u; omega))
    _ ≤ ∑ u∈I, cap (2^u*z-1) := Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun u _ _ => cap_nn (by have := span u; omega))
    _ = ∑ i∈Finset.range N, f i := Finset.sum_image
      (by intro i hi j hj h; change b+2*i=b+2*j at h; omega : Set.InjOn (fun i : ℕ => b+2*i) (Finset.range N))
    _ ≤ _ := by simpa [f] using segment_bound N 0

theorem general_selection (T : Finset ℕ) (ok : ℕ → Bool) (d z : ℕ) (hz : 5700 ≤ z)
    (adm : ∀ u∈T, 0<u ∧ (2^u*z-1)%3=1) :
    (∑ u∈T, bound ok d (2^u*z-1)) ≤
      (if z%3=2 then (667/1000:ℚ) else 1334/1000)/z := by
  have modp {u : ℕ} (hu : u∈T) : (2^u%3)*(z%3)%3=2 := by
    obtain ⟨_,hq⟩ := adm u hu
    have hi : z ≤ 2^u*z := by simpa only [one_mul] using Nat.mul_le_mul_right z (Nat.one_le_two_pow (n:=u))
    rw [←Nat.mul_mod]
    omega
  have zq : (5700:ℚ) ≤ z := by exact_mod_cast hz
  by_cases h : z%3=2
  · rw [if_pos h]
    have sel := parity_selection T ok d z 2 (by omega) (fun u hu => by
      have m := modp hu
      rw [two_mod, h] at m
      have hp := (adm u hu).1
      refine ⟨(u-2)/2,?_⟩
      split at m <;> omega)
    apply sel.trans
    rw [cap_formula z (by omega),←mul_div_assoc]
    norm_num
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  · rw [if_neg h]
    have sel := parity_selection T ok d z 1 (by omega) (fun u hu => by
      have m := modp hu
      have hz3 : z%3=0 ∨ z%3=1 := by omega
      rw [two_mod] at m
      refine ⟨(u-1)/2,?_⟩
      rcases hz3 with h₀|h₁
      · rw [h₀] at m; split at m <;> omega
      · rw [h₁] at m; split at m <;> omega)
    apply sel.trans
    rw [cap_formula z (by omega),←mul_div_assoc]
    norm_num
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith


end HeadComparison49169

namespace SingleFiber49169
open Finset HeadForest49169 SingleHeads49169 HeadComparison49169

/-- Partition actual heads by one chosen representation. For a fixed repeated
base, its dyadic exponent already determines the head, so no cost is duplicated. -/
theorem group_by_base (H S : Finset ℕ)
    (repr : ∀ p∈H, ∃ z ∈ S, ∃ u : ℕ, 0<u ∧ p+1=2^u*z)
    (valid : ∀ p∈H, p%3=1 ∧ eligible p=true) :
    ∃ T : ℕ → Finset ℕ,
      (∀ z∈S, ∀ u∈T z, 0<u ∧ (2^u*z-1)%3=1 ∧ eligible (2^u*z-1)=true) ∧
      (∑ p∈H, bound eligible 4 p) =
        ∑ z∈S, ∑ u∈T z, bound eligible 4 (2^u*z-1) := by
  classical
  let zOf (p : ℕ) := if h : p∈H then (repr p h).choose else 0
  let uOf (p : ℕ) := if h : p∈H then (repr p h).choose_spec.2.choose else 0
  have index {p : ℕ} (hp : p∈H) : zOf p ∈ S := by
    simpa only [zOf,dif_pos hp] using (repr p hp).choose_spec.1
  have number {p : ℕ} (hp : p∈H) : 0<uOf p ∧ p+1=2^(uOf p)*zOf p := by
    simpa only [zOf,uOf,dif_pos hp] using (repr p hp).choose_spec.2.choose_spec
  let fiber (z : ℕ) := H.filter (fun p => zOf p=z)
  let T (z : ℕ) := (fiber z).image uOf
  have original {p z : ℕ} (hp : p∈fiber z) : 2^(uOf p)*z-1=p := by
    obtain ⟨hm,hz⟩ := mem_filter.mp hp
    have eq := (number hm).2
    rw [hz] at eq
    omega
  refine ⟨T,?_,?_⟩
  · intro z _ u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    rw [original hp]
    have hm := (mem_filter.mp hp).1
    exact ⟨(number hm).1,valid p hm⟩
  · rw [←sum_fiberwise_of_maps_to (fun p hp => index hp) (fun p => bound eligible 4 p)]
    apply sum_congr rfl
    intro z _
    change (∑ p∈fiber z, bound eligible 4 p) = ∑ u∈(fiber z).image uOf, bound eligible 4 (2^u*z-1)
    have inject : Set.InjOn uOf (fiber z : Set ℕ) := by
      intro p hp q hq h
      exact (original hp).symm.trans ((congrArg (fun u : ℕ => 2^u*z-1) h).trans (original hq))
    rw [sum_image (f:=fun u => bound eligible 4 (2^u*z-1)) inject]
    exact sum_congr rfl (fun p hp => (congrArg (bound eligible 4) (original hp)).symm)


end SingleFiber49169

namespace SingleFiber51509
open Finset HeadForest49169 SingleHeads49169 HeadComparison49169

set_option maxRecDepth 50000 in
private theorem special_cost : singleN 10753 = 946418 := by decide

/-- Removing the distinguished prime sharpens the thin reciprocal bound on the other bases. -/
theorem single_heads (H S : Finset ℕ)
    (repr : ∀ p∈H, ∃ z ∈ S, ∃ u : ℕ, 0<u ∧ p+1=2^u*z)
    (valid : ∀ p∈H, p%3=1 ∧ eligible p=true)
    (hr : 10753 ∈ S) (hk : 9 ≤ S.card) (floor : ∀ z∈S, 5700 ≤ z)
    (budget : (∑ z∈S, 1/(z:ℚ)) ≤ 4/(2097*((S.card:ℚ)+3))) :
    (∑ p∈H, bound eligible 4 p) ≤ 177/1000000 := by
  obtain ⟨T,admissible,he⟩ := SingleFiber49169.group_by_base H S repr valid
  let w (z : ℕ) := ∑ u∈T z, bound eligible 4 (2^u*z-1)
  have generic (z : ℕ) (hz : z ∈ S.erase 10753) : w z ≤ (1334/1000:ℚ)*(1/z) := by
    have hs := (mem_erase.mp hz).2
    have h := general_selection (T z) eligible 4 z (floor z hs) (fun u hu =>
      ⟨(admissible z hs u hu).1,(admissible z hs u hu).2.1⟩)
    rw [mul_one_div]
    exact h.trans (div_le_div_of_nonneg_right (by split <;> norm_num) (Nat.cast_nonneg z))
  have special : w 10753 ≤ 946418/1000000000000 := by
    have b := selection_upper (T 10753) 10753 (by decide) (admissible 10753 hr)
    change (unit:ℚ)*w 10753 ≤ ↑(singleN 10753) at b
    rw [special_cost] at b
    norm_num [unit] at b
    linarith only [b]
  have cardR : (9:ℚ) ≤ S.card := by exact_mod_cast hk
  have rat : 4/(2097*((S.card:ℚ)+3)) ≤ (4:ℚ)/(2097*12) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hrange := budget.trans rat
  have masses := sum_erase_add S (fun z : ℕ => 1/(z:ℚ)) hr
  have costs := sum_erase_add S w hr
  have G := sum_le_sum generic
  rw [←mul_sum] at G
  rw [he]
  change (∑ z∈S, w z) ≤ _
  change (∑ z∈S.erase 10753, 1/(z:ℚ)) + 1/(10753:ℚ) = ∑ z∈S, 1/(z:ℚ) at masses
  linarith only [masses,costs,hrange,G,special]

end SingleFiber51509

namespace MixedHeads49169

open Finset

private theorem geometric_budget (x B : ℚ) (h : 1 + B*x = B) (n : ℕ) :
    (∑ i ∈ range n, x^i) + B*x^n = B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    calc
      _ = (∑ i ∈ range n, x^i) + (1+B*x)*x^n := by ring
      _ = _ := by rw [h]; exact ih

/-- Total charged mass after counting words in repeated primes, for any finite cutoffs. -/
theorem mixed_rectangle (U J : ℕ) :
    (∑ u ∈ range U, ∑ j ∈ range J,
      (21/10 : ℚ) * (1/2)^(u+1) * (1/600)^(j+2)) ≤ 21 / 3594000 := by
  have hU := geometric_budget (1/2) 2 (by norm_num) U
  have hJ := geometric_budget (1/600) (600/599) (by norm_num) J
  have hu : (∑ u ∈ range U, (1/2 : ℚ)^u) ≤ 2 := by
    have hp : (0 : ℚ) ≤ (1/2 : ℚ)^U := by positivity
    linarith
  have hj : (∑ j ∈ range J, (1/600 : ℚ)^j) ≤ 600/599 := by
    have hp : (0 : ℚ) ≤ (1/600 : ℚ)^J := by positivity
    linarith
  have hmul := mul_le_mul_of_nonneg_left hj (show 0 ≤ ∑ u ∈ range U, (1/2 : ℚ)^u from
    sum_nonneg fun _ _ => by positivity)
  calc
    _ = (21/7200000 : ℚ) * ((∑ u ∈ range U, (1/2 : ℚ)^u) *
          ∑ j ∈ range J, (1/600 : ℚ)^j) := by
      simp only [Finset.mul_sum, Finset.sum_mul, pow_add]
      rw [Finset.sum_comm (s := range J)]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ _ := by linarith

/-- After recording the binary and repeated factors in a head, the whole simple chain
costs at most this rational amount. The minimum odd part 21 is deliberately weak. -/
theorem head_weight {x : ℚ} (hx : 42 ≤ x) :
    2 / (x-2) ≤ (21/10) / x := by
  have h : 0 < x-2 := by linarith
  have h' : 0 < x := by linarith
  rw [div_le_div_iff₀ h h']
  linarith

/-- Collapsing the k^j possible words cancels the factor k in the minimum prime. -/
theorem word_budget (k : ℕ) (hk : 0 < k) (j : ℕ) :
    (k : ℚ)^j / (600*(k:ℚ))^j = (1/600 : ℚ)^j := by
  rw [← div_pow]
  congr 1
  have h : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

theorem repeated_budget (S : Finset ℕ) (hk : 8 ≤ S.card)
    (hz : ∀ z ∈ S, 600*S.card ≤ z) :
    (∑ z ∈ S, 1 / (z : ℚ)^2) ≤ 1/2880000 := by
  have hkQ : (8:ℚ) ≤ S.card := by exact_mod_cast hk
  have hkpos : (0:ℚ) < S.card := by linarith
  have hS : (∑ z ∈ S, 1/(z:ℚ)^2) ≤ ∑ _z ∈ S, 1/(600*(S.card:ℚ))^2 := by
    apply sum_le_sum
    intro z h
    have hh : 600*(S.card:ℚ) ≤ z := by exact_mod_cast hz z h
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ (by positivity) hh 2
  calc
    _ ≤ _ := hS
    _ = (S.card:ℚ) / (600*(S.card:ℚ))^2 := by simp [div_eq_mul_inv]
    _ = 1 / (360000*(S.card:ℚ)) := by field_simp; ring
    _ ≤ _ := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith

theorem binary_budget (a : ℕ) (ha : 32 ≤ a) : 1/(2:ℚ)^a ≤ 1/1000000000 := by
  have h : (2:ℚ)^32 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
  apply one_div_le_one_div_of_le (by norm_num)
  norm_num at h
  linarith


/-- Products of words, allowing repeated use of the same prime. -/
def wordProducts (S : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | j+1 => (S ×ˢ wordProducts S j).image fun t => t.1*t.2

theorem word_card (S : Finset ℕ) (j : ℕ) : (wordProducts S j).card ≤ S.card^j := by
  induction j with
  | zero => simp [wordProducts]
  | succ j ih =>
    calc
      _ ≤ (S ×ˢ wordProducts S j).card := card_image_le
      _ ≤ _ := by simp only [card_product, pow_succ']; exact Nat.mul_le_mul_left _ ih

theorem word_min {S : Finset ℕ} {b : ℕ} (hz : ∀ z ∈ S, b ≤ z)
    {j M : ℕ} (h : M ∈ wordProducts S j) : b^j ≤ M := by
  induction j generalizing M with
  | zero => simpa [wordProducts] using (mem_singleton.mp h).ge
  | succ j ih =>
    obtain ⟨⟨z,m⟩, hzm, rfl⟩ := mem_image.mp h
    obtain ⟨hz', hm⟩ := mem_product.mp hzm
    rw [pow_succ']
    exact Nat.mul_le_mul (hz _ hz') (ih hm)

theorem list_mem_words {S : Finset ℕ} (l : List ℕ) (h : ∀ z ∈ l, z ∈ S) :
    l.prod ∈ wordProducts S l.length := by
  induction l with
  | nil => simp [wordProducts]
  | cons z l ih =>
    apply mem_image.mpr
    exact ⟨(z,l.prod), mem_product.mpr ⟨h _ (by simp), ih (fun a ha => h _ (by simp [ha]))⟩, rfl⟩

/-- Sharp enough individual minimum, using only the thin product from the assigned theorem. -/
theorem prime_floor (S : Finset ℕ) (hk20 : S.card ≤ 20) (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hthin : ∏ z ∈ S, (((z:ℚ)+1)/(z-2-(S.card:ℚ))) ≤ 2101/2097) :
    ∀ z ∈ S, 600*S.card ≤ z := by
  let f : ℕ → ℚ := fun z => ((z:ℚ)+1)/(z-2-(S.card:ℚ))
  have hd (z : ℕ) (hz : z ∈ S) : 0 < (z:ℚ)-2-S.card := by
    have h : (S.card:ℚ)+3 ≤ z := by exact_mod_cast hsize z hz
    linarith
  have hone (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    dsimp [f]
    rw [le_div_iff₀ (hd z hz)]
    have : (0:ℚ) ≤ S.card := by positivity
    linarith
  intro z hz
  have h1 : (∏ x ∈ ({z}:Finset ℕ), f x) ≤ ∏ x ∈ S, f x :=
    prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr hz)
      (by intro x hx; obtain rfl := mem_singleton.mp hx; exact zero_le_one.trans (hone _ hz)) (fun x hx _ => hone _ hx)
  simp only [prod_singleton] at h1
  have h2 : f z ≤ 2101/2097 := h1.trans hthin
  dsimp [f] at h2
  rw [div_le_iff₀ (hd z hz)] at h2
  have hc : (0:ℚ) ≤ S.card := by positivity
  have h20 : (S.card:ℚ) ≤ 20 := by exact_mod_cast hk20
  have h3 : 600 * (S.card:ℚ) ≤ z := by linarith
  exact_mod_cast h3

theorem single_fibre (S B : Finset ℕ) (u j : ℕ) (m : ℕ → ℕ)
    (hk : 0 < S.card) (hz : ∀ z ∈ S, 600*S.card ≤ z)
    (hm : ∀ p ∈ B, m p ∈ wordProducts S (j+2))
    (hp : ∀ p ∈ B, p+1 = 2^(u+1)*m p) :
    (∑ p ∈ B, 2/((p:ℚ)-1)) ≤ (21/10 : ℚ)*(1/2)^(u+1)*(1/600)^(j+2) := by
  let k := S.card
  have hk' : (0:ℚ)<k := by exact_mod_cast hk
  have hcount : B.card ≤ k^(j+2) := by
    apply le_trans (card_le_card_of_injOn m hm ?_) (word_card S (j+2))
    intro x hx y hy he
    have e : x+1=y+1 := by rw [hp _ hx,hp _ hy,he]
    omega
  let D : ℚ := (2:ℚ)^(u+1)*(600*k)^(j+2)
  have hD : (0:ℚ)<D := by dsimp [D]; positivity
  have hD42 : 42 ≤ D := by
    have hn : 1 ≤ (2:ℚ)^(u+1) := one_le_pow₀ (by norm_num)
    have h1 : (1:ℚ) ≤ k := by exact_mod_cast hk
    have hb : 1 ≤ (600*(k:ℚ))^j := one_le_pow₀ (by linarith)
    have hmin : 600 ≤ 600*(k:ℚ) := by linarith
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤600) hmin 2
    dsimp [D]
    rw [pow_add (600*(k:ℚ)) j 2]
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (600*(k:ℚ))),
      mul_le_mul_of_nonneg_right hn (mul_nonneg (by positivity : 0≤(600*(k:ℚ))^j) (sq_nonneg (600*(k:ℚ))))]
  have hw (p : ℕ) (h : p ∈ B) : 2/((p:ℚ)-1) ≤ (21/10)/D := by
    have hmin : (600*(k:ℚ))^(j+2) ≤ m p := by exact_mod_cast word_min hz (hm p h)
    have he : (p:ℚ)+1 = (2:ℚ)^(u+1)*m p := by exact_mod_cast hp p h
    have hd : D ≤ (p:ℚ)+1 := by rw [he]; exact mul_le_mul_of_nonneg_left hmin (by positivity)
    have hw' := head_weight (hD42.trans hd)
    have hcast : (p:ℚ)+1-2=p-1 := by ring
    rw [hcast] at hw'
    exact hw'.trans (div_le_div_of_nonneg_left (by norm_num) hD hd)
  calc
    _ ≤ ∑ _p ∈ B, (21/10:ℚ)/D := sum_le_sum hw
    _ = (B.card:ℚ)*((21/10)/D) := by simp
    _ ≤ (k:ℚ)^(j+2)*((21/10)/D) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hcount
    _ = _ := by
      dsimp [D]
      rw [one_div_pow, ← word_budget k hk (j+2)]
      ring


/-- Complete mixed-head charge, with the factorization of each head supplied as a word
in S. The exponents passed to this lemma have been shifted by 1 and 2, respectively. -/
theorem mixed_heads (S H : Finset ℕ) (u j m : ℕ → ℕ) (hk : 0 < S.card)
    (hz : ∀ z ∈ S, 600*S.card ≤ z)
    (hm : ∀ p ∈ H, m p ∈ wordProducts S (j p+2))
    (hp : ∀ p ∈ H, p+1 = 2^(u p+1)*m p) :
    (∑ p ∈ H, 2/((p:ℚ)-1)) ≤ 21/3594000 := by
  let U := H.sup u + 1
  let J := H.sup j + 1
  have hu : ∀ p ∈ H, u p ∈ range U := fun _ h =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup h))
  have hj : ∀ p ∈ H, j p ∈ range J := fun _ h =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup h))
  let w : ℕ → ℚ := fun p => 2/((p:ℚ)-1)
  change (∑ p ∈ H, w p) ≤ _
  rw [← sum_fiberwise_of_maps_to hu w]
  apply le_trans _ (mixed_rectangle U J)
  apply sum_le_sum
  intro v _
  let V := H.filter (fun p => u p = v)
  have hsub : ∀ p ∈ V, j p ∈ range J := fun p h => hj p (mem_filter.mp h).1
  change (∑ p ∈ V, w p) ≤ _
  rw [← sum_fiberwise_of_maps_to hsub w]
  apply sum_le_sum
  intro l _
  apply single_fibre S _ v l m hk hz
  · intro p h
    obtain ⟨hv,hj'⟩ := mem_filter.mp h
    have hH := (mem_filter.mp hv).1
    simpa only [← hj'] using hm p hH
  · intro p h
    obtain ⟨hH,hu'⟩ := mem_filter.mp (mem_filter.mp h).1
    simpa only [← hu'] using hp p hH

/-- Apply the mixed-head bound directly to a list of the odd prime factors of each
successor. This keeps the prime-factorization API out of the analytical argument. -/
theorem mixed_of_words (S H : Finset ℕ) (hk : 0 < S.card)
    (hz : ∀ z ∈ S, 600*S.card ≤ z)
    (factor : ∀ p ∈ H, ∃ u : ℕ, ∃ l : List ℕ,
      p+1 = 2^(u+1)*l.prod ∧ 2 ≤ l.length ∧ ∀ z ∈ l, z ∈ S) :
    (∑ p ∈ H, 2/((p:ℚ)-1)) ≤ 21/3594000 := by
  classical
  have total : ∀ p : ℕ, ∃ u : ℕ, ∃ l : List ℕ, p ∈ H →
      p+1=2^(u+1)*l.prod ∧ 2 ≤ l.length ∧ ∀ z ∈ l, z ∈ S := by
    intro p
    by_cases h : p ∈ H
    · obtain ⟨u,l,hw⟩ := factor p h
      exact ⟨u,l,fun _ => hw⟩
    · exact ⟨0,[],fun hp => (h hp).elim⟩
  choose u l hl using total
  apply mixed_heads S H u (fun p => (l p).length-2) (fun p => (l p).prod) hk hz
  · intro p hp
    have hlen := (hl p hp).2.1
    rw [Nat.sub_add_cancel hlen]
    exact list_mem_words (l p) (hl p hp).2.2
  · intro p hp
    exact (hl p hp).1

end MixedHeads49169

namespace Thin49169

open Finset

theorem additive_lower (S : Finset ℕ) (w : ℕ → ℚ) (hw : ∀ z ∈ S, 0 ≤ w z) :
    1 + ∑ z ∈ S, w z ≤ ∏ z ∈ S, (1+w z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t T ht ih =>
    have ht' := hw t (mem_insert_self _ _)
    have hT : ∀ z ∈ T, 0 ≤ w z := fun z hz => hw _ (mem_insert_of_mem hz)
    have hsum := Finset.sum_nonneg hT
    rw [sum_insert ht,prod_insert ht]
    calc
      _ ≤ (1+w t)*(1+∑ z ∈ T, w z) := by nlinarith [mul_nonneg ht' hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hT) (by linarith)

theorem reciprocal_sum (S : Finset ℕ) (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hthin : ∏ z ∈ S, (((z:ℚ)+1)/(z-2-(S.card:ℚ))) ≤ 2101/2097) :
    (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/(2097*(S.card+3:ℚ)) := by
  let k : ℚ := S.card
  have hk : 0≤k := by dsimp [k]; positivity
  let w : ℕ → ℚ := fun z => ((z:ℚ)+1)/(z-2-k)-1
  have hd (z : ℕ) (hz : z ∈ S) : 0 < (z:ℚ)-2-k := by
    have h : k+3 ≤ z := by dsimp [k]; exact_mod_cast hsize _ hz
    linarith
  have he (z : ℕ) (hz : z ∈ S) : w z = (k+3)/((z:ℚ)-2-k) := by
    have hn := (hd _ hz).ne'
    dsimp [w]
    field_simp
    ring
  have lower (z : ℕ) (hz : z ∈ S) : (k+3)*(1/(z:ℚ)) ≤ w z := by
    rw [he z hz, mul_one_div]
    apply div_le_div_of_nonneg_left (by linarith) (hd _ hz)
    linarith
  have hw (z : ℕ) (hz : z ∈ S) : 0 ≤ w z := by
    rw [he _ hz]
    exact div_nonneg (by linarith) (hd _ hz).le
  have P := additive_lower S w hw
  have PP : (∏ z ∈ S, (1+w z)) ≤ 2101/2097 := by
    rw [prod_congr rfl (g := fun z:ℕ => ((z:ℚ)+1)/(z-2-k)) (by intro z _; dsimp [w]; ring)]
    exact hthin
  have A : (k+3)*(∑ z ∈ S, 1/(z:ℚ)) ≤ ∑ z ∈ S, w z := by
    rw [mul_sum]
    exact sum_le_sum lower
  apply (le_div_iff₀ (show 0 < 2097 * (k+3) by linarith)).mpr
  linarith

theorem floor5700 (S : Finset ℕ) (hk : 8 ≤ S.card) (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hthin : ∏ z ∈ S, (((z:ℚ)+1)/(z-2-(S.card:ℚ))) ≤ 2101/2097) :
    ∀ z ∈ S, 5700 ≤ z := by
  have hk' : (8:ℚ) ≤ S.card := by exact_mod_cast hk
  have hsum := reciprocal_sum S hsize hthin
  intro z hz
  have zl : (0:ℚ) < z := by
    have h : (S.card:ℚ)+3 ≤ z := by exact_mod_cast hsize z hz
    linarith
  have hterm : 1/(z:ℚ) ≤ ∑ i ∈ S, 1/(i:ℚ) :=
    single_le_sum (f := fun i : ℕ => 1/(i:ℚ)) (fun i _ => by positivity) hz
  have hcap : 1/(z:ℚ) ≤ 4/(2097*((S.card:ℚ)+3)) := hterm.trans hsum
  rw [div_le_div_iff₀ zl (by positivity)] at hcap
  have hf : (5700:ℚ) ≤ z := by linarith
  exact_mod_cast hf

end Thin49169

namespace Deficit49169

open Finset

/-- The established bounds on residual reciprocal sums contradict the multiplicative
balance required of a unitary perfect number. The core product is kept exact. -/
theorem contradiction {a : ℕ} {S R : Finset ℕ}
    (balance : 2 ≤ (1+1/(2:ℚ)^a) * (∏ z ∈ S, (1+1/(z:ℚ)^2)) *
      (∏ p ∈ R, (1+1/(p:ℚ))) * (67108864/33572107))
    (binary : 1/(2:ℚ)^a ≤ 1/1000000000)
    (rep : (∑ z ∈ S, 1/(z:ℚ)^2) ≤ 1/2880000)
    (simple : (∑ p ∈ R, 1/(p:ℚ)) ≤ 343/1000000 + 177/1000000 + 21/3594000)
    (product_from_sum : ∀ (P : Finset ℕ) (w : ℕ → ℚ) (s : ℚ),
      (∀ p ∈ P, 0 ≤ w p) → (∑ p ∈ P, w p) ≤ s → s < 1 →
      (∏ p ∈ P, (1+w p)) ≤ 1/(1-s)) : False := by
  have A := product_from_sum S (fun z => 1/(z:ℚ)^2) _ (fun _ _ => by positivity)
    rep (by norm_num)
  have B := product_from_sum R (fun p => 1/(p:ℚ)) _ (fun _ _ => by positivity)
    simple (by norm_num)
  have posS : 0 ≤ ∏ z ∈ S, (1+1/(z:ℚ)^2) := prod_nonneg (fun _ _ => by positivity)
  have posR : 0 ≤ ∏ p ∈ R, (1+1/(p:ℚ)) := prod_nonneg (fun _ _ => by positivity)
  have dyadic : 1+1/(2:ℚ)^a ≤ 1+1/1000000000 := by linarith
  have h1 := mul_le_mul dyadic A posS (by norm_num)
  have h2 := mul_le_mul h1 B posR (by norm_num)
  have h3 := mul_le_mul_of_nonneg_right h2 (show (0:ℚ) ≤ 67108864/33572107 by norm_num)
  exact (not_lt_of_ge (balance.trans h3)) (by norm_num)

end Deficit49169

namespace ForestAssembly49169
open Finset HeadForest49169

/-- Sum over the exponents of the possible Mersenne heads outside the retained small set. -/
theorem dyadic_indices (T : Finset ℕ)
    (perm : ∀ u∈T, 1899 ≤ 2^u-1 ∧ 2^u-1 ∉ BaseCertificate49169.optional ∧
      BaseCertificate49169.passes (2^u-1)) :
    (∑ u∈T, cap (2^u-1)) ≤ 2/(2^19-2:ℚ) + 2001/(1000*2^23:ℚ) := by
  classical
  let M := T.filter (fun u => u < 24)
  let L := T.filter (fun u => ¬u < 24)
  have hd : M ⊆ {19} := by
    intro u hu
    obtain ⟨hT,lim⟩ := mem_filter.mp hu
    obtain ⟨hi,ho,pass⟩ := perm u hT
    exact mem_singleton.mpr (BaseCertificate49169.mersenne_sieve u (mem_range.mpr lim) hi ho pass)
  have small : (∑ u∈M, cap (2^u-1)) ≤ 2/(2^19-2:ℚ) := by
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun u => cap (2^u-1)) hd (by
      intro p hp _
      have e := mem_singleton.mp hp
      subst p; norm_num [cap])
    simpa only [sum_singleton] using h.trans_eq (by norm_num [cap])
  let f (u : ℕ) : ℚ := (2001/1000)/(2:ℚ)^u
  have geometric := geometric_tail f (fun i => div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) (fun i => by
    dsimp [f]
    rw [pow_succ]
    have hpos : (2:ℚ)^i≠0 := pow_ne_zero _ (by norm_num)
    field_simp
    norm_num) L 24 (fun u hu => by have h := (mem_filter.mp hu).2; omega)
  have big : (∑ u∈L, cap (2^u-1)) ≤ 2001/(1000*2^23:ℚ) := by
    apply (sum_le_sum (g:=f) ?_).trans (geometric.trans_eq (by norm_num [f]))
    intro u hu
    have lim : 24 ≤ u := by have h := (mem_filter.mp hu).2; omega
    have span : (16777216:ℕ) ≤ 2^u := Nat.pow_le_pow_right (by decide : 0<2) lim
    have pos : (16777216:ℚ) ≤ 2^u := by exact_mod_cast span
    unfold cap f
    rw [Nat.cast_sub (by omega : 1 ≤ 2^u)]
    push_cast
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  have split := sum_filter_add_sum_filter_not T (fun u => u < 24) (fun u => cap (2^u-1))
  rw [←split]
  exact add_le_add small big

theorem dyadic_heads (H : Finset ℕ) (w : ℕ → ℚ)
    (repr : ∀ p∈H, ∃ u : ℕ, p=2^u-1)
    (perm : ∀ p∈H, 1899 ≤ p ∧ p ∉ BaseCertificate49169.optional ∧ BaseCertificate49169.passes p)
    (major : ∀ p∈H, w p ≤ cap p) :
    (∑ p∈H, w p) ≤ 2/(2^19-2:ℚ) + 2001/(1000*2^23:ℚ) := by
  classical
  let exponent (p : ℕ) := if h : p∈H then (repr p h).choose else 0
  have val {p : ℕ} (hp : p∈H) : p=2^(exponent p)-1 := by simpa [exponent,hp] using (repr p hp).choose_spec
  have inj : Set.InjOn exponent (H : Set ℕ) := by
    intro p hp q hq he
    exact (val hp).trans ((congrArg (fun u : ℕ => 2^u-1) he).trans (val hq).symm)
  have h := dyadic_indices (H.image exponent) (by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    rw [←val hp]
    exact perm p hp)
  rw [sum_image (f:=fun u => cap (2^u-1)) inj] at h
  exact (sum_le_sum (fun p hp => (major p hp).trans_eq (congrArg cap (val hp)))).trans h

/-- Upper bounds on a cover can be added even when the sets overlap. -/
private theorem union_cost (A B : Finset ℕ) (w : ℕ → ℚ)
    (nn : ∀ q∈A∪B, 0 ≤ w q) :
    (∑ p∈A∪B, w p) ≤ (∑ p∈A, w p) + ∑ p∈B, w p := by
  classical
  have h := sum_union_inter (s₁:=A) (s₂:=B) (f:=w)
  have hpos : 0 ≤ ∑ p∈A∩B, w p := sum_nonneg
    (fun p hp => nn p (mem_union_left _ (mem_inter.mp hp).1))
  linarith only [h,hpos]

/-- Assemble the charges for the four possible kinds of head, together with
the selected optional primes removed before building the successor forest. -/
theorem residual_cost (R X P Hterm Hpow Hsingle Hmulti : Finset ℕ)
    (U : ℕ → ℚ) (tc pc sc mc : ℚ)
    (split : R = X ∪ P) (disj : Disjoint X P)
    (positive : ∀ p∈P, 0<p)
    (node : ∀ p∈P, 1/(p:ℚ) ≤ U p)
    (edge : ∀ p∈P, ∀ q∈P, q∣p+1 → 1/(q:ℚ)+U p ≤ U q)
    (unique : ∀ q∈P, ∀ p∈P, ∀ r∈P, q∣p+1 → q∣r+1 → p=r)
    (cover : P.filter (fun p => ∀ q∈P, ¬q∣p+1) ⊆ ((Hterm∪Hpow)∪Hsingle)∪Hmulti)
    (inside : (((Hterm∪Hpow)∪Hsingle)∪Hmulti) ⊆ P)
    (terminal : (∑ p∈Hterm, U p) ≤ tc) (dyad : (∑ p∈Hpow, U p) ≤ pc)
    (single : (∑ p∈Hsingle, U p) ≤ sc) (multi : (∑ p∈Hmulti, U p) ≤ mc) :
    (∑ p∈R, 1/(p:ℚ)) ≤ (∑ p∈X, 1/(p:ℚ)) + (((tc+pc)+sc)+mc) := by
  classical
  have nn : ∀ p∈(((Hterm∪Hpow)∪Hsingle)∪Hmulti), 0 ≤ U p :=
    fun p hp => le_trans (div_nonneg zero_le_one (Nat.cast_nonneg p) : (0:ℚ) ≤ 1/(p:ℚ)) (node p (inside hp))
  have nn₁ : ∀ p∈(Hterm∪Hpow)∪Hsingle, 0 ≤ U p := fun p hp => nn p (mem_union_left _ hp)
  have nn₂ : ∀ p∈Hterm∪Hpow, 0 ≤ U p := fun p hp => nn₁ p (mem_union_left _ hp)
  have h₁ := union_cost Hterm Hpow U nn₂
  have h₂ := union_cost (Hterm∪Hpow) Hsingle U nn₁
  have h₃ := union_cost ((Hterm∪Hpow)∪Hsingle) Hmulti U nn
  have h₄ := sum_le_sum_of_subset_of_nonneg (f:=U) cover (fun p hp _ => nn p hp)
  have h₅ := Forest49169.successor_root_sum P U positive node edge unique
  rw [split,sum_union disj]
  linarith only [h₁,h₂,h₃,h₄,h₅,terminal,dyad,single,multi]

end ForestAssembly49169

namespace RootClasses49169
open Finset
open BaseCertificate49169

/-- Structural data from the exact unitary balance; independent of its abundance estimate. -/
structure Support (n : ℕ) (S P : Finset ℕ) : Prop where
  mem_iff : ∀ p, p ∈ P ↔ p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S
  core_sub : core ⊆ P
  large : ∀ p ∈ P, p ∉ core → 1899 ≤ p
  residue : ∀ p ∈ P, p ∉ core → p % 3 = 1
  divisor_mem : ∀ p ∈ P, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ S ∨ q ∈ P
  unique_supplier : ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p=r
  square_free_at : ∀ q ∈ P, ∀ p ∈ P, ¬ q*q ∣ p+1
  bans : 13 ∉ S → ∀ p ∈ P, p ∉ core → ∀ q ∈ ({3,5,7,13,31,223} : Finset ℕ), ¬q ∣ p+1

def chosen (P : Finset ℕ) := P ∩ optional
def rest (P : Finset ℕ) := P \ (core ∪ chosen P)
def heads (P : Finset ℕ) :=
  (rest P).filter (fun p => ∀ q ∈ rest P, ¬q ∣ p+1)
def terminalHeads (P : Finset ℕ) :=
  (heads P).filter (fun p => ∃ q ∈ free (chosen P), q ∣ p+1)

theorem chosen_sub (P : Finset ℕ) : chosen P ⊆ optional := inter_subset_right
theorem rest_sub (P : Finset ℕ) : rest P ⊆ P := sdiff_subset
theorem rest_ne_core {P : Finset ℕ} {p : ℕ} (h : p ∈ rest P) : p ∉ core :=
  fun m => (mem_sdiff.mp h).2 (mem_union_left _ m)
theorem rest_ne_optional {P : Finset ℕ} {p : ℕ} (h : p ∈ rest P) : p ∉ optional :=
  fun m => (mem_sdiff.mp h).2 (mem_union_right _ (mem_inter.mpr ⟨(mem_sdiff.mp h).1,m⟩))

private theorem selected_sub {n : ℕ} {S P : Finset ℕ} (h : Support n S P) :
    core ∪ chosen P ⊆ P := by
  apply union_subset h.core_sub
  exact inter_subset_left

theorem compatible_chosen {n : ℕ} {S P : Finset ℕ} (h : Support n S P) :
    compatible (chosen P) := by
  intro q hq
  apply Finset.card_le_one.mpr
  intro p hp r hr
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  obtain ⟨hr,he⟩ := mem_filter.mp hr
  exact h.unique_supplier q (selected_sub h hq) p (selected_sub h hp) r (selected_sub h hr) hd he

theorem passes_prime {p : ℕ} (prime : p.Prime) (large : 1899 ≤ p) : passes p := by
  intro d hd dv
  have tab : ∀ d ∈ divisors, 2 ≤ d ∧ d < 1899 := by decide
  obtain ⟨lo,hi⟩ := tab _ hd
  rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega

private theorem free_sub (P : Finset ℕ) : free (chosen P) ⊆ terminals := by
  intro q hq
  rcases mem_union.mp (mem_filter.mp hq).1 with m|m
  · exact mem_union_left _ m
  · exact mem_union_right _ ((chosen_sub P) m)

/-- Every simple divisor of a root's successor is an unused terminal. -/
theorem free_of_dvd {n p q : ℕ} {S P : Finset ℕ} (h : Support n S P)
    (hp : p ∈ heads P) (hq : q ∈ P) (dv : q ∣ p+1) : q ∈ free (chosen P) := by
  obtain ⟨hpL,hroot⟩ := mem_filter.mp hp
  have notRest : q ∉ rest P := fun m => hroot _ m dv
  have base : q ∈ core ∪ chosen P := by
    by_contra hn
    exact notRest (mem_sdiff.mpr ⟨hq,hn⟩)
  have unused : ∀ r ∈ core ∪ chosen P, ¬q ∣ r+1 := by
    intro r hr d
    have eq := h.unique_supplier q hq p (rest_sub P hpL) r (selected_sub h hr) dv d
    exact (mem_sdiff.mp hpL).2 (eq ▸ hr)
  have initial_or : q ∈ initial ∪ chosen P := by
    rcases mem_union.mp base with hqC|hqX
    · have tab : ∀ q ∈ core, q ∈ initial ∨ ∃ r ∈ core, q ∣ r+1 := by decide
      rcases tab q hqC with m|⟨r,hr,he⟩
      · exact mem_union_left _ m
      · exact False.elim (unused _ (mem_union_left _ hr) he)
    · exact mem_union_right _ hqX
  exact mem_filter.mpr ⟨initial_or, unused⟩

/-- List the full odd factorization of a residual head. -/
theorem head_words {n p : ℕ} {S P : Finset ℕ} (h : Support n S P)
    (hp : p ∈ heads P) : ∃ u : ℕ, ∃ l : List ℕ,
    p+1 = 2^(u+1)*l.prod ∧ (∀ z ∈ l, z.Prime ∧ z ∣ p+1 ∧
      (z ∈ S ∨ z ∈ free (chosen P))) ∧
    (∀ z, z.Prime → z ≠ 2 → z ∣ p+1 → z ∈ l) := by
  have hpP := rest_sub P (mem_filter.mp hp).1
  have ⟨pp,p2,_,_⟩ := (h.mem_iff p).mp hpP
  have ev : 2 ∣ p+1 := by rcases pp.eq_two_or_odd with he|he <;> omega
  let x := p+1
  let u := x.factorization 2
  let m := x / 2^u
  have hx : x ≠ 0 := Nat.succ_ne_zero _
  have mp : 0 < m := Nat.ordCompl_pos 2 hx
  have oddm : ¬2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hx
  have mix : x = 2^u*m := (Nat.ordProj_mul_ordCompl_eq_self x 2).symm
  have pos : 1 ≤ u := Nat.prime_two.factorization_pos_of_dvd hx ev
  refine ⟨u-1,m.primeFactorsList,?_,?_,?_⟩
  · rw [Nat.prod_primeFactorsList mp.ne',show u-1+1=u by omega]
    exact mix
  · intro z hz
    have prime := Nat.prime_of_mem_primeFactorsList hz
    have dm := Nat.dvd_of_mem_primeFactorsList hz
    have d : z ∣ p+1 := dm.trans (Nat.ordCompl_dvd x 2)
    have z2 : z ≠ 2 := fun eq => oddm (eq ▸ dm)
    refine ⟨prime,d,?_⟩
    exact (h.divisor_mem p hpP z prime z2 d).imp_right (fun m => free_of_dvd h hp m d)
  · intro z hzp z2 d
    have dzm : z ∣ m := by
      have hd : z ∣ 2^u*m := mix ▸ d
      rcases hzp.dvd_mul.mp hd with t|t
      · have dz := hzp.dvd_of_dvd_pow t
        exact False.elim (z2 ((Nat.prime_dvd_prime_iff_eq hzp Nat.prime_two).mp dz))
      · exact t
    exact (Nat.mem_primeFactorsList mp.ne').mpr ⟨hzp,dzm⟩

end RootClasses49169

namespace RootClasses49169
open Finset
open BaseCertificate49169

/-- A residual root charged to a free terminal cannot have a successor below its table entry. -/
theorem terminal_lower {n p q : ℕ} {S P : Finset ℕ}
    (h : Support n S P) (hp : p ∈ heads P) (hq : q ∈ free (chosen P))
    (qd : q ∣ p+1) (smin : ∀ z ∈ S, 5700 ≤ z) (sprime : ∀ z ∈ S, z.Prime) :
    threshold q ≤ p := by
  have hrest := (mem_filter.mp hp).1
  have hpP := rest_sub P hrest
  have ⟨pp,p2,_,_⟩ := (h.mem_iff p).mp hpP
  have terms := free_sub P hq
  have hqP : q ∈ P := by
    rcases mem_union.mp (mem_filter.mp hq).1 with m|m
    · have inc : initial ⊆ core := by decide
      exact h.core_sub (inc m)
    · exact (mem_inter.mp m).1
  have ⟨qp,q2,_,qS⟩ := (h.mem_iff q).mp hqP
  have ev : 2 ∣ p+1 := by rcases pp.eq_two_or_odd with he|he <;> omega
  by_cases repeated : ∃ z ∈ S, z ∣ p+1
  · obtain ⟨z,hz,zd⟩ := repeated
    have zp := sprime _ hz
    have zlow := smin _ hz
    have z2 : z ≠ 2 := by omega
    have cqz : q.Coprime z := (Nat.coprime_primes qp zp).mpr (fun he => qS (he ▸ hz))
    have c2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two qp).mpr (Ne.symm q2)
    have c2z : Nat.Coprime 2 z := (Nat.coprime_primes Nat.prime_two zp).mpr (Ne.symm z2)
    have dd : 2*(q*z) ∣ p+1 := (c2q.mul_right c2z).mul_dvd_of_dvd_of_dvd ev (cqz.mul_dvd_of_dvd_of_dvd qd zd)
    have low := Nat.le_of_dvd (Nat.succ_pos p) dd
    have m := Nat.mul_le_mul_left (2*q) zlow
    have total : (2*q)*5700 ≤ p+1 := m.trans (by simpa only [Nat.mul_assoc] using low)
    exact (terminal_min terms).1.trans (by omega)
  · let m := (p+1) / 2^(p+1).factorization 2
    have h0 : p+1 ≠ 0 := Nat.succ_ne_zero _
    have md : m ∣ p+1 := Nat.ordCompl_dvd (p+1) 2
    have mpos : 0 < m := Nat.ordCompl_pos 2 h0
    have m2 : ¬2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two h0
    have mix : p+1 = 2^(p+1).factorization 2*m :=
      (Nat.ordProj_mul_ordCompl_eq_self (p+1) 2).symm
    have key (z : ℕ) (zp : z.Prime) (dz : z ∣ m) : z ∈ P ∧ z ∈ terminals := by
      have z2 : z ≠ 2 := fun he => m2 (he ▸ dz)
      have d := dz.trans md
      rcases h.divisor_mem p hpP z zp z2 d with s|simple
      · exact (repeated ⟨z,s,d⟩).elim
      · exact ⟨simple,free_sub P (free_of_dvd h hp simple d)⟩
    have square : Squarefree m := Nat.squarefree_iff_prime_squarefree.mpr (by
      intro z zp bad
      have dz : z ∣ m := (dvd_mul_right z z).trans bad
      exact h.square_free_at z (key z zp dz).1 p hpP (bad.trans md))
    have smallset : m.primeFactors ⊆ terminals := by
      intro z hz
      exact (key z (Nat.prime_of_mem_primeFactors hz) (Nat.dvd_of_mem_primeFactors hz)).2
    have qmem : q ∈ m.primeFactors := by
      refine Nat.mem_primeFactors.mpr ⟨qp,?_,mpos.ne'⟩
      have dz : q ∣ 2^(p+1).factorization 2*m := mix ▸ qd
      rcases qp.dvd_mul.mp dz with hd|hd
      · exact False.elim (q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow hd)))
      · exact hd
    have pbig := h.large p hpP (rest_ne_core hrest)
    apply lower_of_terminal_subset (passes_prime pp pbig) pbig
      (Nat.prime_two.factorization_pos_of_dvd h0 ev) (h.residue p hpP (rest_ne_core hrest))
      (rest_ne_optional hrest) smallset qmem
    rwa [Nat.prod_primeFactors_of_squarefree square]

end RootClasses49169

namespace RootClasses49169
open Finset
open BaseCertificate49169

/-- A head without a terminal divisor is dyadic, has one repeated odd factor,
or has at least two repeated odd factors (with multiplicity). -/
theorem classes_without_terminal {p n : ℕ} {S P : Finset ℕ} (h : Support n S P)
    (hp : p ∈ heads P) (ht : p ∉ terminalHeads P) :
    (∃ u, p+1 = 2^(u+1)) ∨
    (∃ u, ∃ z ∈ S, p+1 = 2^(u+1)*z) ∨
    (∃ u : ℕ, ∃ l : List ℕ, p+1 = 2^(u+1)*l.prod ∧ 2 ≤ l.length ∧ ∀ z ∈ l, z ∈ S) := by
  obtain ⟨u,l,eq,info,_⟩ := head_words h hp
  have inS : ∀ z ∈ l, z ∈ S := by
    intro z hz
    obtain ⟨_,dz,s|t⟩ := info z hz
    · exact s
    · exact False.elim (ht (mem_filter.mpr ⟨hp,z,t,dz⟩))
  cases l with
  | nil => exact Or.inl ⟨u,by simpa using eq⟩
  | cons z tl =>
    cases tl with
    | nil => exact Or.inr (Or.inl ⟨u,z,inS z (by simp),by simpa using eq⟩)
    | cons y rest => exact Or.inr (Or.inr ⟨u, z::y::rest, eq, by simp, inS⟩)

theorem edge_shape {n : ℕ} {S P : Finset ℕ} (h : Support n S P)
    (h13 : 13 ∉ S) {q p : ℕ} (hp : p ∈ rest P) (hq : q ∈ rest P) (qd : q ∣ p+1) :
    p=2*q-1 ∨ p=8*q-1 ∨ p=32*q-1 ∨ 38*q≤p+1 := by
  have hpP := rest_sub P hp
  have hqP := rest_sub P hq
  have hpC := rest_ne_core hp
  have hqC := rest_ne_core hq
  obtain ⟨pp,pne,_,_⟩ := (h.mem_iff p).mp hpP
  obtain ⟨qp,qne,_,_⟩ := (h.mem_iff q).mp hqP
  have pm := h.residue p hpP hpC
  have qm := h.residue q hqP hqC
  have po : p%2=1 := by rcases pp.eq_two_or_odd with eq|odd <;> omega
  have qo : q%2=1 := by rcases qp.eq_two_or_odd with eq|odd <;> omega
  obtain ⟨j,heq⟩ := qd
  have two := congrArg (fun x : ℕ => x%2) heq
  have three := congrArg (fun x : ℕ => x%3) heq
  change (p+1)%2 = (q*j)%2 at two
  rw [Nat.mul_mod,qo,Nat.one_mul,Nat.mod_mod] at two
  change (p+1)%3 = (q*j)%3 at three
  rw [Nat.mul_mod,qm,Nat.one_mul,Nat.mod_mod] at three
  have ban (d : ℕ) (hd : d ∈ ({3,5,7,13,31,223} : Finset ℕ)) : ¬d ∣ j := by
    intro dd
    apply h.bans h13 p hpP hpC d hd
    rw [heq]
    exact dd.trans (dvd_mul_left j q)
  have choices : j=2 ∨ j=8 ∨ j=32 ∨ 38≤j := by
    have n5 := ban 5 (by decide)
    have n7 := ban 7 (by decide)
    have n13 := ban 13 (by decide)
    by_cases high : 38 ≤ j
    · exact Or.inr (Or.inr (Or.inr high))
    have tab : ∀ k ∈ range 38, k%2=0 → k%3=2 → ¬5 ∣ k → ¬7 ∣ k → ¬13 ∣ k →
        k=2 ∨ k=8 ∨ k=32 := by decide
    rcases tab j (mem_range.mpr (by omega)) (by omega) (by omega) n5 n7 n13 with h|h|h <;> tauto
  rcases choices with eq|eq|eq|hi
  · left; rw [eq,Nat.mul_comm] at heq; omega
  · right; left; rw [eq,Nat.mul_comm] at heq; omega
  · right; right; left; rw [eq,Nat.mul_comm] at heq; omega
  · right; right; right; rw [heq,Nat.mul_comm q j]; exact Nat.mul_le_mul_right q hi

end RootClasses49169

namespace RootCost51509
open Finset BaseCertificate49169 RootClasses49169
open HeadForest49169 (bound cap)
open SingleHeads49169 (eligible)

private theorem wheel_ok {p : ℕ} (hp : p.Prime) (large : 300 < p) : eligible p = true := by
  have h := hp.coprime_factorial_of_lt large
  simpa only [eligible,SingleHeads49169.wheel_eq,beq_iff_eq] using h.gcd_eq_one

theorem residual {n : ℕ} {S P : Finset ℕ}
    (h : Support n S P) (hk : 9 ≤ S.card) (hs : ∀ z ∈ S, z.Prime)
    (hr : ∀ z ∈ S, 5700 ≤ z) (hrk : ∀ z ∈ S, 600*S.card ≤ z)
    (thin : (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/(2097*((S.card:ℚ)+3)))
    (h10753 : 10753 ∈ S) :
    (∑ p∈P\core, 1/(p:ℚ)) ≤ 343/1000000 + 177/1000000 + 21/3594000 := by
  classical
  let U := bound eligible 4
  let Hd := (heads P).filter (fun p => ∃ u : ℕ, p+1=2^u)
  let Hs := (heads P).filter (fun p => ∃ z ∈ S, ∃ u : ℕ, 0<u ∧ p+1=2^u*z)
  let Hm := (heads P).filter (fun p => ∃ u : ℕ, ∃ l : List ℕ,
    p+1=2^(u+1)*l.prod ∧ 2 ≤ l.length ∧ ∀ z ∈ l, z ∈ S)
  have pinfo (p : ℕ) (hp : p ∈ rest P) : p.Prime ∧ 1899≤p ∧ p%3=1 ∧ eligible p=true := by
    have m := rest_sub P hp
    have a := ((h.mem_iff p).mp m).1
    have b := h.large p m (rest_ne_core hp)
    exact ⟨a,b,h.residue p m (rest_ne_core hp),wheel_ok a (by omega)⟩
  have hcap (p : ℕ) (hp : p ∈ heads P) : U p ≤ cap p :=
    HeadForest49169.bound_le_cap eligible 4 p (le_trans (by decide) (pinfo p (mem_filter.mp hp).1).2.1)
  have co : Disjoint core optional := by decide
  have parts : P\core = chosen P ∪ rest P := by
    ext p
    simp only [chosen,rest,mem_sdiff,mem_union,mem_inter,not_or]
    by_cases c : p ∈ core
    · have : p ∉ optional := fun m => Finset.disjoint_left.mp co c m
      tauto
    · tauto
  have disj : Disjoint (chosen P) (rest P) := by
    rw [Finset.disjoint_left]
    intro p m r
    exact (mem_sdiff.mp r).2 (mem_union_right _ m)
  have cover : heads P ⊆ (((terminalHeads P ∪ Hd) ∪ Hs) ∪ Hm) := by
    intro p hp
    by_cases term : p ∈ terminalHeads P
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ term))
    rcases classes_without_terminal h hp term with ⟨u,he⟩|⟨u,z,hz,he⟩|hm
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,u+1,he⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,z,hz,u+1,Nat.succ_pos _,he⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,hm⟩)
  have inside : (((terminalHeads P ∪ Hd) ∪ Hs) ∪ Hm) ⊆ rest P := by
    refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_ <;>
      exact fun _ m => (mem_filter.mp (mem_filter.mp m).1).1
  let T := free (chosen P)
  have terms : (∑ p∈terminalHeads P, U p) ≤ ∑ q∈T, 2/((threshold q:ℚ)-1) := by
    let H := terminalHeads P
    have sel (p : ℕ) (hp : p ∈ H) : ∃ q ∈ T, q ∣ p+1 := (mem_filter.mp hp).2
    let pick (p : ℕ) := if m : p ∈ H then (sel p m).choose else 0
    have spec (p : ℕ) (m : p ∈ H) : pick p ∈ T ∧ pick p ∣ p+1 := by
      simpa only [pick,dif_pos m] using (sel p m).choose_spec
    have Tsub : T ⊆ terminals := by
      intro q hq
      rcases mem_union.mp (mem_filter.mp hq).1 with m|m
      · exact mem_union_left _ m
      · exact mem_union_right _ (chosen_sub P m)
    have inP (q : ℕ) (m : q ∈ T) : q ∈ P := by
      rcases mem_union.mp (mem_filter.mp m).1 with a|b
      · have sc : initial ⊆ core := by decide
        exact h.core_sub (sc a)
      · exact (mem_inter.mp b).1
    apply charge_to_terminals (pick:=pick) (fun p hp => (spec p hp).1) _ _ Tsub
    · intro a ha b hb eq
      apply h.unique_supplier (pick a) (inP _ (spec a ha).1) a (rest_sub P (mem_filter.mp (mem_filter.mp ha).1).1)
        b (rest_sub P (mem_filter.mp (mem_filter.mp hb).1).1) (spec a ha).2
      rw [eq]
      exact (spec b hb).2
    · intro p hp
      have hm := (mem_filter.mp hp).1
      obtain ⟨hq,hd⟩ := spec p hp
      have lb := terminal_lower h hm hq hd hr hs
      have lq := (terminal_min (Tsub hq)).2.1
      have lq' : (2:ℚ) ≤ threshold (pick p) := by exact_mod_cast lq
      have lp' : (threshold (pick p):ℚ) ≤ p := by exact_mod_cast lb
      exact (hcap _ hm).trans ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith))
  have dyadic := ForestAssembly49169.dyadic_heads Hd U (by
    intro p hp
    obtain ⟨u,he⟩ := (mem_filter.mp hp).2
    exact ⟨u,by omega⟩) (by
    intro p hp
    have m := (mem_filter.mp (mem_filter.mp hp).1).1
    have data := pinfo p m
    exact ⟨data.2.1,rest_ne_optional m,passes_prime data.1 data.2.1⟩)
    (fun p hp => hcap p (mem_filter.mp hp).1)
  have single := SingleFiber51509.single_heads Hs S
    (fun _ m => (mem_filter.mp m).2) (fun p m => (pinfo p (mem_filter.mp (mem_filter.mp m).1).1).2.2)
    h10753 hk hr thin
  have multi := MixedHeads49169.mixed_of_words S Hm (by omega) hrk (fun _ m => (mem_filter.mp m).2)
  have multi' : (∑ p∈Hm, U p) ≤ 21/3594000 :=
    (sum_le_sum (fun p m => hcap p (mem_filter.mp m).1)).trans multi
  have no13 : 13 ∉ S := fun m => by have := hr _ m; omega
  have total := ForestAssembly49169.residual_cost (P\core) (chosen P) (rest P) (terminalHeads P) Hd Hs Hm U
    _ _ _ _ parts disj
    (fun p hp => (pinfo p hp).1.pos)
    (fun p hp => HeadForest49169.node eligible 4 p ((pinfo p hp).1.two_le)) (by
      intro p hp q hq hd
      apply HeadForest49169.edge eligible 4 q p ((pinfo q hq).1.two_le) (pinfo p hp).2.2.2
      rcases edge_shape h no13 hp hq hd with a|b|c|d <;> omega)
    (fun q hq p hp r hr' => h.unique_supplier q (rest_sub P hq) p (rest_sub P hp) r (rest_sub P hr'))
    cover inside terms dyadic single multi'
  have base := base_budget (chosen_sub P) (compatible_chosen h)
  dsimp only [T] at total
  linarith only [base,total]

end RootCost51509

-- Uses note #281030
/-- The half-order 1920 violates the repeated-prime weight bound. At half-order
896, the nine required repeated primes include 10753. Its possible simple
successors have too little total weight to make up the unitary abundance. -/

private theorem anc_solved :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1.H1 := by
  classical
  intro r
  refine ⟨0, ?_⟩
  intro n hn _hnsq S hS hsize hthin _h4 h3 h5 h7 h19 _hsup _h16 _h64 h31
    hsmall h223 h991 h1783 ha _hthick hk20 hr _hseed _hmod hF _he16 _he128
    _he256 hF2 _he8 _hk3 hcase
  obtain ⟨_, h10753, _, _, hk9, _⟩ :=
    Draconna51509.draconna_cases hn hS hsize hthin hsmall h5 h19 hr hF hF2 hcase
  have hk8 := (by decide : 8 ≤ 9).trans hk9
  have hpos : 0 < padicValNat 2 n := Nat.lt_of_lt_of_le (by decide : 0 < 896) ha
  have ha32 : 32 ≤ padicValNat 2 n := (by decide : 32 ≤ 896).trans ha
  have hcard z (hz : z ∈ S) := (hsize z hz).2
  have hmin := Thin49169.floor5700 S hk8 hcard hthin
  have hminK := MixedHeads49169.prime_floor S hk20 hcard hthin
  obtain ⟨P, data⟩ := UnitaryCore49169.setup_forest hn hS hpos
    (fun z hz => le_trans (by decide : 1899 ≤ 5700) (hmin z hz)) hcard
    (UnitaryCore49169.core_dvd h3 h5 h7 h19 h31 h223 h991 h1783) hsmall
  have supp : RootClasses49169.Support n S P :=
    ⟨data.mem_iff, data.core_sub, data.large, data.residue, data.divisor_mem,
     data.unique_supplier, data.square_free_at,
     fun h13 _ hp ho _ hq => UnitaryCore49169.outside_donor_bans data h13 hp ho hq⟩
  have bound := RootCost51509.residual supp hk9 (fun z hz => ((hS z).mp hz).1)
    hmin hminK (Thin49169.reciprocal_sum S hcard hthin) h10753
  exact False.elim (Deficit49169.contradiction data.abundance
    (MixedHeads49169.binary_budget _ ha32) (MixedHeads49169.repeated_budget S hk8 hminK)
    bound Forest49169.product_le_of_sum)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  obtain ⟨A, hA⟩ := anc_solved 10753
  refine ⟨A, ?_⟩
  intro n c0 c1 S c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 _ c32 _ _ _ _ _ _ _ _ _
  exact hA n c0 c1 S c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 ((by decide : 3 ≤ 9).trans c30) ⟨896, by decide, c32⟩
